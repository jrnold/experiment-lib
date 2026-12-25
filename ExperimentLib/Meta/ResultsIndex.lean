module

public import ExperimentLib.Meta.PaperTypes
public meta import Lean.Elab.Command
public meta import Lean.DocString
public meta import Batteries.Tactic.Alias

/-! # Results index: tagging a paper's results

A paper's `Paper.lean` declares its metadata and tags each alias with the paper's own label for
the result, a verdict and the severity of the finding. The alias's docstring is the one-line
finding. `lake exe results_index` reads the tags from `resultsIndexExt` and writes
`docs/index.json` (schema in `docs/notes/results-index.md`).

```
@[paper_metadata] def metadata : PaperMeta := { title := "…", … }

/-- Theorem 5 as printed is biased for `K = 2`. -/
@[paper_result "Theorem 5" (verdict := corrected) (severity := major)]
alias thm_5_counterexample := plusK_counterexample

/-- The same experiment: `κ = 2`. -/
@[paper_witness "Corollary 1"] alias witness_kappa := Witness.kappa

/-- Classical Fisher randomization tests; nothing new to prove. -/
paper_not_formalized "§3"
```

Checks at elaboration: a module has at most one `paper_metadata`, which precedes its tags; labels
are non-empty; verdicts and severities are constructor names of `Verdict` and `Severity` (and
scopes of `Scope`); `corrected` and `falseCounterexample` need a severity other than `none`;
every declaration of one label carries the same verdict, severity and scope; no declaration is
tagged twice; no label is both a `paper_result` and a `paper_not_formalized`; tagged declarations
have docstrings; witness labels name results tagged earlier in the module. -/

public meta section

namespace ExperimentLib.ResultsIndex

open Lean Elab Meta

/-- `paper_metadata`, decoded from the `PaperMeta` value. Enumerations are stored as their
constructor names. -/
structure MetaEntry where
  decl : Name
  title : String
  authors : Array String
  arxiv : String
  arxivVersion : Nat
  venue : Option String
  doi : Option String
  license : String
  formalPapers : String
  linear : Array String
  note : String
  folders : Array String
  source : String
  review : String
  deriving Inhabited

/-- One `paper_result` tag. `target` is the declaration an alias points to (the tagged
declaration itself if it is not an alias). -/
structure ResultEntry where
  decl : Name
  target : Name
  label : String
  verdict : String
  severity : String
  scope : String
  deriving Inhabited

/-- One `paper_witness` tag: a non-vacuity witness for the listed results. -/
structure WitnessEntry where
  decl : Name
  target : Name
  labels : Array String
  deriving Inhabited

/-- One `paper_not_formalized` entry: a result with no Lean declaration. -/
structure NoteEntry where
  label : String
  severity : String
  scope : String
  reason : String
  line : Nat
  deriving Inhabited

/-- An entry of the results-index extension. -/
inductive Entry where
  | paper (e : MetaEntry)
  | result (e : ResultEntry)
  | witness (e : WitnessEntry)
  | note (e : NoteEntry)
  deriving Inhabited

/-- The results-index tags. The state holds the current module's entries only; the indexer reads
each imported module's entries with `getModuleEntries`. -/
initialize resultsIndexExt : SimplePersistentEnvExtension Entry (Array Entry) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun _ => #[]
  }

/-- The last component of a name, as a string. -/
def lastString : Name → String
  | .str _ s => s
  | .num _ i => toString i
  | .anonymous => ""

/-- Constructor names of the inductive `ind`, as strings. -/
def ctorStrings (ind : Name) : CoreM (List String) := do
  let .inductInfo v ← getConstInfo ind
    | throwError "results index: {ind} is not an inductive type"
  return v.ctors.map lastString

/-- Check that `id` names a constructor of `ind` and return the constructor name. -/
def checkCtor (ind : Name) (id : Ident) : CoreM String := do
  let s := lastString id.getId
  let ctors ← ctorStrings ind
  unless id.getId.isAtomic && ctors.contains s do
    throwErrorAt id "results index: `{id.getId}` is not one of {", ".intercalate ctors} (`{ind}`)"
  return s

/-- The declaration an alias points to (following chains of aliases), or `decl` itself. -/
def aliasTarget (decl : Name) : CoreM Name :=
  return (← Batteries.Tactic.Alias.getAliasPath decl).2

/-- Verdicts that report an error in the paper, so need a severity. -/
def needsSeverity (verdict : String) : Bool :=
  verdict == "corrected" || verdict == "falseCounterexample"

/-- Fail unless this module has declared its `paper_metadata`. -/
def requirePaper (what : String) : CoreM Unit := do
  unless (resultsIndexExt.getState (← getEnv)).any (· matches .paper _) do
    throwError "{what}: declare `@[paper_metadata] def metadata : PaperMeta` earlier in this \
      module"

/-- The labels tagged with `paper_result` so far in this module. -/
def resultLabels (env : Environment) : Array String :=
  (resultsIndexExt.getState env).filterMap fun
    | .result r => some r.label
    | _ => none

/-- Fail if `decl` already carries a `paper_result` or `paper_witness` tag in this module. -/
def requireUntagged (what : String) (decl : Name) : CoreM Unit := do
  for e in resultsIndexExt.getState (← getEnv) do
    let prev := match e with
      | .result r => r.decl == decl
      | .witness w => w.decl == decl
      | _ => false
    if prev then throwError "{what}: {decl} is already tagged; tag each declaration once"

/-- The labels recorded with `paper_not_formalized` so far in this module. -/
def noteLabels (env : Environment) : Array String :=
  (resultsIndexExt.getState env).filterMap fun
    | .note n => some n.label
    | _ => none

/-! ### Decoding `PaperMeta` values -/

def decodeStr (e : Expr) : MetaM String := do
  match ← whnf e with
  | .lit (.strVal s) => return s
  | e => throwError "paper_metadata: expected a string literal, got{indentExpr e}"

def decodeNat (e : Expr) : MetaM Nat := do
  if let some n ← evalNat e then return n
  match ← whnf e with
  | .lit (.natVal n) => return n
  | e => throwError "paper_metadata: expected a numeral, got{indentExpr e}"

partial def decodeList {α : Type} (f : Expr → MetaM α) (e : Expr) : MetaM (Array α) := do
  let e ← whnf e
  match_expr e with
  | List.nil _ => return #[]
  | List.cons _ h t => return #[← f h] ++ (← decodeList f t)
  | _ => throwError "paper_metadata: expected a list literal, got{indentExpr e}"

def decodeOption {α : Type} (f : Expr → MetaM α) (e : Expr) : MetaM (Option α) := do
  let e ← whnf e
  match_expr e with
  | Option.none _ => return none
  | Option.some _ x => return some (← f x)
  | _ => throwError "paper_metadata: expected `none` or `some _`, got{indentExpr e}"

def decodeEnum (ind : Name) (e : Expr) : MetaM String := do
  match ← whnf e with
  | .const n _ =>
    if (← ctorStrings ind).contains (lastString n) && n.getPrefix == ind then
      return lastString n
    throwError "paper_metadata: {n} is not a constructor of {ind}"
  | e => throwError "paper_metadata: expected a constructor of {ind}, got{indentExpr e}"

/-- Decode the value of a `PaperMeta` definition, failing on anything that does not reduce to
literals. -/
def decodeMeta (decl : Name) (v : Expr) : MetaM MetaEntry := do
  let v ← whnf v
  unless v.isAppOfArity ``PaperMeta.mk 13 do
    throwError "paper_metadata: the value of {decl} does not reduce to `PaperMeta.mk`"
  let fields := getStructureFields (← getEnv) ``PaperMeta
  let arg (f : Name) : MetaM Expr := do
    let some i := fields.idxOf? f | throwError "paper_metadata: no field {f}"
    return v.getAppArgs[i]!
  let title ← decodeStr (← arg `title)
  if title.trimAscii.isEmpty then throwError "paper_metadata: the title is empty"
  return {
    decl
    title
    authors := ← decodeList decodeStr (← arg `authors)
    arxiv := ← decodeStr (← arg `arxiv)
    arxivVersion := ← decodeNat (← arg `arxivVersion)
    venue := ← decodeOption decodeStr (← arg `venue)
    doi := ← decodeOption decodeStr (← arg `doi)
    license := ← decodeStr (← arg `license)
    formalPapers := ← decodeEnum ``FormalPapers (← arg `formalPapers)
    linear := ← decodeList decodeStr (← arg `linear)
    note := ← decodeStr (← arg `note)
    folders := ← decodeList decodeStr (← arg `folders)
    source := ← decodeEnum ``PaperSource (← arg `source)
    review := ← decodeEnum ``ReviewStatus (← arg `review) }

/-! ### Syntax and elaborators -/

/-- `@[paper_metadata]` on a `def … : PaperMeta` registers the paper this module indexes. -/
syntax (name := paperMetadata) "paper_metadata" : attr

/-- `@[paper_result "Theorem 5" (verdict := corrected) (severity := major)]` tags a declaration
(usually an alias in `Paper.lean`) as formalizing the paper's result with that label. The
severity defaults to `none`. An optional `(scope := …)` last says that the item is not a claim (see
`Scope`), so it is left out of the share of results formalized; it defaults to `claim`. -/
syntax (name := paperResult) "paper_result " str " (" &"verdict" " := " ident ")"
  (atomic(" (" &"severity") " := " ident ")")?
  (" (" &"scope" " := " ident ")")? : attr

/-- `@[paper_witness "Theorem 1(a)" "Proposition 1"]` tags a non-vacuity witness for results
tagged earlier in the module. -/
syntax (name := paperWitness) "paper_witness" (ppSpace str)+ : attr

/-- `/-- reason -/ paper_not_formalized "Special Case 12"` records a result with no Lean
declaration; the doc comment gives the reason. An optional `(severity := …)` records a finding
checked outside Lean. An optional `(scope := …)` last says that there is no claim to formalize;
without it the result counts as not yet formalized. -/
syntax (name := paperNotFormalized) docComment "paper_not_formalized " str
  (atomic(" (" &"severity") " := " ident ")")?
  (" (" &"scope" " := " ident ")")? : command

initialize registerBuiltinAttribute {
  name := `paperMetadata
  descr := "register a paper's metadata for the results index"
  add := fun decl _ kind => do
    unless kind == .global do throwError "paper_metadata: must be global"
    if (resultsIndexExt.getState (← getEnv)).any (· matches .paper _) then
      throwError "paper_metadata: this module already declares its paper"
    let ci ← getConstInfo decl
    unless ci.type == mkConst ``PaperMeta do
      throwError "paper_metadata: {decl} must have type `PaperMeta`"
    let some v := ci.value? | throwError "paper_metadata: {decl} has no value"
    let e ← MetaM.run' (decodeMeta decl v)
    modifyEnv (resultsIndexExt.addEntry · (.paper e))
}

initialize registerBuiltinAttribute {
  name := `paperResult
  descr := "tag a declaration as formalizing a numbered result of the paper"
  add := fun decl stx kind => do
    unless kind == .global do throwError "paper_result: must be global"
    let (label, v, s?, c?) ← match stx with
      | `(attr| paper_result $l:str (verdict := $v:ident) $[(severity := $s:ident)]?
          $[(scope := $c:ident)]?) =>
        pure (l.getString.trimAscii.toString, v, s, c)
      | _ => throwUnsupportedSyntax
    if label.isEmpty then throwError "paper_result: the label is empty"
    let verdict ← checkCtor ``Verdict v
    let severity ← match s? with
      | some s => checkCtor ``Severity s
      | none => pure "none"
    let scope ← match c? with
      | some c => checkCtor ``Scope c
      | none => pure "claim"
    if needsSeverity verdict && severity == "none" then
      throwError "paper_result: verdict `{verdict}` reports an error in the paper; give \
        `(severity := …)`"
    requirePaper "paper_result"
    requireUntagged "paper_result" decl
    let env ← getEnv
    if (noteLabels env).contains label then
      throwError "paper_result: \"{label}\" is already recorded with `paper_not_formalized`"
    for e in resultsIndexExt.getState env do
      if let .result r := e then
        if r.label == label && (r.verdict != verdict || r.severity != severity
            || r.scope != scope) then
          throwError "paper_result: \"{label}\" is tagged ({r.verdict}, {r.severity}, {r.scope}) \
            on {r.decl}; tag every declaration of one result the same way"
    if (← findDocString? env decl).isNone then
      throwError "paper_result: {decl} needs a docstring (the one-line finding)"
    let target ← aliasTarget decl
    modifyEnv (resultsIndexExt.addEntry ·
      (.result { decl, target, label, verdict, severity, scope }))
}

initialize registerBuiltinAttribute {
  name := `paperWitness
  descr := "tag a declaration as a non-vacuity witness for results of the paper"
  add := fun decl stx kind => do
    unless kind == .global do throwError "paper_witness: must be global"
    let labels ← match stx with
      | `(attr| paper_witness $ls:str*) => pure (ls.map (·.getString.trimAscii.toString))
      | _ => throwUnsupportedSyntax
    requirePaper "paper_witness"
    requireUntagged "paper_witness" decl
    let env ← getEnv
    let known := resultLabels env
    for l in labels do
      unless known.contains l do
        throwError "paper_witness: no result \"{l}\" is tagged earlier in this module"
    if (← findDocString? env decl).isNone then
      throwError "paper_witness: {decl} needs a docstring"
    let target ← aliasTarget decl
    modifyEnv (resultsIndexExt.addEntry · (.witness { decl, target, labels }))
}

@[command_elab paperNotFormalized]
def elabPaperNotFormalized : Command.CommandElab := fun stx => do
  match stx with
  | `($doc:docComment paper_not_formalized $l:str $[(severity := $s:ident)]?
      $[(scope := $c:ident)]?) =>
    let label := l.getString.trimAscii.toString
    if label.isEmpty then throwError "paper_not_formalized: the label is empty"
    let reason := (← getDocStringText doc).trimAscii.toString
    if reason.isEmpty then throwError "paper_not_formalized: give the reason in the doc comment"
    let severity ← match s with
      | some s => Command.liftCoreM (checkCtor ``Severity s)
      | none => pure "none"
    let scope ← match c with
      | some c => Command.liftCoreM (checkCtor ``Scope c)
      | none => pure "claim"
    Command.liftCoreM (requirePaper "paper_not_formalized")
    let env ← getEnv
    if (resultLabels env).contains label then
      throwError "paper_not_formalized: \"{label}\" is already tagged with `paper_result`"
    if (noteLabels env).contains label then
      throwError "paper_not_formalized: \"{label}\" is already recorded"
    let line := ((← getFileMap).toPosition (stx.getPos?.getD 0)).line
    modifyEnv (resultsIndexExt.addEntry · (.note { label, severity, scope, reason, line }))
  | _ => throwUnsupportedSyntax

end ExperimentLib.ResultsIndex
