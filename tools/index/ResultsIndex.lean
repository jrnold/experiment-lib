import LibraryIndexCore
import ExperimentLib.Meta.ResultsIndex

/-! # Results-index exe

`lake exe results_index` imports every built `ExperimentLib` module and every vendored
`Causalean` module (`vendor/Causalean/`), and writes two files:

- `docs/papers.json` (committed): the `papers` list read from the `paper_metadata`,
  `paper_result`, `paper_witness` and `paper_not_formalized` tags
  (`ExperimentLib.Meta.ResultsIndex`). It holds nothing that changes from run to run or
  commit to commit, so identical inputs give identical bytes.
- `.lake/build/results_index.json` (not committed): the same papers plus the records of all
  `ExperimentLib.*` and `Causalean.*` declarations and module docs, for the declaration
  search of the UI.

The schema is in `docs/notes/results-index.md`. The axiom walk covers every dependency
(Causalean, Mathlib and core included). The axioms of tagged declarations are always derived
afresh; the exe exits non-zero if any of them uses a non-standard axiom, if a paper's `note` or
`folders` path is missing, or if a module in the build globs is not built. Every run rederives
everything unless `RESULTS_INDEX_CACHE` is set, in which case declarations of unchanged modules are
reused from `.lake/build/results_index_cache.json` (a proof-only edit outside the library can then
leave their `axioms` stale; see `moduleKeys`). A plain `import Lean` root: an executable root
cannot be a `module`. -/

open Lean ExperimentLib.ResultsIndex

/-- Source root, output paths and cache path, relative to the project root. -/
def srcRoot : String := "."
def papersPath : String := "docs/papers.json"
def fullPath : String := ".lake/build/results_index.json"
def cachePath : String := ".lake/build/results_index_cache.json"

/-- The indexed libraries: name prefix, source directory and cache path. `Causalean` is the vendored
copy (see `lakefile.toml`); its modules are indexed so the page can show the Causalean lemmas that
results depend on. -/
def libraries : Array (Name × String × String) :=
  #[(`ExperimentLib, ".", cachePath),
    (`Causalean, "vendor", ".lake/build/results_index_cache_causalean.json")]

/-- Whether `m` belongs to one of the indexed libraries. -/
def isIndexed (m : Name) : Bool := libraries.any fun (p, _, _) => p.isPrefixOf m

/-- Source file of module `m`, relative to the project root. -/
def srcFile (m : Name) : String :=
  match libraries.find? (fun (p, _, _) => p.isPrefixOf m) with
  | some (_, dir, _) => if dir == "." then moduleToFile m else dir ++ "/" ++ moduleToFile m
  | none => moduleToFile m

/-- Module patterns of the indexed libraries' `globs` in `lakefile.toml`: every quoted string that
starts with `ExperimentLib` or `Causalean`. -/
def libGlobs : IO (Array String) := do
  let text ← IO.FS.readFile "lakefile.toml"
  let parts := text.splitOn "\""
  -- Quoted strings are the odd-indexed parts.
  return ((List.range parts.length).filterMap fun i =>
    if i % 2 == 1 && ((parts[i]!).startsWith "ExperimentLib" ||
      (parts[i]!).startsWith "Causalean") then some parts[i]! else none
  ).toArray

/-- Whether module `m` matches a Lake glob: `X` (the module), `X.+` (its submodules) or `X.*`
(both). -/
def matchesGlob (m : Name) (g : String) : Bool :=
  if g.endsWith ".+" then
    let p := (g.dropEnd 2).toString.toName
    p.isPrefixOf m && p != m
  else if g.endsWith ".*" then (g.dropEnd 2).toString.toName.isPrefixOf m
  else m == g.toName

/-- Module names of the `.lean` files under `ExperimentLib/` (and the root file) and
`vendor/Causalean/` that have a built `.olean`. A module in the build globs without an `.olean` is a problem (run `lake build`);
modules outside the globs, such as unfinished paper folders, are skipped; `.olean` files without a
source are reported. -/
partial def builtModules : IO (Array Name × Array String) := do
  let globs ← libGlobs
  let files ← System.FilePath.walkDir "ExperimentLib"
  let files := files.push "ExperimentLib.lean"
  -- Vendored Causalean: drop the leading `vendor` so the components spell the module name.
  let vendored := (← System.FilePath.walkDir "vendor/Causalean").filterMap fun f =>
    (f.toString.dropPrefix? "vendor/").map (System.FilePath.mk ·.toString)
  let files := files ++ vendored
  let mut out := #[]
  let mut problems := #[]
  let mut skipped := #[]
  let mut sources : NameSet := {}
  for f in files.qsort (·.toString < ·.toString) do
    unless f.extension == some "lean" do continue
    let comps := (f.withExtension "").components
    let m := comps.foldl (fun n c => Name.mkStr n c) .anonymous
    sources := sources.insert m
    if ← (← findOLean m).pathExists then
      out := out.push m
    else if globs.any (matchesGlob m) then
      problems := problems.push s!"{m} is in the build globs but has no .olean; run `lake build`"
    else
      skipped := skipped.push m
  unless skipped.isEmpty do
    IO.eprintln s!"results_index: skipped {skipped.size} module(s) outside the build globs: \
      {skipped.toList}"
  -- `.olean` files left behind by deleted or moved sources.
  let oleanRoot := (← findOLean `ExperimentLib).withExtension ""
  let mut orphans := #[]
  if ← oleanRoot.pathExists then
    for f in ← System.FilePath.walkDir oleanRoot do
      unless f.extension == some "olean" do continue
      let some rel := (f.withExtension "").toString.dropPrefix? (oleanRoot.parent.getD ".").toString
        | continue
      let m := (rel.toString.splitOn "/").filter (· != "") |>.foldl Name.mkStr .anonymous
      unless sources.contains m do orphans := orphans.push m
  unless orphans.isEmpty do
    IO.eprintln s!"results_index: {orphans.size} .olean file(s) without a source (ignored): \
      {orphans.toList}"
  return (out, problems)

/-- The indexed modules a module imports, from its source header. -/
def libImports (m : Name) : IO (Array Name) := do
  let file := srcFile m
  let h ← Lean.parseImports' (← IO.FS.readFile file) file
  return h.imports.map (·.module) |>.filter isIndexed

/-- Import closures (within the library) of `mods`, each including the module itself. -/
partial def closures (mods : Array Name) : IO (NameMap NameSet) := do
  let mut direct : NameMap (Array Name) := {}
  for m in mods do direct := direct.insert m (← libImports m)
  let rec go (m : Name) (acc : NameMap NameSet) : NameMap NameSet := Id.run do
    if acc.contains m then return acc
    let mut acc : NameMap NameSet := acc.insert m (NameSet.empty.insert m)
    let mut set := NameSet.empty.insert m
    for i in (direct.find? m).getD #[] do
      acc := go i acc
      set := ((acc.find? i).getD {}).foldl (·.insert ·) set
    return acc.insert m set
  return mods.foldl (fun acc m => go m acc) {}

/-- Import the library as few environments as possible. Two modules that declare the same name
cannot be imported together (for example, two papers that each define
`ExperimentLib.uniformDesign`), so the roots of the import graph are imported together and
any root whose closure contains a clashing module is moved to a later environment. -/
unsafe def importEnvironments (mods : Array Name) : IO (Array Environment) := do
  -- Imports run the modules' initializers (`enableInitializersExecution` below), so the instance
  -- attribute, module docs and the results-index extension are loaded.
  let cl ← closures mods
  let imported := mods.foldl (init := NameSet.empty) fun s m =>
    ((cl.find? m).getD {}).foldl (fun s i => if i == m then s else s.insert i) s
  let mut pending := mods.filter (!imported.contains ·)
  let mut envs := #[]
  while !pending.isEmpty do
    let mut batch := pending
    let mut deferred := #[]
    let mut env? : Option Environment := none
    while env?.isNone do
      try
        -- `importModules` clears the flag on exit, so set it before every attempt.
        enableInitializersExecution
        env? := some (← importModules (batch.map ({ module := · })) {} (loadExts := true))
      catch e =>
        -- "import M failed, environment already contains 'c' from M'"
        let msg := toString e
        let some rest := msg.dropPrefix? "import " | throw e
        let clash := (rest.toString.splitOn " failed")[0]!.toName
        let bad := batch.filter fun r => ((cl.find? r).getD {}).contains clash
        if bad.isEmpty || bad.size == batch.size then throw e
        IO.eprintln s!"results_index: {msg}; importing {bad.size} root(s) separately"
        batch := batch.filter (!bad.contains ·)
        deferred := deferred ++ bad
    if let some env := env? then envs := envs.push env
    pending := deferred
  return envs

def runCmd (cmd : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd, args }
  if out.exitCode == 0 then return out.stdout.trimAscii.toString
  throw <| IO.userError s!"{cmd} {args} failed: {out.stderr.trimAscii.toString}"

/-- The paper's key: the path component after `Papers` in its module name. -/
def paperKey (m : Name) : String :=
  let cs := m.components.map (·.toString)
  match cs.dropWhile (· != "Papers") with
  | _ :: k :: _ => k
  | _ => m.toString

def optStr : Option String → Json
  | some s => Json.str s
  | none => Json.null

/-- The `papers` field, one object per module with a `paper_metadata` sorted by key, and the
problems found: a tagged declaration with a non-standard axiom, or a missing `note` or `folders`
path. -/
def papersJson (envs : Array Environment) (entries : Array DeclEntry) :
    IO (Array Json × Array String) := do
  -- Keyed by declaration name. A name declared in two modules (the clash that splits the import
  -- into several environments) has an entry per module; this map keeps the last. Tagged
  -- declarations live in `Paper.lean` aliases, whose names are unique, so the lookups below are
  -- unaffected. (The extractor's `ReuseMap` is keyed by name in the same way, and checks the
  -- module before reusing an entry.)
  let byName : Std.HashMap String DeclEntry :=
    entries.foldl (fun m e => m.insert e.name e) {}
  let ctx : Core.Context :=
    { fileName := "<results_index>", fileMap := default, maxHeartbeats := 0 }
  let mut papers := #[]
  let mut problems := #[]
  let mut done : NameSet := {}
  for env in envs do
    let mods := env.header.moduleNames
    -- Axioms of tagged declarations are derived afresh, never taken from the cache.
    let axCache ← IO.mkRef ({} : NameMap (Array String))
    let axiomsOf (n : Name) : IO (Array String) := do
      let (r, _) ← (axiomStringsFor mods .anonymous axCache n).toIO ctx { env }
      return r
    for i in [0:mods.size] do
      let m := mods[i]!
      if done.contains m then continue
      done := done.insert m
      let es := resultsIndexExt.getModuleEntries env i
      if es.isEmpty then continue
      let some p := es.findSome? (fun | .paper p => some p | _ => none)
        | throw <| IO.userError s!"results_index: {m} has tags but no paper_metadata"
      let file := moduleToFile m
      for path in (p.folders.push p.note : Array String) do
        unless ← System.FilePath.pathExists (System.FilePath.mk path) do
          problems := problems.push s!"{p.decl}: path {path} does not exist"
      let declJson (decl target : Name) : IO (List (String × Json) × Array String) := do
        let e? := byName[decl.toString]?
        let doc := (← findDocString? env decl).map (·.trimAscii.toString)
        let axioms ← axiomsOf decl
        let bad := if axioms.isEmpty then #[] else
          #[s!"{decl} (-> {target}) uses non-standard axioms {axioms.toList}"]
        return ([("decl", toJson decl.toString), ("target", toJson target.toString),
          ("doc", optStr doc),
          ("module", optStr (e?.map (·.module))), ("file", optStr (e?.map (·.file))),
          ("line", toJson (e?.map (·.line))),
          ("axioms", toJson axioms),
          ("usesSorry", toJson (axioms.contains "sorryAx")),
          ("inIndex", toJson e?.isSome)], bad)
      let mut results := #[]
      let mut witnesses := #[]
      let mut notes := #[]
      let mut labelVerdicts : Std.HashMap String String := {}
      let mut labelScopes : Std.HashMap String String := {}
      let mut labelOrder := #[]
      for e in es do
        match e with
        | .result r =>
          let (fields, bad) ← declJson r.decl r.target
          problems := problems ++ bad
          results := results.push <| Json.mkObj <|
            [("label", toJson r.label), ("verdict", toJson r.verdict),
             ("severity", toJson r.severity), ("scope", toJson r.scope)] ++ fields
          unless labelVerdicts.contains r.label do labelOrder := labelOrder.push r.label
          labelVerdicts := labelVerdicts.insert r.label r.verdict
          labelScopes := labelScopes.insert r.label r.scope
        | .witness w =>
          let (fields, bad) ← declJson w.decl w.target
          problems := problems ++ bad
          witnesses := witnesses.push <| Json.mkObj <| [("labels", toJson w.labels)] ++ fields
        | .note n =>
          notes := notes.push <| Json.mkObj
            [("label", toJson n.label), ("verdict", toJson "notFormalized"),
             ("severity", toJson n.severity), ("scope", toJson n.scope), ("reason", toJson n.reason),
             ("file", toJson file), ("line", toJson n.line)]
          unless labelVerdicts.contains n.label do labelOrder := labelOrder.push n.label
          labelVerdicts := labelVerdicts.insert n.label "notFormalized"
          labelScopes := labelScopes.insert n.label n.scope
        | .paper _ => pure ()
      -- Verdict counts over distinct labels (a label tagged on several declarations counts once).
      -- `claimCounts` keeps only the labels that count toward the share formalized.
      let tally (ls : Array String) (of : String → String) : Json :=
        let counts := ls.foldl (init := ({} : Std.HashMap String Nat)) fun c l =>
          c.insert (of l) (c.getD (of l) 0 + 1)
        Json.mkObj <| (counts.toList.toArray.qsort (·.1 < ·.1)).toList.map fun (k, n) => (k, toJson n)
      let verdictOf := fun l => labelVerdicts.getD l ""
      let scopeOf := fun l => labelScopes.getD l "claim"
      papers := papers.push <| Json.mkObj [
        ("key", toJson (paperKey m)),
        ("module", toJson m.toString),
        ("file", toJson file),
        ("metaDecl", toJson p.decl.toString),
        ("title", toJson p.title),
        ("authors", toJson p.authors),
        ("arxiv", toJson p.arxiv),
        ("arxivVersion", toJson p.arxivVersion),
        ("venue", optStr p.venue),
        ("doi", optStr p.doi),
        ("license", toJson p.license),
        ("formalPapers", toJson p.formalPapers),
        ("linear", toJson p.linear),
        ("note", toJson p.note),
        ("folders", toJson p.folders),
        ("source", toJson p.source),
        ("review", toJson p.review),
        ("verdictCounts", tally labelOrder verdictOf),
        ("claimCounts", tally (labelOrder.filter (scopeOf · == "claim")) verdictOf),
        ("scopeCounts", tally labelOrder scopeOf),
        ("results", toJson results),
        ("witnesses", toJson witnesses),
        ("notFormalized", toJson notes)]
  let sorted := papers.qsort fun a b =>
    (a.getObjValAs? String "key").toOption.getD "" < (b.getObjValAs? String "key").toOption.getD ""
  return (sorted, problems)

/-- The indexed declarations each indexed declaration depends on: the entries whose names its
type or value mentions, across both libraries (a paper lemma's use of a Causalean lemma counts).
A mentioned constant that is in an indexed module but is not an entry (a private lemma, an
auxiliary `_proof_n` or `match_n`, a constructor) is expanded in place, so the edges go through it
to the entries it uses. Constants outside the indexed libraries (Mathlib, PaperLib, core) are
dropped. Keyed by entry name; a name declared in two environments keeps the first. -/
def depsOf (envs : Array Environment) (entries : Array DeclEntry) :
    Std.HashMap String (Array String) := Id.run do
  let names : Std.HashSet String := entries.foldl (fun s e => s.insert e.name) {}
  let mut out : Std.HashMap String (Array String) := {}
  for env in envs do
    let mods := env.header.moduleNames
    let indexedConst (c : Name) : Bool := match env.getModuleIdxFor? c with
      | some i => isIndexed mods[i.toNat]!
      | none => false
    let used (c : Name) : Array Name := match env.find? c with
      | some ci => ci.type.getUsedConstants ++
          ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
      | none => #[]
    for e in entries do
      if out.contains e.name then continue
      let n := e.name.toName
      unless env.contains n do continue
      let mut deps : Std.HashSet String := {}
      let mut seen : NameSet := NameSet.empty.insert n
      let mut todo := used n
      while !todo.isEmpty do
        let c := todo.back!
        todo := todo.pop
        if seen.contains c then continue
        seen := seen.insert c
        let s := c.toString
        if names.contains s then deps := deps.insert s
        else if indexedConst c then todo := todo ++ used c
      out := out.insert e.name (deps.toArray.qsort (· < ·))
  return out

/-- Lines of source kept for a non-theorem declaration. Theorem sources (the proofs) are dropped
to keep the file small; the file and line link to them. -/
def sourceCap : Nat := 30

/-- The slim record of one declaration (the cache keeps the full `DeclEntry`). `usesSorry` is
`axioms` containing `sorryAx`. `deps`, when nonempty, lists the indexed declarations it depends on
(`depsOf`). -/
def declJsonSlim (e : DeclEntry) (deps : Array String := #[]) : Json :=
  let src : Option String := if e.kind == "theorem" then none else e.source.map fun s =>
    let ls := s.splitOn "\n"
    if ls.length ≤ sourceCap then s else "\n".intercalate (ls.take sourceCap ++ ["  -- …"])
  Json.mkObj <|
    [("name", toJson e.name), ("kind", toJson e.kind), ("line", toJson e.line),
     ("statement", toJson e.statement), ("axioms", toJson e.axioms)] ++
    (match e.doc with | some d => [("doc", toJson d)] | none => []) ++
    (match src with | some s => [("source", toJson s)] | none => []) ++
    (if deps.isEmpty then [] else [("deps", toJson deps)])

/-- `obj` compressed on one line, followed by the array fields `arrays` with one element per line.
Fields named in `arrays` are taken out of `obj`. -/
def objLines (obj : Json) (arrays : List String) : String := Id.run do
  let fields := match obj with
    | .obj kvs => kvs.toArray.filter (fun (kv : String × Json) => !arrays.contains kv.1)
    | _ => #[]
  let head := (Json.mkObj fields.toList).compress
  let mut out := (head.dropEnd 1).toString
  let mut first := fields.isEmpty
  for k in arrays do
    let elems := (obj.getObjValD k).getArr?.toOption.getD #[]
    out := out ++ (if first then "" else ",") ++ (toJson k).compress ++ ":["
    first := false
    let mut firstElem := true
    for e in elems do
      out := out ++ (if firstElem then "\n" else ",\n") ++ e.compress
      firstElem := false
    out := out ++ "]"
  return out ++ "}"

/-- The `"papers": [...]` field, one result per line. -/
def papersField (papers : Array Json) : String := Id.run do
  let mut out := "\"papers\": ["
  let mut first := true
  for p in papers do
    out := out ++ (if first then "\n" else ",\n") ++
      objLines p ["results", "witnesses", "notFormalized"]
    first := false
  return out ++ "\n]"

def writeFile (path out : String) : IO Unit := do
  if let some parent := (System.FilePath.mk path).parent then
    IO.FS.createDirAll parent
  IO.FS.writeFile path out

def toolchainJson : Json := toJson s!"leanprover/lean4:v{Lean.versionString}"

/-- The committed `docs/papers.json`: schema version, toolchain and papers. -/
def writePapers (papers : Array Json) : IO Unit :=
  writeFile papersPath <| s!"\{\n\"schemaVersion\": 1,\n\"toolchain\": {toolchainJson.compress},\n" ++
    papersField papers ++ "\n}\n"

/-- The full index: also the generating commit and time, and every declaration, one per line,
with its dependencies on other indexed declarations. -/
def writeFull (generated : Json) (papers : Array Json) (entries : Array DeclEntry)
    (moduleDocs : Array (String × Option String))
    (deps : Std.HashMap String (Array String)) : IO Unit := do
  let mut byModule : Std.HashMap String (Array DeclEntry) := {}
  for e in entries do
    byModule := byModule.insert e.module ((byModule.getD e.module #[]).push e)
  let mut out := "{\n"
  out := out ++ s!"\"schemaVersion\": 1,\n\"generated\": {generated.compress},\n"
  out := out ++ papersField papers ++ ",\n\"modules\": ["
  let mut firstMod := true
  for (m, doc) in moduleDocs do
    let decls := (byModule.getD m #[]).qsort fun a b =>
      a.line < b.line || (a.line == b.line && a.name < b.name)
    let header := Json.mkObj [("name", toJson m), ("file", toJson (srcFile m.toName)),
      ("doc", optStr doc)]
    -- `header.compress` ends in `}`; reopen it to append the declarations.
    let h := (header.compress.dropEnd 1).toString
    out := out ++ (if firstMod then "\n" else ",\n") ++ h ++ ",\"decls\":["
    firstMod := false
    let mut firstDecl := true
    for e in decls do
      out := out ++ (if firstDecl then "\n" else ",\n") ++
        (declJsonSlim e (deps.getD e.name #[])).compress
      firstDecl := false
    out := out ++ "]}"
  writeFile fullPath (out ++ "\n]}\n")

def generatedJson : IO Json := do
  let commit ← runCmd "git" #["rev-parse", "HEAD"]
  let dirty := !(← runCmd "git" #["status", "--porcelain", "--untracked-files=no"]).isEmpty
  let date ← runCmd "date" #["-u", "+%Y-%m-%dT%H:%M:%SZ"]
  return Json.mkObj [("commit", toJson commit), ("dirty", toJson dirty), ("date", toJson date),
    ("toolchain", toolchainJson)]

unsafe def main : IO UInt32 := do
  let t0 ← IO.monoMsNow
  initSearchPath (← findSysroot)
  let (mods, modProblems) ← builtModules
  let useCache := (← IO.getEnv "RESULTS_INDEX_CACHE").isSome
  let envs ← importEnvironments mods
  let mut entries := #[]
  let mut moduleDocs := #[]
  for (pfx, dir, cp) in libraries do
    let cache := if useCache then some cp else none
    let started ← if useCache then some <$> startMark cp else pure none
    let (es, docs) ← indexEnvs envs pfx dir (cachePath := cache) (started := started)
      (axiomPfx := .anonymous)
    -- `indexEnvs` records files relative to `dir`; make them relative to the project root.
    entries := entries ++ es.map fun e => { e with file := srcFile e.module.toName }
    moduleDocs := moduleDocs ++ docs
  entries := entries.qsort (fun a b => a.name < b.name)
  moduleDocs := moduleDocs.qsort (fun a b => a.1 < b.1)
  let (papers, paperProblems) ← papersJson envs entries
  writeFull (← generatedJson) papers entries moduleDocs (depsOf envs entries)
  let problems := modProblems ++ paperProblems
  IO.eprintln s!"results_index: {mods.size} modules, {envs.size} environment(s), \
    {(← IO.monoMsNow) - t0} ms"
  IO.println s!"results_index: {entries.size} declarations -> {fullPath} \
    ({(← System.FilePath.metadata fullPath).byteSize} bytes)"
  unless problems.isEmpty do
    for p in problems do IO.eprintln s!"results_index: error: {p}"
    IO.eprintln s!"results_index: {problems.size} problem(s); {papersPath} not written"
    return 1
  writePapers papers
  IO.println s!"results_index: {papers.size} papers -> {papersPath} \
    ({(← System.FilePath.metadata papersPath).byteSize} bytes)"
  -- More than one environment means two modules declare the same name (see
  -- `importEnvironments`). The index is still written, but nothing can import both modules,
  -- so `scripts/axcheck.sh --all` fails: rename one of the declarations.
  if envs.size > 1 then
    IO.eprintln s!"results_index: error: {envs.size} environments; two modules declare the same \
      name (see the 'environment already contains' message above). Rename one of them."
    return 1
  return 0
