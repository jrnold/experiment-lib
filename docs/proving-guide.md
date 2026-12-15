# Proving guide for agents

How to turn a paper's results into Lean proofs in this repo, step by step. `AGENTS.md` gives
the process (proof-check note, upstream search, aliases, checks); this file covers the work in
between: drafting statements, following the paper's proof, and what to do when a step won't
go through. Several ideas are adapted from Cameron Freer's `lean4-skills` (MIT,
`github.com/cameronfreer/lean4-skills`), cut down to what fits formalizing papers that come with
proofs.

## 1. Statements first

The statement is the contract. A proof of the wrong statement (a missing hypothesis, the wrong
normalization, the paper's variance rather than the estimator's) passes every check, so the
statement needs its own review.

- Draft every numbered result as a `theorem ... := by sorry` skeleton before proving any of
  them. Get each to elaborate (`lean_diagnostic_messages`), then check it against the paper
  line by line: every hypothesis, quantifier, normalization, and index range.
- Record each hypothesis you add that the paper doesn't state (a measurability or
  integrability side condition, a nondegeneracy assumption) in the proof-check note's
  **Assumption ledger**: the hypothesis, why it's needed, and whether the paper states it,
  implies it, or omits it. A cited result that enters as a hypothesis goes in the same table,
  with its satisfiability witness.
- Once a statement matches the paper, it is fixed while you prove it. If proving shows it is
  wrong, stop and treat that as a finding (section 4): change it only by recording the change
  in the note and the verdict. Never edit a statement just to get a proof through.
- When you edit an existing declaration's proof, leave its docstring alone unless the statement
  or the finding changed.

## 2. Follow the paper's proof

A paper's proof is a plan; use it.

- Transcribe the proof as a skeleton: one `have` (or helper lemma) per displayed equation or
  claimed step, each `sorry`, in the paper's order. Elaborate the skeleton before filling it.
  A step that doesn't elaborate is often the first sign of a gap.
- Give general steps (a textbook inequality, a variance identity, a CLT) their own lemma and
  search upstream for them first (`scripts/find-upstream.py`); keep the paper's own
  computations local.
- Fill steps one at a time, easiest first. Prefer the paper's argument even when another route
  looks shorter, unless the paper's step is wrong; a proof that tracks the paper makes the
  proof-check note easy to verify.

## 3. Closing one goal

For each goal, with the lean-lsp MCP tools:

1. Read the goal (`lean_goal`; `lean_hover_info` for types and coercions).
2. If it isn't obviously routine, run up to three searches: `lean_local_search` (this repo and
   its dependencies), then `lean_leanfinder` or `lean_leansearch` (Mathlib, by meaning), or
   `lean_loogle` (Mathlib, by type pattern).
3. Test two or three candidates in one `lean_multi_attempt` call. A cheap default ladder:
   `rfl`, `simp`, `ring`/`field_simp`, `linarith`/`nlinarith`/`positivity`, `omega`, `exact?`,
   `grind`, `aesop`.
4. Install the shortest candidate that works, then recheck `lean_diagnostic_messages`.
   Suggestion tactics (`exact?`, `apply?`, `simp?`, `rw?`) are probes: replace them with the
   explicit code they print.

Check your work with the lightest tool that answers the question:

| Check | Tool | When |
|-------|------|------|
| One edit | `lean_diagnostic_messages` | after every edit |
| One file | `scripts/lake-locked.sh env lean <file>` | file done; uses built imports only |
| Paper target | `scripts/lake-locked.sh build ExperimentLib.Papers.<Folder>.Paper` | before the axiom check |
| Everything | `scripts/lake-locked.sh build` | shared code changed |

`lake env lean` doesn't rebuild imports: after editing an imported file, rebuild it (or use
`lake-locked.sh lean <file>`, which does) before trusting a file check.

## 4. When a step won't go through

**Triage before trying more tactics.** Name the kind of blocker: definitional unfolding or
simplification, a missing `intro`/`cases`/`constructor`, a missing rewrite, arithmetic or
inequalities, a missing library lemma, a typeclass or coercion problem, or a step too big for
one proof (extract a helper). Then test at most three candidates aimed at that kind.

**You are stuck when** the same goal has failed two or three different approaches, the same
error comes back after two fixes, or two searches for it found nothing. Stop guessing then.

**In a paper, a stuck step may be the paper's error.** That is a result, not a failure:

1. Test the step on small concrete instances: the Python mirror test with exact `Fraction`
   arithmetic, or `decide`/`norm_num` on a finite instance in Lean.
2. If an instance breaks it, prove a counterexample in Lean, named `<result>_counterexample`
   (as in `LuShiFangZhangDing/Examples.lean`), and if you can, a corrected version under its
   own name. Record the finding with its severity in the note.
3. If no instance breaks it, the step is probably true but hard: extract it as a lemma, search
   upstream for it again with the source's own words, or enter it as a hypothesis no stronger
   than the paper's claim (ledger plus witness).

**Hand off with evidence.** A handoff note, a stuck report, or a "not formalized" line in a
proof-check note lists, for each blocked goal: the goal, the searches run (tool and query), the
candidates tried and how each failed, and the counterexample checks done. An agent restarted on
the same blocker without new evidence (a new lemma, a changed statement, a new tool) will fail
the same way; don't relaunch it, change the approach or ask.

## 5. Probability and measure theory pitfalls

Common traps in measure-theoretic proofs, adapted from `lean4-skills`' measure-theory notes.

- **Name the ambient measurable space** (`[mΩ : MeasurableSpace Ω]`) whenever a proof also
  builds a sub-σ-algebra (`MeasurableSpace.comap W mγ`, a filtration level). Otherwise Lean
  may silently use the newer local instance, giving mismatches such as `inst✝ vs mW` or
  timeouts. State ambient facts as `MeasurableSet[mΩ] s`.
- **Conditional expectation:** to use `μ[g|m]`, prefer set-integral facts
  (`setIntegral_condExp`) over proving almost-everywhere identities.
- **Products and indicators:** rewrite `f * Set.indicator s 1` as `Set.indicator s f` and use
  `Integrable.indicator` instead of proving measurability of a product.
- **Local instances:** in a proof, `have`/`let` already register instances; `haveI`/`letI`
  are not needed. Check that synthesis fails before adding one.
- **Finite designs:** for exact results over a finite randomization, consider stating them
  with `Finset.sum` over the assignments rather than a measure, and convert to `∫` only where a
  statement needs it. Check what Causalean's finite designs already use before choosing.

## 6. After it builds

An optional cleanup pass: shorten proofs only where the result still builds, is no slower
(`lean_profile_proof` for a heavy proof), and stays readable next to the paper. Don't golf away
the structure that mirrors the paper's steps.
