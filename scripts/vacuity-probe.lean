-- Appended by scripts/axcheck.sh after its imports; not a module of the library.
--
-- `#vacuity_probe c` prints one line `PROBE <c> vacuous=<0|1> seq=<0|1>`.
-- * vacuous=1: specializing every hypothesis `∀ n : ℕ, _` of `c` at `0` and `1`, together with
--   the other hypotheses, lets `linarith`, `simp_all` or `norm_num` prove `False`. Then `c` holds
--   only because its hypotheses are contradictory (for example `0 < M n` and `M n ≤ n` for all
--   `n`, which fail at `n = 0`). A miss proves nothing: the probe sees only contradictions that
--   arithmetic finds at `n = 0` or `n = 1`.
-- * seq=1: the statement is about a sequence. It has a binder of type `ℕ → _`, a hypothesis
--   `∀ n : ℕ, _`, or mentions `Filter.atTop` on `ℕ`. axcheck.sh asks such labels for a
--   `paper_witness`.
open Lean Meta Elab Command in
elab "#vacuity_probe " id:ident : command => do
  let c ← liftCoreM <| realizeGlobalConstNoOverload id
  let info ← getConstInfo c
  let atTopNat := (info.type.find? fun e =>
    e.isAppOf ``Filter.atTop && e.getAppNumArgs ≥ 1 && e.getArg! 0 == mkConst ``Nat).isSome
  liftTermElabM do
    forallTelescope info.type fun xs _ => do
      let goal ← mkFreshExprMVar (mkConst ``False)
      let mut g := goal.mvarId!
      let mut seq := atTopNat
      for x in xs do
        let t ← inferType x
        if let .forallE _ (.const ``Nat []) _ _ := t then
          seq := true
          if (← isProp t) then
            for k in [0, 1] do
              let e := mkApp x (mkNatLit k)
              let (_, g') ← (← g.assert `hspec (← inferType e) e).intro1P
              g := g'
      let tacs : List (TSyntax `tactic) :=
        [← `(tactic| linarith), ← `(tactic| (push_cast at *; linarith)),
         ← `(tactic| (norm_num at *; linarith)), ← `(tactic| (simp_all; done)),
         ← `(tactic| (norm_num at *; done))]
      let mut vac := false
      for tac in tacs do
        unless vac do
          let s ← saveState
          let closed ← tryCatchRuntimeEx
            (do
              let gs ← Term.withoutErrToSorry <| Tactic.run g (Tactic.evalTactic tac)
              let pf ← instantiateMVars (mkMVar g)
              pure (gs.isEmpty && !pf.hasSorry && !pf.hasExprMVar))
            (fun _ => pure false)
          s.restore
          if closed then vac := true
      logInfo m!"PROBE {c} vacuous={if vac then "1" else "0"} seq={if seq then "1" else "0"}"
