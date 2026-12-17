/-
Satisfiability witness for Zigler & Papadogeorgou (arXiv:1807.08660v1) that evaluates Figure 1 on
its own three mappings: in Figure 1(a) zip code `m₁` has one interventional unit, Figure 1(b)
links `m₁` to `p₁` as its block mapping does, and Figure 1(c) is neither partial interference nor
a block mapping.
-/
module

public import ExperimentLib.Papers.ZiglerPapadogeorgou.Mapping

@[expose] public section

open Finset

namespace ExperimentLib
namespace ZP
namespace WitnessApplied

/-- Figure 1 evaluated on its three mappings, derived from the four Figure 1 theorems. -/
theorem fig_1_model :
    (iset Ta 0).card = 1
    ∧ Tb 0 0 = blockMap (![0, 0, 1] : Fin 3 → Fin 2) (![0, 0, 1, 1] : Fin 4 → Fin 2) 0 0
    ∧ ¬ EqOrDisjoint (iset Tc) ∧ iset Tc 0 = {0, 1}
    ∧ ¬ ∃ (cP : Fin 3 → Finset (Fin 3)) (cM : Fin 4 → Finset (Fin 3)), Tc = blockMap cP cM :=
  ⟨Ta_eq_blockMap.1 0, congrFun (congrFun Tb_eq_blockMap 0) 0, not_eqOrDisjoint_Tc.1,
    not_eqOrDisjoint_Tc.2.1, Tc_ne_blockMap⟩

end WitnessApplied
end ZP
end ExperimentLib
