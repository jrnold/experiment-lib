/-
Deprecated aliases at the old `ExperimentLib.ParkWager` names of the declarations that moved to
`Statistics/DesignBased/AnonymousInterference/`, `Statistics/DesignBased/Variance.lean` and
`Core/GraphExamples.lean` (JRN-755). Nothing in the library imports this file; it keeps the old
names available to code outside it until the next cleanup.
-/
module

public import ExperimentLib.Statistics.DesignBased.AnonymousInterference.HTCLT
public import ExperimentLib.Statistics.DesignBased.AnonymousInterference.Examples

@[expose] public section

namespace ExperimentLib.ParkWager

@[deprecated (since := "2026-12-17")]
alias ClassF := ExperimentLib.Statistics.DesignBased.AnonymousInterference.ClassF
@[deprecated (since := "2026-12-17")]
alias ClassF.abs_sub_le_of_mem_uIcc :=
  Statistics.DesignBased.AnonymousInterference.ClassF.abs_sub_le_of_mem_uIcc
@[deprecated (since := "2026-12-17")]
alias ClassF.lipschitz :=
  Statistics.DesignBased.AnonymousInterference.ClassF.lipschitz
@[deprecated (since := "2026-12-17")]
alias ClassF.lipschitz_deriv :=
  Statistics.DesignBased.AnonymousInterference.ClassF.lipschitz_deriv
@[deprecated (since := "2026-12-17")]
alias ClassF.taylor_flip :=
  Statistics.DesignBased.AnonymousInterference.ClassF.taylor_flip
@[deprecated (since := "2026-12-17")]
alias ClassF.taylor_sq :=
  Statistics.DesignBased.AnonymousInterference.ClassF.taylor_sq
@[deprecated (since := "2026-12-17")]
alias E_centeredLin := ExperimentLib.Statistics.DesignBased.AnonymousInterference.E_centeredLin
@[deprecated (since := "2026-12-17")]
alias E_flipBound_sq_le :=
  Statistics.DesignBased.AnonymousInterference.E_flipBound_sq_le
@[deprecated (since := "2026-12-17")]
alias E_htPW := ExperimentLib.Statistics.DesignBased.AnonymousInterference.E_htPW
@[deprecated (since := "2026-12-17")]
alias E_pwWeight_sq := ExperimentLib.Statistics.DesignBased.AnonymousInterference.E_pwWeight_sq
@[deprecated (since := "2026-12-17")]
alias E_remHT_sq_le := ExperimentLib.Statistics.DesignBased.AnonymousInterference.E_remHT_sq_le
@[deprecated (since := "2026-12-17")]
alias E_share_sub_sq := ExperimentLib.Statistics.DesignBased.AnonymousInterference.E_share_sub_sq
@[deprecated (since := "2026-12-17")]
alias E_share_sub_sq_le :=
  Statistics.DesignBased.AnonymousInterference.E_share_sub_sq_le
@[deprecated (since := "2026-12-17")]
alias E_sq_le_of_abs_le :=
  Statistics.DesignBased.AnonymousInterference.E_sq_le_of_abs_le
@[deprecated (since := "2026-12-17")]
alias E_sq_lin := ExperimentLib.Statistics.DesignBased.AnonymousInterference.E_sq_lin
@[deprecated (since := "2026-12-17")]
alias OwnFree := ExperimentLib.Statistics.DesignBased.AnonymousInterference.OwnFree
@[deprecated (since := "2026-12-17")]
alias Pr_le_E_sq := ExperimentLib.Statistics.DesignBased.Pr_le_E_sq
@[deprecated (since := "2026-12-17")]
alias TaylorFlip := ExperimentLib.Statistics.DesignBased.AnonymousInterference.TaylorFlip
@[deprecated (since := "2026-12-17")]
alias aCoef := ExperimentLib.Statistics.DesignBased.AnonymousInterference.aCoef
@[deprecated (since := "2026-12-17")]
alias abs_aCoef_le := ExperimentLib.Statistics.DesignBased.AnonymousInterference.abs_aCoef_le
@[deprecated (since := "2026-12-17")]
alias abs_ind_sub_ind_le :=
  Statistics.DesignBased.AnonymousInterference.abs_ind_sub_ind_le
@[deprecated (since := "2026-12-17")]
alias abs_psi_le := ExperimentLib.Statistics.DesignBased.AnonymousInterference.abs_psi_le
@[deprecated (since := "2026-12-17")]
alias abs_pwWeight_le := ExperimentLib.Statistics.DesignBased.AnonymousInterference.abs_pwWeight_le
@[deprecated (since := "2026-12-17")]
alias abs_rPart_le := ExperimentLib.Statistics.DesignBased.AnonymousInterference.abs_rPart_le
@[deprecated (since := "2026-12-17")]
alias add_pow_four_le := ExperimentLib.Statistics.DesignBased.AnonymousInterference.add_pow_four_le
@[deprecated (since := "2026-12-17")]
alias adePW := ExperimentLib.Statistics.DesignBased.AnonymousInterference.adePW
@[deprecated (since := "2026-12-17")]
alias adePW_eq_ade := ExperimentLib.Statistics.DesignBased.AnonymousInterference.adePW_eq_ade
@[deprecated (since := "2026-12-17")]
alias anonOutcome := ExperimentLib.Statistics.DesignBased.AnonymousInterference.anonOutcome
@[deprecated (since := "2026-12-17")]
alias bern := ExperimentLib.Statistics.DesignBased.AnonymousInterference.bern
@[deprecated (since := "2026-12-17")] alias card_complete := ExperimentLib.Graph.card_N_complete
@[deprecated (since := "2026-12-17")]
alias centeredLin := ExperimentLib.Statistics.DesignBased.AnonymousInterference.centeredLin
@[deprecated (since := "2026-12-17")] alias complete := ExperimentLib.Graph.complete
@[deprecated (since := "2026-12-17")]
alias crossTerm := ExperimentLib.Statistics.DesignBased.AnonymousInterference.crossTerm
@[deprecated (since := "2026-12-17")]
alias degC_eq_card := ExperimentLib.Statistics.DesignBased.AnonymousInterference.degC_eq_card
@[deprecated (since := "2026-12-17")]
alias flipBound := ExperimentLib.Statistics.DesignBased.AnonymousInterference.flipBound
@[deprecated (since := "2026-12-17")]
alias flip_le := ExperimentLib.Statistics.DesignBased.AnonymousInterference.flip_le
@[deprecated (since := "2026-12-17")]
alias gamma := ExperimentLib.Statistics.DesignBased.AnonymousInterference.gamma
@[deprecated (since := "2026-12-17")]
alias gamma_eq_inter := ExperimentLib.Statistics.DesignBased.AnonymousInterference.gamma_eq_inter
@[deprecated (since := "2026-12-17")]
alias hajekPW := ExperimentLib.Statistics.DesignBased.AnonymousInterference.hajekPW
@[deprecated (since := "2026-12-17")]
alias hajekPW_eq_hajekMeanObs :=
  Statistics.DesignBased.AnonymousInterference.hajekPW_eq_hajekMeanObs
@[deprecated (since := "2026-12-17")]
alias htPW := ExperimentLib.Statistics.DesignBased.AnonymousInterference.htPW
@[deprecated (since := "2026-12-17")]
alias htPW_decomp := ExperimentLib.Statistics.DesignBased.AnonymousInterference.htPW_decomp
@[deprecated (since := "2026-12-17")]
alias htPW_eq := ExperimentLib.Statistics.DesignBased.AnonymousInterference.htPW_eq
@[deprecated (since := "2026-12-17")]
alias htPW_eq_pw := ExperimentLib.Statistics.DesignBased.AnonymousInterference.htPW_eq_pw
@[deprecated (since := "2026-12-17")]
alias htPW_unbiased := ExperimentLib.Statistics.DesignBased.AnonymousInterference.htPW_unbiased
@[deprecated (since := "2026-12-17")]
alias htPW_unbiased_of_ownFree :=
  Statistics.DesignBased.AnonymousInterference.htPW_unbiased_of_ownFree
@[deprecated (since := "2026-12-17")]
alias interpret_d :=
  Statistics.DesignBased.AnonymousInterference.sum_sq_le_of_sum_pow_four_le
@[deprecated (since := "2026-12-17")]
alias interpret_de :=
  Statistics.DesignBased.AnonymousInterference.sum_degC_le_of_sum_pow_four_le
@[deprecated (since := "2026-12-17")]
alias interpret_e :=
  Statistics.DesignBased.AnonymousInterference.sum_le_of_sum_pow_four_le
@[deprecated (since := "2026-12-17")]
alias linArray := ExperimentLib.Statistics.DesignBased.AnonymousInterference.linArray
@[deprecated (since := "2026-12-17")]
alias linArray_fin := ExperimentLib.Statistics.DesignBased.AnonymousInterference.linArray_fin
@[deprecated (since := "2026-12-17")]
alias linHT := ExperimentLib.Statistics.DesignBased.AnonymousInterference.linHT
@[deprecated (since := "2026-12-17")]
alias n_E_remHT_sq_le := ExperimentLib.Statistics.DesignBased.AnonymousInterference.n_E_remHT_sq_le
@[deprecated (since := "2026-12-17")]
alias nbrCoef := ExperimentLib.Statistics.DesignBased.AnonymousInterference.nbrCoef
@[deprecated (since := "2026-12-17")]
alias ne_of_mem_N := ExperimentLib.Statistics.DesignBased.AnonymousInterference.ne_of_mem_N
@[deprecated (since := "2026-12-17")]
alias psi := ExperimentLib.Statistics.DesignBased.AnonymousInterference.psi
@[deprecated (since := "2026-12-17")]
alias pwWeight := ExperimentLib.Statistics.DesignBased.AnonymousInterference.pwWeight
@[deprecated (since := "2026-12-17")]
alias pwWeight_mul := ExperimentLib.Statistics.DesignBased.AnonymousInterference.pwWeight_mul
@[deprecated (since := "2026-12-17")]
alias qPart := ExperimentLib.Statistics.DesignBased.AnonymousInterference.qPart
@[deprecated (since := "2026-12-17")]
alias rPart := ExperimentLib.Statistics.DesignBased.AnonymousInterference.rPart
@[deprecated (since := "2026-12-17")]
alias remHT := ExperimentLib.Statistics.DesignBased.AnonymousInterference.remHT
@[deprecated (since := "2026-12-17")]
alias rem_rate := ExperimentLib.Statistics.DesignBased.AnonymousInterference.rem_rate
@[deprecated (since := "2026-12-17")]
alias share := ExperimentLib.Statistics.DesignBased.AnonymousInterference.share
@[deprecated (since := "2026-12-17")]
alias share_local_flip :=
  Statistics.DesignBased.AnonymousInterference.share_local_flip
@[deprecated (since := "2026-12-17")]
alias share_mem_Icc := ExperimentLib.Statistics.DesignBased.AnonymousInterference.share_mem_Icc
@[deprecated (since := "2026-12-17")]
alias share_ownFree := ExperimentLib.Statistics.DesignBased.AnonymousInterference.share_ownFree
@[deprecated (since := "2026-12-17")]
alias share_sub := ExperimentLib.Statistics.DesignBased.AnonymousInterference.share_sub
@[deprecated (since := "2026-12-17")]
alias share_sub_update :=
  Statistics.DesignBased.AnonymousInterference.share_sub_update
@[deprecated (since := "2026-12-17")]
alias share_update_of_not_mem :=
  Statistics.DesignBased.AnonymousInterference.share_update_of_not_mem
@[deprecated (since := "2026-12-17")]
alias sqrt_sqrt_eq_rpow :=
  Statistics.DesignBased.AnonymousInterference.sqrt_sqrt_eq_rpow
@[deprecated (since := "2026-12-17")]
alias sum_gamma_eq := ExperimentLib.Statistics.DesignBased.AnonymousInterference.sum_gamma_eq
@[deprecated (since := "2026-12-17")]
alias sum_gamma_le := ExperimentLib.Statistics.DesignBased.AnonymousInterference.sum_gamma_le
@[deprecated (since := "2026-12-17")]
alias sum_linArray := ExperimentLib.Statistics.DesignBased.AnonymousInterference.sum_linArray
@[deprecated (since := "2026-12-17")]
alias sum_psi_four_le := ExperimentLib.Statistics.DesignBased.AnonymousInterference.sum_psi_four_le
@[deprecated (since := "2026-12-17")]
alias taylorFlip_of_classF :=
  Statistics.DesignBased.AnonymousInterference.taylorFlip_of_classF
@[deprecated (since := "2026-12-17")]
alias taylorRem := ExperimentLib.Statistics.DesignBased.AnonymousInterference.taylorRem
@[deprecated (since := "2026-12-17")]
alias taylorTerm := ExperimentLib.Statistics.DesignBased.AnonymousInterference.taylorTerm
@[deprecated (since := "2026-12-17")]
alias tendstoInDistribution_htPW_of_var :=
  Statistics.DesignBased.AnonymousInterference.tendstoInDistribution_htPW_of_var
@[deprecated (since := "2026-12-17")]
alias tendstoInDistribution_of_linear :=
  Statistics.DesignBased.AnonymousInterference.tendstoInDistribution_of_linear
@[deprecated (since := "2026-12-17")]
alias thm1_ht_of_var :=
  Statistics.DesignBased.AnonymousInterference.tendstoInDistribution_htPW_of_var
@[deprecated (since := "2026-12-17")]
alias var_centeredLin := ExperimentLib.Statistics.DesignBased.AnonymousInterference.var_centeredLin

end ExperimentLib.ParkWager

namespace ExperimentLib.ParkWager.Witness

@[deprecated (since := "2026-12-17")]
alias wf :=
  Statistics.DesignBased.AnonymousInterference.shareOutcome
@[deprecated (since := "2026-12-17")]
alias wf' :=
  Statistics.DesignBased.AnonymousInterference.shareOutcomeDeriv
@[deprecated (since := "2026-12-17")]
alias wf'' :=
  Statistics.DesignBased.AnonymousInterference.shareOutcomeDeriv2
@[deprecated (since := "2026-12-17")]
alias wf_classF :=
  Statistics.DesignBased.AnonymousInterference.shareOutcome_classF
@[deprecated (since := "2026-12-17")]
alias psi_complete :=
  Statistics.DesignBased.AnonymousInterference.psi_complete_shareOutcome
@[deprecated (since := "2026-12-17")]
alias card_N_complete :=
  Graph.card_N_complete_fin

end ExperimentLib.ParkWager.Witness
