module

public import ExperimentLib.Statistics.DesignBased.Conditional
public import ExperimentLib.Statistics.Regression.ControlVariatePopulation
public import ExperimentLib.Statistics.Regression.ControlVariateSampling

/-!
# Deprecated names

The independent-sampling CUPED layer and the conditional mean moved from
`Papers/DengXuKohaviWalker/{Sampling,ControlVariate}.lean` to
`Statistics/DesignBased/{IIDSampling,Conditional}.lean` and
`Statistics/Regression/ControlVariateSampling.lean` (JRN-688), and the samples and two-arm moments
of `Papers/DengXuKohaviWalker/Population.lean` moved to
`Statistics/Regression/ControlVariatePopulation.lean` (JRN-714). The old names are kept here as
deprecated aliases. No file in the library imports this one.
-/

@[expose] public section

namespace ExperimentLib.DengXuKohaviWalker

@[deprecated (since := "2026-12-13")]
alias iidDesign := ExperimentLib.Statistics.DesignBased.iidDesign
@[deprecated (since := "2026-12-13")]
alias sampleMean := ExperimentLib.Statistics.DesignBased.sampleMean
@[deprecated (since := "2026-12-13")]
alias sampleMean_cv := ExperimentLib.Statistics.DesignBased.sampleMean_cv
@[deprecated (since := "2026-12-13")]
alias E_sampleMean := ExperimentLib.Statistics.DesignBased.E_sampleMean
@[deprecated (since := "2026-12-13")]
alias Var_sampleMean := ExperimentLib.Statistics.DesignBased.Var_sampleMean
@[deprecated (since := "2026-12-13")]
alias expDesign := ExperimentLib.Statistics.DesignBased.expDesign
@[deprecated (since := "2026-12-13")]
alias meanT := ExperimentLib.Statistics.DesignBased.meanT
@[deprecated (since := "2026-12-13")]
alias meanC := ExperimentLib.Statistics.DesignBased.meanC
@[deprecated (since := "2026-12-13")]
alias meanT_cv := ExperimentLib.Statistics.DesignBased.meanT_cv
@[deprecated (since := "2026-12-13")]
alias meanC_cv := ExperimentLib.Statistics.DesignBased.meanC_cv
@[deprecated (since := "2026-12-13")]
alias E_meanT := ExperimentLib.Statistics.DesignBased.E_meanT
@[deprecated (since := "2026-12-13")]
alias E_meanC := ExperimentLib.Statistics.DesignBased.E_meanC
@[deprecated (since := "2026-12-13")]
alias condMean := ExperimentLib.Statistics.DesignBased.condMean
@[deprecated (since := "2026-12-13")]
alias fiber_resid := ExperimentLib.Statistics.DesignBased.fiber_resid
@[deprecated (since := "2026-12-13")]
alias E_resid_mul := ExperimentLib.Statistics.DesignBased.E_resid_mul
@[deprecated (since := "2026-12-13")]
alias E_resid := ExperimentLib.Statistics.DesignBased.E_resid
@[deprecated (since := "2026-12-13")]
alias Cov_resid := ExperimentLib.Statistics.DesignBased.Cov_resid
@[deprecated (since := "2026-12-13")]
alias Var_sub_fun := ExperimentLib.Statistics.DesignBased.Var_sub_fun
@[deprecated (since := "2026-12-13")]
alias condMean_optimal := ExperimentLib.Statistics.DesignBased.condMean_optimal
@[deprecated (since := "2026-12-13")]
alias yCV := ExperimentLib.Statistics.Regression.yCV
@[deprecated (since := "2026-12-13")]
alias E_yCV := ExperimentLib.Statistics.Regression.E_yCV
@[deprecated (since := "2026-12-13")]
alias Var_yCV := ExperimentLib.Statistics.Regression.Var_yCV
@[deprecated (since := "2026-12-13")]
alias Var_yCV_opt := ExperimentLib.Statistics.Regression.Var_yCV_opt
@[deprecated (since := "2026-12-13")]
alias deltaCV := ExperimentLib.Statistics.Regression.deltaCV
@[deprecated (since := "2026-12-13")]
alias E_deltaCV := ExperimentLib.Statistics.Regression.E_deltaCV
@[deprecated (since := "2026-12-13")]
alias deltaCV_unbiased := ExperimentLib.Statistics.Regression.deltaCV_unbiased
@[deprecated (since := "2026-12-13")]
alias deltaCV_eq_lin := ExperimentLib.Statistics.Regression.deltaCV_eq_lin
@[deprecated (since := "2026-12-13")]
alias Var_deltaCV := ExperimentLib.Statistics.Regression.Var_deltaCV
@[deprecated (since := "2026-12-13")]
alias deltaX := ExperimentLib.Statistics.Regression.deltaX
@[deprecated (since := "2026-12-13")]
alias deltaCV_eq_sub := ExperimentLib.Statistics.Regression.deltaCV_eq_sub
@[deprecated (since := "2026-12-13")]
alias deltaCV_opt := ExperimentLib.Statistics.Regression.deltaCV_opt
@[deprecated (since := "2026-12-13")]
alias thetaStar_delta_eq := ExperimentLib.Statistics.Regression.thetaStar_delta_eq
@[deprecated (since := "2026-12-13")]
alias deltaCV_opt_equal := ExperimentLib.Statistics.Regression.deltaCV_opt_equal

/-! ### Moved to `Statistics/Regression/ControlVariatePopulation.lean` -/

@[deprecated (since := "2026-12-24")]
alias Population.IsSample :=
  ExperimentLib.Statistics.Regression.Population.IsSample
@[deprecated (since := "2026-12-24")]
alias Population.IsSample.comp :=
  ExperimentLib.Statistics.Regression.Population.IsSample.comp
@[deprecated (since := "2026-12-24")]
alias Population.avg :=
  ExperimentLib.Statistics.Regression.Population.avg
@[deprecated (since := "2026-12-24")]
alias Population.avg_sub_mul :=
  ExperimentLib.Statistics.Regression.Population.avg_sub_mul
@[deprecated (since := "2026-12-24")]
alias Population.avg_sub :=
  ExperimentLib.Statistics.Regression.Population.avg_sub
@[deprecated (since := "2026-12-24")]
alias Population.integrable_avg :=
  ExperimentLib.Statistics.Regression.Population.integrable_avg
@[deprecated (since := "2026-12-24")]
alias Population.memLp_avg :=
  ExperimentLib.Statistics.Regression.Population.memLp_avg
@[deprecated (since := "2026-12-24")]
alias Population.integral_avg :=
  ExperimentLib.Statistics.Regression.Population.integral_avg
@[deprecated (since := "2026-12-24")]
alias Population.variance_avg :=
  ExperimentLib.Statistics.Regression.Population.variance_avg
@[deprecated (since := "2026-12-24")]
alias Population.cvCoef :=
  ExperimentLib.Statistics.Regression.Population.cvCoef
@[deprecated (since := "2026-12-24")]
alias Population.memLp_sub_mul :=
  ExperimentLib.Statistics.Regression.Population.memLp_sub_mul
@[deprecated (since := "2026-12-24")]
alias Population.variance_sub_mul :=
  ExperimentLib.Statistics.Regression.Population.variance_sub_mul
@[deprecated (since := "2026-12-24")]
alias Population.variance_sub_mul_lt_iff :=
  ExperimentLib.Statistics.Regression.Population.variance_sub_mul_lt_iff
@[deprecated (since := "2026-12-24")]
alias Population.variance_sub_mul_eq_sq :=
  ExperimentLib.Statistics.Regression.Population.variance_sub_mul_eq_sq
@[deprecated (since := "2026-12-24")]
alias Population.pearsonCorr_sq_mul :=
  ExperimentLib.Statistics.Regression.Population.pearsonCorr_sq_mul
@[deprecated (since := "2026-12-24")]
alias Population.variance_sub_cvCoef :=
  ExperimentLib.Statistics.Regression.Population.variance_sub_cvCoef
@[deprecated (since := "2026-12-24")]
alias Population.IsSample.sub_mul :=
  ExperimentLib.Statistics.Regression.Population.IsSample.sub_mul
@[deprecated (since := "2026-12-24")]
alias Population.IsSample.fst :=
  ExperimentLib.Statistics.Regression.Population.IsSample.fst
@[deprecated (since := "2026-12-24")]
alias Population.IsSample.snd :=
  ExperimentLib.Statistics.Regression.Population.IsSample.snd
@[deprecated (since := "2026-12-24")]
alias Population.IsTwoArmSample :=
  ExperimentLib.Statistics.Regression.Population.IsTwoArmSample
@[deprecated (since := "2026-12-24")]
alias Population.IsTwoArmSample.comp :=
  ExperimentLib.Statistics.Regression.Population.IsTwoArmSample.comp
@[deprecated (since := "2026-12-24")]
alias Population.delta :=
  ExperimentLib.Statistics.Regression.Population.delta
@[deprecated (since := "2026-12-24")]
alias Population.deltaCv :=
  ExperimentLib.Statistics.Regression.Population.deltaCv
@[deprecated (since := "2026-12-24")]
alias Population.integral_delta :=
  ExperimentLib.Statistics.Regression.Population.integral_delta
@[deprecated (since := "2026-12-24")]
alias Population.deltaCv_eq_sub :=
  ExperimentLib.Statistics.Regression.Population.deltaCv_eq_sub
@[deprecated (since := "2026-12-24")]
alias Population.deltaCv_eq_delta :=
  ExperimentLib.Statistics.Regression.Population.deltaCv_eq_delta
@[deprecated (since := "2026-12-24")]
alias Population.IsPairedSample :=
  ExperimentLib.Statistics.Regression.Population.IsPairedSample
@[deprecated (since := "2026-12-24")]
alias Population.IsPairedSample.sub_mul :=
  ExperimentLib.Statistics.Regression.Population.IsPairedSample.sub_mul
@[deprecated (since := "2026-12-24")]
alias Population.IsPairedSample.fst :=
  ExperimentLib.Statistics.Regression.Population.IsPairedSample.fst
@[deprecated (since := "2026-12-24")]
alias Population.IsPairedSample.snd :=
  ExperimentLib.Statistics.Regression.Population.IsPairedSample.snd
@[deprecated (since := "2026-12-24")]
alias Population.integral_deltaCv :=
  ExperimentLib.Statistics.Regression.Population.integral_deltaCv
@[deprecated (since := "2026-12-24")]
alias Population.variance_delta :=
  ExperimentLib.Statistics.Regression.Population.variance_delta
@[deprecated (since := "2026-12-24")]
alias Population.variance_deltaCv :=
  ExperimentLib.Statistics.Regression.Population.variance_deltaCv
@[deprecated (since := "2026-12-24")]
alias Population.memLp_delta :=
  ExperimentLib.Statistics.Regression.Population.memLp_delta
@[deprecated (since := "2026-12-24")]
alias Population.covariance_delta :=
  ExperimentLib.Statistics.Regression.Population.covariance_delta
@[deprecated (since := "2026-12-24")]
alias Population.cvCoef_delta :=
  ExperimentLib.Statistics.Regression.Population.cvCoef_delta
@[deprecated (since := "2026-12-24")]
alias Population.variance_deltaCv_opt :=
  ExperimentLib.Statistics.Regression.Population.variance_deltaCv_opt
@[deprecated (since := "2026-12-24")]
alias Population.isSample_pi :=
  ExperimentLib.Statistics.Regression.Population.isSample_pi
@[deprecated (since := "2026-12-24")]
alias Population.isTwoArmSample_pi :=
  ExperimentLib.Statistics.Regression.Population.isTwoArmSample_pi

end ExperimentLib.DengXuKohaviWalker
