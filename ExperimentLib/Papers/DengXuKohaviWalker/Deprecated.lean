module

public import ExperimentLib.Statistics.DesignBased.Conditional
public import ExperimentLib.Statistics.Regression.ControlVariateSampling

/-!
# Deprecated names

The independent-sampling CUPED layer and the conditional mean moved from
`Papers/DengXuKohaviWalker/{Sampling,ControlVariate}.lean` to
`Statistics/DesignBased/{IIDSampling,Conditional}.lean` and
`Statistics/Regression/ControlVariateSampling.lean` (JRN-688). The old names are kept here as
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

end ExperimentLib.DengXuKohaviWalker
