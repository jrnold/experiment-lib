# Vendored Causalean subset

85 modules of [Causalean](https://github.com/Jiyuan-Tan/CausalSmith): the 47 that
`NetworkInterference` imports, directly or transitively, and 38 more for M/Z-estimation and
the CLTs (2026-12-10 entries below), all copied from commit
`176974158fbbdd62b709ba138d9bdcd3140acad3` with module names unchanged. Causalean is
Apache-2.0 (`LICENSE`; attribution in `NOTICE`).

`Mathlib/Probability/SteinMethod/Rinott.lean` is an 86th module, copied from PaperLib and not from
Causalean (2026-12-21 entry below).

Why vendored: upstream Causalean targets Lean v4.33, and this project moves to Lean v4.36 to
depend on PaperLib, which allows only one Mathlib. Only this subset is ported.

Changes from upstream are listed here as they are made:

- 2026-12-09: copied unmodified.
- 2026-12-09, port to Lean v4.36 / Mathlib v4.36.0 (no statement changed):
  - Mathlib renames: `Measure.finset_sum_apply` → `Measure.finsetSum_apply`,
    `integral_finset_sum[_measure]` → `integral_finsetSum[_measure]`,
    `measurable_pi_lambda _ h` → `Measurable.of_eval h`.
  - `Measure.isProbabilityMeasure_map` is gone (the image of a probability measure is now one
    by instance): replaced by `inferInstance` in `SteinMethod/CLT.lean`.
  - `SteinMethod/DependencyCLT.lean`: added `import Mathlib.MeasureTheory.Order.Group.Lattice`
    for `Measurable.abs`.
  - `Stat/Limit/StochasticOrder.lean`: `hω.le` → `le_of_lt hω` (set-builder membership no longer
    unfolds for dot notation).
- 2026-12-09, PaperLib replaces a duplicate (no statement changed):
  - Deleted `Mathlib/Probability/CovarianceCauchySchwarz.lean`
    (`Causalean.Mathlib.covariance_sq_le_variance_mul`, `abs_covariance_le_sqrt_mul`).
    `Stat/FiniteDesign/MeasureBridge.lean` (`FiniteDesign.abs_Cov_le`) now uses PaperLib's
    `ProbabilityTheory.abs_covariance_le_sqrt_variance_mul`
    (`PaperLib/Statistics/Dependence/Correlation.lean`) and imports
    `Mathlib.Probability.Moments.Variance` directly.
- 2026-12-09, PaperLib's Stein-method theorems replace the hand-rolled Stein machinery
  (public statements kept; see below for removed lemmas):
  - Deleted `Mathlib/Probability/SteinMethod/{Solution,Bounds_Part1,Bounds_Part2,Bounds}.lean`
    (the Stein solution `steinSol` and its derivative bounds).
  - `SteinMethod/DependencyCLT.lean`: now only `depSum` and `nbhdSum`; removed
    `stein_local_dependence_bound`, `abs_integral_mul_le_sqrt`, `steinSol_deriv_continuous`,
    `steinSol_taylor_right`.
  - `SteinMethod/CLT.lean`: `stein_cdf_clt` (same statement) is now proved from PaperLib's
    Chen–Goldstein–Shao bound `wassersteinEDist_one_localDependence_variance_le_of_bdd` and
    `abs_cdf_sub_gaussianReal_zero_one_le_two_mul_sqrt_wasserstein`
    (`PaperLib/Probability/SteinMethod/LocalDependence.lean`); removed
    `cdf_tendsto_of_charFun_tendsto`, `charFun_map_eq_cos_sin`, `stein_expect_tendsto`.
  - `SteinMethod/DepGraphCLT.lean`: `DepGraph`, `nbhd` and `sum_E_nbhd_sq_le` unchanged. Added the
    adapter `DepGraph.toSimpleGraph` / `DepGraph.isStrongDependencyGraph` (adjacency
    `a ≠ b ∧ G a b`) to PaperLib's `IsStrongDependencyGraph`, `DepGraph.ncard_neighborSet_lt`,
    the one-sample Rinott bound `DepGraph.abs_map_depSum_Iic_sub_le`,
    `tendsto_zero_of_pow_tendsto_zero`, and `stein_cdf_clt_of_depGraph_rinott`.
    `stein_cdf_clt_of_depGraph` (same statement) is now a corollary of Rinott's theorem
    `IsStrongDependencyGraph.abs_measureReal_sum_sub_cdf_gaussianReal_le`
    (`PaperLib/Probability/SteinMethod/DependencyGraph/Rinott.lean`). Removed
    `measurable_locProd`, `abs_locProd_le`, `indepFun_leaveOut`, `cov_mul_nbhd_eq_zero`,
    `memLp_locProd`, `abs_cov_locProd_le`, `var_nbhd_prod_le`.
- 2026-12-09, PaperLib's standard normal replaces a duplicate (no statement changed):
  - Deleted `Mathlib/Probability/StdNormalCDF.lean` (`Causalean.Mathlib.stdNormalPDF`,
    `stdNormalCDF`, `probit` and their lemmas). PaperLib's `ProbabilityTheory.stdNormalPDF`,
    `stdNormalCDF` and `stdNormalQuantile`
    (`PaperLib/Probability/Distributions/StdNormal/Basic.lean`) have the same definitions.
    The lemmas map as `stdNormalCDF_monotone` → `monotone_stdNormalCDF`, `_strictMono` →
    `strictMono_stdNormalCDF`, `_continuous` → `continuous_stdNormalCDF`,
    `_tendsto_atBot`/`_atTop` → `tendsto_stdNormalCDF_atBot`/`_atTop`, `stdNormalCDF_probit` →
    `stdNormalCDF_stdNormalQuantile`, `probit_stdNormalCDF` → `stdNormalQuantile_stdNormalCDF`;
    `stdNormalCDF_neg`, `_nonneg`, `_le_one`, `_pos`, `_lt_one` keep their names. The helpers
    `cdf_neg_of_map_neg` and `cdf_continuous_of_noAtoms` had no users and are gone.
  - `Experimentation/DesignBased/GaussianCDF.lean`: `stdNormalCdf` keeps its `.real (Iic t)`
    definition (three CLT proofs unfold it by `rfl`); `stdNormalCdf_eq` now targets
    `ProbabilityTheory.stdNormalCDF`, and the forwarded lemmas use PaperLib's.
- 2026-12-10 (JRN-646): added the M/Z-estimation and CLT modules
  `Stat.MEstimation.{SmoothZEstimator, SmoothZEstimatorSampleFn, ExtremumConsistency,
  ZEstimatorCLT, InfluenceFunction}` and `Stat.CLT.{MultivariateCLT, Lindeberg,
  AsymptoticLinearityVec}` with everything they import from `Causalean.*`, copied from the same
  commit (39 modules, 9,546 lines including one later deleted as a duplicate, below; the 38 kept total 9,362 lines). The 38 kept:
  - `Mathlib.Analysis.InnerProductSpace.PosDef.Sqrt`,
    `Mathlib.MeasureTheory.Function.LpSeminorm.Measurable`,
    `Mathlib.Probability.ConvergenceInDistribution`,
    `Mathlib.Probability.IdentDistrib.CenteredSum`;
  - `Stat.CLT.{AsymptoticLinearity, AsymptoticLinearityVec, GaussianCharFunBridge,
    GaussianLimit, Lindeberg, Martingale.ConditionalTaylor, Martingale.ExponentialBounds,
    MultivariateCLT, SampleFnEstimator, SecondMomentOperator, VectorWLLN}`;
  - `Stat.EmpiricalProcess.{Basic, CrossFitRate, Equicontinuity.Modulus,
    Equicontinuity.Process, Equicontinuity.SecondMoment, Equicontinuity.StochEquicont,
    GlivenkoCantelli, MEstimatorConsistency}`;
  - `Stat.Limit.{ContinuousMapping, Convergence, ConvergenceVec, QuadraticForm, WLLN}`;
  - `Stat.MEstimation.{EmpiricalExpansion, ExtremumConsistency, InfluenceFunction, SmoothTaylor,
    SmoothZEstimator, SmoothZEstimatorSampleFn, ZEstimator, ZEstimatorCLT, ZEstimatorRate}`;
  - `Stat.Sample`.
- 2026-12-10, port of those modules to Lean v4.36 / Mathlib v4.36.0 (no statement changed
  except in `LpSeminorm/Measurable.lean`, below):
  - Mathlib renames: `memLp_finset_sum` → `memLp_finsetSum`, `integral_finset_sum` →
    `integral_finsetSum`, `integrable_finset_sum` → `integrable_finsetSum`,
    `lintegral_finset_sum` → `lintegral_finsetSum`, `tendsto_finset_sum` → `tendsto_finsetSum`,
    `eLpNorm_eq_lintegral_rpow_enorm_toReal` → `eLpNorm_eq_lintegral_rpow_eNorm_toReal`.
  - `Measure.isProbabilityMeasure_map` is gone: every use (in `Stat/Limit/{Convergence,
    ConvergenceVec, QuadraticForm}`, `Stat/CLT/{AsymptoticLinearity, AsymptoticLinearityVec,
    GaussianLimit, Lindeberg, MultivariateCLT, SampleFnEstimator}` and
    `Stat/MEstimation/{SmoothZEstimator, SmoothZEstimatorSampleFn, ZEstimatorCLT,
    ZEstimatorRate}`) is now `inferInstance`. Where the instance proof sits inside a statement
    (the `⟨μ.map f, _⟩ : ProbabilityMeasure _` terms), only that proof term changed. The
    `@Measure.isProbabilityMeasure_map … S.indep.isProbabilityMeasure _ h` terms in
    `AsymptoticLinearityVec` and `MultivariateCLT` became
    `(haveI : IsProbabilityMeasure μ := S.indep.isProbabilityMeasure; inferInstance)`, and in
    `Lindeberg` the instance on `scaledRowMeasure R n` is
    `show IsProbabilityMeasure ((R n).map _) from inferInstance`.
  - `ProbabilityMeasure.map` now takes the map itself, not an `AEMeasurable` proof:
    `ConvergenceInDistribution.lean` (`map_mul_eq_map_prod_dirac`, `tendsto_map_mul_of_tendsto`)
    now writes `ν.map (fun x : ℝ => c * x)` for `ν.map (h : AEMeasurable (fun x : ℝ => c * x) ν)`.
    The measures are the same.
  - Set-builder membership no longer unfolds for dot notation or `le_of_lt`:
    `Stat/CLT/Lindeberg.lean` and `Stat/EmpiricalProcess/CrossFitRate.lean` (`IsBigOp.of_abs_le`)
    rewrite with `Set.mem_ofPred_eq` first.
  - `Stat/CLT/Lindeberg.lean`: `measurable_id.abs` → `continuous_abs.measurable`.
  - `Mathlib/MeasureTheory/Function/LpSeminorm/Measurable.lean`: Mathlib now defines
    `eLpNorm f p μ = ∞` when `f` is not a.e. strongly measurable, so `ω ↦ eLpNorm (g ω) p P` is no
    longer measurable for every `E` with only `[TopologicalSpace E] [ContinuousENorm E]
    [OpensMeasurableSpace E]`. **Statement change:** the four lemmas
    `measurable_eLpNorm_toReal_of_uncurry[_of_factor]` and their deprecated `_two_` spellings
    gain `[TopologicalSpace.PseudoMetrizableSpace E] [SecondCountableTopology E]`, from which each
    section `g ω` is a.e. strongly measurable (`Measurable.aestronglyMeasurable`). The only user,
    `CenteredSum.lean`, has `E = ℝ`.
- 2026-12-10, Mathlib replaces a duplicate:
  - Deleted `Mathlib/StandardGaussian.lean`. Its `Causalean.Mathlib.stdGaussian` was defined as
    Mathlib's `ProbabilityTheory.stdGaussian`, and its lemmas were deprecated wrappers of
    Mathlib's or unused here (`piGaussian`, `memLp_eval`, `integral_id_map_equiv`,
    `stdGaussian_map_normSq_eq_pi`, `onb`, `euclideanStdGaussian`).
  - `Stat/CLT/GaussianLimit.lean`: `gaussianLimit` is now `(ProbabilityTheory.stdGaussian E).map …`
    (the same measure); `stdGaussian_mean` → `ProbabilityTheory.integral_id_stdGaussian`,
    `Causalean.Mathlib.covarianceBilin_stdGaussian` → `ProbabilityTheory.covarianceBilin_stdGaussian`
    (stated with `innerSL`, so the proof adds `innerSL_apply_apply`). Replaced
    `import Causalean.Mathlib.StandardGaussian` with
    `import Mathlib.Probability.Distributions.Gaussian.{Fernique, Multivariate}`.
  - Checked and kept: `Stat/CLT/Lindeberg.lean` is a triangular-array (row-varying law) CLT, not
    Mathlib's i.i.d. `tendstoInDistribution_inv_sqrt_mul_sum_sub`; `Stat/CLT/MultivariateCLT.lean`
    already proves its Cramér–Wold step from Mathlib's Lévy continuity theorem and states it for
    Causalean's `Tendsto_dist_vec`; `ConvergenceInDistribution.lean`'s deterministic-scalar
    Slutsky lemmas are proved from Mathlib's `continuous_comp_prodMk_of_tendstoInMeasure_const`,
    and a search of Mathlib and PaperLib found no equivalent statement.
- 2026-12-16, forward-compatibility with Mathlib v4.37.0 (no statement changed):
  - `Stat/Limit/Modes.lean` (`tendstoInLaw_iff_boundedContinuous`,
    `TendstoInLaw.tendstoInProbability_const`): Mathlib v4.37.0 writes the laws in
    `TendstoInDistribution` with `Measure.toProbabilityMeasure`, so the three `simpa only` calls
    also unfold `Measure.coe_toProbabilityMeasure`. The proofs still build on v4.37.0-rc1.
- 2026-12-21, Lean, Mathlib and PaperLib v4.37.0 (no statement changed):
  - `Stat/Limit/Convergence.lean` and `Stat/Limit/ConvergenceVec.lean`: the seven `simpa only`
    calls that convert between laws also unfold `Measure.toProbabilityMeasure`.
  - `Stat/CLT/AsymptoticLinearityVec.lean` (`tendsto_dist_vec_of_normalizedSum`): the helper
    `hQid` is stated with `Measure.toProbabilityMeasure`.
  - Added `Mathlib/Probability/SteinMethod/Rinott.lean`, a copy of PaperLib v4.36.0's
    `PaperLib/Probability/SteinMethod/DependencyGraph/Rinott.lean`, which PaperLib removed in
    v4.37.0. `SteinMethod/DepGraphCLT.lean` imports it in place of the PaperLib module.

## Also vendored

- `tools/index/LibraryIndexCore.lean`: CausalSmith's library-index extractor core, from commit
  `a7085d88d2e4b30003db7097ca374f4718da0f01` (same license and `NOTICE`). Used by the
  `results_index` exe. Changes from upstream:
  - 2026-12-10: compiles unchanged on Lean v4.36. Added an attribution header; an `axiomPfx`
    parameter that bounds the axiom walk separately from the indexed prefix (the exe walks every
    dependency); a `skipModules` filter in `buildEntries`; and `indexEnvs`, which indexes several
    imported environments and merges the cache, with `runIndex` rewritten on top of it (same
    output).
