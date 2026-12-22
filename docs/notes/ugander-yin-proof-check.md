# Proof check: Ugander & Yin (2023), "Randomized graph cluster randomization"

**Date:** 2026-09-30
**Source:** Ugander & Yin, "Randomized graph cluster randomization", J. Causal Inference 11(1),
2023, arXiv:2009.02297.

- Original reading (2026-09-30): the arXiv LaTeX bundle's main file (`paper-RGCR arxiv/CODE19/paper_main.tex`)
  was taken to be the 2019 CODE@MIT extended abstract, not the full paper, so the full paper was
  read from arXiv's HTML rendering of the source (the tool reports it as v1): §§1–7 and Appendix B
  in full.
- **Correction (2026-12-14, JRN-714):** the bundle does contain the full paper's LaTeX. Its top-level
  `paper_main.tex` (with `00abstract.tex`, `10intro.tex`, `20preliminary.tex`, `30rgcr.tex`,
  `40preamble.tex`, `41unweighted.tex`, `42weighted.tex`, `45hajek.tex`, `50ring.tex`, `60simulation.tex`,
  `70conclusion.tex`, `90empirical.tex`, `92proofs.tex` and `921` to `924proof_*.tex`) is the full
  paper; only the `CODE19/` subfolder is the abstract. The outline below is transcribed from
  these files, in `~/data/experiment-lib/papers/2009.02297/` (`src.tar` is the original e-print).
  arXiv lists one version, v1 (4 Sep 2020), which matches `arxivVersion := 1`. The e-print is the
  arXiv preprint, not the 2023 journal text (J. Causal Inference 11(1)); the findings that cite
  a printed symbol were made on the HTML rendering. On 2026-12-14 the LaTeX was checked for the
  ones that matter here (Theorem 4.3's condition, Theorem 4.5's placement of the square, Theorem
  4.2's `𝒢`, §5's `αᵢ` and `zᵢ`, and the appendix covariances), and all agree with the note.
- Numbering: Theorems 4.1–4.17 and 5.1 run through §§4–5; Lemma 4.1 is in §4.1.4; Appendix B
  has Lemmas B.1–B.7. Equations: (1.1) HT, (1.2) Hájek, (2.1)–(2.3) variance, (2.5) the GCR
  bound, (3.1) exposure probability under a random clustering, (3.2) the RGCR estimator,
  (4.1) Monte Carlo estimate, (4.2) spectral weights, (4.3)–(4.4) variance proxies.

Read from: LaTeX source (arXiv 2009.02297v1, the full paper's `paper_main.tex` and the `.tex` files it inputs, in `~/data/experiment-lib/papers/2009.02297/`; v1 is the only arXiv version)

**Method.**

- **Read by hand:** every statement and proof in §§3–5 and Appendix B.
- **Lean (M18):** paper-independent `lean/ClusterSel/MixtureDesign.lean` (mixture designs) and
  `RandomRanking.lean` (uniform rankings, block independence); paper-specific `UganderYin.lean`,
  `UganderYinVariance.lean`, `UganderYinThreeNet.lean`, `UganderYinBias.lean`,
  `UganderYinMixing.lean`, `UganderYinComplete.lean` (M18h, the paper's complete
  randomization and the Lemma B.6 counterexample). They build on M15 (`Exposure.lean`,
  `ExposureCluster.lean`, `GraphBall.lean`, `UganderGrowth.lean`) and M12/M16. All sorry-free,
  standard axioms only.
- **Numerical checks:** `tests/test_exact_ugander_yin.py` (46 tests) enumerates every ranking
  of the units (weighted: of their tokens) and every cluster assignment on graphs with up to six
  units, in exact rationals. `tests/test_exact_ugander_yin_complete.py` (15 tests) checks the
  complete-randomization counterexample (finding 3),
  `tests/test_exact_ugander_yin_plain_complete.py` (23 tests) plain complete randomization
  (finding 3b), and `tests/test_exact_ugander_yin_ring.py` (13 tests) Theorem 5.1.
- **Lean (2026-12-09):** `UganderYinAsymptotic.lean` (M41b: Theorem 4.9, exact finite-`n`
  Theorem 5.1), `UganderYinRing.lean` (M41c: Theorem 5.1's limits), `UganderYinPlainComplete.lean`
  (M18i: Theorems 4.6–4.9 under plain complete randomization), `UganderYinBeta.lean` (Theorem 4.10
  and Lemma B.7 for real weights). Axiom logs in `~/data/experiment-lib/uy-*-axioms.log`.

**Modeling choices.**

- *Random draws are rankings.* 1-hop-max and randomized 3-net use the uniform draws `Xᵢ` only
  through their order, so the Lean design draws a uniformly random ranking (`rankDesign`).
- *Weights are integers.* The weighted algorithms draw `Xᵢ ~ Beta(wᵢ, 1)`. For integer `wᵢ`,
  `Xᵢ` has the law of the maximum of `wᵢ` uniforms, so unit `i` holds `wᵢ` tokens and its score
  is its best token (`Tok w`). Rational weights reduce to integers because scaling all weights by
  `c` maps `Xᵢ ↦ Xᵢ^{1/c}`, which keeps the order. The spectral weights `w*` are irrational in
  general; Theorems 4.13–4.15 are formalized for any weights with `∑_{j∈B₂(i)} wⱼ ≤ λ wᵢ`, which
  `w*` satisfies with `λ = λ*` and which rational weights satisfy for any `λ > λ*`. Since the Lean
weights are natural numbers (`Tok w`), Theorems 4.11–4.13 are proved for rational weights only;
`w*` itself is not covered, so they are tagged `conditional` (2026-12-14 back-translation).
- *RGCR is a mixture design* (`mixDesign M D`, Causalean's two-stage `compoundCore`): draw the
  ranking, then randomize the resulting clusters. Cluster labels are units (the center or the
  1-hop maximum), so the second stage is M15's `design (C := U) p`.
- *Exposure* is M15's `fullExp` and the estimators are M15's `hatY`/`htExp` under this design.

## Summary

  | Result                                                                       | Verdict                                                                                                                                                                     | Lean                                                                                                                                                             |
  | ---------------------------------------------------------------------------- | --------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------- |
  | Eq. (3.1): `P[Eᵢ] = E_c P[Eᵢ \| c]`; HT unbiased under RGCR                  | Correct                                                                                                                                                                     | `expProb_mixDesign`, `jointProb_mixDesign`, `rgcr_expProb`, `rgcr_jointProb`, `rgcr_unbiased`                                                                    |
  | Figure 1 (mixing "washes out" small probabilities)                           | Correct for the `∑ᵢ 1/πᵢ` terms it counts; **not** for the full variance                                                                                                    | `sum_div_expProb_mixDesign_le`; `Mixing.mixing_counterexample`, `Mixing.mixing_worse_than_average`, `Mixing.mixing_worse_than_both`                              |
  | Theorem 4.2 (`P[Eᵢ] ≥ q/\|B₂(i)\| ≥ q/((1+d_max)κ)`), 1-hop-max              | Correct, for independent and complete randomization                                                                                                                         | `expProb_rgcr_unit_ge`, `expProb_rgcr_unit_ge_of_marginal`                                                                                                         |
  | Theorem 4.2, randomized 3-net                                                | Correct                                                                                                                                                                     | `expProb_rgcr3_unit_ge`, `greedySeeds`, `threeNetOf`                                                                                                      |
  | **Theorem 4.3** (`P[Eᵢ] ≥ (1/\|B₂\|)·q/(1−q)` if `\|B₂(i)\| − dᵢ ≥ 1/(1−p)`) | **Treatment correct; control false as stated.** The condition must be `≥ 1/(1−q)`, i.e. `1/p` for control                                                                   | `expProb_rgcr_treat_ge`, corrected `expProb_rgcr_control_ge`, `expProb_rgcr_unit_ge_geom`, `expProb_rgcr_unit_ge_sum`; `rgcr_control_bound_counterexample` |
  | Theorem 4.4 (NP-hardness, 3-net)                                             | Not checked in Lean (complexity)                                                                                                                                            | —                                                                                                                                                                |
  | Theorem 4.5 (MC relative MSE `≤ \|B₂(i)\|/(Kp)`)                             | Correct; the proof gives `(1 − π)/(Kπ)`                                                                                                                                     | `var_condProb_le`, `E_mcProb`, `var_mcProb`, `mse_rel_mcProb_le`, `E_mcProb_relErr_sq_le_unit`                                                                          |
  | Lemma 4.1 (local dependence)                                                 | Correct                                                                                                                                                                     | `hopMax_local`, `clusSet_local`, `E_mul_of_orderLocal`                                                                                                           |
  | Lemma B.6, independent randomization                                         | Correct                                                                                                                                                                     | `jointProb_rgcr_eq_mul_of_far`                                                                                                                                          |
  | **Lemma B.6, complete randomization** (§3's pairing of clusters by size) | **False.** 22-unit counterexample with `π_ij/(πᵢπⱼ) = 11/6`, both arms, any tie-breaking or odd-cluster rule. **Also false for plain complete randomization** (a uniformly random half of the clusters): 561-unit weighted graph with ratio 1.0502, exact arithmetic, not in Lean. Proved there instead: `π_ij ≤ (n/(n − 4(d_max+1)²))^{2(d_max+1)} πᵢπⱼ` and `π_ij ≤ (πᵢ + δ)(πⱼ + δ)`, `δ = 3(d_max+1)/(4n)` (finding 3b) | `jointProb_cr_far_counterexample`, `crDesign`, `crAssign`, `Pr_pairedArm`, `pairedArm_pair_ne`; `PlainCR.pcr_far_pair`, `pcr_far_pair_add`; `test_lemma_B_6_fails_plain_complete` |
  | **Theorems 4.6–4.9, complete randomization** | **False** for the paper's design with ties broken by label index (finding 3a): Python, `y = 1` at `c, b₁, b₂`: `Var Ŷ` stays above 0.0045 as `n → ∞`, and Theorem 4.6's bound fails from `n = 2600`. Lean, `y = 1` at `b₁, b₂`: `Var Ŷ ≥ 1/4000` for all `m`, and the bound fails for `m ≥ 11201`; Theorems 4.14–4.15 fail on the same family (spectral weights uniform), for `m ≥ 716801` and `m ≥ 2867201`. **Theorem 4.6 also fails under every tie rule**, random included, on a family with no ties in size and `d_max = Θ(n^{1/2})` (finding 3d: `Var Ŷ ≥ D²/4 → 1/25`, bound `O(n^{-1/2})`, failing from `m = 91`; pen and paper and exact checks, not Lean). **Theorems 4.7, 4.8 and 4.9(i) also fail under every tie rule**, on a family with `κ ≤ 5` and `d_max` just above `n^{2/5}` (finding 3d: `liminf Var Ŷ ≥ 1/196`; pen and paper, asymptotic, not seen numerically, not Lean). With random ties and `p = 1/2`, Theorems 4.6–4.8 hold with an extra term `O(κ²(d_max + 1)³/n)`, and as printed for fixed `d_max` and large `n`; Theorem 4.9(ii) holds, and 4.9(i) holds for `d_max = o(n^{1/3})` (finding 3d, pen and paper) | Python (exact rationals); Lean: `PairedParity.var_hatY_ge`, `var_hatY_ge_exact`, `var_hatY_bound_counterexample`, `var_htExp_consistency_counterexample`, `var_hatY_spectral_counterexample`, `var_htExp_spectral_counterexample`; `tests/test_exact_ugander_yin_paired_random_ties.py` |
  | **Theorems 4.6–4.9, plain complete randomization** (finding 3b) | **Proved with an extra term** `γȲ²` (`4γȲ²` for `τ̂`), `γ = (n/(n−4(d_max+1)²))^{2(d_max+1)} − 1 = O((d_max+1)³/n)`. A second version has the smaller term `((1 + u)² − 1)Ȳ²`, `u = 3κ(d_max+1)²/(2n)`, of the paper's own order, for every `n`. Theorem 4.9's two cases then hold with the printed rates at `p = 1/2`. Lemma B.6 is false for this design, so it cannot remove the term; whether the printed constants hold is open | `PlainCR.var_hatY_pcr_le`, `_4_7_pcr`, `_4_8_pcr`, `_4_9_pcr`, `_4_9_pcr_i`, `_4_9_pcr_ii`, `var_hatY_le_far`; `var_hatY_pcr_le_sharp`, `var_hatY_pcr_le_growth_sharp`, `var_htExp_pcr_le_sharp`, `tendsto_var_htExp_pcr_sharp`, `tendsto_var_htExp_pcr_of_const_kappa_sharp` |
  | Theorem 4.6 (`Var Ŷ ≤ (Ȳ²/n²)∑ᵢ \|B₄(i)\|/πᵢ`)                               | Correct (independent randomization, any weights)                                                                                                                            | `var_hatY_rgcr_le`                                                                                                                                            |
  | Theorems 4.7, 4.8                                                            | Correct, constants as stated                                                                                                                                                | `var_hatY_rgcr_le_growth`, `var_htExp_rgcr_le`, `var_sub_le`                                                                                                       |
  | Theorem 4.9 (Var → 0)                                                        | Correct for independent randomization                                                                                                                                       | `ugander_yin_thm_4_9_*` |
  | Theorem 4.10 (Beta facts) | Correct, for real weights `w > 0` (Mathlib's `betaMeasure`); Lemma B.7 also for real weights | `UYBeta.prod_betaMeasure_snd_lt_fst`, `_a_le`, `map_max_prod_betaMeasure`, `pi_betaMeasure_argmax_eq`, `_prod` |
  | Lemma B.7, Theorem 4.11 (weighted lower bound)                               | Correct, for 1-hop-max and 3-net                                                                                                                                            | `Pr_top_owner`, `expProb_rgcr_ge`, `_of_marginal`, `expProb_rgcr3_ge_of_marginal`                                                                          |
  | Theorem 4.12 (weighted MC)                                                   | Correct                                                                                                                                                                     | `E_mcProb_relErr_sq_le`                                                                                                                                           |
  | Theorems 4.13–4.15 (spectral weights)                                        | 4.13 correct, proved for rational weights. 4.14–4.15 correct for independent randomization; for the paired design their proofs fail (Lemma B.6) and the bounds fail on a disconnected family (finding 3a), which the Perron weights exclude, so unproved there; proved under plain complete randomization with the extra term `γȲ²` (`4γȲ²` for `τ̂`) or a smaller one of order `λ(d_max+1)/n` (findings 3b, 3c) | `expProb_rgcr_ge_of_ball_sum_le`, `var_hatY_rgcr_le_of_ball_sum_le`, `var_htExp_rgcr_le_of_ball_sum_le`; `PairedParity.var_hatY_spectral_counterexample`, `var_htExp_spectral_counterexample`; `PlainCR.var_hatY_pcr_le_of_ball_sum_le`, `var_htExp_pcr_le_of_ball_sum_le`, and their `_sharp` versions |
  | Theorem 4.16 (uniform weights minimize `H̄`)                                  | Correct (the proof is off by 2 in one line)                                                                                                                                                                     | `sum_card_ball_le_sum_weight_ratio`                                                                                                                                           |
  | **Theorem 4.17** (Hájek unbiased for constant effects, `p = 1/2`)            | **True only given that both arms have exposed units**; unconditionally the bias is `−τ Pr(no unit exposed to treatment)`, and under RGCR that probability is at least `2⁻ⁿ` | `hajek_constant_effect_cond`, `hajek_constant_effect`, `rgcr_hajek_bias`, `rgcr_Pr_noExposure_pos`                                                               |
  | Theorem 5.1 (curse of large clusters) | **Limits correct** (fixed `k`, `n → ∞`; complete randomization for even `k ≥ 4`). §5's `αᵢ = i/(2πn)` should be `2πi/n`; the appendix's printed `Cov(μ̂(1), μ̂(0))` limits have the wrong sign (finding 7) | `UYCycle.var_htExp_oDesign_eq`, `tendsto_var_htExp_oDesign`, `abs_var_htExp_ocDesign_sub_le`, `tendsto_var_htExp_ocDesign` |
  | Relation to M12 (linear-model bias)                                          | New                                                                                                                                                                         | `exposureSpec_linB`, `rgcr_unbiased_linB`, `bias_mix_linB`, `E_cutMass`, `hopMax_Pr_ne_le`, `rgcr_naive_bias_bounds`                                             |

## Paper outline

Reconstructed on 2026-12-14 from the full paper's LaTeX in the arXiv e-print (see "Read from:"
above), after the Lean was written (this template postdates the formalization), so it is not the
frozen pre-Lean outline the guide asks for. Statements are verbatim from the `.tex` files, with
the paper's macros (`\prob`, `\var`, `\expect`, `\bOne`, `\bZero`, `\dmax`, `\degree{i}` = `d_i`,
`\hajek`) and `\Cref` references left as written; `[...]` marks omitted prose or proof text.
Labels are the ones `Paper.lean` tags. The paper numbers theorems and lemmas by section, so
"Theorem 4.17" is the seventeenth theorem of Section 4 in source order (the counter is shared by
§4.1.1 to §4.2, which `macros-hao.sty` resets per `\section`). Lemmas have their own counter:
Lemma 4.1 is in §4.1.4, and the appendix (Appendix B, "Proofs") restarts it, with Lemmas B.1 to
B.5 in `921proof_nphard.tex` (which `922proof_uniform.tex` inputs at line 83), B.6 in
`922proof_uniform.tex` and B.7 in `923proof_weighted.tex`. Equations are numbered by section, as
the note does. Lemmas B.1 to B.5 (the NP-hardness proof) are not outline entries: they are
covered by Theorem 4.4's `paper_not_formalized` tag. The statements below are plain LaTeX (no
OCR), so there is no symbol uncertainty. A fresh reviewer checked every statement against the `.tex` files
(each `[...]`-separated fragment is a verbatim substring), the labels and the numbering on
2026-12-14 and found no errors; its two dependency slips and several readings are applied
(`~/data/experiment-lib/logs/jrn-714/ugander-yin-outline-check.md`).

```yaml
estimand: |
  \tau \triangleq \mu(\bOne) - \mu(\bZero), the GATE, with
  \mu(\bz) \triangleq \frac{1}{n} \sum_{i=1}^n Y_i(\bZ = \bz);
  the estimators are the Horvitz--Thompson \hat \mu(\bz) and \hat \tau = \hat \mu(\bOne) - \hat \mu(\bZero)
  and the Hajek \tilde \mu(\bz), \tilde \tau, built on full-neighborhood exposure events E_i^{\bz}
settings:
  rgcr-designs:
    random: "the random clustering C drawn from the generator P (random ordering or the draws X_i), then the cluster-level assignment Z in {0,1}^n; the exposure events E_i^z, the estimators and their variances are over both stages together"
    fixed: "the graph G = (V, E) with n nodes, the potential outcomes Y_i(1) and Y_i(0) (only these two enter the estimators; responses are bounded in [0, Ybar] in the variance results), the cluster-level probability p, and the node weights w in the weighted algorithms"
    law: "RGCR, a two-step process: realize a clustering c from C ~ P (randomized 3-net, 1-hop-max, or their Beta(w_i, 1)-weighted versions), then assign each cluster of c jointly to treatment with probability p by independent randomization, or by complete randomization (for p = 1/2: sort clusters by size, pair the largest two, the third and fourth, and so on, one of each pair to treatment). Exposure is full-neighborhood: node i and all its neighbors in treatment (E_i^1) or all in control (E_i^0)"
    results: ["Assumption 1", "Restricted growth", "Full-neighborhood exposure", "Equation (1.1)", "Equation (3.1)", "Equation (3.2)", "Complete randomization", "Algorithm 3-net", "Algorithm 1-hop-max", "Figure 1", "Theorem 4.1", "Theorem 4.2", "Theorem 4.3", "Theorem 4.4", "Equation (4.1)", "Theorem 4.5", "Lemma 4.1", "Lemma B.6", "Theorem 4.6", "Theorem 4.7", "Theorem 4.8", "Theorem 4.9", "Algorithm weighted 1-hop-max", "Theorem 4.10", "Lemma B.7", "Theorem 4.11", "Theorem 4.12", "Equation (4.2)", "Theorem 4.13", "Theorem 4.14", "Theorem 4.15", "Equation (4.4)", "Theorem 4.16", "Theorem 4.17"]
  beta-draws:
    random: "independent X_i ~ Beta(w_i, 1), i = 1, ..., n"
    fixed: "the weights w_i > 0"
    law: "the density of Beta(w, 1) is w x^(w-1) on (0, 1); the draws are used only through their order (or their maximum over a ball)"
    results: ["Theorem 4.10", "Lemma B.7"]
  ring-model:
    random: "the oracle k-partition (a uniformly random one of the n/k rotations) and the cluster-level assignment"
    fixed: "the cycle graph on n nodes, constants a, b, tau, a constant k that divides n, p = 1/2, and the response Y_i = a + b h_i + tau (sum over j in B_1(i) of z_i)/(1 + d_i) with h_i = sin(alpha_i)"
    law: "RGCR with a random oracle k-partition (the ring broken into k equal connected arcs), independent or complete randomization, n tending to infinity"
    results: ["Theorem 5.1"]
results:
  - label: "Assumption 1"
    kind: assumption
    source: own
    statement: |
      At every node $i$ and for both $\bz \in \{\bOne, \bZero\}$,
      the network exposure probability is positive: $\prob{E_i ^\bz} > 0$.
    inherits: []
    depends_on: ["Full-neighborhood exposure"]
    readings:
      - choice: "which probability law the positivity refers to"
        reading: "the design's law, which under RGCR is the mixture over clusterings P(E_i^z | P), so positivity holds when the mixture probability is positive"
        evidence: "Section 3 says that under GCR with complete randomization a node can have P(E_i^1) = P(E_i^0) = 0, and that for RGCR positivity follows from Theorem 4.2 as a consequence"
  - label: "Restricted growth"
    kind: definition
    source: "cited: ugander2013graph (restricted growth), as the paper cites it at 10intro.tex:133"
    statement: |
      [...] the original GCR work identified and developed results under
      a less restrictive metric property of
      \emph{restricted growth}~\cite{ugander2013graph},
      which assumes there is a constant $\kappa > 0$ such that
      $$\lvert B_{r+1}(i)\rvert \leq \kappa \lvert B_r(i)\rvert, \forall r\geq 1,$$
      for all nodes $i$.
      [...]
      We emphasize that both of these definitions start at a radius of $r \ge 1$,
      and thus we do not require any relationships to hold between $B_0$ and $B_1$
      (otherwise we would have $\kappa = 1 + \dmax$),
      and it can be easily verified that $\kappa \leq \dmax$.
    inherits: []
    depends_on: []
    readings:
      - choice: "what the growth bound gives for the ball sizes the theorems use"
        reading: "|B_2(i)| <= kappa |B_1(i)| <= kappa (1 + d_max) and |B_r(i)| <= (1 + d_max) kappa^(r-1), the form used in the proof of Theorem 4.7"
        evidence: "the proof of Theorem 4.7 states 'due to |B_r(i)| <= (1 + d_max) kappa^(r-1)', which is this bound iterated from r = 1 with |B_1(i)| = 1 + d_i"
      - choice: "the stated 'kappa <= d_max' next to 'kappa = 1 + d_max otherwise'"
        reading: "not used by any result; every result carries kappa as a parameter and uses only the ball-size bound"
        evidence: "no theorem statement or proof uses kappa <= d_max"
  - label: "Full-neighborhood exposure"
    kind: definition
    source: own
    statement: |
      Consequently, individuals generate the same response as under the global treatment
      ($\bz = \bOne$) assignment (a condition termed \emph{network exposed to treatment})
      if they and all their neighbors are assigned to the treatment group;
      similarly, they generate the same response as under the global control
      ($\bz = \bZero$) assignment (a condition termed \emph{network exposed to control})
      if they and all their neighbors are assigned to the control group.
      [...] Throughout this work we use the events $E_i^\bz$ specifically for full-neighborhood exposure, letting
      $E_i^\bz$ denote the event (a subset of the global assignment vectors in $\{0,1\}^n$)
      where node $i$ is network-exposed to treatment ($\bz=\bOne$) or control ($\bz=\bZero$).
    inherits: []
    depends_on: []
    readings:
      - choice: "which nodes must share the arm"
        reading: "E_i^1: Z_j = 1 for every j in B_1(i) (i and all its neighbors); E_i^0: Z_j = 0 for every j in B_1(i)"
        evidence: "the quoted sentence, and the proof of Theorem 4.2, where a node in the interior of a cluster (every j in B_1(i) has C_j = C_i) is exposed if the cluster gets the arm"
  - label: "Equation (1.1)"
    kind: definition
    source: "cited: horvitz1952generalization (the HT estimator), as the paper cites it at 10intro.tex:33"
    statement: |
      The Horvitz-Thompson (HT) estimator~\cite{horvitz1952generalization} of the mean outcomes $\mu(\bz)$ is
      \begin{equation}   \label{Eq:Est-MO-GCRfirst}
      \hat \mu(\bz)   = \frac 1 n \sum_{i=1}^n \frac{\indic{E_i ^\bz}\cdot Y_i(\bz)}{\prob{E_i^\bz}},
      \end{equation}
      and consequently the HT estimator for the GATE is $\hat \tau = \hat \mu(\bOne) - \hat \mu(\bZero)$.
    inherits: ["Assumption 1"]
    depends_on: ["Full-neighborhood exposure"]
    readings:
      - choice: "which probability is in the denominator under RGCR"
        reading: "the unconditional P(E_i^z | P), as in Equation (3.2), not the conditional P(E_i^z | c)"
        evidence: "Section 3: 'In the analysis phase of an RGCR experiment, we use the exposure probabilities unconditional on the clustering in use'"
  - label: "Equation (1.2)"
    kind: definition
    source: "cited: hajek1971comment (the Hajek estimator), as the paper cites it at 10intro.tex:43"
    statement: |
      \begin{equation}   \label{Eq:hajek1}
      \tilde{\mu} (\bz) =
      \left(\sum_{i=1}^n \frac{\indic{E_i ^\bz}}{\prob{E_i^\bz}}\right)^{-1}
      \sum_{i=1}^n \frac{\indic{E_i ^\bz}\cdot Y_i(\bz)}{\prob{E_i^\bz}},
      \end{equation}
      with the H\'ajek GATE estimator taking the form $\tilde \tau = \tilde \mu(\bOne) - \tilde \mu(\bZero)$.
    inherits: ["Assumption 1"]
    depends_on: ["Full-neighborhood exposure"]
    readings:
      - choice: "the value when no unit is exposed to z"
        reading: "undefined in the paper (the inverse of zero); see Theorem 4.17's reading"
        evidence: "no convention for a zero denominator is given"
  - label: "Equation (3.1)"
    kind: result
    source: own
    statement: |
      With both independent or complete randomization, the exposure probability
      of each node $i$ conditioned on the generated clustering $\bC=\bc$, \ie,
      $\prob{E_i ^\bz \mid \bC=\bc}$, can be computed as in the GCR scheme. [...]
      Formally, since the random clustering in use is generated from the distribution $\mathcal P$,
      the network exposure probability of each node $i$, due to the Law of Total Expectation, is
      \begin{equation}   \label{Eq:ExpoProb_mix}
      \prob{E_i ^\bz \mid \mathcal P} = \sum_{\bc} \mathcal P(\bc) \prob{E_i ^\bz \mid \bc}
      = \expect[\bc \sim \mathcal P]{\prob{E_i ^\bz \mid \bc}}.
      \end{equation}
    inherits: []
    depends_on: ["Full-neighborhood exposure"]
    readings:
      - choice: "whether the unconditional estimator is unbiased"
        reading: "the paper states only the total-expectation identity; unbiasedness of the HT estimator with these probabilities is the Aronow and Samii result the paper cites, applied to the mixture design"
        evidence: "Section 3 writes the estimators as the next display and Section 1 says the HT estimators are unbiased given positivity and a consistency assumption~\\cite{aronow2017estimating}"
  - label: "Equation (3.2)"
    kind: definition
    source: own
    statement: |
      Consequently, the HT estimators are
      \begin{equation}   \label{Eq:Est-MO-RGCR}
      \hat \mu _{\mathcal P}(\bz)   =  \frac 1 n \sum_i \frac{\indic{E_i ^\bz}\cdot Y_i(\bz)}{\prob{E_i ^\bz \mid \mathcal P}},
      \end{equation}
      where $\bz = \bZero$ or $\bz=\bOne$, and
      $\hat \tau_{\mathcal P} = \hat \mu _{\mathcal P}(\bOne) - \hat \mu _{\mathcal P}(\bZero)$ is the
      HT estimator of the GATE $\tau$.
    inherits: ["Assumption 1"]
    depends_on: ["Equation (3.1)"]
    readings: []
  - label: "Complete randomization"
    kind: definition
    source: own
    statement: |
      In the second step of the above cluster-level randomization,
      GCR assign each cluster using \emph{independent randomization}.
      For RGCR, besides independent randomization, we also consider
      \emph{complete randomization}, where we further introduce stratification.
      In the case of $p = 1/2$, we first stratify the clusters of $\bc$ into pairs, by size (measured by the number of nodes):
      the two largest clusters are a pair, the third and fourth largest cluster are a pair,
      and so on. We then assign each pair of clusters together, with one into the treatment
      and the other into the control group. Complete randomization with other values of $p$
      is implemented analogously.
    inherits: []
    depends_on: []
    readings:
      - choice: "which treatment probability"
        reading: "p = 1/2 only: pairing clusters and treating one of each pair fixes p = 1/2, so the results stated under complete randomization (Theorems 4.7 to 4.9, 4.14, 4.15, 4.17) are at p = 1/2"
        evidence: "the definition assigns one cluster of each consecutive pair to treatment and the other to control"
      - choice: "how ties in cluster size are ordered and what happens to an odd cluster out"
        reading: "not settled by the paper; the Lean takes ties broken by an arbitrary key and an odd cluster treated by a fair coin"
        evidence: "the text says only 'by size', 'and so on' and 'implemented analogously'; findings 3, 3a and 3d show that results depend on this choice, so it is a finding and not a reading"
      - choice: "what 'complete randomization' means at the level of clusters"
        reading: "the stratified pairing by size above, not a uniformly random half of the clusters"
        evidence: "Section 3 defines it as this pairing; finding 3b treats the plain 'random half' design separately"
  - label: "Algorithm 3-net"
    kind: definition
    source: own
    statement: |
      Formally the randomized $3$-net clustering algorithm is given in \Cref{Alg:3_net},
      which consists of three major steps. First, we generate a total ordering of all nodes
      sampled uniformly over all permutations.
      Second, construct a maximal distance-3 independent set of the network
      (line 2--7) using a greedy algorithm proceeding according to the total ordering generated in line 1.
      We call each node in the independent set a \emph{seed} node.
      Next we assign every node in the network to the seed node with smallest graph distance,
      with ties broken by some arbitrary rule. These steps return a clustering partition.
    inherits: []
    depends_on: []
    readings:
      - choice: "the tie-breaking rule for the distance to seeds"
        reading: "arbitrary, as written; results are stated for any rule"
        evidence: "the text says 'with ties broken by some arbitrary rule'; the lower bounds use only the event that i is ranked first in B_2(i)"
  - label: "Algorithm 1-hop-max"
    kind: definition
    source: own
    statement: |
      First, every node $i$ independently generates a random number from the
      uniform distribution on $(0, 1)$.
      Second, for every node $i$, find the maximum
      of the generated numbers within node $i$'s 1-hop neighborhood. The unique
      numbers define the clustering:
      nodes with the same 1-hop-maximum form a single cluster.
    inherits: []
    depends_on: []
    readings:
      - choice: "what labels a cluster"
        reading: "the maximum value X_k over B_1(j), equivalently the node k that attains it, which lies in B_1(j); two nodes are in one cluster iff they have the same maximizing node k"
        evidence: "the proof of Lemma B.6 writes C_{i'} = C_{j'} = X_k with i', j' in B_1(k) and calls the X's 'the signifiers of the clusters'"
  - label: "Figure 1"
    kind: result
    source: own
    statement: |
      An illustration of variance reduction with randomized graph cluster randomization (RGCR), considering two different clusterings $\bc_1$ and $\bc_2$, where colors denote clusters. For the given network, consider GCR with a fixed clustering and clusters assigned to treatment or control with probability $p=1/2$.
      The full-neighborhood exposure probabilities of nodes $u$ and $v$
      are either $2^{-1}$ and $2^{-5}$ (under $\bc_1$) or $2^{-5}$ and $2^{-1}$ (under $\bc_2$) respectively, contributing $2 + 2^5 = 34$ to the variance of the
      HT estimator of the GATE. In contrast, when randomizing evenly between $\bc_1$ and $\bc_2$,
      the exposure probabilities of $u$ and $v$ both become $(2^{-1} + 2^{-5})/2$,
      contributing $2 / (2^{-1} + 2^{-5}) * 2 \approx 7.5$ to the variance.
    inherits: []
    depends_on: ["Equation (3.1)"]
    readings:
      - choice: "what 'contributing to the variance' counts"
        reading: "the terms sum over i of 1/P(E_i^1) (the diagonal part of the variance of the HT estimator, for unit responses), over the two nodes u and v"
        evidence: "34 = 1/2^-1 + 1/2^-5 = 2 + 32 and 7.5 = 2 / ((2^-1 + 2^-5)/2); the cross terms are not counted"
  - label: "Theorem 4.1"
    kind: result
    source: own
    statement: |
      \Cref{Alg:1_hop_max} has $O(\log(\dmax))$ depth and $O(m)$ work.
    inherits: []
    depends_on: ["Algorithm 1-hop-max"]
    readings:
      - choice: "the machine model and what m is"
        reading: "the work-depth model of Blelloch (1996) cited in the text; m is the number of edges of G"
        evidence: "the text defines work as the total number of operations and depth as the longest chain in the computation dependency graph~\\cite{blelloch1996programming}; the proof sums O(d_i) over nodes to get O(m)"
  - label: "Theorem 4.2"
    kind: result
    source: own
    statement: |
      Using either 3-net or 1-hop-max random clustering on a graph
      with restricted growth coefficient $\kappa$, using either independent
      or complete randomization at the cluster level,
      the full-neighborhood exposure probabilities for any node $i$ satisfy
      \[
      \prob{E_i ^{\bOne} \mid \mathcal P} \geq \frac{p}{\lvert B_2(i)\rvert} \geq \frac{p}{(1+\dmax)\kappa},
      \quad
      \prob{E_i ^{\bZero} \mid \mathcal P} \geq \frac{1-p}{\lvert B_2(i)\rvert} \geq \frac{1-p}{(1+\dmax)\kappa}.
      \]
    inherits: ["Restricted growth"]
    depends_on: ["Algorithm 3-net", "Algorithm 1-hop-max", "Complete randomization", "Full-neighborhood exposure"]
    readings:
      - choice: "what 'complete randomization' is, and for which p"
        reading: "the stratified pairing of Section 3, which is defined for p = 1/2 and 'analogously' for other p; the proof uses only that each cluster receives treatment with probability p"
        evidence: "the proof ends 'this proof applies to both independent and complete randomization scenario' after using only 'this cluster is assigned into the treatment group, which happens with probability p'"
      - choice: "the second inequality"
        reading: "|B_2(i)| <= (1 + d_max) kappa, from the restricted growth definition at r = 1"
        evidence: "|B_2(i)| <= kappa |B_1(i)| and |B_1(i)| = 1 + d_i <= 1 + d_max"
  - label: "Theorem 4.3"
    kind: result
    source: own
    statement: |
      With 1-hop-max random clustering algorithm and independent randomization at the cluster level,
      if $\lvert B_2(i) \rvert - \degree{i} \geq 1/(1-p)$, then
      the full-neighborhood exposure probabilities for any node $i$ satisfy
      \begin{eqnarray*}
      \prob{E_i ^{\bOne} \mid \mathcal P}
      \geq \frac{1}{\lvert B_2(i)\rvert} \cdot \frac{p}{1-p}
      ,\qquad
      \prob{E_i ^{\bZero} \mid \mathcal P}
      \geq \frac{1}{\lvert B_2(i)\rvert} \cdot \frac{1-p}{p}
      .
      \end{eqnarray*}
    inherits: []
    depends_on: ["Algorithm 1-hop-max"]
    readings:
      - choice: "whether one condition covers both bounds"
        reading: "as printed, the single condition |B_2(i)| - d_i >= 1/(1-p) for both bounds"
        evidence: "the statement has one 'if' before both displays; the proof says 'By symmetry, we only need to consider treatment (control is analogous)', and the control half then needs the condition with p and 1-p exchanged, which is finding 1"
  - label: "Theorem 4.4"
    kind: result
    source: own
    statement: |
      For the $3$-net random clustering algorithm, using either independent or complete randomization at the cluster level,
      exact computation of the full-neighborhood exposure probability for a node in
      an arbitrary graph is NP-hard.
    inherits: []
    depends_on: ["Algorithm 3-net"]
    readings:
      - choice: "which designs the proof covers"
        reading: "the statement says 'either independent or complete' randomization, but Lemmas B.1 to B.5 treat independent randomization only; the complete case is unproved in the paper"
        evidence: "the reduction in 921proof_nphard.tex computes P(E_{i_0}^1) under independent cluster-level assignment; no argument for complete randomization appears"
      - choice: "which problem is NP-hard"
        reading: "computing P(E_i^1 | P) for one node i given the graph (and rational p) as input"
        evidence: "the proof (Lemmas B.1 to B.5) reduces from minimum maximal distance-3 independent set with p = 1/(2|V|+1)! and compares P(E_{i_0}^1) with thresholds"
  - label: "Equation (4.1)"
    kind: definition
    source: own
    statement: |
      The procedure begins by generating $K$ clusterings $\{\bc^{(k)}\}_{k=1}^K$ from our randomized
      clustering algorithm and compute the exact exposure probability of each node under each clustering.
      The estimator of the exposure probability is then
      \begin{equation}   \label{Eq:prob_estimator_MC}
      \hat{\mathbb{P}}[E_i ^\bz \mid \mathcal P] = \frac{1}{K} \sum_{k = 1}^K \prob{E_i ^\bz \mid \bc^{(k)}}.
      \end{equation}
    inherits: []
    depends_on: ["Equation (3.1)"]
    readings:
      - choice: "whether the K clusterings are independent"
        reading: "K independent draws from P"
        evidence: "the proof of Theorem 4.5 writes the variance of the estimator as (1/K) Var_{C ~ P}[...]"
  - label: "Theorem 4.5"
    kind: result
    source: own
    statement: |
      For either 3-net or 1-hop-max random clustering algorithm, and with
      $K$ Monte-Carlo trials and any node $i$, the relative error of the
      Monte-Carlo estimator is upper bounded in MSE as
      \[
      \expect{\frac{\hat{\mathbb{P}}[E_i ^\bOne \mid \mathcal P] - \prob{E_i ^\bOne \mid \mathcal P}}{\prob{E_i ^\bOne \mid \mathcal P}} ~\middle |~ \mathcal P}^2
      \leq \frac{\lvert B_2(i)\rvert}{Kp}.
      \]
    inherits: []
    depends_on: ["Equation (4.1)", "Theorem 4.2"]
    readings:
      - choice: "where the square sits"
        reading: "E[(relative error)^2], the MSE of the relative error"
        evidence: "the display puts the square after the closing bracket of the expectation, but the sentence says 'upper bounded in MSE' and the proof ends 'the squared error is the same as the variance'"
      - choice: "randomness in the expectation"
        reading: "over the K i.i.d. clusterings, with the graph and p fixed ('conditional on P')"
        evidence: "the proof treats P-hat as an average of K i.i.d. draws of P(E_i^1 | C)"
  - label: "Lemma 4.1"
    kind: result
    source: own
    statement: |
      With 1-hop-max random clustering algorithm, for any node $i$, the joint distribution
      of $\bC_{B_1(i)}$, \ie, the clusterings of all nodes in $B_1(i)$,
      depends only on the structure of the graph induced
      on the node set $B_2(i)$.
    inherits: []
    depends_on: ["Algorithm 1-hop-max"]
    readings:
      - choice: "what 'depends only on the structure' means"
        reading: "the law of (C_j for j in B_1(i)) is determined by the subgraph of G induced on B_2(i), with node identities kept (the cluster labels are the maximizing nodes)"
        evidence: "the proof: C_j is the maximum of the iid U(0,1) draws over B_1(j), and B_1(j) lies in B_2(i) for j in B_1(i)"
  - label: "Lemma B.6"
    kind: result
    source: own
    statement: |
      For the 1-hop-max random clustering algorithm, if $\dist(i, j) > 4$ for a pair
      of nodes $i$ and $j$, then for $\bz = \bOne$ or $\bz = \bZero$ and
      \begin{itemize}
      \item independent randomization, we have
      $\prob{E_i ^\bz \cap E_j ^\bz \mid \mathcal P} = \prob{E_i ^\bz \mid \mathcal P} \cdot \prob{E_j ^\bz \mid \mathcal P}$;
      \item complete randomization, we have
      $\prob{E_i ^\bz \cap E_j ^\bz \mid \mathcal P} \leq \prob{E_i ^\bz \mid \mathcal P} \cdot \prob{E_j ^\bz \mid \mathcal P}$.
      \end{itemize}
    inherits: []
    depends_on: ["Lemma 4.1", "Complete randomization", "Algorithm 1-hop-max"]
    readings:
      - choice: "the design for the complete-randomization case"
        reading: "the Section 3 stratified pairing by size"
        evidence: "the proof conditions on the clustering and uses the conditional inequality 'true given the tie order'; finding 3 records that the next step (the product of conditional probabilities has the product of the marginals as its mean) fails for this design"
      - choice: "the number of assignments involved"
        reading: "both nodes are exposed to the same arm z (E_i^z and E_j^z, same z)"
        evidence: "the statement writes E_i^z and E_j^z with one z; the cross-arm covariance terms are not bounded by this lemma"
  - label: "Theorem 4.6"
    kind: result
    source: own
    statement: |
      For RGCR with a 1-hop-max clustering, if every node's responses are within $[0, \bar Y]$ then
      \[
      \var{\hat \mu _{\mathcal P}(\bOne) }
      \leq \frac{\bar Y^2}{n^2} \sum_{i=1}^n \frac{\lvert B_4(i) \rvert}{\prob{E_i ^\bOne \mid \mathcal P}}.
      \]
      for both independent and complete cluster-level randomization.
    inherits: ["Assumption 1"]
    depends_on: ["Lemma 4.1", "Lemma B.6", "Equation (3.2)", "Complete randomization"]
    readings:
      - choice: "what 'responses within [0, Ybar]' bounds"
        reading: "0 <= Y_i(1) <= Ybar for every i (only the treatment potential outcomes enter mu-hat(1))"
        evidence: "the statement concerns mu-hat(1); the proof bounds products Y_i(1) Y_j(1) by Ybar^2"
      - choice: "how ties and the odd cluster are resolved under complete randomization"
        reading: "not settled by the paper; see 'Complete randomization' above"
        evidence: "Section 3 does not say, and findings 3a and 3d show the theorem fails under index tie-breaking and under every tie rule"
  - label: "Theorem 4.7"
    kind: result
    source: own
    statement: |
      For RGCR with 1-hop-max clustering on a graph with maximum degree $\dmax$ and restricted growth coefficient $\kappa$, If every node's responses are within $[0, \bar Y]$ then
      \[
      \var{\hat \mu _{\mathcal P}(\bOne) }
      \leq \frac{1}{n} \cdot  \bar Y^2 (d_{\max}+1) ^2 \kappa^4 p^{- 1},
      \]
      for both independent and complete cluster-level randomization.
    inherits: ["Restricted growth", "Assumption 1"]
    depends_on: ["Theorem 4.2", "Theorem 4.6"]
    readings:
      - choice: "the same readings as Theorem 4.6 for the response bound and complete randomization"
        reading: "as in Theorem 4.6"
        evidence: "the proof is the one line 'from Theorem 4.6 [...] the first inequality is due to P(E_i^1 | P) >= p/B_2(i) and the second to |B_r(i)| <= (1 + d_max) kappa^(r-1)'"
  - label: "Theorem 4.8"
    kind: result
    source: own
    statement: |
      For RGCR with 1-hop-max clustering on a graph with maximum degree $\dmax$ and restricted growth coefficient $\kappa$, If every node's responses are within $[0, \bar Y]$ then
      \[
      \var{\hat \tau _{\mathcal P} } \leq \frac{2}{n} \cdot  \bar Y^2 (d_{\max}+1) ^2 \kappa^4 (p^{- 1} + (1-p)^{-1}),
      \]
      for both independent and complete cluster-level randomization.
    inherits: ["Restricted growth", "Assumption 1"]
    depends_on: ["Theorem 4.7"]
    readings:
      - choice: "the response bound for both arms"
        reading: "0 <= Y_i(1) <= Ybar and 0 <= Y_i(0) <= Ybar for every i"
        evidence: "the variance of tau-hat is bounded through Var mu-hat(1) and Var mu-hat(0), each of the Theorem 4.7 form; the text says 'From the variance of the mean outcome estimator we can obtain the following variance upper bound on the GATE estimator'"
  - label: "Theorem 4.9"
    kind: result
    source: own
    statement: |
      Let $G_n$ be a sequence of graphs on $n$ nodes with maximum degree $\dmax$ and restricted growth coefficient $\kappa$ both possibly dependent on $n$.  Let all responses be within $[0, \bar Y]$. Then for RGCR with 1-hop-max, a fixed cluster-level randomization probability $p$, and either:
      \begin{itemize}
      \item $\kappa$ fixed, $\dmax$ = $o(n^{1/2})$ or
      \item $\kappa, \dmax$ = $o(n^{1/6})$,
      \end{itemize}
      we have
      $\var{\hat \tau _{\mathcal P} } \rightarrow 0
      $
      as $n \rightarrow \infty$, for both independent and complete cluster-level randomization.
    inherits: ["Restricted growth", "Assumption 1"]
    depends_on: ["Theorem 4.8"]
    readings:
      - choice: "the two cases"
        reading: "two alternative sufficient conditions: (i) kappa constant in n and d_max = o(n^(1/2)); (ii) both kappa and d_max are o(n^(1/6))"
        evidence: "the statement says 'and either'; from the Theorem 4.8 bound (i) gives (d_max+1)^2 kappa^4 = o(n) and (ii) gives o(n^(2/6) n^(4/6)) = o(n), so the bound over n tends to 0"
      - choice: "the response bound across n"
        reading: "Ybar and p do not depend on n"
        evidence: "'Let all responses be within [0, Ybar]' and 'a fixed cluster-level randomization probability p' are stated for the whole sequence"
  - label: "Algorithm weighted 1-hop-max"
    kind: definition
    source: own
    statement: |
      Let each node $i$ be associated with a weight $w_i > 0$ and then generate
      its number from a Beta distribution, $X_i \sim \beta(w_i, 1)$.
      The full algorithm of weighed 1-hop-max is given in \Cref{Alg:1_hop_max-w}.
    inherits: []
    depends_on: ["Algorithm 1-hop-max"]
    readings:
      - choice: "the parameterization of the Beta distribution"
        reading: "beta(w, 1) has density w x^(w-1) on (0, 1), so P(X <= x) = x^w"
        evidence: "the proof of Theorem 4.10 states 'the PDF of the beta(w, 1) distribution is f(x) = w x^(w-1)' and 'P(X_i <= x) = x^(w_i)'"
      - choice: "the weighted 3-net algorithm"
        reading: "draw X_i ~ beta(w_i, 1), sort in decreasing order, and run the 3-net greedy seed selection in that order; with unit weights it is Algorithm 3-net"
        evidence: "the text introducing Alg:3_net-w, and the proof of Theorem 4.11 for 3-net"
  - label: "Theorem 4.10"
    kind: result
    source: own
    statement: |
      For independent random variables $X_i \sim \beta(w_i, 1)$, $X_j \sim \beta(w_j, 1)$,
      we have
      \begin{enumerate}  [(a)]
      \item $\prob{X_i > X_j} = \frac{w_i}{w_i + w_j}$,
      \item $\max\{X_i, X_j\} \sim \beta(w_i + w_j, 1)$.
      \end{enumerate}
    inherits: []
    depends_on: ["Algorithm weighted 1-hop-max"]
    readings:
      - choice: "the range of the weights"
        reading: "real w_i > 0, w_j > 0"
        evidence: "Section 4.2 says 'Let each node i be associated with a weight w_i > 0'; the proof integrates the density for real exponents"
  - label: "Lemma B.7"
    kind: result
    source: own
    statement: |
      If every node generates $X_i \sim \beta(w_i, 1)$ independent, then we have
      $\prob{X_i \geq X_j, \forall j \in B_2(i)} = w_i / \left( \sum_{j \in B_2(i)} w_j\right)$
    inherits: []
    depends_on: ["Theorem 4.10"]
    readings:
      - choice: "whether j = i is in the range"
        reading: "the quantifier is over j in B_2(i), which contains i, so the condition at j = i is trivial and the sum includes w_i"
        evidence: "B_r(i) = {j : dist(i, j) <= r} contains i; the proof splits off 'j in B_2(i), j != i' and gets w_i / (S_i + w_i)"
  - label: "Theorem 4.11"
    kind: result
    source: own
    statement: |
      With the weighted 3-net or 1-hop-max random clustering algorithm, using either independent
      or complete randomization at the cluster level,
      the full-neighborhood exposure probabilities for any node $i$ satisfy
      \[
      \prob{E_i ^{\bOne} \mid \mathcal P} \geq \frac{w_i}{\sum_{j \in B_2(i) }w_j} \cdot p,
      \quad
      \prob{E_i ^{\bZero} \mid \mathcal P} \geq \frac{w_i}{\sum_{j \in B_2(i) }w_j} \cdot (1-p).
      \]
    inherits: []
    depends_on: ["Lemma B.7", "Algorithm weighted 1-hop-max", "Complete randomization"]
    readings:
      - choice: "complete randomization"
        reading: "as in Theorem 4.2: the bound uses only that each cluster receives treatment with probability p"
        evidence: "the proof says 'Analogous to the proof of Theorem 4.2' and bounds the probability that i is in the interior of a cluster"
  - label: "Theorem 4.12"
    kind: result
    source: own
    statement: |
      Using either weighted 3-net or weighted 1-hop-max random clustering algorithm, and with
      $K$ Monte-Carlo trials, for any node $i$, the relative error of the
      Monte-Carlo estimator is upper bounded in MSE as
      \[\textstyle
      \expect{\frac{\hat{\mathbb{P}}[E_i ^\bOne \mid \mathcal P] - \prob{E_i ^\bOne \mid \mathcal P}}{\prob{E_i ^\bOne \mid \mathcal P}} ~\middle |~ \mathcal P}^2
      \leq \frac{1}{Kp} \cdot \frac{\sum_{j \in B_2(i) }w_j}{w_i}.
      \]
    inherits: []
    depends_on: ["Theorem 4.11", "Equation (4.1)"]
    readings:
      - choice: "where the square sits"
        reading: "E[(relative error)^2], as for Theorem 4.5"
        evidence: "same display as Theorem 4.5; 'upper bounded in MSE'"
  - label: "Equation (4.2)"
    kind: definition
    source: own
    statement: |
      Given a graph $G=(V,E)$, let $G_2 = (V, E_2)$ denote the ``squared'' graph,
      \ie, with the same node set $V$, and an edge $(i, j) \in E_2$ if $i \in B_2(j)$
      in the original network.
      The adjacency matrix of $G_2$ is an irreducible non-negative matrix,
      and according to the Perron-Frobenius theorem, its spectral radius,
      denoted as $\lambda^*$, is also its largest positive eigenvalue. Moreover,
      for the eigenvector $\bw^*$ associated with this eigenvalue, \ie,
      \begin{equation}   \label{Eq:EigenVec} \textstyle
      \sum_{j \in B_2{(i)}} w^*_j   = \lambda^* w_i ^*,
      \end{equation}
      all the elements $w_i ^*$ are positive. Therefore, $\bw^*$ provides
      a valid set of node weights, which  we call the \emph{spectral weights}.
    inherits: []
    depends_on: []
    readings:
      - choice: "whether the adjacency matrix of G_2 has ones on the diagonal"
        reading: "yes: i is in B_2(i), so (i, i) is an edge of E_2, and the eigenvalue equation sums over j in B_2(i) including j = i"
        evidence: "the displayed eigenvalue equation sums over B_2(i), and B_2(i) contains i; the 'irreducible' claim also needs G connected, which the paper assumes implicitly (the Perron-Frobenius vector is then positive)"
  - label: "Theorem 4.13"
    kind: result
    source: own
    statement: |
      With the spectral-weighted 3-net or 1-hop-max random clustering algorithm,
      using either independent or complete randomization the cluster level,
      the full-neighborhood exposure probabilities for any node $i$ satisfy
      \[
      \prob{E_i ^{\bOne} \mid \mathcal P} \geq \frac{p}{\lambda^*},
      \quad
      \prob{E_i ^{\bZero} \mid \mathcal P} \geq \frac{1-p}{\lambda^*},
      \]
      a uniform lower bound on the full neighborhood exposure probability
      of all nodes.
    inherits: []
    depends_on: ["Equation (4.2)", "Theorem 4.11"]
    readings:
      - choice: "the graph"
        reading: "connected, so that the squared adjacency matrix is irreducible and w* is positive"
        evidence: "the text invokes irreducibility and the Perron-Frobenius theorem; the paper does not state connectivity (an Assumption ledger item for the note)"
  - label: "Theorem 4.14"
    kind: result
    source: own
    statement: |
      Using RCGR with spectral-weighted
      1-hop-max clustering, if every node's response is within $[0, \bar Y]$ then
      \[
      \var{\hat \mu _{\mathcal P}(\bOne) } \leq \frac{1}{n} \cdot  \bar Y^2 \lambda^* (d_{\max}+1)  \kappa^3 p^{- 1},
      \]
      for both independent and complete cluster-level randomization.
    inherits: ["Restricted growth", "Assumption 1"]
    depends_on: ["Theorem 4.6", "Theorem 4.13"]
    readings:
      - choice: "the abbreviation RCGR"
        reading: "RGCR, with the spectral weights w* of Equation (4.2)"
        evidence: "the sentence introducing it says 'using RGCR with spectral-weighted 1-hop-max random clustering', and the proof refers to the weighted 1-hop-max clustering"
      - choice: "Theorem 4.6 with weights"
        reading: "Theorem 4.6 holds for the weighted 1-hop-max clustering with any weights, as the proof asserts"
        evidence: "the proof begins 'with an identical proof, one can verify that Theorem 4.6 also hold with the weighed 1-hop-max clustering with any weights w'"
  - label: "Theorem 4.15"
    kind: result
    source: own
    statement: |
      Using RCGR with spectral-weighted
      1-hop-max clustering, if every node's response is within $[0, \bar Y]$ then
      \[\textstyle
      \var{\hat \tau _{\mathcal P} } \leq \frac{2}{n} \cdot  \bar Y^2 \lambda^* (d_{\max}+1) \kappa^3 (p^{- 1} + (1-p)^{-1}),
      \]
      for both independent and complete cluster-level randomization.
    inherits: ["Restricted growth", "Assumption 1"]
    depends_on: ["Theorem 4.14", "Theorem 4.8"]
    readings:
      - choice: "the abbreviation RCGR and the two-arm response bound"
        reading: "as in Theorems 4.14 and 4.8"
        evidence: "the text says 'by a proof identical to that of Theorem 4.8'"
  - label: "Equation (4.4)"
    kind: definition
    source: own
    statement: |
      One compromise is to use a proxy objective function that resembles
      the variance formula. We consider the following function
      \begin{equation}   \label{Eq:ProxyVariance}
      H(\bw) = \sum_{i=1} ^n \frac{1}{\prob{E_i ^\bOne \mid \mathcal P, \bw}},
      \end{equation}
      which overlooks the cross-terms and assumes a uniform response from all nodes.
      [...] However,
      one can obtain an upper bound of $H(\bw)$ using the exposure probability
      lower bound in \Cref{Thm:prob_LB_weighted}, \ie,
      \begin{equation}   \label{Eq:ProxyVarianceUB}
      \bar H(\bw) =\frac{1}{p} \sum_{i=1} ^n \frac{\sum_{j \in B_2(i) }w_j}{w_i},
      \end{equation}
    inherits: []
    depends_on: ["Theorem 4.11"]
    readings:
      - choice: "the equation number"
        reading: "the proxy H is (4.3) and the bound H-bar is (4.4); this entry is labelled by the second display it quotes"
        evidence: "Section 4 equations in source order: (4.1) the Monte Carlo estimator, (4.2) the eigenvector equation, (4.3) the proxy, (4.4) its upper bound"
  - label: "Theorem 4.16"
    kind: result
    source: own
    statement: |
      The minimum of $\bar H(\bw)$ of is achieved with uniform weighting, \ie,
      \[
      \bar H(\bOne) \leq \bar H(\bw)
      \]
      for any $\bw \in \real n _+$.
    inherits: []
    depends_on: ["Equation (4.4)"]
    readings:
      - choice: "the domain of w"
        reading: "strictly positive real weight vectors w in R^n_+"
        evidence: "the statement quantifies over w in R^n_+, and Section 4.2 requires w_i > 0 (a zero weight makes H-bar infinite)"
      - choice: "what 'the minimum' ranges over"
        reading: "the graph G and p are fixed; H-bar(1) <= H-bar(w) for every w, so uniform weights are a minimizer (not claimed unique)"
        evidence: "the statement is the inequality H-bar(1) <= H-bar(w) only"
  - label: "Theorem 4.17"
    kind: result
    source: own
    statement: |
      If the treatment effect of every node is constant across all nodes, \ie, $\tau_i \equiv \tau$,
      then using either GCR or RGCR scheme with $p = 0.5$, we have $\expect{\tilde \tau} = \tau$.
    inherits: ["Assumption 1"]
    depends_on: ["Equation (1.2)", "Equation (3.2)", "Complete randomization"]
    readings:
      - choice: "which designs the p = 0.5 restriction covers"
        reading: "both GCR and RGCR: 'using either GCR or RGCR scheme with p = 0.5' puts p = 0.5 on both"
        evidence: "the statement's single phrase 'with $p = 0.5$' follows both scheme names"
      - choice: "what tau-tilde is when no unit is exposed to an arm"
        reading: "not settled by the paper: the Hajek mean mu-tilde(z) is a ratio whose denominator is zero when no unit is exposed to z; the statement is read for E[tau-tilde] where tau-tilde is defined (finding 2 treats the unconditional case)"
        evidence: "the definition of mu-tilde in the introduction has the inverse of the sum of 1[E_i^z]/P(E_i^z) in front, with no convention for zero"
      - choice: "tau_i"
        reading: "tau_i = Y_i(1) - Y_i(0), the individual effect between the two global exposure conditions"
        evidence: "the text defines 'tau_i = Y_i(1) - Y_i(0)' immediately before the statement"
      - choice: "which probabilities the Hajek estimator uses under RGCR"
        reading: "the unconditional P(E_i^z | P) (the Hajek estimators are 'analogous, using the unconditional exposure probabilities')"
        evidence: "Section 3, last sentence of the analysis paragraph"
  - label: "Theorem 5.1"
    kind: result
    source: own
    statement: |
      Suppose $p = 1/2$ and $k = o(n)$, then as $n \rightarrow \infty$,
      \begin{itemize}
      \item with independent randomization, we have
      \[
      \var{\hat \tau} \rightarrow \frac{(2a+\tau)^2}{ k} + \frac{b^2 k}{\pi^2} (1 - \cos({2\pi}/{k})) = [(2a+\tau)^2 + 2b^2]\cdot \Theta(1/k),
      \]
      \item with complete randomization, we have
      \[
      \var{\hat \tau} \rightarrow \frac{b^2k^2}{\pi^2(k-1)} (1 - \cos({2\pi}/{k})) = 2b^2 \cdot \Theta(1/k),
      \]
      where $\hat \tau$ is the HT estimator of the GATE.
      \end{itemize}
    inherits: []
    depends_on: ["Equation (3.2)", "Complete randomization"]
    readings:
      - choice: "what complete randomization means on the ring, where all k arcs have the same size"
        reading: "a uniformly random set of k/2 arcs treated (a uniformly random matching), as the proof's covariance uses; Lean `ocDesign`"
        evidence: "the proof takes the two clusters paired with probability 1/(k-1); with the section 3 pairing and a fixed tie rule the limit differs (re-derivation review, 2026-12-14: 0.686 against 0.913 at k = 4)"
      - choice: "whether k grows with n"
        reading: "k is a fixed constant dividing n, and n tends to infinity along multiples of k"
        evidence: "the setup says 'With a constant k > 0 that divides n' and the stated limits depend on k; 'k = o(n)' in the statement cannot be meant for k growing, since a limit in n with a k-dependent value would not exist"
      - choice: "complete randomization when k is odd"
        reading: "not defined by the paper; the formalized case is even k, with exactly k/2 treated arcs, which is what the proof's 1/(k-1) covariance presupposes"
        evidence: "the proof's complete-randomization covariance uses a k/2 split; Section 3 defines complete randomization by pairing"
      - choice: "the angle and the response model"
        reading: "alpha_i = 2 pi i / n and the third response term uses sum over j in B_1(i) of z_j, not z_i"
        evidence: "the printed alpha_i = i/(2 pi n) does not go once around the cycle and the printed z_i does not depend on j (finding 7); the proof's boundary computations use the angle distance delta in [0, pi]"
symbols:
  - name: "B_r(i)"
    meaning: "the r-hop ball {j : dist(i, j) <= r}, which contains i; |B_1(i)| = 1 + d_i (Section 2.1)"
  - name: "P"
    meaning: "the random clustering generator and its law (Section 3); not the probability measure, which is written with the prob macro"
  - name: "bC, bc"
    meaning: "the random clustering and a realization of it, with C_j the label of the cluster of node j; under 1-hop-max a label is the maximizing draw X_k"
  - name: "Ybar"
    meaning: "the common upper bound on the potential outcomes in the variance results, with outcomes in [0, Ybar]"
  - name: "lambda*, w*"
    meaning: "the spectral radius of the adjacency matrix of the squared graph G_2 and its positive eigenvector (Equation (4.2))"
  - name: "tau_i"
    meaning: "the individual treatment effect Y_i(1) - Y_i(0); tau is the GATE mu(1) - mu(0)"
```

## Findings

### 1. Theorem 4.3's control half is false as stated

**The claim.** With 1-hop-max and independent cluster randomization, if
`|B₂(i)| − dᵢ ≥ 1/(1−p)` then `P[Eᵢ¹] ≥ (1/|B₂(i)|)·p/(1−p)` and
`P[Eᵢ⁰] ≥ (1/|B₂(i)|)·(1−p)/p`.

**The proof is right for treatment.** If `i` holds rank `k` in `B₂(i)`, the clusters meeting
`B₁(i)` are labeled by units of `B₂(i)` ranked at least as high as `i`, so there are at most
`min(k, dᵢ+1)` of them; averaging over the uniform rank gives
`P[Eᵢ¹] ≥ (p/m)[(1 − p^d)/(1 − p) + p^d (m − d)]` with `m = |B₂(i)|`, `d = dᵢ`
(`expProb_rgcr_unit_ge_geom`, the last display of the proof), and the condition
`m − d ≥ 1/(1−p)` makes the bracket at least `1/(1−p)` (`div_le_geom_bound_of_le`).

**Control needs the other condition.** "By symmetry" the control bound is the same argument with
`q = 1 − p`, which needs `m − d ≥ 1/(1−q) = 1/p`. With the printed condition the bound can
exceed one. On the path `0 — 1 — 2` at `p = 1/10`, unit 0 has `m − d = 3 − 1 = 2 ≥ 10/9`, but
the claimed bound is `(1/3)(9/10)/(1/10) = 3` (`rgcr_control_bound_counterexample`,
`test_thm_4_3_control_counterexample`). With `1/p` in place of `1/(1−p)` the control bound holds
(`expProb_rgcr_control_ge`). The two conditions coincide at `p = 1/2`, the case the paper's
remark after the theorem discusses.

### 2. Theorem 4.17 needs the Hájek estimator to be defined

**The claim.** With a constant unit effect `τᵢ ≡ τ` and `p = 1/2`, under GCR or RGCR,
`E[τ̃] = τ`.

**The proof** writes `μ̃(1) = τ + (∑ 1[Eᵢ¹]Yᵢ(0)/πᵢ)/(∑ 1[Eᵢ¹]/πᵢ)` and uses that flipping every
cluster's arm swaps `{1[Eᵢ¹]}` and `{1[Eᵢ⁰]}` in law. The first step divides by
`Ŵ¹ = ∑ᵢ 1[Eᵢ¹]/πᵢ`, which is zero whenever no unit is exposed to treatment, and that has
positive probability under any cluster design at `p = 1/2` (all clusters in control).

**What is true.** For any design with a measure-preserving involution that swaps the two
exposure conditions (`SwapsConditions`):

- conditionally on `A` = "both arms have an exposed unit", `E[τ̃ 1_A] = τ Pr(A)`, so
  `E[τ̃ | A] = τ` (`hajek_constant_effect_cond`);
- with `μ̃ := 0` when its denominator is zero, `E[τ̃] = τ Pr(Ŵ¹ ≠ 0)`, a bias of
  `−τ Pr(Ŵ¹ = 0)` (`hajek_constant_effect`).

Flipping all arms is such an involution for RGCR at `p = 1/2` (`rgcr_swapsConditions`), and
`Pr(Ŵ¹ = 0) ≥ (1 − p)ⁿ` (`rgcr_Pr_noExposure_pos`), so the unconditional statement fails for
every `τ ≠ 0` (`rgcr_hajek_bias`; exact check in `test_thm_4_17_hajek`). The bias is
exponentially small in `n`, so the paper's practical point stands.
`hajekY_eq_hajekMean` identifies `hajekY` with M16's `hajekMean`.

### 3. Lemma B.6 is false for the paper's complete randomization

**The claim.** For 1-hop-max and `dist(i, j) > 4`, `P[Eᵢ ∩ Eⱼ] ≤ P[Eᵢ]P[Eⱼ]` under complete
randomization (equality under independent randomization). Theorems 4.6–4.8 and 4.14–4.15 then
claim both designs, and so does Table 1.

**The design.** §3 defines complete randomization at `p = 1/2` as a stratified pairing: sort the
clusters by size, pair the two largest, then the third and fourth, and so on, and send one cluster
of each pair to treatment and the other to control ("complete randomization with other values of
`p` is implemented analogously"). The paper does not say how ties in size are broken or what
happens to an odd cluster out. `crDesign` and `crAssign` formalize the design with ties broken by
an arbitrary key, which may depend on the ranking, and a fair coin for an odd cluster.
`Pr_pairedArm` checks that each cluster is treated with probability 1/2 and `pairedArm_pair_ne`
that the two clusters of a pair get opposite arms. This is the design Theorems 4.6–4.8 refer to.

**The gap.** The proof conditions on the clustering and uses
`P[Eᵢ ∩ Eⱼ | C] ≤ P[Eᵢ | C]P[Eⱼ | C]` (true given the tie order), then says the last equality,
`E[P[Eᵢ | C]P[Eⱼ | C]] = P[Eᵢ]P[Eⱼ]`, "is verified in the proof for independent randomization".
That step needs `P[Eᵢ | C]` to depend only on the clusters near `i`. Under independent
randomization it is `p^|Sᵢ|`. Under the paper's design, given the tie order, it is `2^{-|Sᵢ|}` if
no two clusters of `Sᵢ` are paired with each other and 0 otherwise, and which clusters are paired depends on the sizes
of all clusters in the graph. So `P[Eᵢ | C]` and `P[Eⱼ | C]` can be correlated however far apart
`i` and `j` are.

**The counterexample** (`jointProb_cr_far_counterexample`). The graph has 22 units in four
components: the path `1 - 0 - 2`, two `K₄`s (units 3–6 and 7–10), and a hub 11 joined to every unit
of two `K₅`s (units 12–16 and 17–21) that are not joined to each other. Take `i = 0`, the center of
the path, and `j = 11`, the hub. They are in different components, so `dist(i, j) > 4`.

- The hub's component is one cluster of 11 units when the hub has the largest draw in it
  (probability 1/11). Otherwise the top unit's `K₅` and the hub form a cluster of 6 and the other
  `K₅` a cluster of 5. `S₁₁` is every cluster of the component. In the split case its two clusters
  are the two largest in the graph, so they form a pair and `E₁₁` is impossible:
  `P[E₁₁ | C]` is 1/2 or 0.
- The path is one cluster of 3 (probability 1/3) or clusters of 2 and 1, and `S₀` is all of them.
  The path's clusters come after the hub component's clusters and the two `K₄` clusters. A single
  path cluster gives `P[E₀ | C] = 1/2`. Two path clusters sit at positions 4 and 5 (counting from
  one) when the hub's component is one cluster, so they are in different pairs and
  `P[E₀ | C] = 1/4`. When the hub's component is split they sit at positions 5 and 6, which form a
  pair, and `P[E₀ | C] = 0`.
- So `P[E₀] = 2/11` and `P[E₁₁] = 1/22`, and both units can be exposed only when the hub's component
  is one cluster: `P[E₀ ∩ E₁₁] = (1/11)(1/2)(1/3) = 1/66`, against `P[E₀]P[E₁₁] = 1/121`. The ratio
  is 11/6, for either arm.

Whether two clusters are paired with each other depends on the parity of the number of clusters
before them in the size order, and that number depends on the whole graph. No cluster of `S₀`,
`S₁₁` or the rest ever ties in size with a cluster of another of these three groups, so the result
holds for every tie-breaking rule, deterministic or random. Lean proves it for a fair coin on an odd cluster out; the Python test covers every rule for an odd
cluster out: if that cluster is treated with probability `q`, the treated-arm ratio is
`(1/6 + q/3) / ((1/6 + q/3)/11 + 10q/33) > 1` (`test_counterexample_any_odd_cluster_rule`). An
independent simulation of the whole graph agrees (`test_counterexample_monte_carlo_whole_graph`).

**The search that found it.** The earlier enumeration (46 graphs with up to 8 units, largest ratio
0.74) was too small: the mechanism needs a few spacer clusters of intermediate size. On disjoint
unions, 1-hop-max clusters each component independently, so I computed each component's
distribution of cluster sizes by enumerating its rankings, then the pairing exactly with ties in
uniformly random order (checked against enumeration of the whole graph on graphs with up to 8
units). All runs are in exact rationals unless noted; `experiments/ugander_yin_b6_search.py`
reproduces them.

- Two marked components from all connected graphs with up to 4 units, blown up (each unit replaced
  by a clique, which scales every cluster), plus up to three reservoir components, at most 12
  units: largest ratio 1 for the paper's design (when a unit's neighborhood is always one cluster)
  and 53/63 = 0.84 for plain complete randomization.
- The same with at most 20 units, paper's design only (floating point): 27 counterexamples with
  random tie-breaking, the smallest with 18 units (the path's center; a blown-up paw graph; `K₃`
  and `K₄`; ratio 31/30).
- Counterexamples that hold for every tie-breaking rule (no cross-group ties): with blow-ups of the
  path and up to three cliques, at most 30 units, the smallest has 25 units (ratio 9/8), and the
  ratio reaches 3/2 at 26 units; with blow-ups of graphs with up to 4 units, none up to 21
  units; with uneven blow-ups of the path (blob sizes `x, y, z`), the smallest has 21 units
  (ratio 35/33) and the Lean example (22 units, blobs 5, 1, 5) has ratio 11/6.

**Plain complete randomization.** If instead a uniformly random half of the clusters is treated
(`K/2` of `K`, and for odd `K` either `⌊K/2⌋` or a coin between `⌊K/2⌋` and `⌈K/2⌉`), then
`P[Eᵢ | C] = (m)_a/(K)_a` with `a = |Sᵢ|`, `m` the number of clusters in the arm, and `(m)_a` the
falling factorial. It depends on the clustering only through `a` and `K`, with no parity effect.
On small graphs the lemma holds: the searches above give ratios at most 0.89 (`⌊K/2⌋` treated,
control arm, up to 18 units in floating point), and on the 22-unit graph the ratio is 46/135
(`test_plain_complete_randomization_on_counterexample`). It is false in general: finding 3b has a
561-unit weighted graph with ratio 1.0502 (2026-12-21). Weaker far-pair bounds are proved, one
multiplicative and one with an additive correction of order `(d_max + 1)/n`, and they give Theorems
4.6–4.9 with an additive term.

**What happens to Theorems 4.6–4.8.** Their proofs drop the far pairs by Lemma B.6, so for the
paper's design they, and Theorems 4.14–4.15, are unproved. On the counterexample graph the bound of
Theorem 4.6 still holds: the largest `Var Ŷ` over responses in `{0, 1}` is 0.461 against the bound
1.536, for both arms (`test_theorem_4_6_bound_still_holds_on_counterexample`). The bound's terms
`|B₄(i)|/πᵢ` count every unit near `i`, while positive far-pair terms arise only between units
whose clusters sit next to each other in the size order. Breaking the theorem would take order
`n²` far pairs with a positive excess bounded away from zero, so a pairing parity shared by order
`n` units. A rough calculation for the family above (a hub component and a blown-up path, any blob
sizes) puts the bound's own terms above the excess. That rough calculation was wrong for
some tie rules (finding 3a gives such a parity, and Theorems 4.14–4.15 fail with it) and, on a
family of unbounded degree, for every tie rule (finding 3d). Theorems 4.2 and 4.11 are unaffected: their proofs need only that each cluster gets
the arm with probability `q`, which holds here (`Pr_pairedArm`).

### 3a. Theorems 4.6–4.9 fail for the paper's design with index tie-breaking (2026-12-09)

**The family.** `m` copies of a 4-unit component: `a - c`, `c - b₁`, `c - b₂`, `b₁ - b₂` (so `c`
is joined to everything). Under 1-hop-max a component is one cluster of 4 when `c` has the top draw
(probability 1/4), clusters `{b₁, b₂, c}` and `{a}` of sizes 3 and 1 when `b₁` or `b₂` does (1/2),
and clusters `{a, c}` and `{b₁, b₂}`, both of size 2, when `a` does (1/4). Ties in size are broken
by the label's unit index, the stable sort a plain implementation gives, which `crAssign` allows
(a key constant in the ranking).

**The mechanism.** All size-2 clusters form one block in the sorted order, listed component by
component, so the two clusters of every `a`-top component are adjacent. They are paired with each
other exactly when the number of clusters before the block, `n_C + n_B`, is even. That is a single
parity bit, nearly a fair coin, shared by order `n` components. When it is even, no `c`, `b₁` or `b₂` of an
`a`-top component can be exposed; when it is odd, each is exposed with probability 1/4. So order
`n²` far pairs have `π_ij/(πᵢπⱼ)` bounded away from 1, which is exactly what the earlier rough
calculation ruled out for its family.

**The result** (`experiments/ugander_yin_paired_exact.py`, exact rationals). Take the treated arm,
`y = 1` at `c, b₁, b₂` and 0 at `a`. Given the component states σ, `P[Eᵢ | σ]` depends only on the
counts `(n_C, n_B, n_A)`, and by the law of total variance `Var Ŷ ≥ Var E[Ŷ | σ]`, which is a
finite multinomial sum. The lower bound tends to about 0.0044 while Theorem 4.6's bound
`(1/n²) Σᵢ 4/πᵢ` is about `11.2/n`:

| `m` | `n` | `Var Ŷ ≥` | Theorem 4.6 bound |
|---|---|---|---|
| 100 | 400 | 0.00539 | 0.0279 |
| 400 | 1600 | 0.00464 | 0.00697 |
| 600 | 2400 | 0.00455 | 0.00464 |
| 650 | 2600 | **0.00454** | 0.00429 |
| 800 | 3200 | **0.00451** | 0.00348 |

So Theorem 4.6 fails from `m = 650`, and Theorems 4.7–4.8 (which bound the variance by order
`1/n`) and Theorem 4.9 (`Var → 0`) fail on this bounded-degree family: the HT estimator is not
consistent. The exact marginals (`π_c = 0.28131`, `π_b = 0.40631`, `π_a = 0.375` at `m = 10`) match
a brute-force simulation of the whole design (0.2815, 0.4065, 0.3752 over 200,000 draws).
`experiments/ugander_yin_paired_parity.py` simulates `T = #` exposed centers: with index ties
`Var(T)/m²` tends to `1/1024`, as the parity argument predicts; with ties broken uniformly at random
`Var(T)/m` stays near 0.058, the `1/n` rate.

**Random tie-breaking.** With ties broken uniformly at random, a component's two equal clusters are
adjacent with probability of order `1/n`, the parity effect vanishes on this family, and the
simulation shows the `1/n` rate. That does not save Theorem 4.6: finding 3d gives a family with no
ties in size, where it fails under every tie rule, and a second family, with `κ ≤ 5`, on which
Theorems 4.7, 4.8 and 4.9(i) fail too. For a fixed maximum degree and random ties the bounds of
Theorems 4.6–4.8 do hold once `n` is large (also finding 3d).

**Lean** (`UganderYinPairedParity.lean`, namespace `PairedParity`, JRN-559). The formalization
uses the same graph, design, and index tie rule, but puts the responses at `b₁` and `b₂` only
(`y = 1` there, 0 at `a` and `c`). That avoids the edge case for `c`, and the result still
holds for both arms. What is proved, with no `sorry` and only the standard axioms:

- `E_top`: under the uniform ranking, the components' top units are i.i.d. uniform on the four
  units. Rotating each component's tokens is a bijection of rankings.
- `cpos_A0`, `cpos_A1`, `condB`: the position formula above and `P[E_b | θ] = 1/2`, `1/4` or
  `0`.
- `var_hatY_ge_exact`: `Var Ŷ ≥ (Cov(u_b, V)/π_b)²`, where `V = 1[n_C + n_B odd]`,
  `ρ = (−1/2)^m`, `Cov(u_b, V) = 1/64 − 9ρ/64 + ρ²/32` and `π_b = 13/32 + ρ/16`. The proof uses
  the law of total variance and then `Var Z ≥ 4 Cov(Z, V)²`, which holds because
  `Var V ≤ 1/4`. The bound tends to `1/676 ≈ 0.0015`, below the exact 0.0044 of the table but
  bounded away from zero.
- `var_hatY_ge`: `Var Ŷ ≥ 1/4000` for every `m ≥ 1`, and `≥ 1/1400` for `m ≥ 5`.
- `var_hatY_bound_counterexample`: for `m ≥ 11201`, `Var Ŷ` exceeds Theorem 4.6's bound, which is at most
  `8/m` since `|B₄(i)| ≤ 4` and `πᵢ ≥ 1/8` (`expProb_ge`). The threshold is loose. For the
  same responses (`y = 1` at `b₁, b₂` only) the Python lower bound `Var E[Ŷ | σ]` crosses the
  bound at `m = 1854` (`ugander_yin_paired_exact.py --responses b`); the table's `m = 650` is for
  responses at `c, b₁, b₂`.
- `var_htExp_consistency_counterexample`: the family has maximum degree 3 and restricted growth `κ = 4`. With
  `Yᵢ(1) = yᵢ` and `Yᵢ(0) = 0` (properly specified, in `[0, 1]`), `τ̂ = Ŷ¹`, so
  `Var τ̂ ≥ 1/4000`. Theorem 4.9's rate `(d_max + 1)²κ⁴/n = 4096/(4m)` plainly tends to 0; that
  limit is noted in the docstring, not stated in Lean.
- `var_hatY_spectral_counterexample`, `var_htExp_spectral_counterexample` (2026-12-14, JRN-718):
  Theorems 4.14–4.15 fail too. Every 2-ball is the unit's whole component, so the 2-hop matrix is
  block diagonal with all-ones `4 × 4` blocks, `λ* = 4`, and every Perron vector is constant on
  each component. Such weights give the same 1-hop-max clustering as unit weights, so the
  spectral-weighted design is the one above, whichever Perron vector is chosen. `ball_two_sum_le`
  checks the condition `∑_{j∈B₂(i)} wⱼ ≤ λwᵢ` with `λ = 4` that the Lean forms of 4.13–4.15
  assume. Theorem 4.14's bound `Ȳ²λ(d_max + 1)κ³/(pn)` is `512/m` and Theorem 4.15's
  `(2/n)Ȳ²λ(d_max + 1)κ³(1/p + 1/(1 − p))` is `2048/m`; `Var Ŷ ≥ 1/1400` (`m ≥ 5`) exceeds them
  for `m ≥ 716801` and `m ≥ 2867201` (`τ̂ = Ŷ¹` as above). The thresholds are loose for the same
  reason as Theorem 4.6's.
  Reading: the paper defines the spectral weights as the Perron eigenvector of the 2-hop matrix,
  which it calls irreducible, so it presupposes a connected graph without saying so. This family
  has `m` components, so the Perron vector is not unique (every choice gives the same design). The
  Lean statements refute the theorems in the form the library proves them (any positive weights
  with `∑_{j∈B₂(i)} wⱼ ≤ λwᵢ`); against the printed "spectral weights" form they refute it only if
  disconnected graphs are allowed. A connected variant is not formalized. Finding 3d's failure of
  Theorem 4.6 needs no such reading.

Not formalized: the table's sharper constants (the responses at `c` and the exact multinomial
sum) and the random-tie case (finding 3d).

Mirror: `experiments/ugander_yin_paired_brute.py` enumerates every ranking and coin for
`m = 1, 2` with the Lean responses and checks `π_b = 13/32 + ρ/16`, `var_hatY_ge_exact`,
`var_hatY_ge` and `πᵢ ≥ 1/8` exactly, for both arms (all pass).

### 3d. Theorem 4.6 fails for the paired design under every tie rule (2026-12-14, JRN-717)

**Question.** Finding 3a needs a fixed order inside a block of equal clusters. With ties broken
uniformly at random, do Theorems 4.6–4.8 hold as printed for the paired design?

**Answer.** Theorem 4.6 does not, whatever the tie rule (random, by index, or any key that depends
on the ranking), with clusters paired from the largest down as §3 describes. That proviso matters:
pairing from the smallest up makes the parity deterministic here, and leaving out a randomly chosen
cluster when the count is odd breaks the shared parity, so the family is no counterexample under
those rules (independent review, 2026-12-14). The family below has no two clusters
of equal size, so the parity of finding 3a arises without help from ties. Its maximum degree grows
like `n^{1/2}`, so the right sides of Theorems 4.7, 4.8, 4.14 and 4.15 are of order one there and
are not contradicted, and Theorem 4.9's hypotheses fail just outside case (i).

**Theorems 4.7–4.9 (2026-12-21).** Pen and paper plus exact checks; not in Lean. The two
random-ties results are for `p = 1/2` and responses in `[0, Ȳ]`; the paper states Theorem 4.9 for
any fixed `p`, and says only that other values are "implemented analogously".
- *Growing degree, any tie rule:* Theorems 4.7, 4.8 and case (i) of 4.9 are false. A family with
  `κ ≤ 5` and `d_max = o(n^{1/2})` has `liminf Var Ŷ ≥ 1/196` ("A family with bounded κ" below).
- *Random ties, every `n`:* the bounds hold with an extra term, `2ε + ε²` times `Ȳ²`, where
  `ε ≤ κ²(d_max + 1)³/n` ("Random ties: a bound" below). So case (ii) of Theorem 4.9 holds, and
  case (i) holds for `d_max = o(n^{1/3})`.
- *Random ties, fixed `d_max`:* the bounds of Theorems 4.6–4.8 hold as printed once
  `n ≥ 4(d_max + 1)^{18}`.

**The family.** For `m ≥ 1`:
- gadget `t = 0, …, m − 1`: two cliques of `s_t + 1` units sharing one unit `c_t` (a bowtie), with
  sides `A_t`, `B_t` of `s_t` units each, `s_t = 2m + 2t`;
- a coin: blobs `u`, `v`, `w` of `x`, `2x`, `x` units, `x = 4m`, with `u ∪ v` and `v ∪ w` cliques;
- a sink: one isolated unit.

So `n = 6m² + 15m + 1`. Unit weights, 1-hop-max, the paired design.

**Clusterings.** A side unit's closed neighborhood is its side plus `c_t`, and `c_t` sees the whole
gadget. If `c_t` has the gadget's top draw (probability `1/(2s + 1)`), the gadget is one cluster of
`2s + 1`. Otherwise the side holding the top draw forms a cluster of `s + 1` with `c_t`, and the
other side a cluster of `s`; each unit of that other side sees both clusters, each unit of the
winning side sees one. The coin is one cluster of `4x` when `v` holds its top draw (probability
exactly 1/2), and clusters of `3x` and `x` otherwise. Components are clustered independently.
These are checked by enumerating all rankings of small bowties and coins.

**No ties, one shared parity.** The window sizes `{s_t, s_t + 1}` are disjoint for different `t`
and all below `4m`; one-cluster gadgets have the distinct odd sizes `2s_t + 1 ∈ [4m + 1, 8m − 3]`;
the coin's clusters have sizes `4m`, `12m`, `16m`; the sink has size 1. No two clusters ever tie,
so the tie rule is never used. A split gadget's two clusters are the only clusters of sizes `s_t`
and `s_t + 1`, so they are adjacent in the order, and they form a pair iff the number of clusters
above them is even. Those clusters are the coin's one or two, every one-cluster gadget's, and both
clusters of every split gadget with larger `s`. So the parity `W` of that number is
`(coin clusters) + (one-cluster gadgets) mod 2`, the same for every split gadget, and because the
coin is fair and independent of the gadgets, `W` is a fair coin independent of every gadget's
state. The sink is always last, so no window cluster is ever the odd one out.

**Exposure probabilities.** For either arm, given the ranking, a side unit is exposed with
probability 1/2 when its gadget is one cluster or its own side holds the top draw, and with
probability `W/4` when the other side does: 0 when its two clusters form a pair, and 1/4 when they
lie in different pairs, whose coins are independent. So
`π_side = (5s + 4)/(8(2s + 1)) ≥ 5/16`, and `π_c = (s + 2)/(4(2s + 1))`.

**The lower bound.** Take `y = 1` on side units and 0 elsewhere (`Ȳ = 1`). By the law of total
variance, `Var Ŷ ≥ Var E[Ŷ | ranking] ≥ Var E[Ŷ | W] = D²/4`, where

`D = E[Ŷ | W = 1] − E[Ŷ | W = 0] = (1/n) ∑_t 2s_t · (s_t/(4(2s_t + 1)))/π_side(s_t)
   = (4/n) ∑_t s_t²/(5s_t + 4) → 2/5`,

so `Var Ŷ ≥ D²/4 → 1/25`. Theorem 4.6's right side is `O(1/m) = O(n^{-1/2})`: `|B₄(i)|` is the size
of `i`'s component and `πᵢ ≥ 1/8` for every unit, so it is at most `(8/n²) ∑ |component|²`, of
order `m³/m⁴`. With the exact exposure probabilities it is about `3.3/m`:

| `m` | `n` | `d_max` | `Var Ŷ ≥ D²/4` | Theorem 4.6 bound |
|---|---|---|---|---|
| 10 | 751 | 159 | 0.0226 | 0.351 |
| 50 | 15751 | 799 | 0.0354 | 0.0681 |
| 91 | 51052 | 1455 | **0.03739** | 0.03704 |
| 100 | 61501 | 1599 | **0.0376** | 0.0337 |
| 1000 | 6015001 | 15999 | **0.0398** | 0.0033 |

The bound fails from `m = 91` on. The full variance is larger: by exact enumeration of all
component states for `m ≤ 4` (where the bound still holds), `Var Ŷ = 0.041, 0.077, 0.083, 0.084`
against `D²/4 = 0.0007, 0.0039, 0.0076, 0.0109`; the excess is a within-ranking term of order
`1/m`. All pairs of units in different gadgets are far apart (different components), and for
gadgets not adjacent in the size order `π_ij/(πᵢπⱼ)` tends to `1 + 1/25` (1.030 for gadgets 0 and
3 at `m = 4`); for adjacent gadgets it is below one, because their window clusters can share a
pair. So the far-pair excess that Lemma B.6 rules out is shared by order `n²` pairs, as in finding
3a, but without a tie rule.

**Theorems 4.7–4.9 and 4.14–4.15 on this family.** `d_max = 16m − 1` (the coin's `v` units) and
`κ = 2` (`|B_{r+1}(i)| ≤ 2|B_r(i)|` for `r ≥ 1`). Theorem 4.7's right side
`(d_max + 1)²κ⁴/(pn)` is about 1400 here, and Theorem 4.14's `λ(d_max + 1)κ³/(pn)` (unit weights,
`λ` the largest component, `16m`) is of order one too: neither is contradicted. Theorem 4.9 case
(i) needs `κ` fixed and `d_max = o(n^{1/2})`; here `d_max ≈ 6.5 n^{1/2}`. Still, with
`Yᵢ(0) = 0`, `τ̂ = Ŷ¹` and `liminf Var τ̂ ≥ 1/25`, while under independent randomization on the
same graphs `Var τ̂` is at most Theorem 4.6's bound, `O(n^{-1/2})`. The paired design loses
consistency at `d_max = Θ(n^{1/2})`, where independent randomization keeps it.

This construction cannot go lower. It needs windows of distinct sizes, each at most
`d_max + 1`, so the units sharing the parity number at most about `(d_max + 1)²`, a vanishing
fraction of `n` when `d_max = o(n^{1/2})`. The next family gets around that by making the parity
matter only in rare events that carry a constant share of the exposure probability.

**A family with bounded κ: Theorems 4.7, 4.8 and 4.9(i) fail under every tie rule.** Pairs are
formed from the largest cluster down, as above. Fix `0 < η < 1/2` and let `X → ∞`.

*Gadget* `(x, h)`, with `h = ⌈X^{1/2}⌉`: a clique `J` of `g = 2x + h` units; `h` units `P` with no
edges among them; one unit `z`. `z` is joined to all of `P` and to `x` units `J₁ ⊂ J`; put
`J₂ = J ∖ J₁`. Each `p ∈ P` is joined to a set `J_p ⊂ J`, chosen by independent coins of
probability 1/4; `P_j = {p : j ∈ J_p}`. The graph is `m = ⌊X^{3/2−η}⌋` gadgets, with `x` running
cyclically over the even integers in `[X, 1.05X]`; a coin component with blobs of `2X, 4X, 2X`
units, built as above; and two isolated cliques ("spacers") of each size `1, …, h + 2`. Weights
are 1, `y = 1` on the `J` units and 0 elsewhere, and `Yᵢ(0) = 0`.

*Parameters.* `n ~ m · E[g]`, between `2X^{5/2−η}` and `2.1X^{5/2−η}` up to a factor `1 + o(1)`
(the spacers have `O(X)` units), and the `J` units are a `1 − o(1)` share of `n`.
`d_max = 8X − 1` (the coin). `κ ≤ 5` for large `X`: `|B₁(p)| ~ g/4`, `|B₁(z)| ~ g/2`,
`|B₁(j)| ≥ g`, and a gadget has `g(1 + o(1))` units. So
`(d_max + 1)²κ⁴/n = O(X^{−1/2+η}) → 0`, and `d_max = o(n^{1/2})` with `κ` fixed.

*The random graph.* `X^{O(log X)}` events are needed below, each failing with probability
`exp(−X^{c})` by Chernoff, so some choice of the sets `J_p` satisfies all of them. For
`K = ⌊α log X/log(4/3)⌋` with `0.415 < α < 1/2`, so that `h(3/4)^K = X^{1/2−α+o(1)} → ∞` as a
power of `X` and `2^{−K} = X^{−2.409α} = o(1/X)`:
- (Q1) for distinct `j, j₁, …, j_k ∈ J`, `k ≤ K`, the set `P_j ∩ P_{j_k} ∖ ∪_{l<k} P_{j_l}` has more
  than two elements, and so has `P_j ∖ ∪_{l≤k} P_{j_l}`;
- (Q2) for each fixed `k`, `|P_{j_k} ∖ ∪_{l<k} P_{j_l}| = (1/4)(3/4)^{k−1}h(1 + o(1))` and
  `|P ∖ ∪_{l≤k} P_{j_l}| = (3/4)^k h(1 + o(1))`;
- (Q3) for `r ≤ 3` units of `P`, `|J ∖ ∪ J_p| = (3/4)^r g(1 + o(1))`, and `|J_p| ~ g/4`.

*Active gadgets.* Call a gadget active when `z` has its top draw and the top draw of `J` beats all
of `P`. This has probability `(1/(g + h + 1)) · g/(g + h) ~ 1/g`. Then `z` labels `J₁ ∪ P ∪ {z}`
(`x + h + 1` units) and the top unit of `J` labels `J₂` (`x + h` units); there is no other cluster,
and every `j ∈ J` sees both.

*No other cluster is in the window* `I = [X + h, 1.05X + h + 1]`, except in the event `B` that both
`z` and some `p` beat all of `J`, of probability at most `h · 2/((g + 1)(g + 2)) = O(h/g²)`.
A cluster labelled by a `p` has at most `2 + |J_p| < X` units (it can contain `z`). If `z` does not beat all of `J`, its
cluster has no unit of `J`, so at most `h + 1` units. All units of `J` not taken by `z` or a `p`
go to the top unit of `J`, so the other `J` labels have clusters inside `P ∪ {z}`. If `z` does not beat
all of `J`, the top unit's cluster has `(3/4)^r g(1 + o(1)) + O(h)` units, `r` being the number of
`p`'s above it: at least `1.125X(1 + o(1))` for `r ≤ 2`, and at most `0.89X(1 + o(1))` for
`r ≥ 3`. The coin's clusters have at least `2X` units and the spacers at most `h + 2`.

*The parity.* Let `W` be the parity of the number of clusters with more than `1.05X + h + 1` units.
The coin adds one cluster or two with probability 1/2 each, so `W` is a fair bit independent of
the gadgets' clusterings. Let `Good` be the event that no gadget is in `B` and no two active
gadgets have the same `x`. On `Good`, each active gadget's two clusters are adjacent in the order,
whatever the tie rule, and the clusters above them inside `I` come in twos, so they form a pair iff
`W = 0`. A unit `j` of an active gadget is then exposed with probability `W/4`. Given that a
gadget is active, `P(Goodᶜ)` is at most

`m · O(h/X²) + (m · m/(0.02X) · 1/X²)(1 + o(1)) + O(m/X²) = O(X^{−η}) + O(X^{−2η}) + o(1) → 0`.

*The exposure probabilities.* `πⱼ ≤ E[2^{−aⱼ}]`, `aⱼ = |Sⱼ|`. With `j₁, j₂, …` the units of `J` in
decreasing order of draws, up to `o(1/g)`:
- `aⱼ = 1`: some unit is joined to all of `B₁(j)`, which by (Q1) is only `j`, so `j` beats
  the rest of `J`: at most `(1/2)(1/g)`;
- active: `(1/4)(1/g)`;
- `j` beats all of `J`, or `z` does, but some `p` beats all of `J`: `O(h/g²) = o(1/g)`;
- exactly `i ≥ 1` units of `J` above `z`, `i ≤ K` (probability `1/(g + 1)` for each `i`), `j` not
  one of them, and no `p` above `z`: by (Q1), each of `j₁, …, j_i` and `z` labels a unit of `P_j`,
  so `aⱼ = i + 1`, and the sum is at most `∑ᵢ 2^{−i−1}/g = (1/2)(1/g)`;
- `j = j_i` with `2 ≤ i ≤ K`, no `p` above `j_i`, and `z` below it: `aⱼ ≥ i`, so at most
  `∑_{i≥2} 2^{−i}/g = (1/2)(1/g)`;
- the last two cases with some `p` above `z`, or above `j_i`: at most `∑_{i≤K} O(ih/g²) = o(1/g)`;
  `j` and `z` both among the top `K + 1` of `J ∪ {z}`: `O(K²/g²) = o(1/g)`;
- neither `j` nor `z` among the top `K`: at least three `p`'s above `j_K` has probability
  `O((Kh/g)³) = o(1/g)`; otherwise, by (Q1), each of `j₁, …, j_K` labels some unit of `P_j`, so
  `aⱼ ≥ K` and the contribution is at most `2^{−K} = o(1/g)`.

So `πⱼ ≤ (7/4 + o(1))/g`.

*Pairs outside active gadgets do not matter.* Let `vⱼ` be the probability that `j` is exposed given
the ranking and the order: `2^{−aⱼ}`, or 0 if two clusters of `Sⱼ` are paired. Two clusters whose
sizes differ by at least 2, both at most `h + 1`, or one at most `h + 1` and one larger than
`h + 2`, are not adjacent in the order: two spacers lie strictly between them. In the fourth and
fifth cases with `i ≤ i₀` (`i₀` fixed), (Q2) gives the sizes inside `P` up to `1 + o(1)`:
`(1/4)(3/4)^{k−1}h` for `j_k`, `2 ≤ k ≤ i`, and `(3/4)^i h` for `z`. They are distinct multiples of
`h`, since `(3/4)^s = 1/4` has no integer solution, so for large `X` no two clusters of `Sⱼ` are
paired. The cases `i > i₀` contribute at most `2 · 2^{−i₀}/g`, and `i₀` is arbitrary. So units
outside active gadgets change `E[vⱼ | W = 1] − E[vⱼ | W = 0]` by `o(1/g)`.

*Conclusion.* With `D = E[Ŷ | W = 1] − E[Ŷ | W = 0]`,

`D ≥ (1/n) ∑_{j ∈ J units} [(1/4)(1/g)(1 − o(1)) − o(1/g)]/πⱼ ≥ (1/4)/(7/4) − o(1) = 1/7 − o(1)`,

and `Var Ŷ ≥ Var E[Ŷ | W] = D²/4`, so `liminf Var Ŷ ≥ 1/196`, for either arm by symmetry of the
design. The right sides of Theorems 4.7 and 4.8 tend to 0, so both fail for large `X`, and since
`τ̂ = Ŷ¹`, `Var τ̂` does not tend to 0 although `κ ≤ 5` and `d_max = o(n^{1/2})`: case (i) of Theorem
4.9 fails. Here `d_max` is of order `n^{2/(5−2η)}`, just above `n^{2/5}`. The constant is not
sharp: `W` is fair, so active gadgets contribute `1/8`, not `1/4`, to `gπⱼ`. That makes the sum
`13/8` and `D → 2/13`, which gives `1/169` (independent review).

*What the numbers show, and what they don't.* Simulating rankings of one gadget finds exactly two
clusters of the stated sizes in every active ranking. Simulating whole graphs finds `vⱼ = 0` for
`W = 0` and `1/4` for `W = 1` in every active gadget without a tie or stray. The variance failure
itself has not been seen numerically: at sizes that can be simulated `D` is indistinguishable from
0, because the last case above decays slowly. An exact recursion for it (ignoring the `p`'s that
beat `J`'s top units) gives, for `h = g^{1/2}`, `g · E[2^{−aⱼ}] ≈ 36, 23, 14, 9` at
`g = 10⁴, 10⁵, 10⁶, 10⁷`, falling at the predicted rate `g^{−0.2}`. The failure is asymptotic, and
no explicit `n` at which the bound fails is computed.

*Review (2026-12-21).* Two independent reviewers rederived this family's argument and the
random-ties bound below, and found no error beyond wording and scope, now fixed. Reports:
`~/data/experiment-lib/logs/jrn-717/review-counterexample/` and `review-bound/`.

**Random ties: a bound for every graph.** Take `p = 1/2`. Clusters are paired from the largest
down, an odd cluster out gets its own fair coin (the paper specifies neither ties nor the odd
cluster), and ties are broken by a uniformly random order, independent of the ranking and coins.
The proof drops negative far-pair terms, so it needs responses of one sign: `yᵢ ∈ [0, Ȳ]`.
Write `A = d_max + 1`, `b = max |B₂(i)| ≤ κA`,
`uⱼ = 2^{−aⱼ}`, `wⱼ = uⱼ` if two clusters of `Sⱼ` are paired and 0 otherwise. Given the ranking and
the order, `j` is exposed with probability `uⱼ − wⱼ`, so `πⱼ = E uⱼ − E wⱼ`.

*Step 1 (far pairs).* If `dist(i, j) > 4`, then `Sᵢ` and `Sⱼ` are disjoint. Given the ranking and
order, both units are exposed with probability at most `uᵢuⱼ`: `2^{−aᵢ−aⱼ}`, or 0 if any two
clusters of `Sᵢ ∪ Sⱼ` are paired, including one of `Sᵢ` with one of `Sⱼ`. An odd cluster out has its own fair coin.
`aᵢ` and `aⱼ` are independent (Lemma 4.1), so with `eⱼ = E wⱼ/πⱼ`,
`π_ij ≤ E uᵢ · E uⱼ = πᵢπⱼ(1 + eᵢ)(1 + eⱼ)`.

*Step 2 (few units see a pair).* Given the clustering, `∑ⱼ E wⱼ ≤ (2A − 1)b/4`. A cluster lies in
`B₁` of its label, so sizes are at most `A` and there are at most `A` size classes. In a class of
`L ≥ 2` clusters in random order, two given clusters are paired with probability at most
`1/(L − 1) ≤ 2/L`, whatever the parity of the number of clusters above the class. If `Sⱼ` has `s`
clusters in the class, it has at most `s(aⱼ − 1)/2` pairs there, and `2^{−a}(a − 1) ≤ 1/4`, so the
class contributes at most `(1/(4L)) ∑ⱼ s ≤ b/4`: a cluster is seen only by units of `B₂` of its
label. At most `A − 1` pairs straddle two classes, whatever the order, and each is seen by at most
`b` units with `uⱼ ≤ 1/4`. The bound holds for every clustering, so the dependence of the class
sizes on the ranking does not matter.

*Step 3.* `πⱼ ≥ 1/(2b)` (Theorem 4.2), so `∑ⱼ eⱼ ≤ nε` with `ε = Ab²/n ≤ κ²(d_max + 1)³/n`. Theorem
4.6's argument bounds the pairs with `dist ≤ 4`, and the far pairs add at most
`(Ȳ²/n²) ∑ᵢⱼ [(1 + eᵢ)(1 + eⱼ) − 1]`:

`Var Ŷ ≤ (Ȳ²/n²) ∑ᵢ |B₄(i)|/πᵢ + Ȳ²(2ε + ε²)`.

Theorem 4.7 gets the same extra term, and Theorem 4.8 four times it. So `Var τ̂ → 0` if
`(d_max + 1)²κ⁴/n → 0` and `κ²(d_max + 1)³/n → 0`. Case (ii) of Theorem 4.9 gives
`κ²(d_max + 1)³ = o(n^{5/6})`, so it holds as stated; case (i) holds for `d_max = o(n^{1/3})`.
Between `n^{1/3}` and `n^{2/5}` case (i) is open.

**Random ties, fixed degree: the printed bounds hold for large `n`.** Take `Ȳ = 1`, `d_max ≥ 1`,
`β = max |B₄(i)|`, `gⱼ = yⱼ/πⱼ ≤ 2b`, `U = ∑ⱼ gⱼuⱼ`, `V = ∑ⱼ gⱼwⱼ`. Near pairs contribute at most
`∑ᵢ |B₄(i)|(1/πᵢ − 1)` to `n² Var Ŷ`, so the printed bound has `∑ᵢ |B₄(i)| ≥ n` to spare. Far pairs
contribute at most `∑_{far} gᵢgⱼ Cov(uᵢ − wᵢ, uⱼ − wⱼ)`. Since `Cov(uᵢ, uⱼ) = 0` for far pairs, that
equals

`−2 Cov(U, V) + Var V + ∑_{near} gᵢgⱼ[Cov(uᵢ, wⱼ) + Cov(wᵢ, uⱼ) − Cov(wᵢ, wⱼ)]`.

- `Var U ≤ nβ(2b)²/16`, as only near pairs count and `0 ≤ uⱼ ≤ 1/2`.
- `E V² ≤ (2b)² E(∑ⱼ wⱼ)² ≤ (2b)²(9/16)A²b²`. With `q = Ab/4`, the pairs that straddle classes
  contribute at most `q` to `∑ⱼ wⱼ`, always. For pairs inside classes the mean is at most `q`; two
  disjoint pairs of one class are both paired with probability at most `3/(L − 1)²`, different
  classes are independent, and a pair has total weight at most `b/4`, so the second moment is at
  most `3q² + (b/4)q ≤ (7/2)q²` (`A ≥ 2`). So `E(∑ⱼ wⱼ)² ≤ 2(7/2)q² + 2q² = 9q²`.
- The near bracket is at most `(1/2)E wⱼ + (1/2)E wᵢ + (1/4)E wⱼ`, so that sum is at most
  `(2b)²β(5/4)(Ab/2) = (5/2)Aβb³`.

The far pairs therefore contribute at most `(3/2)Ab³(nβ)^{1/2} + (9/4)A²b⁴ + (5/2)Aβb³`. With
`b ≤ A²` and `β ≤ A⁴` this is at most `n` once `n ≥ 4A^{18}`. From there on Theorem 4.6's bound
holds as printed, and with it those of Theorems 4.7 and 4.8. The threshold is crude. For smaller
`n` nothing is proved without the extra term; the exact checks below found no violation. The
bowtie family and the family with bounded `κ` do not contradict this: their degrees grow with `n`.

**The four-unit family with random ties.** On finding 3a's family with ties broken uniformly at
random, the exact exposure probabilities come from a multinomial sum over the component states, with
the probability that a component's two size-2 clusters form a pair inside a randomly ordered block
of `L` equal clusters (`1/(L − 1)` for even `L` and `1/L` for odd `L` after an even number of
clusters; `(L − 2)/(L(L − 1))` and `1/L` after an odd number). A simulation of 20,000 draws, with
`E Ŷ` matching `3/4`, gives `n Var Ŷ ≈ 0.63` (`m = 10`), `0.45` (`m = 100`), `0.44` (`m = 400`),
`0.43` (`m = 1600`), against `n` times Theorem 4.6's bound, about 10.4. That agrees with the result
for fixed degree, with room to spare.

**Reproduce the 2026-12-21 results.** `experiments/ugander_yin_paired_gadget.py` (`gadget`, `whole`,
`limit`); logs in `~/data/experiment-lib/logs/jrn-717/`. Mirror:
`tests/test_exact_ugander_yin_paired_tie_bound.py`: on eleven graphs with up to nine units, every
ranking and every order of tied clusters, in exact rationals, for steps 1 to 3, the bound with
the extra term, and the printed bound of Theorem 4.6 for the worst responses in `{0, 1}`; the
pairing probabilities by enumeration for `L ≤ 7`; the arithmetic of the threshold for `A < 40`; and
the clusters and probability of the active event on nine-unit gadgets.

**Reproduce.** `experiments/ugander_yin_paired_random_ties.py` (`bowtie`: the exact table and the
crossing `m = 91`; `brute`: a simulation of the whole graph, unit draws, sort, random or index ties,
pairs and coins, which matches the exposure probabilities and the conditional means given `W` for
`m = 2, 3`; `four`: the bounded-degree simulation). Mirror:
`tests/test_exact_ugander_yin_paired_random_ties.py` (15 tests): the clusterings of bowties with
`s ≤ 3` and coins with `x ≤ 2` by enumerating rankings; for `m ≤ 4`, every combination of
component states with the clusters sorted and paired as the paper does, checking that no two
clusters tie, that a window is a pair iff `W` is even, the closed forms of `π`, `D` and the bound,
`Var Ŷ ≥ Var E[Ŷ | ranking] ≥ D²/4` exactly, and the far-pair ratios; the crossing `m = 91`.

### 3b. Plain complete randomization: Theorems 4.6–4.9 with an additive term (2026-12-09)

**The design** (`UganderYinPlainComplete.lean`, namespace `PlainCR`). Given the `K` clusters of
1-hop-max, a fair coin picks `t = ⌊K/2⌋` or `⌈K/2⌉`, and a uniformly random `t`-subset of the
clusters is treated (`halfSub`, `halfDesign`, `pcrDesign`). It is the plain complete
randomization of finding 3 with the coin rule for odd `K`, at `p = 1/2`, the only case the paper
spells out for complete randomization (§3 says other values of `p` are "implemented
analogously"). Other values of `p` are not treated here. Every cluster gets each arm with probability exactly 1/2
(`halfDesign_marginal`), so Theorems 4.2 and 4.11 hold as stated (`pcr_expProb_ge`).

**Why the far pairs are nearly independent.** Given the clustering, all `a` clusters of a set `S`
are in arm `x` with probability `C(K − a, s)/C(K, s)` for the appropriate `s ∈ {⌊K/2⌋, ⌈K/2⌉}`
(`Pr_subDesign_subset`, `Pr_subDesign_disjoint`, `avoid`). Each added cluster multiplies it by
`(K − a − s)/(K − a)`, which is within `(a + 1)/(2(K − a))` of 1/2. So for `a ≤ M < K` and
`β = M/(K − M) ≤ 1`, the probability lies between `(1 − β)^a 2^{−a}` and `(1 + β)^a 2^{−a}`
(`two_pow_avoid_bounds`, `halfSub_bounds`): within a factor `(1 ± β)^a` of its value under
independent randomization. 1-hop-max has `K ≥ n/(d_max + 1)` clusters (`card_univ_le_labels`),
and `|Sᵢ| ≤ A := d_max + 1`, so `β ≤ β̄ = 2A²/(n − 2A²)` uniformly over clusterings
(`pcr_cond_bounds`). For `dist(i, j) > 4`, `|Sᵢ|` and `|Sⱼ|` are independent (Lemma 4.1), and

- `πᵢ ≥ (1 − β̄)^A E[2^{−|Sᵢ|}]`,
- `π_ij ≤ (1 + β̄)^{2A} E[2^{−|Sᵢ|}] E[2^{−|Sⱼ|}]`,

so `π_ij ≤ ((1 + β̄)/(1 − β̄))^{2A} πᵢπⱼ = (n/(n − 4A²))^{2A} πᵢπⱼ` whenever `n > 4A²`
(`pcr_far_pair`).

**The theorems.** Let `γ = (n/(n − 4A²))^{2A} − 1 ≤ exp(8A³/(n − 4A²)) − 1`
(`rho_pow_le_exp`), which is `O((d_max + 1)³/n)`.

- `var_hatY_le_far`: Theorem 4.6's argument for any design whose far pairs satisfy
  `π_ij ≤ (1 + γ)πᵢπⱼ` gives `Var Ŷˣ ≤ (1/n²) ∑ᵢ Ȳ²|B₄(i)|/πᵢ + γȲ²`. The far pairs are at most
  `n²` terms, each at most `γ yᵢyⱼ ≤ γȲ²`; dividing by `πᵢπⱼ` is what the multiplicative form
  saves, so no `1/π²` factor appears.
- `var_hatY_pcr_le` (any positive weights): the paper's bound plus `γȲ²`.
- `var_hatY_pcr_le_growth`: `Var Ŷˣ ≤ 2Ȳ²(d_max + 1)²κ⁴/n + γȲ²`, the paper's bound at `p = 1/2`
  plus `γȲ²`.
- `var_htExp_pcr_le`: `Var τ̂ ≤ 8Ȳ²(d_max + 1)²κ⁴/n + 4γȲ²`.
- `tendsto_var_htExp_pcr`: `Var τ̂ → 0` if `n → ∞`, `(d_max + 1)²κ⁴/n → 0` and
  `(d_max + 1)³/n → 0`. The paper's second case (`κ, d_max = o(n^{1/6})`) holds with the
  printed rates, at `p = 1/2` (`tendsto_var_htExp_pcr_of_small_kappa`). Its first case (`κ` fixed, `d_max = o(n^{1/2})`) is proved with
  `d_max = o(n^{1/3})` (`tendsto_var_htExp_pcr_of_const_kappa`). The stronger rate is a limitation of this
  proof, removed below.

**Lemma B.6 is false for this design too (JRN-716, 2026-12-21).** `π_ij ≤ πᵢπⱼ` fails for some far
pairs under plain complete randomization, so it cannot be used to drop the `γȲ²` term. A different
argument replaces the term by one of the paper's own order. This supersedes the 2026-12-14 text,
which called the lemma open.

- *What is true given the clustering.* Write `h(K, a)` for the probability, given `K` clusters and
  averaged over the coin, that `a` fixed clusters are all in arm `x` (the same for both arms).
  Then `h(K, a + b) ≤ h(K, a) h(K, b)` for `K < 60` and `a, b ≤ 7`
  (`test_lemma_B_6_conditional`), and `h(K, 1) = 1/2` for every `K`.
- *Why the lemma fails.* `K` is shared, and it can depend on `|Sᵢ|`. Since `πᵢ = E[h(K, |Sᵢ|)]`
  weights rankings by about `2^{−|Sᵢ|}`, a local event that lowers `|Sᵢ|` by one while `K` rises
  shifts the weighted law of `K` up, which raises `E h(K, |Sⱼ|)`.
- *The counterexample.* Edges `i–y`, `i–u`, `y–u`, `u–c`, and `c–x_k` for `k ≤ 500`; in a second
  component, a star with center `j` and 56 leaves. Weights: 1 on `i`, `u`, `j`; 1000 on `y`, `c`,
  `x_k`; `2^66` on the leaves of `j`. `|Sᵢ| = 2` exactly when `c` ranks above all of
  `i`, `u`, `y`, and `|Sᵢ| = 1` otherwise; the higher `c` ranks, the fewer `x_k` are clusters. With 561 units,
  `π_ij/(πᵢπⱼ) = 1.0502` in exact rationals, for both arms
  (`test_lemma_B_6_fails_plain_complete`; the laws of `(|S|, K)` are checked against enumeration
  in `test_counterexample_laws_bruteforce`). Not in Lean. An independent recomputation with separate
  code gives the same ratio.
- *A connected counterexample* (independent review, 2026-12-21). Join one leaf of `c` to one leaf of
  `j`, so that `i` and `j` are at distance 5, and give the leaves of `j` weight `2^200`. The ratio is
  at least 1.05009. How it was checked: the exact law of `(|Sᵢ|, K)` given that all leaves of `j`
  outrank every other unit, plus a bound of `56 · 502003/2^200` on the probability that they do not;
  the law was compared with enumeration on graphs with up to four leaves at `c`
  (`~/data/experiment-lib/logs/jrn-716/`, `review-maths/claim_a.py` and `bridge_check.py`). It is
  not in the test suite and not in Lean.
- *Unweighted graphs.* A unit of integer weight `w` can be replaced by `w` units with the same
  closed neighborhood without changing the law of `(|Sᵢ|, K)`: only the highest-ranked of them can
  be a label (`test_integer_weights_are_unit_weight_cliques`). So the lemma also fails for unit
  weights, on a graph with about `4 × 10^21` units. No small unweighted counterexample is known: over
  all pairs of connected graphs on at most seven units the largest ratio is 0.786 in floating point
  (`~/data/experiment-lib/logs/jrn-716/pair_search.py`).
- *Where it does hold.* If `|Sᵢ| = 1` always or `|Sⱼ| = 1` always, it holds, because
  `h(K, 1) = 1/2` and `h(K, a + 1) ≤ h(K, a)/2`. A class of graphs with random `|Sᵢ|` and `|Sⱼ|`
  where it holds is not identified.

**The repair at the paper's rate** (`UganderYinPlainSharp.lean`, in Lean, any positive integer
weights, every `n`).

1. Averaging over the coin gives `1 − a(a − 1)/K ≤ 2^a h(K, a) ≤ 1`
   (`one_sub_le_two_pow_avoidAvg`, `two_pow_avoidAvg_le_one`).
2. The upper bound and Lemma 4.1 give `π_ij ≤ pᵢpⱼ` with `pᵢ = E 2^{−|Sᵢ|}`. The lower bound,
   `a(a − 1)/2^a ≤ 3/4` and `K ≥ n/(d_max + 1)` give `pᵢ ≤ πᵢ + δ` with `δ = 3(d_max + 1)/(4n)`
   (`pow_clusSet_le_expProb_add`). So `π_ij ≤ (πᵢ + δ)(πⱼ + δ)` (`pcr_far_pair_add`).
3. Theorem 4.6's argument with pairwise factors (`var_hatY_le_far_pairwise`) gives
   `Var Ŷ ≤ (1/n²) ∑ᵢ Ȳ²|B₄(i)|/πᵢ + ((1 + u)² − 1)Ȳ²`, `u = (1/n) ∑ᵢ δ/πᵢ`
   (`var_hatY_pcr_le_sharp`).

With unit weights `u ≤ 3κ(d_max + 1)²/(2n)` (`var_hatY_pcr_le_growth_sharp`,
`var_htExp_pcr_le_sharp`), and for Theorems 4.14–4.15 `u ≤ 3λ(d_max + 1)/(2n)`
(`var_hatY_pcr_le_of_ball_sum_le_sharp`, `var_htExp_pcr_le_of_ball_sum_le_sharp`). Because
`κ ≥ 1`, the extra term is at most a constant times the paper's `Ȳ²(d_max + 1)²κ⁴/n` whenever that
rate is bounded. So Theorem 4.9 holds for plain complete randomization under the condition used for
independent randomization, `(d_max + 1)²κ⁴/n → 0` (`tendsto_var_htExp_pcr_sharp`), and its first
case holds with the printed rates, `κ` fixed and `d_max = o(n^{1/2})`, at `p = 1/2` and for plain
complete randomization. The paper's own design is the paired one, which this does not cover
(`tendsto_var_htExp_pcr_of_const_kappa_sharp`; witness `tendsto_var_htExp_pcr_cliques_pow3`, with
`d_max` of order `n^{1/3}`, outside the earlier `o(n^{1/3})`).

**Still open.** Whether Theorems 4.6–4.8 and 4.14–4.15 hold for this design with the printed
constants and no extra term. The counterexample refutes the lemma for one pair, not the variance
bounds, which have slack in the near pairs. Also open: whether a small unweighted graph breaks the
lemma, and any `p` other than 1/2.

The earlier bounds, with `γ`, stay in the library under their aliases.
The bounds with `γ` need `n > 4(d_max + 1)²`, which every sequence in Theorem 4.9 eventually satisfies.
Witnesses: `pcr_far_pair_witness` and `var_htExp_pcr_cliques_le` (nine disjoint edges, `n = 18 > 16`),
`tendsto_var_htExp_pcr_cliques_pow6` and `tendsto_var_htExp_pcr_cliques_pow12` (disjoint cliques with growing degree).
`tests/test_exact_ugander_yin_plain_complete.py` checks the subset formulas against brute force,
the marginals, the factor bounds for `K < 70`, `n ≤ K(d_max + 1)`, the whole pipeline against
enumeration of rankings, coins and subsets on random graphs with up to six units, and the far-pair
and variance bounds on 13 disjoint three-unit paths (`n = 39 > 36`), all in exact rationals. On
that graph the exact far-pair ratios `π_ij/(πᵢπⱼ)` lie between 0.888 and 0.931 for both arms, so
Lemma B.6 itself holds there, while the bound allows `13⁶`: it is loose at small `n` and matters
only for its rate. The witnesses only show that the hypotheses can hold: they have `κ = 1`, so
the balls never overlap, and at `n = 18` the bound of `var_htExp_pcr_cliques_le` (about 26,000) says
nothing. A `κ > 1` witness (a cycle, `d_max = 2`, `n > 36`) needs a restricted-growth certificate
that is not formalized.

### 3c. Theorems 4.14–4.15 under plain complete randomization (JRN-718, 2026-12-14)

The spectral-weight theorems follow from the plain-complete Theorem 4.6 as Theorems 4.7–4.8 do.
For weights with `∑_{j∈B₂(i)} wⱼ ≤ λwᵢ`, `pcr_expProb_ge` gives `πᵢ ≥ (1/2)wᵢ/∑_{B₂(i)} w ≥
1/(2λ)` (`one_div_pcr_expProb_le`), and `|B₄(i)| ≤ κ³(d_max + 1)`, so with `n > 4A²`:

- `var_hatY_pcr_le_of_ball_sum_le`: `Var Ŷˣ ≤ 2Ȳ²λ(d_max + 1)κ³/n + γȲ²`, the paper's Theorem
  4.14 at `q = 1/2` plus `γȲ²`;
- `var_htExp_pcr_le_of_ball_sum_le`: `Var τ̂ ≤ 8Ȳ²λ(d_max + 1)κ³/n + 4γȲ²`, the paper's Theorem
  4.15 at `p = 1/2` plus `4γȲ²`.

`γ` is the term of finding 3b. Lemma B.6 is false for this design and cannot remove it, but the
argument of finding 3b replaces it by `((1 + u)² − 1)Ȳ²` (4 times that for `τ̂`) with
`u = 3λ(d_max + 1)/(2n)`, for every `n` (`var_hatY_pcr_le_of_ball_sum_le_sharp`,
`var_htExp_pcr_le_of_ball_sum_le_sharp`). The witness `var_htExp_pcr_le_of_ball_sum_le_cliques` (nine disjoint edges, unit
weights, `λ = 2`) only shows that the hypotheses can hold together. The labels are
`partialProof` with severity `moderate` (see "Severities"): the claim for the paper's paired design
is unproved, and the counterexamples of finding 3a use a disconnected graph. The theorems here are
for a different design, so they are graded side results.

### 4. Mixing clusterings need not reduce the variance

Figure 1 argues from the terms `∑ᵢ 1/πᵢ` of the variance. Those do fall under mixing, by Jensen
(`inv_E_le_E_inv`, `sum_div_expProb_mixDesign_le`). The cross terms need not, and the law of
total variance (`var_mixDesign`) adds a between-clustering term
`Var_θ E[Ŷ | θ] = Var_θ[(1/n)∑ᵢ yᵢ πᵢ(θ)/πᵢ]` (`E_hatY_mixDesign_cond`), which is not an average
over units and need not shrink with `n`.

**Counterexample** (`Mixing.mixing_counterexample`). On `m` disjoint edges with `Yᵢ(1) = 1` and
`p = 1/2`, mix (each with probability 1/2) the clustering into edges (every `πᵢ = 1/2`) and the
clustering into singletons (every `πᵢ = 1/4`). The two GCR designs have `Var Ŷ¹ = 1/m` and
`3/m`; the mixture has `E[Ŷ¹ | θ] ∈ {4/3, 2/3}`, so `Var Ŷ¹ ≥ 1/9` for every `m`. The Lean
bound gives a variance above the GCR average for `m ≥ 19` (`Mixing.mixing_worse_than_average`)
and above both GCR variances for `m ≥ 28` (`Mixing.mixing_worse_than_both`). The exact value is
`Var Ŷ¹ = 10/(3n) + (n − 2)/(9n)` with `n = 2m`, which already exceeds the average from `m = 5`
(`test_mixture_can_raise_variance`, which also enumerates `m ≤ 5`).

This does not contradict the paper. Its variance theorems are for 1-hop-max, whose clusters near
`i` depend only on the ranking of `B₂(i)` (Lemma 4.1), so `πᵢ(θ)` and `πⱼ(θ)` are independent for
far-apart units (Lemma B.6) and the between-clustering term averages out. Randomizing the choice
among a few global clusterings, as in the paper's experiments with `k` fixed partitions, has no
such guarantee.

### 5. Relation to M12 (the linear outcome model)

M12 (`BalancedBias.lean`, `balanced_random_eq_indep`) found that a random equal-size clustering
chosen independently of `B` removes none of the bias of balanced independent assignment for the
unit-level HT estimator under `Yᵢ(z) = aᵢ + ∑ⱼ Bᵢⱼ zⱼ`. RGCR is different on three counts.

- **The paper's estimator has no linear-model bias.** If interference runs only along edges
  (`Bᵢⱼ = 0` for `j ∉ B₁(i)`), full neighborhood exposure is properly specified for the linear
  model (`exposureSpec_linB`), so the RGCR exposure HT estimator is unbiased
  (`rgcr_unbiased_linB`), whatever the clustering.
- **For M12's unit-level estimator, the RGCR bias is the average of M12's bias.** Under any
  random clustering and Bernoulli(`p`) cluster randomization, the bias of `tauHat` is
  `−E_θ[cutMass(B, C_θ)]/N = −(1/N)∑_{ij} Bᵢⱼ Pr(Cᵢ ≠ Cⱼ)` (`bias_mix_linB`, `E_cutMass`): the
  average over clusterings of `bias_linB`, because `tauHat`'s weights do not depend on the
  clustering. It matches independent assignment exactly when interacting pairs are never
  co-clustered.
- **1-hop-max co-clusters interacting pairs.** A neighbor `j` of `i` shares `i`'s cluster with
  probability at least `wᵢ/∑_{B₂(i)} w` (`hopMax_Pr_ne_le`), so with nonnegative spillovers along
  edges each unit keeps at most the fraction `1 − wᵢ/∑_{B₂(i)} w` of its independent-assignment
  bias (`rgcr_naive_bias_bounds`; `test_linear_model_rgcr`). M12's zero-reduction result needs
  both a `B`-oblivious clustering (co-membership probability `(N/K − 1)/(N − 1)` for every pair)
  and the balanced design's cross-cluster weight `−1/(K − 1)`; RGCR has neither.

**Why this is consistent with the variance gains.** The two effects come from different
mechanisms. Variance falls because averaging raises the smallest exposure probabilities
(Theorems 4.2 and 4.6: `1/πᵢ ≤ |B₂(i)|/q` instead of `q^{-|Sᵢ|}`). Bias, for the naive estimator,
falls because the random clusters are built from the interference graph and so keep neighbors
together. Neither mechanism is the "random clustering independent of `B`" of M12, which leaves
co-membership uninformative about `B`.

### 6. Comparison with M15's Proposition 4.4

M15's `var_htExp_threeNet_le` bounds the GCR variance for a fixed 3-net on a `d`-regular
restricted-growth graph by terms of order `κ⁵(d+1)p^{−2κ³−1}/n`, and `var_htExp_threeNet_le_of_maxDeg`
drops regularity at the cost of `κ⁶` in the exponent. `var_htExp_rgcr_le` bounds the RGCR
variance by `(2/n)Ȳ²(d_max+1)²κ⁴(1/p + 1/(1−p))`, with no regularity assumption: polynomial in
`κ` rather than exponential, at the price of one more factor of `d_max + 1`. The RGCR bounds are
for full neighborhood exposure only (M15's also cover fractional and absolute-`k` exposure), and
`var_hatY_rgcr_le` holds for any positive weights. Weighted versions replace
`(d_max+1)κ` by `λ` (`var_hatY_rgcr_le_of_ball_sum_le`, `_4_15`).

### 7. Minor points

- **Theorem 5.1** (`UganderYinAsymptotic.lean`, `UganderYinRing.lean`) holds for fixed `k`
  as `n = k(m + 2) → ∞`: `tendsto_var_htExp_oDesign` (`k ≥ 3`) and
  `tendsto_var_htExp_ocDesign` (even `k ≥ 4`, exactly `k/2` treated arcs; with odd `k` the
  paper's complete randomization is not defined, and its proof's `1/(k − 1)` covariance assumes
  `k/2` treated). The complete case goes through a finite-`n` bound
  (`abs_var_htExp_ocDesign_sub_le`): the variance is within `tA + (1 + 1/t)B` of the main
  term `A`, with `B = O(1/m²)`. Every unit's exposure probability under complete randomization is
  `1/2 − k/(2(k − 1)m)` (`ocDesign_expProb`). Witnesses at `k = 4`: limits
  `(2a + τ)²/4 + 4b²/π²` and `16b²/(3π²)`. The printed `αᵢ = i/(2πn)` is a typo for `2πi/n`: it
  does not go around the cycle. The response model's `∑_{j∈B₁(i)} zᵢ` should be `zⱼ`.
  **The appendix's covariances are wrong.** It prints `Cov(μ̂(1), μ̂(0)) → a(a + τ)/k +
  b²k(1 − cos(2π/k))/(4π²)` (independent) and `b²k²(1 − cos(2π/k))/(2π²(k − 1))` (complete).
  With the printed variances, `Var μ̂(1) + Var μ̂(0) − 2Cov` then gives `τ²/k` and a negative
  number, not the stated limits. The values consistent with the variances and the (correct)
  limits are the negatives, `−[a(a + τ)/k + b²k(1 − cos(2π/k))/(4π²)]` and
  `−b²k²(1 − cos(2π/k))/(4π²(k − 1))` (the second also halved). The Lean proofs bypass the
  covariance split. `tests/test_exact_ugander_yin_ring.py` checks the exact finite-`n` variance
  formula with random rational baselines, the complete design's exposure probabilities, and
  the `O(1/m)` approach to both limits.
- **Theorem 4.5** prints the square outside the expectation; the proof bounds
  `E[(relative error)²]`. The proof actually gives `(1 − πᵢ)/(Kπᵢ)`, which is tighter.
- **Theorem 4.2's proof** conditions on "`𝒢`" where it means the clustering distribution `𝒫`.
- **Figure 1** arithmetic is right: `2 + 2⁵ = 34` for either fixed clustering and
  `2·2/(2⁻¹ + 2⁻⁵) = 128/17 ≈ 7.5` for the mixture (`test_figure_1_arithmetic`).
- **Monte Carlo with complete randomization** (§4.1.3): an estimate `P̂ = 0` is possible, as the
  paper notes; `mcProb` is unbiased for any mixture (`E_mcProb`).

### 8. Found in the 2026-12-14 re-derivation review

The independent re-derivation confirmed findings 1, 2, 3, 3a, 3d and 7 and Theorem 5.1's limits
by its own scripts (report `~/data/experiment-lib/logs/jrn-714/ugander-yin-rederivation.md`).
New points:

- **Theorems 4.14–4.15 are not shown false** (verdict change above). The parity family is
  disconnected; joining its components in a chain (`aₜ — aₜ₊₁`) removes the shared parity and
  `n Var Ŷ` stays near 0.25 for `m = 40, 160, 640` (`chain_sim.py`, index and random ties).
- **Theorem 5.1's complete-randomization limit depends on the pairing rule** (verified by exact
  finite-`n` computation). All `k` arcs have one size, so §3's pairing is decided by the tie
  rule. The printed limit holds for a uniformly random matching, which the proof's "paired with
  probability `1/(k − 1)`" assumes and the Lean `ocDesign` formalizes; with pairs by arc index or
  smallest node id the limit is 0.686 instead of 0.913 at `k = 4`, and 0.258 instead of 0.616 at
  `k = 6`. Recorded as a reading of Theorem 5.1 in the outline; no verdict change.
- **A 13-unit counterexample to Lemma B.6** under index tie-breaking: a star, two triangles and a
  3-path, units at the star's centre and the path's middle, `π_ij = 5/96` against
  `πᵢπⱼ = (7/48)(7/24)`, ratio 1.2245 (exact; 1.221 by Monte Carlo). Smaller than finding 3's
  example; no verdict change.
- **Theorem 4.16's proof** is off by a factor of 2 in one line (now `nit`).
- **Theorem 5.1 at `k = 2`** converges numerically to the printed limits, a case the Lean excludes.
- **Theorem 4.4** claims NP-hardness for "either independent or complete" randomization; its
  reduction sets `p = 1/(2|V|+1)!`, while complete randomization is defined at `p = 1/2` only
  (read, not formalized; recorded as a reading in the outline).
- `experiments/ugander_yin_b6_search.py`, cited in finding 3, was never brought over from the
  monorepo; it was restored on 2026-12-14 from monorepo commit `70bb48b6`.

## Severities

The results index (`Paper.lean` tags, `docs/notes/results-index.md`) records a verdict and a
severity per result. This list is the source for the severities; the tags must agree with it.
Results not listed have severity `none`. Definitions of the levels are in the README ("Results
index"). Lemma B.6 and Theorems 4.6–4.9 each carry the independent-randomization statement, the
plain-complete repair and the counterexample for the paper's paired design under one label.

| Result | Verdict | Severity | Why |
|---|---|---|---|
| Lemma B.6 | corrected | major | False for the paper's complete randomization (`jointProb_cr_far_counterexample`: ratio `11/6`, both arms, any tie rule). It is the step that lets Theorems 4.6–4.8 and 4.14–4.15 cover complete randomization, so those claims lose their proof for one of the paper's two designs. It is false for plain complete randomization too (finding 3b, exact arithmetic); weaker bounds hold there (`pcr_far_pair`, `pcr_far_pair_add`). |
| Thm 4.6 | corrected | major | The variance bound fails for the paper's paired design with index tie-breaking (`var_hatY_bound_counterexample` for `m ≥ 11201`), from one parity bit shared by every component. Holds for independent randomization; proved with an extra term `γȲ²` for plain complete randomization. |
| Thm 4.7 | corrected | major | The `O(1/n)` bound fails on the same family (`var_hatY_ge`: `Var Ŷ ≥ 1/4000` for every `m`). No separate failure statement is in Lean. |
| Thm 4.8 | corrected | major | The `O(1/n)` bound for `τ̂` fails on the same family, since `τ̂ = Ŷ¹` there (`var_htExp_consistency_counterexample`, tagged under Theorem 4.9). No separate failure statement for 4.8 is in Lean. |
| Thm 4.9 | corrected | major | `Var τ̂ → 0` fails for the paired design with index tie-breaking on a bounded-degree family (`var_htExp_consistency_counterexample`), so the HT estimator is not consistent there. Holds for independent randomization; under plain complete randomization at `p = 1/2` both cases hold with the printed rates (`tendsto_var_htExp_pcr_of_small_kappa`, `tendsto_var_htExp_pcr_of_const_kappa_sharp`). |
| Thm 4.14, 4.15 | partialProof | moderate | Proved for independent randomization (integer weights with `∑_{j∈B₂(i)} wⱼ ≤ λwᵢ`). For the paper's complete randomization the proofs rest on Lemma B.6, which is false for the paired design, so the claim is unproved; under plain complete randomization they hold with an extra term, `γȲ²` (`4γȲ²` for 4.15) or a smaller one of order `λ(d_max+1)/n` (findings 3b, 3c). The parity family breaks the library's general-weights form (`var_hatY_spectral_counterexample`, `var_htExp_spectral_counterexample`), but it is disconnected and the printed Perron weights need a connected graph; a connected chain variant does not fail (re-derivation review, `chain_sim.py`). So the printed theorems are not shown false. Changed 2026-12-14 from corrected/major (set earlier that day under JRN-718) on the re-derivation review. |
| Thm 4.11, 4.12, 4.13 | conditional | none | Proved for integer (equivalently rational) weights only: the Lean weights are `w : U → ℕ`. Theorem 4.13's spectral weights are irrational in general. A formalization limit, not an error in the paper. Changed from asStated on 2026-12-14 (back-translation). |
| Thm 5.1 | partialProof | moderate | Lean proves fixed `k` only (even `k` under complete randomization), while the paper allows `k = o(n)`. The limits are correct; moderate is for the sign errors in the appendix: the printed `Cov(μ̂(1), μ̂(0))` limits have the wrong sign (the stated limits do not follow from them), `αᵢ = i/(2πn)` should be `2πi/n`, and the response model has `zᵢ` for `zⱼ`. |
| Thm 4.3 | corrected | minor | The control half has the wrong side condition: it needs `|B₂(i)| − dᵢ ≥ 1/p`, not `1/(1−p)`, and the printed bound can exceed one (`rgcr_control_bound_counterexample`). Easy to repair; the two conditions coincide at `p = 1/2`, the case the paper discusses. |
| Thm 4.17 | corrected | minor | True only given that both arms have an exposed unit; unconditionally the bias is `−τ Pr(no unit exposed to treatment) ≤ −τ 2⁻ⁿ`. Exponentially small in `n`, so the practical point stands. |
| Thm 4.2 | asStated | nit | The proof conditions on `𝒢` where it means the clustering distribution `𝒫`. |
| Thm 4.16 | asStated | nit | The proof's second line writes `H̄` as a sum over ordered pairs of `wⱼ/wᵢ + wᵢ/wⱼ`, which is `2H̄`; the conclusion is right (re-derivation review). |
| Thm 4.5 | asStated | nit | The square is printed outside the expectation; the proof bounds `E[(relative error)²]` and gives the tighter `(1 − πᵢ)/(Kπᵢ)`. |
| Figure 1 | asStated | remark | The arithmetic is right and mixing does lower the `∑ᵢ 1/πᵢ` terms, but the full variance need not fall (`Mixing.mixing_counterexample`: `Var Ŷ¹ ≥ 1/9` for every `m`). This does not contradict the paper, whose variance theorems are for 1-hop-max. |
| Thm 4.4, Lemmas B.1–B.5, Thm 4.1 | not formalized | none | Complexity results, out of scope. |

## Not formalized

- Theorem 4.1 (parallel work and depth), Theorem 4.4 and Lemmas B.1–B.5 (NP-hardness): complexity
  results, out of scope.
- The §6 simulations.
- Finding 3d, on the paper's paired design beyond index tie-breaking (finding 3a, in Lean): the
  failure of Theorems 4.6–4.8 and 4.9(i) under every tie rule, and the bounds that hold with
  random ties. Both are pen and paper. Case (i) of Theorem 4.9 with random ties is open for
  `d_max` between `n^{1/3}` and `n^{2/5}`. Also Theorems 4.14–4.15 under the paired
  design with any tie rule on connected graphs.
- Theorems 4.11–4.13 for irrational weights, including the spectral weights `w*` (the Lean
  weights are natural numbers). The exposure probabilities and the bounds are continuous in the
  weights, so a limit argument should extend them; it is not formalized.
- The counterexample to Lemma B.6 (`π_ij ≤ πᵢπⱼ`) for plain complete randomization, which is
  checked in exact arithmetic in Python (finding 3b). Theorems 4.6–4.8 and 4.14–4.15 for that design
  with the printed constants and no extra term are open.
- Theorem 5.1 with `k` growing (the paper writes `k = o(n)`, but its limits depend on `k`, so the
  formalized reading is `k` fixed), and complete randomization with odd `k`.
- The corrected appendix covariances of Theorem 5.1 (finding 7), stated but not formalized.

## Upstream search

Rerun by the re-derivation reviewer with `scripts/find-upstream.py -s ugander-yin-rederive-<topic>`
(logs `~/data/experiment-lib/logs/upstream-search/2026-12-14-ugander-yin-rederive-*.txt`).

| Ingredient | Verdict | Evidence |
|---|---|---|
| Randomized 3-net and graph cluster randomization | present (this repo only) | `Core/Exposure/ThreeNet.lean`, `Papers/UganderKarrerBackstromKleinberg/`; not in Mathlib, PaperLib or Causalean |
| Uniform random ranking, `P[i is top of S] = 1/\|S\|` | present, unused | cslib-frontier `CslibFrontier/Probability/UniformOrder.lean` (`Cslib.Probability.card_filter_greatest_mul_card`); this repo reproves it in `Core/Design/RandomRanking.lean` (`Pr_top_owner`). A candidate for deduplication |
| Mixture (two-stage) designs | present | Causalean `DesignBased/TwoStage.lean` (`compoundCore`), which `mixDesign` builds on |
| HT variance and exposure mappings | present | `Core/Exposure/ExposureMapping.lean`, `Exposure.lean`; Causalean `ExposureMappingInterference/Variance/Conservative.lean`; PaperLib's survey-sampling HT is for sampling designs only (partial) |
| Complete randomization moments | present | `Statistics/DesignBased/CompleteRandomizationMoments.lean`, Causalean `Designs/CompleteRandomization.lean`; PaperLib `Probability/Distributions/HypergeometricMoments.lean` has the shape of finding 3b's `h(K, a)`, hypotheses not checked |
| Perron–Frobenius for the 2-hop graph | partial | PaperLib `Combinatorics/SpectralGraph/SpectralRadius.lean` covers simple graphs; `G₂` has self-loops (needs `A₂ + I`). Not used: the Lean assumes `∑ wⱼ ≤ λwᵢ` |
| Beta draws, maximum of Beta(`w`, 1) | present | Mathlib `Probability/Distributions/Beta.lean` (`betaMeasure`) |
| Cycle graph and Riemann sums | partial | PaperLib `Analysis/Toeplitz/Circulant.lean`, `Analysis/Calculus/MonotoneRiemannSum.lean`; the ring variance is this repo's `UYCycle` |
| Hájek ratio estimator | present | `Results/Hajek/HajekExposure.lean`, `HajekRatio.lean` (`hajekMean`) |
| Restricted growth | present (this repo only) | `Papers/UganderKarrerBackstromKleinberg/UganderGrowth.lean` |
| Law of the cluster count `K` under 1-hop-max | not searched | |

The reviewer checked that every Lean and Python name the note cites exists.

## Review

Independent re-derivation (Sonnet, 2026-12-14; report
`~/data/experiment-lib/logs/jrn-714/ugander-yin-rederivation.md`): conventions settled and the
load-bearing steps of §§3–5 and Appendix B re-derived before the findings were read; every
finding it tested confirmed, none refuted; new points in finding 8. Its proposed `partialProof`
for Theorems 4.14–4.15 and `nit` for Theorem 4.16 are taken.

Back-translation (Sonnet, fresh context, 2026-12-14; blind phase in
`~/data/experiment-lib/logs/jrn-714/ugander-yin-backtranslation.md`): 81 graded aliases (the 14
witnesses are not graded), no drift or assumed crux. It found the integer-weight restriction of
Theorems 4.11–4.13. The lead regraded four aliases after the verdict change: `thm_4_14_fails` and
`thm_4_15_fails` (counterexample to side result: they refute the library's general-weights form
on a disconnected graph) and `thm_4_14_pcr`, `thm_4_15_pcr` (repair to side result: plain complete
randomization is a different design). Known weak spots it flagged: `thm_4_7_fails` states only
`Var Ŷ ≥ 1/4000`, not the failure of Theorem 4.7's bound itself; Lemma 4.1 is the pathwise form.

Plain complete randomization (JRN-716, 2026-12-21; reports in
`~/data/experiment-lib/logs/jrn-716/`): an independent maths review (`review-maths/report.md`)
recomputed the Lemma B.6 counterexample with its own code, found the connected variant, and
re-derived the bounds of `UganderYinPlainSharp.lean`; a blind back-translation
(`plain-sharp-backtranslation.md`) read that file alone and found no drift, vacuity or assumed crux.
Its seven tagged theorems are graded below.

The outline was checked separately against the LaTeX (see "Paper outline").

## Statement grades

Back-translated from the Lean alone (step 9), then compared with the Paper outline.

```yaml
- alias: "eq_3_1_mix"
  label: "Equation (3.1)"
  grade: "matched"
  back_translation: |
    For any first-stage design M on Θ, second-stage designs D θ, assignment map a on Θ × Ω,
    exposure conditions σ and unit i: the exposure probability under the two-stage design is
    E over θ ~ M of the conditional exposure probability under D θ. This is the paper's
    P[E_i | P] = E over c ~ P of P[E_i | c], stated for any mixture, so at least as general.
- alias: "eq_3_1_joint"
  label: "Equation (3.1)"
  grade: "side result"
  back_translation: |
    The same total-probability identity for the joint exposure probability of two units and two
    families of conditions. The paper states (3.1) only for the marginal; this is the version the
    variance formulas need.
- alias: "eq_3_1_rgcr"
  label: "Equation (3.1)"
  grade: "matched"
  back_translation: |
    RGCR with 1-hop-max, positive or zero integer weights w, independent arms with probability p,
    any arm x and unit i: P[E_i^x] = E over the random ranking of q^|S_i|, where q is p for
    treatment and 1 - p for control and S_i is the set of 1-hop-max clusters meeting B_1(i). This
    is (3.1) with the GCR conditional probability q^|S_i| substituted, which the paper uses
    throughout §4.
- alias: "eq_3_1_rgcr_joint"
  label: "Equation (3.1)"
  grade: "side result"
  back_translation: |
    The joint version: P[E_i^x and E_j^x] = E of q^|S_i union S_j|. Not stated in (3.1); used in
    the variance results.
- alias: "eq_3_1_unbiased"
  label: "Equation (3.1)"
  grade: "side result"
  back_translation: |
    Positive integer weights, p strictly between 0 and 1, outcomes properly specified for
    full-neighborhood exposure: the HT estimator of the GATE built with the RGCR design's own
    (unconditional) exposure probabilities has mean equal to the GATE. The paper only cites this
    (Aronow and Samii) next to (3.1); it is not claimed as a new result there.
- alias: "fig_1_sum_inv"
  label: "Figure 1"
  grade: "matched"
  back_translation: |
    For any mixture design with positive conditional exposure probabilities and weights c_i ≥ 0:
    the sum of c_i divided by the mixture exposure probability is at most the average over θ of
    the same sum computed with the conditional probabilities. This is the general inequality
    behind the figure (7.5 versus 34); the figure's two numbers themselves are arithmetic and are
    not in Lean.
- alias: "fig_1_inv_E"
  label: "Figure 1"
  grade: "side result"
  back_translation: |
    Jensen for the reciprocal: 1 / E X ≤ E (1 / X) for a positive random variable on a finite
    design. The ingredient of fig_1_sum_inv.
- alias: "fig_1_var_mix"
  label: "Figure 1"
  grade: "side result"
  back_translation: |
    Law of total variance for a two-stage design: Var X = E_θ Var(X given θ) + Var_θ E(X given θ).
    Used to show that mixing adds a between-clustering variance term, which the figure does not
    count.
- alias: "fig_1_cond_mean"
  label: "Figure 1"
  grade: "side result"
  back_translation: |
    Given θ, the HT mean estimator built with mixture probabilities has conditional mean
    (1/n) times the sum over i of y_i π_i(θ) / π_i, which differs from the target unless π_i(θ)
    equals π_i. Explains why the full variance need not fall; not a claim of the paper.
- alias: "fig_1_mixing_counterexample"
  label: "Figure 1"
  grade: "side result"
  back_translation: |
    On m disjoint edges with y ≡ 1 and p = 1/2, mixing (probability 1/2 each) the edge clustering
    and the singleton clustering gives Var of the HT mean at least 1/9 for every m, while GCR on
    the edge clustering has variance 1/m and on singletons 3/m. Shows the figure's intuition does
    not extend to the full variance; the paper does not claim otherwise.
- alias: "fig_1_mixing_worse_average"
  label: "Figure 1"
  grade: "side result"
  back_translation: |
    For m ≥ 19 the mixture variance of the previous entry exceeds the average of the two GCR
    variances.
- alias: "fig_1_mixing_worse_both"
  label: "Figure 1"
  grade: "side result"
  back_translation: |
    For m ≥ 28 the mixture variance exceeds both GCR variances.
- alias: "lemma_4_1_hopMax"
  label: "Lemma 4.1"
  grade: "matched"
  back_translation: |
    Positive integer weights, unit i, two rankings of the tokens that order the tokens of B_2(i)
    identically: every j in B_1(i) gets the same 1-hop-max cluster label under both. This is the
    pathwise form of "the joint law of the clusterings of B_1(i) depends only on the graph
    induced on B_2(i)": the labels are a function of the induced graph and the relative order of
    B_2(i), and that order is uniform. The final distributional step is not stated in Lean.
- alias: "lemma_4_1_clusSet"
  label: "Lemma 4.1"
  grade: "matched"
  back_translation: |
    Under the same hypothesis the set S_i of clusters meeting B_1(i) agrees for the two rankings.
    The form later used in the exposure probability E q^|S_i|.
- alias: "lemma_4_1_indep"
  label: "Lemma 4.1"
  grade: "side result"
  back_translation: |
    For a uniform random ranking of a finite set T, disjoint A and B, f depending only on the
    order on A and g only on the order on B: E[f g] = E f times E g. The independence step used to
    factor far pairs; the paper's Lemma 4.1 does not state it.
- alias: "thm_4_2"
  label: "Theorem 4.2"
  grade: "matched"
  back_translation: |
    Unweighted 1-hop-max RGCR with independent arms of probability p, a graph with maximum degree
    at most dmax and restricted growth κ, any arm x and unit i, with q = p or 1 - p: q over
    ((1 + dmax) κ) is at most q over |B_2(i)|, which is at most P[E_i^x]. Both arms and both
    inequalities of the paper's display, for independent randomization. (Complete randomization
    and the case of 3-net are covered by the next two entries.) The paper's chain is the same;
    positivity of κ and |B_2| is implicit.
- alias: "thm_4_2_marginal"
  label: "Theorem 4.2"
  grade: "matched"
  back_translation: |
    Unweighted 1-hop-max with any cluster-level second stage Dc θ (it may depend on the ranking)
    in which each cluster label receives arm x with probability q: P[E_i^x] is at least q over
    |B_2(i)|. This covers independent randomization and any complete randomization with marginal
    q, which is what the paper's proof uses ("this proof applies to both").
- alias: "thm_4_2_threeNet"
  label: "Theorem 4.2"
  grade: "matched"
  back_translation: |
    Unweighted randomized 3-net clustering (greedy seeds in a uniformly random order, every unit
    joins a nearest seed) with independent arms: P[E_i^x] is at least q over |B_2(i)|. The 3-net
    half of the theorem for independent randomization; for complete randomization see the
    weighted marginal version under Theorem 4.11 with unit weights. The restricted-growth
    corollary is not restated.
- alias: "thm_4_3_treat"
  label: "Theorem 4.3"
  grade: "weaker"
  back_translation: |
    Unweighted 1-hop-max, independent arms, p strictly between 0 and 1, unit i with
    |B_2(i)| - d_i at least 1/(1 - p): P[E_i^1] is at least (1/|B_2(i)|) p/(1 - p). This is the
    treatment half of the printed theorem, exactly as printed and true; the printed theorem also
    asserts the control half under the same condition, which is false, so this alias proves only
    part of the printed claim.
- alias: "thm_4_3_control"
  label: "Theorem 4.3"
  grade: "repair"
  back_translation: |
    The control half with its condition corrected, per finding 1: if |B_2(i)| - d_i is at least
    1/p then P[E_i^0] is at least (1/|B_2(i)|)(1 - p)/p. Finding 1's repair (1/(1 - q) with
    q = 1 - p).
- alias: "thm_4_3_general"
  label: "Theorem 4.3"
  grade: "side result"
  back_translation: |
    For every arm x, with q the arm probability: P[E_i^x] is at least
    (q/|B_2|)[(1 - q^d)/(1 - q) + q^d (|B_2| - d)], d the degree of i. The last display of the
    paper's proof, for any q.
- alias: "thm_4_3_sum"
  label: "Theorem 4.3"
  grade: "side result"
  back_translation: |
    For every p in [0,1] and arm x: P[E_i^x] is at least (1/|B_2|) times the sum over k below
    |B_2| of q^min(k+1, d+1). The unaveraged form of the proof's rank-averaging step.
- alias: "thm_4_3_step"
  label: "Theorem 4.3"
  grade: "side result"
  back_translation: |
    Real algebra: for 0 ≤ q below 1, m above 0 and 1/(1 - q) ≤ m - d, q/((1 - q) m) is at most
    (q/m)[(1 - q^d)/(1 - q) + q^d (m - d)]. The step that turns the geometric bound into the
    printed one.
- alias: "thm_4_3_control_counterexample"
  label: "Theorem 4.3"
  grade: "counterexample"
  back_translation: |
    On the path 0 - 1 - 2 with p = 1/10, unit 0 (an end vertex, degree 1, |B_2| = 3): the printed
    condition 1/(1 - p) ≤ |B_2| - d holds, yet P[E_0^0] is strictly below the claimed
    (1/|B_2|)(1 - p)/p = 3. So the printed control bound fails; the statement type-checks against
    the paper's hypotheses (unweighted 1-hop-max, independent arms).
- alias: "thm_4_5_var_cond"
  label: "Theorem 4.5"
  grade: "side result"
  back_translation: |
    For any mixture design and event A, the variance over θ of Pr(A given θ) is at most
    π(1 - π) with π the mixture probability. A proof step.
- alias: "thm_4_5_E"
  label: "Theorem 4.5"
  grade: "side result"
  back_translation: |
    The Monte Carlo estimate with K at least 1 iid first-stage draws has mean equal to the
    mixture probability. Unbiasedness, used in the proof.
- alias: "thm_4_5_var"
  label: "Theorem 4.5"
  grade: "side result"
  back_translation: |
    The Monte Carlo estimate has variance Var_θ(Pr(A given θ))/K. The proof's first display.
- alias: "thm_4_5_mse_rel"
  label: "Theorem 4.5"
  grade: "matched"
  back_translation: |
    For any mixture with positive probability π and K iid draws: E of the squared relative error
    of the Monte Carlo estimate is at most (1 - π)/(Kπ). Sharper than the printed |B_2|/(Kp)
    once π is at least p/|B_2| (Theorem 4.2), and it applies to 3-net as well as 1-hop-max.
- alias: "thm_4_5"
  label: "Theorem 4.5"
  grade: "matched"
  back_translation: |
    Unweighted 1-hop-max RGCR with independent arms, p strictly between 0 and 1, either arm,
    K at least 1 iid rankings, π-hat the average of the conditional exposure probabilities:
    E[((π-hat - π)/π)^2] is at most |B_2(i)|/(K q). With x true this is the paper's bound, with the
    square inside the expectation as the paper's proof intends. The 3-net case follows from
    thm_4_5_mse_rel and thm_4_2_threeNet but is not a single Lean statement.
- alias: "lemma_B_6"
  label: "Lemma B.6"
  grade: "weaker"
  back_translation: |
    Positive integer weights, independent arms, any p in [0,1], arm x, and j outside B_4(i):
    π_ij = π_i π_j. This is the independent-randomization bullet of the lemma exactly; the lemma
    also claims π_ij ≤ π_i π_j for complete randomization, which is false (finding 3), so this
    alias covers only part of the printed claim.
- alias: "lemma_B_6_complete_counterexample"
  label: "Lemma B.6"
  grade: "counterexample"
  back_translation: |
    On a specific 22-unit graph, for every tie key (any function of the ranking) and either arm,
    unit 11 is outside B_4(0) and the paired complete design (unit weights, 1-hop-max, clusters
    paired in size order, fair coin per pair) has π_0 = 2/11, π_11 = 1/22 and π_{0,11} = 1/66,
    which exceeds π_0 π_11 = 1/121. Refutes the complete-randomization bullet. The odd cluster
    out gets a fair coin (the paper does not say; the note's Python checks other rules).
- alias: "lemma_B_6_paired_arm"
  label: "Lemma B.6"
  grade: "side result"
  back_translation: |
    In the paired design each cluster is treated with probability exactly 1/2, for any clustering
    and tie key. Shows the counterexample design satisfies the marginal hypothesis of Theorems 4.2
    and 4.11.
- alias: "lemma_B_6_pair_ne"
  label: "Lemma B.6"
  grade: "side result"
  back_translation: |
    Two clusters at positions 2s and 2s + 1 in the size order get opposite arms. Confirms that
    the formalized design is the paper's pairing.
- alias: "lemma_B_6_pcr_far_pair"
  label: "Lemma B.6"
  grade: "repair"
  back_translation: |
    Plain complete randomization (a fair coin picks floor or ceiling of K/2, then a uniformly
    random subset of that many clusters is treated), positive integer weights, maximum degree at
    most dmax, n above 4(dmax + 1)^2, j outside B_4(i): π_ij is at most
    (n/(n - 4(dmax+1)^2))^(2(dmax+1)) times π_i π_j. The multiplicative repair of finding 3b, for
    a different design from the paper's paired one.
- alias: "thm_4_6"
  label: "Theorem 4.6"
  grade: "weaker"
  back_translation: |
    Positive integer weights, independent arms, p strictly between 0 and 1, responses in [0, Ybar]:
    Var of the HT mean estimator is at most (1/n^2) times the sum over i of Ybar^2 |B_4(i)|/π_i.
    The printed bound for independent randomization only (and for weighted clusterings, as the
    proof of Theorem 4.14 asserts); the printed theorem also claims complete randomization.
- alias: "thm_4_6_pcr"
  label: "Theorem 4.6"
  grade: "repair"
  back_translation: |
    The same bound for plain complete randomization with n above 4(dmax + 1)^2, plus
    γ Ybar^2 where γ = (n/(n - 4(dmax+1)^2))^(2(dmax+1)) minus 1. Finding 3b's repair; the extra
    term comes from the multiplicative far-pair bound; thm_4_6_pcr_sharp has a smaller one.
- alias: "thm_4_6_pcr_sharp"
  label: "Theorem 4.6"
  grade: "repair"
  back_translation: |
    Plain complete randomization at p = 1/2, positive integer weights, maximum degree at most dmax,
    responses in [0, Ybar], every n: Var of the HT mean estimator is at most the printed bound plus
    ((1 + u)^2 - 1) Ybar^2, where u is the average over i of δ/π_i and δ = 3(dmax+1)/(4n). A repair
    for a different design from the paper's paired one.
- alias: "thm_4_6_far"
  label: "Theorem 4.6"
  grade: "side result"
  back_translation: |
    For any design with positive exposure probabilities whose far pairs satisfy
    π_ij ≤ (1 + γ) π_i π_j: Var of the HT mean estimator is at most the printed bound plus
    γ Ybar^2. The general argument behind thm_4_6_pcr.
- alias: "thm_4_6_exact"
  label: "Theorem 4.6"
  grade: "side result"
  back_translation: |
    On the four-unit-component family with the paired design and index tie-breaking, for
    either arm and responses 1 at b_1, b_2 and 0 at a, c: Var of the HT mean estimator is at
    least (Cov/π_b)^2 with explicit closed forms in m. An ingredient of the counterexample.
- alias: "thm_4_6_fails"
  label: "Theorem 4.6"
  grade: "counterexample"
  back_translation: |
    On the four-unit-component family (paw graph copies), with the paired design and index
    tie-breaking, responses in [0, 1] and Ybar = 1: for m at least 11201 the printed bound
    (1/n^2) sum Ybar^2 |B_4(i)|/π_i is strictly below the actual variance. Refutes the printed
    complete-randomization claim for the tie rule "by label index", which the paper's text allows;
    it does not cover random ties (finding 3d, not in Lean).
- alias: "thm_4_7"
  label: "Theorem 4.7"
  grade: "weaker"
  back_translation: |
    Unweighted 1-hop-max, independent arms, p strictly between 0 and 1, maximum degree at most
    dmax, restricted growth κ, responses in [0, Ybar]: Var of the HT mean estimator is at most
    Ybar^2 (dmax+1)^2 κ^4 /(q n), q the arm probability. The printed bound (x true gives p) for
    independent randomization only.
- alias: "thm_4_7_pcr"
  label: "Theorem 4.7"
  grade: "repair"
  back_translation: |
    Plain complete randomization, n above 4(dmax+1)^2: Var of the HT mean estimator is at most
    2 Ybar^2 (dmax+1)^2 κ^4 / n plus γ Ybar^2. The printed bound at q = 1/2 plus the extra
    term, per finding 3b.
- alias: "thm_4_7_pcr_sharp"
  label: "Theorem 4.7"
  grade: "repair"
  back_translation: |
    Plain complete randomization at p = 1/2, unit weights, maximum degree at most dmax, restricted
    growth κ, responses in [0, Ybar], every n: Var of the HT mean estimator is at most
    2 Ybar^2 (dmax+1)^2 κ^4 / n plus ((1 + u)^2 - 1) Ybar^2 with u = 3 κ (dmax+1)^2 / (2n). The
    printed bound at q = 1/2 plus a term of the same order.
- alias: "thm_4_7_fails"
  label: "Theorem 4.7"
  grade: "side result"
  back_translation: |
    On the paw-copy family with the paired design and index ties, for every m at least 1 and
    responses 1 at b_1, b_2: Var of the HT mean estimator is at least 1/4000. Together with
    the family's maximum degree 3 and growth 4 (proved in thm_4_9_fails, not in this statement)
    it contradicts an O(1/n) bound. The statement alone does not mention dmax, κ or the bound,
    so it is graded a side result, not a counterexample.
- alias: "thm_4_8"
  label: "Theorem 4.8"
  grade: "weaker"
  back_translation: |
    Unweighted 1-hop-max, independent arms, p strictly between 0 and 1, outcomes properly
    specified and in [0, Ybar] under both global conditions: Var of the HT effect estimator is at
    most (2/n) Ybar^2 (dmax+1)^2 κ^4 (1/p + 1/(1-p)). The printed bound for independent
    randomization only.
- alias: "thm_4_8_pcr"
  label: "Theorem 4.8"
  grade: "repair"
  back_translation: |
    Plain complete randomization, n above 4(dmax+1)^2: Var of the HT effect estimator is at most
    8 Ybar^2 (dmax+1)^2 κ^4 / n plus 4 γ Ybar^2. The printed bound at p = 1/2 plus the extra
    term (finding 3b).
- alias: "thm_4_8_pcr_sharp"
  label: "Theorem 4.8"
  grade: "repair"
  back_translation: |
    Plain complete randomization at p = 1/2, unit weights, properly specified outcomes in [0, Ybar]
    under both global conditions, every n: Var of the HT effect estimator is at most
    8 Ybar^2 (dmax+1)^2 κ^4 / n plus 4 ((1 + u)^2 - 1) Ybar^2 with u = 3 κ (dmax+1)^2 / (2n).
- alias: "thm_4_8_sub"
  label: "Theorem 4.8"
  grade: "side result"
  back_translation: |
    For any two random variables on a finite design, Var(X - Y) is at most 2 Var X plus 2 Var Y.
    The step from the mean estimators to the effect estimator.
- alias: "thm_4_9_general"
  label: "Theorem 4.9"
  grade: "weaker"
  back_translation: |
    A sequence of graphs, a fixed p in (0,1), a fixed bound Ybar, unweighted 1-hop-max with
    independent arms: if (dmax+1)^2 κ^4 / n tends to 0 then Var of the HT effect estimator tends
    to 0. A single sufficient condition that contains both printed cases; independent
    randomization only.
- alias: "thm_4_9_i"
  label: "Theorem 4.9"
  grade: "weaker"
  back_translation: |
    Case 1 of the printed theorem: n tends to infinity, κ constant, dmax is little-o of the square
    root of n; Var of the HT effect estimator tends to 0, for independent randomization only.
- alias: "thm_4_9_ii"
  label: "Theorem 4.9"
  grade: "weaker"
  back_translation: |
    Case 2 of the printed theorem: n tends to infinity and both κ and dmax are little-o of
    n^(1/6); Var tends to 0, for independent randomization only.
- alias: "thm_4_9_pcr"
  label: "Theorem 4.9"
  grade: "repair"
  back_translation: |
    Plain complete randomization: if (dmax+1)^2 κ^4/n tends to 0 and (dmax+1)^3/n tends to 0 then
    Var of the HT effect estimator tends to 0. The printed conclusion with the extra rate
    condition that the γ term needs (finding 3b).
- alias: "thm_4_9_pcr_i"
  label: "Theorem 4.9"
  grade: "repair"
  back_translation: |
    Plain complete randomization, case 1 with dmax little-o of n^(1/3) in place of the printed
    n^(1/2). A repair that is itself weaker than the printed rate, as the note says
    (a limit of the proof).
- alias: "thm_4_9_pcr_ii"
  label: "Theorem 4.9"
  grade: "repair"
  back_translation: |
    Plain complete randomization, case 2 as printed (κ and dmax little-o of n^(1/6)): Var of the
    HT effect estimator tends to 0. The printed case for the plain design.
- alias: "thm_4_9_pcr_sharp"
  label: "Theorem 4.9"
  grade: "repair"
  back_translation: |
    Plain complete randomization at p = 1/2, unit weights, n tending to infinity, outcomes properly
    specified and in a common [0, Ybar]: if (dmax+1)^2 κ^4/n tends to 0 then Var of the HT effect
    estimator tends to 0. The condition of thm_4_9_general, with no extra rate.
- alias: "thm_4_9_pcr_i_sharp"
  label: "Theorem 4.9"
  grade: "repair"
  back_translation: |
    Plain complete randomization at p = 1/2, case 1 with the printed rates: n tends to infinity, κ
    constant, dmax little-o of the square root of n; Var of the HT effect estimator tends to 0. The
    printed case for a different design, and for p = 1/2 only.
- alias: "thm_4_9_fails"
  label: "Theorem 4.9"
  grade: "counterexample"
  back_translation: |
    For every m at least 1, on the paw-copy family: maximum degree at most 3, restricted growth 4,
    outcomes properly specified and in [0, 1], and under the paired design with index ties the
    HT effect estimator has variance at least 1/4000. As n = 4m grows the hypotheses of both
    printed cases hold, so Var tending to 0 fails for complete randomization with this tie rule.
- alias: "thm_4_10_a"
  label: "Theorem 4.10"
  grade: "matched"
  back_translation: |
    For independent X_1 ~ Beta(w_1, 1) and X_2 ~ Beta(w_2, 1) with real positive w_1, w_2:
    P(X_2 below X_1) = w_1/(w_1 + w_2). Part (a) of the printed theorem (Mathlib's betaMeasure
    with parameters (w, 1) has cdf x^w, the paper's Beta(w, 1)).
- alias: "thm_4_10_a_le"
  label: "Theorem 4.10"
  grade: "matched"
  back_translation: |
    The same probability for the event X_2 ≤ X_1, equal because ties have probability zero.
- alias: "thm_4_10_b"
  label: "Theorem 4.10"
  grade: "matched"
  back_translation: |
    The law of max(X_1, X_2) for independent Beta(w_1, 1), Beta(w_2, 1) is Beta(w_1 + w_2, 1).
    Part (b) of the printed theorem.
- alias: "lemma_B_7"
  label: "Lemma B.7"
  grade: "matched"
  back_translation: |
    For any finite index set and independent X_j ~ Beta(w_j, 1) with real positive w_j: the
    probability that X_i exceeds every other X_j is w_i / the sum of the w_j. With the index set
    B_2(i) this is the printed lemma (strict versus weak inequality differ on a null set).
- alias: "lemma_B_7_prod"
  label: "Lemma B.7"
  grade: "side result"
  back_translation: |
    For X_0 ~ Beta(w_0, 1) independent of a family Y_j ~ Beta(v_j, 1): P(every Y_j below X_0) =
    w_0/(w_0 + sum of v_j). The product form used in the beta integration.
- alias: "lemma_B_7_owner"
  label: "Lemma B.7"
  grade: "side result"
  back_translation: |
    Integer weights, a set A containing i, a uniform ranking of tokens (unit j owning w_j tokens):
    the probability that one of i's tokens is the top token of A equals w_i / sum over A of w_j.
    The discrete counterpart of the lemma in the Lean token model, not the real-weight statement.
- alias: "thm_4_11"
  label: "Theorem 4.11"
  grade: "extra hypothesis"
  back_translation: |
    Weighted 1-hop-max with positive INTEGER weights (a unit's score is its best of w_i tokens),
    independent arms, any p in [0,1], arm x: P[E_i^x] is at least q w_i / sum over B_2(i) of w_j.
    The paper's weights are real positive numbers with Beta(w_i, 1) draws; the Lean model equals
    that only for integer w_i. Real weights are not covered.
- alias: "thm_4_11_marginal"
  label: "Theorem 4.11"
  grade: "extra hypothesis"
  back_translation: |
    The same bound for any cluster-level second stage with marginal arm probability q (so also
    complete randomization), again for positive integer weights only.
- alias: "thm_4_11_threeNet"
  label: "Theorem 4.11"
  grade: "extra hypothesis"
  back_translation: |
    The bound for the weighted randomized 3-net clustering with any marginal-q second stage, for
    positive integer weights only.
- alias: "thm_4_12"
  label: "Theorem 4.12"
  grade: "extra hypothesis"
  back_translation: |
    Weighted 1-hop-max with positive integer weights, independent arms, p in (0,1), K at least 1
    iid rankings, either arm: E of the squared relative error of the Monte Carlo estimate is at
    most (1/(Kq)) times (sum over B_2(i) of w_j)/w_i. The printed bound for x true, integer
    weights only; the weighted 3-net half of the theorem is not stated separately.
- alias: "thm_4_13"
  label: "Theorem 4.13"
  grade: "extra hypothesis"
  back_translation: |
    Positive integer weights satisfying sum over B_2(i) of w_j ≤ λ w_i for every i, any p, arm x:
    P[E_i^x] is at least q/λ. The paper takes the real Perron eigenvector w* with λ = λ* of the
    squared graph (connected graph). The Lean hypothesis is implied by that eigen-equation, but
    w* is generally irrational, so the real spectral case is not covered, only integer weights.
- alias: "thm_4_14"
  label: "Theorem 4.14"
  grade: "weaker"
  back_translation: |
    Positive integer weights with ball-sum ≤ λ w_i, independent arms, p in (0,1), maximum degree
    dmax, restricted growth κ, responses in [0, Ybar]: Var of the HT mean estimator is at most
    Ybar^2 λ (dmax+1) κ^3 /(q n). The printed bound for independent randomization only and for
    integer weights only (the printed theorem has real spectral weights and also claims
    complete randomization).
- alias: "thm_4_14_fails"
  label: "Theorem 4.14"
  grade: "side result"
  back_translation: |
    For m at least 716801 on the paw-copy family (unit weights, which satisfy ball-sum ≤ 4 w_i,
    degree at most 3, growth 4, responses in [0, 1]) under the paired design with index ties:
    the bound Ybar^2 λ (dmax+1) κ^3 / (q n) with λ = 4, q = 1/2 is strictly below the variance.
    On this family the 2-hop matrix is block diagonal, so unit weights are a Perron vector
    and λ* = 4; the printed theorem has no connectivity assumption in its statement, but its
    definition of spectral weights presupposes an irreducible matrix, and this graph is
    disconnected. A connected variant is not formalized.
    Regraded side result by the lead (2026-12-14): the family is disconnected, which the printed Perron weights exclude, so this refutes only the library's general-weights form.
- alias: "thm_4_14_pcr"
  label: "Theorem 4.14"
  grade: "side result"
  back_translation: |
    Plain complete randomization, positive integer weights with ball-sum ≤ λ w_i, n above
    4(dmax+1)^2: Var of the HT mean estimator is at most 2 Ybar^2 λ (dmax+1) κ^3 / n plus
    γ Ybar^2. Finding 3c's repair of the printed bound at q = 1/2.
    Regraded side result by the lead (2026-12-14): plain complete randomization is not the paper's design, and the label is now partialProof.
- alias: "thm_4_14_pcr_sharp"
  label: "Theorem 4.14"
  grade: "side result"
  back_translation: |
    Plain complete randomization at p = 1/2, positive integer weights with ball-sum ≤ λ w_i, maximum
    degree dmax, restricted growth κ, responses in [0, Ybar], every n: Var of the HT mean estimator
    is at most 2 Ybar^2 λ (dmax+1) κ^3 / n plus ((1 + u)^2 - 1) Ybar^2 with u = 3 λ (dmax+1) / (2n).
    Graded side result, like the version with γ: plain complete randomization is not the paper's
    design, and the label is partialProof.
- alias: "thm_4_15"
  label: "Theorem 4.15"
  grade: "weaker"
  back_translation: |
    Positive integer weights with ball-sum ≤ λ w_i, independent arms, p in (0,1), properly
    specified outcomes in [0, Ybar]: Var of the HT effect estimator is at most
    (2/n) Ybar^2 λ (dmax+1) κ^3 (1/p + 1/(1-p)). The printed bound for independent randomization
    and integer weights only.
- alias: "thm_4_15_fails"
  label: "Theorem 4.15"
  grade: "side result"
  back_translation: |
    For m at least 2867201 on the paw-copy family with unit weights (ball-sum ≤ 4 w_i), degree at
    most 3, growth 4, properly specified outcomes in [0, 1] and the paired design with index
    ties: the printed bound with λ = 4, p = 1/2 is strictly below Var of the HT effect estimator.
    Same connectivity caveat as thm_4_14_fails.
    Regraded side result by the lead (2026-12-14): the family is disconnected, which the printed Perron weights exclude, so this refutes only the library's general-weights form.
- alias: "thm_4_15_pcr"
  label: "Theorem 4.15"
  grade: "side result"
  back_translation: |
    Plain complete randomization with integer weights, ball-sum ≤ λ w_i, n above 4(dmax+1)^2:
    Var of the HT effect estimator is at most 8 Ybar^2 λ (dmax+1) κ^3 / n plus 4 γ Ybar^2.
    Finding 3c's repair at p = 1/2.
    Regraded side result by the lead (2026-12-14): plain complete randomization is not the paper's design, and the label is now partialProof.
- alias: "thm_4_15_pcr_sharp"
  label: "Theorem 4.15"
  grade: "side result"
  back_translation: |
    Plain complete randomization at p = 1/2, integer weights with ball-sum ≤ λ w_i, properly
    specified outcomes in [0, Ybar], every n: Var of the HT effect estimator is at most
    8 Ybar^2 λ (dmax+1) κ^3 / n plus 4 ((1 + u)^2 - 1) Ybar^2 with u = 3 λ (dmax+1) / (2n).
    Graded side result, like the version with γ: plain complete randomization is not the paper's
    design, and the label is partialProof.
- alias: "thm_4_16"
  label: "Theorem 4.16"
  grade: "matched"
  back_translation: |
    For p above 0 and any real positive weights w: (1/p) sum over i of |B_2(i)| is at most
    (1/p) sum over i of sum over j in B_2(i) of w_j / w_i. That is H-bar(1) ≤ H-bar(w) for the
    proxy of equation (4.4).
- alias: "thm_4_17_cond"
  label: "Theorem 4.17"
  grade: "repair"
  back_translation: |
    Any finite design with a law-preserving involution that swaps the exposure conditions σ^1 and
    σ^0, a constant effect τ (Y_i(1) = y0_i + τ, Y_i(0) = y0_i): the expectation of the Hájek
    estimate of the effect restricted to the event that both arms have an exposed unit equals τ
    times that event's probability. So E[τ-tilde given both exposed] = τ; finding 2's corrected
    statement.
- alias: "thm_4_17"
  label: "Theorem 4.17"
  grade: "repair"
  back_translation: |
    The same setting, Hájek mean defined as 0 when no unit is exposed: E[τ-tilde] = τ times
    P(some unit is exposed to treatment). Finding 2's corrected unconditional statement; the
    printed E[τ-tilde] = τ holds only when the treatment-exposure event is sure.
- alias: "thm_4_17_bias"
  label: "Theorem 4.17"
  grade: "counterexample"
  back_translation: |
    RGCR at p = 1/2 with any integer weights on any graph, any y0 and τ: E[τ-tilde] - τ equals
    -τ times P(no unit exposed to treatment). With thm_4_17_no_exposure (that probability is
    positive) the printed E[τ-tilde] = τ fails for every τ not zero, under the convention
    0/0 = 0 for the Hájek mean.
- alias: "thm_4_17_no_exposure"
  label: "Theorem 4.17"
  grade: "side result"
  back_translation: |
    Under RGCR with p in [0,1): P(no unit exposed to treatment) is at least (1 - p)^n, since all
    clusters in control suffices. Makes the bias nonzero.
- alias: "thm_4_17_swaps"
  label: "Theorem 4.17"
  grade: "side result"
  back_translation: |
    Under RGCR at p = 1/2, flipping every cluster's arm is a law-preserving involution that swaps
    the two exposure conditions. The hypothesis of thm_4_17 and thm_4_17_cond for RGCR.
- alias: "thm_4_17_hajek_eq"
  label: "Theorem 4.17"
  grade: "side result"
  back_translation: |
    The Hájek estimate of a mean outcome under condition σ^1 equals the Hájek mean of the
    exposure-mapping framework at the level "treated". Identifies the Lean estimator with the
    library's; only the σ^1 side is stated.
- alias: "thm_5_1_exact"
  label: "Theorem 5.1"
  grade: "side result"
  back_translation: |
    Cycle on k m units, k at least 3, m at least 2, outcomes a + b sin(2π i/n) plus τ times the
    mean of z over B_1(i), uniform rotation then independent fair arms on the k arcs: the exact
    variance of the HT effect estimator is (m^2 (2a+τ)^2 + 2 b^2 (P^2 + Q^2) + τ^2)/(k (m-1)^2)
    with explicit arc sums P, Q. A finite-n formula not stated in the paper.
- alias: "thm_5_1_indep"
  label: "Theorem 5.1"
  grade: "weaker"
  back_translation: |
    Fixed k at least 3, p = 1/2, independent randomization of the oracle k-partition, m tending to
    infinity (n = k(m+2)): Var of the HT effect estimator tends to
    (2a+τ)^2/k + b^2 k (1 - cos(2π/k))/π^2. The printed first bullet read with k a fixed constant
    (the note's reading) and k at least 3; the printed hypothesis k = o(n), which allows growing k
    and k = 1 or 2, is not covered.
- alias: "thm_5_1_complete_bound"
  label: "Theorem 5.1"
  grade: "side result"
  back_translation: |
    Even k at least 4, m at least 2, any t above 0: the variance of the HT effect estimator under
    rotation plus complete randomization (exactly k/2 treated arcs) differs from the main term
    b^2 k^2 (P^2+Q^2)/(2(k-1)(k m πc)^2) by at most t times that term plus (1 + 1/t) τ^2 k^2 /
    (4 (k m πc)^2). A finite-n step of the proof.
- alias: "thm_5_1_complete"
  label: "Theorem 5.1"
  grade: "weaker"
  back_translation: |
    Fixed even k at least 4, rotation then exactly k/2 treated arcs chosen uniformly, m tending to
    infinity: Var of the HT effect estimator tends to b^2 k^2 (1 - cos(2π/k))/(π^2 (k-1)). The
    printed second bullet for even k with fixed k; odd k and k = 2 (and growing k) are not
    covered. The design is the uniform k/2-subset, which is what the proof's covariance
    -1/(4(k-1)) uses, not a size-ordered pairing of equal-size arcs.
- alias: "thm_5_1_complete_expProb"
  label: "Theorem 5.1"
  grade: "side result"
  back_translation: |
    Even k at least 4, m at least 2: every unit's exposure probability under rotation plus
    complete randomization equals 1/2 - k/(2(k-1) m) for either arm. A step of the proof.
```

## Proof sketches

```yaml
- label: "Equation (3.1)"
  sketch: |
    Under a mixture design `mixDesign M D` an event's probability is the `M`-average of its
    conditional probabilities (`Pr_mixDesign`), which gives `expProb_mixDesign` and
    `jointProb_mixDesign` for the marginal and joint exposure probabilities. For RGCR the second
    stage is the cluster design, so `expProb_design_fullExp` gives the conditional probability
    `q^|Sᵢ(θ)|` and `rgcr_expProb` and `rgcr_jointProb` follow by `E_congr`. Unbiasedness
    `rgcr_unbiased` then applies the generic `E_htExp` to the positivity `rgcr_expProb_pos`,
    which comes from the weighted lower bound `expProb_rgcr_ge`. The joint version is not in the
    paper's (3.1); the variance formulas need it.
- label: "Figure 1"
  sketch: |
    The inverse-probability part is Jensen for `1/x`: `inv_E_le_E_inv` bounds `1/E X` by
    `E(1/X)` with a tangent line at `E X`, and `sum_div_expProb_mixDesign_le` applies it unit by
    unit with `expProb_mixDesign`. For the full variance, `var_mixDesign` is the law of total
    variance, so a mixture adds the between-clustering term `Var_θ E[Ŷ | θ]`
    (`E_hatY_mixDesign_cond` computes this mean, and `var_mixDesign_ge` drops the first term).
    `Mixing.mixing_counterexample` takes `m` disjoint edges mixed between the edge clustering
    and the singleton clustering. The exact GCR variances are `1/m` and `3/m` (`var_gcr`), but
    the conditional means are `4/3` and `2/3` (every unit has `π = 3/8`), so the mixture has
    variance at least `1/9` for all `m`. `mixing_worse_than_average` and
    `mixing_worse_than_both` compare this with `2/m` and `3/m` for `m ≥ 19` and `m ≥ 28`.
- label: "Lemma 4.1"
  sketch: |
    A unit's 1-hop-max cluster is the owner of the top token in its closed neighborhood, and for
    `j ∈ B₁(i)` that neighborhood lies inside `B₂(i)`, so `hopMax_local` follows from
    `maxTok_congr` for rankings with the same order on `tok w (B₂(i))`; `clusSet_local` is the
    image of that. Independence for disjoint token sets is `E_mul_of_orderLocal`: average
    `f` over all permutations of the tokens that fix everything outside `A`, which leaves `g`
    unchanged because `g` only sees the order of `B`. Any two rankings differ on `A` by such a
    permutation (`exists_fixOutside_sameOrder`), so that average is constant and
    `E[f g] = E[f] E[g]`. This is the Lean form of the paper's local dependence.
- label: "Theorem 4.2"
  sketch: |
    If one of `i`'s tokens is ranked first in `B₂(i)`, `hopMax_eq_of_top` shows every unit of
    `B₁(i)` joins `i`'s cluster, so `Sᵢ = {i}` (`clusSet_hopMax_of_top`) and `i` is exposed
    with probability `q`. That event has probability `wᵢ/∑_{B₂(i)} w` (`Pr_top_owner`), so
    `expProb_rgcr_ge_of_marginal` gives `q wᵢ/∑ w`, and unit weights (`sum_unitW`) give
    `q/|B₂(i)|` in `expProb_rgcr_unit_ge_of_marginal`. Restricted growth turns `|B₂(i)|` into
    `(1 + d_max)κ` (`card_ball_le_pow`). The proof uses only that each cluster gets the arm with
    probability `q`, so the `_of_marginal` form covers complete randomization, and
    `expProb_rgcr3_unit_ge` covers the randomized 3-net.
- label: "Theorem 4.3"
  sketch: |
    If `i` has `k` tokens above it in `B₂(i)`, at most `min(k + 1, dᵢ + 1)` clusters meet `B₁(i)`
    (`card_clusSet_le_above`, `card_clusSet_le_deg`). Averaging `q^{min(k+1, d+1)}` over the
    uniform rank (`Pr_above`) gives `expProb_rgcr_unit_ge_sum`, and `sum_pow_min` sums the
    geometric series to the paper's last display, `expProb_rgcr_unit_ge_geom`. The condition
    `m − d ≥ 1/(1 − q)` makes the bracket at least `1/(1 − q)` (`div_le_geom_bound_of_le`), which
    gives the treatment half directly. The control half needs `q = 1 − p`, hence the condition
    `m − d ≥ 1/p` (`expProb_rgcr_control_ge`). The printed condition `1/(1 − p)` fails: on the
    path `0–1–2` at `p = 1/10` unit 0 meets it, but the claimed bound is `3 > 1`
    (`rgcr_control_bound_counterexample`).
- label: "Theorem 4.5"
  sketch: |
    For a mixture, `var_condProb_le` shows `Var_θ Pr(A | θ) ≤ π(1 − π)` by `E[q²] ≤ E[q]` for a
    probability `q`. The estimate is the mean of `K` independent conditional probabilities, so
    it is unbiased (`E_mcProb`) with variance `Var_θ Pr(A | θ)/K` (`var_mcProb`), and
    `mse_rel_mcProb_le` divides by `π²` to get relative MSE at most `(1 − π)/(Kπ)`. Theorem 4.2
    gives `π ≥ q/|B₂(i)|`, so `E_mcProb_relErr_sq_le_unit` drops the `1 − π` and obtains
    `|B₂(i)|/(Kq)`. The Lean bound is slightly tighter than the printed one, and the square sits
    inside the expectation, as in the proof.
- label: "Lemma B.6"
  sketch: |
    For independent randomization, `rgcr_expProb` and `rgcr_jointProb` reduce both sides to
    expectations of `q^|Sᵢ|` and `q^|Sᵢ ∪ Sⱼ|`. If `j ∉ B₄(i)` the 2-balls are disjoint
    (`disjoint_ball_two`), so `Sᵢ` and `Sⱼ` are disjoint and the power splits, and
    `E_mul_of_orderLocal` with `orderLocal_pow_clusSet` factors the expectation. For the paper's
    paired complete randomization the printed step `E[P[Eᵢ | C]P[Eⱼ | C]] = P[Eᵢ]P[Eⱼ]` fails,
    because `P[Eᵢ | C]` depends on the parity of the number of larger clusters, which is global.
    `jointProb_cr_far_counterexample` is the 22-unit graph (a 3-path, two `K₄`s, and a hub with
    two `K₅`s) where the hub component is one cluster or splits into 6 and 5, which shifts the
    path's pairing; it gives `π_ij = 1/66 > 1/121 = πᵢπⱼ`. For plain complete randomization,
    the inequality is false too (exact arithmetic, not in Lean). `pcr_far_pair` replaces equality
    by a factor `(n/(n − 4A²))^{2A}`, and `pcr_far_pair_add` proves `π_ij ≤ (πᵢ + δ)(πⱼ + δ)`,
    `δ = 3A/(4n)`, from `1 − a(a − 1)/K ≤ 2^a h(K, a) ≤ 1`, where `h(K, a)` is the coin-averaged
    probability that `a` of `K` clusters share an arm. The paired-design lemmas
    `Pr_pairedArm` and `pairedArm_pair_ne` only check that the design is a valid 1/2 design.
- label: "Theorem 4.6"
  sketch: |
    `var_hatY` writes `Var Ŷ` as `(1/n²)` times diagonal terms `(1 − πᵢ)/πᵢ yᵢ²` plus
    off-diagonal terms `(πᵢⱼ − πᵢπⱼ)/(πᵢπⱼ) yᵢyⱼ`. For `j ∈ B₄(i)` the joint probability is at
    most `πⱼ`, so each term is at most `(1 − πᵢ)/πᵢ Ȳ²`; for `j ∉ B₄(i)` Lemma B.6 makes it
    zero (`jointProb_rgcr_eq_mul_of_far`). Summing gives `var_hatY_rgcr_le`, for independent
    randomization only. The printed proof also claims complete randomization via the false
    Lemma B.6. `PlainCR.var_hatY_le_far` redoes the same argument with far pairs bounded by
    `(1 + γ)πᵢπⱼ`, which adds `γȲ²` (`var_hatY_pcr_le`, from `pcr_far_pair`).
    `var_hatY_pcr_le_sharp` uses pairwise factors `(1 + δ/πᵢ)(1 + δ/πⱼ)` from `pcr_far_pair_add`;
    they sum over pairs to `n²(1 + u)²` with `u = (1/n)∑ᵢ δ/πᵢ`, so the extra term is
    `((1 + u)² − 1)Ȳ²`. For the paired
    design with index ties, `PairedParity` builds `m` four-unit components whose cluster pairing
    shares one parity bit. By the law of total variance and `Var V ≤ 1/4` this gives
    `Var Ŷ ≥ (Cov(u_b, V)/π_b)²` (`var_hatY_ge_exact`), which exceeds the bound `8/m` for
    `m ≥ 11201` (`var_hatY_bound_counterexample`).
- label: "Theorem 4.7"
  sketch: |
    Apply `var_le_of_unit_bound` to Theorem 4.6: it suffices that
    `Ȳ²|B₄(i)|/πᵢ ≤ Ȳ²(d_max + 1)²κ⁴/q` for every `i`. Theorem 4.2 gives `1/πᵢ ≤ |B₂(i)|/q`,
    and restricted growth (`card_ball_le`) gives `|B₄(i)| ≤ κ³(d_max + 1)` and
    `|B₂(i)| ≤ κ(d_max + 1)`, so the constants are the paper's
    (`var_hatY_rgcr_le_growth`). The plain-complete version adds `γȲ²` through
    `var_hatY_pcr_le` (`var_hatY_pcr_le_growth`). `var_hatY_pcr_le_growth_sharp` puts
    `1/πᵢ ≤ 2κ(d_max + 1)` into the smaller term, so `u ≤ 3κ(d_max + 1)²/(2n)`. For the paired design,
    `PairedParity.var_hatY_ge` shows `Var Ŷ ≥ 1/4000` for every `m` on bounded-degree graphs
    (`d_max = 3`, `κ = 4`), contradicting an `O(1/n)` bound.
- label: "Theorem 4.8"
  sketch: |
    `var_htExp_decomp` writes the HT effect estimator as the difference of the treatment and
    control mean estimators, `var_sub_le` gives `Var(X − Y) ≤ 2 Var X + 2 Var Y`, and Theorem 4.7
    at `q = p` and `q = 1 − p` bounds each variance (`var_htExp_rgcr_le`). This holds only for
    independent randomization. `PlainCR.var_htExp_pcr_le` uses the plain-complete form of
    Theorem 4.7, so the extra term is `4γȲ²`; from the sharp form it is `4((1 + u)² − 1)Ȳ²`
    (`PlainCR.var_htExp_pcr_le_sharp`). The paired-design counterexample of Theorem 4.9
    (`PairedParity.var_htExp_consistency_counterexample`) refutes the printed `O(1/n)` claim
    there.
- label: "Theorem 4.9"
  sketch: |
    Theorem 4.8 gives `Var τ̂ ≤ C (d_max + 1)²κ⁴/n` with `C = 2Ȳ²(1/p + 1/(1 − p))`, so
    `tendsto_var_htExp_rgcr` squeezes the variance between 0 and a multiple of the rate, which
    tends to 0. Case (i), `κ` fixed and `d_max = o(n^{1/2})`, and case (ii),
    `κ, d_max = o(n^{1/6})`, are verified by `rate_of_sqrt` and by `IsLittleO` power
    manipulations, so the rate hypothesis holds. For plain complete
    randomization at `p = 1/2`, the proof through `γ` needs the extra `(d_max + 1)³/n → 0`
    (`PlainCR.tendsto_var_htExp_pcr`). The sharp form does not: `κ ≥ 1` gives
    `u ≤ (3/2)(d_max + 1)²κ⁴/n → 0` (`PlainCR.tendsto_var_htExp_pcr_sharp`), so case (i) holds for
    `d_max = o(n^{1/2})` (`PlainCR.tendsto_var_htExp_pcr_of_const_kappa_sharp`). For the paired design,
    `PairedParity.var_htExp_consistency_counterexample` gives `Var τ̂ ≥ 1/4000` under the
    theorem's hypotheses, so the limit is false there.
- label: "Theorem 4.10"
  sketch: |
    For real weights, the density of `Beta(w, 1)` is `w t^{w−1}` on `(0, 1)` (`betaPDF_one`),
    so its CDF is `x^w` (`betaMeasure_one_Iic`). The common step `lintegral_betaMeasure_one`
    computes `E[F(X)] = w/(w + a)` when `F t = t^a` on `(0, 1]`. Part (a) conditions on
    `Xᵢ = t`, where `P[Xⱼ < t] = t^{w₂}`, and applies that step with `a = w₂`
    (`prod_betaMeasure_snd_lt_fst`; the weak form `_le` holds as `Beta` has no atoms). Part (b)
    compares CDFs: `P[max ≤ x] = x^{w₁} x^{w₂} = x^{w₁+w₂}` (`map_max_prod_betaMeasure`,
    through `Measure.ext_of_Iic`). The paper states this for integer weights; this proof covers
    all real `w > 0`.
- label: "Lemma B.7"
  sketch: |
    For independent `Beta(vⱼ, 1)` draws, `P[all < t] = t^{∑ vⱼ}` (`pi_betaMeasure_one_lt`), and
    `lintegral_betaMeasure_one` integrates that over `X₀ ~ Beta(w₀, 1)` to give
    `w₀/(w₀ + ∑ vⱼ)` (`prod_pi_betaMeasure_lt_eq`). Splitting the product measure at unit `i`
    with `measurePreserving_piEquivPiSubtypeProd` gives the argmax form
    `pi_betaMeasure_argmax_eq`. The token model used elsewhere has its own integer-weight
    version, `Pr_top_owner`: each token of `A` is on top with probability `1/|A|` (`Pr_above`),
    so `i` owns the top token with probability `wᵢ/∑_A w`. The Lean library does not formalize
    the bridge between the Beta draws and tokens.
- label: "Theorem 4.11"
  sketch: |
    With `w : U → ℕ`, a unit's score is the best of its `wᵢ` tokens, which has the order of a
    `Beta(wᵢ, 1)` draw. If `i` holds the top token of `B₂(i)`, `i` captures `B₁(i)`
    (`hopMax_eq_of_top`), and that has probability `wᵢ/∑_{B₂(i)} w` (`Pr_top_owner`, with
    `sum_ind_above_le` to avoid double counting tokens). Hence
    `Pr(Eᵢˣ) ≥ q wᵢ/∑ w`, as `expProb_rgcr_ge_of_marginal` shows for any design in which each
    cluster gets arm `x` with probability `q`; `expProb_rgcr_ge` is the independent case and
    `expProb_rgcr3_ge_of_marginal` the 3-net. The conditional verdict is because only integer
    (hence rational) weights are covered.
- label: "Theorem 4.12"
  sketch: |
    `mse_rel_mcProb_le` gives relative MSE at most `(1 − π)/(Kπ) ≤ 1/(Kπ)` for the Monte Carlo
    estimate from `K` independent clusterings. Theorem 4.11 gives `π ≥ q wᵢ/∑_{B₂(i)} w`, so the
    bound is `(1/(Kq)) ∑_{B₂(i)} wⱼ/wᵢ` (`E_mcProb_relErr_sq_le`). The statement is for integer
    weights.
- label: "Theorem 4.13"
  sketch: |
    If `∑_{B₂(i)} wⱼ ≤ λ wᵢ`, Theorem 4.11 gives `Pr(Eᵢˣ) ≥ q wᵢ/∑ w ≥ q/λ` after dividing
    through (`expProb_rgcr_ge_of_ball_sum_le`, with a positivity argument for `λ`). The paper
    applies this to the spectral weights `w*` of `A²`, which are irrational in general. The
    library proves it for any natural-number weights satisfying the inequality, so the spectral
    case is not covered.
- label: "Theorem 4.14"
  sketch: |
    The proof is Theorem 4.6 with a different `1/πᵢ` bound. Theorem 4.13 gives `1/πᵢ ≤ λ/q`, and
    `|B₄(i)| ≤ κ³(d_max + 1)` from restricted growth, so `var_le_of_unit_bound` yields
    `Ȳ²λ(d_max + 1)κ³/(nq)` (`var_hatY_rgcr_le_of_ball_sum_le`), for independent randomization.
    The plain-complete version adds `γȲ²` (`PlainCR.var_hatY_pcr_le_of_ball_sum_le`), or
    `((1 + u)² − 1)Ȳ²` with `u = 3λ(d_max + 1)/(2n)` from `1/πᵢ ≤ 2λ`
    (`PlainCR.var_hatY_pcr_le_of_ball_sum_le_sharp`). For the
    paired design the proof breaks at Lemma B.6, and the library's form (any weights with
    `∑_{B₂(i)} wⱼ ≤ λ wᵢ`) fails on the parity family
    (`PairedParity.var_hatY_spectral_counterexample`, `m ≥ 716801`). The family is
    disconnected, which the Perron weights exclude, so the paper's own statement is unproved
    rather than refuted.
- label: "Theorem 4.15"
  sketch: |
    As in Theorem 4.8: `var_htExp_decomp` and `var_sub_le` split the effect estimator into two
    mean estimators, each bounded by Theorem 4.14 (`var_htExp_rgcr_le_of_ball_sum_le`), for
    independent randomization. The plain-complete version has `4γȲ²`
    (`PlainCR.var_htExp_pcr_le_of_ball_sum_le`) or `4((1 + u)² − 1)Ȳ²`
    (`PlainCR.var_htExp_pcr_le_of_ball_sum_le_sharp`). On the paired design, the library's form of the
    theorem fails on the disconnected parity family for `m ≥ 2867201`
    (`PairedParity.var_htExp_spectral_counterexample`), which is not a refutation of the paper's
    connected-graph statement.
- label: "Theorem 4.16"
  sketch: |
    For each ordered pair `(i, j)` with `j ∈ B₂(i)` (a symmetric relation), `wⱼ/wᵢ + wᵢ/wⱼ ≥ 2`
    by `(wᵢ − wⱼ)² ≥ 0`. Summing over `(i, j)` and swapping the order of summation
    (`Finset.sum_comm`) gives `2|{(i, j)}| ≤ 2 ∑ᵢ ∑_{j∈B₂(i)} wⱼ/wᵢ`, which is
    `sum_card_ball_le_sum_weight_ratio`. The printed proof has a factor-2 slip in one line; the
    result is unchanged.
- label: "Theorem 4.17"
  sketch: |
    The Hájek estimator is zero when no unit is exposed, so `hajekY_add_const` shifts it by `τ`
    only on the event `Ŵ ≠ 0`. A measure-preserving involution that swaps the two exposure
    conditions (`SwapsConditions`; flipping every cluster's arm at `p = 1/2` is one,
    `rgcr_swapsConditions`) gives `E[μ̃¹(y0)] = E[μ̃⁰(y0)]`. That yields
    `E[1_A(μ̃¹ − μ̃⁰)] = τ Pr(A)` for `A` = both arms have an exposed unit
    (`hajek_constant_effect_cond`) and `E[μ̃¹(y0 + τ) − μ̃⁰(y0)] = τ Pr(Ŵ¹ ≠ 0)`
    (`hajek_constant_effect`). The printed proof divides by `Ŵ¹`, which vanishes when all
    clusters are in control; this has probability at least `(1 − p)ⁿ`
    (`rgcr_Pr_noExposure_pos`), so `E τ̃ − τ = −τ Pr(Ŵ¹ = 0) ≠ 0` for `τ ≠ 0`
    (`rgcr_hajek_bias`). The repair is to condition on `A`.
- label: "Theorem 5.1"
  sketch: |
    On the `n = km` cycle with a uniformly random rotation and `k` arcs, fix the rotation. The
    exposure indicators are polynomials in the centered arm indicators `wᶜ`, so the HT numerator
    is `kτ(m − 1)/2 + ∑ Cᶜ wᶜ + 2τ ∑ wᶜwᶜ⁺¹` (`htNumerator_eq`). Orthogonality of these
    monomials gives its mean and its variance `(1/4)∑ Cᶜ² + kτ²/4` (`Var_htNumerator`); the
    estimator is unbiased given the rotation (`oDesign_cond_mean`), so `var_mixDesign` leaves
    only the rotation average, `oDesign_var`. For the drift baseline `a + b sin(2πi/n)` the sums
    are evaluated by trigonometric identities, giving `var_htExp_oDesign_eq`. The limit is
    `tendsto_PQ` with `m sin(π/(km)) → π/k` (via `Real.sinc`). For complete randomization
    (`Dc`, exactly `k/2` treated arcs, `E[wᶜ wᵈ] = −1/(4(k − 1))`), `Var_mainPart` computes the
    linear part exactly with the `a` terms cancelling (`sum_Sd_arcs`), `Var_restPart_le` bounds
    the rest, and `Var_add_near` combines them without fourth moments
    (`abs_var_htExp_ocDesign_sub_le`). The appendix covariances printed in the paper have the
    wrong sign, and the Lean proof avoids them by computing the whole variance; the pairing is a
    uniformly random matching, as in the paper's `1/(k − 1)`.
```
