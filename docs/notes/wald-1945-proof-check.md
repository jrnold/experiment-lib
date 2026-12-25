# Proof check: Wald, "Sequential tests of statistical hypotheses" (Annals of Mathematical Statistics 1945)

Lean: `ExperimentLib/Papers/Wald1945/` (namespace `ExperimentLib.Wald1945`; the index is
`ExperimentLib.Wald1945.Paper`), with the general pieces in
`ExperimentLib/Probability/StoppingRule/` (`Basic.lean`, `Wald.lean`, `ExitTime.lean`) and
`ExperimentLib/Statistics/Sequential/` (`LikelihoodRatio.lean`, `SPRT.lean`,
`MixtureLikelihoodRatio.lean`). It has no `sorry`, and
`scripts/axcheck.sh Wald1945` shows only `propext`, `Classical.choice` and `Quot.sound`. The glob
`ExperimentLib.Papers.Wald1945.+` is in `lakefile.toml`. Python mirror:
`tests/test_exact_wald_1945.py` (exact dynamic programming for Bernoulli SPRTs at 50 digits, and
scipy recomputation of the normal-theory formulas, Table 1, and spot checks of Tables 2–3). Linear:
JRN-707.

Source. Wald (1945), Annals of Mathematical Statistics 16(2), 117–186, DOI
10.1214/aoms/1177731118, free to read on Project Euclid under the Institute of Mathematical
Statistics' copyright with no open licence, so the paper is ineligible for formal-papers. The PDF
has no text layer; I read the page images (`~/data/experiment-lib/papers/wald-1945/pages/`) and a
tesseract transcription of them. Journal page `p` is PDF page `p − 116`. Every finding below was
checked against the page image, not only the transcription.

Read from: OCR of a scan (tesseract on the page images; every statement in the outline and every
finding was checked against the page images `pages/p-12.png` to `p-65.png`).

## Summary

The mathematics of Part I holds up. The SPRT terminates almost surely (3.11), Wald's error bounds
(3.12)–(3.21) hold, and so do the consequences of the thresholds `A = (1−β)/α`, `B = β/(1−α)`: `α' ≤
α/(1−β)`, `β' ≤ β/(1−α)` and `α' + β' ≤ α + β` (3.26)–(3.30), proved for the SPRT's own error
probabilities. Lean proves the error bounds for any joint densities, either of which may vanish,
which is Wald's claim in §3.2 that independence is not needed; termination, which he assumes there, is
not needed either. The bounds therefore hold for the weighted alternative of §6.1, with `∫ w(θ)β(θ) dθ = β`
(6.5). The binomial values of `δ`, `η` (3.49)–(3.52) and `ξ`, `ξ'` (4.15)–(4.16) are proved from
their definitions. Wald's identity (4.4), the fundamental identity (3.32) (and (4.35) for real
`t`), the exact part of the ASN formula (4.6)–(4.7), the truncation bounds (4.63)–(4.66), Lemmas 1
and 2 and the lower bound on the expected sample size of any sequential test (the Theorem of §4.7,
(4.80)–(4.81)) are all formalized and true. The OC bounds (3.42)–(3.44) are formalized only in part:
the algebra from the brackets (3.40)–(3.41) to (3.42), and the outer halves of the brackets for the
SPRT; the inner halves, through `δ` and `η`, and the `h < 0` case are checked in Python.
Termination comes with Stein's geometric tail: every moment and an exponential moment of `N` are
finite.

One proof step is wrong but its conclusion survives (moderate). The proof of (4.3) bounds
`|Z_N − Z_n| < 2(log A + |log B|)` when the test runs past `N`, but the stopped walk can overshoot
the boundary by any amount when `z` is unbounded. Wald's identity (4.4) is still true; Lean proves
it by dominating the partial sums with `∑ₖ 1{n > k}|zₖ|`, whose mean is `E n · E|z| < ∞`.

The rest are remarks and nits. (3.11) needs `f₀ ≠ f₁`, implicit in testing two distinct hypotheses.
(3.24)–(3.25) presuppose exact thresholds `A(α, β)`, `B(α, β)`, which need not exist for discrete
`z`. The Taylor remainder in the proof of Lemma 1 has the wrong range for negative arguments. The
"lower bounds" (4.61)–(4.62) and "upper bounds" (4.69)–(4.70) and Tables 2–3 rest on normal
approximations, so they are approximate bounds (minor). The Theorem of §4.7 needs `E₀z < 0` and
`E₁z > 0` finite, which the paper uses without stating. Table 1 reproduces from Wald's formulas
to the printed digits (all 25 cells of panel A); Tables 2 and 3 are spot-checked (three cells of
Table 2 and two of Table 3, at `n₀ = 1000`), not reproduced in full.

## Paper outline

Statements are transcribed from the page images (`pages/p-NN.png`, PDF page = journal page −
116), not from the OCR text. Part I only, plus the §5 and §6 results that are tagged; the
approximate formulas get one-line entries.

```yaml
estimand: "Sequential test of H_0: f = f_0 against H_1: f = f_1; error probabilities alpha = P_0(accept H_1), beta = P_1(accept H_0), and the expected sample number E_i(n)"
settings:
  iid-simple:
    random: "the observations x_1, x_2, ... ad inf., i.i.d. with density f(x); z_i = log f_1(x_i)/f_0(x_i)"
    fixed: "the densities f_0, f_1 and the thresholds 0 < B < A (from section 3.3 on, B < 1 < A)"
    law: "f = f_0 under H_0, f = f_1 under H_1; under a general H, f is any density (OC function and ASN)"
    results: ["(3.1)-(3.10)", "Section 3.4 standing assumptions", "(3.11)", "(3.12)", "(3.13)", "(3.14)-(3.21)", "(3.24)-(3.25)", "(3.26)-(3.30)", "(3.31)-(3.34)", "(3.35)-(3.44)", "(3.36)-(3.37)", "(3.49)-(3.52)", "(3.53)-(3.57)", "(4.1)-(4.5)", "(4.6)-(4.7)", "(4.8)", "(4.9)-(4.14)", "(4.15)-(4.16)", "(4.35)", "(4.39)", "(4.53)-(4.55)", "(4.56)-(4.62)", "(4.63)-(4.66)", "(5.1)-(5.5)", "(5.6)-(5.10)", "(5.12)-(5.13)", "(5.17)-(5.18)", "(5.34)-(5.37)"]
  dependent:
    random: "the observations x_1, x_2, ..., with joint densities p_{im}(x_1, ..., x_m) under H_i, consistent in m (footnote 9)"
    fixed: "the joint densities and the thresholds A, B"
    law: "H_i: the joint density of x_1, ..., x_m is p_{im} (i = 0, 1)"
    results: ["Section 3.2, dependent observations", "(4.71)-(4.74)", "Lemma 1", "Lemma 2", "Theorem", "(6.1)-(6.5)", "(6.15)"]
results:
  - label: "(3.1)-(3.10)"
    kind: "definition"
    source: "own"
    statement: |
      Accept H_1 if (3.8) p_{1m}/p_{0m} \ge A. Accept H_0 if (3.9) p_{1m}/p_{0m} \le B.
      Take an additional observation if (3.10) B < p_{1m}/p_{0m} < A. ... The constants
      A and B are chosen so that 0 < B < A ...
    inherits: []
    depends_on: []
    readings:
      - choice: "whether the test may stop before the first observation"
        reading: "m runs over 1, 2, ...; the test of DensitySPRT.lean starts at m = 1, and the log-ratio rule indexes from L_0 = 0, which lies in (log B, log A) when B < 1 < A"
        evidence: "p. 127: n is the smallest integral value of m for which (3.8) or (3.9) holds, m = 1, 2, ..."
  - label: "(3.11)"
    kind: "result"
    source: "cited: Wald (1944), Lemma 1 (reference [4])"
    statement: |
      P_i(Q_0 + Q_1) = 1  (i = 0, 1)
    inherits: []
    depends_on: ["(3.1)-(3.10)"]
    readings:
      - choice: "whether f_0 = f_1 is allowed"
        reading: "P_i(z != 0) > 0, i.e. f_0 != f_1 on a set of positive probability"
        evidence: "two distinct simple hypotheses; p. 134 assumes the variance of z_i is not zero"
  - label: "(3.12)"
    kind: "result"
    source: "own"
    statement: |
      P_1(Q_1) \ge A P_0(Q_1)
    inherits: []
    depends_on: ["(3.1)-(3.10)"]
    readings: []
  - label: "(3.13)"
    kind: "result"
    source: "own"
    statement: |
      P_1(Q_0) \le B P_0(Q_0).
    inherits: []
    depends_on: ["(3.1)-(3.10)"]
    readings: []
  - label: "(3.14)-(3.21)"
    kind: "result"
    source: "own"
    statement: |
      (3.14) P_0(Q_1) = \alpha; P_1(Q_0) = \beta. (3.15) P_0(Q_0) = 1 - \alpha;
      P_1(Q_1) = 1 - \beta. (3.16) 1 - \beta \ge A\alpha. (3.17) \beta \le B(1 - \alpha).
      (3.18) \alpha/(1-\beta) \le 1/A. (3.19) \beta/(1-\alpha) \le B.
      (3.20) \alpha \le 1/A. (3.21) \beta \le B.
    inherits: []
    depends_on: ["(3.11)", "(3.12)", "(3.13)"]
    readings: []
  - label: "Section 3.2, dependent observations"
    kind: "result"
    source: "own"
    statement: |
      if H_i states that the joint distribution of x_1, x_2, ..., x_m is given by the joint
      probability density function p_{im}(x_1, ..., x_m) (i = 0, 1; m = 1, 2, ..., ad inf.)
      and if (3.11) holds, then for the sequential test of H_0 against H_1, as defined by
      (3.8), (3.9) and (3.10), the inequalities (3.18) and (3.19) remain valid.
    inherits: []
    depends_on: ["(3.14)-(3.21)"]
    readings:
      - choice: "what the densities are with respect to"
        reading: "a common measure for each m; either joint density may vanish, and the ratio is infinite where only p_{0m} does"
        evidence: "p. 127 sets the ratio to 1 when p_{1m} = p_{0m} = 0, so one density may be zero alone; the proof of (3.12) and (3.13) on p. 128 is pointwise and needs no absolute continuity"
  - label: "(3.24)-(3.25)"
    kind: "result"
    source: "own"
    statement: |
      A(\alpha, \beta) \le (1 - \beta)/\alpha and B(\alpha, \beta) \ge \beta/(1 - \alpha).
    inherits: []
    depends_on: ["(3.14)-(3.21)"]
    readings: []
  - label: "(3.26)-(3.30)"
    kind: "result"
    source: "own"
    statement: |
      (3.26) \alpha'/(1-\beta') \le 1/a(\alpha,\beta) = \alpha/(1-\beta).
      (3.27) \beta'/(1-\alpha') \le b(\alpha,\beta) = \beta/(1-\alpha).
      (3.28) \alpha' \le \alpha/(1-\beta). (3.29) \beta' \le \beta/(1-\alpha).
      (3.30) \alpha' + \beta' \le \alpha + \beta.
    inherits: []
    depends_on: ["(3.14)-(3.21)"]
    readings:
      - choice: "which errors are primed"
        reading: "alpha', beta' are the error probabilities of the SPRT with A = (1-beta)/alpha, B = beta/(1-alpha); alpha, beta are targets in (0, 1) with alpha + beta < 1"
        evidence: "p. 131, last paragraph; p. 134 restricts to alpha + beta < 1"
  - label: "Section 3.4 standing assumptions"
    kind: "assumption"
    source: "own"
    statement: |
      Since B must be less than A, we shall consider only values \alpha and \beta for which
      (1-\beta)/\alpha \gt \beta/(1-\alpha). This inequality is equivalent to \alpha + \beta \lt 1, which in
      turn implies that B \lt 1 and A \gt 1. Thus, in all that follows it will be assumed that
      A \gt 1 and B \lt 1. We shall also assume that the variance of z_i is not zero.
    inherits: []
    depends_on: []
    readings: []
  - label: "(3.31)-(3.34)"
    kind: "result"
    source: "cited: Wald (1944), equation (16) (reference [4]), for (3.32)"
    statement: |
      (3.31) Z_j = z_1 + ... + z_j. (3.32) E e^{Z_n h} = 1.
      (3.33) (1 - \gamma) E^* + \gamma E^{**} = 1. (3.34) \gamma = (1 - E^*)/(E^{**} - E^*).
    inherits: ["Section 3.4 standing assumptions"]
    depends_on: ["(3.11)"]
    readings:
      - choice: "conditions on h"
        reading: "h != 0 real with phi(h) = E e^{hz} = 1, under the true H"
        evidence: "p. 134: exactly one real h with h != 0 and phi(h) = 1"
  - label: "(3.36)-(3.37)"
    kind: "result"
    source: "cited: Wald (1944), relations (23) and (26) (reference [4])"
    statement: |
      (3.36) B^h \{ glb_\zeta \zeta E(e^{hz} | e^{hz} \le 1/\zeta) \} \le E^* \le B^h  (h > 0)
      (3.37) A^h \le E^{**} \le A^h \{ lub_\rho \rho E(e^{hz} | e^{hz} \ge 1/\rho) \}  (h > 0).
    inherits: ["Section 3.4 standing assumptions"]
    depends_on: ["(3.31)-(3.34)"]
    readings: []
  - label: "(3.35)-(3.44)"
    kind: "result"
    source: "own"
    statement: |
      (3.38) glb_\zeta \zeta E(e^{hz} | e^{hz} \le 1/\zeta) = \eta,
      (3.39) lub_\rho \rho E(e^{hz} | e^{hz} \ge 1/\rho) = \delta,
      (3.40) B^h \eta \le E^* \le B^h (h > 0), (3.41) A^h \le E^{**} \le A^h \delta (h > 0).
      (3.42) (1 - B^h)/(\delta A^h - B^h) \le \gamma \le (1 - \eta B^h)/(A^h - \eta B^h) (h > 0)
      (3.44) (1 - A^h)/(\delta B^h - A^h) \le 1 - \gamma \le (1 - \eta A^h)/(B^h - \eta A^h) (h < 0)
    inherits: ["Section 3.4 standing assumptions"]
    depends_on: ["(3.31)-(3.34)", "(3.36)-(3.37)"]
    readings:
      - choice: "range of zeta and rho"
        reading: "zeta > 1 and 0 < rho < 1"
        evidence: "p. 135: zeta restricted to values > 1, rho positive and < 1"
  - label: "(3.49)-(3.52)"
    kind: "result"
    source: "own"
    statement: |
      (3.49) \delta = (p_1/p_0)^h (h > 0). (3.50) \eta = (q_1/q_0)^h (h > 0).
      (3.51) \delta = (q_1/q_0)^h (h < 0). (3.52) \eta = (p_1/p_0)^h (h < 0).
    inherits: ["Section 3.4 standing assumptions"]
    depends_on: ["(3.35)-(3.44)"]
    readings:
      - choice: "ordering of p_0, p_1"
        reading: "p_1 > p_0"
        evidence: "p. 137: it can be assumed without loss of generality that p_1 > p_0"
  - label: "(3.53)-(3.57)"
    kind: "result"
    source: "own"
    statement: |
      (3.53) f_i(x) = (2\pi)^{-1/2} e^{-(x - \theta_i)^2/2}. (3.55) z = 2\Delta x.
      (3.56) \varphi(t) = e^{2\Delta\theta t + 2\Delta^2 t^2}. (3.57) h = -\theta/\Delta.
    inherits: ["Section 3.4 standing assumptions"]
    depends_on: ["(3.31)-(3.34)"]
    readings:
      - choice: "parametrization"
        reading: "theta_0 = -Delta, theta_1 = Delta with Delta > 0; general theta_0 < theta_1 by translation"
        evidence: "p. 138: assume without loss of generality that theta_0 = -Delta and theta_1 = Delta"
  - label: "(4.1)-(4.5)"
    kind: "result"
    source: "own"
    statement: |
      (4.1) Z_N = Z_n + Z'_n ... (4.2) N Ez = E Z_n + E Z'_n.
      Since the probability that n > N converges to zero as N \to \infty, and since
      |Z'_n| \lt 2(log A + |log B|) if n \gt N, it can be seen that
      (4.3) lim_{N=\infty} [E Z'_n - E(N - n) Ez] = 0. (4.4) E Z_n = E n E z.
      (4.5) E n = E Z_n / E z
    inherits: ["Section 3.4 standing assumptions"]
    depends_on: ["(3.11)"]
    readings:
      - choice: "integrability"
        reading: "E|z| < infinity and E n < infinity"
        evidence: "the expectations in (4.2) and (4.4) must exist; Stein's tail gives E n < infinity"
  - label: "(4.6)-(4.7)"
    kind: "result"
    source: "own"
    statement: |
      (4.6) E Z_n = (1 - \gamma) E^* Z_n + \gamma E^{**} Z_n.
      (4.7) E n = [(1 - \gamma) E^* Z_n + \gamma E^{**} Z_n] / E z.
    inherits: ["Section 3.4 standing assumptions"]
    depends_on: ["(4.1)-(4.5)"]
    readings: []
  - label: "(4.8)"
    kind: "result"
    source: "own"
    statement: |
      E n \sim [(1 - \gamma) log B + \gamma log A] / E z  (an approximation)
    inherits: ["Section 3.4 standing assumptions"]
    depends_on: ["(4.6)-(4.7)"]
    readings: []
  - label: "(4.9)-(4.14)"
    kind: "result"
    source: "own"
    statement: |
      (4.9) \xi = Max_r E(z - r | z \ge r) (r \ge 0), (4.10) \xi' = Min_r E(z + r | z + r \le 0).
      (4.11) log A \le E^{**} Z_n \le log A + \xi. (4.12) log B + \xi' \le E^* Z_n \le log B.
      (4.13), (4.14): the resulting bounds on E n for E z > 0 and E z < 0.
    inherits: ["Section 3.4 standing assumptions"]
    depends_on: ["(4.6)-(4.7)"]
    readings: []
  - label: "(4.15)-(4.16)"
    kind: "result"
    source: "own"
    statement: |
      (4.15) \xi = Max_r E(z - r | z \ge r) = log (p_1/p_0).
      (4.16) \xi' = Min_r E(z + r | z + r \le 0) = log (q_1/q_0).
    inherits: ["Section 3.4 standing assumptions"]
    depends_on: ["(4.9)-(4.14)"]
    readings: []
  - label: "(4.35)"
    kind: "result"
    source: "cited: Wald (1944), equation (15) (reference [4])"
    statement: |
      E\{ e^{Z_n t} [\varphi(t)]^{-n} \} = 1  (\varphi(t) = E e^{zt})
      for all points t of the complex plane for which \varphi(t) exists and |\varphi(t)| \ge 1.
    inherits: ["Section 3.4 standing assumptions"]
    depends_on: ["(3.11)"]
    readings: []
  - label: "(4.39)"
    kind: "result"
    source: "own"
    statement: |
      h = -2 E z / \sigma_z^2  (z normal)
    inherits: ["Section 3.4 standing assumptions"]
    depends_on: ["(4.35)"]
    readings: []
  - label: "(4.53)-(4.55)"
    kind: "result"
    source: "own"
    statement: |
      (4.53) \bar P_0(n_0) = P_0[\sum_{\alpha=1}^{n_0} z_\alpha \le log B],
      (4.54) \bar P_1(n_0) = P_1[\sum z_\alpha \ge log A]. It is clear that
      (4.55) \bar P_i(n_0) \le P_i(n_0)  (i = 0, 1).
    inherits: ["Section 3.4 standing assumptions"]
    depends_on: ["(3.1)-(3.10)"]
    readings: []
  - label: "(4.56)-(4.62)"
    kind: "result"
    source: "own"
    statement: |
      (4.56)-(4.60): normal approximations to the termination probabilities. The tagged claim:
      (4.61) P_1(n_0) \ge G[\lambda_1(n_0)], and its H_0 analogue (4.62), with the normal
      approximations (4.59)-(4.60) substituted into (4.55).
    inherits: []
    depends_on: ["(4.53)-(4.55)"]
    readings: []
  - label: "(4.63)-(4.66)"
    kind: "result"
    source: "own"
    statement: |
      (4.63) \alpha(n_0) \le \alpha + \rho_0(n_0). (4.64) \alpha(n_0) \le \alpha + \bar\rho_0(n_0).
      (4.65) \beta(n_0) \le \beta + \rho_1(n_0). (4.66) \beta(n_0) \le \beta + \bar\rho_1(n_0).
    inherits: ["Section 3.4 standing assumptions"]
    depends_on: ["(3.1)-(3.10)"]
    readings:
      - choice: "decision rule at the truncation point"
        reading: "at n_0, accept H_0 if 0 >= Z_{n_0} > log B and H_1 if 0 < Z_{n_0} < log A, as on p. 152"
        evidence: "rho_0 is defined by 0 < Z_{n_0} < log A and rho_1 by log B < Z_{n_0} <= 0, p. 153"
  - label: "(4.71)-(4.74)"
    kind: "result"
    source: "own"
    statement: |
      (4.71) E_0^*(p_{1n}/p_{0n} | S) = P_1[Q_0(S)]/P_0[Q_0(S)] = \beta/(1 - \alpha)
      (4.72) E_0^{**}(p_{1n}/p_{0n} | S) = P_1[Q_1(S)]/P_0[Q_1(S)] = (1 - \beta)/\alpha
      (4.73), (4.74): the same under H_1 with p_{0n}/p_{1n}.
    inherits: []
    depends_on: ["Section 3.2, dependent observations"]
    readings: []
  - label: "Lemma 1"
    kind: "result"
    source: "own"
    statement: |
      For any random variable u the inequality (4.75) e^{Eu} \le E e^u holds.
    inherits: []
    depends_on: []
    readings: []
  - label: "Lemma 2"
    kind: "result"
    source: "own"
    statement: |
      Let S be a sequential test such that there exists a finite integer N with the property
      that the number n of observations required for the test is \le N. Then
      (4.79) E_i(n | S) = E_i(log (p_{1n}/p_{0n}) | S) / E_i(z)  (i = 0, 1).
    inherits: []
    depends_on: ["(4.1)-(4.5)"]
    readings: []
  - label: "Theorem"
    kind: "result"
    source: "own"
    statement: |
      Let S be any sequential test for which the probability of an error of the first kind is
      \alpha, the probability of an error of the second kind is \beta and the probability that
      the test procedure will eventually terminate is equal to one. Then
      (4.80) E_0(n|S) \ge [(1-\alpha) log (\beta/(1-\alpha)) + \alpha log ((1-\beta)/\alpha)] / E_0(z)
      and (4.81) E_1(n|S) \ge [\beta log (\beta/(1-\alpha)) + (1-\beta) log ((1-\beta)/\alpha)] / E_1(z)
    inherits: []
    depends_on: ["(4.71)-(4.74)", "Lemma 1", "Lemma 2"]
    readings:
      - choice: "signs and finiteness of E_i(z)"
        reading: "E_0(z) < 0 < E_1(z), both finite"
        evidence: "p. 157 uses E_0(z) below 0 and E_1(z) above 0 to divide"
  - label: "(5.1)-(5.5)"
    kind: "result"
    source: "own"
    statement: |
      (5.1) \frac{m!}{d!(m-d)!} p^d (1-p)^{m-d}  (d = 0, 1, ..., m).
      (5.2) \frac{p_{1m}}{p_{0m}} = \frac{p_1^{d_m}(1-p_1)^{m-d_m}}{p_0^{d_m}(1-p_0)^{m-d_m}}  (m = 1, 2, ...),
      where d_m denotes the number of defectives found in the first m units inspected.
      Reject the lot (accept H_1) if (5.3) p_{1m}/p_{0m} \ge (1-\beta)/\alpha.
      Accept the lot if (5.4) p_{1m}/p_{0m} \le \beta/(1-\alpha).
      Take an additional observation if (5.5) \beta/(1-\alpha) \lt p_{1m}/p_{0m} \lt (1-\beta)/\alpha.
    inherits: []
    depends_on: ["(3.1)-(3.10)"]
    readings:
      - choice: "what (5.1)-(5.5) assert"
        reading: "the binomial case of the SPRT (3.8)-(3.10), with H_0: p = p_0 and H_1: p = p_1"
        evidence: "p. 160: 'According to formulas (3.8), (3.9), (3.10) and section 3.3 the sequential test T is given as follows'"
  - label: "(5.6)-(5.10)"
    kind: "result"
    source: "own"
    statement: |
      d_m \ge [log((1-\beta)/\alpha) + m log((1-p_0)/(1-p_1))] / [log(p_1/p_0) - log((1-p_1)/(1-p_0))]
      and the analogues (5.7)-(5.8); acceptance number A_m (5.9), rejection number R_m (5.10).
    inherits: []
    depends_on: ["(3.1)-(3.10)"]
    readings: []
  - label: "(5.12)-(5.13)"
    kind: "result"
    source: "own"
    statement: |
      (5.12) p (p_1/p_0)^h + (1 - p)((1 - p_1)/(1 - p_0))^h = 1.
      (5.13) p = [1 - ((1-p_1)/(1-p_0))^h] / [(p_1/p_0)^h - ((1-p_1)/(1-p_0))^h].
    inherits: ["Section 3.4 standing assumptions"]
    depends_on: ["(3.31)-(3.34)"]
    readings: []
  - label: "(5.17)-(5.18)"
    kind: "result"
    source: "own"
    statement: |
      (5.17) p = (1 - p_1) p_2 / [p_1(1 - p_2) + p_2(1 - p_1)],
      (5.18) 1 - p = p_1(1 - p_2) / [p_1(1 - p_2) + (1 - p_1) p_2]; p = 1/2 if p_1 = p_2,
      p \lt 1/2 if p_1 \gt p_2 and p \gt 1/2 if p_1 \lt p_2.
    inherits: []
    depends_on: []
    readings: []
  - label: "(5.34)-(5.37)"
    kind: "result"
    source: "own"
    statement: |
      (5.34) L_\theta \sim 1 - \frac{1 - (\beta/(1-\alpha))^h}{((1-\beta)/\alpha)^h - (\beta/(1-\alpha))^h}
      = \frac{((1-\beta)/\alpha)^h - 1}{((1-\beta)/\alpha)^h - (\beta/(1-\alpha))^h}  (an approximation),
      (5.35) z = \log \frac{e^{-(x-\theta_1)^2/(2\sigma^2)}}{e^{-(x-\theta_0)^2/(2\sigma^2)}}
      = \frac{1}{2\sigma^2}[2(\theta_1-\theta_0)x + \theta_0^2 - \theta_1^2],
      (5.36) \varphi(t) = e^{[(\theta_0^2-\theta_1^2)/(2\sigma^2) + (\theta_1-\theta_0)\theta/\sigma^2] t + (\theta_1-\theta_0)^2 t^2/(2\sigma^2)}.
      "The value h is the non-zero real root of the equation \varphi(t) = 1. Hence"
      (5.37) h = \frac{(\theta_1^2-\theta_0^2) - 2(\theta_1-\theta_0)\theta}{(\theta_1-\theta_0)^2}
      = \frac{\theta_1 + \theta_0 - 2\theta}{\theta_1 - \theta_0}.
    inherits: []
    depends_on: ["(3.35)-(3.44)"]
    readings:
      - choice: "the law of x"
        reading: "x normal with mean theta and known variance sigma^2, as in section 5.4"
        evidence: "p. 175: 'z is normally distributed with mean ... and variance (theta_1 - theta_0)^2/sigma^2', from x with mean theta"
  - label: "(6.1)-(6.5)"
    kind: "result"
    source: "own"
    statement: |
      (6.1) p_{1n} = \int_{\Omega^*} w(\theta) [\prod_{\alpha=1}^n f(x_{1\alpha}, ..., x_{p\alpha}, \theta)] d\theta.
      (6.2)-(6.4) the SPRT with p_{1n}/p_{0n} against A, B. (6.5) \int_{\Omega^*} w(\theta)\beta(\theta) d\theta = \beta.
    inherits: []
    depends_on: ["Section 3.2, dependent observations"]
    readings:
      - choice: "whether (6.5) is exact"
        reading: "(6.5) holds with the exact A, B; with A = (1-beta)/alpha, B = beta/(1-alpha) it holds only approximately"
        evidence: "p. 177: the constants A and B are chosen so that the error probabilities are alpha and beta; for practical purposes we may put A = (1-beta)/alpha"
  - label: "(6.15)"
    kind: "result"
    source: "own"
    statement: |
      [ (1/2)(2\pi)^{-n/2} \{exp[-\frac12\Sigma(x_\alpha - d_0)^2] + exp[-\frac12\Sigma(x_\alpha + d_0)^2]\} ]
      / [ (2\pi)^{-n/2} exp[-\frac12 \Sigma x_\alpha^2] ]
      = \frac12 exp[-\frac12 n d_0^2] \{exp[n\bar x d_0] + exp[-n\bar x d_0]\}.
    inherits: []
    depends_on: ["(6.1)-(6.5)"]
    readings: []
symbols:
  - name: "n and N"
    meaning: "n is the (random) number of observations; N is a fixed integer in section 4.1 and a truncation point in section 4.7; Lean writes N or stopTime for Wald's n"
  - name: "h"
    meaning: "the nonzero real root of phi(h) = 1 under the true distribution of z; h = 1 under H_0 and h = -1 under H_1 (p. 135)"
  - name: "xi in (4.77)"
    meaning: "the Taylor intermediate point, unrelated to the excess bounds xi, xi' of (4.9)-(4.10)"
  - name: "alpha in (4.53)-(4.66)"
    meaning: "also used as a summation index (z_alpha), not the error probability"
```

## Setting as formalized

- **Observations and stopping rules** (`StoppingRule/Basic.lean`). Observations `X n : Ω → α`. The
  past σ-algebra `pastSigma X n` is generated by `X 0, …, X (n−1)`. A stopping rule is an antitone
  family of continuation sets `cont n ∈ pastSigma X n`; the stopping time `N = stopTime` is the
  first `n` with `ω ∉ cont n`, valued in `ℕ∞`. Wald's sample number `n` is our `N` (Wald writes `n`
  for the sample number and `N` for a fixed horizon in §4.1; the Lean names follow the modern
  convention).
- **Likelihood ratio** (`Statistics/Sequential/LikelihoodRatio.lean`). `IsLogLRProcess P₀ P₁ X L`
  says `P₁(E) = ∫_E e^{L n} dP₀` for every `E` decided by the first `n` observations. This covers
  Wald's §3.2 dependent case when `p₀ₙ` and `p₁ₙ` vanish together: it needs `P₁ ≪ P₀` and
  `P₀ ≪ P₁` on each `F_n`. For i.i.d.
  observations with `law_{P₁}(X n) = e^z · law_{P₀}(X n)`, the walk `∑_{k<n} z(X k)` is such a
  process (`isLogLRProcess_walk`, by a π-system argument).
- **Densities that may vanish** (`Statistics/Sequential/DensitySPRT.lean`). `HasJointDensities`
  gives, for each `n`, the density of the first `n` observations with respect to some measure, with
  no independence and no absolute continuity between the two laws. `densityRatio` is Wald's ratio
  (p. 127): `1` if both densities vanish, `∞` if only `p₀ₘ` does. The test looks at `m = 1, 2, …` and
  takes any thresholds `0 ≤ B < A`, so it is Wald's (3.8)–(3.10) exactly. The error bounds of §3.2,
  §3.3 and §6.1 are proved in this form, and their verdicts rest on it.
- **The SPRT** (`SPRT.lean`). `sprt X L hL a b` continues while `L k ∈ (a, b)` for all `k ≤ n`, with
  `a = log B`, `b = log A`. A decision is an event `R n` decided by the first `n` observations;
  `stoppedEvent τ R` is `{N < ∞, R(N) holds}`. The SPRT accepts `H₁` on `{L N ≥ b}` and `H₀` on
  `{L N ≤ a}`.
- **Witness** (`Papers/Wald1945/Model.lean`). The product measure `Measure.infinitePi` on `ℕ → Bool`
  with Bernoulli(1/4) and Bernoulli(3/4) marginals satisfies every hypothesis of the error bounds,
  Wald's identity and the lower bound.

## Conventions settled

- **What is random.** Observations `x₁, x₂, …` drawn under `H₀` or `H₁`, i.i.d. in Part I except
  §3.2 (dependent observations, a joint density for each `n`). Wald's `f(x, θ)` is a density with
  respect to a common measure; the `_density` statements take his `p₁ₙ/p₀ₙ` from
  the joint densities. The log-ratio forms state the likelihood ratio as a Radon–Nikodym relation on
  `σ(x₁, …, x_n)`, which is Wald's ratio when the two densities vanish together.
- **Probabilities of error.** `α` is `P₀(accept H₁)` and `β` is `P₁(accept H₀)`, events of the form
  `{n < ∞, decision at n}`. Wald counts non-termination as no decision; with (3.11) it is null.
- **Thresholds.** The test continues while `B < p₁ₙ/p₀ₙ < A` (strict), accepts `H₁` at `≥ A` and
  `H₀` at `≤ B`. Lean uses the same strict continuation interval, on the ratio itself in the
  `_density` statements and on the log scale in the others.
- **Expectations.** `E n` is an extended-real expectation (`∫⁻`), finite under (3.11)'s
  hypotheses. Wald's identity is stated for integrable `z` and `E n < ∞`, the conditions his proof
  uses.
- **Approximations.** "Approximately" in the paper (`≈`, "very nearly", excess neglected) marks a
  heuristic; those results are recorded, not formalized (finding 7).
- **Quantifiers.** In (3.12)–(3.13) `A`, `B` are any thresholds with `0 < B < A` (p. 127); in
  (3.26)–(3.30) `α`, `β` are the targets and `α'`, `β'` the achieved errors of the test with
  Wald's `A`, `B`.

## Assumption ledger

Hypotheses the Lean statements carry that the paper does not state:

- `f₀ ≠ f₁`, as `P(z ≠ 0) > 0`, for termination (3.11) and Stein's tail (degenerate case;
  finding 2).
- Termination for `sprt_error_bounds` (3.14)–(3.21), (3.15) and the probability forms of (4.63)
  and (4.65), as (3.11) gives it. `measureReal_densityAccept_add_eq_one` (3.15, densities) assumes it
  too. (3.11) is formalized only for a real `z`, as in Wald's proof (p. 128), so termination is not
  proved in general when one density vanishes without the other. The bounds of §3.2 (dependent observations), (3.26)–(3.30) and
  (6.1)–(6.5) do not assume it.
- `P₁ ≪ P₀` and `P₀ ≪ P₁` on each `σ(x₁, …, x_n)`, built into `IsLogLRProcess` (finding 6), since
  the log ratio is real-valued. From §3.4 on Wald works with `z = log(f₁/f₀)` and its moments,
  which presuppose this. The error bounds (3.12)–(3.21), §3.2 (dependent observations),
  (3.26)–(3.30) and (6.1)–(6.5) do not need it: their `_density` aliases allow either density to
  vanish.
- The null density is finite everywhere, and the alternative's may be infinite (the mixture (6.1) can
  be, on a null set); all densities are measurable (regularity).
- `0 < p < 1` for the true success probability in (3.49)–(3.52) and (4.15)–(4.16). It is
  regularity: for `p ∈ {0, 1}` one of the events conditioned on is always null, so `δ`, `η` (or `ξ`,
  `ξ'`) is undefined. The Lean takes any `h` of the stated sign, not only the root of `φ(h) = 1`. The l.u.b., g.l.b., max and min run over
  the `ρ`, `ζ`, `r` whose conditioning event has positive probability, where the conditional
  expectation is defined.
- Joint measurability of `(θ, x) ↦ z θ x` and of the kernel `θ ↦ κ θ` for (6.1)–(6.5) (regularity).
  The `_density` form takes `(θ, x) ↦ f θ x` jointly measurable, `κ θ = ν.withDensity (f θ)` with `ν`
  σ-finite, and `w` a probability (regularity).
- `α, β > 0` and `α + β < 1` for (3.26)–(3.30) and (5.2)–(5.5), Wald's own restriction (p. 134).
- `E|z| < ∞` for Wald's identity, and `E₀z < 0 < E₁z` finite for the §4.7 Theorem (regularity the
  paper's expressions presuppose).
- Measurability of `z` and of the observations (regularity).
- Bounded increments `|z| ≤ c` for the ASN bracket `asn_bounds`. (4.9)–(4.14) stay
  `partialProof`: Lean replaces Wald's `ξ`, `ξ'` by the bounds `M₁`, `−M₀` on the increments,
  which is a weaker conclusion, not the same conclusion under an extra hypothesis.
- `f₀ ≠ f₁` for (3.11) is regularity (two distinct hypotheses presuppose it), so (3.11) stays
  `asStated`, with the counterexample `bernoulli_sprt_eq_never_stops` and a remark.
- `a < 0 < b` (Wald's `B < 1 < A`, p. 134) for the ASN bracket; the error bounds need only
  `a < b`. With `0 ∉ (a, b)` the Lean `sprt` stops before the first observation, so it
  is Wald's test only when `B < 1 < A`; the test of `DensitySPRT.lean` starts at `m = 1` and has no such
  restriction.

## Findings

Severity scale as in `docs/notes/results-index.md`.

### 1. The bound in the proof of (4.3) is false (moderate; conclusion true)

Page 142 (PDF page 26). Wald splits `Z_N = Z_n + Z'_N` for a fixed `N`, with `Z'_N = Z_N − Z_n` when
`n < N` and the complementary piece when `n > N`, and claims `|Z'_N| < 2(log A + |log B|)` when
`n > N`. When `n > N`, `Z_N` lies in `(log B, log A)` but `Z_n` is the stopped sum, which can exceed
`log A` by up to the size of the last increment. Counterexample (`overshoot_counterexample`):
`z₁ = 1/2`, `z₂ = 10`, `log A = 1`, `log B = −1`. The test stops at `n = 2`; at `N = 1`,
`|Z_N − Z_n| = 10 > 4`. The conclusion (4.4) `E Z_n = E n · E z` holds whenever `E n < ∞` and `E|z|
< ∞` (`integral_stoppedSum`); the proof uses `∑ₖ 1{n > k}|zₖ|` as the dominating function. Wald's
argument can be repaired the same way, so the result stands.

### 2. (3.11) needs `f₀ ≠ f₁` (remark)

Page 128. Termination with probability one is quoted from Wald (1944), Lemma 1, which assumes
`P(z ≠ 0) > 0`. If `f₀ = f₁` then `z ≡ 0`, the walk stays at `0 ∈ (log B, log A)` and the test never
stops (`bernoulli_sprt_eq_never_stops`). Testing two distinct simple hypotheses implies
`P(z ≠ 0) > 0`, so this is an implicit hypothesis, not an error. Wald states `var z ≠ 0` only in
§3.4. With it, Lean proves Stein's geometric tail `P(N > n) ≤ Cρⁿ`, so every moment and an
exponential moment of `N` are finite (`lintegral_exit_pow_ne_top`,
`exists_lintegral_exit_exp_ne_top`). Wald's further claim that (3.11) holds for dependent
observations "under very general conditions" (p. 130) has no precise statement; the Lean bounds
for dependent observations (`density_error_bounds`) do not need termination.

### 3. Exact thresholds need not exist (remark)

(3.24)–(3.25), p. 131: "denote by `A(α, β)` and `B(α, β)` the values of `A` and `B` for which the
probabilities of the errors … will take the desired values". For discrete `z` the error
probabilities are step functions of the thresholds, so some `(α, β)` are attained by no pair. The
Python mirror shows jumps of more than `0.005` in `α'` as `log A` varies for a Bernoulli SPRT. The
inequalities hold for any thresholds that do attain `(α, β)`, and (3.26)–(3.30) do not depend on
them.

### 4. Lemma 1's Taylor remainder (nit)

(4.77), p. 156: `e^{u'} = 1 + u' + ½u'² e^{ξ(u')}` "where `0 ≤ ξ(u') ≤ u'`". For `u' < 0` the
intermediate point lies in `[u', 0]`. The conclusion `E e^{u'} ≥ 1` is unaffected. Lean proves
Lemma 1 as Jensen's inequality (`exp_integral_le_integral_exp`).

### 5. Normal-approximation "bounds" (minor)

(4.61)–(4.62) are called lower bounds for the probability of termination within `n₀`, and
(4.69)–(4.70) upper bounds for the truncated error probabilities. Both are exact inequalities
((4.55) and (4.63)–(4.66), all formalized) applied to probabilities that are then replaced by the
normal approximations (4.59)–(4.60) and (4.67)–(4.68). So Tables 2 and 3 are approximate bounds.
Spot checks reproduce the printed values (Table 2: three cells at `n₀ = 1000`; Table 3: the
`n₀ = 1000` row, two cells); the remaining rows were not recomputed.

### 6. Hidden hypotheses of the §4.7 Theorem (remark)

(4.80)–(4.81), p. 156, divide by `E₀z` and `E₁z`, so they need `E₀z < 0 < E₁z` finite. (4.71)–(4.74)
need `P₁ ≪ P₀` on each `F_n` (else (4.71)–(4.72) become inequalities; the Theorem survives). The
truncation step (4.88)–(4.89) is fine but not needed: Lean proves the bound directly for any test
with `E₀ n < ∞` (`integral_stoppedWalk_le`), via Wald's identity and
`∫_D L dP₀ ≤ P₀(D) log(P₁(D)/P₀(D))`; when `E₀ n = ∞` the bound is trivial. The general form
`IsLogLRProcess.integral_stopped_le` needs no independence.

### 7. Approximations recorded, not proved

These are approximations and are not theorems: the OC formula with the excess neglected ((3.35)
used in (5.11), (5.23)–(5.24)), the ASN approximation (4.8) and its uses (4.31)–(4.32), (5.14),
(5.25), (5.34)–(5.36), the characteristic function and distribution of `n` (4.36)–(4.52) except
(4.39), and the statements that `α'`, `β'` are "very nearly" `α`, `β` (§3.3). The §4.7 remark that
the SPRT attains the bound when the excess is zero follows from `asn_identity` with equalities. Its
footnote 12 conjectures exact optimality in general; Wald and Wolfowitz proved it in 1948.

### 8. §6 is an outline (remark)

§6.1 reuses the §3.2 dependent case for a mixture alternative (6.1). The error bounds hold, and the
weighted average of `β(θ)` equals the probability `β` that the test accepts `H₀` under the mixture
(6.5); Lean proves both (`mixture_density_sprt`). With `A = (1−β)/α`, `B = β/(1−α)` in place of exact
thresholds, that probability is only approximately the nominal `β`. The one-coordinate example (6.15) and its
monotonicity in `|x̄|` are formalized (`twoPoint_ratio_eq`, `twoPoint_ratio_lt_iff`). For general
`k`, (6.12)–(6.14) is sound, but the conclusion that `β(θ)` decreases in `|θ|` is asserted ("it can
be shown"). In §6.2 the homogeneity of degree zero of (6.25) checks numerically; property (3),
monotone `β`, is asserted.

## Verified without findings

Checked by hand against the page images and, where numerical, in Python:

- (3.30): multiply (3.26) by `(1−β)(1−β')` and (3.27) by `(1−α)(1−α')` and add; the cross terms
  cancel. Lean: `errors_le_of_wald_thresholds`, applied to the SPRT in
  `density_errors_le_of_wald_thresholds`.
- (3.40)–(3.44): from `ηB^h ≤ E* ≤ B^h` and `A^h ≤ E** ≤ δA^h` and `(1−γ)E* + γE** = 1` the bounds
  (3.42) follow by monotonicity of `(1 − e₀)/(e₁ − e₀)` in both arguments; (3.44) is the `h < 0`
  mirror. Lean: `oc_bounds_of_identity`; Python checks both signs of `h` against exact DP, with
  Wald's binomial `δ`, `η` (3.49)–(3.52).
- `h = 1` under `H₀` and `h = −1` under `H₁` are exact roots; Lean: `bernoulli_lintegral_exp_one`,
  `bernoulli_lintegral_exp_neg_one`.
- (3.56)–(3.57) and (5.37): the normal mgf and its root `(θ₁ + θ₀ − 2θ)/(θ₁ − θ₀)`; (4.39) `h =
  −2Ez/σ²`. Lean: `integral_exp_normalLLR`, `integral_exp_normalLLR_root`, `normal_mgf_root`.
- (3.66)–(3.77): `χ(u) = e^{−2λu}G(u−λ)/G(u+λ)` is decreasing on `u ≥ 0`, so `δ = G(−λ)/G(λ)`;
  Birnbaum's inequality (3.71)–(3.72) and (3.70) hold on a grid of `u ∈ [−8, 8]`. Python.
- (3.49)–(3.52): the bounds in (3.38)–(3.39) are approached as `ρ, ζ → 1` and not attained; Lean:
  `bernoulli_delta_eta_of_pos`, `bernoulli_delta_eta_of_neg`.
- (4.15)–(4.16): `z > 0` exactly on a success, and the extrema are attained at `r = 0`; Lean:
  `bernoulliLLR_pos_iff`, `bernoulli_xi_eq`. (4.18)–(4.20): the
  normal `ξ` closed form and its monotonicity in `r`. Python.
- (4.30), (4.33)–(4.34) and Table 1: all 25 cells of panel A within one unit of the printed
  integer; panel B is panel A transposed.
- (4.41)–(4.43) solve (4.36)–(4.37). Python.
- (4.63)–(4.66): exact set inclusions; Lean (`truncatedRejectOne_subset` and the three siblings,
  with the inequalities between probabilities), and Python against DP for truncated Bernoulli SPRTs.
- (5.2)–(5.10), (5.12) ⟺ (5.13), (5.17)–(5.18): exact algebra. Lean.
- §4.3, p. 146: using `a(α, β)`, `b(α, β)` instead of the exact thresholds only increases `E n`.
  True pointwise: widening the continuation interval delays stopping (`exitRule_stopTime_mono`).

Statement grades (2026-12-25). An independent reader of the first round of changes pointed out that a
real log-likelihood ratio excludes densities that vanish separately, which p. 127 allows. The error
bounds were therefore proved again for joint densities that may be zero. Verdicts changed in this
round: (3.49)–(3.52) and (4.15)–(4.16) from `partialProof` to `asStated`, and (6.1)–(6.5) from
`conditional` to `asStated`.

## Upstream search

Searched with `scripts/find-upstream.py -s wald-1945` for `Wald`, `SPRT|sequential probability
ratio`, `optional stopping`, `stopping times?`, `likelihood ratio`, `overshoot`, `Stein`,
`renewal`, `fundamental identity`, `cumulative sums?`, `random walk`, `exit time|first passage`
and `Jensen`. Full output: `~/data/experiment-lib/logs/jrn-707/upstream-full.txt` (the script's
own log is `~/data/experiment-lib/logs/upstream-search/2026-12-13-wald-1945.txt`).

The search found that PaperLib already formalizes much of Part I, in
`PaperLib/Statistics/Sequential/`. The task brief said no SPRT existed upstream; that check
predates the search script and was wrong. The Lean here was first written before this search, so
its foundations duplicated PaperLib's. JRN-712 (2026-12-14) connected the two and re-derived the
duplicates from PaperLib; `Paper.lean` still aliases the PaperLib theorems next to ours, as the
same results in PaperLib's form.

**The bridge** (`ExperimentLib/Probability/StoppingRule/Bridge.lean`):
`pastSigma_eq_prefixFiltration` (`pastSigma X n` is `prefixFiltration X hX n`, by `rfl`);
`StoppingRule.isStoppingTime_stopTime` (a rule's stopping time is an `IsStoppingTime` for the
prefix filtration) and its converse `StoppingRule.ofIsStoppingTime`,
`stopTime_ofIsStoppingTime`; `StoppingRule.stoppedValue_stopTime` and
`stoppedValue_partialSumProcess` (on `{N < ∞}`, the stopped sum `∑_{k<N} z(X k)` is
`stoppedValue (partialSumProcess (z ∘ X)) N`; on `{N = ∞}` Mathlib's `stoppedValue` reads an
arbitrary index, so the a.e. form `stoppedValue_stopTime_ae` is what transfers integrals).
`ExitTime.lean` adds `levelExitRule_stopTime_eq_logSprtStoppingTime` and
`exitRule_stopTime_eq_logSprtStoppingTime` (the exit time is PaperLib's `logSprtStoppingTime`),
and `SPRT.lean` adds `stoppedEvent_acceptOne_eq_sprtRejectSet`,
`stoppedEvent_acceptZero_eq_sprtAcceptSet` (the decision events are PaperLib's, for the
likelihood ratio `e^L` and thresholds `e^a < e^b`; PaperLib's `A < B` are Wald's `B < A`) and
`IsLogLRProcess.setIntegral_exp_eq` (our hypothesis gives PaperLib's `∫_F L n dP₀ = P₁(F)`).

**Upstream results used** (re-derived through the bridge; local proofs deleted):

- Wald's identity (4.4) and Lemma 2: `integral_stoppedSum` and `integrable_stoppedSum` are
  `integral_stoppedValue_partialSumProcess_of_indep` and
  `integrable_stoppedValue_partialSumProcess_of_indep` (`WaldIdentity.lean`) with the filtration
  `prefixFiltration X`. The `_of_iIndepFun` forms don't fit: they stop real observations on their
  own filtration, while ours sums `z(X k)` and stops on the filtration of `X`, which is finer.
  `integrable_stoppedSum` now assumes a probability measure, as PaperLib does; every use has one.
- Stein's lemma and (3.11): `measure_exit_eq_top` is `measure_logSprtStoppingTime_lt_top_eq_one`;
  `lintegral_exit_pow_ne_top` (and `lintegral_exit_ne_top`) is
  `integrable_untopA_logSprtStoppingTime_pow`; the geometric tail
  `exists_measure_cont_le_geometric` comes from the block tail
  `exists_block_tail_logSprtStoppingTime` (`P(N ≥ mK) ≤ ρᵐ`, rescaled to `ρ^{n/K}`). PaperLib
  assumes `a < b` and `P(z = 0) < 1`; ours assumes `P(z ≠ 0) > 0` and no order on `a`, `b`, and
  the case `b ≤ a` (the walk stops at time `0`) is handled separately. The exponential moment
  `exists_lintegral_exit_exp_ne_top` is not stated upstream and is still derived here from the
  tail.
- Error bounds (3.14)–(3.21): `sprt_error_bounds` is `wald_sprt_reject_bounds` and
  `wald_sprt_accept_bounds` (`LikelihoodRatioTest.lean`). These need no termination, so the new
  `sprt_error_bounds'` drops the hypotheses; `sprt_error_bounds` keeps Wald's statement, with
  termination, for the alias. This is a mild strengthening of Wald's (3.18)–(3.19), not a
  finding against the paper: Wald uses termination only to write `P₁(accept H₁) = 1 - β`, and
  `≤` suffices.

Deleted, with no replacement needed (only the deleted proofs used them):
`StoppingRule.sum_range_stopIndex_eq_tsum`, `tsum_lintegral_enorm_ne_top`,
`measureReal_cont_block_le`, `exists_block` and `stopTime_pow_le`.

**Kept, with the reason** (local declarations that look like PaperLib's but differ):

- (3.12), (3.13): `sprt_accept_one_le`, `sprt_accept_zero_le`. PaperLib's direct form
  (`mul_measureReal_sprtRejectSet_le`) is private; its public forms are the rearranged
  (3.18)–(3.19). Ours are instances of `IsLogLRProcess.ofReal_exp_mul_le_measure`, which holds for
  the decision events of any stopping rule.
- (3.15): `measureReal_acceptZero_add_acceptOne` is an instance of the arbitrary-rule
  `measureReal_stoppedEvent_compl_add`, which the lower bound (4.80) also uses. PaperLib's sum
  lemma is private; its public forms, `one_sub_measureReal_sprtAcceptSet_eq` and
  `one_sub_measureReal_sprtRejectSet_eq`, are the SPRT case only.
- The fundamental identity (3.32), (4.35): `lintegral_exp_walk_stopped`. PaperLib's
  `integral_stoppedValue_waldExpProcess_of_indep` needs `θ S_{τ∧n} ≤ B` a.s., which fails for the
  exit time of an interval (the overshoot is unbounded). Deriving ours from it would add that
  hypothesis.
- Change of measure for arbitrary stopping rules and decision events
  (`IsLogLRProcess.measure_stoppedEvent`, `integral_stopped_le`), OC bounds, the ASN identity and bracket, truncation, and threshold
  monotonicity: absent upstream (verdicts below).

**Not used**: `wald_sprt_overshoot_bounds` brackets the errors when the stopped likelihood ratio
overshoots by factors `γ_A`, `γ_B`: the `h = 1` case (the likelihood ratio itself) of Wald's
`η`, `δ` brackets. Stating that case for (3.35)–(3.44) would add an alias, which this change
does not (the alias list is unchanged). Wald's second identity (`WaldMoment.lean`) is not used:
Wald (1945) does not state it.

Search for the bridge itself (`stopping rules?`, `continuation (region|set|event)s?`,
`prefixFiltration`, `sequential (test|procedure)s?`, `exit time|first exit`, `Stein`): log
`~/data/experiment-lib/logs/upstream-search/2026-12-14-jrn-712-stopping-bridge.txt`. No upstream
library connects continuation-set rules to `IsStoppingTime`: cslib-frontier's
`OptimalStopping/Basic.lean` has stopping rules on finite lists of `PMF` observations, and
PaperLib's `RelaxedStopping.lean` has randomized rules on a finite horizon, neither with a
bridge to `prefixFiltration`.

Ingredients:

- **SPRT and error bounds (3.12)–(3.13): present.** `ProbabilityTheory.wald_sprt_reject_bounds`,
  `wald_sprt_accept_bounds` and the change of measure on `ℱ_τ`,
  `setIntegral_stoppedValue_eq_measureReal`, in `LikelihoodRatioTest.lean`. They take a
  likelihood-ratio process `L` with `∫_F L n dP₀ = P₁(F)`, weaker than the hypothesis
  of `sprt_error_bounds`, since it allows `L = 0` (it needs only `P₁ ≪ P₀`), but it still excludes a
  null density that vanishes where the other does not. `density_error_bounds` covers that case, so
  it is proved directly.
- **SPRT error bounds for densities that may vanish separately: partial.** The nearest results are the
  two PaperLib theorems above, which need `P₁ ≪ P₀`. Searched `joint densit(y|ies)`,
  `sprtRejectSet|sprtAcceptSet`, `dominating measure`, and `likelihood ratio`; log
  `~/data/experiment-lib/logs/upstream-search/2026-12-25-wald-1945-density.txt`. LMLExplore's
  `isTestSupermartingale_rnDeriv_trim` (`EValues/TestSupermartingale/LikelihoodRatio.lean`) needs no
  absolute continuity, but it gives a supermartingale under the null only, so it does not yield
  (3.12) and (3.13) or Wald's convention for the ratio.
- **Product of densities: present.** TauCeti's `TauCeti.pi_withDensity`, used by
  `iid_hasJointDensities`.
- **Termination (3.11), Stein's tail and all moments: present.**
  `measure_logSprtStoppingTime_lt_top_eq_one`, `exists_block_tail_logSprtStoppingTime`,
  `lintegral_logSprtStoppingTime_lt_top`, `integrable_untopA_logSprtStoppingTime_pow`
  (`LikelihoodRatioTest.lean`). The exponential moment (`exists_lintegral_exit_exp_ne_top`) is
  not stated there but follows from the geometric block tail: partial.
- **Wald's identity (4.4): present.** `integral_stoppedValue_partialSumProcess_of_iIndepFun`
  (`WaldIdentity.lean`).
- **Fundamental identity (3.32)/(4.35): partial.**
  `integral_stoppedValue_waldExpProcess_of_iIndepFun` (`WaldExponential.lean`) needs
  `θ · S_{τ∧n}` bounded above a.s.; ours (`lintegral_exp_walk_stopped`) needs only `φ(t) ≥ 1`
  and termination, and is stated for the exit time of an interval, where the overshoot is not
  bounded.
- **Lower bound, the Theorem (4.80): present** in Kullback–Leibler form,
  `binaryKLDiv_le_toReal_lintegral_mul_integral_llr` and `div_toReal_klDiv_le_toReal_lintegral`
  (`InformationBound.lean`, the Wald–Hoeffding bound), for i.i.d. observations with
  `0 < P₁(D) < 1`. (4.81) is the same theorem with the roles swapped. Our
  `IsLogLRProcess.integral_stopped_le` (dependent observations) is not there: partial.
- **Overshoot and renewal theory: partial.** `LordenOvershoot.lean` (Lorden's bound for one-sided
  first passage) and `Probability/Renewal/WaldOvershoot/` cover overshoot of one-sided walks, not
  Wald's ξ, ξ' of (4.9)–(4.14). Our bounded-increment `asn_bounds` is not there.
- **Overshoot-bracketed error bounds, close to (3.40)–(3.44): partial.**
  `wald_sprt_overshoot_bounds` (`LikelihoodRatioTest.lean:412`) brackets the error probabilities
  when the stopped likelihood ratio overshoots the thresholds by at most factors `γ_A`, `γ_B`,
  which plays the role of Wald's `η`, `δ` for the errors under `H₀` and `H₁`. It does not treat
  `E e^{hZ_n}` for a general `h`, so it does not give the OC bounds (3.42)–(3.44) under an
  arbitrary true distribution.
- **Wald's second identity: present, not needed here.** `WaldMoment.lean`
  (`integral_stoppedValue_partialSumProcess_sq`) proves `E S_τ² = σ² E τ`. Wald (1945) does not
  state it; it would support variance bounds on `n`.
- **OC bounds (3.42)–(3.44), ASN identity (4.6), truncation (4.63)–(4.66), monotonicity in the
  thresholds: absent.** `operating characteristic` has two PaperLib hits, both ROC curves
  (`Statistics/Classification/RocAuc.lean`, `BinormalRoc.lean`); the hits for the truncation
  pattern in `Statistics/Sequential/` are truncated stopping times `τ ∧ N`, not a truncated
  SPRT; and the one `SPRT|sequential probability ratio` file, `LikelihoodRatioTest.lean`,
  states none of these.
- **Jensen for `exp` (Lemma 1): present.** `ConvexOn.map_integral_le` (Mathlib,
  `Analysis/Convex/Integral.lean`); `exp_integral_le_integral_exp` is a one-line application.
- **Product measure and independence of coordinates: present.** `Measure.infinitePi`,
  `iIndepFun_infinitePi`, `infinitePi_map_eval` (Mathlib). The π-system extension used for
  `isLogLRProcess_walk`: `ext_of_generate_finite`, `generateFrom_piiUnionInter_measurableSet`
  (Mathlib).
- **Normal mgf: present.** `mgf_id_gaussianReal` (Mathlib).
- **Likelihood ratio of a mixture (6.1): partial.** LMLExplore's
  `MeasureTheory.Measure.rnDeriv_trim_bind_ae_eq`
  (`MeasureTheory/Measure/Decomposition/RNDerivTrim.lean`) says the Radon–Nikodym derivative of a trimmed mixture is a.e. the mixture of
  the derivatives. `IsLogLRProcess.mixture` is the set-integral form for given versions `L θ`, on
  the log scale; it is proved directly by Tonelli's theorem, which is shorter than converting
  between the two forms.
- **Measurability of `θ ↦ (κ θ)^{⊗ℕ}`: present.** TauCeti's `measurable_infinitePi_const`
  (`MeasureTheory/Measure/ProductKernel.lean`), used here; PaperLib's `Kernel.infinitePi`
  (`Probability/Exchangeability/ProductKernel.lean`) is the same kernel with a much larger import.
- **Binomial `δ`, `η`, `ξ`, `ξ'`: absent.** Terms `conditional overshoot` and `excess over`; the
  hits for the second are unrelated. Log for this and the two items above:
  `~/data/experiment-lib/logs/upstream-search/2026-12-25-wald-1945-mixture.txt`.
- Statlib and LMLExplore (reference copies of their Wald files in `~/data/experiment-lib/`) were
  read for ideas; no code was copied.

## Lean coverage

`Paper.lean` tags every numbered block. Verdicts:

- **As stated:** (3.1)–(3.21), §3.2 (dependent observations), (3.26)–(3.34), (3.49)–(3.57),
  (4.1)–(4.7), (4.15)–(4.16), (4.39), (4.53)–(4.55), (4.63)–(4.66), (4.71)–(4.74), Lemmas 1–2, the
  Theorem, (5.6)–(5.10), (5.12)–(5.13), (5.17)–(5.18), (6.1)–(6.5) and (6.15).
- **Partial:** (3.35)–(3.44) (the algebra to (3.42) and the outer halves of the brackets; the inner
  halves through `δ`, `η`, and (3.44), missing), (3.36)–(3.37) (cited from Wald (1944); the outer
  halves only, from the SPRT-level identity), (4.9)–(4.14) (bounded increments in place of `ξ`,
  `ξ'`), (4.35) (real `t` only; the paper states complex `t` with `|φ(t)| ≥ 1`) and (5.34)–(5.37)
  (the root only).
- **Specialization:** (5.1)–(5.5) (the rule (5.2)–(5.5); the binomial probability (5.1) is not
  stated).
- **Not formalized**, with reasons in `Paper.lean`: (1.1) and §2 (definitions), (3.22)–(3.25),
  (3.45)–(3.48) (Python), (3.58)–(3.77) (Python), (4.8), (4.17)–(4.34) (Python), (4.36)–(4.52),
  (4.56)–(4.62), (4.67)–(4.70), Tables 1–3 (Table 1 in Python, Tables 2–3 spot-checked), (5.11),
  (5.14)–(5.16), (5.19)–(5.33), (6.6)–(6.14) and (6.16)–(6.26).

Possible follow-ups: a corollary linking (5.6)–(5.10) to the walk through `binomial_sprt`, the
conditional-overshoot argument for the inner halves of (3.40)–(3.41) and for (4.11)–(4.12) with
`ξ`, `ξ'`, and the complex form of (4.35). The PaperLib bridge and deduplication (JRN-712) is
described under "Upstream search".

## Statement grades

```yaml
- alias: "eq_3_8_10_density"
  label: "Equations (3.1)–(3.10)"
  grade: "matched"
  back_translation: |
    Given [0,inf]-valued ratios r_1, r_2, ... and thresholds B and A, the event D1 (accept H1) is
    that for some n ≥ 1 the ratio r_n is not strictly between B and A, r_m is strictly between them
    for every m with 1 ≤ m and m below n, and r_n ≥ A. (D0, accept H0, is the same with r_n ≤ B; r_m
    = p1m/p0m, with 0/0 read as 1.)
- alias: "eq_3_1_10"
  label: "Equations (3.1)–(3.10)"
  grade: "matched"
  back_translation: |
    Definition only. F_n is the sigma-algebra generated by the first n observations X_0..X_{n-1} (F_0 trivial).
    Given observations X_n and a real process L with L_k F_n-measurable whenever k ≤ n,
    and reals a, b, the rule continues after n observations iff a < L_k < b for all k ≤ n.
    Its stopping time is N = inf{n ≥ 0 : L_n not in (a,b)}, or infinity.
- alias: "eq_3_1_10_iid"
  label: "Equations (3.1)–(3.10)"
  grade: "regularity"
  back_translation: |
    P, Q probability measures; X_n measurable and independent under P and independent under Q;
    z : alpha → R measurable; for every n, law_Q(X_n) = exp(z) . law_P(X_n) (density).
    Then for every n and A in F_n, Q(A) = integral_A exp(sum_{k<n} z(X_k)) dP.
- alias: "eq_3_11"
  label: "Equation (3.11)"
  grade: "regularity"
  back_translation: |
    P is a probability measure and X_0, X_1, ... are measurable, independent, and identically distributed under P, valued in a measurable space alpha.
    Z_n = sum_{k<n} z(X_k), with z : alpha → R measurable. a, b real; N = inf{n ≥ 0 : Z_n not in (a,b)} (infinity if none).
    Assume P(z(X_0) != 0) > 0.
    Then P(N = infinity) = 0.
- alias: "eq_3_11_moments"
  label: "Equation (3.11)"
  grade: "side result"
  back_translation: |
    P is a probability measure and X_0, X_1, ... are measurable, independent, and identically distributed under P, valued in a measurable space alpha.
    Z_n = sum_{k<n} z(X_k), with z : alpha → R measurable. a, b real; N = inf{n ≥ 0 : Z_n not in (a,b)} (infinity if none).
    Assume P(z(X_0) != 0) > 0.
    Then for every natural k, E_P[N^k] (integral of the extended-valued N^k) is finite.
- alias: "eq_3_11_exp"
  label: "Equation (3.11)"
  grade: "side result"
  back_translation: |
    P is a probability measure and X_0, X_1, ... are measurable, independent, and identically distributed under P, valued in a measurable space alpha.
    Z_n = sum_{k<n} z(X_k), with z : alpha → R measurable. a, b real; N = inf{n ≥ 0 : Z_n not in (a,b)} (infinity if none).
    Assume P(z(X_0) != 0) > 0.
    Then there is theta > 0 with E_P[exp(theta * N')] finite, where N' = N if N < inf and 0 if N = inf.
- alias: "eq_3_11_paperlib"
  label: "Equation (3.11)"
  grade: "regularity"
  back_translation: |
    P a probability measure; Z_0, Z_1, ... real, measurable, independent, identically distributed;
    P(Z_0 = 0) < 1; a < b; S_n = sum_{k<n} Z_k; tau = inf{n ≥ 0 : S_n not in (a,b)}.
    Then P(tau < infinity) = 1.
- alias: "eq_3_11_counterexample"
  label: "Equation (3.11)"
  grade: "side result"
  back_translation: |
    0 < p < 1, a < 0 < b. Observations are i.i.d. Bernoulli(p) on {true,false} (product measure),
    and z(x) = log(p/p) on success, log((1-p)/(1-p)) on failure (so z = 0). N = inf{n : sum_{k<n} z(x_k) not in (a,b)}.
    Then P(N = infinity) = 1.
- alias: "eq_3_12_density"
  label: "Equation (3.12)"
  grade: "regularity"
  back_translation: |
    Setting: under P0, P1 the first n observations have joint densities p0n (finite) and p1n (values
    in [0,inf]) with respect to some measure nu_n, for every n; no independence, and either density
    may be zero. r_m = p1m/p0m at the observed x_1..x_m, with r_m = 1 if both are zero and r_m = inf
    if only p0m is. For real thresholds 0 ≤ B and A, the test looks at m = 1, 2, ... and stops at
    the first m with r_m ≤ B or r_m ≥ A; D1 is the event that it stops with r_m ≥ A, D0 that it
    stops with r_m ≤ B. Then A P0(D1) ≤ P1(D1).
- alias: "eq_3_12"
  label: "Equation (3.12)"
  grade: "side result"
  back_translation: |
    F_n is the sigma-algebra generated by the first n observations X_0..X_{n-1} (F_0 trivial).
    P, Q arbitrary measures; X_n measurable. L is a log-likelihood-ratio process of Q against P: for every n and every A in F_n, Q(A) = integral over A of exp(L_n) dP.
    L is a real process with L_k F_n-measurable whenever k ≤ n (so L_0 is a constant), a,b real; N = inf{n ≥ 0 : L_n not in (a,b)}; D1 = {N < inf, L_N ≥ b}, D0 = {N < inf, L_N ≤ a}.
    Then exp(b) * P(D1) ≤ Q(D1).
- alias: "eq_3_13_density"
  label: "Equation (3.13)"
  grade: "regularity"
  back_translation: |
    Setting: under P0, P1 the first n observations have joint densities p0n (finite) and p1n (values
    in [0,inf]) with respect to some measure nu_n, for every n; no independence, and either density
    may be zero. r_m = p1m/p0m at the observed x_1..x_m, with r_m = 1 if both are zero and r_m = inf
    if only p0m is. For real thresholds 0 ≤ B and A, the test looks at m = 1, 2, ... and stops at
    the first m with r_m ≤ B or r_m ≥ A; D1 is the event that it stops with r_m ≥ A, D0 that it
    stops with r_m ≤ B. Then P1(D0) ≤ B P0(D0).
- alias: "eq_3_13"
  label: "Equation (3.13)"
  grade: "side result"
  back_translation: |
    F_n is the sigma-algebra generated by the first n observations X_0..X_{n-1} (F_0 trivial).
    P, Q arbitrary measures; X_n measurable. L is a log-likelihood-ratio process of Q against P: for every n and every A in F_n, Q(A) = integral over A of exp(L_n) dP.
    L is a real process with L_k F_n-measurable whenever k ≤ n (so L_0 is a constant), a,b real; N = inf{n ≥ 0 : L_n not in (a,b)}; D1 = {N < inf, L_N ≥ b}, D0 = {N < inf, L_N ≤ a}.
    Then Q(D0) ≤ exp(a) * P(D0).
- alias: "eq_3_14_21_density"
  label: "Equations (3.14)–(3.21)"
  grade: "regularity"
  back_translation: |
    Setting: under P0, P1 the first n observations have joint densities p0n (finite) and p1n (values
    in [0,inf]) with respect to some measure nu_n, for every n; no independence, and either density
    may be zero. r_m = p1m/p0m at the observed x_1..x_m, with r_m = 1 if both are zero and r_m = inf
    if only p0m is. For real thresholds 0 ≤ B and A, the test looks at m = 1, 2, ... and stops at
    the first m with r_m ≤ B or r_m ≥ A; D1 is the event that it stops with r_m ≥ A, D0 that it
    stops with r_m ≤ B. If P0, P1 are probabilities and A exceeds B, then with alpha = P0(D1) and
    beta = P1(D0): A alpha ≤ 1 - beta and beta ≤ B (1 - alpha). Termination is not assumed.
- alias: "eq_3_15_density"
  label: "Equations (3.14)–(3.21)"
  grade: "regularity"
  back_translation: |
    For any [0,inf]-valued measurable ratios r_1, r_2, ..., thresholds with A above B, and a
    probability mu under which the test that stops at the first m ≥ 1 with r_m ≤ B or r_m ≥ A stops
    almost surely: mu(D1) + mu(D0) = 1, with D1, D0 the events of stopping with r_m ≥ A, r_m ≤ B.
- alias: "eq_3_14_21"
  label: "Equations (3.14)–(3.21)"
  grade: "side result"
  back_translation: |
    F_n is the sigma-algebra generated by the first n observations X_0..X_{n-1} (F_0 trivial).
    P, Q probability measures; X_n measurable. L is a log-likelihood-ratio process of Q against P: for every n and every A in F_n, Q(A) = integral over A of exp(L_n) dP.
    L is a real process with L_k F_n-measurable whenever k ≤ n (so L_0 is a constant), a,b real; N = inf{n ≥ 0 : L_n not in (a,b)}; D1 = {N < inf, L_N ≥ b}, D0 = {N < inf, L_N ≤ a}. Assume a < b, P(N=inf) = 0, and Q(N=inf) = 0.
    Let alpha' = P(D1), beta' = Q(D0).
    Then exp(b) * alpha' ≤ 1 - beta' and beta' ≤ exp(a) * (1 - alpha').
- alias: "eq_3_15"
  label: "Equations (3.14)–(3.21)"
  grade: "side result"
  back_translation: |
    F_n is the sigma-algebra generated by the first n observations X_0..X_{n-1} (F_0 trivial).
    mu a probability measure; X_n measurable. L is a real process with L_k F_n-measurable whenever k ≤ n (so L_0 is a constant), a,b real; N = inf{n ≥ 0 : L_n not in (a,b)}; D1 = {N < inf, L_N ≥ b}, D0 = {N < inf, L_N ≤ a}. Assume a < b and mu(N=inf) = 0.
    Then mu(D0) + mu(D1) = 1.
- alias: "eq_3_12_paperlib"
  label: "Equations (3.14)–(3.21)"
  grade: "side result"
  back_translation: |
    P0, P1 probability measures; F_n a filtration; L_n adapted, L_n ≥ 0 P0-a.e.,
    and integral_F L_n dP0 = P1(F) for all F in F_n (L is a likelihood ratio, not its log). Reals A \lt B, B > 0.
    tau = inf{n ≥ 0 : L_n not in (A,B)}; Rej = {tau<inf, L_tau ≥ B}; Acc = {tau<inf, L_tau ≤ A}.
    Then P0(Rej) ≤ (1 - P1(Acc))/B ≤ 1/B.
- alias: "eq_3_13_paperlib"
  label: "Equations (3.14)–(3.21)"
  grade: "side result"
  back_translation: |
    P0, P1 probability measures; F_n a filtration; L_n adapted, L_n ≥ 0 P0-a.e.,
    integral_F L_n dP0 = P1(F) for all F in F_n. Reals 0 ≤ A < B.
    tau = inf{n : L_n not in (A,B)}; Rej = {tau<inf, L_tau ≥ B}; Acc = {tau<inf, L_tau ≤ A}.
    Then P1(Acc) ≤ A * (1 - P0(Rej)) ≤ A.
- alias: "sec_3_2_density"
  label: "Section 3.2, dependent observations"
  grade: "regularity"
  back_translation: |
    Setting: under P0, P1 the first n observations have joint densities p0n (finite) and p1n (values
    in [0,inf]) with respect to some measure nu_n, for every n; no independence, and either density
    may be zero. r_m = p1m/p0m at the observed x_1..x_m, with r_m = 1 if both are zero and r_m = inf
    if only p0m is. For real thresholds 0 ≤ B and A, the test looks at m = 1, 2, ... and stops at
    the first m with r_m ≤ B or r_m ≥ A; D1 is the event that it stops with r_m ≥ A, D0 that it
    stops with r_m ≤ B. If P0, P1 are probabilities and A exceeds B, then A P0(D1) ≤ 1 - P1(D0) and
    P1(D0) ≤ B (1 - P0(D1)). Termination is not assumed.
- alias: "sec_3_2_dependent"
  label: "Section 3.2, dependent observations"
  grade: "side result"
  back_translation: |
    F_n is the sigma-algebra generated by the first n observations X_0..X_{n-1} (F_0 trivial).
    P, Q probability measures; X_n measurable, with no independence assumed. L is a log-likelihood-ratio process of Q against P: for every n and every A in F_n, Q(A) = integral over A of exp(L_n) dP.
    L is a real process with L_k F_n-measurable whenever k ≤ n (so L_0 is a constant); a < b real; N = inf{n ≥ 0 : L_n not in (a,b)}; D1 = {N < inf, L_N ≥ b}, D0 = {N < inf, L_N ≤ a}.
    Let alpha' = P(D1), beta' = Q(D0).
    Then exp(b) * alpha' ≤ 1 - beta' and beta' ≤ exp(a) * (1 - alpha'). N may be infinite with positive probability.
- alias: "sec_3_2_change_of_measure"
  label: "Section 3.2, dependent observations"
  grade: "side result"
  back_translation: |
    F_n is the sigma-algebra generated by the first n observations X_0..X_{n-1} (F_0 trivial).
    P, Q arbitrary measures; X_n measurable. L is a log-likelihood-ratio process of Q against P: for every n and every A in F_n, Q(A) = integral over A of exp(L_n) dP.
    A stopping rule is a decreasing family of events C_n in F_n ('still running after n observations'); N = first n (possibly 0) with omega not in C_n, or infinity. It is non-randomized.
    R_n in F_n are decision events; D1 = {N < inf and omega in R_N} (accept H1).
    Then Q(D1) = integral over D1 of exp(L_N) dP.
- alias: "eq_3_26_30_density"
  label: "Equations (3.26)–(3.30)"
  grade: "regularity"
  back_translation: |
    Setting: under P0, P1 the first n observations have joint densities p0n (finite) and p1n (values
    in [0,inf]) with respect to some measure nu_n, for every n; no independence, and either density
    may be zero. r_m = p1m/p0m at the observed x_1..x_m, with r_m = 1 if both are zero and r_m = inf
    if only p0m is. For real thresholds 0 ≤ B and A, the test looks at m = 1, 2, ... and stops at
    the first m with r_m ≤ B or r_m ≥ A; D1 is the event that it stops with r_m ≥ A, D0 that it
    stops with r_m ≤ B. Let alpha, beta be positive with sum below 1, A = (1-beta)/alpha, B =
    beta/(1-alpha), alpha' = P0(D1), beta' = P1(D0). Then alpha'/(1-beta') ≤ alpha/(1-beta),
    beta'/(1-alpha') ≤ beta/(1-alpha), alpha' ≤ alpha/(1-beta), beta' ≤ beta/(1-alpha), and alpha' +
    beta' ≤ alpha + beta.
- alias: "eq_3_26_30"
  label: "Equations (3.26)–(3.30)"
  grade: "side result"
  back_translation: |
    F_n is the sigma-algebra generated by the first n observations X_0..X_{n-1} (F_0 trivial).
    P, Q probability measures; X_n measurable. L is a log-likelihood-ratio process of Q against P: for every n and every A in F_n, Q(A) = integral over A of exp(L_n) dP.
    L is a real process with L_k F_n-measurable whenever k ≤ n (so L_0 is a constant). Reals alpha, beta > 0 with alpha + beta < 1;
    a = log(beta/(1-alpha)), b = log((1-beta)/alpha); N = inf{n ≥ 0 : L_n not in (a,b)}.
    Let alpha' = P(N < inf, L_N ≥ b) and beta' = Q(N < inf, L_N ≤ a).
    Then alpha'/(1-beta') ≤ alpha/(1-beta), beta'/(1-alpha') ≤ beta/(1-alpha), alpha' ≤ alpha/(1-beta),
    beta' ≤ beta/(1-alpha), and alpha' + beta' ≤ alpha + beta.
- alias: "eq_3_26_30_algebra"
  label: "Equations (3.26)–(3.30)"
  grade: "side result"
  back_translation: |
    Pure real algebra. alpha, beta > 0 with alpha + beta < 1; alpha', beta' ≥ 0;
    (1-beta)/alpha * alpha' ≤ 1 - beta' and beta' ≤ beta/(1-alpha) * (1 - alpha').
    Then alpha' ≤ alpha/(1-beta), beta' ≤ beta/(1-alpha), and alpha' + beta' ≤ alpha + beta.
- alias: "eq_3_26_30_thresholds"
  label: "Equations (3.26)–(3.30)"
  grade: "side result"
  back_translation: |
    alpha, beta > 0 with alpha + beta < 1.
    Then log(beta/(1-alpha)) < 0 < log((1-beta)/alpha).
- alias: "eq_3_26_30_mono"
  label: "Equations (3.26)–(3.30)"
  grade: "side result"
  back_translation: |
    Z_n = sum_{k<n} z(X_k), with z : alpha → R measurable. Reals a' ≤ a and b ≤ b'. For every omega (no probability),
    N_(a,b)(omega) ≤ N_(a',b')(omega), where N_(c,d) = inf{n : Z_n not in (c,d)}.
- alias: "eq_3_31_34"
  label: "Equations (3.31)–(3.34)"
  grade: "regularity"
  back_translation: |
    P is a probability measure and X_0, X_1, ... are measurable, independent, and identically distributed under P, valued in a measurable space alpha.
    Z_n = sum_{k<n} z(X_k), with z : alpha → R measurable. a < b; N = inf{n ≥ 0 : Z_n not in (a,b)} (infinity if none). Assume P(N = inf) = 0.
    t real with E_P[exp(t z(X_0))] = 1. Let F = exp(t Z_N), D0 = {N<inf, Z_N ≤ a}, D1 = {N<inf, Z_N ≥ b}.
    Then (i) integral_D0 F dP + integral_D1 F dP = 1; (ii) if t ≥ 0, integral_D0 F dP ≤ exp(ta) P(D0)
    and exp(tb) P(D1) ≤ integral_D1 F dP.
- alias: "eq_3_32"
  label: "Equations (3.31)–(3.34)"
  grade: "regularity"
  back_translation: |
    P is a probability measure and X_0, X_1, ... are measurable, independent, and identically distributed under P, valued in a measurable space alpha.
    Z_n = sum_{k<n} z(X_k), with z : alpha → R measurable. a, b real; N = inf{n ≥ 0 : Z_n not in (a,b)} (infinity if none). Assume P(N = inf) = 0.
    t real, phi ≥ 1 with E_P[exp(t z(X_0))] = phi (finite).
    Then E_P[ exp(t Z_N) / phi^N ] = 1.
    At phi = 1 this is E[exp(t Z_N)] = 1.
- alias: "eq_3_35_44"
  label: "Equations (3.35)–(3.44)"
  grade: "weaker"
  back_translation: |
    Pure real algebra. Reals gamma, e0, e1, l0, u0, l1, u1 with (1-gamma) e0 + gamma e1 = 1,
    l0 ≤ e0 ≤ u0 < 1 < l1 ≤ e1 ≤ u1.
    Then (1-u0)/(u1-u0) ≤ gamma ≤ (1-l0)/(l1-l0).
- alias: "eq_3_36_37"
  label: "Equations (3.36)–(3.37)"
  grade: "weaker"
  back_translation: |
    P is a probability measure and X_0, X_1, ... are measurable, independent, and identically distributed under P, valued in a measurable space alpha.
    Z_n = sum_{k<n} z(X_k), with z : alpha → R measurable. a < b; N = inf{n ≥ 0 : Z_n not in (a,b)} (infinity if none). Assume P(N = inf) = 0.
    t real with E_P[exp(t z(X_0))] = 1. Let F = exp(t Z_N), D0 = {N<inf, Z_N ≤ a}, D1 = {N<inf, Z_N ≥ b}.
    Then (i) integral_D0 F dP + integral_D1 F dP = 1; (ii) if t ≥ 0, integral_D0 F dP ≤ exp(ta) P(D0)
    and exp(tb) P(D1) ≤ integral_D1 F dP.
- alias: "eq_3_49_50"
  label: "Equations (3.49)–(3.52)"
  grade: "regularity"
  back_translation: |
    0 \lt p \lt 1 and 0 \lt p0 \lt p1 \lt 1. x is Bernoulli(p) on {true, false}; z(true) = log(p1/p0), z(false) = log((1-p1)/(1-p0)). h > 0 real.
    Let delta be the least upper bound of rho * E(e^{hz} | e^{hz} ≥ 1/rho) over those rho in (0,1) whose conditioning event has positive probability,
    and eta the greatest lower bound of zeta * E(e^{hz} | e^{hz} ≤ 1/zeta) over those zeta > 1 whose conditioning event has positive probability.
    Then both exist, delta = (p1/p0)^h, and eta = ((1-p1)/(1-p0))^h.
- alias: "eq_3_51_52"
  label: "Equations (3.49)–(3.52)"
  grade: "regularity"
  back_translation: |
    0 < p < 1 and 0 < p0 < p1 < 1. x is Bernoulli(p) on {true, false}; z(true) = log(p1/p0), z(false) = log((1-p1)/(1-p0)). h < 0 real.
    Let delta be the least upper bound of rho * E(e^{hz} | e^{hz} ≥ 1/rho) over those rho in (0,1) whose conditioning event has positive probability,
    and eta the greatest lower bound of zeta * E(e^{hz} | e^{hz} ≤ 1/zeta) over those zeta > 1 whose conditioning event has positive probability.
    Then both exist, delta = ((1-p1)/(1-p0))^h, and eta = (p1/p0)^h.
- alias: "eq_3_49_52_sign"
  label: "Equations (3.49)–(3.52)"
  grade: "side result"
  back_translation: |
    0 < p0 < p1 < 1, x in {true,false}; z(true) = log(p1/p0), z(false) = log((1-p1)/(1-p0)).
    Then z(x) > 0 iff x = true.
- alias: "eq_3_56"
  label: "Equations (3.53)–(3.57)"
  grade: "matched"
  back_translation: |
    theta, theta0, theta1 real; v > 0 (variance); t real; z(x) = ((theta1-theta0) x - (theta1^2 - theta0^2)/2)/v.
    Then integral exp(t z(x)) dN(theta,v)(x)
      = exp( t ((theta1-theta0) theta - (theta1^2-theta0^2)/2)/v + t^2 (theta1-theta0)^2/(2v) ).
- alias: "eq_3_57"
  label: "Equations (3.53)–(3.57)"
  grade: "matched"
  back_translation: |
    theta, theta0 != theta1 real; v > 0; z(x) = ((theta1-theta0) x - (theta1^2-theta0^2)/2)/v;
    h = (theta1 + theta0 - 2 theta)/(theta1 - theta0).
    Then integral exp(h z(x)) dN(theta,v)(x) = 1.
- alias: "eq_4_4"
  label: "Equations (4.1)–(4.5)"
  grade: "regularity"
  back_translation: |
    F_n is the sigma-algebra generated by the first n observations X_0..X_{n-1} (F_0 trivial).
    P is a probability measure and X_0, X_1, ... are measurable, independent, and identically distributed under P, valued in a measurable space alpha.
    z : alpha → R measurable with z(X_0) P-integrable; A stopping rule is a decreasing family of events C_n in F_n ('still running after n observations'); N = first n (possibly 0) with omega not in C_n, or infinity. It is non-randomized.
    Assume E_P[N] < inf.
    Then E_P[ sum_{k<N} z(X_k) ] = E_P[N] * E_P[z(X_0)].
- alias: "eq_4_4_paperlib"
  label: "Equations (4.1)–(4.5)"
  grade: "regularity"
  back_translation: |
    P probability; X_k real, measurable, independent, identically distributed, X_0 integrable;
    tau an N-or-infinity stopping time of the filtration generated by X (F_n from X_0..X_{n-1}) with E[tau] < inf.
    Then E[ S_tau ] = E[X_0] * E[tau], S_n = sum_{k<n} X_k.
- alias: "eq_4_3_counterexample"
  label: "Equations (4.1)–(4.5)"
  grade: "side result"
  back_translation: |
    One deterministic path (sample space a single point): z_0 = 1/2, z_1 = 10, then 0; a = -1, b = 1.
    The exit time of the partial sums from (-1,1) equals 2, and
    2*(1 + |-1|) = 4 < |Z_1 - Z_2| = 10.
- alias: "eq_4_6_7"
  label: "Equations (4.6)–(4.7)"
  grade: "regularity"
  back_translation: |
    P is a probability measure and X_0, X_1, ... are measurable, independent, and identically distributed under P, valued in a measurable space alpha.
    z measurable with z(X_0) integrable; a < b; N = inf{n ≥ 0 : Z_n not in (a,b)} (infinity if none). Assume E_P[N] < inf.
    D0 = {N<inf, Z_N ≤ a}, D1 = {N<inf, Z_N ≥ b}.
    Then E N * E z(X_0) = integral_D0 Z_N dP + integral_D1 Z_N dP, integral_D0 Z_N dP ≤ a P(D0),
    and b P(D1) ≤ integral_D1 Z_N dP.
- alias: "eq_4_9_14"
  label: "Equations (4.9)–(4.14)"
  grade: "weaker"
  back_translation: |
    P is a probability measure and X_0, X_1, ... are measurable, independent, and identically distributed under P, valued in a measurable space alpha.
    z measurable, z(X_0) integrable, -M0 ≤ z(x) ≤ M1 for every x in alpha; a < 0 < b; N = inf{n ≥ 0 : Z_n not in (a,b)} (infinity if none).
    E_P[N] < inf; D0 = {N<inf, Z_N ≤ a}, D1 = {N<inf, Z_N ≥ b}.
    Then (a - M0) P(D0) + b P(D1) ≤ E N * E z(X_0) ≤ a P(D0) + (b + M1) P(D1).
- alias: "eq_4_11"
  label: "Equations (4.9)–(4.14)"
  grade: "weaker"
  back_translation: |
    Z_n = sum_{k<n} z(X_k), with z : alpha → R measurable. z(x) ≤ M for all x; a < 0 < b; omega with N(omega) < inf.
    Then Z_N(omega) < b + M.
- alias: "eq_4_15_16"
  label: "Equations (4.15)–(4.16)"
  grade: "regularity"
  back_translation: |
    0 < p < 1 and 0 < p0 < p1 < 1. x is Bernoulli(p) on {true, false}; z(true) = log(p1/p0), z(false) = log((1-p1)/(1-p0)).
    Over the r ≥ 0 for which P(z ≥ r) > 0, the largest value of E(z - r | z ≥ r) is attained and equals log(p1/p0).
    Over the r ≥ 0 for which P(z + r ≤ 0) > 0, the smallest value of E(z + r | z + r ≤ 0) is attained and equals log((1-p1)/(1-p0)).
- alias: "eq_4_15_16_sign"
  label: "Equations (4.15)–(4.16)"
  grade: "side result"
  back_translation: |
    0 < p0 < p1 < 1, x in {true,false}; z(true) = log(p1/p0), z(false) = log((1-p1)/(1-p0)).
    Then z(x) > 0 iff x = true.
- alias: "eq_4_35"
  label: "Equation (4.35)"
  grade: "weaker"
  back_translation: |
    P is a probability measure and X_0, X_1, ... are measurable, independent, and identically distributed under P, valued in a measurable space alpha.
    Z_n = sum_{k<n} z(X_k), with z : alpha → R measurable. a, b real; N = inf{n ≥ 0 : Z_n not in (a,b)} (infinity if none). Assume P(N = inf) = 0.
    t real, phi ≥ 1 with E_P[exp(t z(X_0))] = phi (finite).
    Then E_P[ exp(t Z_N) / phi^N ] = 1.
- alias: "eq_4_39"
  label: "Equation (4.39)"
  grade: "matched"
  back_translation: |
    mu real, v > 0. For Y ~ N(mu, v): E[exp(h Y)] = 1 with h = -2 mu / v.
- alias: "eq_4_55"
  label: "Equations (4.53)–(4.55)"
  grade: "matched"
  back_translation: |
    Z_n = sum_{k<n} z(X_k), with z : alpha → R measurable. mu any measure; a, b any reals; n0 natural.
    Then mu{Z_n0 not in (a,b)} ≤ mu{N ≤ n0}, N = inf{n : Z_n not in (a,b)}.
- alias: "eq_4_55_pointwise"
  label: "Equations (4.53)–(4.55)"
  grade: "side result"
  back_translation: |
    Z_n = sum_{k<n} z(X_k), with z : alpha → R measurable. a, b real; n0 natural; omega with Z_n0(omega) not in (a,b).
    Then N(omega) ≤ n0.
- alias: "eq_4_63"
  label: "Equations (4.63)–(4.66)"
  grade: "matched"
  back_translation: |
    F_n is the sigma-algebra generated by the first n observations X_0..X_{n-1} (F_0 trivial).
    L is a real process with L_k F_n-measurable whenever k ≤ n (so L_0 is a constant), a,b real; N = inf{n ≥ 0 : L_n not in (a,b)}; D1 = {N \lt inf, L_N ≥ b}, D0 = {N \lt inf, L_N ≤ a}. a \lt b; n0 natural. The truncated test at n0 rejects on T1 = (D1 and N ≤ n0) or (N > n0 and L_n0 > 0),
    and accepts H0 on T0 = (D0 and N ≤ n0) or (N > n0 and L_n0 ≤ 0).
    Then, as sets, T1 is contained in D1 ∪ {N = inf} ∪ ( {N > n0, 0 < L_n0 < b} ∩ D0 ).
- alias: "eq_4_63_measure"
  label: "Equations (4.63)–(4.66)"
  grade: "regularity"
  back_translation: |
    F_n is the sigma-algebra generated by the first n observations X_0..X_{n-1} (F_0 trivial).
    L is a real process with L_k F_n-measurable whenever k ≤ n (so L_0 is a constant); a < b real; N = inf{n ≥ 0 : L_n not in (a,b)}; D1 = {N < inf, L_N ≥ b}, D0 = {N < inf, L_N ≤ a}. n0 natural.
    mu is any measure with mu(N = inf) = 0. The test truncated at n0 rejects on T1 = (D1 and N ≤ n0) or (N > n0 and L_n0 > 0).
    Then mu(T1) ≤ mu(D1) + mu({N > n0, 0 < L_n0 < b} and D0).
- alias: "eq_4_64"
  label: "Equations (4.63)–(4.66)"
  grade: "matched"
  back_translation: |
    F_n is the sigma-algebra generated by the first n observations X_0..X_{n-1} (F_0 trivial).
    L is a real process with L_k F_n-measurable whenever k ≤ n (so L_0 is a constant), a,b real; N = inf{n ≥ 0 : L_n not in (a,b)}; D1 = {N \lt inf, L_N ≥ b}, D0 = {N \lt inf, L_N ≤ a}. n0 natural; mu any measure. The truncated test at n0 rejects on T1 = (D1 and N ≤ n0) or (N > n0 and L_n0 > 0),
    and accepts H0 on T0 = (D0 and N ≤ n0) or (N > n0 and L_n0 ≤ 0).
    Then mu(T1) ≤ mu(D1) + mu{0 < L_n0 < b}.
- alias: "eq_4_65"
  label: "Equations (4.63)–(4.66)"
  grade: "matched"
  back_translation: |
    F_n is the sigma-algebra generated by the first n observations X_0..X_{n-1} (F_0 trivial).
    L is a real process with L_k F_n-measurable whenever k ≤ n (so L_0 is a constant), a,b real; N = inf{n ≥ 0 : L_n not in (a,b)}; D1 = {N \lt inf, L_N ≥ b}, D0 = {N \lt inf, L_N ≤ a}. a \lt b; n0 natural. The truncated test at n0 rejects on T1 = (D1 and N ≤ n0) or (N > n0 and L_n0 > 0),
    and accepts H0 on T0 = (D0 and N ≤ n0) or (N > n0 and L_n0 ≤ 0).
    Then, as sets, T0 is contained in D0 ∪ {N = inf} ∪ ( {N > n0, a < L_n0 ≤ 0} ∩ D1 ).
- alias: "eq_4_65_measure"
  label: "Equations (4.63)–(4.66)"
  grade: "regularity"
  back_translation: |
    F_n is the sigma-algebra generated by the first n observations X_0..X_{n-1} (F_0 trivial).
    L is a real process with L_k F_n-measurable whenever k ≤ n (so L_0 is a constant); a < b real; N = inf{n ≥ 0 : L_n not in (a,b)}; D1 = {N < inf, L_N ≥ b}, D0 = {N < inf, L_N ≤ a}. n0 natural.
    mu is any measure with mu(N = inf) = 0. The test truncated at n0 accepts H0 on T0 = (D0 and N ≤ n0) or (N > n0 and L_n0 ≤ 0).
    Then mu(T0) ≤ mu(D0) + mu({N > n0, a < L_n0 ≤ 0} and D1).
- alias: "eq_4_66"
  label: "Equations (4.63)–(4.66)"
  grade: "matched"
  back_translation: |
    F_n is the sigma-algebra generated by the first n observations X_0..X_{n-1} (F_0 trivial).
    L is a real process with L_k F_n-measurable whenever k ≤ n (so L_0 is a constant), a,b real; N = inf{n ≥ 0 : L_n not in (a,b)}; D1 = {N \lt inf, L_N ≥ b}, D0 = {N \lt inf, L_N ≤ a}. n0 natural; mu any measure. The truncated test at n0 rejects on T1 = (D1 and N ≤ n0) or (N > n0 and L_n0 > 0),
    and accepts H0 on T0 = (D0 and N ≤ n0) or (N > n0 and L_n0 ≤ 0).
    Then mu(T0) ≤ mu(D0) + mu{a < L_n0 ≤ 0}.
- alias: "eq_4_71_74"
  label: "Equations (4.71)–(4.74)"
  grade: "regularity"
  back_translation: |
    F_n is the sigma-algebra generated by the first n observations X_0..X_{n-1} (F_0 trivial).
    P, Q arbitrary measures; X_n measurable. L is a log-likelihood-ratio process of Q against P: for every n and every A in F_n, Q(A) = integral over A of exp(L_n) dP.
    A stopping rule is a decreasing family of events C_n in F_n ('still running after n observations'); N = first n (possibly 0) with omega not in C_n, or infinity. It is non-randomized.
    R_n in F_n are decision events; D1 = {N < inf and omega in R_N} (accept H1).
    Then Q(D1) = integral over D1 of exp(L_N) dP.
- alias: "lemma_1"
  label: "Lemma 1"
  grade: "regularity"
  back_translation: |
    P a probability measure, u real with u and exp(u) both integrable.
    Then exp(E u) ≤ E[exp u].
- alias: "lemma_1_set"
  label: "Lemma 1"
  grade: "side result"
  back_translation: |
    P a finite measure, D measurable, Y measurable and integrable on D, integral_D exp(Y) dP finite.
    Then integral_D Y dP ≤ P(D) * log( integral_D exp(Y) dP / P(D) ).
- alias: "lemma_2"
  label: "Lemma 2"
  grade: "regularity"
  back_translation: |
    F_n is the sigma-algebra generated by the first n observations X_0..X_{n-1} (F_0 trivial).
    P is a probability measure and X_0, X_1, ... are measurable, independent, and identically distributed under P, valued in a measurable space alpha.
    z : alpha → R measurable with z(X_0) P-integrable; A stopping rule is a decreasing family of events C_n in F_n ('still running after n observations'); N = first n (possibly 0) with omega not in C_n, or infinity. It is non-randomized.
    Assume E_P[N] < inf.
    Then E_P[ sum_{k<N} z(X_k) ] = E_P[N] * E_P[z(X_0)].
- alias: "theorem_4_80"
  label: "Theorem"
  grade: "regularity"
  back_translation: |
    F_n is the sigma-algebra generated by the first n observations X_0..X_{n-1} (F_0 trivial).
    P, Q probability measures; X_n measurable, independent and identically distributed under P;
    z measurable, z(X_0) P-integrable; Z_n = sum_{k<n} z(X_k) is a log-likelihood-ratio process of Q against P: for every n and every A in F_n, Q(A) = integral over A of exp(Z_n) dP.
    A stopping rule is a decreasing family of events C_n in F_n ('still running after n observations'); N = first n (possibly 0) with omega not in C_n, or infinity. It is non-randomized.
    R_n in F_n are decision events; D1 = {N < inf and omega in R_N} (accept H1), D0 = {N < inf and omega not in R_N}.
    Assume E_P[N] < inf. Let alpha = P(D1), beta = Q(D0).
    Assume also E_P z(X_0) < 0.
    Then ( (1-alpha) log(beta/(1-alpha)) + alpha log((1-beta)/alpha) ) / E_P z(X_0) ≤ E_P[N].
- alias: "theorem_4_82"
  label: "Theorem"
  grade: "regularity"
  back_translation: |
    F_n is the sigma-algebra generated by the first n observations X_0..X_{n-1} (F_0 trivial).
    P, Q probability measures; X_n measurable, independent and identically distributed under P;
    z measurable, z(X_0) P-integrable; Z_n = sum_{k<n} z(X_k) is a log-likelihood-ratio process of Q against P: for every n and every A in F_n, Q(A) = integral over A of exp(Z_n) dP.
    A stopping rule is a decreasing family of events C_n in F_n ('still running after n observations'); N = first n (possibly 0) with omega not in C_n, or infinity. It is non-randomized.
    R_n in F_n are decision events; D1 = {N < inf and omega in R_N} (accept H1), D0 = {N < inf and omega not in R_N}.
    Assume E_P[N] < inf. Let alpha = P(D1), beta = Q(D0).
    Then E_P[N] * E_P z(X_0) ≤ (1-alpha) log(beta/(1-alpha)) + alpha log((1-beta)/alpha).
- alias: "theorem_4_80_paperlib"
  label: "Theorem"
  grade: "regularity"
  back_translation: |
    mu0, mu1 probability laws on a space, mu0 ≪ mu1, log(dmu0/dmu1) mu0-integrable; P0, P1 probability measures;
    X_k measurable, independent under P0 each with law mu0, and independent under P1 each with law mu1;
    tau a stopping time (values N or infinity) of the filtration of X with E_P0[tau] < inf; D any event in F_tau with 0 < P1(D) < 1.
    With kl(p,q) = p log(p/q) + (1-p) log((1-p)/(1-q)):
      kl(P0(D), P1(D)) ≤ E_P0[tau] * integral log(dmu0/dmu1) dmu0.
- alias: "theorem_4_81"
  label: "Theorem"
  grade: "regularity"
  back_translation: |
    F_n is the sigma-algebra generated by the first n observations X_0..X_{n-1} (F_0 trivial).
    P, Q probability measures; X_n measurable, independent and identically distributed under Q;
    z measurable, z(X_0) Q-integrable; for all n and A in F_n: P(A) = integral_A exp(-Z_n) dQ.
    A stopping rule is a decreasing family of events C_n in F_n ('still running after n observations'); N = first n (possibly 0) with omega not in C_n, or infinity. It is non-randomized.
    R_n in F_n are decision events; D1 = {N < inf and omega in R_N} (accept H1), D0 = {N < inf and omega not in R_N}.
    Assume E_Q[N] < inf. Let alpha = P(D1), beta = Q(D0).
    Then beta log(beta/(1-alpha)) + (1-beta) log((1-beta)/alpha) ≤ E_Q[N] * E_Q z(X_0).
- alias: "theorem_core"
  label: "Theorem"
  grade: "side result"
  back_translation: |
    F_n is the sigma-algebra generated by the first n observations X_0..X_{n-1} (F_0 trivial).
    P, Q finite measures; X_n measurable; each L_n measurable. L is a log-likelihood-ratio process of Q against P: for every n and every A in F_n, Q(A) = integral over A of exp(L_n) dP.
    A stopping rule is a decreasing family of events C_n in F_n ('still running after n observations'); N = first n (possibly 0) with omega not in C_n, or infinity. It is non-randomized.
    R_n in F_n are decision events; D1 = {N < inf and omega in R_N} (accept H1), D0 = {N < inf and omega not in R_N}.
    Assume P(N = inf) = 0 and L_N P-integrable.
    Then E_P[L_N] ≤ P(D0) log(Q(D0)/P(D0)) + P(D1) log(Q(D1)/P(D1)).
- alias: "eq_5_1_5"
  label: "Equations (5.1)–(5.5)"
  grade: "side result"
  back_translation: |
    mu0, mu1 probability laws on alpha, z measurable with mu1 = exp(z) . mu0. On sequences alpha^N take the product laws P0, P1
    and coordinates x_k. Then Z_n = sum_{k<n} z(x_k) satisfies P1(A) = integral_A exp(Z_n) dP0 for all A determined by x_0..x_{n-1}.
- alias: "eq_5_2_5"
  label: "Equations (5.1)–(5.5)"
  grade: "regularity"
  back_translation: |
    p0, p1 in (0,1); alpha, beta > 0 with alpha + beta < 1. x_0, x_1, ... are i.i.d. Bernoulli(p_i) on {true, false} under P_i (product measures).
    d_m is the number of k < m with x_k = true; Z_m = sum_{k<m} z(x_k) with z(true) = log(p1/p0), z(false) = log((1-p1)/(1-p0)).
    R_m = p1^{d_m} (1-p1)^{m-d_m} / (p0^{d_m} (1-p0)^{m-d_m}).
    Then P1(A) = integral_A exp(Z_m) dP0 for every m and every A determined by x_0..x_{m-1}; and for every m ≥ 0 and every sequence:
    exp(Z_m) = R_m; the SPRT with b = log((1-beta)/alpha), a = log(beta/(1-alpha)) has Z_m ≥ b iff R_m ≥ (1-beta)/alpha,
    Z_m ≤ a iff R_m ≤ beta/(1-alpha), and a < Z_m < b iff beta/(1-alpha) < R_m < (1-beta)/alpha.
- alias: "eq_5_6_10_reject"
  label: "Equations (5.6)–(5.10)"
  grade: "matched"
  back_translation: |
    Reals g1, g2, c, d, m with g1 + g2 > 0.
    Then c ≤ d g1 - (m-d) g2  iff  c/(g1+g2) + m g2/(g1+g2) ≤ d.
- alias: "eq_5_6_10_accept"
  label: "Equations (5.6)–(5.10)"
  grade: "matched"
  back_translation: |
    Reals g1, g2, c, d, m with g1 + g2 > 0.
    Then d g1 - (m-d) g2 ≤ c  iff  d ≤ c/(g1+g2) + m g2/(g1+g2).
- alias: "eq_5_12_13"
  label: "Equations (5.12)–(5.13)"
  grade: "matched"
  back_translation: |
    Reals delta != eta. With p = (1-eta)/(delta-eta):  p delta + (1-p) eta = 1.
- alias: "eq_5_12_13_iff"
  label: "Equations (5.12)–(5.13)"
  grade: "matched"
  back_translation: |
    0 < p0 < p1 < 1, h != 0 real, p any real.
    Then p (p1/p0)^h + (1-p) ((1-p1)/(1-p0))^h = 1 iff p = (1 - ((1-p1)/(1-p0))^h) / ((p1/p0)^h - ((1-p1)/(1-p0))^h).
- alias: "eq_5_17"
  label: "Equations (5.17)–(5.18)"
  grade: "matched"
  back_translation: |
    p1, p2 in (0,1); p = (1-p1) p2 / (p1 (1-p2) + (1-p1) p2).
    Then p < 1/2 iff p2 < p1.
- alias: "eq_5_17_half"
  label: "Equations (5.17)–(5.18)"
  grade: "matched"
  back_translation: |
    p1, p2 in (0,1); p = (1-p1) p2 / (p1 (1-p2) + (1-p1) p2).
    Then p = 1/2 iff p1 = p2.
- alias: "eq_5_37"
  label: "Equations (5.34)–(5.37)"
  grade: "weaker"
  back_translation: |
    theta, theta0 != theta1 real; v > 0; z(x) = ((theta1-theta0) x - (theta1^2-theta0^2)/2)/v;
    h = (theta1 + theta0 - 2 theta)/(theta1 - theta0).
    Then integral exp(h z(x)) dN(theta,v)(x) = 1.
- alias: "eq_6_1_5_density"
  label: "Equations (6.1)–(6.5)"
  grade: "regularity"
  back_translation: |
    Let nu be sigma-finite, w a probability on the parameters, f(x, theta) jointly measurable with
    f(., theta) the density of P_theta for each theta; under the mixture Q, theta is drawn from w
    and x_1, x_2, ... are i.i.d. P_theta given theta. Let f0 be the finite density of P0. Test with
    r_m = [int f(x_1,theta)...f(x_m,theta) dw]/[f0(x_1)...f0(x_m)] (1 if both are zero, inf if only
    the denominator is), stopping at the first m ≥ 1 with r_m ≤ B or r_m ≥ A, where A exceeds B ≥ 0;
    D0, D1 are the events of stopping with r_m ≤ B, r_m ≥ A. Then int P_theta(D0) dw = Q(D0), A
    P0(D1) ≤ 1 - Q(D0), and Q(D0) ≤ B (1 - P0(D1)).
- alias: "eq_6_1_density"
  label: "Equations (6.1)–(6.5)"
  grade: "regularity"
  back_translation: |
    Let nu be sigma-finite, w a probability on the parameters, f(x, theta) jointly measurable with
    f(., theta) the density of P_theta for each theta; under the mixture Q, theta is drawn from w
    and x_1, x_2, ... are i.i.d. P_theta given theta. Then for every n, (x_1, ..., x_n) has under Q
    the density int f(x_1,theta)...f(x_n,theta) dw(theta) with respect to nu^n.
- alias: "eq_6_1_5"
  label: "Equations (6.1)–(6.5)"
  grade: "side result"
  back_translation: |
    Theta, alpha measurable spaces; mu0 a probability law on alpha (one observation under H0); w a probability measure on Theta;
    kappa a Markov kernel from Theta to alpha; z(theta, x) real, jointly measurable, with kappa(theta) = exp(z(theta, .)) . mu0 for every theta.
    P0 is the product law of i.i.d. mu0 observations x_0, x_1, ...; P_theta that of i.i.d. kappa(theta) observations; Q(A) = integral of P_theta(A) dw(theta).
    L_n = log( integral of prod_{k<n} exp(z(theta, x_k)) dw(theta) ).
    a < b real; N = inf{n ≥ 0 : L_n not in (a,b)}; D1 = {N < inf, L_N ≥ b}, D0 = {N < inf, L_N ≤ a}.
    Then integral of P_theta(D0) dw(theta) = Q(D0), exp(b) * P0(D1) ≤ 1 - Q(D0), and Q(D0) ≤ exp(a) * (1 - P0(D1)).
    N may be infinite with positive probability.
- alias: "eq_6_1"
  label: "Equations (6.1)–(6.5)"
  grade: "side result"
  back_translation: |
    Theta, alpha measurable spaces; mu0 a probability law on alpha (one observation under H0); w a probability measure on Theta;
    kappa a Markov kernel from Theta to alpha; z(theta, x) real, jointly measurable, with kappa(theta) = exp(z(theta, .)) . mu0 for every theta.
    P0 is the product law of i.i.d. mu0 observations x_0, x_1, ...; P_theta that of i.i.d. kappa(theta) observations; Q(A) = integral of P_theta(A) dw(theta).
    L_n = log( integral of prod_{k<n} exp(z(theta, x_k)) dw(theta) ).
    Then for every n and every A determined by x_0..x_{n-1}, Q(A) = integral over A of exp(L_n) dP0.
- alias: "eq_6_15"
  label: "Equation (6.15)"
  grade: "matched"
  back_translation: |
    Reals n, d, S, Q (arbitrary).
    ( exp(-(Q - 2dS + n d^2)/2) + exp(-(Q + 2dS + n d^2)/2) ) / (2 exp(-Q/2)) = exp(-n d^2/2) cosh(dS).
- alias: "eq_6_12_k1"
  label: "Equation (6.15)"
  grade: "side result"
  back_translation: |
    Reals n, S, S', d != 0.
    exp(-n d^2/2) cosh(dS) < exp(-n d^2/2) cosh(dS')  iff  |S| < |S'|.
```

## Proof sketches

```yaml
- label: "Equations (3.1)–(3.10)"
  sketch: |
    Definitions plus the product formula for the likelihood ratio. `sprt` is the exit rule of a
    log-likelihood-ratio process `L` from `(a, b)` with `a = log B < 0 < b = log A`
    (`levelExitRule`), and `IsLogLRProcess` says `dP₁ = e^{L n} dP₀` on every event decided by
    the first `n` observations. For independent observations with `law₁(Xₙ) = e^z · law₀(Xₙ)`,
    `isLogLRProcess_walk` shows the walk `∑ z(X k)` is such a process. Both measures `P₁` and
    `e^{walk n} · P₀` are compared on the π-system of finite intersections of events
    `{X j ∈ B_j}, j < n`; there the integrand `e^{walk n} = ∏ g(X k)` factors by independence
    (`lintegral_prod_comp_eq`) and each factor integrates to `P₁(X k ∈ B_k)` or to 1, and
    `ext_of_generate_finite` extends equality to the whole past σ-algebra. `iid_isLogLRProcess`
    specializes this to the product law `iidModel`.
- label: "Equation (3.11)"
  sketch: |
    Termination with probability one, from `P(z ≠ 0) > 0` (the hypothesis the note records as
    implicit). The Lean exit time `exitRule` is identified with PaperLib's `logSprtStoppingTime`
    of the partial-sum process (`exitRule_stopTime_eq_logSprtStoppingTime`), and
    `measure_exit_eq_top` is PaperLib's `measure_logSprtStoppingTime_lt_top_eq_one` (Stein's
    block argument) transported along that identification; the degenerate case `b ≤ a` stops at
    time 0. The same route gives every moment of `N` (`lintegral_exit_pow_ne_top`, from
    `integrable_untopA_logSprtStoppingTime_pow`) and, from the geometric tail
    `P(N > n) ≤ Cρⁿ`, an exponential moment (`exists_lintegral_exit_exp_ne_top`, bounding
    `e^{θN}` by `1 + ∑ e^{θ(n+1)} 1{N > n}`). `bernoulli_sprt_eq_never_stops` is the
    counterexample: with `p₀ = p₁` the walk is identically 0, stays in `(a, b)`, and
    `P(N = ∞) = 1`, so the hypothesis `f₀ ≠ f₁` is needed.
- label: "Equation (3.12)"
  sketch: |
    Wald's own argument, for densities that may vanish (`density_accept_one_le`). The event that the
    test stops at `n` with a ratio of at least `A` is decided by the first `n` observations
    (`acceptAt_eq_preimage`), and on it `p₁ₙ ≥ A p₀ₙ` (`mul_le_of_le_ratioFun`, also when a density is
    zero). Integrating over the event and summing over the disjoint values of `n` gives the bound.
    `sprt_accept_one_le` is the case of a real log-likelihood ratio, proved as follows.
    Change of measure at the stopping time. `IsLogLRProcess.measure_stoppedEvent` writes
    `Q(D) = ∫⁻_D e^{L_N} dP` for a decision event `D` by splitting `D` over `{N = n}` (a disjoint
    countable union of past-measurable sets) and applying the process hypothesis on each piece.
    On "accept `H₁`" we have `L_N ≥ b`, so `setLIntegral_mono'` gives `e^b · P(D) ≤ Q(D)`
    (`IsLogLRProcess.ofReal_exp_mul_le_measure`, `sprt_accept_one_le`). The paper's version is
    the same one-line bound.
- label: "Equation (3.13)"
  sketch: |
    As for (3.12), with `p₁ₙ ≤ B p₀ₙ` where the ratio is at most `B` (`le_mul_of_ratioFun_le`; the
    ratio is `∞` where only `p₀ₙ` vanishes, so that case cannot occur): `density_accept_zero_le`.
    For a real log-likelihood ratio:
    The mirror of (3.12). Writing `Q(D) = ∫⁻_D e^{L_N} dP` with
    `IsLogLRProcess.measure_stoppedEvent`, the bound `L_N ≤ a` on "accept `H₀`" gives
    `Q(D) ≤ e^a · P(D)` (`IsLogLRProcess.measure_le_ofReal_exp_mul`, `sprt_accept_zero_le`).
- label: "Equations (3.14)–(3.21)"
  sketch: |
    `density_error_bounds` combines (3.12) and (3.13) with the fact that the two decisions are
    disjoint, so `P₁(accept H₁) ≤ 1 − β'` and `P₀(accept H₀) ≤ 1 − α'`. For (3.15), a path on which
    neither decision is reached stays inside `(B, A)` for ever, which has probability zero when the
    test terminates (`measureReal_densityAccept_add_eq_one`). The rest of this sketch is the version
    with a real log-likelihood ratio.
    The error bounds `A α' ≤ 1 − β'` and `β' ≤ B(1 − α')` for the actual error probabilities.
    Lean does not redo the change-of-measure argument; `sprt_error_bounds'` feeds the
    likelihood ratio `e^L`, thresholds `e^a < e^b` and the hypothesis `∫_F e^{L n} dP = Q(F)`
    (`IsLogLRProcess.setIntegral_exp_eq`) to PaperLib's `wald_sprt_reject_bounds` and
    `wald_sprt_accept_bounds`, after identifying the decision events with PaperLib's
    `sprtRejectSet` and `sprtAcceptSet` (`stoppedEvent_acceptOne_eq_sprtRejectSet`,
    `stoppedEvent_acceptZero_eq_sprtAcceptSet`). Termination, which Wald assumes, is therefore
    not needed (`sprt_error_bounds` keeps it as an unused hypothesis). (3.15), that the two
    decisions have total probability one, is `measureReal_acceptZero_add_acceptOne`: the events
    "accept `H₀`" and "accept `H₁`" partition `{N < ∞}`, whose complement is null. The two PaperLib
    theorems are tagged here as well (`eq_3_12_paperlib`, `eq_3_13_paperlib`); their thresholds
    `A < B` are Wald's `B < A`.
- label: "Section 3.2, dependent observations"
  sketch: |
    `density_error_bounds` assumes only joint densities for each `n`, so it covers dependent
    observations as it stands. For a real log-likelihood ratio:
    The bounds (3.18), (3.19) for any log-likelihood-ratio process: `sprt_error_bounds'` passes the
    likelihood ratio `e^L` and the property `∫_F e^{L n} dP = Q(F)`
    (`IsLogLRProcess.setIntegral_exp_eq`) to PaperLib's `wald_sprt_reject_bounds` and
    `wald_sprt_accept_bounds`, neither of which uses independence or termination. The step behind
    them is the change of measure `Q(D) = ∫⁻_D e^{L_N} dP` (`IsLogLRProcess.measure_stoppedEvent`),
    proved by splitting the decision event over the values `N = n`. Wald assumes termination to
    write `P₁(accept H₁) = 1 − β`; `P₁(accept H₁) ≤ 1 − β` is enough. His claim that termination
    holds for dependent observations "under very general conditions" has no precise statement and is
    not formalized. The mixture of (6.1)–(6.5) is a witness with dependent observations.
- label: "Equations (3.26)–(3.30)"
  sketch: |
    `density_errors_le_of_wald_thresholds` applies the algebra below to `density_error_bounds`. The
    version with a real log-likelihood ratio:
    `sprt_errors_le_of_wald_thresholds` runs the SPRT at `a = log(β/(1−α))`, `b = log((1−β)/α)`.
    `wald_thresholds_log` gives `a < 0 < b` from `α + β < 1`, and `sprt_error_bounds'` with
    `Real.exp_log` gives `(1−β)/α · α' ≤ 1 − β'` and `β' ≤ β/(1−α) · (1 − α')` for the test's own
    error probabilities. Dividing by `1 − β'` and `1 − α'` gives (3.26), (3.27) (`div_le_of_le_mul₀`;
    `β'`, `α' ≤ 1` since they are probabilities). `errors_le_of_wald_thresholds` clears denominators
    and closes `α' ≤ α/(1−β)`, `β' ≤ β/(1−α)` and `α' + β' ≤ α + β` by `nlinarith`.
    `exitRule_stopTime_mono` shows that widening `(a, b)` can only delay stopping: if the wider test
    stops at some index, the walk is then outside the wider interval, or was earlier, so the
    narrower test has already stopped.
- label: "Equations (3.31)–(3.34)"
  sketch: |
    The fundamental identity at the stopping time and its split over the two decisions. The
    stopped product `∏_{k<n} g(X k)` with `g = e^{tz}/φ` has mean one at `min(N, K)` by induction
    on `K` (`lintegral_prod_stopMin`, one-step recursion with
    `lintegral_mul_comp_eq`). Since `φ ≥ 1`, on `{N > K}` the product is at most
    `max(e^{ta}, e^{tb})`, and `P(N > K) → 0` by termination, so `lintegral_prod_stopped` passes to
    the limit and `lintegral_exp_walk_stopped` gives `E[e^{tS_N}/φ^N] = 1`. For `φ(t) = 1`,
    `oc_identity` splits this over the two decisions (using `stoppedEvent_acceptZero` and
    `lintegral_union`) and, for `t ≥ 0`, bounds the two pieces by `e^{ta} P(accept H₀)` and
    `e^{tb} P(accept H₁)` since `Z_N ≤ a` or `Z_N ≥ b` there. This is Wald's route; the Lean
    proof avoids his characteristic-function machinery.
- label: "Equations (3.35)–(3.44)"
  sketch: |
    Partial. `oc_bounds_of_identity` is the algebra from the brackets to (3.42): given
    `(1−γ)e₀ + γe₁ = 1`, `l₀ ≤ e₀ ≤ u₀ < 1 < l₁ ≤ e₁ ≤ u₁`, it derives `γ(e₁ − e₀) = 1 − e₀`,
    shows `0 ≤ γ ≤ 1` by contradiction with `e₁ − e₀ > 0`, and closes the two bounds on `γ` by
    `nlinarith`. The brackets themselves are hypotheses; only their outer halves are proved
    (see `oc_identity`); the inner halves, through `δ`, `η` (`deltaValues`, `etaValues`), and the
    `h < 0` case are not proved, so (3.42) is not proved for the SPRT itself.
- label: "Equations (3.36)–(3.37)"
  sketch: |
    Partial: the outer halves `E* ≤ B^h` and `E** ≥ A^h` for `h ≥ 0`. `oc_identity` first uses
    the fundamental identity at the stopping time, then splits the integral over the two
    decision events, and finally compares `e^{h Z_N}` with `e^{ha}` on "accept `H₀`" and with
    `e^{hb}` on "accept `H₁`" by `setLIntegral_mono'`. The inner halves through `η` and `δ`
    ((3.38)–(3.39)) are not proved.
- label: "Equations (3.49)–(3.52)"
  sketch: |
    `deltaValues` and `etaValues` are the sets of `ρE(e^{hz} | e^{hz} ≥ 1/ρ)`, `0 < ρ < 1`, and
    `ζE(e^{hz} | e^{hz} ≤ 1/ζ)`, `ζ > 1`, from (3.38)–(3.39). By `bernoulliLLR_pos_iff` and
    `bernoulliLLR_false_neg`, for `h > 0` the ratio `u = e^{hz}` exceeds 1 only on a success. So the
    event `e^{hz} ≥ 1/ρ` is either empty or the single outcome "success", the conditional
    expectation is `u` (`integral_cond_singleton`), and the values are `ρu` with `1/u ≤ ρ < 1`. Their
    least upper bound is `u = (p₁/p₀)^h`, approached as `ρ → 1` (`isLUB_deltaValues`). The mirror
    argument with `ζ → 1` gives `η` (`isGLB_etaValues`). For `h < 0` the two outcomes change
    places, so the values do too.
- label: "Equations (3.53)–(3.57)"
  sketch: |
    The normal mgf and its root. `integral_exp_normalLLR` rewrites `e^{t z(x)}` as a constant
    times `e^{s x}` with `s = t(θ₁−θ₀)/v`, pulls the constant out, and applies Mathlib's
    `mgf_id_gaussianReal`; `field_simp; ring` collects the exponent into (3.56).
    `integral_exp_normalLLR_root` then substitutes `t = (θ₁+θ₀−2θ)/(θ₁−θ₀)` and the exponent
    reduces to 0, giving (3.57) (and (5.37)).
- label: "Equations (4.1)–(4.5)"
  sketch: |
    Wald's identity `E Z_N = E N · E z`, corrected. The paper's proof of (4.3) bounds
    `|Z_N − Z_n| < 2(log A + |log B|)` when `n > N`, but the stopped walk can overshoot by an
    unbounded amount: `overshoot_counterexample` takes `log A = 1`, `log B = −1`, increments
    `1/2, 10, 0, …`, so the test stops at `n = 2` while at `N = 1` the difference is
    `10 > 4`. The Lean proof `integral_stoppedSum` does not truncate; it feeds PaperLib's
    optional-stopping argument `integral_stoppedValue_partialSumProcess_of_indep` (a uniform
    conditional `L¹` bound on the increments, `E N < ∞`) through the prefix filtration of the
    observations (`wald_hyps`), then identifies the stopped value with the stopped sum off
    `{N = ∞}`. The note's repair, dominating the partial sums by `∑ₖ 1{n > k}|zₖ|` whose mean
    is `E N · E|z|`, avoids the failed bound.
- label: "Equations (4.6)–(4.7)"
  sketch: |
    The exact part of the ASN formula. `asn_identity` takes Wald's identity
    (`integral_stoppedSum`, using `E N < ∞` and the stopped sum's integrability), splits
    `∫ Z_N` over "accept `H₀`" and "accept `H₁`" (these cover `{N < ∞}`, which has full
    measure), and then bounds the two pieces by `a · P(accept H₀)` and `b · P(accept H₁)`
    through `setIntegral_mono_on`, using `Z_N ≤ a` and `Z_N ≥ b` at the stopping time. Wald's
    approximation replaces the inequalities by equalities; Lean keeps them.
- label: "Equations (4.9)–(4.14)"
  sketch: |
    Partial: bounded increments in place of the overshoot constants `ξ`, `ξ'`. For `−M₀ ≤ z ≤ M₁`
    and `a < 0 < b`, `walk_stopIndex_lt_add` shows `Z_N < b + M₁` (the last step started below
    `b`, hence the stopped walk is below `b` plus one increment) and `sub_lt_walk_stopIndex`
    shows `Z_N > a − M₀`. `asn_bounds` combines these with the exact identity of
    `asn_identity` using `setIntegral_mono_on` on each decision event. The general conditional
    overshoot form (4.11)–(4.12) is not formalized.
- label: "Equations (4.15)–(4.16)"
  sketch: |
    `xiValues` and `xiPrimeValues` are the sets of `E(z − r | z ≥ r)` and `E(z + r | z + r ≤ 0)`,
    `r ≥ 0`, from (4.9)–(4.10). For `p₀ < p₁`, `z > 0` on a success and `z < 0` on a failure, so
    `z ≥ r` is either empty or the outcome "success", where the conditional expectation is
    `log(p₁/p₀) − r` (`integral_cond_singleton`). This is largest at `r = 0`. In the same way
    `z + r ≤ 0` leaves only "failure", with value `log(q₁/q₀) + r`, smallest at `r = 0`
    (`bernoulli_xi_eq`).
- label: "Equation (4.35)"
  sketch: |
    Partial: real `t` with `φ(t) ≥ 1` only; the paper states complex `t` with `|φ(t)| ≥ 1`.
    `lintegral_exp_walk_stopped` runs the product-martingale argument of (3.31)–(3.34): the
    stopped product of `g = e^{tz}/φ` has expectation one at `min(N, K)`
    (`lintegral_prod_stopMin`), the remainder `E[M_K; N > K]` is bounded by
    `max(e^{ta}, e^{tb}) · P(N > K) → 0` because `φ ≥ 1` and `N < ∞` a.s., and
    `lintegral_prod_stopped` passes to the limit.
- label: "Equation (4.39)"
  sketch: |
    The normal root. `normal_mgf_root` rewrites `E e^{hz}` for `z ~ N(μ, v)` with Mathlib's
    `mgf_id_gaussianReal`, so the exponent is `μh + vh²/2`, which vanishes at `h = −2μ/v`
    (`field_simp; ring`), and `Real.exp_zero` closes the goal.
- label: "Equations (4.53)–(4.55)"
  sketch: |
    A set inclusion. If `Z_{n₀} ∉ (a, b)` then the walk has already left the interval by time
    `n₀`, so `N ≤ n₀`: this is `stopTime_le_of_walk_not_mem` (from `levelExitRule_stopTime_le`).
    `measure_walk_not_mem_le` applies `measure_mono` to that inclusion.
- label: "Equations (4.63)–(4.66)"
  sketch: |
    Set inclusions for the truncated test. The truncated test rejects `H₀` if the SPRT accepted
    `H₁` by `n₀`, or is still running at `n₀` with `L n₀ > 0`; a running SPRT has
    `L n₀ < b` (`levelExitRule_mem_of_mem_cont`), so it lands in `{0 < L n₀ < b}`
    (`truncatedRejectOne_subset`). Off `{N = ∞}`, a test that is running at `n₀` and rejects
    must later accept `H₀` or already have accepted `H₁`, giving (4.63)
    (`truncatedRejectOne_subset_of_terminates`, via `stoppedEvent_acceptZero`). The inequalities
    between probabilities follow by `measure_mono` and `measure_union_le`; for (4.63) and (4.65) the
    event `{N = ∞}` is null by termination (`measure_truncatedRejectOne_le_of_terminates`,
    `measure_truncatedAcceptZero_le_of_terminates`). (4.65) and (4.66) are the mirrors for
    acceptance.
- label: "Equations (4.71)–(4.74)"
  sketch: |
    Change of measure on the acceptance regions, `Q(D) = ∫⁻_D e^{L_N} dP` for `D` a decision
    event (`IsLogLRProcess.measure_stoppedEvent`). The proof decomposes `D` as a disjoint
    countable union over `{N = n} ∩ R n`, applies the log-likelihood-ratio property on each
    piece (these are past-measurable), and sums with `lintegral_iUnion`. With `Q ≪ P` on each
    past this is exact, which is the hypothesis the note records.
- label: "Lemma 1"
  sketch: |
    Jensen's inequality, `e^{E u} ≤ E e^u`. `exp_integral_le_integral_exp` applies Mathlib's
    `ConvexOn.map_integral_le` to `convexOn_exp`. The paper's Taylor-remainder argument has the
    wrong range for the intermediate point when `u' < 0` (nit); Lean avoids it entirely.
    `setIntegral_le_mul_log_div` gives the form used in (4.84)–(4.87),
    `∫_D Y ≤ P(D) log(∫_D e^Y / P(D))`, from the pointwise bound `Y ≤ log c − 1 + e^Y / c` with
    `c = ∫_D e^Y / P(D)` (`Real.add_one_le_exp`) integrated over `D`.
- label: "Lemma 2"
  sketch: |
    Wald's identity again: `E[∑_{k<N} z(X k)] = E N · E z`. `integral_stoppedSum` applies
    PaperLib's `integral_stoppedValue_partialSumProcess_of_indep` to the prefix filtration of
    the observations (`wald_hyps`), then replaces the stopped value by the stopped sum off
    `{N = ∞}`. It holds for any stopping rule with `E N < ∞`, so it covers the bounded
    sequential tests of the paper's statement; the paper omits the proof.
- label: "Theorem"
  sketch: |
    The lower bound (4.80) on the expected sample size, proved directly without Wald's
    truncation (4.88). By Wald's identity (`integral_stoppedSum`), `E₀ N · E₀ z = E₀ L_N`.
    `IsLogLRProcess.integral_stopped_le` splits `E₀ L_N` over the two decision events and bounds
    each by `P₀(D) log(Q(D)/P₀(D))` using `setIntegral_le_mul_log_div` and
    `IsLogLRProcess.measure_stoppedEvent`. Finally `Q(accept H₁ side) ≤ 1 − β` and
    monotonicity of `p log(q/p)` in `q` (`mul_log_div_le_mul_log_div`) give the form with `α`,
    `β` (`integral_stoppedWalk_le`); `div_le_expected_stopTime` divides by `E₀ z < 0`, and
    `le_integral_stoppedWalk` (4.81) is the same bound for `−z` under `H₁`. The PaperLib form
    `theorem_4_80_paperlib` is the Wald–Hoeffding statement multiplied out.
- label: "Equations (5.1)–(5.5)"
  sketch: |
    The binomial SPRT for lot inspection is an instance of (3.8)–(3.10). `iid_isLogLRProcess` with
    the Bernoulli laws (`bernoulli_withDensity`) says `Z_m = ∑ z(x_k)` is the log-likelihood ratio.
    `exp_walk_bernoulliLLR` writes `e^{Z_m}` as a product over the `m` units, `p₁/p₀` for each of the
    `d_m` defectives and `q₁/q₀` for each of the others (`Finset.prod_ite`), which is (5.2).
    `binomial_sprt` then takes logarithms of the thresholds to get (5.3)–(5.5). The binomial
    probability (5.1) is not stated.
- label: "Equations (5.6)–(5.10)"
  sketch: |
    Algebra. With `g₁ = log(p₁/p₀) > 0` and `g₂ = log(q₀/q₁) > 0`, the condition
    `c ≤ d g₁ − (m − d) g₂` is equivalent to `c/(g₁+g₂) + m g₂/(g₁+g₂) ≤ d` after multiplying by
    `g₁ + g₂ > 0` (`binomial_reject_iff`, `div_le_iff₀`, `linarith`), and
    `binomial_accept_iff` is the mirror inequality.
- label: "Equations (5.12)–(5.13)"
  sketch: |
    Algebra. Write `δ = (p₁/p₀)^h`, `η = (q₁/q₀)^h`. For `h ≠ 0` and `p₀ < p₁` they differ, because
    `z` differs between a success and a failure, and (5.12) is linear in `p` with slope `δ − η`, so it
    holds exactly when `p = (1−η)/(δ−η)` (`binomial_root_iff`). `binomial_oc_param` is the direction
    used to plot the curve, for any `δ ≠ η`. The approximation (5.11) is not formalized.
- label: "Equations (5.17)–(5.18)"
  sketch: |
    Algebra for the double dichotomy. The discordant-pair probability
    `p = (1−p₁)p₂ / (p₁(1−p₂) + (1−p₁)p₂)` has a positive denominator, so `p < 1/2` is
    equivalent to `p₂ < p₁` (`doubleDichotomy_lt_half_iff`) and `p = 1/2` to `p₁ = p₂`
    (`doubleDichotomy_eq_half_iff`), both after clearing the denominator and applying `nlinarith`
    or `linarith`.
- label: "Equations (5.34)–(5.37)"
  sketch: |
    Partial: only the root (5.37) is proved. `integral_exp_normalLLR_root` evaluates the normal
    mgf `integral_exp_normalLLR` at `h = (θ₁+θ₀−2θ)/(θ₁−θ₀)` and shows the exponent is zero by
    `field_simp; ring`. The OC and ASN approximations (5.34)–(5.36) neglect the excess and are not
    formalized.
- label: "Equations (6.1)–(6.5)"
  sketch: |
    Under `P_θ` the first `n` observations have density `∏ f(x_i, θ)` (`iid_hasJointDensities`, from
    TauCeti's `pi_withDensity`), and Tonelli's theorem gives the mixture the density (6.1)
    (`mixture_hasJointDensities`). `mixture_density_sprt` is then `density_error_bounds`, with (6.5)
    as below. The version with a real log-likelihood ratio:
    The mixture `Q(A) = ∫ P_θ(A) dw(θ)` of i.i.d. laws has likelihood ratio
    `∫ ∏ₖ e^{z θ (xₖ)} dw(θ)` against `P₀`. For an event `A` decided by the first `n` observations,
    `iid_isLogLRProcess` writes `P_θ(A)` as an integral of the product over `A`, and Tonelli's
    theorem exchanges the integrals over `θ` and `ω` (`IsLogLRProcess.mixture`); the mixture density
    is finite `P₀`-a.e. because `Q` is a finite measure, so its logarithm is well defined there. The
    kernel `θ ↦ P_θ` is measurable by TauCeti's `measurable_infinitePi_const`. So
    `isLogLRProcess_mixtureWalk` holds and the error bounds are `sprt_error_bounds'`, the §3.2
    dependent case, with no termination hypothesis. (6.5) is the definition of `Q` at the event
    "accept `H₀`" (`Measure.bind_apply`). With `A = (1−β)/α`, `B = β/(1−α)` the `β` in (6.5) is the
    test's actual error probability, which is only close to the nominal one (the remark).
- label: "Equation (6.15)"
  sketch: |
    Algebra for one coordinate. `twoPoint_ratio_eq` rewrites the numerator
    `exp(−(Q − 2dS + nd²)/2) + exp(−(Q + 2dS + nd²)/2)` as
    `exp(−nd²/2) exp(−Q/2) (e^{dS} + e^{−dS})` via `Real.exp_add`, and dividing by
    `2 exp(−Q/2)` gives `exp(−nd²/2) cosh(dS)` (`Real.cosh_eq`). `twoPoint_ratio_lt_iff`
    gives (6.12) for `k = 1`: strict monotonicity of `cosh` in `|dS|` (`Real.cosh_lt_cosh`)
    and positivity of `exp(−nd²/2)` and `|d|`.
```
