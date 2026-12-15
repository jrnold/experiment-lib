# Proof check: Wald, "Sequential tests of statistical hypotheses" (Annals of Mathematical Statistics 1945)

Lean: `ExperimentLib/Papers/Wald1945/` (namespace `ExperimentLib.Wald1945`; the index is
`ExperimentLib.Wald1945.Paper`), with the general pieces in
`ExperimentLib/Probability/StoppingRule/` (`Basic.lean`, `Wald.lean`, `ExitTime.lean`) and
`ExperimentLib/Statistics/Sequential/` (`LikelihoodRatio.lean`, `SPRT.lean`). It has no `sorry`, and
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
α/(1−β)`, `β' ≤ β/(1−α)` and `α' + β' ≤ α + β` (3.26)–(3.30). Lean proves the error bounds for any
log-likelihood-ratio process, which is Wald's own claim in §3.2 that independence is not needed once
the test terminates. Wald's identity (4.4), the fundamental identity (3.32) (and (4.35) for real
`t`), the exact part of the ASN formula (4.6)–(4.7), the truncation bounds (4.63)–(4.66), Lemmas 1
and 2 and the lower bound on the expected sample size of any sequential test (the Theorem of §4.7,
(4.80)–(4.81)) are all formalized and true. The OC bounds (3.42)–(3.44) are formalized only in part:
the algebra from the brackets (3.40)–(3.41) to (3.42), and the outer halves of the brackets for the
SPRT; `δ`, `η` and the `h < 0` case are checked in Python. Termination comes with Stein's geometric
tail: every moment and an exponential moment of `N` are finite.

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
        reading: "m runs over 1, 2, ...; the Lean rule indexes the ratio from L_0 = 0, which lies in (log B, log A) when B < 1 < A"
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
        reading: "P_1 restricted to sigma(x_1, ..., x_m) has density p_{1m}/p_{0m} with respect to P_0, i.e. P_1 << P_0 on each sigma(x_1, ..., x_m)"
        evidence: "p. 127 sets the ratio to 1 when p_{1m} = p_{0m} = 0; the proof of (3.12) integrates the ratio against P_0"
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
  Wald's §3.2 dependent case (densities `p_{in}`) and needs `P₁ ≪ P₀` on each `F_n`. For i.i.d.
  observations with `law_{P₁}(X n) = e^z · law_{P₀}(X n)`, the walk `∑_{k<n} z(X k)` is such a
  process (`isLogLRProcess_walk`, by a π-system argument).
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
  respect to a common measure; Lean states the likelihood ratio as a Radon–Nikodym relation on
  `σ(x₁, …, x_n)`, which is Wald's `p₁ₙ/p₀ₙ` when both densities exist.
- **Probabilities of error.** `α` is `P₀(accept H₁)` and `β` is `P₁(accept H₀)`, events of the form
  `{n < ∞, decision at n}`. Wald counts non-termination as no decision; with (3.11) it is null.
- **Thresholds.** The test continues while `B < p₁ₙ/p₀ₙ < A` (strict), accepts `H₁` at `≥ A` and
  `H₀` at `≤ B`. Lean uses the same strict continuation interval on the log scale.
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
- Termination as a hypothesis for the dependent case of §3.2 and for `IsLogLRProcess` results, as
  Wald assumes it there.
- `P₁ ≪ P₀` on each `σ(x₁, …, x_n)`, built into `IsLogLRProcess` (finding 6).
- `E|z| < ∞` for Wald's identity, and `E₀z < 0 < E₁z` finite for the §4.7 Theorem (regularity the
  paper's expressions presuppose).
- Measurability of `z` and of the observations (regularity).
- Bounded increments `|z| ≤ c` for the ASN bracket `asn_bounds`. (4.9)–(4.14) stay
  `partialProof`: Lean replaces Wald's `ξ`, `ξ'` by the bounds `M₁`, `−M₀` on the increments,
  which is a weaker conclusion, not the same conclusion under an extra hypothesis.
- For (6.1)–(6.5), tagged `conditional`: that the log of the mixture ratio (6.1) is an
  `IsLogLRProcess`, and that the test terminates under the mixture law. Neither is proved; Wald
  asserts both by appeal to §3.2.
- `f₀ ≠ f₁` for (3.11) is regularity (two distinct hypotheses presuppose it), so (3.11) stays
  `asStated`, with the counterexample `bernoulli_sprt_eq_never_stops` and a remark.
- `a < 0 < b` (Wald's `B < 1 < A`, p. 134) for the ASN bracket; the error bounds need only
  `a < b`. With `0 ∉ (a, b)` the Lean `sprt` stops before the first observation.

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
for dependent observations take termination as a hypothesis, as Wald does.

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

§6.1 reuses the §3.2 dependent case for a mixture alternative (6.1); the error bounds hold, and
(6.5) holds with equality only for exact thresholds. The one-coordinate example (6.15) and its
monotonicity in `|x̄|` are formalized (`twoPoint_ratio_eq`, `twoPoint_ratio_lt_iff`). For general
`k`, (6.12)–(6.14) is sound, but the conclusion that `β(θ)` decreases in `|θ|` is asserted ("it can
be shown"). In §6.2 the homogeneity of degree zero of (6.25) checks numerically; property (3),
monotone `β`, is asserted.

## Verified without findings

Checked by hand against the page images and, where numerical, in Python:

- (3.30): multiply (3.26) by `(1−β)(1−β')` and (3.27) by `(1−α)(1−α')` and add; the cross terms
  cancel. Lean: `errors_le_of_wald_thresholds`.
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
- (4.15)–(4.16): `z > 0` exactly on a success; Lean: `bernoulliLLR_pos_iff`. (4.18)–(4.20): the
  normal `ξ` closed form and its monotonicity in `r`. Python.
- (4.30), (4.33)–(4.34) and Table 1: all 25 cells of panel A within one unit of the printed
  integer; panel B is panel A transposed.
- (4.41)–(4.43) solve (4.36)–(4.37). Python.
- (4.63)–(4.66): exact set inclusions; Lean (`truncatedRejectOne_subset` and the three siblings),
  and Python against DP for truncated Bernoulli SPRTs.
- (5.6)–(5.10), (5.13), (5.17)–(5.18): exact algebra. Lean.
- §4.3, p. 146: using `a(α, β)`, `b(α, β)` instead of the exact thresholds only increases `E n`.
  True pointwise: widening the continuation interval delays stopping (`exitRule_stopTime_mono`).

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
- Dependent observations (`IsLogLRProcess`, `IsLogLRProcess.measure_stoppedEvent`,
  `integral_stopped_le`), OC bounds, the ASN identity and bracket, truncation, and threshold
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
  likelihood-ratio process `L` with `∫_F L n dP₀ = P₁(F)`, a stronger hypothesis than ours in form
  but equivalent; ours works with `log L` and decision events of any stopping rule.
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
- Statlib and LMLExplore (reference copies of their Wald files in `~/data/experiment-lib/`) were
  read for ideas; no code was copied.

## Lean coverage

`Paper.lean` tags every numbered block. Verdicts:

- **As stated:** (3.1)–(3.21), (3.26)–(3.34), (3.53)–(3.57), (4.1)–(4.7), (4.39), (4.53)–(4.55),
  (4.63)–(4.66), (4.71)–(4.74), Lemmas 1–2, the Theorem, (5.6)–(5.10), (5.12)–(5.13),
  (5.17)–(5.18) and (6.15).
- **Partial:** (3.35)–(3.44) (the algebra to (3.42) and the outer halves of the brackets; `δ`,
  `η` and (3.44) missing), (3.36)–(3.37) (cited from Wald (1944); the outer halves only, from
  the SPRT-level identity), (3.49)–(3.52) and (4.15)–(4.16) (the sign pattern of `z`; `δ`, `η`,
  `ξ`, `ξ'` are not defined), (4.9)–(4.14) (bounded increments in place of `ξ`, `ξ'`), (4.35)
  (real `t` only; the paper states complex `t` with `|φ(t)| ≥ 1`) and (5.34)–(5.37) (the root
  only).
- **Conditional:** (6.1)–(6.5), on the mixture being a log-likelihood-ratio process and the test
  terminating; (6.5) itself is not stated.
- **Specialization:** (5.1)–(5.5).
- **Not formalized**, with reasons in `Paper.lean`: (1.1) and §2 (definitions), (3.22)–(3.25),
  (3.45)–(3.48) (Python), (3.58)–(3.77) (Python), (4.8), (4.17)–(4.34) (Python), (4.36)–(4.52),
  (4.56)–(4.62), (4.67)–(4.70), Tables 1–3 (Table 1 in Python, Tables 2–3 spot-checked), (5.11),
  (5.14)–(5.16), (5.19)–(5.33), (6.6)–(6.14) and (6.16)–(6.26).

Possible follow-ups that would close algebra-only gaps: corollaries linking (5.6)–(5.10) and
(3.26)–(3.30) to the random walk `walk`, definitions of `δ`, `η`, `ξ`, `ξ'`, the complex form of
(4.35), and the mixture instance for §6.1. The PaperLib bridge and deduplication (JRN-712) is
described under "Upstream search".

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
    Change of measure at the stopping time. `IsLogLRProcess.measure_stoppedEvent` writes
    `Q(D) = ∫⁻_D e^{L_N} dP` for a decision event `D` by splitting `D` over `{N = n}` (a disjoint
    countable union of past-measurable sets) and applying the process hypothesis on each piece.
    On "accept `H₁`" we have `L_N ≥ b`, so `setLIntegral_mono'` gives `e^b · P(D) ≤ Q(D)`
    (`IsLogLRProcess.ofReal_exp_mul_le_measure`, `sprt_accept_one_le`). The paper's version is
    the same one-line bound. `eq_3_12_paperlib` is PaperLib's `wald_sprt_reject_bounds` in the
    rearranged form `P₀(reject) ≤ (1 − P₁(accept))/B`.
- label: "Equation (3.13)"
  sketch: |
    The mirror of (3.12). Writing `Q(D) = ∫⁻_D e^{L_N} dP` with
    `IsLogLRProcess.measure_stoppedEvent`, the bound `L_N ≤ a` on "accept `H₀`" gives
    `Q(D) ≤ e^a · P(D)` (`IsLogLRProcess.measure_le_ofReal_exp_mul`, `sprt_accept_zero_le`).
    `eq_3_13_paperlib` is PaperLib's `wald_sprt_accept_bounds`, whose thresholds `A < B` are
    Wald's `B < A`.
- label: "Equations (3.14)–(3.21)"
  sketch: |
    The error bounds `A α' ≤ 1 − β'` and `β' ≤ B(1 − α')` for the actual error probabilities.
    Lean does not redo the change-of-measure argument; `sprt_error_bounds'` feeds the
    likelihood ratio `e^L`, thresholds `e^a < e^b` and the hypothesis `∫_F e^{L n} dP = Q(F)`
    (`IsLogLRProcess.setIntegral_exp_eq`) to PaperLib's `wald_sprt_reject_bounds` and
    `wald_sprt_accept_bounds`, after identifying the decision events with PaperLib's
    `sprtRejectSet` and `sprtAcceptSet` (`stoppedEvent_acceptOne_eq_sprtRejectSet`,
    `stoppedEvent_acceptZero_eq_sprtAcceptSet`). Termination, which Wald assumes, is therefore
    not needed (`sprt_error_bounds` keeps it as an unused hypothesis). (3.15), that the two
    decisions have total probability one, is `measureReal_acceptZero_add_acceptOne`: the events
    "accept `H₀`" and "accept `H₁`" partition `{N < ∞}`, whose complement is null.
- label: "Section 3.2, dependent observations"
  sketch: |
    This is the general change-of-measure identity `IsLogLRProcess.measure_stoppedEvent`,
    `Q(D) = ∫⁻_D e^{L_N} dP`, stated for any log-likelihood-ratio process with no independence.
    It is proved by decomposing the decision event over the values `N = n` and using the defining
    property of `IsLogLRProcess` on each past-measurable piece. Wald's further claim that
    termination holds for dependent observations "under very general conditions" has no precise
    statement and is not formalized; the Lean results take termination (when needed) as a
    hypothesis.
- label: "Equations (3.26)–(3.30)"
  sketch: |
    Pure algebra. From `(1−β)/α · α' ≤ 1 − β'` and `β' ≤ β/(1−α) · (1 − α')`, with `α + β < 1`
    and `α', β' ≥ 0`, `errors_le_of_wald_thresholds` clears denominators (`div_le_iff₀`,
    `le_div_iff₀`) and closes `α' ≤ α/(1−β)`, `β' ≤ β/(1−α)` and `α' + β' ≤ α + β` by `nlinarith`.
    `wald_thresholds_log` shows `log B < 0 < log A` from `B < 1 < A`. `exitRule_stopTime_mono`
    shows that widening `(a, b)` can only delay stopping: if the walk stays in the narrower
    interval at every index before the wider test's exit index, it also stays in the wider one
    there, which contradicts that exit, so the narrower test has already stopped.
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
    (see `oc_identity`), and the definitions of `δ`, `η` and the `h < 0` case are not
    formalized, so (3.42) is not proved for the SPRT itself.
- label: "Equations (3.36)–(3.37)"
  sketch: |
    Partial: the outer halves `E* ≤ B^h` and `E** ≥ A^h` for `h ≥ 0`. `oc_identity` first uses
    the fundamental identity at the stopping time, then splits the integral over the two
    decision events, and finally compares `e^{h Z_N}` with `e^{ha}` on "accept `H₀`" and with
    `e^{hb}` on "accept `H₁`" by `setLIntegral_mono'`. The inner halves through `η` and `δ`
    ((3.38)–(3.39)) are not proved.
- label: "Equations (3.49)–(3.52)"
  sketch: |
    Partial. `bernoulliLLR_pos_iff` shows for `p₀ < p₁` that `z = log(p₁/p₀) > 0` on a success
    (`Real.log_pos` since `p₁/p₀ > 1`) and `z = log((1−p₁)/(1−p₀)) ≤ 0` on a failure
    (`Real.log_nonpos`), by case split on the `Bool`. The values of `δ` and `η` as least upper
    and greatest lower bounds (3.38)–(3.39) are not defined in Lean, so the conclusion of
    (3.49)–(3.52) is not reached.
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
    Partial. `bernoulliLLR_pos_iff` shows `z > 0` exactly on a success when `p₀ < p₁`, by
    case split on the `Bool` and `Real.log_pos` / `Real.log_nonpos`. The conclusions
    `ξ = log(p₁/p₀)`, `ξ' = log(q₁/q₀)` need `ξ`, `ξ'` defined from (4.9)–(4.10), which Lean
    does not do.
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
    (`truncatedRejectOne_subset_of_terminates`, via `stoppedEvent_acceptZero`). (4.64) and (4.66)
    follow by `measure_mono` and `measure_union_le`, and (4.65) is the mirror for acceptance.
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
    The binomial SPRT for lot inspection is an instance of (3.8)–(3.10): `iid_isLogLRProcess`
    applied to the Bernoulli laws. Nothing separate is proved; the specialization verdict
    reflects this.
- label: "Equations (5.6)–(5.10)"
  sketch: |
    Algebra. With `g₁ = log(p₁/p₀) > 0` and `g₂ = log(q₀/q₁) > 0`, the condition
    `c ≤ d g₁ − (m − d) g₂` is equivalent to `c/(g₁+g₂) + m g₂/(g₁+g₂) ≤ d` after multiplying by
    `g₁ + g₂ > 0` (`binomial_reject_iff`, `div_le_iff₀`, `linarith`), and
    `binomial_accept_iff` is the mirror inequality.
- label: "Equations (5.12)–(5.13)"
  sketch: |
    Pure algebra. For `δ ≠ η`, the value `p = (1−η)/(δ−η)` satisfies `pδ + (1−p)η = 1`, which
    `binomial_oc_param` proves by `field_simp; ring`. The approximation (5.11) is not formalized.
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
    Conditional. The error bounds for the mixture-alternative SPRT follow from
    `sprt_error_bounds`, which holds for any log-likelihood-ratio process; the Lean proof is
    the PaperLib change of measure of (3.14)–(3.21). Two hypotheses are not discharged: that the
    log of the mixture ratio (6.1) is an `IsLogLRProcess`, and termination under the non-i.i.d.
    mixture law. The Fubini identity (6.5) for the mixture error probability is not stated.
- label: "Equation (6.15)"
  sketch: |
    Algebra for one coordinate. `twoPoint_ratio_eq` rewrites the numerator
    `exp(−(Q − 2dS + nd²)/2) + exp(−(Q + 2dS + nd²)/2)` as
    `exp(−nd²/2) exp(−Q/2) (e^{dS} + e^{−dS})` via `Real.exp_add`, and dividing by
    `2 exp(−Q/2)` gives `exp(−nd²/2) cosh(dS)` (`Real.cosh_eq`). `twoPoint_ratio_lt_iff`
    gives (6.12) for `k = 1`: strict monotonicity of `cosh` in `|dS|` (`Real.cosh_lt_cosh`)
    and positivity of `exp(−nd²/2)` and `|d|`.
```
