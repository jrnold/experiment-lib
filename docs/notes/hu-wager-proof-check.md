# Proof check: Hu & Wager, "Switchback Experiments under Geometric Mixing" (arXiv:2209.00197v5)

Lean: `ExperimentLib/Papers/HuWager/` (namespace `HuWager`). It is sorry-free, and
`scripts/axcheck.sh HuWager` passes: all 58 aliases in `Paper.lean` use only `propext`,
`Classical.choice`, and `Quot.sound`, none is flagged vacuous, and no witness is missing. It is
built by the `ExperimentLib.Papers.HuWager.+` glob in `lakefile.toml`, and `ExperimentLib.lean` does
not import it. The Python mirror is `tests/test_exact_hu_wager.py`: 61 tests over small Markov
chains, exact (`fractions.Fraction`) except for the logarithms in the Corollary 8 test. Linear:
JRN-644.

Numbering follows v5, the latest arXiv version. Theorems, corollaries and lemmas share one counter:
Theorem 1 (`theo:GATE_mse`), Corollaries 2 and 3 (`coro:order_combined1`, `coro:order_combined2`),
Theorem 4 (CLT), Theorem 5 (`theo:IPW_mse`, the bias-corrected estimator), Theorem 6 (its CLT),
Supplement A's Corollaries 7 and 8 (`coro:design`, `coro:mse_filtered`), and the proof lemmas
11 (`mse_bias`), 12 (`mse_var`), 16 (`mse_bias_bc`), 17 (`mse_var_bc`) and 19 (`GammaCLT_bc`).

Read from: LaTeX source (this backfill read arXiv v5 `src/main.tex` and `notations.sty` on
2026-12-24; the original check also read the LaTeX, as its `main.tex` line citations show, but
kept no local copy)

## Summary

The bias analysis holds. For Markov kernels on any measurable state space, with explicit constants
and no `O(·)` terms, Lean proves:

- the mixing bias of the regular switchback (difference-in-means) estimator (Theorem 1), with
  `O(2^{−k})` replaced by `2Λ 2^{−k}`;
- the burn-in bias `Ψ b/l` (Theorem 1);
- the whole bias bound of the bias-corrected estimator (Theorem 5):
  `4Λ e^{−b/t_mix}/((1 − e^{−1/t_mix}) l) + 78Λ/k`, so the printed `O(1/k)` is at most `78Λ/k`;
- the squared-bias part of the mean squared error in Corollaries 2, 3, 7, and 8, at each
  corollary's block length and burn-in.

The variance bounds (Lemmas 12 and 17) are not formalized, so the four corollaries are partial.

The per-period mixing step `2Λ e^{−(t−1)/t_mix}` in the proof of Lemma 11 is attained with equality
at every position of the first block by a copy chain (Lean, `per_period_bound_attained`). Without
carryover the bias for `τ_FATE` is exactly `−2^{−k} τ_FATE` (Lean). The `O(1/k)` of Theorem 5 is
needed: in the example below it is of exact order `1/k`, not `O(2^{−k})` (exact computation).

Findings. None changes a theorem.

1. **Corollary 7's constant does not follow from Theorem 1 (minor).** Write
   `c = 1 − e^{−1/t_mix}`. At `b = 0`, Theorem 1's leading terms are the squared mixing bias
   `16Λ²/(c² l²)` and the clustered variance `16Λ²/k = 16Λ² l/T`. The following are proved in Lean
   as algebra on these two terms.
   - At the stated `l = (4/3)^{1/3} c^{−2/3} T^{1/3}`, they sum to `28Λ² l/T`, about
     `30.82 Λ² c^{−2/3} T^{−2/3}`.
   - The minimum over `l` is at `c² l³ = 2T` and equals `24 · 2^{1/3} ≈ 30.24` in the same units.
   - The corollary states `48^{2/3} ≈ 13.21`, so Theorem 1 gives the stated bound at no block
     length. The `T^{−2/3}` rate (Corollary 2) is unaffected.
   - `48^{2/3} = 12 · (4/3)^{1/3}` is exactly the squared-bias term alone at the stated `l`
     (`16Λ²/(c² l²) = 12Λ² l/T`; `bias_cube_eq_of_four_thirds`), so the variance term appears to
     have been dropped.

   The corollary is nevertheless true, by the hand argument below ("Corollaries 7 and 8 by hand"):
   its MSE is at most about `7.70 Λ² c^{−2/3} T^{−2/3}`. v5 gives no proof of Corollary 7 (nor of
   Corollaries 2, 3, and 8).
2. **Corollary 8's `6Λ²` does not follow from Theorem 1 (minor).** With `l = b + C` and
   `b = (t_mix/2) log T`, the variance term `16Λ²/k = 16Λ² l/T` is `8Λ² t_mix log T/T + O(1/T)`, and
   the squared mixing bias is `O(1/T)`. So Theorem 1 gives `(8Λ² + 2σ²/C) t_mix log T/T`. The
   printed bound is true by the same hand argument, which gives `2Λ² + 2σ²/C`.
   - The `6` matches the first term of an older variance bound that v5 keeps commented out in an
     `\iffalse` block inside the Lemma 12 environment (main.tex lines 1664–1671):
     `(8 + 1/(π(1 − π)))Λ²/k = 12Λ²/k` at `π = 1/2`, and `12/2 = 6`. That bound also has a carryover
     term `16Λ²/(c² k(l − b)²)` that does not vanish when `l − b = C` is fixed, so it explains the
     `6` only in part.
   - The `2σ²/C` comes from the noise term `σ²/(π(1 − π) k(l − b)) = 4σ²/(k(l − b))`, which is the
     same in the old bound and in Lemma 12.
   - The same computation gives Theorem 5's stated `44Λ²` from its `88Λ²/k`, but that rests on
     Lemma 17, which is not formalized.
3. **Corollaries 2 and 7's lower bound is unproved in the paper (minor).** The claim is that no
   regular switchback estimator can do better than `O(T^{−2/3})`. The "A Lower Bound" appendix in
   the source comes after `\end{document}` and is an unfinished Le Cam sketch. It ends at a bound of
   order `2^{−Q}` with `Q = log T` and never reaches a `T^{−2/3}` statement. The claim is true for
   `Λ, Ψ > 0` and `0 < ρ < 1`, by the hand argument below. With `Ψ = 0` it fails, since
   Corollary 3's design then has error `O(log T/T)` for `τ_GATE`.
4. **Section 5.1's random-walk chain does not satisfy Assumption 2 as stated (remark).** From
   `H = 0` the next state is in `{0, 1, 2, 3}`, and from `H = 20` it is in `{17, …, 20}`. The two
   laws are disjoint after one step, so no factor `ρ < 1` works (exact computation). After 4 steps
   the supports overlap for every pair of starting states and every treatment path, and not after
   3, so the chain does contract over 4 steps. The paper does not claim Assumption 2 for this
   chain; it says only that the simulated rates agree with its results. The supplement's simpler
   chain, which jumps to 0 with probability at least 0.3, does contract in one step.
5. **Slips in proofs and text (nit), found by reading.** None affects a bound.
   - main.tex 2063, proof of Lemma 11: the list of kernels shared by the two laws starts at
     `P_{(i−1)l}`. The transition out of that period uses the previous block's treatment, so the
     list should start at `P_{(i−1)l+1}`; that gives the `t − 1` kernels the bound uses.
   - main.tex 2593, proof of Lemma 16: the control-arm display has an extra `+ O(1/k)` that the
     treated arm lacks and that is not needed (Lean, `abs_mAct_sub_mPure_burnin`, has neither).
   - main.tex 1799–1805, Lemma 16: the text bounds the bias of the modified estimator, the display
     writes the original one.
   - main.tex 1407: Algorithm 1 is said to be conservative for `τ̂^{(l,0)}` under Theorem 4's
     conditions, which `b = 0` does not meet.
   - main.tex 2831: "B Assumption".

**Remark on Algorithm 2 (the block jackknife for the bias-corrected estimator).** The paper states
no theorem for it and calls its theory open (main.tex 986). What it estimates depends on how the
shortened series is read. All numbers here are simulations of a noiseless one-state example, and
give the mean of `V̂` over the true variance at `b/l = 0.5, 0.75, 1`.
- If the outcomes and treatments of the deleted periods are both removed and eq. (IPW) is applied to
  the shortened series, which is the literal reading, the ratios are 1.00, 1.04, and 1.05.
- If the remaining burn-in periods keep the treatment labels of the full series, the ratios are
  0.78, 0.77, and 0.76, or 1.12, 1.21, and 1.27, according to which blocks lose their burn-in term.

An implementation should therefore delete the treatments with the outcomes. This is not an error in
the paper.

### Corollaries 7 and 8 by hand

This argument is by hand, and none of it is in Lean. Its exact finite ingredients are in the mirror
test. Let `a_i` be the average of `μ_t(S_t, Z_i)` over the focal periods of block `i`, so
`|a_i| ≤ Λ`.

*Bias.* In block `i ≥ 1` the carryover gap at position `s` is at most `2Λρ^s`, and at most
`2Λρ^{l+s}` if `Z_{i−1} = Z_i`. The expected weight `E|w_i|` is `2(1 − 2^{−k})/k` in total, but only
`(1 − 2^{1−k})/(k − 1)` on the event `Z_{i−1} ≠ Z_i` (`test_switch_weight_is_half_of_the_total_weight`).
So the carryover bias is at most `(2Λρ^b/((1 − ρ)(l − b)))(1 + O(ρ^l) + O(1/k))`, half of
Theorem 1's bound.

*Variance.* Let `m_1` and `m_0` be the averages over blocks of `E[a_i | Z_i = 1]` and
`E[a_i | Z_i = 0]`, and let `ã_i = a_i − m_{Z_i}` and `s_i = 2Z_i − 1`. Then exactly

`τ̂ − (m_1 − m_0) = (1/k_1) Σ Z_i ã_i − (1/k_0) Σ (1 − Z_i) ã_i + noise`,

and replacing `k_1` and `k_0` by `k/2` changes the second moment by `o(1/k)`. This leaves
`(2/k) Σ s_i ã_i`. Averaged over blocks, `E ã_i²` is at most `Λ²`, so the diagonal part of its
variance is at most `4Λ²/k`. Given the past of block `j`, the mean of `s_j ã_j` moves by at most a
constant times `Λρ^b/((1 − ρ)(l − b))`, and by a further factor `ρ^{l(j−i−1)}` for its dependence on
block `i < j`. So the cross terms are `O(Λ²ρ^b/(k(l − b)(1 − ρ)))`. The noise adds
`4σ²/(k(l − b))(1 + o(1))`. The `4Λ²/k` is the right size: for means `±Λ` that alternate by block,
`k Var → 4Λ²` (exact formula, `test_block_alternating_variance_tends_to_4`; it is about `5.4Λ²` at
`k = 8`).

*Corollary 7* (`b = 0`, `l → ∞`). `MSE ≤ (4Λ²/(c² l²) + 4Λ² l/T)(1 + o(1))`. At the printed `l`,
`4/(c² l²) = 3l/T`, so this is `7Λ² l/T ≈ 7.70 Λ² c^{−2/3} T^{−2/3}`, below the printed `13.21`.

*Corollary 8* (`l − b = C`, `b → ∞`). The squared bias is `O(1/T)`, the cross terms carry `ρ^b → 0`,
and `4Λ²/k + 4σ²/(kC) = (4Λ² + 4σ²/C) l/T`, which is `(2Λ² + 2σ²/C) t_mix log T/T` to leading order,
below the printed `(6Λ² + 2σ²/C) t_mix log T/T`.

### The lower bound by hand

This argument is also by hand. Suppose designs `(l_T, b_T)` had worst-case MSE `o(T^{−2/3})` for
`τ_GATE`, for fixed `Λ, Ψ > 0` and `0 < ρ < 1`.

1. One state, no effect, and means `±Λ` that alternate by block. The variance is of order `Λ² l/T`,
   so `l = o(T^{1/3})`.
2. One state, control means 0, and treated means `Ψ' = min(Ψ, Λ)` in burn-in periods and 0 in focal
   ones. The estimator has mean 0 and `τ_GATE = Ψ' b/l`, so `b/l = o(T^{−1/3})`. With step 1,
   `b = o(1)`, hence `b = 0`.
3. The copy chain with `b = 0`. Its bias is at least a constant over `l`
   (`test_lower_bound_instances` for `ρ = 1/2`), so `MSE ≥ const/l²`, which by step 1 is of larger
   order than `T^{−2/3}`. This is a contradiction.

### Variance proofs

The proofs of Lemmas 12 and 17 were read but not formalized, and no gap was found:

- Lemma 12: the noise term `σ²/(k(l − b)) E[k/k_1 + k/k_0]` and the Taylor step
  `E[k/max(k_1, 1)] = 2 + 2/k + o(1/k)` check out exactly in Python. The comparison with the
  Horvitz-Thompson form (`E[(1 − 2k_1/k)²] = 1/k`), Popoviciu's inequality, and the geometric sum
  over block pairs give `16Λ²/k + 16Λ²ρ^b/(k(l − b)(1 − ρ))`.
- Lemma 17: `E[(1 − 4k_11/(k − 1))²] = (5(k − 1) − 2)/(k − 1)²` follows from
  `Var k_11 = (5(k − 1) − 2)/16`, checked exactly. The adjacent-pair count
  `3 Σ Var Q_i ≤ 24Λ²/(k − 1)` and the total `2 · 24 + 40 = 88` are consistent.

## Paper outline

```yaml
estimand: '\tau_GATE = (1/T) \sum_t \tau_t and \tau_FATE^{(l,b)}, the average of \tau_t over non-burn-in periods'
settings:
  switchback:
    random: 'block assignments Z_i, states S_t and outcome noise epsilon_t'
    fixed: 'the transition kernels P_t^w (the environment, including before the experiment), mean functions mu_t, T, l and b'
    law: 'Z_i i.i.d. Bernoulli(1/2); Markov transitions S_{t+1} ~ P_t^{W_t}(.|S_t); Y_t = mu_t(S_t, W_t) + epsilon_t; one finite horizon T = k l, with rates taken as T grows'
    results: ['Definition 2', 'Proofs of Lemmas 11 and 16, mixing step', 'Proof of Lemma 11, per-period step', 'Proof of Lemma 16, burn-in step', 'Proof of Lemma 11, Hájek weights', 'Theorem 1, mixing bias', 'Theorem 1, burn-in bias', 'Theorem 1, variance (Lemma 12)', 'Corollary 2', 'Corollary 3', 'Corollary 7', 'Corollary 8', 'Corollaries 2 and 7, lower bound', 'Theorem 5, mixing bias', 'Theorem 5, O(1/k) bias', 'Theorem 5, variance (Lemma 17)']
  pure-history:
    random: 'states and outcome noise'
    fixed: 'the kernels and a fixed treatment path w'
    law: 'the law L_w^t of Y_t given the path w, all ones or all zeros for the estimands'
    results: ['Assumption 1', 'Assumption 2', 'Definition 1', '§2 estimands']
  asymptotic:
    random: 'block assignments, states and noise'
    fixed: 'a sequence of environments and designs indexed by k, with block moments converging'
    law: 'the switchback law, k to infinity with the limits of Assumptions 3 and 4'
    results: ['Assumption 3', 'Assumption 4', 'Theorems 4 and 6 (CLTs)', 'Lemma 9 and Theorem 10 (jackknife)']
  simulation:
    random: 'simulated trajectories'
    fixed: 'the simulator''s design'
    law: 'the random-walk and ride-sharing simulators of Section 5'
    results: ['§5 numerical experiments']
results:
  - label: 'Assumption 1'
    kind: 'assumption'
    source: own
    statement: |
      % main.tex 418-428
      \begin{assu}
      For all time points $t = 1, \, \ldots, \, T$, the evolution of the underlying state $S_t$ is governed by a pair
      of (deterministic) state transition distributions $P_t^{0}(\cdot | \cdot)$ and $P_t^{1}(\cdot | \cdot)$ such that
      \begin{equation}
      S_{t+1} \cond \ff_t, Y_t  \sim P_t^{W_t}\p{\cdot | S_t},
      \end{equation}
      where $\ff_t =\sigma\p{S_t, \, W_t, \,Y_{t-1}, \,  S_{t-1}, \, W_{t-1}, \, \cdots} $ contains all information available from time $-\infty$ to time $t$.
      Furthermore, there exists a set of functions $\mu_t:\mathcal{S}\times\mathcal{W}\to\RR$ such that $Y_t$ is a noisy observation of $\mu_t(S_t, W_t)$, i.e., $Y_t=\mu_t(S_t, W_t)+\epsilon_t$
      for some mutually independent noises $\epsilon_t$ satisfying $\EE{\epsilon_t\cond \ff_t}=0$ and $\Var{\epsilon_t\cond \ff_t}\le \sigma^2<\infty$.
      \label{assu:mdp}
      \end{assu}
    inherits: []
    depends_on: []
    readings:
      - choice: 'The state space S and the history before time 1'
        reading: 'S is arbitrary; the kernels and states extend to all times before the experiment, and the noise has conditional mean zero and conditional variance at most sigma^2'
        evidence: 'F_t is stated to contain all information from time minus infinity, and the law L_w^t indexes an infinite treatment history'
  - label: 'Assumption 2'
    kind: 'assumption'
    source: own
    statement: |
      % main.tex 441-450
      \begin{assu}
      There exists a mixing time $t_{\mix}<\infty$ such that,
      for all time points $t = 1, \, \ldots, \, T$ and $w\in\{0,1\}$,
      \begin{equation}
      \label{eq:mixing}
          \Norm{f'P_t^{w}-fP_t^{w}}_{TV}\le \exp\p{-1/t_{\mix}}\Norm{f'-f}_{TV}
      \end{equation}
      for any pair of distributions $f$ and $f'$ on $S_t$.
      \label{assu:mixing}
      \end{assu}
    inherits: ['Assumption 1']
    depends_on: []
    readings:
      - choice: 'Normalization of the total variation norm'
        reading: '||f - g||_TV = sup_A |f(A) - g(A)|, half the L1 distance, so two distributions are at distance at most 1'
        evidence: 'The proof of Lemma 11 bounds Lambda times the L1 distance by 2 Lambda exp(-(t-1)/t_mix)'
      - choice: 'Which kernels contract when the law L_w^t reaches back before time 1'
        reading: 'Every kernel used contracts; the stated range t = 1..T covers the in-experiment steps that the bias proofs use'
        evidence: 'The per-period bound uses only the kernels from the block start to time t; pre-experiment history enters through the state law at the start'
  - label: 'Definition 1'
    kind: 'definition'
    source: own
    statement: |
      % main.tex 516-532
      \begin{defi}
      Under Assumption \ref{assu:mdp}, the stable treatment effect at time $t$ is\footnote{Notice that this is equivalent to a potential outcome specification, where $Y_t = Y_t(w)$ and $w$ indexes the full history.}
      \begin{equation}
      \tau_t= \EE[\law_1^t]{Y_t}-\EE[\law_0^t]{Y_t},
      \end{equation}
      and the global average treatment effect (GATE) is
      \begin{equation}
      \tau_{\GATE} = \frac{1}{T}\sum_{t=1}^T \tau_t.
      \label{eq:estimand_gape}
      \end{equation}
      \label{defi:estimands}
      \end{defi}
    inherits: ['Assumption 1']
    depends_on: ['§2 estimands']
    readings: []
  - label: '§2 estimands'
    kind: 'definition'
    source: own
    statement: |
      % main.tex 508-514
      an average effect we want to estimate. To formalize this notion, for any treatment sequence $w \in \{0, 1\}^{\mathbb{Z}_+}$, we write
      \begin{equation}
      \law_w^t = \text{ distribution of } Y_t | W_t = w_0, W_{t-1} = w_1, W_{t-2} = w_2, \cdots
      \end{equation}
      \sloppy{i.e., $\law_w^t$ is the long-term outcome distribution at time $t$ under the treatment assignment sequence $w$, which is conditioned implicitly on the sequence of transitional kernels $\{P^1_t,P^0_t,P^1_{t-1},P^0_{t-1},\cdots\}$.
      We use short-hand $\law_0^t$ and $\law_1^t$ for distributions indexed by ``pure'' histories, i.e., where $w$ is all $0$s or all $1$s.
      Given this notation, we define the following estimands.}
      % main.tex 646-651
      \begin{equation}
      \label{eq:lbfate}
      \tau_{\FATE}^{(l, b)} :=
      \frac{1}{k(l-b)}\sum_{i=1}^k \sum_{s=b+1}^l \tau_{(i-1)l+s}
      \end{equation}
      denote the Filtered Average Treatment Effect (FATE) that only considers non-burn-in periods. Then,
    inherits: ['Assumption 1']
    depends_on: []
    readings:
      - choice: 'What the laws L_w^t and the estimands condition on'
        reading: 'The sequence of transition kernels is fixed; expectation is over states and noise'
        evidence: 'Section 2 says L_w^t is conditioned implicitly on the sequence of kernels and the estimand is defined only conditionally on the environments'
      - choice: 'Where tau_FATE^{(l,b)} is defined'
        reading: 'The label covers the display eq:lbfate, printed inside Theorem 1 in Section 3, and tau_GATE from Definition 1'
        evidence: 'Paper.lean files fate and gate under this label'
  - label: 'Definition 2'
    kind: 'definition'
    source: own
    statement: |
      % main.tex 585-609
      \begin{defi}
      The \emph{regular Bernoulli switchback design} is characterized by a block-length $l > 1$ and a time horizon $T$, and
      assigns treatment as
      \begin{equation}
      \label{eq:bern}
      W_t \cond W_{t-1} = \begin{cases}
      \text{Bernoulli}(0.5) & \text{if $t = (i-1)l + 1$ for some $i = 1, \, \ldots, \, \lfloor T/l \rfloor$,} \\
      W_{t-1} & \text{else.}
      \end{cases}
      \end{equation}
      For convenience, we write $Z_i = W_{(i-1)l + 1}$ for the treatment given to the $i$-th block,
      and write $k = \lfloor T/l \rfloor$ for the total number of blocks.
      The \emph{regular switchback estimator} takes data from a regular switchback along with an (optional) burn-in
      length $0 \leq b < l$, and estimates the  overall treatment effect via a difference-in-means that
      discards burn-in periods (if a non-zero burn-in length is used),\footnote{We follow the convention to set $0/0$ to be $0$.}
      \begin{equation}
      \label{eq:DM}
      \begin{split}
      &\htau_{\text{DM}}^{(l,b)}=\frac{1}{k_1(l - b)}\sum_{\cb{i : Z_i = 1}} \sum_{s = b + 1}^l Y_{(i - 1)l + s} -
      \frac{1}{k_0(l - b)}\sum_{\cb{i : Z_i = 0}} \sum_{s = b + 1}^l Y_{(i - 1)l + s}, \\
      &k_w = \abs{\cb{i = 1, \, \ldots, \, \lfloor T/l \rfloor : Z_i = w}}.
      \end{split}
      \end{equation}
      \label{defi:switchback}
      \end{defi}
    inherits: ['Assumption 1']
    depends_on: []
    readings:
      - choice: 'Whether l divides T'
        reading: 'k l = T'
        evidence: 'Section 2 assumes there is a positive integer k with k l = T, although Definition 2 writes k = floor(T/l)'
      - choice: 'Joint law of the block treatments'
        reading: 'Z_1..Z_k are i.i.d. Bernoulli(1/2), independent of the noise; 0/0 = 0'
        evidence: 'Each block start draws Bernoulli(0.5); the footnote fixes 0/0'
  - label: 'Proofs of Lemmas 11 and 16, mixing step'
    kind: 'result'
    source: own
    statement: |
      % main.tex 2048-2063
      By the assumption on mixing time, for $t=b+1,\dots,l$ and any $z_{-i}$,
      \begin{equation}
      \begin{split}
      &\abs{\EE{Y_{(i-1)l+t}\cond Z_i=1,Z_{-i}=z_{-i}}
      -\EE[\law_1]{Y_{(i-1)l+t}}}\\
      =&\left|\int_s
      \EE{Y_{(i-1)l+t}\cond Z_i=1,Z_{-i}=z_{-i},
      S_{(i-1)l+t}=s}\right.\\
      &\qquad\qquad\left.
      \cdot\cb{ \PP{S_{(i-1)l+t}=s\cond Z_i=1,Z_{-i}=z_{-i}} -\PP[\law_1]{S_{(i-1)l+t}=s}}ds\right|\\
      \le& \Lambda\int_s \abs{ \PP{S_{(i-1)l+t}=s\cond Z_i=1,Z_{-i}=z_{-i}}
      -\PP[\law_1]{S_{(i-1)l+t}=s} }ds\\
      \le&2\Lambda\exp\p{-(t-1)/t_{\text{mix}}},
      \end{split}
      \end{equation}
      where the last inequality follows from the mixing assumption and the fact that the two distributions have transited under the same sequence of transition operators $\{P_{(i-1)l}^1,P_{(i-1)l+1}^1,\dots,P_{(i-1)l+t-1}^1\}$.
      % main.tex 2532-2551
      and by the assumption on mixing time, for $t=1,...,b$ and any $z_{-(i-1,i)}$,
      \begin{equation*}
      \begin{split}
      &\abs{\EE{Y_{(i-1)l+t}\cond Z_i=Z_{i-1}=1,Z_{-(i-1,i)}=z_{-(i-1,i)}}-\EE[\law_1]{Y_{(i-1)l+t}}}\\
      =&\left|\int_s
      \EE{Y_{(i-1)l+t}\cond Z_i=Z_{i-1}=1,Z_{-(i-1,i)}=z_{-(i-1,i)},S_{(i-1)l+t}=s}
      \right.\\
      &\qquad\qquad\left.
      \cdot\left\{
      \PP{S_{(i-1)l+t}=s\cond Z_i=Z_{i-1}=1,Z_{-(i-1,i)}=z_{-(i-1,i)}}
      -\PP[\law_1]{S_{(i-1)l+t}=s}
      \right\}ds\right|\\
      \le&\Lambda\int_s
      \abs{
      \PP{S_{(i-1)l+t}=s\cond Z_i=Z_{i-1}=1,Z_{-(i-1,i)}=z_{-(i-1,i)}}
      -\PP[\law_1]{S_{(i-1)l+t}=s}
      }ds\\
      \le&2\Lambda\exp\p{-\frac{l+t-1}{t_{\text{mix}}}}.
      \end{split}
      \end{equation*}
    inherits: ['Assumption 1', 'Assumption 2']
    depends_on: []
    readings:
      - choice: 'The general statement behind the two displayed uses'
        reading: 'Two state laws pushed through the same m kernels are within exp(-m/t_mix) in total variation, so means differ by at most 2 Lambda exp(-m/t_mix)'
        evidence: 'Both passages apply Assumption 2 once per common kernel; the paper states no separate lemma'
  - label: 'Proof of Lemma 11, per-period step'
    kind: 'result'
    source: own
    statement: |
      % main.tex 2048-2069
      By the assumption on mixing time, for $t=b+1,\dots,l$ and any $z_{-i}$,
      \begin{equation}
      \begin{split}
      &\abs{\EE{Y_{(i-1)l+t}\cond Z_i=1,Z_{-i}=z_{-i}}
      -\EE[\law_1]{Y_{(i-1)l+t}}}\\
      =&\left|\int_s
      \EE{Y_{(i-1)l+t}\cond Z_i=1,Z_{-i}=z_{-i},
      S_{(i-1)l+t}=s}\right.\\
      &\qquad\qquad\left.
      \cdot\cb{ \PP{S_{(i-1)l+t}=s\cond Z_i=1,Z_{-i}=z_{-i}} -\PP[\law_1]{S_{(i-1)l+t}=s}}ds\right|\\
      \le& \Lambda\int_s \abs{ \PP{S_{(i-1)l+t}=s\cond Z_i=1,Z_{-i}=z_{-i}}
      -\PP[\law_1]{S_{(i-1)l+t}=s} }ds\\
      \le&2\Lambda\exp\p{-(t-1)/t_{\text{mix}}},
      \end{split}
      \end{equation}
      where the last inequality follows from the mixing assumption and the fact that the two distributions have transited under the same sequence of transition operators $\{P_{(i-1)l}^1,P_{(i-1)l+1}^1,\dots,P_{(i-1)l+t-1}^1\}$.
      Similarly,
      \begin{equation}
      \abs{\EE{Y_{(i-1)l+t}\cond Z_i=0,Z_{-i}=z_{-i}}
      -\EE[\law_0]{Y_{(i-1)l+t}}}
      \le 2\Lambda\exp\p{-(t-1)/t_{\text{mix}}}.
      \end{equation}
    inherits: ['Assumption 1', 'Assumption 2']
    depends_on: ['Proofs of Lemmas 11 and 16, mixing step', '§2 estimands']
    readings:
      - choice: 'Indexing of t'
        reading: 't = 1..l is the position in block i, and the proof states the bound for t = b+1..l'
        evidence: 'The display conditions on Z_i for period (i-1)l+t'
  - label: 'Proof of Lemma 16, burn-in step'
    kind: 'result'
    source: own
    statement: |
      % main.tex 2532-2551
      and by the assumption on mixing time, for $t=1,...,b$ and any $z_{-(i-1,i)}$,
      \begin{equation*}
      \begin{split}
      &\abs{\EE{Y_{(i-1)l+t}\cond Z_i=Z_{i-1}=1,Z_{-(i-1,i)}=z_{-(i-1,i)}}-\EE[\law_1]{Y_{(i-1)l+t}}}\\
      =&\left|\int_s
      \EE{Y_{(i-1)l+t}\cond Z_i=Z_{i-1}=1,Z_{-(i-1,i)}=z_{-(i-1,i)},S_{(i-1)l+t}=s}
      \right.\\
      &\qquad\qquad\left.
      \cdot\left\{
      \PP{S_{(i-1)l+t}=s\cond Z_i=Z_{i-1}=1,Z_{-(i-1,i)}=z_{-(i-1,i)}}
      -\PP[\law_1]{S_{(i-1)l+t}=s}
      \right\}ds\right|\\
      \le&\Lambda\int_s
      \abs{
      \PP{S_{(i-1)l+t}=s\cond Z_i=Z_{i-1}=1,Z_{-(i-1,i)}=z_{-(i-1,i)}}
      -\PP[\law_1]{S_{(i-1)l+t}=s}
      }ds\\
      \le&2\Lambda\exp\p{-\frac{l+t-1}{t_{\text{mix}}}}.
      \end{split}
      \end{equation*}
      % main.tex 2589-2596
      Similarly,
      \begin{equation*}
      \begin{split}
      \abs{\EE{Y_{(i-1)l+t}\cond Z_i=Z_{i-1}=0,Z_{-(i-1,i)}=z_{-(i-1,i)}}-\EE[\law_0]{Y_{(i-1)l+t}}}
       \le2\Lambda\exp\p{-\frac{l+t-1}{t_{\text{mix}}}}+\oo\p{\frac{1}{k}}.
      \end{split}
      \end{equation*}
    inherits: ['Assumption 1', 'Assumption 2']
    depends_on: ['Proofs of Lemmas 11 and 16, mixing step']
    readings:
      - choice: 'The O(1/k) added to the control-arm display'
        reading: 'The per-period bound is 2 Lambda exp(-(l+t-1)/t_mix) for both arms'
        evidence: 'The treated-arm display has no O(1/k) term and nothing in the conditional mean depends on k'
  - label: 'Proof of Lemma 11, Hájek weights'
    kind: 'result'
    source: own
    statement: |
      % main.tex 1628-1637
      First, we upper bound the bias of $\EE{\htau_{\text{DM}}^{(l,b)}}$ in estimating $\tau_{\FATE}^{(l, b)}$ and $\tau_{\GATE}$. Recall that $k=k_1+k_0=\lfloor T/l \rfloor$. For simplicity, we write
      \begin{equation}
      \htau_{\text{DM}}^{(l,b)}=\frac{1}{k}\sum_{i=1}^{k}\frac{1}{l-b}
      \sum_{t=b+1}^l\htau_{(i-1)l+t},
      \label{eq:estimator}
      \end{equation}
      where
      \begin{equation}
      \htau_{s}=\frac{Y_{s}W_s}{k_1/k}-\frac{Y_{s}(1-W_s)}{k_0/k}.
      \end{equation}
      % main.tex 2093-2093
      where the $\oo\p{2^{-k}}$ term comes from the events $k_1=0$ or $k_0=0$.
    inherits: ['Assumption 1', 'Assumption 2']
    depends_on: ['Definition 2']
    readings:
      - choice: 'The identity is not printed'
        reading: 'E[Z_i k/k_1; k_1 >= 1] = 1 - 2^{-k}, and the same for control'
        evidence: 'The proof only says the O(2^{-k}) term comes from the events k_1 = 0 or k_0 = 0'
  - label: 'Theorem 1, mixing bias'
    kind: 'result'
    source: own
    statement: |
      % main.tex 640-645
      Under Assumptions \ref{assu:mdp} and \ref{assu:mixing}, suppose in addition that the conditional expectations are
      bounded almost surely by a constant $\Lambda$ such that
      \[\abs{\EE{Y_t|S_t,W_t}}= \abs{\mu_t(S_t, W_t)}\le_{a.s.}\Lambda, \]
      and that the heterogeneity in treatment effects is bounded by a constant $\Psi$, i.e.,
      \[\abs{\tau_t-\tau_s}\le \Psi \]
      for arbitrary $t,s\in\{1,\dots,T\}$. Given the block length $l$ and the burn-in period $b$, define $k=k_1+k_0=\lfloor T/l \rfloor$, and let
      % main.tex 646-655
      \begin{equation}
      \label{eq:lbfate}
      \tau_{\FATE}^{(l, b)} :=
      \frac{1}{k(l-b)}\sum_{i=1}^k \sum_{s=b+1}^l \tau_{(i-1)l+s}
      \end{equation}
      denote the Filtered Average Treatment Effect (FATE) that only considers non-burn-in periods. Then,
      the bias of the regular switchback estimator $\htau_{\text{DM}}^{(l,b)}$ can be bounded as
      \begin{equation}
      \abs{\EE{\htau_{\text{DM}}^{(l,b)}}-\tau_{\FATE}^{(l, b)}}\leq  \underbrace{\frac{4\Lambda}{1-\exp\p{-1/t_\mix}}\cdot\frac{\exp\p{-b/t_{\text{mix}} }}{l-b}}_{\text{mixing bias}} + \oo\p{2^{-k}},
      \end{equation}
    inherits: ['Assumption 1', 'Assumption 2']
    depends_on: ['Definition 2', '§2 estimands']
    readings:
      - choice: 'What the expectation averages over'
        reading: 'Assignments, states and noise, with the kernels fixed'
        evidence: 'Section 2''s semi-design-based framework'
      - choice: 'Uniformity of O(2^{-k})'
        reading: 'A term bounded by a constant multiple of Lambda 2^{-k}, uniformly in l, b and the kernels'
        evidence: 'It comes from the events k_1 = 0 or k_0 = 0 and the means are bounded by Lambda'
  - label: 'Theorem 1, burn-in bias'
    kind: 'result'
    source: own
    statement: |
      % main.tex 640-645
      Under Assumptions \ref{assu:mdp} and \ref{assu:mixing}, suppose in addition that the conditional expectations are
      bounded almost surely by a constant $\Lambda$ such that
      \[\abs{\EE{Y_t|S_t,W_t}}= \abs{\mu_t(S_t, W_t)}\le_{a.s.}\Lambda, \]
      and that the heterogeneity in treatment effects is bounded by a constant $\Psi$, i.e.,
      \[\abs{\tau_t-\tau_s}\le \Psi \]
      for arbitrary $t,s\in\{1,\dots,T\}$. Given the block length $l$ and the burn-in period $b$, define $k=k_1+k_0=\lfloor T/l \rfloor$, and let
      % main.tex 646-651
      \begin{equation}
      \label{eq:lbfate}
      \tau_{\FATE}^{(l, b)} :=
      \frac{1}{k(l-b)}\sum_{i=1}^k \sum_{s=b+1}^l \tau_{(i-1)l+s}
      \end{equation}
      denote the Filtered Average Treatment Effect (FATE) that only considers non-burn-in periods. Then,
      % main.tex 656-659
      and furthermore
      \begin{equation}
      \abs{\tau_{\FATE}^{(l, b)} - \tau_{\GATE}} \leq \underbrace{\Psi \, b/l}_{\text{burn-in bias}}.
      \end{equation}
    inherits: ['Assumption 1', 'Assumption 2']
    depends_on: ['§2 estimands']
    readings: []
  - label: 'Theorem 1, variance (Lemma 12)'
    kind: 'result'
    source: own
    statement: |
      % main.tex 640-645
      Under Assumptions \ref{assu:mdp} and \ref{assu:mixing}, suppose in addition that the conditional expectations are
      bounded almost surely by a constant $\Lambda$ such that
      \[\abs{\EE{Y_t|S_t,W_t}}= \abs{\mu_t(S_t, W_t)}\le_{a.s.}\Lambda, \]
      and that the heterogeneity in treatment effects is bounded by a constant $\Psi$, i.e.,
      \[\abs{\tau_t-\tau_s}\le \Psi \]
      for arbitrary $t,s\in\{1,\dots,T\}$. Given the block length $l$ and the burn-in period $b$, define $k=k_1+k_0=\lfloor T/l \rfloor$, and let
      % main.tex 660-673
      Meanwhile, the variance of \smash{$\htau_{\text{DM}}^{(l,b)}$} can be bounded as
      \begin{equation}
      \begin{split}
      \Var{\htau_{\text{DM}}^{(l,b)}}&\le
      \frac{16\Lambda^2}{k}
      +\frac{4\sigma^2}{k(l-b)}
      +\frac{16\Lambda^2\exp\p{-b/t_\mix}}{k(l-b)(1-\exp\p{-1/t_\mix})}
      +\oo\p{\frac{1}{k^2}},
      \end{split}
      \end{equation}
      where the three leading terms in the above bound represent the variance associated with
      the clustered treatment assignment,
      the unpredictable outcome noise,
      and covariance due to carryover effects respectively.
      % main.tex 1652-1674
      \begin{lemm}
      Under the assumptions in Theorem \ref{theo:GATE_mse},
      the variance of $\htau_{\text{DM}}^{(l,b)}$
      can be upper bounded as
      \begin{equation*}
      \begin{split}
      \Var{\htau_{\text{DM}}^{(l,b)}}&\le \frac{16\Lambda^2}{k}+\frac{16\Lambda^2}{k(l-b)}\frac{\exp\p{-b/t_{\rm mix}}}{1-\exp\p{-1/t_{\rm mix}}}\\
      &\qquad\qquad+\frac{4\sigma^2}{k(l-b)}+\oo\p{\frac{1}{k^2(l-b)}}+\oo\p{2^{-k}}.
      \end{split}
      \end{equation*}

      \label{lemm:mse_var}
      \end{lemm}
    inherits: ['Assumption 1', 'Assumption 2']
    depends_on: ['Definition 2']
    readings:
      - choice: 'Theorem 1 and Lemma 12 print different remainders'
        reading: 'Theorem 1 has O(1/k^2); Lemma 12 has O(1/(k^2 (l-b))) + O(2^{-k}), which is no weaker'
        evidence: 'The theorem is said to combine Lemmas 11 and 12'
  - label: 'Corollary 2'
    kind: 'result'
    source: own
    statement: |
      % main.tex 688-700
      \begin{coro}
      Under the conditions of Theorem \ref{theo:GATE_mse}, with the choice that
      \begin{equation}
      l \asymp T^{1/3}\qquad \text{and} \qquad b=0,
      \end{equation}
      $\htau_{\text{DM}}^{(l,b)}$ achieves the error bound
      \begin{equation}
      \EE{\p{\htau_{\text{DM}}^{(l,b)}-\tau_{\GATE}}^2} = \oo\p{T^{-2/3}}.
      \end{equation}
      Furthermore, no regular switchback estimator as given in Definition \ref{defi:switchback} can guarantee
      a faster-than-$\oo\p{ T^{-2/3}}$ rate of convergence in this setting.
      \label{coro:order_combined1}
      \end{coro}
    inherits: ['Assumption 1', 'Assumption 2']
    depends_on: ['Theorem 1, mixing bias', 'Theorem 1, burn-in bias', 'Theorem 1, variance (Lemma 12)']
    readings:
      - choice: 'Asymptotic regime'
        reading: 'T grows with Lambda, sigma, Psi and t_mix fixed'
        evidence: 'Only T and l appear in the rate'
  - label: 'Corollary 3'
    kind: 'result'
    source: own
    statement: |
      % main.tex 702-720
      \begin{coro}
      Under the conditions of Theorem \ref{theo:GATE_mse}, if the treatment effect is sufficiently stable so that
      \begin{equation}
      \abs{\tau_{\FATE}^{(l, b)} - \tau_{\GATE}} = \smallO(\sqrt{\log T\cdot T^{-1}} )
      \label{eq:stable_te}
      \end{equation}
      for the chosen design $(l,b)$,
      then for any bounded constant $C_1>0$, with the choice that
      \begin{equation}
      l= b+C_1 \quad \text{and} \quad b = \frac{t_\mix}{2} \log T,
      \label{eq:choices_filtered}
      \end{equation}
      $\htau_{\text{DM}}^{(l,b)}$ achieves the error bound
      \begin{equation}
      \EE{\p{\htau_{\text{DM}}^{(l,b)}-\tau_\GATE}^2}= \oo\p{ \log T\cdot T^{-1}}.
      \end{equation}
      \label{coro:order_combined2}
      \end{coro}
    inherits: ['Assumption 1', 'Assumption 2']
    depends_on: ['Theorem 1, mixing bias', 'Theorem 1, variance (Lemma 12)']
    readings:
      - choice: 'Integrality of l and b'
        reading: 'l and b are integers; rounding of (t_mix/2) log T is ignored'
        evidence: 'They count periods'
  - label: 'Corollary 7'
    kind: 'result'
    source: own
    statement: |
      % main.tex 1295-1308
      \begin{coro}
      Under the conditions in Theorem \ref{theo:GATE_mse}, with the choice that
      \begin{equation}
      l= {\frac{(4/3)^{1/3}}{(1-e^{-1/t_\mix})^{2/3}}}T^{1/3}\qquad \text{and} \qquad b=0,
      \end{equation}
      $\htau_{\text{DM}}^{(l,b)}$ achieves the error bound
      \begin{equation}
      \EE{\p{\htau_{\text{DM}}^{(l,b)}-\tau_{\GATE}}^2}\le\frac{48^{2/3}\Lambda^2}{(1-e^{-1/t_\mix})^{2/3}}T^{-2/3}+\smallO\p{ T^{-2/3}}
      \end{equation}
      in estimating $\tau_\GATE$.
      Furthermore, no regular switchback estimator as given in Definition \ref{defi:switchback} can guarantee
      a faster-than-$\oo\p{ T^{-2/3}}$ rate of convergence in this setting.
      \label{coro:design}
      \end{coro}
    inherits: ['Assumption 1', 'Assumption 2']
    depends_on: ['Theorem 1, mixing bias', 'Theorem 1, variance (Lemma 12)']
    readings: []
  - label: 'Corollary 8'
    kind: 'result'
    source: own
    statement: |
      % main.tex 1310-1322
      \begin{coro}
      Under the conditions in Theorem \ref{theo:GATE_mse}, for any bounded constant $C_1>0$, with the choice that
      \begin{equation}
      l= b+C_1 \quad \text{and} \quad b=\frac{t_\mix}{2}\log T,
      \end{equation}
      $\htau_{\text{DM}}^{l,b}$ achieves the error bound
      \begin{equation}
      \EE{\p{\htau_{\text{DM}}^{(l,b)}-\tau^{(l,b)}_\FATE}^2}\le
      \p{6\Lambda^2+\frac{2\sigma^2}{C_1}}\cdot t_\mix\cdot \log T\cdot T^{-1} +\smallO\p{ \log T\cdot T^{-1}}
      \end{equation}
      in estimating $\tau^{(l,b)}_\FATE$.
      \label{coro:mse_filtered}
      \end{coro}
    inherits: ['Assumption 1', 'Assumption 2']
    depends_on: ['Theorem 1, mixing bias', 'Theorem 1, variance (Lemma 12)', '§2 estimands']
    readings: []
  - label: 'Corollaries 2 and 7, lower bound'
    kind: 'result'
    source: own
    statement: |
      % main.tex 697-698
      Furthermore, no regular switchback estimator as given in Definition \ref{defi:switchback} can guarantee
      a faster-than-$\oo\p{ T^{-2/3}}$ rate of convergence in this setting.
      % main.tex 1305-1306
      Furthermore, no regular switchback estimator as given in Definition \ref{defi:switchback} can guarantee
      a faster-than-$\oo\p{ T^{-2/3}}$ rate of convergence in this setting.
    inherits: ['Assumption 1', 'Assumption 2']
    depends_on: ['Definition 2']
    readings:
      - choice: 'The class over which no estimator can guarantee the rate'
        reading: 'The regular switchback estimator of Definition 2 for any choice of (l, b), worst case over instances satisfying Theorem 1''s conditions'
        evidence: 'The sentence cites Definition 2; the paper has no proof that would settle it'
  - label: 'Theorem 5, mixing bias'
    kind: 'result'
    source: own
    statement: |
      % main.tex 828-840
      not always be thrown away. Using shorthand $k_{ww'}=\sum_{i=2}^kI(Z_i = w, \, Z_{i-1} = w')$, we then estimate $\tau_{\GATE}$ as
      \begin{equation}
      \label{eq:IPW}
      \begin{split}
      \htau_{\text{BC}}^{(l,b)}=&
      \frac{l-b}{l}
      \htau_{\text{DM}}^{(l,b)}+
      \frac{1}{k_{11}}\sum_{\cb{i: Z_i = Z_{i-1} = 1, i\ge 2}}
      \frac{1}{l}\sum_{t = 1}^b Y_{(i - 1)l + t}\\
      &\qquad\qquad-\frac{1}{k_{00}}\sum_{\cb{i: Z_i = Z_{i-1} = 0, i\ge 2}}
      \frac{1}{l}\sum_{t = 1}^b Y_{(i - 1)l + t}.
      \end{split}
      \end{equation}
      % main.tex 852-856
      \begin{theo}
      Under the assumptions of Theorem \ref{theo:GATE_mse}, the bias of $\htau_{\text{BC}}^{(l,b)}$ can be bounded as
      \begin{equation}
         \abs{\EE{{\htau_{\text{BC}}^{(l,b)}}}-\tau_{\GATE}}\le \frac{4\Lambda}{1-\exp\p{-1/t_\mix}}\cdot\frac{\exp\p{-b/t_{\text{mix}} }}{l}+\oo\p{\frac{1}{k}}.
      \end{equation}
    inherits: ['Assumption 1', 'Assumption 2']
    depends_on: ['Definition 2', '§2 estimands']
    readings: []
  - label: 'Theorem 5, O(1/k) bias'
    kind: 'result'
    source: own
    statement: |
      % main.tex 828-840
      not always be thrown away. Using shorthand $k_{ww'}=\sum_{i=2}^kI(Z_i = w, \, Z_{i-1} = w')$, we then estimate $\tau_{\GATE}$ as
      \begin{equation}
      \label{eq:IPW}
      \begin{split}
      \htau_{\text{BC}}^{(l,b)}=&
      \frac{l-b}{l}
      \htau_{\text{DM}}^{(l,b)}+
      \frac{1}{k_{11}}\sum_{\cb{i: Z_i = Z_{i-1} = 1, i\ge 2}}
      \frac{1}{l}\sum_{t = 1}^b Y_{(i - 1)l + t}\\
      &\qquad\qquad-\frac{1}{k_{00}}\sum_{\cb{i: Z_i = Z_{i-1} = 0, i\ge 2}}
      \frac{1}{l}\sum_{t = 1}^b Y_{(i - 1)l + t}.
      \end{split}
      \end{equation}
      % main.tex 852-856
      \begin{theo}
      Under the assumptions of Theorem \ref{theo:GATE_mse}, the bias of $\htau_{\text{BC}}^{(l,b)}$ can be bounded as
      \begin{equation}
         \abs{\EE{{\htau_{\text{BC}}^{(l,b)}}}-\tau_{\GATE}}\le \frac{4\Lambda}{1-\exp\p{-1/t_\mix}}\cdot\frac{\exp\p{-b/t_{\text{mix}} }}{l}+\oo\p{\frac{1}{k}}.
      \end{equation}
      % main.tex 2490-2510
      Since $\abs{\EE{Y_t|S_t,W_t}}= \abs{\mu_t(S_t, W_t)}\le_{a.s.}\Lambda$,
      \begin{equation}
      \begin{split}
      \abs{\EE{\widetilde{\htau_{\text{BC}}^{(l,b)}}}
      -\EE{\htau_{\text{BC}}^{(l,b)}}}
      \le&\abs{\frac{1}{l}\sum_{t=1}^b
      \EE{\frac{Z_1Z_0Y_t}{k_{11}}
      -\frac{(1-Z_1)(1-Z_0)Y_t}{k_{00}}}}+\oo\p{\frac{1}{k}}\\
      \le&\frac{\Lambda b}{l}
      \left\{
      \EE{\frac{I\{k_{11}>0\}}{k_{11}}}
      +
      \EE{\frac{I\{k_{00}>0\}}{k_{00}}}
      \right\}+\oo\p{\frac{1}{k}}\\
      =&\oo\p{\frac{\Lambda b}{kl}}+\oo\p{\frac{1}{k}}
      =\oo\p{\frac{1}{k}},
      \end{split}
      \end{equation}
      where the last equality follows from that
      $\EE{I\{k_{11}>0\}/k_{11}}=\oo(1/k)$ and
      $\EE{I\{k_{00}>0\}/k_{00}}=\oo(1/k)$, and the $\oo\p{1/k}$ remainder accounts for the events $k_{11}=0$ or $k_{00}=0$.
      % main.tex 2552-2563
      Moreover, uniformly over $i=1,\ldots,k$,
      \begin{equation*}
      \begin{split}
      \EE{\frac{Z_iZ_{i-1}}{k_{11}}}
      &=
      \frac{\EE{Z_iZ_{i-1}}}{\EE{k_{11}}}
      -\frac{\operatorname{Cov}(Z_iZ_{i-1},k_{11})}{\EE{k_{11}}^2}
      +\oo\p{\frac{1}{k^2}}\\
      &=\frac{1}{k}+\oo\p{\frac{1}{k^2}}.
      \end{split}
      \end{equation*}
      Therefore,
    inherits: ['Assumption 1', 'Assumption 2']
    depends_on: ['Theorem 5, mixing bias']
    readings:
      - choice: 'The estimator the proof bounds'
        reading: 'The bound is claimed for the estimator of eq:IPW; the proof adds a block Z_0, bounds that modified estimator, and says the two differ in mean by O(1/k)'
        evidence: 'Start of the proof of Theorem 5'
  - label: 'Theorem 5, variance (Lemma 17)'
    kind: 'result'
    source: own
    statement: |
      % main.tex 857-873
      Meanwhile, the variance of $\htau_{\text{BC}}^{(l,b)}$ can be bounded as
      \begin{equation}
      \begin{split}
      \Var{\htau_{\text{BC}}^{(l,b)}}&\le\frac{88\Lambda^2}{k}+\frac{16\sqrt{2}\Lambda^2\exp\p{-l/t_{\rm mix}}}{kl\p{1-\exp\p{-1/t_{\rm mix}}}}+\frac{8\sigma^2}{kl}+\oo\p{\frac1{k^2}}.
      \end{split}
      \end{equation}
      Furthermore, for any bounded constant $C_2>0$, with the choice that
      \begin{equation}
       l=b+C_2 \quad \text{and} \quad b=\frac{t_{\mix}}{2}\log T
      \end{equation}
      $\htau_{\text{BC}}^{(l,b)}$ achieves the error bound
      \begin{equation}
      \EE{\p{\htau_{\text{BC}}^{(l,b)}-\tau_\GATE}^2}\le 44\Lambda^2t_\mix\cdot \log T\cdot T^{-1} +\smallO\p{ \log T\cdot T^{-1}}
      \end{equation}
      in estimating $\tau_\GATE$.
      \label{theo:IPW_mse}
      \end{theo}
      % main.tex 1809-1819
      \begin{lemm}
      Under the assumptions in Theorem \ref{theo:IPW_mse},
      the variance of ${\htau_{\text{BC}}^{(l,b)}}$ as an estimator of $\tau_{\GATE}$
      can be upper bounded as
      \begin{equation}
      \begin{split}
      \Var{\htau_{\text{BC}}^{(l,b)}}&\le\frac{88\Lambda^2}{k}+\frac{16\sqrt{2}\Lambda^2\exp\p{-l/t_{\rm mix}}}{kl\p{1-\exp\p{-1/t_{\rm mix}}}}+\frac{8\sigma^2}{kl}+\oo\p{\frac1{k^2}}.
      \end{split}
      \end{equation}
      \label{lemm:mse_var_bc}
      \end{lemm}
    inherits: ['Assumption 1', 'Assumption 2']
    depends_on: ['Theorem 5, mixing bias', 'Theorem 5, O(1/k) bias']
    readings: []
  - label: 'Assumption 3'
    kind: 'assumption'
    source: own
    statement: |
      % main.tex 729-752
      notation: For all blocks $i=1,\dots,k$, let
      \begin{equation}
      \label{eq:bY_def}
      \bY_i=\frac{1}{l-b}\sum_{t=b+1}^l Y_{(i-1)l+t},
      \end{equation}
      where as usual $l$ denotes the block length.
      Furthermore,
      for $w = 0, \, 1$, let $\bY_i(w)$
      denote
      the potential outcome that would be observed for block $i$ if its treatment assignment were set to $Z_i=w$
      while holding the rest of the treatment history unchanged.
      We also write
      \begin{equation}
      \label{eq:mu_M_def}
      \bmu_i(w) = \frac{1}{l-b}\sum_{t=b+1}^l\EE[\law_w^{(i-1)l+t}]{Y_{(i-1)l+t}}, \ \ \ \ \bM_i(w) = \EE{\bY_i(w)},
      \end{equation}
      i.e., $\bmu_i(w)$ would be the expectation of $\bY_i$ in a system
      that always receives treatment $w$, and $\bM_i(w)$ is
      the expectation of $\bY_i$ in our switchback given $Z_i = w$.
      We note that, following \eqref{eq:lbfate}, we have
      \begin{equation}
      \label{eq:FATE_recall}
      \tau_{\FATE}^{(l, b)} = \frac{1}{k} \sum_{i = 1}^k \p{\bmu_i(1) - \bmu_i(0)}.
      \end{equation}
      % main.tex 755-772
      \begin{assu}
      \label{assu:mom_limits}
      We consider a regular switchback with $l$ and $b$ chosen such that
      the following limits exist:
      \begin{equation}
      \label{eq:mom_limits}
      \begin{split}
      &\frac{1}{k} \sum_{i = 1}^k \p{\bmu_i(0) - \frac{1}{k} \sum_{j = 1}^k \bmu_j(0)}^2 \rightarrow V_0,\quad\frac{1}{k} \sum_{i = 1}^k \p{\bmu_i(1) - \frac{1}{k} \sum_{j = 1}^k \bmu_j(1)}^2 \rightarrow V_1, \\
      &\frac{1}{k} \sum_{i = 1}^k \p{\bmu_i(1)-\frac{1}{k} \sum_{j = 1}^k \bmu_j(1)}\p{\bmu_i(0)-\frac{1}{k} \sum_{j = 1}^k \bmu_j(0)}
      \rightarrow V_{01}.
      \end{split}
      \end{equation}
      We also assume that the average within-block variance converges to a finite limit:
      \begin{equation}
      \Sigma_{\Delta,k}:=\frac{2}{k}\sum_{i=1}^k\p{\Var{\bY_i(1)}+\Var{\bY_i(0)}}\to \Sigma_{\Delta}
      \label{delta_variances}
      \end{equation}
      \end{assu}
    inherits: ['Assumption 1']
    depends_on: ['§2 estimands']
    readings: []
  - label: 'Assumption 4'
    kind: 'assumption'
    source: own
    statement: |
      % main.tex 892-949
      \begin{assu}
      For $i=1,\dots,k$, let $\bmu_i(w)$ denote average ``pure treatment'' potential outcomes for
      the focal period as in Assumption \ref{assu:mom_limits}, and let
      \begin{equation}
      \label{eq:mub_def}
      \bmu^b_i(w) = \frac{1}{b}\sum_{t=1}^b\EE[\law_w^{(i-1)l+t}]{ Y_{(i-1)l+t}}
      \end{equation}
      denote the analogous quantity for the burn-in periods.
      We assume that the centered second moment of the block-averaged potential outcomes in the burn-in periods ($b$)
      and focal periods ($f$) converge as the number of blocks $k$ gets large,
      \begin{equation}
      \frac{1}{k} \sum_{i = 1}^k
      \begin{pmatrix}
      \bmu^b_i(w) - \frac{1}{k} \sum_{j = 1}^k \bmu^b_j(w) \\
      \bmu_i(w) - \frac{1}{k} \sum_{j = 1}^k \bmu_j(w)
      \end{pmatrix}^{\otimes 2}
      \rightarrow
      \begin{pmatrix}
      V_{w}^b & V_{w}^{bf} \\
      V_{w}^{bf} & V_{w}^{f}
      \end{pmatrix},
      \end{equation}
      for both $w = 0, \, 1$. We also assume that the associated cross-terms converge in the same limit:
      \begin{equation}
      \frac{1}{k} \sum_{i = 1}^k
      \begin{pmatrix}
      \bmu^b_i(0) - \frac{1}{k} \sum_{j = 1}^k \bmu^b_j(0) \\
      \bmu_i(0) - \frac{1}{k} \sum_{j = 1}^k \bmu_j(0)
      \end{pmatrix}
      \begin{pmatrix}
      \bmu^b_i(1) - \frac{1}{k} \sum_{j = 1}^k \bmu^b_j(1) \\
      \bmu_i(1) - \frac{1}{k} \sum_{j = 1}^k \bmu_j(1)
      \end{pmatrix}'
      \rightarrow
      \begin{pmatrix}
      V_{01}^b & V_{01}^{bf} \\
      V_{10}^{bf} & V_{01}^{f}
      \end{pmatrix}.
      \label{eq:clt_var_cross}
      \end{equation}
      Finally, we assume that all cross products between the block-averaged potential outcomes in one block
      and those in the burn-in period of the subsequent block ($s$) also converge,
      \begin{equation}
      \frac{1}{k-1} \sum_{i = 1}^{k-1}
      \begin{pmatrix}
      \bmu^b_i(w) - \frac{1}{k} \sum_{j = 1}^k \bmu^b_j(w) \\
      \bmu_i(w) - \frac{1}{k} \sum_{j = 1}^k \bmu_j(w)
      \end{pmatrix}
      \p{\bmu^b_{i+1}(w') - \frac{1}{k} \sum_{j = 1}^k \bmu^b_j(w')}
      \rightarrow
      \begin{pmatrix}
      V_{ww'}^{bs} \\
      V_{ww'}^{fs}
      \end{pmatrix},
      \end{equation}
      for all pairs $w, \, w' \in \cb{0,1}$.
      \label{assu:cross_limits}
      \end{assu}
    inherits: ['Assumption 1', 'Assumption 3']
    depends_on: []
    readings: []
  - label: 'Theorems 4 and 6 (CLTs)'
    kind: 'result'
    source: own
    statement: |
      % main.tex 774-791
      \begin{theo}
      Under the conditions in Theorem \ref{theo:GATE_mse}, suppose in addition that Assumption \ref{assu:mom_limits} holds,
      that $Y_t$ are
      upper bounded such that $\abs{Y_t}\le \Gamma_0$ for some
      $\Gamma_0<\infty$, and that there exists a constant
      $\sigma_0>0$ such
      that $\Var{\epsilon_t\cond \ff_t}\ge \sigma_0^2$.
      Then provided that we choose the burn-in length $b$ so that $l-b=\oo\p{1}$ and
      \begin{equation}
       k \exp\p{-2b/t_{\text{mix}}} \rightarrow 0,
      \end{equation}
      as $k\to\infty$, we have
      \begin{equation}
      \sqrt{k} \p{\htau_{\text{DM}}^{(l,b)}-\tau_{\FATE}^{(l, b)}} \to_d \nn\p{0, \, V}, \ \ \
      V = V_0 + V_1 +2V_{01} + \Sigma_\Delta.
      \label{eq:clt_var}
      \end{equation}
      \label{theo:clt}
      \end{theo}
      % main.tex 951-979
      \begin{theo}
      Under the assumptions of Theorem \ref{theo:GATE_mse}, suppose in addition
      that $Y_t$ are
      upper bounded such that $\abs{Y_t}\le \Gamma_0$ for some
      $\Gamma_0<\infty$,
      and that Assumption \ref{assu:cross_limits} holds.
      Then provided that we choose $b$ and $l$ so that $l\to\infty$,
      \begin{equation}
      \frac{k}{l^2} \exp\p{-2b/t_{\text{mix}}} \rightarrow 0,
      \end{equation}
      and there exists a constant $\beta\in [0,1]$ such that $b/l\to\beta$
      as $k\to\infty$,
      we have
      \begin{equation}
      \sqrt{k} \p{\htau_{\text{BC}}^{(l,b)}-\tau_{\GATE}} \to_d \nn\p{0, \, \Tilde{V}}
      \end{equation}
      where
      \begin{equation}
      \begin{split}
      \label{eq:clt_var_bc}
      \Tilde{V}
      &= (1-\beta)^2\p{V^f_0+V^f_1+2V^f_{01}}\\
      &\qquad\qquad +\beta^2 \p{3V^b_0+3V^b_1+2V^b_{01}+2V^{bs}_{01}+2V^{bs}_{10}+2V^{bs}_{00}+2V^{bs}_{11}}\\
      &\qquad\qquad +2\beta(1-\beta)
      \p{{V}^{bf}_{0}+{V}^{bf}_{1}+{V}^{bf}_{01}+{V}^{bf}_{10}+{V}^{fs}_{00}+{V}^{fs}_{11}+{V}^{fs}_{01}+{V}^{fs}_{10} }.
      \end{split}
      \end{equation}
      \label{theo:clt_bc}
      \end{theo}
      % main.tex 1692-1707
      \begin{lemm}
      Under the assumptions in Theorem \ref{theo:clt}, the difference-in-means estimator $\htau_{\text{DM}}^{(l,b)}$ can be decomposed as
      \begin{equation}
      \label{eq:decom}
      \htau_{\text{DM}}^{(l,b)}
      = \tau_{\FATE}^{(l, b)} + \Gamma^{(l,b)} + \Delta^{(l,b)} + \oop\p{\frac{e^{-b/t_{\text{mix}}}}{l - b}},
      \end{equation}
      where
      \begin{equation}
      \Gamma^{(l,b)} = \frac{1}{k}\sum_{i=1}^{k}\sqb{\frac{\p{\bmu_i(1) - \frac{1}{k} \sum_{j = 1}^k \bmu_j(1)}Z_i}{k_1/k}-\frac{\p{\bmu_i(0) - \frac{1}{k} \sum_{j = 1}^k \bmu_j(0)}(1-Z_i)}{1-k_1/k}},
      \end{equation}
      \begin{equation}
      \Delta^{(l,b)} = \frac{1}{k}\sum_{i=1}^{k}\sqb{\frac{\cb{\bY_i(1)-\bM_i(1)}Z_i}{k_1/k}-\frac{\cb{\bY_i(0)-\bM_i(0)}(1-Z_i)}{1-k_1/k}}.
      \end{equation}
      \label{lemm:clt_decom}
      \end{lemm}
      % main.tex 1716-1726
      \begin{lemm}
      Under the assumptions in Theorem \ref{theo:clt},  \begin{equation}
      \begin{split}
      \sqrt{k}\Gamma^{(l,b)}+\sqrt{k}\Delta^{(l,b)}
      &=\frac{1}{\sqrt{k}}\sum_{i=1}^k(2Z_i-1)\p{\bmu_i(1)+\bmu_i(0)-\frac{1}{k}\sum_{j=1}^k\{\bmu_j(1)+\bmu_j(0)\}}\\
      &\qquad+\frac{1}{\sqrt{k}}\sum_{i=1}^kD_i+o_P(1),
      \end{split}
      \label{eq:theorem4_decomp}
      \end{equation}
      \label{lemm:decomposition}
      \end{lemm}
      % main.tex 1743-1759
      \begin{lemm}
      Under the assumptions in Theorem \ref{theo:clt},
      \begin{equation}
      \frac{1}{{k}}\sum_{i=1}^k\p{\bmu_i(1)+\bmu_i(0)-\frac{1}{k}\sum_{j=1}^k\{\bmu_j(1)+\bmu_j(0)\}}^2
      \to_p
      \Sigma_\Gamma ,
      \label{eq:clt_moments_Gamma}
      \end{equation}
      and
      \begin{equation}
      \frac{1}{{k}}\sum_{i=1}^k\EE{D_i^2\cond \mathcal F_{(i-1)l+1}, Z}
      \to_p
      \Sigma_\Delta.
      \label{eq:clt_moments_Delta}
      \end{equation}
      \label{lemm:clt_moments}
      \end{lemm}
      % main.tex 1832-1859
      \begin{lemm}
      The bias-corrected difference-in-means estimator $\htau_{\text{BC}}^{(l,b)}$ with burn-in periods can be decomposed as
      \begin{equation}
      \label{eq:decom_bc}
      \htau_{\text{BC}}^{(l,b)}
      = \tau_{\GATE} + \Tilde{\Gamma}^{(l,b)} + \Tilde{\Delta}^{(l,b)} + \oop\p{\frac{1}{k}} + \oop\p{\frac{e^{-b/t_{\text{mix}}}}{l}},
      \end{equation}
      where
      \begin{equation}
      \label{eq:Gamma_bc}
      \begin{split}
      \Tilde{\Gamma}^{(l,b)} &= \frac{l-b}{l}\Gamma^{(l,b)}+
      \frac{b}{kl}\sum_{i=1}^{k}\left[\frac{\p{\bmu^b_i(1) - \frac{1}{k} \sum_{j = 1}^k \bmu^b_j(1)}Z_iZ_{i-1}}{k_{11}/k}\right.\\
      &\qquad\qquad\qquad\qquad\left.
      -\frac{\p{\bmu^b_i(0) - \frac{1}{k} \sum_{j = 1}^k \bmu^b_j(0)}(1-Z_i)(1-Z_{i-1})}{k_{00}/k}\right],
      \end{split}
      \end{equation}
      \begin{equation}
      \label{eq:Delta_bc}
      \begin{split}
      \Tilde{\Delta}^{(l,b)} &= \frac{l-b}{l}\Delta^{(l,b)}+
      \frac{b}{kl}\sum_{i=1}^{k}\left[\frac{\cb{\bY^b_i(1)-\bM^b_i(1)}Z_iZ_{i-1}}{k_{11}/k}\right.\\
      &\qquad\qquad\qquad\qquad\left.
      -\frac{\cb{\bY^b_i(0)-\bM^b_i(0)}(1-Z_i)(1-Z_{i-1})}{k_{00}/k}\right].
      \end{split}
      \end{equation}
      \label{lemm:clt_decom_bc}
      \end{lemm}
      % main.tex 1863-1880
      \begin{lemm}
      Under the assumptions in Theorem \ref{theo:clt_bc}, as $k\to\infty$,
      \begin{equation}
      \label{eq:GammaCLT_bc}
      \sqrt{k}\Tilde{\Gamma}^{(l,b)} \to_d \nn\p{0, \Tilde{\Sigma}_\Gamma},
      \end{equation}
      where
      \begin{equation}
      \begin{split}
      \Tilde{\Sigma}_{\Gamma}
      &= (1-\beta)^2\p{V^f_0+V^f_1+2V^f_{01}}\\
      &\qquad\qquad +\beta^2 \p{3V^b_0+3V^b_1+2V^b_{01}+2V^{bs}_{01}+2V^{bs}_{10}+2V^{bs}_{00}+2V^{bs}_{11}}\\
      &\qquad\qquad +2\beta(1-\beta)
      \p{{V}^{bf}_{0}+{V}^{bf}_{1}+{V}^{bf}_{01}+{V}^{bf}_{10}+{V}^{fs}_{00}+{V}^{fs}_{11}+{V}^{fs}_{01}+{V}^{fs}_{10} }.
      \end{split}
      \end{equation}
      \label{lemm:GammaCLT_bc}
      \end{lemm}
      % main.tex 1885-1893
      \begin{lemm}
      Under the assumptions in Theorem \ref{theo:clt_bc},  as $k\to\infty$,
      \begin{equation}
      \begin{split}
      \sqrt{k}\Tilde{\Delta}^{(l,b)}\to_p 0.
      \end{split}
      \end{equation}
      \label{lemm:Delta_bc}
      \end{lemm}
    inherits: ['Assumption 1', 'Assumption 2', 'Assumption 3', 'Assumption 4']
    depends_on: ['Theorem 1, mixing bias', 'Theorem 5, mixing bias']
    readings:
      - choice: 'Which assumptions each theorem uses'
        reading: 'Theorem 4 and Lemmas 13 to 15 use Assumption 3; Theorem 6 and Lemmas 18 to 20 use Assumption 4 in addition to Assumption 3'
        evidence: 'Theorem 6''s preamble says Assumption 4 is required in addition to Assumption 3'
  - label: 'Lemma 9 and Theorem 10 (jackknife)'
    kind: 'result'
    source: own
    statement: |
      % main.tex 1356-1370
      \begin{algorithm}[t]
      \caption{Jackknife Variance Estimation}
      \label{alg:jackknife}
      \begin{algorithmic}[1]
      \Require $\mathbf{Y}=\{Y_1, Y_2, \ldots, Y_T\}$, $\mathbf{Z}=\{Z_1, Z_2, \ldots, Z_k\}$, $\htau_{\text{DM}}^{(l,b)}$, $(l, b)$
      \State Let $k=\lfloor T/l \rfloor$ be the number of blocks
      \For{$i = 1$ to $k$}
          \State Remove $Y_{(i-1)l+1},\dots,Y_{il}$ and $Z_i$ to obtain $\mathbf{Y}_{-i}$ and $\mathbf{Z}_{-i}$
          \State Calculate $\htau_{\text{DM},-i}^{(l,b)}$ using $\mathbf{Y}_{-i}$ and $\mathbf{Z}_{-i}$ according to equation \eqref{eq:DM}
      \EndFor
      \State Compute the jackknife variance estimator: $\hV_{\text{DM}}^{(l,b)} = (k-1)k^{-1} \sum_{i=1}^{k} (\htau_{\text{DM},-i}^{(l,b)} - \htau_{\text{DM}}^{(l,b)})^2$\\
      \Return $\hV_{\text{DM}}^{(l,b)}$
      \end{algorithmic}
      \end{algorithm}
      % main.tex 1419-1426
      \begin{lemm}
      Define the conservative variance
      \begin{equation}
      \bar V = 2V_0 + 2V_1 + \Sigma_\Delta
      \end{equation}
      Then $\bar V$ is an upper bound on the true asymptotic variance $V$.
      \label{lemm:conservative_variance}
      \end{lemm}
      % main.tex 1430-1435
      \begin{theo}
      Under the conditions of Theorem~\ref{theo:clt},  the block jackknife variance estimator $\hV_{\text{DM}}^{(l,b)}$ defined in Algorithm~\ref{alg:jackknife} satisfies
      $k\hV_{\text{DM}}^{(l,b)} \to_p \bar V$ as $T\to\infty$,
      where $\bar V$ is the conservative variance bound defined in Lemma~\ref{lemm:conservative_variance}.
      \label{theo:variance_estimation}
      \end{theo}
    inherits: ['Assumption 1', 'Assumption 2', 'Assumption 3']
    depends_on: ['Theorems 4 and 6 (CLTs)']
    readings:
      - choice: 'Which jackknife Theorem 10 means'
        reading: 'Algorithm 1 (leave one block out)'
        evidence: 'The theorem cites Algorithm alg:jackknife, although it calls it a block jackknife'
  - label: '§5 numerical experiments'
    kind: 'result'
    source: own
    statement: |
      % main.tex 993-997
      In this section, we show that the asymptotic rates derived in the previous sections
      approximate well the optimal rates that can be achieved by the
      estimators in estimating both the global average treatment effect and the filtered average treatment effect
      in simulations.
    inherits: []
    depends_on: []
    readings: []
symbols:
  - name: '\law_w^t, \law_0^t, \law_1^t'
    meaning: 'macro \law is \mathcal{L}: law of Y_t under the treatment history w; 0 and 1 are the all-control and all-treated histories'
  - name: '\htau, \bY, \bM, \bmu'
    meaning: 'hat tau; wide bars over Y, M and mu'
  - name: '\EE, \Var, \PP'
    meaning: 'expectation, variance, probability, with the optional argument as subscript'
  - name: '\oo, \oop, \smallO, \cond'
    meaning: 'big O, big O in probability, little o, conditioning bar'
  - name: '\GATE, \FATE, \mix'
    meaning: 'upright subscripts GATE, FATE, mix'
  - name: 'k_w, k_{ww''}'
    meaning: 'k_w counts blocks with Z_i = w; k_{ww''} counts i from 2 to k with Z_i = w and Z_{i-1} = w'''
  - name: 'b'
    meaning: 'burn-in length, 0 <= b < l'
```

## Setting as formalized

`Model.lean`, `Design.lean`, `Bias.lean`.

**Model.**
- Periods, blocks and positions are 0-indexed: block `i < k` holds periods `il + s` for `s < l`, and
  the burn-in is `s < b`. The paper's period `(i − 1)l + t`, `t = 1, …, l`, is our `(i − 1, t − 1)`.
- A `Chain` on an arbitrary measurable state space has Markov kernels `P n w` for the transition out of period `n` under
  treatment `w` (Assumption 1, `S_{t+1} ~ P_t^{W_t}(S_t)`) and measurable mean outcomes `μ t s w`.
- `law D w n` is the law of `S_n` given the path `w` and the law `D` of `S_0`. Pre-experiment history
  enters only through `D`.
- `Contraction ρ T` is Assumption 2 in total variation for the kernels of periods `0, …, T − 1`, with
  `ρ = e^{−1/t_mix}`. `tv` is half of Mathlib's `tvDist`.
- `SwitchbackBounded C Λ D D1 D0 k l` is Theorem 1's `|μ_t(S_t, W_t)| ≤ Λ` almost surely, over the
  horizon, under every block assignment and under the two pure histories that define `τ_t`.
- `mu1`, `mu0` are the means under always-treat and always-control histories, from initial laws
  `D1`, `D0`. These are the paper's `L_1^t`, `L_0^t`: the stable effect `τ_t` (Definition 1) is
  defined conditionally on the kernels, and the pure past is summarized by the law of `S_0`. `fate`
  is eq. (lbfate) and `gate` is eq. (estimand_gape).

**Design.**
- `Z : Fin k → Bool` is uniform (i.i.d. Bernoulli(1/2)), and `W_t = Z_{⌊t/l⌋}` (Definition 2).
- `Ez` is the design expectation. The horizon is `T = k l`, as Section 2 assumes (main.tex 369),
  though Definition 2 and Theorem 1 write `⌊T/l⌋`.

**Estimators.**
- Each estimator is linear in `Y`, with self-normalized weights that depend only on `z` (`0/0 = 0`).
  Its expectation is `E_z[Σ_t c_t(z) E[Y_t | W = path z]]`, because the noise has conditional mean
  zero.
- `dmGiven` (eq. DM) and `bcGiven` (eq. IPW) are the estimators' conditional means given `z`, as
  functions of a mean profile.
- Two profiles are used: `mAct` is the experiment's `E[Y_t | W]`, and `mPure` is the pure-history
  mean at the assigned arm. Their difference is the carryover.
- The noise and the joint law of states enter only the variance, which is not formalized.

**Rates.** `Corollaries.lean` bounds the squared bias of the estimator for the chain at each
corollary's design. `Rates.lean` states what Theorem 1's leading terms give for Corollaries 7 and 8,
as inequalities on the transcribed expression `lead c Λ T l = 16Λ²/(c² l²) + 16Λ² l/T` (`b = 0`) and
its analogue for `l = b + C`. No theorem connects those expressions to the variance.

## Claims

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| Assumption 2 ⇒ mixing (proofs of Lemmas 11, 16) | Paths agreeing on `t − m, …, t` give means within `2Λρ^m` | Holds, any initial laws | `Chain.tv_law_le`, `Chain.abs_mean_sub_le` |
| Proof of Lemma 11, per-period step | Gap at 1-indexed position `t` is `≤ 2Λ e^{−(t−1)/t_mix}` | Holds; attained with equality at every `t` of the first block (copy chain) | `abs_mAct_sub_mPure_block`, `per_period_bound_attained`, `copyChain_contraction`; Python: `test_per_period_bound_attained` |
| Proof of Lemma 16, burn-in step | Gap at burn-in position `t` with no switch is `≤ 2Λ e^{−(l+t−1)/t_mix}` | Holds | `abs_mAct_sub_mPure_burnin` |
| Hájek weights | `E[Z_i k/k_1; k_1 ≥ 1] = 1 − 2^{−k}` | Holds | `sum_ind_div_k1`, `sum_ind_div_k0` |
| Thm 1 / Lemma 11, mixing bias | `≤ 4Λ e^{−b/t_mix}/((1 − ρ)(l − b)) + O(2^{−k})` | Holds; sharper `(1 − 2^{−k})4Λρ^b(1 − ρ^{l−b})/((1 − ρ)(l − b)) + 2^{−k}\|τ_FATE\|`, and `O(2^{−k}) ≤ 2Λ 2^{−k}` | `Ez_dm_pure`, `dm_carry_le`, `dm_bias_le`, `dm_bias_le_paper` |
| Thm 1 / Lemma 11, burn-in bias | `\|τ_FATE − τ_GATE\| ≤ Ψ b/l` | Holds (exact double-sum identity) | `gate_eq`, `fate_sub_gate`, `abs_fate_sub_gate_le` |
| Thm 1 / Lemma 12, variance | `≤ 16Λ²/k + 4σ²/(k(l − b)) + 16Λ²ρ^b/(k(l − b)(1 − ρ)) + O(1/k²)` | No gap found; not formalized | Python only: `test_dm_noise_term_exact`, `test_taylor_k_over_k1`, `test_dm_variance_vs_theorem1`, `test_dm_variance_block_alternating` |
| Cor. 2 | `l ≍ T^{1/3}`, `b = 0` ⇒ MSE `= O(T^{−2/3})` | Holds as a consequence of Theorem 1. Squared-bias part proved in Lean; variance part not formalized | `sq_bias_gate_le_rate`; rate algebra: `lead_cube_eq_of_opt` |
| Cor. 7, constant | MSE `≤ 48^{2/3}Λ² c^{−2/3} T^{−2/3} + o` at `l = (4/3)^{1/3}c^{−2/3}T^{1/3}` | **Does not follow from Theorem 1** (`28Λ² l/T ≈ 30.82` there, at best `24 · 2^{1/3} ≈ 30.24`; `48^{2/3}` is the squared bias alone). True by a sharper hand argument (`≈ 7.70`). Squared-bias part proved in Lean | `sq_bias_gate_le_printed`; algebra: `bias_lead_eq_of_four_thirds`, `lead_cube_eq_of_four_thirds`, `bias_cube_eq_of_four_thirds`, `lead_cube_ge`, `lead_cube_eq_of_opt`, `mse_constant_lt_lead` |
| Cors. 2 and 7, lower bound | No regular switchback beats `T^{−2/3}` | **Unproved in the paper** (draft appendix after `\end{document}`); true for `Λ, Ψ > 0`, `0 < ρ < 1` by hand | not formalized; Python: `test_lower_bound_instances` (finite pieces) |
| Cor. 3 | `\|τ_FATE − τ_GATE\| = o(√(log T/T))`, `l = b + C`, `b = (t_mix/2) log T` ⇒ MSE `= O(log T/T)` | Holds as a consequence of Theorem 1. Squared-bias part proved in Lean; variance part not formalized | `sq_bias_gate_le_log_block`; algebra: `leadTerms_le_of_mixing` |
| Cor. 8 | Same design ⇒ MSE for FATE `≤ (6Λ² + 2σ²/C) t_mix log T/T + o` | **`6Λ²` does not follow from Theorem 1**, which gives `8Λ²`. True by a sharper hand argument (`2Λ² + 2σ²/C`). Squared-bias part, `O(1/T)`, proved in Lean | `sq_bias_fate_le_log_block`; algebra: `leadTerms_le_of_mixing`, `leading_at_log_block` |
| Thm 5 / Lemma 16, mixing part | `4Λ e^{−b/t_mix}/((1 − ρ) l)` | Holds: `\|(E τ̂_BC − τ_GATE) − design\| ≤ 4Λρ^b(1 − ρ^l)/((1 − ρ) l)` | `bc_carry_le`, `bc_bias_le`, `bc_bias_le_design` |
| Thm 5 / Lemma 16, `O(1/k)` | Remaining bias | Holds, with `O(1/k) ≤ 78Λ/k`, from `Σ_i \|A_i − 1/k\| ≤ 38/k`. The term is needed: `Θ(1/k)` in the example below (exact computation) | `bc_bias_le_paper`, `abs_bc_design_le`, `sum_abs_bcWeight_sub_le`, `Ez_bc_pure`, `bc_design_eq`, `sum_wb_le`, `sum_wb_flip`, `wb_zero`; Python: `test_sum_abs_weights_le_38_over_k`, `test_theorem5_bias_bound`, `test_bc_design_eq`, `test_bc_weights_not_uniform`, `test_bc_design_bias_order_one_over_k` |
| Thm 5 / Lemma 17, variance; MSE `44Λ² t_mix log T/T` | `Var ≤ 88Λ²/k + …` | No gap found on reading; not formalized. `44Λ²` rests on Lemma 17's `88`; the `88 → 44` arithmetic is checked | `leading_at_log_block`; Python: `test_var_sum_pairs`, `test_log_block_coefficients` |
| Proof of Lemma 19 | `Var Σ Z_i Z_{i−1} = 5k/16 + O(1)` | Holds (exactly `(5k − 2)/16`) | Python: `test_var_sum_pairs` |
| §5.1 random-walk chain | Not claimed to satisfy Assumption 2 | One-step total variation stays 1 from `H = 0` and `H = 20`; contracts over 4 steps | Python: `test_toy_random_walk_has_no_one_step_contraction`, `test_toy_jump_to_zero_contracts` |

**Example for Theorem 5's `O(1/k)`.** Take no carryover, `τ = 2Λ` everywhere except `−2Λ` in block
1's burn-in, `l = 10` and `b = 9`. The bias of the bias-corrected estimator is
`−((l − b)/l) 2^{−k+1}Λ + (b/l) 2Λ(P(k_11 ≥ 1) − (k − 2)/k)`, and `k · bias → 4Λ b/l = 3.6Λ`. The
burn-in weights `A_i = E[1{Z_i = Z_{i−1} = 1}/k_11]` are not uniform: for `k = 4` they are
`(0, 17/96, 7/48, 17/96)`. The first is 0 because block 1 has no predecessor, and the event
`k_11 = 0` has probability `F_{k+2}/2^k ≈ 0.809^k` (Fibonacci). Both are covered by the `O(1/k)`
remainder.

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| All chain results | `μ_t(·, w)` is measurable | the means are integrals | regularity the paper's expressions presuppose |
| Mixing bias, Theorem 5, corollaries | `SwitchbackBounded`: `\|μ_t(S_t, W_t)\| ≤ Λ` a.s. under each block path and under the all-treated and all-control paths | the paper's proof uses the bound under the experiment and under `L_1^t`, `L_0^t` | the paper's `\|μ\| ≤ Λ` a.s., with the laws it refers to written out |
| Mixing bias, Theorem 5, corollaries | arbitrary initial laws `D`, `D1`, `D0` for the experiment and the two pure pasts | they replace conditioning on an infinite past | more general than the paper |
| Mixing bias, Theorem 5, corollaries | contraction only for the kernels of the horizon | the proofs use no others | weaker than the paper's assumption |
| All design results | `T = k l`, `0 < k`, `b < l`, `0/0 = 0` in the estimators | the paper leaves the estimator undefined when an arm is empty | `kl = T` and `b < l` are stated in the paper; the `0/0` convention is implied by its `O(2^{−k})` term |
| Corollary 2 | `a T^{1/3} ≤ l ≤ A T^{1/3}`, `a > 0` | what `l ≍ T^{1/3}` means | stated |
| Corollary 7 | `(1 − ρ)² l³ ≥ (4/3) T` | the printed `l` need not be an integer, so it is rounded up | stated, up to rounding |
| Corollaries 3 and 8 | `(t_mix/2) log T ≤ b ≤ (t_mix/2) log T + 1`, `C₁ = l − b` an integer `≥ 1` | `b` and `l` are integers | stated, up to rounding |

## Upstream search

Searched with `scripts/find-upstream.py -s hu-wager`; the runs are in
`~/data/experiment-lib/logs/upstream-search/2026-12-24-hu-wager.txt`.

- **Total variation bound for means** (used): present, PaperLib
  `Probability/Moments/TvCovariance.lean`,
  `ProbabilityTheory.abs_integral_sub_le_bound_mul_tvDist_of_aestronglyMeasurable`.
  `abs_integral_sub_le` is that theorem in this paper's notation.
- **Contraction along a sequence of kernels** (`Chain.tv_law_le`): partial. PaperLib
  `Probability/MarkovChain/InhomogeneousMixing.lean` has it for finite stochastic matrices
  (`inhomogTransition`, `dobrushinErgodicCoeff`); PaperLib `Probability/MarkovChain/Inhomogeneous.lean`
  has general kernels, but its result tracks changing equilibria under a Doeblin condition; and
  LMLExplore `Probability/Kernel/Dobrushin.lean`
  (`MeasureTheory.tvDist_comp_right_le_dobrushinCoeff_mul`) is the one-step contraction by a
  kernel's Dobrushin coefficient, which here is Assumption 2 itself. The six-line induction over
  periods is proved here.
- **Moments of the no-switch counts and the bound on their self-normalized weights**
  (`sum_abs_bcWeight_sub_le`): absent under the terms `self.?normalized weights?`,
  `Fibonacci|no.?switch`, `switchback`, and `carryover`, which match nothing on these weights
  outside this paper's folder.
- **Popoviciu's inequality** (Lemmas 12 and 17, not formalized): present, Mathlib
  `ProbabilityTheory.variance_le_sq_of_bounded`.
- **Martingale CLT** (Theorem 4, not formalized): present, PaperLib
  `Probability/CentralLimitTheorem/HallHeyde.lean`
  (`tendstoInDistribution_martingale_Icc_of_optQuadVar`). Its hypotheses were not checked against
  the paper's.
- **Dependency-neighbourhood CLT** (Lemma 19, not formalized): present,
  `ExperimentLib/Probability/CentralLimitTheorem/DependencyGraph.lean` and Causalean
  `Mathlib/Probability/SteinMethod/DepGraphCLT.lean`. Hypotheses not checked.
- **Delta method** (Theorems 4 and 6, not formalized): present, PaperLib
  `Statistics/Asymptotic/DeltaMethod.lean`.
- **Block jackknife** (Lemma 9, Theorem 10, not formalized): partial, PaperLib
  `Statistics/Resampling/Jackknife.lean` has the delete-one jackknife only.

## Not formalized

- **Variance bounds (Theorem 1 / Lemma 12; Theorem 5 / Lemma 17).** They need the joint law of
  states, the noise, and second moments of the self-normalized weights. The proofs were read and
  their design-only inputs checked exactly in Python (see Summary).
- **CLTs (Theorems 4 and 6) and their lemmas (13 to 15, 18 to 20).** These are asymptotic:
  the martingale CLT (Theorem 4), a dependency-neighbourhood CLT (Lemma 19), and the delta method.
  The design-only covariance input `Var Σ Z_i Z_{i−1}` checks out in Python. The reviewer checked
  the long covariance display in the proof of Lemma 19 numerically and found it right.
- **The lower bound in Corollaries 2 and 7.** The paper does not prove it; the hand argument is
  in the Summary. Its three instances are finite chains and could be formalized.
- **Jackknife variance estimation (Lemma 9, Theorem 10).** The proof of Theorem 10 and Lemma 20
  were not checked line by line.
- **Section 5's numerical experiments.** Only the two toy chains' transitions were checked. The
  ride-sharing simulator and the tables were not.

## Statement grades

The reviewer back-translated the earlier Lean from the statements alone. The entries below are
updated to the final Lean by the author of the changes; an independent reader then checked the new
and changed statements and agreed with every grade. "E dm" and "E bc" are the design means of the two estimators' conditional means
given `z`; "side result" marks algebra on Theorem 1's transcribed terms and lemmas that the paper
does not state.

```yaml
- alias: "definition1"
  label: "Definition 1"
  grade: "matched"
  back_translation: |
    Any measurable state space; Markov kernels P(n,v) from period n under arm v; measurable mean
    outcomes mu(t,s,v). For any laws D1, D0, tau(t) = (mean of mu at t when S_0 has law D1 and
    every period is treated) minus (the same from D0 with every period control). The infinite
    pure pasts of the paper enter as the two free laws, so the definition covers every past.
- alias: "definition2"
  label: "Definition 2"
  grade: "matched"
  back_translation: |
    For block length l and z in {0,1}^k, W_t = z at block floor(t/l), and control past block
    k-1.
- alias: "definition2_design"
  label: "Definition 2"
  grade: "matched"
  back_translation: |
    The expectation of f(Z) for Z uniform on {0,1}^k, that is, i.i.d. Bernoulli(1/2) blocks.
- alias: "definition2_estimator"
  label: "Definition 2"
  grade: "matched"
  back_translation: |
    For an outcome sequence m: the mean over treated blocks of the focal averages of m, minus
    the mean over control blocks, where the focal periods of block i are il+b to il+l-1, with
    0/0 = 0.
- alias: "assumption2"
  label: "Assumption 2"
  grade: "matched"
  back_translation: |
    For any measurable state space, real rho and horizon T: for every period n below T, arm v
    and probability laws f, g, the total variation distance of f P(n,v) and g P(n,v) is at most
    rho times that of f and g. rho is a free real; the theorems take 0 <= rho < 1.
- alias: "fateEstimand"
  label: "§2 estimands"
  grade: "matched"
  back_translation: |
    For any real sequence tau and naturals k, l, b: fate = sum over blocks i below k and
    positions s from b to l-1 of tau(il+s), divided by k(l-b).
- alias: "gateEstimand"
  label: "§2 estimands"
  grade: "matched"
  back_translation: |
    For any real sequence tau: gate = sum over i below k and s below l of tau(il+s), divided by
    kl.
- alias: "mixing_tv"
  label: "Proofs of Lemmas 11 and 16, mixing step"
  grade: "matched"
  back_translation: |
    For rho >= 0 with the contraction property over T periods: if paths w, w' agree on periods
    n-m to n-1 (m at most n, n at most T), the state laws at n from any two initial probability
    laws are within rho^m in total variation.
- alias: "mixing_mean"
  label: "Proofs of Lemmas 11 and 16, mixing step"
  grade: "regularity"
  back_translation: |
    For rho >= 0 with the contraction property, measurable mu, and |mu_t(S_t, W_t)| at most L
    almost surely under both state laws: if w, w' agree on periods t-m to t (m at most t), the
    mean outcomes at t from any two initial probability laws differ by at most 2 L rho^m.
- alias: "lemma_11_per_period"
  label: "Proof of Lemma 11, per-period step"
  grade: "regularity"
  back_translation: |
    For any measurable state space, Markov kernels and measurable mean outcomes; rho >= 0 such
    that every kernel of the horizon contracts total variation by rho between any two
    probability laws; |mu_t(S_t, W_t)| at most L almost surely under every block path from D,
    the all-treated path from D1, and the all-control path from D0, for any probability laws D,
    D1, D0: for every z, block i and position s below l, at t = il+s the mean under path(z)
    differs from the pure-history mean of the arm Z_i by at most 2 L rho^s.
- alias: "lemma_11_per_period_attained"
  label: "Proof of Lemma 11, per-period step"
  grade: "side result"
  back_translation: |
    For 0 <= rho <= 1 and the two-state copy chain (keep the state with probability rho, else
    move to the current arm; mu = 1 or -1): it contracts with rate rho, |mu| is at most 1, and
    for z treating block 0, started from the control point mass, the gap between the experiment
    mean and the pure-history mean at each s below l in block 0 equals 2 rho^s.
- alias: "lemma_11_copy_chain_contraction"
  label: "Proof of Lemma 11, per-period step"
  grade: "side result"
  back_translation: |
    For 0 <= rho <= 1 the two-state copy chain has the contraction property with rate rho over
    every horizon.
- alias: "lemma_16_burnin"
  label: "Proof of Lemma 16, burn-in step"
  grade: "regularity"
  back_translation: |
    For any measurable state space, Markov kernels and measurable mean outcomes; rho >= 0 such
    that every kernel of the horizon contracts total variation by rho between any two
    probability laws; |mu_t(S_t, W_t)| at most L almost surely under every block path from D,
    the all-treated path from D1, and the all-control path from D0, for any probability laws D,
    D1, D0: if 1 <= i and Z_i = Z_(i-1) = v, then at every s below l the experiment mean at il+s
    differs from the pure-history mean by at most 2 L rho^(l+s).
- alias: "lemma_11_hajek_treated"
  label: "Proof of Lemma 11, Hájek weights"
  grade: "matched"
  back_translation: |
    For k >= 1 and each block i below k: the sum over z in {0,1}^k of 1{z_i = 1}/k_1 equals (2^k
    - 1)/k.
- alias: "lemma_11_hajek_control"
  label: "Proof of Lemma 11, Hájek weights"
  grade: "matched"
  back_translation: |
    For k >= 1 and each block i below k: the sum over z in {0,1}^k of 1{z_i = 0}/k_0 equals (2^k
    - 1)/k.
- alias: "thm_1_no_carryover"
  label: "Theorem 1, mixing bias"
  grade: "side result"
  back_translation: |
    For k >= 1 and b below l: the design mean of the difference in means applied to the
    pure-history means equals (1 - 2^-k) fate(tau).
- alias: "thm_1_carry"
  label: "Theorem 1, mixing bias"
  grade: "side result"
  back_translation: |
    For any measurable state space, Markov kernels and measurable mean outcomes; rho >= 0 such
    that every kernel of the horizon contracts total variation by rho between any two
    probability laws; |mu_t(S_t, W_t)| at most L almost surely under every block path from D,
    the all-treated path from D1, and the all-control path from D0, for any probability laws D,
    D1, D0: for k >= 1 and b below l, the design means of the difference in means on the
    experiment means and on the pure-history means differ by at most (1 - 2^-k) 4 L (sum of
    rho^s for s from b to l-1)/(l-b).
- alias: "thm_1_bias"
  label: "Theorem 1, mixing bias"
  grade: "regularity"
  back_translation: |
    For any measurable state space, Markov kernels and measurable mean outcomes; rho >= 0 such
    that every kernel of the horizon contracts total variation by rho between any two
    probability laws; |mu_t(S_t, W_t)| at most L almost surely under every block path from D,
    the all-treated path from D1, and the all-control path from D0, for any probability laws D,
    D1, D0: for rho below 1, k >= 1 and b below l, |E dm - fate| is at most (1 - 2^-k) 4 L rho^b
    (1 - rho^(l-b)) / ((1-rho)(l-b)) + 2^-k |fate|, where E dm is the design mean of the
    estimator's conditional mean given z.
- alias: "thm_1_bias_paper"
  label: "Theorem 1, mixing bias"
  grade: "regularity"
  back_translation: |
    For any measurable state space, Markov kernels and measurable mean outcomes; rho >= 0 such
    that every kernel of the horizon contracts total variation by rho between any two
    probability laws; |mu_t(S_t, W_t)| at most L almost surely under every block path from D,
    the all-treated path from D1, and the all-control path from D0, for any probability laws D,
    D1, D0: for rho below 1, k >= 1 and b below l, |E dm - fate| is at most 4 L rho^b /
    ((1-rho)(l-b)) + 2 L 2^-k.
- alias: "thm_1_gate_eq"
  label: "Theorem 1, burn-in bias"
  grade: "side result"
  back_translation: |
    For any sequence tau, k >= 1 and b below l: gate = ((l-b)/l) fate + (sum over blocks and
    burn-in positions of tau)/(kl).
- alias: "thm_1_fate_sub_gate"
  label: "Theorem 1, burn-in bias"
  grade: "side result"
  back_translation: |
    For any tau, k >= 1 and b below l: fate - gate = the sum over blocks i, burn-in positions s
    and focal positions s' of tau(il+s') - tau(il+s), divided by k l (l-b).
- alias: "thm_1_burnin"
  label: "Theorem 1, burn-in bias"
  grade: "matched"
  back_translation: |
    For any sequence tau, k >= 1, b below l and Psi with |tau(t) - tau(t')| at most Psi for all
    t, t' below kl: |fate - gate| is at most Psi b / l.
- alias: "cor_2_sq_bias"
  label: "Corollary 2"
  grade: "weaker"
  back_translation: |
    For any measurable state space, Markov kernels and measurable mean outcomes; rho >= 0 such
    that every kernel of the horizon contracts total variation by rho between any two
    probability laws; |mu_t(S_t, W_t)| at most L almost surely under every block path from D,
    the all-treated path from D1, and the all-control path from D0, for any probability laws D,
    D1, D0: with b = 0, rho below 1, T = kl, a > 0 and a T^(1/3) <= l <= A T^(1/3), (E dm -
    gate)^2 is at most (4L/((1-rho)a) + 2LA)^2 T^(-2/3). Only the squared bias; the paper bounds
    the mean squared error.
- alias: "cor_2_rate"
  label: "Corollary 2"
  grade: "side result"
  back_translation: |
    For c, T, l positive with c^2 l^3 = 2T and any L, the hand-defined expression lead = 16
    L^2/(c^2 l^2) + 16 L^2 l/T equals 24 L^2 l/T, and lead^3 = 27648 L^6/(c^2 T^2). No chain,
    estimator or mean squared error appears.
- alias: "cor_7_sq_bias"
  label: "Corollary 7"
  grade: "weaker"
  back_translation: |
    For any measurable state space, Markov kernels and measurable mean outcomes; rho >= 0 such
    that every kernel of the horizon contracts total variation by rho between any two
    probability laws; |mu_t(S_t, W_t)| at most L almost surely under every block path from D,
    the all-treated path from D1, and the all-control path from D0, for any probability laws D,
    D1, D0: with b = 0, rho below 1, T = kl and (1-rho)^2 l^3 >= (4/3) T, (E dm - gate)^2 is at
    most (sqrt(48^(2/3) L^2 (1-rho)^(-2/3) T^(-2/3)) + 2 L 2^-k)^2. Only the squared bias; the
    paper bounds the mean squared error.
- alias: "cor_7_at_paper_l"
  label: "Corollary 7"
  grade: "side result"
  back_translation: |
    For c, T, l positive with c^2 l^3 = (4/3) T: 16 L^2/(c^2 l^2) = 12 L^2 l/T and the
    expression lead = 28 L^2 l/T. Algebra only.
- alias: "cor_7_at_paper_l_cube"
  label: "Corollary 7"
  grade: "side result"
  back_translation: |
    For c, T, l positive with c^2 l^3 = (4/3) T: lead^3 = (87808/3) L^6/(c^2 T^2). Algebra only.
- alias: "cor_7_bias_only"
  label: "Corollary 7"
  grade: "side result"
  back_translation: |
    For c, T, l positive with c^2 l^3 = (4/3) T: (16 L^2/(c^2 l^2))^3 = 2304 L^6/(c^2 T^2).
    Algebra only.
- alias: "cor_7_lead_ge"
  label: "Corollary 7"
  grade: "side result"
  back_translation: |
    For c, T, l positive and any L: the hand-defined expression lead has lead^3 at least 27648
    L^6/(c^2 T^2).
- alias: "cor_7_lead_opt"
  label: "Corollary 7"
  grade: "side result"
  back_translation: |
    For c, T, l positive with c^2 l^3 = 2T: lead = 24 L^2 l/T and lead^3 = 27648 L^6/(c^2 T^2).
    The same declaration as cor_2_rate.
- alias: "cor_7_constant_below"
  label: "Corollary 7"
  grade: "side result"
  back_translation: |
    For c, T, l positive and L nonzero: 48^(2/3) L^2 (c^2 T^2)^(-1/3) is strictly less than the
    hand-defined expression lead. It says nothing about the mean squared error.
- alias: "cor_3_sq_bias"
  label: "Corollary 3"
  grade: "weaker"
  back_translation: |
    For any measurable state space, Markov kernels and measurable mean outcomes; rho >= 0 such
    that every kernel of the horizon contracts total variation by rho between any two
    probability laws; |mu_t(S_t, W_t)| at most L almost surely under every block path from D,
    the all-treated path from D1, and the all-control path from D0, for any probability laws D,
    D1, D0: with t > 0, rho = exp(-1/t), l = b + C for an integer C >= 1, T = kl and (t/2) log T
    <= b <= (t/2) log T + 1, (E dm - gate)^2 is at most (K/sqrt(T) + |fate - gate|)^2 with K =
    4L/((1-rho)C) + 2L(t+C+1). Only the squared bias; the paper bounds the mean squared error.
- alias: "cor_3_bound"
  label: "Corollary 3"
  grade: "side result"
  back_translation: |
    For rho below 1, C positive, real L and sigma, k >= 1 and natural b with rho^(2b) k (b+C) at
    most 1, and T = k(b+C): (4 L rho^b/((1-rho)C))^2 + 16 L^2/k + 4 sigma^2/(kC) + 16 L^2
    rho^b/(kC(1-rho)) is at most (16 L^2 + 4 sigma^2/C)(b+C)/T + 16 L^2/((1-rho)^2 C^2 T) + 16
    L^2 rho^b (b+C)/((1-rho) C T). An inequality between typed-in expressions; no estimator or
    mean squared error appears.
- alias: "cor_8_sq_bias"
  label: "Corollary 8"
  grade: "weaker"
  back_translation: |
    For any measurable state space, Markov kernels and measurable mean outcomes; rho >= 0 such
    that every kernel of the horizon contracts total variation by rho between any two
    probability laws; |mu_t(S_t, W_t)| at most L almost surely under every block path from D,
    the all-treated path from D1, and the all-control path from D0, for any probability laws D,
    D1, D0: with t > 0, rho = exp(-1/t), l = b + C for an integer C >= 1, T = kl and (t/2) log T
    <= b <= (t/2) log T + 1, (E dm - fate)^2 is at most K^2/T with K = 4L/((1-rho)C) +
    2L(t+C+1). Only the squared bias; the paper bounds the mean squared error.
- alias: "cor_8_bound"
  label: "Corollary 8"
  grade: "side result"
  back_translation: |
    For rho below 1, C positive, real L and sigma, k >= 1 and natural b with rho^(2b) k (b+C) at
    most 1, and T = k(b+C): (4 L rho^b/((1-rho)C))^2 + 16 L^2/k + 4 sigma^2/(kC) + 16 L^2
    rho^b/(kC(1-rho)) is at most (16 L^2 + 4 sigma^2/C)(b+C)/T + 16 L^2/((1-rho)^2 C^2 T) + 16
    L^2 rho^b (b+C)/((1-rho) C T). An inequality between typed-in expressions; no estimator or
    mean squared error appears. The same declaration as cor_3_bound.
- alias: "cor_8_coefficient"
  label: "Corollary 8"
  grade: "side result"
  back_translation: |
    For all reals a, L, t, G, C, T: a L^2 (t G/2 + C)/T = (a/2) L^2 t G/T + a L^2 C/T. A ring
    identity.
- alias: "thm_5_bias_paper"
  label: "Theorem 5, mixing bias"
  grade: "regularity"
  back_translation: |
    For any measurable state space, Markov kernels and measurable mean outcomes; rho >= 0 such
    that every kernel of the horizon contracts total variation by rho between any two
    probability laws; |mu_t(S_t, W_t)| at most L almost surely under every block path from D,
    the all-treated path from D1, and the all-control path from D0, for any probability laws D,
    D1, D0: for rho below 1, k >= 1 and b below l, |E bc - gate| is at most 4 L rho^b/((1-rho)
    l) + 78 L/k, where E bc is the design mean of the bias-corrected estimator's conditional
    mean given z.
- alias: "thm_5_carry"
  label: "Theorem 5, mixing bias"
  grade: "side result"
  back_translation: |
    For any measurable state space, Markov kernels and measurable mean outcomes; rho >= 0 such
    that every kernel of the horizon contracts total variation by rho between any two
    probability laws; |mu_t(S_t, W_t)| at most L almost surely under every block path from D,
    the all-treated path from D1, and the all-control path from D0, for any probability laws D,
    D1, D0: for k >= 1 and b below l, the design means of the bias-corrected estimator on the
    experiment means and on the pure-history means differ by at most 4 L (sum of rho^s for s
    from b to l-1 plus sum of rho^(l+s) for s below b)/l.
- alias: "thm_5_bias"
  label: "Theorem 5, mixing bias"
  grade: "side result"
  back_translation: |
    For any measurable state space, Markov kernels and measurable mean outcomes; rho >= 0 such
    that every kernel of the horizon contracts total variation by rho between any two
    probability laws; |mu_t(S_t, W_t)| at most L almost surely under every block path from D,
    the all-treated path from D1, and the all-control path from D0, for any probability laws D,
    D1, D0: for rho below 1, k >= 1 and b below l, |(E bc(act) - gate) - (E bc(pure) - gate)| is
    at most 4 L rho^b (1 - rho^l)/((1-rho) l). The gate cancels, so this bounds only the
    carryover part.
- alias: "thm_5_bias_design"
  label: "Theorem 5, mixing bias"
  grade: "side result"
  back_translation: |
    For any measurable state space, Markov kernels and measurable mean outcomes; rho >= 0 such
    that every kernel of the horizon contracts total variation by rho between any two
    probability laws; |mu_t(S_t, W_t)| at most L almost surely under every block path from D,
    the all-treated path from D1, and the all-control path from D0, for any probability laws D,
    D1, D0: for rho below 1, k >= 1 and b below l, |E bc(act) - gate| is at most 4 L
    rho^b/((1-rho) l) + |E bc(pure) - gate|. The second term is left as it is.
- alias: "thm_5_design_le"
  label: "Theorem 5, O(1/k) bias"
  grade: "regularity"
  back_translation: |
    For measurable mu with |mu_t(S_t, W_t)| at most L almost surely under every block path from
    D, the all-treated path from D1 and the all-control path from D0, k >= 1 and b below l: |E
    bc(pure) - gate| is at most 78 L/k. No mixing is assumed.
- alias: "thm_5_weights_sum"
  label: "Theorem 5, O(1/k) bias"
  grade: "side result"
  back_translation: |
    For k >= 1: the sum over blocks i of |A_i - 1/k| is at most 38/k, where A_i is the design
    mean of 1{i >= 1, Z_i = Z_(i-1) = 1}/k_11 (0/0 = 0).
- alias: "thm_5_no_carryover"
  label: "Theorem 5, O(1/k) bias"
  grade: "side result"
  back_translation: |
    Any measurable state space; kernels P(n,v) from period n under arm v; mean outcomes
    mu(t,s,v). For k >= 1 and b below l: E bc(pure) = ((l-b)/l)(1 - 2^-k) fate + (1/l) sum over
    blocks i of A_i times the burn-in sum of tau, where A_i is the design mean of 1{i >= 1, Z_i
    = Z_(i-1) = 1}/k_11.
- alias: "thm_5_design_eq"
  label: "Theorem 5, O(1/k) bias"
  grade: "side result"
  back_translation: |
    For k >= 1 and b below l: E bc(pure) - gate = -((l-b)/l) 2^-k fate + (1/l) sum over i of
    (A_i - 1/k) times the burn-in sum of tau over block i.
- alias: "thm_5_weights_le"
  label: "Theorem 5, O(1/k) bias"
  grade: "side result"
  back_translation: |
    For each arm v and assignment z, the burn-in weights 1{i >= 1, Z_i = Z_(i-1) = v}/k_vv sum
    over i to at most 1.
- alias: "thm_5_weights_flip"
  label: "Theorem 5, O(1/k) bias"
  grade: "side result"
  back_translation: |
    For each block i, the sum over all z of the control burn-in weight equals that of the
    treated burn-in weight.
- alias: "thm_5_weight_zero"
  label: "Theorem 5, O(1/k) bias"
  grade: "side result"
  back_translation: |
    For k >= 1, block 0 has burn-in weight zero for every arm and assignment.
```

## Proof sketches

```yaml
- label: "Definition 1"
  sketch: |
    A definition, `Chain.tau`: the difference of `Chain.mu1` and `Chain.mu0`, the means
    `Chain.mean` along the all-treated and all-control paths. Where the paper conditions on an
    infinite past, the Lean takes the law of `S_0` as a free argument (`D1`, `D0`), so every
    later theorem holds for any choice of the two initial laws. Nothing is proved.
- label: "Definition 2"
  sketch: |
    A definition, `path`: `W_t = Z_{⌊t/l⌋}`, with control past the last block. The randomization
    is `Ez`, which averages uniformly over `Fin k → Bool`, which makes the block assignments
    i.i.d. Bernoulli(1/2). `path_block` records that `W_{il+s} = Z_i` for `s < l`. The estimator
    is `dmGiven`, a function of the block assignment and an outcome sequence.
- label: "Assumption 2"
  sketch: |
    A definition, `Chain.Contraction`: every one-step kernel of the horizon contracts the total
    variation `tv` (half of Mathlib's `tvDist`) between two probability measures on the state
    space by the factor `ρ`. The condition `0 ≤ ρ < 1`, and `ρ = e^{−1/t_mix}`, are imposed by
    the theorems that use it, not by the definition.
- label: "§2 estimands"
  sketch: |
    Definitions, `fate` and `gate`: averages of an arbitrary sequence `τ` over the focal
    positions `b, …, l − 1` of the `k` blocks, and over all `kl` periods. The theorems apply
    them to `Chain.tau`.
- label: "Proofs of Lemmas 11 and 16, mixing step"
  sketch: |
    `Chain.tv_law_le` is an induction on the number `m` of shared kernels. At `m = 0` two
    probability measures are within total variation 1; each further common period applies
    `Chain.Contraction` once and multiplies the bound by `ρ`. `Chain.abs_mean_sub_le` then
    bounds the difference of two integrals of `μ_t`, with `|μ| ≤ Λ` almost surely under both
    laws, by `2Λ` times the total variation (`abs_integral_sub_le`, from PaperLib).
- label: "Proof of Lemma 11, per-period step"
  sketch: |
    In block `i` the path has been constant at `Z_i` for `s` periods at position `s`, so it
    agrees there with the pure path of arm `Z_i`; `abs_mean_sub_le` gives `2Λρ^s`
    (`abs_mAct_sub_mPure_block`). Sharpness uses the copy chain, which keeps its state with
    probability `ρ` and otherwise moves it to the current treatment: and one step sends the mean
    outcome `m` to `ρm + (1 − ρ)μ(w)` (`integral_copyKernel_comp`). Under treatment the starting
    state therefore keeps weight `ρ^s` (`copyChain_mean`), and starting from control instead of
    treated leaves a gap of exactly `2ρ^s` with `Λ = 1` (`per_period_bound_attained`). The copy
    chain contracts total variation by exactly `ρ` (`copyChain_contraction`).
- label: "Proof of Lemma 16, burn-in step"
  sketch: |
    If block `i ≥ 1` and its predecessor have the same assignment, then at position `s` the path
    has been constant for `l + s` periods. The same mixing bound for means then gives
    `2Λρ^{l+s}` (`abs_mAct_sub_mPure_burnin`). It holds at every position of the block, not only
    in the burn-in.
- label: "Proof of Lemma 11, Hájek weights"
  sketch: |
    Swapping two block labels preserves `k_1`, so `Σ_z 1{Z_i = 1}/k_1` is the same for every
    block (`sum_ind_div_k1_eq`). Summed over the blocks it counts the assignments with at least
    one treated block, `2^k − 1`; dividing by `k` gives `sum_ind_div_k1`. Flipping every label
    gives the control identity (`sum_ind_div_k0`).
- label: "Theorem 1, mixing bias"
  sketch: |
    Each estimator is represented by its conditional mean given the assignment, linear in a mean
    profile. With the pure-history profile, the Hájek identity gives `E = (1 − 2^{−k}) τ_FATE`
    exactly (`Ez_dm_pure`). The difference from the experiment's profile is bounded focal period
    by focal period by `2Λρ^s` times the absolute weight, whose design mean is `2(1 − 2^{−k})/k`
    (`abs_mAct_sub_mPure_block`, `sum_abs_wDM`), giving `dm_carry_le`. Summing the geometric
    series and adding the `2^{−k} τ_FATE` shortfall gives `dm_bias_le`, and `|τ_t| ≤ 2Λ` gives
    the paper's form (`dm_bias_le_paper`). Unlike the paper, no constant is left in an
    `O(2^{−k})` term.
- label: "Theorem 1, burn-in bias"
  sketch: |
    Splitting each block's sum at `b` writes `τ_GATE` as `((l − b)/l) τ_FATE` plus the burn-in
    sum over `kl` (`gate_eq`). Rearranging, `τ_FATE − τ_GATE` is the sum over blocks, burn-in
    periods `s`, and focal periods `s'` of `τ_{s'} − τ_s`, divided by `kl(l − b)`
    (`fate_sub_gate`). Each term is at most `Ψ` and there are `kb(l − b)` of them, which gives
    `Ψb/l` (`abs_fate_sub_gate_le`).
- label: "Corollary 2"
  sketch: |
    The squared bias is bounded for the chain. At `b = 0`, `τ_FATE = τ_GATE` and Theorem 1 gives
    a bias of at most `4Λ/((1 − ρ)l) + 2Λ2^{−k}` (`abs_bias_gate_zero_le`). The first term is at
    most a constant times `T^{−1/3}` because `l ≥ aT^{1/3}`; the second because `2^{−k} ≤ 1/k =
    l/T ≤ AT^{−2/3}`. Squaring gives `sq_bias_gate_le_rate`. The variance part is not proved.
    Separately, `lead_cube_eq_of_opt` computes Theorem 1's transcribed leading terms at `c² l³ =
    2T`: they equal `24Λ² l/T`.
- label: "Corollary 7"
  sketch: |
    The squared bias at `b = 0` starts from the same bound. The condition `(1 − ρ)² l³ ≥ (4/3)T`
    gives `(4Λ/((1 − ρ)l))⁶ ≤ 2304Λ⁶/((1 − ρ)²T²)`, which is the cube of the printed bound
    `48^{2/3}Λ²(1 − ρ)^{−2/3}T^{−2/3}`; so the squared leading bias is at most the printed bound
    (`sq_bias_gate_le_printed`). The variance part is not proved. The other statements concern
    `lead`, Theorem 1's transcribed leading terms. AM-GM gives `lead³ ≥ 27648Λ⁶/(c²T²)` for
    every `l` (`lead_cube_ge`), with equality at `c² l³ = 2T`; at the printed `l`, substitution
    gives squared bias `12Λ² l/T` and `lead = 28Λ² l/T`. Comparing cubes shows `lead` exceeds
    the printed constant at every `l` when `Λ ≠ 0` (`mse_constant_lt_lead`). This shows that
    Theorem 1 does not imply the constant, not that the constant is false.
- label: "Corollary 3"
  sketch: |
    `sq_bias_gate_le_log_block` adds `|τ_FATE − τ_GATE|` to the bias bound of Corollary 8 by the
    triangle inequality and squares. The variance part is not proved. Separately,
    `leadTerms_le_of_mixing` adds Theorem 1's four transcribed leading terms at `l = b + C` with
    `ρ^{2b} k l ≤ 1`: the squared bias is at most `16Λ²/((1 − ρ)²C²T)` by the hypothesis, and
    the other three terms are rewritten with `T = kl`.
- label: "Corollary 8"
  sketch: |
    For the squared bias, `b ≥ (t_mix/2) log T` gives `ρ^b ≤ T^{−1/2}`, so Theorem 1's mixing
    bias is at most `4Λ/((1 − ρ)C₁)` times `T^{−1/2}`. The remainder `2Λ2^{−k}` is at most `2Λ
    l/T`, and `log T ≤ 2√T` gives `l ≤ (t_mix + C₁ + 1)√T` (`abs_bias_fate_le_log_block`).
    Squaring gives `K²/T` (`sq_bias_fate_le_log_block`). The variance part is not proved.
    Separately, `leadTerms_le_of_mixing` bounds Theorem 1's transcribed leading terms by `(16Λ²
    + 4σ²/C) l/T` plus smaller terms, and `leading_at_log_block` is a ring identity turning
    `16Λ²` into `8Λ²`, not the printed `6Λ²`. These are upper bounds, so they do not show that
    `6Λ²` is false.
- label: "Theorem 5, mixing bias"
  sketch: |
    The estimator's conditional mean is `((l − b)/l)` times the difference in means plus a
    burn-in part with self-normalized weights. The focal part is bounded as in Theorem 1. In the
    burn-in part a block carries weight only if its predecessor had the same assignment, so the
    gap is at most `2Λρ^{l+s}` (`abs_mAct_sub_mPure_burnin`), and the treated and control
    weights each sum to at most one (`sum_wb_le`). This gives `bc_carry_le`; the two geometric
    series combine to `ρ^b(1 − ρ^l)/(1 − ρ)` (`bc_bias_le`), and the triangle inequality gives
    `bc_bias_le_design`. Adding the bound on the bias without carryover (next label) gives the
    printed form, `bc_bias_le_paper`.
- label: "Theorem 5, O(1/k) bias"
  sketch: |
    With the pure-history profile, the focal part has mean `(1 − 2^{−k}) τ_FATE` by
    `Ez_dm_pure`. In the burn-in part, flipping every label shows treated and control weights
    have the same design mean `A_i` (`sum_wb_flip`), so the expectation is a weighted sum of the
    burn-in effects (`Ez_bc_pure`). Subtracting `gate_eq` gives the exact design bias
    (`bc_design_eq`). The first block has `A_0 = 0` (`wb_zero`). It remains to bound `Σ_i |A_i −
    1/k|`. With `m = E k_{11} = (k − 1)/4` and `q_i = 1{Z_i = Z_{i−1} = 1}`, `m² q_i/k_{11} =
    q_i(2m − k_{11}) + (q_i/k_{11})(k_{11} − m)²` exactly (`sq_mul_wb`). In expectation the
    first term is `m/4 − Cov(q_i, k_{11})`, and the covariance is at most `9/16` because only
    the blocks `i − 1`, `i`, `i + 1` contribute (`abs_covSum_le`). Summed over `i`, the second
    term is at most `Var k_{11}`, the sum of the same covariances (`Ez_kww_sub_sq`). So `Σ_{i≥1}
    |A_i − 1/(k − 1)| ≤ 18/(k − 1)`, and the first block and the change from `1/(k − 1)` to
    `1/k` cost `1/k` each (`sum_abs_bcWeight_sub_le`). With `|τ_t| ≤ 2Λ` this gives `78Λ/k`
    (`abs_bc_design_le`). The paper expands the ratio instead and leaves the constant in
    `O(1/k)`.
```
