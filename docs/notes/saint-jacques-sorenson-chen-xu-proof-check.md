# Proof check: Saint-Jacques, Sorenson, Chen, and Xu, "A Method for Measuring Network Effects of One-to-One Communication Features in Online A/B Tests" (arXiv:1903.08766v1)

Source: arXiv:1903.08766v1 (20 March 2019, the only version), LaTeX source in
`~/data/experiment-lib/papers/1903.08766/src/main.tex`, licence arXiv non-exclusive distribution
licence 1.0 (`formalPapers := .ineligible`).

Read from: LaTeX source

Lean: `ExperimentLib/Papers/SaintJacquesSorensonChenXu/` (setting, the lift model, and
`Paper.lean`), with the general edge-class expectations in
`ExperimentLib/Core/Dyadic/EdgeClasses.lean`. Mirror test:
`tests/test_exact_saint_jacques_sorenson_chen_xu.py`.

## Summary

The paper classifies the messages of a Bernoulli(`p`) experiment by the arms of sender and
recipient (TT, TC, CT, CC), normalizes each class total by its expected share of pairs, and uses
the normalized totals to identify the total effect of rolling a messaging feature out to everyone
(equation (17)) and a response rate `α` (equations (18) and (19)). An appendix model with an
instant lift `q_1` on treated-to-treated messages, `q_2` on treated-to-control messages, and a
response rate `α` gives two approximations from the usual send and receive lifts
(Propositions 1 and 2). It has two propositions and no theorems; the rest is numbered displays.

What holds. Under a placebo, the four class totals have Bernoulli expectations `p^2 S`,
`p(1-p) S`, `p(1-p) S`, and `(1-p)^2 S`, with `S` the total over ordered pairs `i ≠ j`, so the
normalizations of equations (7), (11), and (14) are exact; the no-response contrast (12) and the
perfect-affinity pattern (13) hold in expectation under the conditions the paper describes. The
identification of the total effect (17) and of `α` (19) is exact in expectation once the ramp
invariance (16) is read for normalized totals. In the appendix model the closed forms of the send
and receive lifts are as printed up to the slips below, and Proposition 1's approximation holds
to first order in `q_2` with remainder `O(q_2^2)`, once `u` is defined the way its proof uses it.
The §1 stylized example (an A/B test that measures zero when the true effect is `M`) is exact.

What is wrong, most severe first (all verified in Lean and in the mirror test unless marked):

1. **Proposition 2's limit is wrong** (moderate). To first order the ratio of the receive lift to
   the send lift is `(α + pu(1+α))/(1 + pu(1+α))`, not the printed `(α + puα)/(1 + puα)`. At
   `p = 1/2`, `α = 0`, `u = 1` the true limit is `1/3` and the printed one is `0`. The conclusion
   the paper draws (the ratio approximates `α` when affinity is small) survives: both expressions
   equal `α` at `u = 0`.
2. **Equation (21) is wrong as printed** (moderate). It reads
   `M_TT^1 = q_1/(1-α) M_TT^0 = q_1/(1-α) p^2/(1-p^2) M_CC^1`; in the paper's own model
   `M_TT^1 = (1 + q_1/(1-α)) M_TT^0` and `M_TT^0 = p^2/(1-p)^2 M_CC`. The baseline term is missing
   and `(1-p)^2` is printed as `1-p^2`. At `p = 1/2`, `α = 0`, `q_1 = 1`, and baseline `C = 1`,
   the model has `M_TT = 1/2` and the printed right side is `1/12`. This is the "Element corrected
   lift" the deployed service reports (§7.1.2); the reported values are plausible, so the
   implementation probably uses the right formula.
3. **The §3 affinity contrast is not zero under no affinity** (moderate). The paper says
   `((1-p)^2/p^2) E(M_TT) - ((1-p)/(2p)) E(M_TC + M_CT)` "should be equal to zero" when treated
   members show no preference for treated recipients. In the paper's own model with no affinity
   (`q_1 = q_2 = q`) the contrast equals `(1-p)^2 C q / (2(1-α))`, nonzero whenever the treatment
   has an effect: in a TT pair both members are treated senders, while in the mixed classes only
   one is. At `p = 1/2` and `α = 0` the contrast is `C q / 8`. The four-class contrast
   `((1-p)^2/p^2) E(M_TT) - ((1-p)/p) E(M_TC + M_CT) + E(M_CC)` equals `(1-p)^2 C (q_1 - q_2)/(1-α)`,
   zero exactly when there is no affinity. The empirical affinity test of §7.2.4 compares other
   quantities and is not affected.
4. **Proposition 1 defines `u` upside down** (minor). The statement sets `u = q_2/q_1 - 1`; the
   proof uses `q_1 = (1+u) q_2`, that is `u = q_1/q_2 - 1`, and the discussion after the
   proposition (under-estimation for `p` below one half under positive affinity) is right only with
   the proof's `u`. With the printed `u` the first-order coefficient is wrong whenever
   `p ≠ 1/2` and `q_1 ≠ q_2`: at `p = 1/4`, `α = 0`, `q_1 = 2 q_2`, the sum of lifts is
   `(3/2) q_2 + O(q_2^2)` while the printed formula gives `3 q_2`. The two cases the proposition
   recommends (`p = 1/2`, or no affinity) are unaffected. The appendix derivation also has nits:
   the contrast displays omit the baseline `1 +`, `MR_T` uses `M_TC` for `M_CT` and weight `p` for
   `1-p`, the exact receive lift's denominator is `1 - α^2 + p q_2` rather than
   `1 - α^2 + p q_2 α`, and the remainder is written `o(1/q_2^2)` for `O(q_2^2)`. The first-order
   formulas are right.
5. **Equations (8) and (9) drop the diagonal correction** (minor). Counting ordered pairs with
   `i ≠ j`, `E(N_TT) = n(n-1) p^2`, so `E(N_TT)/n^2 = p^2 (n-1)/n`, not `p^2`, and at `p = 1/2`
   each class has expectation `n(n-1)/4`, not `n^2/4`. Counting all ordered pairs, as the display
   `N_TT = sum_{i,j} I_{i in T, j in T}` literally does, `E(N_TT) = n(n-1)p^2 + np` and
   `E(N_TC) = n(n-1)p(1-p)`, so at `p = 1/2` the four classes are not even equal. The ratios
   `p^2 : p(1-p) : (1-p)^2` the paper uses are exact off the diagonal.
6. **Equation (10) compares ratios that are undefined when a class is empty** (remark; checked
   exactly in the mirror test, not in Lean). Conditional on the class being nonempty,
   `E(M_TT/N_TT | N_TT > 0) = S/(n(n-1))` for every class and every `p`, so the display holds in
   that reading. With any fixed value for `0/0` other than `S/(n(n-1))` the expectations differ
   across classes when `p ≠ 1/2`.
7. **Readings of the potential-outcome displays (14) to (17)** (nits). The displays drop the
   expectation: (14) holds for expected, not realized, placebo totals. The second equality of (15),
   `M^0_CC(p) = M^0_CC(0)`, and (16), `M^1_TT(p) = M^1_TT(1)`, are false for raw totals (the CC
   total at ramp `p` is about `(1-p)^2` times its value at ramp 0); the paper says "properly
   normalized", and (17) follows only with the normalized reading. The target is written
   `M^1_TT(1) - M^0_TT(0)` in the text but `M_TT^1(1) - M_TT^0(1)` in (17); `M^0_TT(0)`, the TT
   total when nobody is treated, is zero.
8. **Recipient-side permutation does not reproduce the design's law** (remark; suspected as a
   validity problem, checked exactly in the mirror test on one example). Under the null that a
   recipient's label does not matter, a unit's single label still drives its own sending, and
   recipient-side permutation draws the recipient labels independently of the sender labels. With
   two units, `p = 1/2`, and `M_ij(z) = z_i`, the statistic `sum_{i≠j} z_j M_ij` is `2` with
   probability `1/4`, while its permutation version is `2` with probability `1/16`. Whether this
   inflates the level of the paper's tests depends on the statistic; not formalized.

## Paper outline

```yaml
estimand: "the total effect of a full rollout on messages, M_{TT}^1(1) - M_{TT}^0(1) (the text writes M^1_{TT}(1) - M^0_{TT}(0)), and in the lift model the total lift q_1/(1-\\alpha)"
settings:
  bernoulli-messages:
    random: "the assignment z in {0,1}^n only"
    fixed: "the message counts M_ij on ordered pairs i != j, as potential outcomes of the assignment"
    law: "Bernoulli(p): units treated independently with probability p, 0 < p < 1"
    results: ["§1 stylized example", "Equation (5)", "Equation (6)", "Equation (7)",
      "Equation (8)", "Equation (9)", "Equation (10)", "Equation (11)", "Equation (12)",
      "§3 affinity contrast", "Equation (13)", "Equation (14)", "Equation (15)",
      "Equation (16)", "Equation (17)", "Equation (18)", "Equation (19)",
      "§5 network-consistent permutation tests"]
  lift-model:
    random: "nothing: the appendix works with expected class totals"
    fixed: "the baseline C = M_CC/(1-p)^2, the instant lifts q_1 (to treated) and q_2 (to control), and the response rate alpha"
    law: "class totals given by the model of Section 4.3 and the appendix, with n_T = pn and n_C = (1-p)n"
    results: ["Equation (20)", "Equation (21)", "Equation (22)", "Equation (23)",
      "Proposition 1", "Remark after Proposition 1", "Proposition 2", "§7 empirical results"]
results:
  - label: "§1 stylized example"
    kind: "result"
    source: "own"
    statement: |
      imagine a feature that doubles the number of messages sent by \textit{all} users, as long
      as at least one user has that feature available. [...] users send $M$ messages per user
      before the feature is introduced. Once the feature is introduced, this becomes $2M$ per
      user. [...] On the treatment side, all users send $2M$ messages. On the control side,
      because of the influence of treatment, all users also send $2M$ messages. The A/B testing
      platform computes the difference, and estimates that the effect of treatment is zero,
      which is very far from the true effect we described above.
    inherits: []
    depends_on: []
    readings:
      - choice: "the true effect"
        reading: "the global average treatment effect, everyone treated versus no one, which is M per user"
        evidence: "the paragraph contrasts 2M per user after the feature with M before it"
  - label: "Equation (5)"
    kind: "result"
    source: "own"
    statement: |
      \hat{\Delta\%} =
      \frac{\frac{1}{n_T}\sum_{i, Z_i=1}M_i - \frac{1}{n_C}\sum_{i, Z_i=0}M_i}{\frac{1}{n_C}\sum_{i, Z_i=0}M_i}
      where $M_i$ is the observed value for individual i under a randomized experiment [...]
      $\hat{\Delta\%}$ is asymptotically unbiased for estimating $\Delta\%$ provided the Stable
      Unit Treatment Value Assumption (SUTVA) holds.
    inherits: []
    depends_on: []
    readings:
      - choice: "asymptotic regime"
        reading: "n grows along a sequence of finite populations with bounded outcomes"
        evidence: "not stated; the claim is background"
  - label: "Equation (6)"
    kind: "definition"
    source: "own"
    statement: |
      M_{TT}:=\sum_{i\in T, j\in T }M_{ij}, \indent
      N_{TT} = \sum_{i, j}\mathbb{I}_{i\in T, j\in T}
      And similarly, we can define $M_{TC}, M_{CT}, M_{CC}$ and $N_{TC}, N_{CT}, N_{CC}$.
    inherits: []
    depends_on: []
    readings:
      - choice: "whether the sums include the diagonal i = j"
        reading: "ordered pairs with i != j for M (no self-messages); N is checked under both conventions"
        evidence: "a message involves two individuals, the sender and the recipient (§3, first paragraph)"
  - label: "Equation (7)"
    kind: "result"
    source: "own"
    statement: |
      As a simple example, if treatment is Bernoulli-randomized to 50\% of members, and the
      treatment is a placebo, one would expect, over all possible Bernoulli randomization of
      users, the number of edges and the number of messages to be equal across all classes:
      \E(M_{TT})=\E(M_{TC})=\E(M_{CT})=\E(M_{CC})
    inherits: ["Equation (6)"]
    depends_on: ["Equation (6)"]
    readings:
      - choice: "placebo"
        reading: "M_ij does not depend on the assignment"
        evidence: "the paragraph on placebo treatment and the potential outcomes of §3.1"
  - label: "Equation (8)"
    kind: "result"
    source: "own"
    statement: |
      \E(N_{TT})=\E(N_{TC})=\E(N_{CT})=\E(N_{CC}) = \frac{n^2}{4}
    inherits: ["Equation (6)"]
    depends_on: ["Equation (6)"]
    readings: []
  - label: "Equation (9)"
    kind: "result"
    source: "own"
    statement: |
      Note that in Bernoulli randomized experiments with treatment probability $p$, and the
      probability of control is $1-p$.
      \mathbb{E}(\frac{N_{TT}}{n^2}) = p^2, \mathbb{E}(\frac{N_{TC}}{n^2}) = \mathbb{E}(\frac{N_{CT}}{n^2}) = p(1-p),
      \mathbb{E}(\frac{N_{CC}}{n^2}) = (1-p)^2
    inherits: ["Equation (6)"]
    depends_on: ["Equation (6)"]
    readings: []
  - label: "Equation (10)"
    kind: "result"
    source: "own"
    statement: |
      In this case, we expect that, for any ramp percentage (i.e. for any proportion of users
      treated), the per-edge number of messages is identical:
      \E(\frac{M_{TT}}{N_{TT}}) = \E(\frac{M_{TC}}{N_{TC}})
      = \E(\frac{M_{CT}}{N_{CT}}) = \E(\frac{M_{CC}}{N_{CC}})
    inherits: ["Equation (7)"]
    depends_on: ["Equation (6)"]
    readings:
      - choice: "the ratio when a class is empty"
        reading: "conditional expectation given the class is nonempty"
        evidence: "the only reading under which the display holds for every p (mirror test)"
  - label: "Equation (11)"
    kind: "result"
    source: "own"
    statement: |
      \frac{(1-p)^2}{p^2}\E(M_{TT}) = \frac{1-p}{p}\E(M_{TC})
      = \frac{1-p}{p}\E(M_{CT}) = \E(M_{CC})
    inherits: ["Equation (7)"]
    depends_on: ["Equation (6)", "Equation (9)"]
    readings:
      - choice: "placebo"
        reading: "M_ij does not depend on the assignment"
        evidence: "the display sits under the heading Placebo treatment"
  - label: "Equation (12)"
    kind: "result"
    source: "own"
    statement: |
      If the primary impact of treatment is to have users send more messages, then one would
      expect the CT class to contain some messages that were created as a response to messages
      received from a treated member (TC), but the CC class should not contain any. Therefore,
      one can look at the following response contrast:
      \frac{1-p}{p}\E(M_{CT}) = \E(M_{CC})
      If that contrast is non-zero, then it is likely that treatment has an impact on the number
      of messages sent by control members.
    inherits: ["Equation (6)"]
    depends_on: ["Equation (11)"]
    readings:
      - choice: "the null under which the display is an equality"
        reading: "messages sent by control members are unaffected by the assignment: M_ij(z) = M_ij^0 whenever z_i = 0"
        evidence: "the heading No response and the sentence after the display"
  - label: "§3 affinity contrast"
    kind: "result"
    source: "own"
    statement: |
      A useful contrast to capture this is the affinity contrast:
      if $p=\frac{1}{2}$, affinity contrast $= \E(M_{TT}) - \frac{1}{2}\E(M_{TC}+M_{CT})$
      in general, affinity contrast $ =\frac{(1-p)^2}{p^2} \E(M_{TT}) - \frac{1-p}{2p}\E(M_{TC}+M_{CT})$
      [...] Assuming treated and control members have the same response rate to these new
      messages, then a properly normalized difference of these terms should be equal to zero.
    inherits: ["Equation (6)"]
    depends_on: ["Equation (11)", "Equation (21)"]
    readings:
      - choice: "no affinity"
        reading: "in the paper's lift model, q_1 = q_2 (treated members lift their sends equally to both arms)"
        evidence: "§4.3 defines affinity as a difference between q_1 and q_2"
  - label: "Equation (13)"
    kind: "result"
    source: "own"
    statement: |
      Some specific experiment may also induce treated members to send more messages to other
      treated members only. In this case, one would expect to see (in the case of a positive
      treatment effect):
      \frac{(1-p)^2}{p^2} \E(M_{TT}) > \frac{1-p}{p}\E(M_{TC}) = \frac{1-p}{p}\E(M_{CT})=\E(M{CC})
    inherits: ["Equation (6)"]
    depends_on: ["Equation (11)"]
    readings:
      - choice: "perfect affinity with a positive effect"
        reading: "messages change only on treated-to-treated pairs, never decrease there, and increase in total"
        evidence: "the sentence before the display"
  - label: "Equation (14)"
    kind: "assumption"
    source: "own"
    statement: |
      if $p = \frac{1}{2}$, $M^0_{TT} = M^0_{TC} = M^0_{CT} = M^0_{CC} $.
      For all other p:
      \frac{(1-p)^2}{p^2} M^0_{TT} =
      \frac{1-p}{p}M^0_{TC} =
      \frac{1-p}{p}M^0_{CT} =
      M^0_{CC}(1)
    inherits: ["Equation (11)"]
    depends_on: ["Equation (11)"]
    readings:
      - choice: "realized or expected totals"
        reading: "expected totals under Bernoulli(p) in the placebo world"
        evidence: "the displays restate Equations (7) and (11), which carry the expectation"
      - choice: "the trailing (1)"
        reading: "a stray equation tag, not an argument"
        evidence: "no other term of the display has a ramp argument"
  - label: "Equation (15)"
    kind: "assumption"
    source: "own"
    statement: |
      A crucial assumption we add is that the control-control edges are undisturbed by the
      existence of treatment:
      M^1_{CC}(p) = M^0_{CC}(p) = M^0_{CC}(0)\indent \forall{p}\in [0,1]
    inherits: ["Equation (6)"]
    depends_on: ["Equation (14)"]
    readings:
      - choice: "first equality"
        reading: "for every assignment, the CC total equals the CC total of the placebo world"
        evidence: "control-control edges are undisturbed"
      - choice: "second equality"
        reading: "normalized: M^0_CC(p)/(1-p)^2 is the all-control total, in expectation"
        evidence: "raw CC totals shrink with p; the next sentence speaks of properly normalized totals"
  - label: "Equation (16)"
    kind: "assumption"
    source: "own"
    statement: |
      We further assume that our properly normalized M totals are independent of the ramp
      percentage:
      M^1_{TT}(p) =  M^1_{TT}(1)\indent \forall{p}\in [0,1]
    inherits: ["Equation (6)"]
    depends_on: []
    readings:
      - choice: "normalization"
        reading: "E_p(M_TT)/p^2 equals the TT total at full rollout"
        evidence: "the sentence says properly normalized; Equation (17) divides by p^2"
  - label: "Equation (17)"
    kind: "result"
    source: "own"
    statement: |
      In order to measure the total effect of a new messaging features, we need to estimate the
      number of messages that would be sent if all users were treated, as opposed to if none
      were $M^1_{TT}(1) - M^0_{TT}(0)$.
      Using equation \ref{e1} and substituting, we can express the total effect as a function of
      observables only:
      M_{TT}^1(1)-M_{TT}^0(1)= \frac{1}{p^2}M_{TT}^1(p)-\frac{1}{(1-p)^2}M_{CC}^1 (p)
    inherits: ["Equation (15)", "Equation (16)"]
    depends_on: ["Equation (14)", "Equation (15)", "Equation (16)"]
    readings:
      - choice: "realized or expected totals"
        reading: "expected totals at ramp p"
        evidence: "the inputs (14) to (16) hold only in expectation"
      - choice: "the target"
        reading: "M_TT^1(1) - M_TT^0(1), all treated in the real world minus all treated in the placebo world (the total S)"
        evidence: "M^0_TT(0) in the text is zero; the display writes M_TT^0(1)"
  - label: "Equation (18)"
    kind: "definition"
    source: "own"
    statement: |
      Therefore, we want to estimate the ratio of these extra responses over these extra
      incoming messages to the treatment group:
      \alpha = \frac{M^1_{CT} - M^0_{CT}}{M^1_{TC} - M^0_{TC}}
    inherits: []
    depends_on: ["Equation (6)"]
    readings:
      - choice: "realized or expected totals"
        reading: "expected totals at ramp p"
        evidence: "M^0 terms are known only in expectation"
  - label: "Equation (19)"
    kind: "result"
    source: "own"
    statement: |
      Reformulating this as a function of observables only:
      \alpha = \frac{M^1_{CT} - \frac{p}{1-p}M^1_{CC}}{M^1_{TC} - \frac{p}{1-p}M^1_{CC}}
    inherits: ["Equation (15)"]
    depends_on: ["Equation (14)", "Equation (15)", "Equation (18)"]
    readings: []
  - label: "Equation (20)"
    kind: "result"
    source: "own"
    statement: |
      Call $q_1$ the instant lift on treated members. [...] Upon being treated, member's number
      of sent messages is multiplied by $1+q_1$. Assume that messages have a constant (though
      specific to each experiment) probability of generating a response, called $\alpha$.
      Then, the total treatment effect is simply
      q_1(1 + \alpha + \alpha ^2 ...) = \frac{q_1}{1-\alpha}
    inherits: []
    depends_on: []
    readings:
      - choice: "range of alpha"
        reading: "|alpha| less than 1"
        evidence: "a probability of response, and the series must converge"
  - label: "Equation (21)"
    kind: "result"
    source: "own"
    statement: |
      This can straightforwardly be estimated as a function of observables:
      M_{TT}^1 = \frac{q_1}{1-\alpha}M_{TT}^0 = \frac{q1}{1-\alpha}
      \frac{p^2}{1-p^2}M_{CC}^1
    inherits: ["Equation (15)"]
    depends_on: ["Equation (14)", "Equation (20)"]
    readings:
      - choice: "the model of class totals"
        reading: "M_TT = p^2 C (1 + q_1/(1-alpha)), M_TC = p(1-p) C (1 + q_2/(1-alpha^2)), M_CT = p(1-p) C (1 + q_2 alpha/(1-alpha^2)), M_CC = (1-p)^2 C"
        evidence: "the appendix's MS_C and MR_C displays and its final lift formulas follow only with the baseline term 1 +"
  - label: "Equation (22)"
    kind: "definition"
    source: "own"
    statement: |
      \Delta\%_{Send} = \frac{MS_T/n_T}{MS_C/n_C} - 1
      where $MS_{T} = \sum_{i \in T}\sum_{j = 1}^n M_{ij}$, $MS_{C} = \sum_{i \in C}\sum_{j = 1}^n M_{ij}$
    inherits: []
    depends_on: ["Equation (6)"]
    readings:
      - choice: "group sizes in the appendix"
        reading: "n_T = pn and n_C = (1-p)n"
        evidence: "the appendix divides MS_T by p and MS_C by 1-p"
  - label: "Equation (23)"
    kind: "definition"
    source: "own"
    statement: |
      \Delta\%_{Receive} = \frac{MR_T/n_T}{MR_C/n_C} - 1
      $MR_{T} = \sum_{j \in T}\sum_{i = 1}^n M_{ij}$, $MR_{T} = \sum_{j \in T}\sum_{i = 1}^n M_{ij}$
      are total number of messages received by treatment and control groups, respectively
    inherits: []
    depends_on: ["Equation (6)"]
    readings:
      - choice: "the second MR_T"
        reading: "MR_C, the sum over recipients j in C"
        evidence: "the words that follow say control groups"
  - label: "Proposition 1"
    kind: "result"
    source: "own"
    statement: |
      Let $u = \frac{q_2}{q_1} - 1 $
      \Delta\%_{Send} + \Delta\%_{Receive} \approx \frac{q_1}{(1-\alpha)}
      \frac{1+2pu}{1+u}
      The summation of the percentage lift of sends and receives can be used to approximate the
      total treatment effect when the experimental effect size is not large and at least one of
      the following two conditions holds: the experiment has equal traffic allocated to
      treatment and control; there is no affinity
    inherits: ["Equation (21)"]
    depends_on: ["Equation (21)", "Equation (22)", "Equation (23)"]
    readings:
      - choice: "approximately"
        reading: "equality to first order in q_2 around q_2 = 0 at fixed u, with remainder O(q_2^2)"
        evidence: "the appendix expands around q_2 = 0"
  - label: "Remark after Proposition 1"
    kind: "result"
    source: "own"
    statement: |
      In the above proposition, the approximation is the corrected lift $\frac{q_1}{1-\alpha}$
      when the same number of users are in treatment and control \textit{i.e.}, $p=1-p $,
      regardless of whether there is affinity. However, this is no longer accurate when the
      traffic allocated to treatment and control is unequal. When treatment traffic is smaller
      than that of control, the approximation using the summation of the percentage lift of
      sends and receives will under-estimate the treatment effect when there is positive
      affinity, and over-estimate the treatment effect otherwise. However, such relationship is
      reversed when the traffic percentage in treatment is larger than 50\%.
    inherits: ["Proposition 1"]
    depends_on: ["Proposition 1"]
    readings:
      - choice: "positive affinity"
        reading: "q_1 greater than q_2, which is u positive with the proof's u = q_1/q_2 - 1"
        evidence: "§4.3: affinity is treated members favouring treated recipients"
  - label: "Proposition 2"
    kind: "result"
    source: "own"
    statement: |
      \frac{\Delta\%_{Receive}}{\Delta\%_{Send}} \approx
      \frac{\alpha + pu\alpha}{1+pu\alpha}
      The ratio of the \%lift of receives and sends can be used to approximate the response rate,
      $\alpha$, when affinity  is reasonably small.
    inherits: ["Proposition 1"]
    depends_on: ["Equation (22)", "Equation (23)"]
    readings:
      - choice: "approximately"
        reading: "the limit of the ratio as q_2 tends to 0 at fixed u"
        evidence: "the appendix drops the terms that vanish with q_2"
  - label: "§5 network-consistent permutation tests"
    kind: "result"
    source: "own"
    statement: |
      The different permutation methods allow us to test different null hypotheses. For example,
      if we want to test whether the intervention has any effect at all [...] we can use the
      full permutation. [...] if we want to test whether control and treated members
      \textit{receive} a different number of messages, then we should use destination-side
      randomization: \textit{the label of senders is expected to matter, but the label of
      recipients should not matter}.
    inherits: []
    depends_on: ["Equation (6)"]
    readings: []
  - label: "§7 empirical results"
    kind: "result"
    source: "own"
    statement: |
      In our sample of experiments, our corrected lift was consistently much larger than lift
      that was observed using the typical definition of lift.
    inherits: []
    depends_on: ["Equation (21)", "Proposition 1"]
    readings: []
symbols:
  - name: "u"
    meaning: "printed q_2/q_1 - 1 in Proposition 1; the proof and the remark use q_1/q_2 - 1, which is the reading formalized for the repair"
  - name: "M^0, M^1"
    meaning: "class totals in the placebo world and the real world (§3.1); the ramp p in parentheses"
  - name: "C"
    meaning: "the baseline M_CC/(1-p)^2, the total over ordered pairs with nobody treated"
```

## Findings

### Proposition 2: the printed limit is wrong (moderate)

In the lift model, with `q_1 = (1+u) q_2`, `D = 1 - α^2`, `A = 1 + pu(1+α)` and
`B = α + pu(1+α)`, the exact lifts are `Δ_send = q_2 A / (D + p q_2 α)` and
`Δ_recv = q_2 B / (D + p q_2)` (`liftSend_closed`, `liftRecv_closed`). Their ratio for
`q_2 ≠ 0` is `B (D + p q_2 α) / (A (D + p q_2))`, which tends to `B/A` as `q_2 → 0`
(`prop2_tendsto`). The printed `(α + puα)/(1 + puα)` drops `pu` from both `pu(1+α)` terms. At
`p = 1/2`, `α = 0`, `u = 1` the limit is `1/3` and the printed value is `0`
(`prop2_printed_counterexample`). Both equal `α` at `u = 0` (`prop2_tendsto_alpha`), so the
paper's use of the ratio as an estimate of `α` under small affinity stands. Severity moderate: a
displayed formula is wrong, the main conclusion survives. Verdict `corrected`.

### Equation (21): missing baseline and `1 - p^2` for `(1-p)^2` (moderate)

The model gives `M_TT = p^2 C (1 + q_1/(1-α))` and `M_CC = (1-p)^2 C`, so
`M_TT = (1 + q_1/(1-α)) (p^2/(1-p)^2) M_CC` (`eq21_corrected`). The printed equation fails at
`p = 1/2`, `α = 0`, `q_1 = 1`, `C = 1`: `1/2` against `1/12` (`eq21_printed_counterexample`).
Both slips are typographical in origin, but a reader who computes the corrected lift from (21)
gets the wrong number, and (21) is the formula the paper says its service reports. Severity
moderate rather than major because equation (17) states the total effect correctly. Verdict
`corrected`.

### The §3 affinity contrast is nonzero under no affinity (moderate)

The paper's contrast, evaluated on the model with `q_1 = q_2 = q`, equals
`(1-p)^2 C q / (2(1-α))` (`affinityContrast_no_affinity`), which is nonzero whenever `q ≠ 0`,
`C ≠ 0`, and `p ≠ 1`. The model is the paper's own (appendix), and the intuition paragraph after
the contrast describes the same mechanism. The repair adds back the CC class:
`((1-p)^2/p^2) E(M_TT) - ((1-p)/p) E(M_TC + M_CT) + E(M_CC) = (1-p)^2 C (q_1 - q_2)/(1-α)`
(`affinityContrast4_eq`), which is zero if and only if `q_1 = q_2` (`affinityContrast4_eq_zero_iff`).
Severity moderate: the contrast as printed would flag affinity in every effective experiment, but
the paper's empirical affinity test (§7.2.4) compares other quantities. Verdict `corrected`.

### Proposition 1: inverted `u`, and proof nits (minor)

With `u` as the proof uses it (`q_1 = (1+u) q_2`), the sum of the lifts minus
`q_1/(1-α) (1+2pu)/(1+u)` is `O(q_2^2)` as `q_2 → 0` (`prop1_isBigO`), for any `p ∈ (0,1)`,
`|α| < 1`, `u ≠ -1`, and `C ≠ 0`. With the printed `u = q_2/q_1 - 1`, take `p = 1/4`, `α = 0`,
`C = 1`, `q_1 = 2 q_2`: the printed `u` is `-1/2`, the printed approximation is `3 q_2`, and the
sum of lifts minus `3 q_2` is not `O(q_2^2)` (`prop1_printed_u_counterexample`). Severity minor:
the slip sits in a definition the proof makes plain, the two cases the proposition recommends are
unaffected, and the remark after the proposition is right only with the proof's `u`. Verdict
`corrected`, since the definition is part of the proposition's statement.

Proof nits, each verified by the closed forms: the appendix's three contrast displays omit the
baseline `1 +`; the `MR_T` display uses `M_TC` where `M_CT` belongs and weights it by `p` rather
than `1 - p` (its result is right); the exact receive lift's denominator is `1 - α^2 + p q_2`, not
`1 - α^2 + p q_2 α` (`liftRecv_closed`); and the remainder is written `o(1/q_2^2)` for
`O(q_2^2)`.

### Equations (8) and (9): `n^2` for `n(n-1)` (minor)

Off the diagonal, `E(N_ab) = n(n-1) w_a w_b` with `w_true = p`, `w_false = 1 - p`
(`E_classCount`); with the diagonal, add `n w_a` when `a = b` (`E_classCountDiag`). So
`E(N_TT)/n^2 = p^2` fails for every `n ≥ 1` and `p ∈ (0,1)` under either convention
(`eq9_printed_false`), and `E(N_TT) = n^2/4` at `p = 1/2` fails too (`eq8_printed_false`). The
corrected statements are `eq8_corrected` and `eq9_corrected`. Severity minor: the paper uses only
the ratios, which are exact off the diagonal. Verdict `corrected`.

### Equation (10): ratios of possibly empty classes (remark)

The class `TT` is empty with probability at least `(1-p)^n`, and `M_TT/N_TT` is then undefined.
Conditional on `N_ab > 0`, the class is a uniform random set of ordered pairs of its size, so
`E(M_ab/N_ab | N_ab > 0) = S/(n(n-1))` for every class and every `p` (checked by enumeration in the
mirror test, `n = 3`, `p ∈ {1/2, 1/3}`). Not formalized: the Lean would need the hypergeometric
pair-inclusion probability under Bernoulli conditional on the arm size, which no library has in
this form (see Upstream search).

### Readings of equations (14) to (17) (nit)

See Summary item 7. The formalization takes the expectation reading of (14), states (15) as
equality of the realized CC totals in the real and placebo worlds for every assignment, and (16)
as `E_p(M_TT) = p^2 M_TT(all treated)`. Under these, (17) is exact (`eq17_identification`), and
(19) follows from (18) (`eq19_identification`).

### §5 permutation tests (remark, suspected)

See Summary item 8. The full permutation under the sharp null of no effect is an ordinary
randomization test (the observed and permuted assignments have the same law and the outcomes do not
depend on them). Sender-side and recipient-side permutations give each unit two independent
labels, which the design never does, so their validity under the partial nulls of §5 is not
automatic; the mirror test exhibits a statistic whose law differs. Whether any of the paper's tests
loses its level is not settled here.

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Equations (7) to (13) | messages only on ordered pairs `i ≠ j` | self-messages break the class equalities | implied by the setting (§3, a message has a sender and a recipient) |
| all Bernoulli results | `0 < p < 1` | normalizations divide by `p` and `1 - p` | implied by the setting |
| Equation (13) | the total treated-to-treated increase is positive | "in the case of a positive treatment effect" | stated in the paper |
| Equations (15), (16) | normalized readings | the raw-total readings are false | reading of "properly normalized" |
| Equations (20), (21), Propositions 1 and 2 | `abs α < 1` | the geometric series and the factor `1/(1-α^2)` | implied (a response probability) |
| Propositions 1 and 2, Equation (21) | `C ≠ 0` | lifts are ratios of class totals | regularity the expressions presuppose |
| Proposition 1 | `u ≠ -1` | `(1+2pu)/(1+u)` | regularity the expression presupposes |
| Proposition 2 | `1 + pu(1+α) ≠ 0` | the limit is a ratio with this denominator | regularity the expression presupposes |
| Proposition 2 | `B = α + pu(1+α) ≠ 0`, not assumed | none | not needed |

## What is formalized

| Label | Lean | Verdict | Severity |
|---|---|---|---|
| §1 stylized example | `stylized_dim_eq_zero`, `stylized_gate` | asStated | none |
| Equation (6) | `ExperimentLib.Dyadic.classTotal`, `classCount`, `classCountDiag` | asStated | none |
| Equation (7) | `eq7_placebo_half` | asStated | none |
| Equation (8) | `eq8_printed_false`, `eq8_corrected` | corrected | minor |
| Equation (9) | `eq9_printed_false`, `eq9_corrected` | corrected | minor |
| Equation (11) | `eq11_placebo` | asStated | none |
| Equation (12) | `eq12_no_response` | asStated | none |
| §3 affinity contrast | `affinityContrast_no_affinity`, `affinityContrast_no_affinity_ne`, `affinityContrast4_eq`, `affinityContrast4_eq_zero_iff` | corrected | moderate |
| Equation (13) | `eq13_perfect_affinity` | asStated | none |
| Equation (14) | `E_placebo` (expectation reading) | asStated | nit |
| Equation (15) | `CCUndisturbed`, `E_ccTotal_of_undisturbed` | asStated | nit |
| Equation (16) | `TTRampInvariant` | asStated | nit |
| Equation (17) | `eq17_identification` | asStated | nit |
| Equation (18) | `alphaDef`, `alpha_model` | asStated | none |
| Equation (19) | `eq19_identification` | asStated | none |
| Equation (20) | `eq20_geometric`, `fullRolloutLift` | asStated | none |
| Equation (21) | `eq21_printed_counterexample`, `eq21_corrected`, `liftModel_E` | corrected | moderate |
| Equation (22) | `pctLift`, `liftSend`, `pctLift_scale` | asStated | none |
| Equation (23) | `liftRecv` | asStated | none |
| Proposition 1 | `prop1_isBigO`, `prop1_printed_u_counterexample`, `liftSend_closed`, `liftRecv_closed` | corrected | minor |
| Remark after Proposition 1 | `remark_prop1_half`, `remark_prop1_under`, `remark_prop1_over` | asStated | none |
| Proposition 2 | `prop2_tendsto`, `prop2_printed_counterexample`, `prop2_tendsto_alpha` | corrected | moderate |

The lift model's class totals are the Bernoulli expectations of a dyadic outcome with
class-specific lifts (`liftModel_E`), so the appendix's "by expectation" is exact in the model.

## What is not formalized, and why

- **Equation (5)** (asymptotic unbiasedness of the ratio of means under SUTVA): background, an
  asymptotic statement about a ratio estimator that the paper neither proves nor uses.
- **Equation (10)**: needs conditional pair-inclusion probabilities given the arm size; checked
  exactly in the mirror test (remark).
- **§5 network-consistent permutation tests**: a description of an algorithm and of which null
  each permutation tests, with no formal claim to check beyond the remark above.
- **§7 empirical results**: empirical.

## Upstream search

Log: `~/data/experiment-lib/logs/upstream-search/2026-12-15-saint-jacques-sorenson-chen-xu.txt`
(terms `Bernoulli design`, `Bernoulli randomi[sz]ation`, `joint inclusion`,
`pair(wise)? inclusion`, `edge.?level`, `dyadic`, `one.?to.?one`, `Saint.?Jacques`,
`permutation test`, `randomi[sz]ation test`, `geometric series`, `tsum_geometric`).

- Bernoulli design and its two-unit cell probabilities: **present**,
  `Causalean.Experimentation.DesignBased.bernoulliDesign`
  (`vendor/Causalean/Experimentation/DesignBased/Designs/Bernoulli.lean`) and
  `ExperimentLib.Dyadic.E_two`, `cell_bernoulli`, `E_two_bernoulli`
  (`ExperimentLib/Core/Dyadic/Dyadic.lean`).
- Expected totals of edge classes (TT, TC, CT, CC) under Bernoulli: **partial**. `Core/Dyadic`
  has the per-pair cells and the received and sent contrasts (`E_recvHT`, `E_sentHT`,
  `E_sumHT_common`), but no class totals or class counts. Added as
  `ExperimentLib/Core/Dyadic/EdgeClasses.lean`.
- Conditional pair inclusion given the number treated (for Equation (10)): **partial**. PaperLib's
  `Statistics/SurveySampling/UniformSubsetMoments.lean` has inclusion moments under uniform subset
  sampling, and Causalean's `Designs/CompleteRandomization.lean` the complete-randomization design;
  neither conditions a Bernoulli design on its arm size. Not used.
- Difference in means and the global average treatment effect: **present**,
  `ExperimentLib.dim` (`ExperimentLib/Results/DiffInMeans.lean`) and `ExperimentLib.gate`
  (`ExperimentLib/Core/Estimator.lean`).
- Randomization and permutation tests: **present**, PaperLib
  `Statistics/Resampling/PermutationTest.lean` (group-invariant randomization tests). Not used,
  since §5 is not formalized.
- Geometric series: **present**, Mathlib `tsum_geometric_of_abs_lt_one`.
- Little-o and big-O at a point: **present**, Mathlib `Asymptotics.IsBigO`,
  `Asymptotics.isLittleO_pow_id`.

Related papers in the library: Saint-Jacques, Varshney, Simpson, and Xu (2019) (ego clusters, the
companion LinkedIn paper) and the dyadic estimators of `Core/Dyadic`, whose summed contrast targets
`τ + (2p − 1) I` (`E_sumHT_common`); that `2p - 1` interaction bias is the additive counterpart of
Proposition 1's factor `(1 + 2pu)/(1 + u)`.

## Verification

- `scripts/lake-locked.sh build ExperimentLib.Papers.SaintJacquesSorensonChenXu.Paper`: builds,
  no `sorry`.
- `scripts/axcheck.sh SaintJacquesSorensonChenXu`: all 44 aliases use only `propext`,
  `Classical.choice`, and `Quot.sound`.
- `scripts/check-outline-coverage.py --require` and `scripts/check-note-outline.py --require`
  pass; `typos` is clean.
- Mirror test (15 checks): class expectations by enumeration, the pair counts with and without
  the diagonal, the conditional reading of Equation (10), the identification, the closed forms and
  first-order coefficients of the lift model, the counterexamples to Propositions 1 and 2 and
  Equation (21), the affinity contrast, and the §5 permutation example.
- Review (step 9): not yet done.

## Upstream results used

- `ExperimentLib.Dyadic.E_two`, `ExperimentLib.Dyadic.cell_bernoulli`,
  `ExperimentLib.Dyadic.bd` (`Core/Dyadic/Dyadic.lean`).
- `Causalean.Experimentation.DesignBased.FiniteDesign.E_sum`, `E_congr`, `E_mul_const`.
- `ExperimentLib.dim`, `ExperimentLib.gate`.
- Mathlib: `tsum_geometric_of_abs_lt_one`, `Asymptotics.IsBigO.mul`,
  `Filter.Tendsto.isBigO_one`, `Asymptotics.isLittleO_pow_id`.
