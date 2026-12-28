# Proof check: Saint-Jacques, Sorenson, Chen, and Xu, "A Method for Measuring Network Effects of One-to-One Communication Features in Online A/B Tests" (arXiv:1903.08766v1)

Source: arXiv:1903.08766v1 (20 March 2019, the only version), LaTeX source in
`~/data/experiment-lib/papers/1903.08766/src/main.tex`, licence arXiv non-exclusive distribution
licence 1.0 (`formalPapers := .ineligible`).

Read from: LaTeX source

Lean: `ExperimentLib/Papers/SaintJacquesSorensonChenXu/` (setting, messages per edge,
the lift model, recipient-side relabelling, and `Paper.lean`), with the general edge-class expectations in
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
normalizations of equations (7), (11), and (14) are exact, and the expected messages per edge (10)
agree across classes given that the class is nonempty; the no-response contrast (12) and the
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
   `p ≠ 1/2`, `q_1 ≠ q_2`, and `q_1 ≠ -q_2`: at `p = 1/4`, `α = 0`, `q_1 = 2 q_2`, the sum of lifts is
   `(3/2) q_2 + O(q_2^2)` while the printed formula gives `3 q_2`. The two cases the proposition
   recommends (`p = 1/2`, or no affinity) are unaffected. The appendix derivation also has nits:
   the contrast displays omit the baseline `1 +`, the `MR_T` display uses `M_TC` for `M_CT` and its
   closed form has `p q_2 α` for `(1-p) q_2 α`, the exact receive lift's denominator is `1 - α^2 + p q_2` rather than
   `1 - α^2 + p q_2 α`, and the remainder is written `o(1/q_2^2)` for `O(q_2^2)`. The first-order
   formulas are right.
5. **Equations (8) and (9) drop the diagonal correction** (minor). Counting ordered pairs with
   `i ≠ j`, `E(N_TT) = n(n-1) p^2`, so `E(N_TT)/n^2 = p^2 (n-1)/n`, not `p^2`, and at `p = 1/2`
   each class has expectation `n(n-1)/4`, not `n^2/4`. Counting all ordered pairs, as the display
   `N_TT = sum_{i,j} I_{i in T, j in T}` literally does, `E(N_TT) = n(n-1)p^2 + np` and
   `E(N_TC) = n(n-1)p(1-p)`, so at `p = 1/2` the four classes are not even equal. The ratios
   `p^2 : p(1-p) : (1-p)^2` the paper uses are exact off the diagonal.
6. **Equation (10) compares ratios that are undefined when a class is empty** (remark). Conditional
   on the class being nonempty, `E(M_ab/N_ab | N_ab > 0) = S/(n(n-1))` for every class and every
   `p` (`perEdge_eq`), so the display holds in that reading. With any fixed value for `0/0` other
   than `S/(n(n-1))`, the four expectations are not all equal, for any `p` and `n ≥ 2`: TT and CC
   differ when `p ≠ 1/2`, and TT and TC differ at `p = 1/2` (mirror test for the value `0`).
7. **Readings of the potential-outcome displays (14) to (17)** (nits). The displays drop the
   expectation: (14) holds for expected, not realized, placebo totals. The second equality of (15),
   `M^0_CC(p) = M^0_CC(0)`, and (16), `M^1_TT(p) = M^1_TT(1)`, are false for raw totals (the CC
   total at ramp `p` is about `(1-p)^2` times its value at ramp 0); the paper says "properly
   normalized", and (17) follows only with the normalized reading. The target is written
   `M^1_TT(1) - M^0_TT(0)` in the text but `M_TT^1(1) - M_TT^0(1)` in (17); `M^0_TT(0)`, the TT
   total when nobody is treated, is zero.
8. **The recipient-side test can reject when no message depends on its recipient's arm** (remark).
   Take `M_ij(z) = z_i`: treated members message everyone else, controls message no one. A treated
   member can't message itself, so the difference in mean messages received (treated minus control)
   is exactly `-1` at every assignment, while under redrawn recipient labels it is `-1` only for the
   real labels. At `p = 1/2` the one-sided p-value is `1/(2^n - 2)` whenever both arms are nonempty,
   and the test rejects with probability `1 - 2/2^n` at any level from there up
   (`sec5_rejection_prob`, `sec5_level_fails`). This is a failure for the null as §5 explains it
   ("the label of recipients should not matter"). It is not one for the null that both arms receive
   equally many messages, which is false in the example, by one message.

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
        evidence: "with any fixed value of 0/0 other than S/(n(n-1)) the four expectations are not all equal (mirror test)"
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
        reading: "messages change only on treated-to-treated pairs, never decrease there, and increase for at least one such pair under at least one assignment; they may depend on the whole assignment"
        evidence: "the sentence before the display (treated members send more messages to other treated members only)"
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
    readings:
      - choice: "the null of the recipient-side test"
        reading: "no message depends on its recipient's arm: M_ij(z) does not change when z_j alone changes"
        evidence: "the label of recipients should not matter; the other reading, that both arms receive equally many messages, is a different null"
      - choice: "the statistic"
        reading: "the difference in mean messages received, treated minus control"
        evidence: "test whether control and treated members receive a different number of messages"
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
baseline `1 +`; the `MR_T` display uses `M_TC` where `M_CT` belongs, and its closed form has
`p q_2 α` for `(1-p) q_2 α`, though the final receive-lift numerator is right; the exact receive lift's denominator is `1 - α^2 + p q_2`, not
`1 - α^2 + p q_2 α` (`liftRecv_closed`); and the remainder is written `o(1/q_2^2)` for
`O(q_2^2)`.

The proposition's second sentence, that the sum of lifts approximates the total effect when
`p = 1/2` or there is no affinity, is true: the error is `O(q_2^2)` in both cases
(`prop1_total_lift`).

### Remark after Proposition 1: "otherwise" (remark)

The remark says that for `p < 1/2` the approximation under-estimates the total effect with positive
affinity and over-estimates it "otherwise". No affinity (`u = 0`) falls under "otherwise", but the
factor `(1+2pu)/(1+u)` is then exactly `1`, as Proposition 1 itself says. The Lean takes negative
affinity for "otherwise". It compares the factor with `1`, which means under- or over-estimation
when the total lift `q_1/(1-α)` is positive; the signs reverse when it is negative.

### Equations (8) and (9): `n^2` for `n(n-1)` (minor)

Off the diagonal, `E(N_ab) = n(n-1) w_a w_b` with `w_true = p`, `w_false = 1 - p`
(`E_classCount`); with the diagonal, add `n w_a` when `a = b` (`E_classCountDiag`). So
`E(N_TT)/n^2 = p^2` fails for every `n ≥ 1` and `p ∈ (0,1)` under either convention
(`eq9_printed_false`), and `E(N_TT) = n^2/4` at `p = 1/2` fails too (`eq8_printed_false`). The
corrected statements are `eq8_corrected` and `eq9_corrected`. Severity minor: the paper uses only
the ratios, which are exact off the diagonal. Verdict `corrected`.

### Equation (10): ratios of possibly empty classes (remark)

The class `TT` is empty with probability at least `(1-p)^n`, and `M_TT/N_TT` is then undefined.
Given `N_ab > 0`, `E(M_ab/N_ab | N_ab > 0) = S/(n(n-1))` for every class, every `p ∈ (0,1)`, and
every `n ≥ 2` (`perEdge_eq`), so the four sides agree (`eq10_placebo`). The proof is by symmetry.
The Bernoulli law, `N_ab`, and the event `N_ab > 0` are unchanged when units are permuted, so
`E(1{z_i = a, z_j = b}/N_ab ; N_ab > 0)` is the same for each of the `n(n-1)` ordered pairs
`i ≠ j`. These numbers sum to `P(N_ab > 0)`, so each is `P(N_ab > 0)/(n(n-1))`, and weighting them
by `m_ij` gives the result. No conditioning on the arm size is needed. Only the inclusion of a
single pair is uniform: given its size, the TT class is all ordered pairs within a random set of
units, not a uniform random set of pairs. Verdict `asStated` in the conditional reading.

### Readings of equations (14) to (17) (nit)

See Summary item 7. The formalization takes the expectation reading of (14), states (15) as
equality of the realized CC totals in the real and placebo worlds for every assignment, and (16)
as `E_p(M_TT) = p^2 M_TT(all treated)`. Under these, (17) is exact (`eq17_identification`), and
(19) follows from (18) (`eq19_identification`).

### §5 permutation tests (remark)

The full permutation under the sharp null of no effect is an ordinary randomization test (the
observed and redrawn assignments have the same law, and the outcomes do not depend on them).
Sender-side and recipient-side relabelling give each unit two independent labels, which the design
never does, so their validity under the partial nulls of §5 is not automatic, and it can fail.

Let `M_ij(z) = z_i` for `i ≠ j`. No message depends on its recipient's arm. With `n_T` members
treated, a control member receives `n_T` messages and a treated member `n_T - 1`, so the
difference in means is `-1` (`recipContrast_sendAll_self`). With recipient labels `w`, it is `-1`
plus the share of real controls among the recipients labelled treated plus the share of real
treated among those labelled control (`recipContrast_sendAll`), so it is at most `-1` only if
`w = z` (`recipContrast_sendAll_le_iff`). At `p = 1/2` the one-sided p-value is therefore
`1/(2^n - 2)` at every assignment with both arms nonempty (`recipPval_sendAll`), and the test
rejects with probability `1 - 2/2^n` at any level from `1/(2^n - 2)` up (`sec5_rejection_prob`).
For `n ≥ 3` that exceeds the level (`sec5_level_fails`); at `n = 2` both are `1/2`.

Scope. The test finds a real but mechanical difference: a treated member receives one message fewer
because it is not its own recipient. If the null is that treated and control members receive equally
many messages, it is false here and rejecting is right. The example uses a dense network with no
noise, where one message in about `pn` is detectable. A test on messages per edge,
`M_TT/N_TT - M_TC/N_TC`, does not reject in it (mirror test), so the failure also depends on the
statistic. Nothing here shows that the LinkedIn results are affected. The severity stays at remark
because the paper states no level claim and the failure depends on how the null is read; the
label's verdict is `notFormalized`, with the example as a tagged substitute.

Suspected, not verified: §5 calls the output "non-parametric confidence intervals", and the
appendix's algorithm figure ends with "compute variance". The spread of a statistic over redrawn
labels describes its law under the null of no effect. It need not give an interval for a nonzero
effect, and the paper does not say how its intervals are built.

### Text slips (nit)

§4.2 calls the extra TC messages "incoming messages to the treatment group"; they go to control
members, and equation (18) uses the right class. §7 gives 42 iterations for the `α` analysis and 43
elsewhere, and its own split (24 and 19) sums to 43.

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Equations (7) to (13) | messages only on ordered pairs `i ≠ j` | self-messages break the class equalities | implied by the setting (§3, a message has a sender and a recipient) |
| all Bernoulli results | `0 < p < 1` | normalizations divide by `p` and `1 - p` | implied by the setting |
| §1 stylized example | both arms nonempty for the difference in means; a nonempty population for the true effect | the arm means and the population mean divide by these sizes | regularity the expressions presuppose |
| Equation (10) | `n ≥ 2`, and conditioning on a nonempty class | with fewer units every class is empty; `M_ab/N_ab` is `0/0` on an empty class | regularity the expression presupposes |
| Equation (13) | treated-to-treated messages never fall below baseline and exceed it for some pair under some assignment | "in the case of a positive treatment effect" | reading of "send more messages" |
| §3 affinity contrast | `p ≠ 0`, `α^2 < 1`; for the nonzero and if-and-only-if claims also `p ≠ 1` and `C ≠ 0`; `q ≠ 0` for the nonzero claim | the contrast divides by `p`, and it is zero when nothing is sent or the treatment has no effect | regularity the expressions presuppose |
| Equation (18), in the lift model | `p ∉ {0, 1}`, `C ≠ 0`, `q_2 ≠ 0` | the denominator is the number of extra TC messages | regularity the expression presupposes |
| Equation (20), full rollout | `C ≠ 0` | the lift is a ratio to the all-control total | regularity the expression presupposes |
| Equations (15), (16) | normalized readings | the raw-total readings are false | reading of "properly normalized" |
| Equations (20), (21), Propositions 1 and 2 | `abs α < 1` | the geometric series and the factor `1/(1-α^2)` | implied (a response probability) |
| Propositions 1 and 2 | `C ≠ 0` | lifts are ratios of class totals | regularity the expressions presuppose |
| Equation (21), corrected | `p ≠ 1` | it divides by `(1-p)^2` | regularity the expression presupposes |
| Exact lifts (`liftSend_closed`, `liftRecv_closed`) | `1 - α^2 + p q_2 α ≠ 0` for sends, `1 - α^2 + p q_2 ≠ 0` for receives | they are the denominators of the lifts | regularity the expressions presuppose |
| Proposition 1 | `u ≠ -1` | `(1+2pu)/(1+u)` | regularity the expression presupposes |
| Remark after Proposition 1 | `u > -1` for under- and over-estimation, `u ≠ -1` at `p = 1/2` | the factor's denominator `1 + u = q_1/q_2` must be positive | implied when `q_1` and `q_2` have the same sign, as with positive lifts |
| Remark after Proposition 1 | the Lean compares only the factor with `1`; this means under- or over-estimation when `q_1/(1-α) > 0` | the comparison reverses for a negative total lift | reading: the paper discusses positive effects |
| Proposition 2 | `1 + pu(1+α) ≠ 0` | the limit is a ratio with this denominator | regularity the expression presupposes |
| §5 example | `p = 1/2`; `n ≥ 3` for the level failure | the example is one design; at `n = 2` the rejection probability equals the level | choice of example |

## What is formalized

| Label | Lean | Verdict | Severity |
|---|---|---|---|
| §1 stylized example | `stylized_dim_eq_zero`, `stylized_gate` | asStated | none |
| Equation (6) | `ExperimentLib.Dyadic.classTotal`, `classCount`, `classCountDiag` | asStated | none |
| Equation (7) | `eq7_placebo_half` | asStated | none |
| Equation (8) | `eq8_printed_false`, `eq8_corrected` | corrected | minor |
| Equation (9) | `eq9_printed_false`, `eq9_corrected` | corrected | minor |
| Equation (10) | `eq10_placebo`, `perEdge_eq` (given a nonempty class) | asStated | remark |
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
| Proposition 1 | `prop1_isBigO`, `prop1_printed_u_counterexample`, `prop1_total_lift`, `liftSend_closed`, `liftRecv_closed` | corrected | minor |
| Remark after Proposition 1 | `remark_prop1_half`, `remark_prop1_under`, `remark_prop1_over` | asStated | remark |
| Proposition 2 | `prop2_tendsto`, `prop2_printed_counterexample`, `prop2_tendsto_alpha` | corrected | moderate |

The lift model's class totals are the Bernoulli expectations of a dyadic outcome with
class-specific lifts (`liftModel_E`). Equations (6), (15), (16), (18), (22), and (23) are tagged
with the scope `definition`, so they don't count toward the share of claims formalized. The appendix's "by expectation" is exact in the model.

## What is not formalized, and why

- **Equation (5)** (asymptotic unbiasedness of the ratio of means under SUTVA): background, an
  asymptotic statement about a ratio estimator that the paper neither proves nor uses.
- **§5 network-consistent permutation tests**: a description of an algorithm and of which null
  each permutation tests, with no precise statement about level or
coverage. It counts as a claim because it says which null each permutation tests. The tag names a
  substitute, the recipient-side example above (`sec5_rejection_prob`, `sec5_level_fails`).
- **§7 empirical results**: empirical (scope `noClaim`).

## Upstream search

Log: `~/data/experiment-lib/logs/upstream-search/2026-12-15-saint-jacques-sorenson-chen-xu.txt`
(terms `Bernoulli design`, `Bernoulli randomi[sz]ation`, `joint inclusion`,
`pair(wise)? inclusion`, `edge.?level`, `dyadic`, `one.?to.?one`, `Saint.?Jacques`,
`permutation test`, `randomi[sz]ation test`, `geometric series`, `tsum_geometric`), and for
Equation (10) and §5 `~/data/experiment-lib/logs/upstream-search/2026-12-28-saint-jacques-eq10-sec5.txt`
(terms `exchangeab(le|ility)`, `permutation.?invarian(t|ce)`,
`conditional expectation given an event`, `ratio estimator`, `multiply.?pretransitive`,
`recipient`, `randomi[sz]ation p.?value`, `self.?exclusion`).

- Bernoulli design and its two-unit cell probabilities: **present**,
  `Causalean.Experimentation.DesignBased.bernoulliDesign`
  (`vendor/Causalean/Experimentation/DesignBased/Designs/Bernoulli.lean`) and
  `ExperimentLib.Dyadic.E_two`, `cell_bernoulli`, `E_two_bernoulli`
  (`ExperimentLib/Core/Dyadic/Dyadic.lean`).
- Expected totals of edge classes (TT, TC, CT, CC) under Bernoulli: **partial**. `Core/Dyadic`
  has the per-pair cells and the received and sent contrasts (`E_recvHT`, `E_sentHT`,
  `E_sumHT_common`), but no class totals or class counts. Added as
  `ExperimentLib/Core/Dyadic/EdgeClasses.lean`.
- Exchangeability of the Bernoulli design (for Equation (10)): **partial**.
  `CortezEichhornYu.E_comp_perm` (`Papers/CortezEichhornYu/Exchange.lean`, finite label sets, any
  permutation-invariant design) and `repDesign_E_comp_perm`
  (`Papers/AronowSamii/AronowSamiiSim.lean`, iid replicates indexed by `Fin (R + 1)`) are the
  nearest, but papers don't import other papers. `bern_E_comp_perm` repeats the second proof for
  the Bernoulli design. A shared version belongs in `Statistics/DesignBased/`.
- Expected ratio to a random class count, `E(M_ab/N_ab | N_ab > 0)`: **absent** (terms
  `exchangeab(le|ility)`, `permutation.?invarian(t|ce)`, `ratio estimator`, in the second log).
- Permutations move any two distinct units to any two others: **present**, Mathlib
  `Equiv.Perm.isMultiplyPretransitive` and `MulAction.is_two_pretransitive_iff`.
- Conditional expectation on a finite design: **present**,
  `ExperimentLib.Statistics.DesignBased.condE` (`Statistics/DesignBased/Conditional.lean`).
- Difference in means and the global average treatment effect: **present**,
  `ExperimentLib.dim` (`ExperimentLib/Results/DiffInMeans.lean`) and `ExperimentLib.gate`
  (`ExperimentLib/Core/Estimator.lean`).
- Randomization and permutation tests: **present**, PaperLib
  `Statistics/Resampling/PermutationTest.lean` (group-invariant randomization tests) and
  `ExperimentLib.Statistics.Testing.pval_valid` (`Statistics/Testing/RandomizationPValue.lean`).
  Not used: both prove validity when the redrawn labels have the observed assignment's law and the
  statistic is a function of those labels alone, which is what fails in §5's recipient-side test.
- Geometric series: **present**, Mathlib `tsum_geometric_of_abs_lt_one`.
- Little-o and big-O at a point: **present**, Mathlib `Asymptotics.IsBigO`,
  `Asymptotics.isLittleO_pow_id`.

Related papers in the library: Saint-Jacques, Varshney, Simpson, and Xu (2019) (ego clusters, the
companion LinkedIn paper) and the dyadic estimators of `Core/Dyadic`, whose summed contrast targets
`τ + (2p − 1) I` (`E_sumHT_common`); that `2p - 1` interaction bias is the additive counterpart of
Proposition 1's factor `(1 + 2pu)/(1 + u)`.

## Statement grades

```yaml
- alias: stylized_dim_eq_zero
  label: "§1 stylized example"
  grade: regularity
  back_translation: |
    Each unit's outcome is 2m if anyone is treated and m otherwise. For every assignment with at least one treated and one control unit, treated mean minus control mean is 0.
- alias: stylized_gate
  label: "§1 stylized example"
  grade: regularity
  back_translation: |
    For a nonempty population, the average over units of (outcome with all treated) - (outcome with none treated) is m.
- alias: classTotal
  label: "Equation (6)"
  grade: matched
  back_translation: |
    For pair outcomes M_ij(z), arms a, b, and assignment z: the sum of M_ij(z) over ordered pairs i != j with z_i = a and z_j = b.
- alias: classCount
  label: "Equation (6)"
  grade: side result
  back_translation: |
    The number of ordered pairs i != j with z_i = a and z_j = b.
- alias: classCountDiag
  label: "Equation (6)"
  grade: matched
  back_translation: |
    The number of ordered pairs (i, j), the diagonal included, with z_i = a and z_j = b.
- alias: eq7_placebo_half
  label: "Equation (7)"
  grade: matched
  back_translation: |
    If messages m_ij do not depend on the assignment and units are treated independently with probability 1/2, then E M_TT = E M_TC = E M_CT = E M_CC.
- alias: eq8_printed_false
  label: "Equation (8)"
  grade: counterexample
  back_translation: |
    For a nonempty population and p = 1/2, the expected number of TT ordered pairs differs from n^2/4, both without and with the diagonal.
- alias: eq8_corrected
  label: "Equation (8)"
  grade: repair
  back_translation: |
    At p = 1/2, for each class (a, b), the expected number of ordered pairs i != j in the class is n(n - 1)/4.
- alias: eq9_printed_false
  label: "Equation (9)"
  grade: counterexample
  back_translation: |
    For a nonempty population and 0 < p < 1, E(N_TT)/n^2 differs from p^2, both without and with the diagonal.
- alias: eq9_corrected
  label: "Equation (9)"
  grade: repair
  back_translation: |
    Under Bernoulli(p), 0 < p < 1, the expected class counts over i != j are n(n - 1) times p^2, p(1-p), p(1-p), (1-p)^2 for TT, TC, CT, CC.
- alias: eq10_placebo
  label: "Equation (10)"
  grade: regularity
  back_translation: |
    For at least two units, messages m_ij that do not depend on the assignment, and Bernoulli(p) with 0 < p < 1, let R_ab = E(M_ab/N_ab | the class (a, b) has at least one ordered pair i != j). Then R_TT = R_TC = R_CT = R_CC.
- alias: eq10_value
  label: "Equation (10)"
  grade: regularity
  back_translation: |
    In the same setting, for each class (a, b): the class is nonempty with positive probability, and R_ab = S/(n(n-1)), where S = sum over i != j of m_ij.
- alias: eq11_placebo
  label: "Equation (11)"
  grade: matched
  back_translation: |
    For messages that do not depend on the assignment and 0 < p < 1:
    ((1-p)^2/p^2) E M_TT = ((1-p)/p) E M_TC = ((1-p)/p) E M_CT = E M_CC.
- alias: eq12_no_response
  label: "Equation (12)"
  grade: matched
  back_translation: |
    Let M_ij(z) be arbitrary except that M_ij(z) = m_ij whenever i != j and the sender i is in control. Under Bernoulli(p), 0 < p < 1:
    ((1-p)/p) E M_CT = E M_CC.
- alias: affinity_contrast_no_affinity
  label: "§3 affinity contrast"
  grade: side result
  back_translation: |
    Define M_TT = p^2 C (1 + q1/(1-al)), M_TC = p(1-p) C (1 + q2/(1-al^2)), M_CT = p(1-p) C (1 + q2 al/(1-al^2)).
    For p != 0, al^2 < 1, and q1 = q2 = q: ((1-p)^2/p^2) M_TT - ((1-p)/(2p)) (M_TC + M_CT) = (1-p)^2 C q / (2 (1-al)).
- alias: affinity_contrast_no_affinity_ne
  label: "§3 affinity contrast"
  grade: counterexample
  back_translation: |
    In the same model with q1 = q2 = q, p not 0 or 1, al^2 < 1, C != 0, q != 0, the contrast ((1-p)^2/p^2) M_TT - ((1-p)/(2p)) (M_TC + M_CT) is not zero.
- alias: affinity_contrast4_eq
  label: "§3 affinity contrast"
  grade: repair
  back_translation: |
    With M_CC = (1-p)^2 C, p != 0, al^2 < 1:
    ((1-p)^2/p^2) M_TT - ((1-p)/p) (M_TC + M_CT) + M_CC = (1-p)^2 C (q1 - q2)/(1-al).
- alias: affinity_contrast4_eq_zero_iff
  label: "§3 affinity contrast"
  grade: repair
  back_translation: |
    With p not 0 or 1, al^2 < 1, C != 0, the four-class contrast above is zero if and only if q1 = q2.
- alias: eq13_perfect_affinity
  label: "Equation (13)"
  grade: regularity
  back_translation: |
    Let messages M_ij(z) depend on the whole assignment in any way, subject to: M_ij(z) = m_ij whenever i != j and at least one of i, j is in control; M_ij(z) is at least m_ij whenever i != j and both are treated; and M_ij(z) exceeds m_ij for at least one such pair and assignment. Under Bernoulli(p), 0 < p < 1:
    ((1-p)/p) E M_TC < ((1-p)^2/p^2) E M_TT, and ((1-p)/p) E M_TC = ((1-p)/p) E M_CT = E M_CC.
- alias: eq14_placebo
  label: "Equation (14)"
  grade: matched
  back_translation: |
    For messages that do not depend on the assignment and Bernoulli(p), 0 < p < 1, E M_ab = w_a w_b S for every class, where w_T = p, w_C = 1-p, and S = sum over i != j of m_ij.
- alias: eq15_cc_undisturbed
  label: "Equation (15)"
  grade: matched
  back_translation: |
    Definition: messages M are CC-undisturbed relative to baseline m if, for every assignment z, the CC total of M at z equals the CC total of m at z.
- alias: eq15_normalized
  label: "Equation (15)"
  grade: matched
  back_translation: |
    If M is CC-undisturbed relative to m and 0 < p < 1, then under Bernoulli(p), E M_CC = (1-p)^2 S.
- alias: eq16_tt_ramp_invariant
  label: "Equation (16)"
  grade: matched
  back_translation: |
    Definition, at a given ramp p in (0,1): E_p M_TT = p^2 times the TT total of M when everyone is treated.
- alias: eq17_identification
  label: "Equation (17)"
  grade: matched
  back_translation: |
    If M is CC-undisturbed relative to m and satisfies the normalized ramp invariance at p, 0 < p < 1, then
    (TT total of M, all treated) - (TT total of m, all treated) = E_p M_TT / p^2 - E_p M_CC / (1-p)^2.
- alias: eq18_alpha
  label: "Equation (18)"
  grade: matched
  back_translation: |
    Definition: alpha = (E M_CT - E m_CT) / (E M_TC - E m_TC), expectations under Bernoulli(p), m the placebo messages, with x/0 = 0.
- alias: eq18_alpha_model
  label: "Equation (18)"
  grade: side result
  back_translation: |
    In the lift model, for p not 0 or 1, al^2 < 1, C != 0, q2 != 0: (M_CT - p(1-p)C)/(M_TC - p(1-p)C) = al.
- alias: eq19_identification
  label: "Equation (19)"
  grade: matched
  back_translation: |
    If M is CC-undisturbed relative to m and 0 < p < 1, then the alpha defined above equals
    (E M_CT - (p/(1-p)) E M_CC) / (E M_TC - (p/(1-p)) E M_CC), with x/0 = 0 on both sides.
- alias: eq20_geometric
  label: "Equation (20)"
  grade: regularity
  back_translation: |
    For abs(al) below 1 and any q1: q1 times the sum over all natural k of al^k equals q1/(1-al).
- alias: eq20_full_rollout
  label: "Equation (20)"
  grade: regularity
  back_translation: |
    In the model, for C != 0: M_TT at p = 1 divided by M_CC at p = 0, minus 1, equals q1/(1-al).
- alias: eq21_printed_counterexample
  label: "Equation (21)"
  grade: counterexample
  back_translation: |
    At p = 1/2, al = 0, q1 = 1, C = 1, the model's M_TT differs from (q1/(1-al)) (p^2/(1-p^2)) M_CC.
- alias: eq21_corrected
  label: "Equation (21)"
  grade: repair
  back_translation: |
    For p != 1 and any al, q1, C: M_TT = (1 + q1/(1-al)) (p^2/(1-p)^2) M_CC.
- alias: lift_model_E
  label: "Equation (21)"
  grade: side result
  back_translation: |
    Let each pair's messages be m_ij (1 + l_ab), with l_TT = q1/(1-al), l_TC = q2/(1-al^2), l_CT = q2 al/(1-al^2), l_CC = 0. Under Bernoulli(p), 0 < p < 1, the four expected class totals are the model's M_TT, M_TC, M_CT, M_CC with C = sum over i != j of m_ij.
- alias: eq22_pct_lift
  label: "Equation (22)"
  grade: matched
  back_translation: |
    Definition: lift(A, nA, B, nB) = (A/nA)/(B/nB) - 1.
- alias: eq22_lift_send
  label: "Equation (22)"
  grade: matched
  back_translation: |
    Definition in the lift model: send lift = lift(M_TT + M_TC, p, M_CT + M_CC, 1-p).
- alias: eq22_pct_lift_scale
  label: "Equation (22)"
  grade: side result
  back_translation: |
    For n != 0: lift(a, p n, b, (1-p) n) = lift(a, p, b, 1-p).
- alias: eq23_lift_recv
  label: "Equation (23)"
  grade: matched
  back_translation: |
    Definition in the lift model: receive lift = lift(M_TT + M_CT, p, M_TC + M_CC, 1-p).
- alias: prop1
  label: "Proposition 1"
  grade: repair
  back_translation: |
    For 0 < p < 1, al^2 < 1, C != 0, u != -1, and q1 = (1+u) q with q2 = q:
    send lift + receive lift - (q1/(1-al)) (1 + 2pu)/(1+u) = O(q^2) as q tends to 0.
- alias: prop1_printed_u_counterexample
  label: "Proposition 1"
  grade: counterexample
  back_translation: |
    At p = 1/4, al = 0, C = 1, q1 = 2q, q2 = q, with u = q2/q1 - 1: send lift + receive lift - (q1/(1-al)) (1 + 2pu)/(1+u) is not O(q^2) as q tends to 0.
- alias: prop1_total_lift
  label: "Proposition 1"
  grade: regularity
  back_translation: |
    For 0 < p < 1, al^2 < 1, C != 0, u != -1, q1 = (1+u) q, q2 = q, and either p = 1/2 or u = 0:
    send lift + receive lift - q1/(1-al) = O(q^2) as q tends to 0.
- alias: prop1_lift_send_closed
  label: "Proposition 1"
  grade: side result
  back_translation: |
    For 0 < p < 1, al^2 < 1, C != 0, 1 - al^2 + p q al != 0, q1 = (1+u) q, q2 = q:
    send lift = q (1 + pu(1+al)) / (1 - al^2 + p q al).
- alias: prop1_lift_recv_closed
  label: "Proposition 1"
  grade: side result
  back_translation: |
    For 0 < p < 1, al^2 < 1, C != 0, 1 - al^2 + p q != 0, q1 = (1+u) q, q2 = q:
    receive lift = q (al + pu(1+al)) / (1 - al^2 + p q).
- alias: remark_prop1_half
  label: "Remark after Proposition 1"
  grade: regularity
  back_translation: |
    For u != -1: (1 + 2 (1/2) u)/(1+u) = 1.
- alias: remark_prop1_under
  label: "Remark after Proposition 1"
  grade: regularity
  back_translation: |
    For u above -1, if (p below 1/2 and u positive) or (p above 1/2 and u negative), then (1 + 2pu)/(1+u) < 1.
    This is a statement about the factor only; it reads as under-estimation when q1/(1-al) > 0.
- alias: remark_prop1_over
  label: "Remark after Proposition 1"
  grade: regularity
  back_translation: |
    For u above -1, if (p below 1/2 and u negative) or (p above 1/2 and u positive), then (1 + 2pu)/(1+u) exceeds 1.
- alias: prop2
  label: "Proposition 2"
  grade: repair
  back_translation: |
    For 0 < p < 1, al^2 < 1, C != 0, 1 + pu(1+al) != 0, q1 = (1+u) q, q2 = q:
    receive lift / send lift tends to (al + pu(1+al))/(1 + pu(1+al)) as q tends to 0 through nonzero values.
- alias: prop2_printed_counterexample
  label: "Proposition 2"
  grade: counterexample
  back_translation: |
    At p = 1/2, al = 0, u = 1, C = 1, receive lift / send lift does not tend to (al + p u al)/(1 + p u al) = 0 as q tends to 0.
- alias: prop2_tendsto_alpha
  label: "Proposition 2"
  grade: side result
  back_translation: |
    For 0 < p < 1, al^2 < 1, C != 0, and q1 = q2 = q: receive lift / send lift tends to al as q tends to 0 through nonzero values.
- alias: sec5_rejection_prob
  label: "§5 network-consistent permutation tests"
  grade: substitute
  back_translation: |
    Let M_ij(z) = 1 if i is treated and 0 otherwise. Then for i != j, M_ij does not change when only the arm of j changes. For an assignment z and recipient labels w, let T(z, w) be the mean over units j with w_j = 1 of the sum over i != j of M_ij(z), minus the same mean over units with w_j = 0 (0 if a label is unused). Let pv(z) be the Bernoulli(1/2) probability, over w given that both labels are used, that T(z, w) is at most T(z, z). For a nonempty population of n units and any level al of at least 1/(2^n - 2), the Bernoulli(1/2) probability that z has both arms nonempty and pv(z) is at most al equals 1 - 2/2^n.
- alias: sec5_level_fails
  label: "§5 network-consistent permutation tests"
  grade: substitute
  back_translation: |
    In the same example with n at least 3: M_ij does not depend on the arm of j, and the Bernoulli(1/2) probability that both arms are nonempty and pv(z) is at most 1/(2^n - 2) exceeds 1/(2^n - 2).
```

## Proof sketches

```yaml
- label: "§1 stylized example"
  sketch: |
    `stylizedOutcome m` gives every unit `2m` as soon as some unit is treated and `m` otherwise.
    For `stylized_dim_eq_zero`, `BothArms` provides a treated unit, so every outcome is `2m`; both
    arm means are then `2m` (the arm sizes are positive by `sum_unitTreatInd_pos` and
    `sum_one_sub_unitTreatInd_pos`) and `dim` is `0`. For `stylized_gate`, on a nonempty population
    `gate` averages `2m - m` over the units, which is `m`.
- label: "Equation (6)"
  sketch: |
    Definitions only, from `ExperimentLib.Dyadic`: `classTotal M a b z` sums `M i j z` over ordered
    pairs `i ≠ j` with `z i = a` and `z j = b`, `classCount` is the same sum of ones, and
    `classCountDiag` also counts the pairs `i = j`, as the printed `∑_{i,j}` literally does.
- label: "Equation (7)"
  sketch: |
    `E_placebo` (from `E_classTotal_common`) gives `E M_ab = w_a w_b ∑_{i ≠ j} m_ij`, with
    `w_true = p` and `w_false = 1 - p`, when messages do not depend on the assignment. At `p = 1/2`
    all four products `w_a w_b` equal `1/4`.
- label: "Equation (8)"
  sketch: |
    `E_classCount` gives `n (n - 1) w_a w_b` for pairs `i ≠ j`, and `E_classCountDiag` adds
    `n w_a` when `a = b`. At `p = 1/2` and `n ≥ 1` the TT count is therefore `n (n - 1)/4` off the
    diagonal and `n (n + 1)/4` with it, neither equal to the printed `n²/4`
    (`eq8_printed_false`), while every off-diagonal class has expectation `n (n - 1)/4`
    (`eq8_corrected`).
- label: "Equation (9)"
  sketch: |
    `E_classCount` is `E_classTotal_common` applied to the constant outcome `1`, with
    `pairTotal_one` counting the `n (n - 1)` ordered pairs; this gives the four corrected
    expectations (`eq9_corrected`). The printed `E N_TT / n² = p²` fails for `n ≥ 1` and
    `0 < p < 1` with or without the diagonal, since the two values are `p² (n - 1)/n` and
    `p² (n - 1)/n + p/n` (`eq9_printed_false`).
- label: "Equation (10)"
  sketch: |
    The Bernoulli law is unchanged when units are permuted (`bern_E_comp_perm`), and so are the
    class count and the event that the class is nonempty. Permutations carry any ordered pair of
    distinct units to any other (Mathlib's `Equiv.Perm.isMultiplyPretransitive`), so the expected
    share `E(1{z_i = a, z_j = b}/N_ab ; N_ab > 0)` is one number `k` for all `n(n - 1)` pairs.
    Summing the shares gives `n(n - 1) k = P(N_ab > 0)`, which is positive for `n ≥ 2`, and weighting
    them by `m_ij` gives `E(M_ab/N_ab ; N_ab > 0) = k S`. Dividing, the conditional expectation is
    `S/(n(n - 1))` for every class (`perEdge_eq`), which gives the four-way equality.
- label: "Equation (11)"
  sketch: |
    Substitute `E M_ab = w_a w_b ∑_{i ≠ j} m_ij` (`E_placebo`) into the three equalities; each
    side reduces to `(1 - p)²` times the pair total after `field_simp`.
- label: "Equation (12)"
  sketch: |
    Control senders' messages equal a baseline `m` under every assignment, so both the CT and the
    CC class satisfy the hypothesis of `E_classTotal_common`, giving expectations
    `(1 - p) p S` and `(1 - p)² S`. Multiplying the first by `(1 - p)/p` gives the second.
- label: "§3 affinity contrast"
  sketch: |
    The contrast is evaluated on the model totals `mTT`, `mTC`, `mCT`, `mCC`. With `q₁ = q₂ = q`
    the normalized TT term carries the whole extra `q/(1 - α)` while the averaged mixed classes
    carry half of it, leaving `(1 - p)² C q / (2 (1 - α))`, nonzero when the treatment has an
    effect. Summing TC and CT instead of averaging them and adding back `E M_CC` gives
    `(1 - p)² C (q₁ - q₂)/(1 - α)`, which vanishes exactly when `q₁ = q₂`.
- label: "Equation (13)"
  sketch: |
    In the TC, CT, and CC classes at least one endpoint is in control, so messages are at baseline
    and `E_classTotal_common` gives `E M_ab = w_a w_b S`; the three normalized values are all
    `(1 - p)² S`. In the TT class the realized total is at least the placebo total under every
    assignment, and larger under one of them. Every assignment has positive probability, so the
    expectation is strictly larger (`bern_E_lt`) than the placebo value `p² S` from `E_placebo`,
    and multiplying by `(1 - p)²/p²` gives the inequality.
- label: "Equation (14)"
  sketch: |
    `E_placebo`: a placebo outcome does not depend on the assignment, so `E_classTotal_common`
    gives `E M_ab = w_a w_b S`, with each pair's two arms independent. The printed chain of
    equalities is this after dividing by `w_a w_b`, in expectation rather than for realized totals.
- label: "Equation (15)"
  sketch: |
    `CCUndisturbed` states that the realized CC total equals that of the placebo world under every
    assignment. `E_ccTotal_of_undisturbed` replaces the outcome by the placebo one inside the
    expectation and applies `E_placebo`, giving `(1 - p)² S`.
- label: "Equation (16)"
  sketch: |
    A definition, `TTRampInvariant`: `E_p M_TT = p²` times the TT total with everyone treated. This
    is the normalized reading of the assumption; it enters Equation (17) as a hypothesis.
- label: "Equation (17)"
  sketch: |
    Rewrite `E M_TT` by `TTRampInvariant` and `E M_CC` by `E_ccTotal_of_undisturbed`, so the two
    normalized observables are the TT total at full rollout and the placebo pair total `S`. The
    placebo TT total with everyone treated is also `S`, which gives the identity.
- label: "Equation (18)"
  sketch: |
    `alphaDef` is the ratio of expected extra CT messages to expected extra TC messages over the
    placebo world. In the lift model `alpha_model` subtracts the placebo total `p (1 - p) C` from
    `mCT` and `mTC`; the remainders are `α` times and one times `p (1 - p) C q₂/(1 - α²)`, which is
    nonzero, so their ratio is `α`.
- label: "Equation (19)"
  sketch: |
    Undisturbed CC edges give `E M_CC = (1 - p)² S`, so `p/(1 - p)` times it is `p (1 - p) S`,
    which by `E_placebo` is the placebo expectation of both the TC and the CT totals. Substituting
    into numerator and denominator turns `alphaDef` into the observable ratio.
- label: "Equation (20)"
  sketch: |
    `eq20_geometric` is Mathlib's `tsum_geometric_of_abs_lt_one` multiplied by `q₁`.
    `fullRolloutLift` evaluates `mTT` at `p = 1` and `mCC` at `p = 0`, whose ratio minus one is
    `q₁/(1 - α)`.
- label: "Equation (21)"
  sketch: |
    At `p = 1/2`, `α = 0`, `q₁ = C = 1` the model's `M_TT` is `1/2` and the printed right side is
    `1/12` (`eq21_printed_counterexample`): the baseline term `1 +` is missing and `(1 - p)²` is
    printed as `1 - p²`. The corrected identity `M_TT = (1 + q₁/(1 - α)) p²/(1 - p)² M_CC` is
    algebra on `mTT` and `mCC` (`eq21_corrected`). `liftModel_E` shows that the four model totals
    are the Bernoulli expectations of baseline messages multiplied by one plus the class lift.
- label: "Equation (22)"
  sketch: |
    Definitions: `pctLift` is `(a/n_a)/(b/n_b) - 1`, and `liftSend` applies it to `M_TT + M_TC`
    over `p` and `M_CT + M_CC` over `1 - p` in the model. `pctLift_scale` cancels the population
    size when the arm sizes are `p n` and `(1 - p) n`.
- label: "Equation (23)"
  sketch: |
    A definition: `liftRecv` is `pctLift` applied to the received totals `M_TT + M_CT` over `p`
    and `M_TC + M_CC` over `1 - p` in the lift model.
- label: "Proposition 1"
  sketch: |
    With `q₁ = (1 + u) q₂`, the exact lifts are `q₂ (1 + pu(1+α))/(1 - α² + p q₂ α)`
    (`liftSend_closed`) and `q₂ (α + pu(1+α))/(1 - α² + p q₂)` (`liftRecv_closed`). Near `q₂ = 0`
    the denominators are nonzero, and the sum minus `(q₁/(1-α)) (1+2pu)/(1+u)` equals `q₂²` times
    a function continuous at `0`, hence is `O(q₂²)` (`prop1_isBigO`). With the printed
    `u = q₂/q₁ - 1`, at `p = 1/4`, `α = 0`, `q₁ = 2 q₂`, subtracting the two errors would make
    `(3/2) q₂` an `O(q₂²)` term, which `eq_zero_of_mul_isBigO_sq` rules out.
    In the two recommended cases, `p = 1/2` or `u = 0`, the factor `(1+2pu)/(1+u)` is `1`, so the
    sum is the total lift up to `O(q₂²)` (`prop1_total_lift`).
- label: "Remark after Proposition 1"
  sketch: |
    At `p = 1/2` the numerator `1 + 2pu` equals `1 + u`, so the factor is `1`. For `u > -1` the
    factor is below or above `1` according to the sign of `(2p - 1) u`, which the two theorems
    check case by case after clearing the positive denominator.
- label: "Proposition 2"
  sketch: |
    Divide the closed forms `liftRecv_closed` and `liftSend_closed`: the factor `q₂` cancels for
    `q₂ ≠ 0`, and the remaining function is continuous at `0` with value
    `(α + pu(1+α))/(1 + pu(1+α))` (`prop2_tendsto`). At `p = 1/2`, `α = 0`, `u = 1` this is `1/3`
    while the printed expression is `0`, so uniqueness of limits refutes the print. At `u = 0` the
    limit is `α` (`prop2_tendsto_alpha`).
- label: "§5 network-consistent permutation tests"
  sketch: |
    A substitute, not a proof of a claim in the paper. Treated members message everyone else and
    controls no one, so no message depends on its recipient's arm. For recipient labels `w`, the
    difference in mean messages received is `-1` plus two nonnegative shares of units whose label
    differs from their real arm (`recipContrast_sendAll`); it is therefore at most `-1` only for
    `w = z` (`recipContrast_sendAll_le_iff`), and equals `-1` there. At `p = 1/2` all assignments
    have probability `1/2^n` and both arms are nonempty with probability `1 - 2/2^n`
    (`bernHalf_Pr_bothArms`), so the p-value is `1/(2^n - 2)` at every such assignment
    (`recipPval_sendAll`). The test then rejects at all of them, and for `n ≥ 3` their probability
    exceeds the level.
```

## Verification

- `scripts/lake-locked.sh build ExperimentLib.Papers.SaintJacquesSorensonChenXu.Paper`: builds,
  no `sorry`.
- `scripts/axcheck.sh SaintJacquesSorensonChenXu`: all 49 aliases use only `propext`,
  `Classical.choice`, and `Quot.sound`.
- `scripts/check-outline-coverage.py --require` and `scripts/check-note-outline.py --require`
  pass; `typos` is clean.
- Mirror test (20 checks): class expectations by enumeration, the pair counts with and without
  the diagonal, the conditional reading of Equation (10), Equation (13) with
  outcomes that depend on a third unit, the identification by enumeration, the closed forms and
  first-order coefficients of the lift model, the counterexamples to Propositions 1 and 2 and
  Equation (21), the affinity contrast, and the §5 relabelling examples.
- Review (step 9): a re-derivation review and a back-translation review were done on 2026-12-28 and
  their fixes applied. The grades of `eq10_placebo`, `eq10_value`, `eq13_perfect_affinity`,
  `prop1_total_lift`, `sec5_rejection_prob`, and `sec5_level_fails` were written by the agent that wrote or restated
those theorems and checked by an independent reader on 2026-12-28.

## Upstream results used

- `ExperimentLib.Dyadic.E_two`, `ExperimentLib.Dyadic.cell_bernoulli`,
  `ExperimentLib.Dyadic.bd` (`Core/Dyadic/Dyadic.lean`).
- `Causalean.Experimentation.DesignBased.FiniteDesign.E_sum`, `E_congr`, `E_mul_const`.
- `ExperimentLib.dim`, `ExperimentLib.BothArms`, `ExperimentLib.gate`,
  `ExperimentLib.Statistics.DesignBased.condE`.
- Mathlib: `tsum_geometric_of_abs_lt_one`, `Asymptotics.IsBigO.mul`,
  `Filter.Tendsto.isBigO_one`, `Asymptotics.isLittleO_pow_id`,
  `MulAction.is_two_pretransitive_iff`, `Equiv.Perm.isMultiplyPretransitive`.
