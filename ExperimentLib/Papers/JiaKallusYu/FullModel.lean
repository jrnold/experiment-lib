/-
Jia, Kallus & Yu (arXiv:2312.15574v6), §2.1: the full Markov outcome model, with random state
paths and noise, and a derivation of every model hypothesis from it.

`Markov.lean` works with conditional means only. Here the environment `ω` is the whole state
path of every unit together with the noise, so `Y_{it} = μ_{it}(S_{it}, W_{·t}) + ε_{it}` is a
random variable on a finite probability space, as in the paper.

* `Path St n`: state paths `(S_{−1}, S_0, …, S_{n−1})` (index `0` is the initial state, index
  `t + 1` is the state at round `t`); `Path.get x : ℕ → St` reads them.
* `Markov.pathLaw D i w n`: the law of unit `i`'s path given `W = w`, started from `D i`: the
  initial state is drawn from `D i`, then each step from the kernel `P i n (W_{·n})`.
  `pathE` is its expectation of a function of `Path.get x`.
* `pathE_prefix` (a path functional that reads only indices `≤ m` does not see later steps),
  `pathE_marg` (index `n + 1` has the law `Markov.law D i w n`) and `pathE_two` (the Markov
  property: `E[f(S_a) g(S_{a+k})] = E[f(S_a) ⟨δ_{S_a} P_a ⋯ P_{a+k−1}, g⟩]`).
* `cov_path_eq`, `abs_cov_path_le`: for `f, g ∈ [0, 1]` and rapid mixing at rate `ρ`,
  `|Cov(f(S_a), g(S_{a+k}))| ≤ ρ^k`, because `d_TV(δ_s Pᵏ, δ_u Pᵏ) ≤ ρ^k`.
* `Markov.fullModel ν ε`: independent initial states `Mk.init i`, independent transitions across
  units given `W`, and independent noise `ε_{it} ~ ν_{it}` with mean zero. `full_m`: its
  conditional means are `Markov.mean`. `full_meanBounded`, `full_causal`, `full_mixing`,
  `full_condCov`, `full_secondMoment`: it satisfies every hypothesis of `Model.mse_le`, with
  `M₂ = 1 + σ²`. So the abstract layer's `CondCov` is a theorem about the paper's model, not an
  extra assumption, once the initial states are independent.
* `Markov.latentModel Dθ D`: a joint initial law over `S^N`, written as a latent `θ ~ Dθ` with
  unit `i` started from `D θ i`, and the same per-unit kernels (the paper's independence
  across units excludes this case; it shows that the assumption is needed). `latent_m`,
  `latent_cc_ne`: means and cross-unit conditional covariances.
* Copy chain (`CopyChain.lean`): `CopyChain.fwd_true_sub` (a start in state 1 rather than 0
  raises `P(S_{a+k} = 1)` by exactly `ρ^k`) and `CopyChain.full_cc` (the exact same-unit
  conditional covariance `W_{it} W_{it'} p_t(1 − p_t) ρ^{t'−t}`).
-/
module

public import ExperimentLib.Papers.JiaKallusYu.Variance
public import ExperimentLib.Papers.JiaKallusYu.CopyChain

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased
open ExperimentLib

set_option linter.unusedSectionVars false

namespace JiaKallusYu

universe u

/-! ### State paths -/

/-- [State paths of length `n + 1`](goal) over [a state space](hyp:St). -/
def Path (St : Type u) : ℕ → Type u
  | 0 => St
  | n + 1 => Path St n × St

instance instFintypePath (St : Type u) [Fintype St] : ∀ n, Fintype (Path St n)
  | 0 => (inferInstance : Fintype St)
  | n + 1 => @instFintypeProd (Path St n) St (instFintypePath St n) _

namespace Path

variable {St : Type u}

/-- The [entry at index `m`](goal) of [a path](hyp:x) (the last entry past the end). -/
def get : {n : ℕ} → Path St n → ℕ → St
  | 0, x, _ => x
  | n + 1, x, m => if m = n + 1 then (show Path St n × St from x).2
      else get (show Path St n × St from x).1 m

lemma get_succ {n : ℕ} (x : Path St n) (s : St) :
    get (n := n + 1) (x, s) = Function.update (get x) (n + 1) s := by
  funext m
  rw [Function.update_apply]
  rfl

end Path

/-- The [law of one transition from state `s`](goal) under [a kernel](hyp:P). -/
noncomputable def rowDesign {St : Type u} [Fintype St] (P : St → St → ℝ)
    (h0 : ∀ s s', 0 ≤ P s s') (h1 : ∀ s, ∑ s', P s s' = 1) (s : St) : FiniteDesign St :=
  ⟨P s, h0 s, h1 s⟩

/-! ### Point masses and duality -/

section Dirac

variable {St : Type u} [Fintype St] [DecidableEq St]

/-- The [point mass `δ_s`](goal). -/
def dirac (s : St) : St → ℝ := fun u => if u = s then 1 else 0

lemma dirac_isProb (s : St) : IsProb (dirac s) :=
  ⟨fun u => by unfold dirac; split_ifs <;> norm_num, by simp [dirac]⟩

lemma sum_dirac_mul (s : St) (g : St → ℝ) : ∑ u, dirac s u * g u = g s := by
  simp [dirac]

omit [DecidableEq St] in
/-- [`⟨fP, g⟩ = ⟨f, Pg⟩`](goal). -/
lemma sum_push_mul (f : St → ℝ) (P : St → St → ℝ) (g : St → ℝ) :
    ∑ s', push f P s' * g s' = ∑ s, f s * ∑ s', P s s' * g s' := by
  unfold push
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => by ring

end Dirac

variable {U K : Type*} [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K]

/-! ### Finite-design helpers -/

section Helpers

variable {Ω : Type*} [Fintype Ω]

lemma E_const_add (D : FiniteDesign Ω) (c : ℝ) (X : Ω → ℝ) :
    D.E (fun z => c + X z) = c + D.E X := by
  rw [D.E_add (fun _ => c) X, FiniteDesign.E_const]

lemma cov_const_add (D : FiniteDesign Ω) (c c' : ℝ) (X Y : Ω → ℝ) :
    D.Cov (fun z => c + X z) (fun z => c' + Y z) = D.Cov X Y := by
  unfold FiniteDesign.Cov
  rw [E_const_add, E_const_add]
  exact FiniteDesign.E_congr _ fun z => by ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]

/-- [Covariances of two functions of one coordinate of a product](goal) are computed under
that coordinate's law. -/
lemma cov_prod_apply (D : ∀ i, FiniteDesign (α i)) (j : ι) (f g : α j → ℝ) :
    (prodDesign D).Cov (fun w => f (w j)) (fun w => g (w j)) = (D j).Cov f g := by
  rw [FiniteDesign.Cov_eq, FiniteDesign.Cov_eq,
    FiniteDesign.E_prod_apply D j (fun a => f a * g a), FiniteDesign.E_prod_apply,
    FiniteDesign.E_prod_apply]

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (α i)] in
lemma readsOnly_apply (j : ι) {β : Type*} (f : α j → β) :
    Statistics.DesignBased.ReadsOnly (α := α) {j} (fun w => f (w j)) := by
  intro w w' h
  simp only [h j (Finset.mem_singleton_self j)]

/-- [Functions of two different coordinates of a product are uncorrelated](goal). -/
lemma cov_prod_apply_ne (D : ∀ i, FiniteDesign (α i)) {j j' : ι} (h : j ≠ j') (f : α j → ℝ)
    (g : α j' → ℝ) :
    (prodDesign D).Cov (fun w => f (w j)) (fun w => g (w j')) = 0 :=
  Statistics.DesignBased.Cov_eq_zero_of_disjoint D (Finset.disjoint_singleton.mpr h)
    (readsOnly_apply j f) (readsOnly_apply j' g)

end Helpers

/-! ### Path laws -/

namespace Markov

variable {S : Setup U K} {St : Type u} [Fintype St] [DecidableEq St] (Mk : Markov S St)

/-- The [law of unit `i`'s path of length `n + 1`](goal) given [`W = w`](hyp:w), started from
[initial laws `D`](hyp:D,hD). -/
noncomputable def pathLaw (D : U → St → ℝ) (hD : ∀ i, IsProb (D i)) (i : U)
    (w : U → Fin S.T → Bool) : (n : ℕ) → FiniteDesign (Path St n)
  | 0 => ⟨D i, (hD i).1, (hD i).2⟩
  | n + 1 => mixDesign (pathLaw D hD i w n)
      (fun x => rowDesign (Mk.P i n (col w n)) (Mk.P_nonneg i n _) (Mk.P_sum i n _)
        (Path.get x n))

/-- The [expectation of a path functional](goal) `Φ(S_{−1}, S_0, …)` under `pathLaw`. -/
noncomputable def pathE (D : U → St → ℝ) (hD : ∀ i, IsProb (D i)) (i : U)
    (w : U → Fin S.T → Bool) (n : ℕ) (Φ : (ℕ → St) → ℝ) : ℝ :=
  (Mk.pathLaw D hD i w n).E (fun x => Φ (Path.get x))

variable (D : U → St → ℝ) (hD : ∀ i, IsProb (D i)) (i : U) (w : U → Fin S.T → Bool)

omit [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K] [DecidableEq St] in
lemma E_pathLaw_succ (n : ℕ) (F : Path St (n + 1) → ℝ) :
    (Mk.pathLaw D hD i w (n + 1)).E F
      = (Mk.pathLaw D hD i w n).E
          (fun x => ∑ s, Mk.P i n (col w n) (Path.get x n) s * F (x, s)) :=
  E_mixDesign (Mk.pathLaw D hD i w n)
    (fun x => rowDesign (Mk.P i n (col w n)) (Mk.P_nonneg i n _) (Mk.P_sum i n _)
      (Path.get x n)) F

omit [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K] [DecidableEq St] in
lemma pathE_congr (n : ℕ) {Φ Ψ : (ℕ → St) → ℝ} (h : ∀ y, Φ y = Ψ y) :
    Mk.pathE D hD i w n Φ = Mk.pathE D hD i w n Ψ :=
  FiniteDesign.E_congr _ fun _ => h _

omit [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K] [DecidableEq St] in
lemma pathE_zero (Φ : (ℕ → St) → ℝ) :
    Mk.pathE D hD i w 0 Φ = ∑ s, D i s * Φ (fun _ => s) := rfl

omit [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K] [DecidableEq St] in
/-- [One more step of the path](goal): integrate the new state against the kernel. -/
lemma pathE_succ (n : ℕ) (Φ : (ℕ → St) → ℝ) :
    Mk.pathE D hD i w (n + 1) Φ
      = Mk.pathE D hD i w n (fun y => ∑ s, Mk.P i n (col w n) (y n) s
          * Φ (Function.update y (n + 1) s)) := by
  unfold pathE
  rw [E_pathLaw_succ]
  refine FiniteDesign.E_congr _ fun x => ?_
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Path.get_succ]

/-- **Prefix functionals.** If [`Φ` reads only indices `≤ m`](hyp:hΦ), [its expectation does not
depend on the path length past `m`](goal). -/
lemma pathE_prefix (m : ℕ) (Φ : (ℕ → St) → ℝ)
    (hΦ : ∀ y y' : ℕ → St, (∀ k ≤ m, y k = y' k) → Φ y = Φ y') :
    ∀ k, Mk.pathE D hD i w (m + k) Φ = Mk.pathE D hD i w m Φ
  | 0 => rfl
  | k + 1 => by
      rw [← Nat.add_assoc, pathE_succ, ← pathE_prefix m Φ hΦ k]
      refine Mk.pathE_congr D hD i w _ fun y => ?_
      have : ∀ s, Φ (Function.update y (m + k + 1) s) = Φ y := fun s =>
        hΦ _ _ fun j hj => Function.update_of_ne (by omega) _ _
      simp_rw [this, ← Finset.sum_mul, Mk.P_sum, one_mul]

lemma pathE_prefix' {m n : ℕ} (hmn : m ≤ n) (Φ : (ℕ → St) → ℝ)
    (hΦ : ∀ y y' : ℕ → St, (∀ k ≤ m, y k = y' k) → Φ y = Φ y') :
    Mk.pathE D hD i w n Φ = Mk.pathE D hD i w m Φ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  exact Mk.pathE_prefix D hD i w m Φ hΦ k

/-- **Marginal law.** [The state at index `n + 1` (round `n`) has law `law D i w n`](goal). -/
lemma pathE_marg : ∀ (n : ℕ) (g : St → ℝ),
    Mk.pathE D hD i w (n + 1) (fun y => g (y (n + 1))) = ∑ s, Mk.law D i w n s * g s
  | 0, g => by
      rw [pathE_succ, pathE_zero]
      simp only [Function.update_self]
      show _ = ∑ s, push (D i) (Mk.P i 0 (col w 0)) s * g s
      rw [sum_push_mul]
  | n + 1, g => by
      rw [pathE_succ]
      simp only [Function.update_self]
      rw [pathE_marg n (fun u => ∑ s, Mk.P i (n + 1) (col w (n + 1)) u s * g s)]
      show _ = ∑ s, push (Mk.law D i w n) (Mk.P i (n + 1) (col w (n + 1))) s * g s
      rw [sum_push_mul]

/-- The [law after `k` more steps from index `a`](goal), started from [a vector](hyp:f). -/
noncomputable def fwd (a : ℕ) : ℕ → (St → ℝ) → St → ℝ
  | 0, f => f
  | k + 1, f => push (fwd a k f) (Mk.P i (a + k) (col w (a + k)))

lemma fwd_isProb (a : ℕ) {f : St → ℝ} (hf : IsProb f) : ∀ k, IsProb (Mk.fwd i w a k f)
  | 0 => hf
  | k + 1 => push_isProb (fwd_isProb a hf k) (Mk.P_nonneg _ _ _) (Mk.P_sum _ _ _)

/-- [`d_TV(f Pᵏ, g Pᵏ) ≤ ρᵏ d_TV(f, g)`](goal) under [rapid mixing](hyp:hρ,hc). -/
lemma tv_fwd_le {ρ : ℝ} (hρ : 0 ≤ ρ) (hc : Mk.Contraction ρ) (a : ℕ) {f g : St → ℝ}
    (hf : IsProb f) (hg : IsProb g) :
    ∀ k, tv (Mk.fwd i w a k f) (Mk.fwd i w a k g) ≤ ρ ^ k * tv f g
  | 0 => by simp [fwd]
  | k + 1 => by
      calc tv (Mk.fwd i w a (k + 1) f) (Mk.fwd i w a (k + 1) g)
          ≤ ρ * tv (Mk.fwd i w a k f) (Mk.fwd i w a k g) :=
            hc _ _ _ _ _ (Mk.fwd_isProb i w a hf k) (Mk.fwd_isProb i w a hg k)
        _ ≤ ρ * (ρ ^ k * tv f g) :=
            mul_le_mul_of_nonneg_left (tv_fwd_le hρ hc a hf hg k) hρ
        _ = ρ ^ (k + 1) * tv f g := by ring

/-- **Markov property.** [`E[f(S_a) g(S_{a+k})] = E[f(S_a) ⟨δ_{S_a} P_a ⋯ P_{a+k−1}, g⟩]`](goal). -/
lemma pathE_two (a : ℕ) : ∀ (k : ℕ) (f g : St → ℝ),
    Mk.pathE D hD i w (a + k) (fun y => f (y a) * g (y (a + k)))
      = Mk.pathE D hD i w a (fun y => f (y a) * ∑ u, Mk.fwd i w a k (dirac (y a)) u * g u)
  | 0, f, g => by
      refine Mk.pathE_congr D hD i w _ fun y => ?_
      simp [fwd, sum_dirac_mul]
  | k + 1, f, g => by
      rw [← Nat.add_assoc, pathE_succ]
      have h1 : ∀ y : ℕ → St, (∑ s, Mk.P i (a + k) (col w (a + k)) (y (a + k)) s
            * (f (Function.update y (a + k + 1) s a)
              * g (Function.update y (a + k + 1) s (a + k + 1))))
          = f (y a) * (fun u => ∑ s, Mk.P i (a + k) (col w (a + k)) u s * g s) (y (a + k)) := by
        intro y
        simp only [Function.update_self, Function.update_of_ne (show a ≠ a + k + 1 by omega)]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by ring
      refine (Mk.pathE_congr D hD i w _ h1).trans ((pathE_two a k f
        (fun u => ∑ s, Mk.P i (a + k) (col w (a + k)) u s * g s)).trans ?_)
      refine Mk.pathE_congr D hD i w _ fun y => ?_
      show _ = f (y a) * ∑ u, push (Mk.fwd i w a k (dirac (y a)))
        (Mk.P i (a + k) (col w (a + k))) u * g u
      rw [sum_push_mul]

/-- **Same-unit covariance, exact form.** For [rounds `n` and `n + k` inside the
horizon](hyp:hN), [`Cov(f(S_n), g(S_{n+k})) = Σ_s L(s) f(s) (H(s) − Σ_u L(u) H(u))`](goal),
where `L = law D i w n` and `H(s) = ⟨δ_s P_{n+1} ⋯ P_{n+k}, g⟩`. -/
theorem cov_path_eq (N n k : ℕ) (hN : n + 1 + k ≤ N) (f g : St → ℝ) :
    (Mk.pathLaw D hD i w N).Cov (fun x => f (Path.get x (n + 1)))
        (fun x => g (Path.get x (n + 1 + k)))
      = ∑ s, Mk.law D i w n s * f s
          * ((∑ u, Mk.fwd i w (n + 1) k (dirac s) u * g u)
            - ∑ s', Mk.law D i w n s' * ∑ u, Mk.fwd i w (n + 1) k (dirac s') u * g u) := by
  set H : St → ℝ := fun s => ∑ u, Mk.fwd i w (n + 1) k (dirac s) u * g u
  have hL := (Mk.law_isProb hD i w n).2
  rw [FiniteDesign.Cov_eq]
  have e1 : (Mk.pathLaw D hD i w N).E
      (fun x => f (Path.get x (n + 1)) * g (Path.get x (n + 1 + k)))
      = ∑ s, Mk.law D i w n s * (f s * H s) := by
    show Mk.pathE D hD i w N (fun y => f (y (n + 1)) * g (y (n + 1 + k))) = _
    rw [Mk.pathE_prefix' D hD i w hN _ (fun y y' h => by rw [h _ (by omega), h _ le_rfl]),
      pathE_two, ← Mk.pathE_marg D hD i w n (fun s => f s * H s)]
  have e2 : (Mk.pathLaw D hD i w N).E (fun x => f (Path.get x (n + 1)))
      = ∑ s, Mk.law D i w n s * f s := by
    show Mk.pathE D hD i w N (fun y => f (y (n + 1))) = _
    rw [Mk.pathE_prefix' D hD i w (show n + 1 ≤ N by omega) _
      (fun y y' h => by rw [h _ le_rfl]), pathE_marg]
  have e3 : (Mk.pathLaw D hD i w N).E (fun x => g (Path.get x (n + 1 + k)))
      = ∑ s, Mk.law D i w n s * H s := by
    show Mk.pathE D hD i w N (fun y => g (y (n + 1 + k))) = _
    rw [Mk.pathE_prefix' D hD i w hN _ (fun y y' h => by rw [h _ le_rfl])]
    have := Mk.pathE_two D hD i w (n + 1) k (fun _ => 1) g
    simp only [one_mul] at this
    rw [this, Mk.pathE_marg D hD i w n H]
  rw [e1, e2, e3, Finset.sum_mul]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s _ => by ring

/-- **Same-unit covariance decays (the `CondCov` bound).** Under [rapid mixing at rate
`ρ ≥ 0`](hyp:hρ,hc), for [`f, g` with values in `[0, 1]`](hyp:hf,hg), [`|Cov(f(S_n),
g(S_{n+k}))| ≤ ρ^k`](goal). -/
theorem abs_cov_path_le {ρ : ℝ} (hρ : 0 ≤ ρ) (hc : Mk.Contraction ρ) (N n k : ℕ)
    (hN : n + 1 + k ≤ N) {f g : St → ℝ} (hf : ∀ s, 0 ≤ f s ∧ f s ≤ 1)
    (hg : ∀ s, 0 ≤ g s ∧ g s ≤ 1) :
    |(Mk.pathLaw D hD i w N).Cov (fun x => f (Path.get x (n + 1)))
        (fun x => g (Path.get x (n + 1 + k)))| ≤ ρ ^ k := by
  rw [Mk.cov_path_eq D hD i w N n k hN f g]
  set L := Mk.law D i w n
  set H : St → ℝ := fun s => ∑ u, Mk.fwd i w (n + 1) k (dirac s) u * g u
  have hL := Mk.law_isProb hD i w n
  have hH : ∀ s u, |H s - H u| ≤ ρ ^ k := by
    intro s u
    refine (abs_sum_sub_le_tv (Mk.fwd_isProb i w (n + 1) (dirac_isProb s) k)
      (Mk.fwd_isProb i w (n + 1) (dirac_isProb u) k) hg).trans ?_
    refine (Mk.tv_fwd_le i w hρ hc (n + 1) (dirac_isProb s) (dirac_isProb u) k).trans ?_
    calc ρ ^ k * tv (dirac s) (dirac u) ≤ ρ ^ k * 1 :=
          mul_le_mul_of_nonneg_left (tv_le_one (dirac_isProb s) (dirac_isProb u))
            (by positivity)
      _ = ρ ^ k := mul_one _
  have hc' : ∀ s, |H s - ∑ s', L s' * H s'| ≤ ρ ^ k := by
    intro s
    have : H s - ∑ s', L s' * H s' = ∑ s', L s' * (H s - H s') := by
      rw [show ∑ s', L s' * (H s - H s') = (∑ s', L s') * H s - ∑ s', L s' * H s' by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring, hL.2, one_mul]
    rw [this]
    calc _ ≤ ∑ s', |L s' * (H s - H s')| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s', L s' * ρ ^ k := Finset.sum_le_sum fun s' _ => by
          rw [abs_mul, abs_of_nonneg (hL.1 s')]
          exact mul_le_mul_of_nonneg_left (hH s s') (hL.1 s')
      _ = ρ ^ k := by rw [← Finset.sum_mul, hL.2, one_mul]
  calc _ ≤ ∑ s, |L s * f s * (H s - ∑ s', L s' * H s')| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s, L s * ρ ^ k := Finset.sum_le_sum fun s _ => by
        rw [abs_mul, abs_mul, abs_of_nonneg (hL.1 s), abs_of_nonneg (hf s).1]
        calc L s * f s * |H s - ∑ s', L s' * H s'| ≤ L s * 1 * ρ ^ k :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hf s).2 (hL.1 s)) (hc' s) (abs_nonneg _)
                (by linarith [hL.1 s])
          _ = L s * ρ ^ k := by ring
    _ = ρ ^ k := by rw [← Finset.sum_mul, hL.2, one_mul]

/-- [The mean of `μ(S_t)` under the product of path laws](goal) is `Markov.mean`. -/
lemma E_prodPath_mu (t : Fin S.T) :
    (prodDesign fun j => Mk.pathLaw D hD j w S.T).E
        (fun x => Mk.μ i t (Path.get (x i) (t.val + 1)) (col w t.val))
      = Mk.mean D i t w := by
  rw [FiniteDesign.E_prod_apply (fun j => Mk.pathLaw D hD j w S.T) i
    (fun x => Mk.μ i t (Path.get x (t.val + 1)) (col w t.val))]
  show Mk.pathE D hD i w S.T (fun y => Mk.μ i t (y (t.val + 1)) (col w t.val)) = _
  rw [Mk.pathE_prefix' D hD i w (show t.val + 1 ≤ S.T by omega) _
    (fun y y' h => by rw [h _ le_rfl])]
  exact Mk.pathE_marg D hD i w t.val (fun s => Mk.μ i t s (col w t.val))

/-! ### The full model -/

variable {E : Type*} [Fintype E]

/-- The [full Markov model](goal): [independent noise `ε_{it}` drawn from `ν_{it}`](hyp:ν,ε),
independent initial states `Mk.init i`, and per-unit transitions given `W`. The environment is
every unit's state path together with the noise. -/
noncomputable def fullModel (ν : U × Fin S.T → FiniteDesign E) (ε : U × Fin S.T → E → ℝ) :
    Model S ((U → Path St S.T) × (U × Fin S.T → E)) where
  κ w := mixDesign (prodDesign fun j => Mk.pathLaw Mk.init Mk.init_isProb j w S.T)
    (fun _ => prodDesign (α := fun _ => E) ν)
  Y i t w z := Mk.μ i t (Path.get (z.1 i) (t.val + 1)) (col w t.val) + ε (i, t) (z.2 (i, t))

variable (ν : U × Fin S.T → FiniteDesign E) (ε : U × Fin S.T → E → ℝ)

/-- [The full model's conditional means are the Markov means](goal) when [the noise has mean
zero](hyp:hε). -/
theorem full_m (hε : ∀ a, (ν a).E (ε a) = 0) (i : U) (t : Fin S.T) (w : U → Fin S.T → Bool) :
    (Mk.fullModel ν ε).m i t w = Mk.mean Mk.init i t w := by
  unfold Model.m fullModel
  simp only
  rw [E_mixDesign]
  have h : ∀ θ : U → Path St S.T, (prodDesign (α := fun _ => E) ν).E
      (fun ω => Mk.μ i t (Path.get (θ i) (t.val + 1)) (col w t.val) + ε (i, t) (ω (i, t)))
      = Mk.μ i t (Path.get (θ i) (t.val + 1)) (col w t.val) := by
    intro θ
    rw [E_const_add, FiniteDesign.E_prod_apply (α := fun _ => E) ν (i, t) (ε (i, t)),
      hε, add_zero]
  rw [FiniteDesign.E_congr _ h]
  exact Mk.E_prodPath_mu Mk.init Mk.init_isProb i w t

theorem full_meanBounded (hε : ∀ a, (ν a).E (ε a) = 0) : (Mk.fullModel ν ε).MeanBounded := by
  intro i t w
  rw [Mk.full_m ν ε hε]
  have := Mk.markov_meanBounded i t w
  simpa [meanModel] using this

theorem full_causal (hε : ∀ a, (ν a).E (ε a) = 0) : (Mk.fullModel ν ε).Causal := by
  intro i t w w' h
  rw [Mk.full_m ν ε hε, Mk.full_m ν ε hε]
  have := Mk.markov_causal i t w w' h
  simpa [meanModel] using this

/-- **Lemma 2 for the full model.** [Rapid mixing at rate `ρ ≥ 0`](hyp:hρ,hc) [gives
`Mixing ρ`](goal). -/
theorem full_mixing (hε : ∀ a, (ν a).E (ε a) = 0) {ρ : ℝ} (hρ : 0 ≤ ρ) (hc : Mk.Contraction ρ) :
    (Mk.fullModel ν ε).Mixing ρ := by
  intro i t n w w' h
  rw [Mk.full_m ν ε hε, Mk.full_m ν ε hε]
  have := Mk.markov_mixing hρ hc i t n w w' h
  simpa [meanModel] using this

omit [Fintype K] [DecidableEq K] [DecidableEq St] in
/-- [The full model's conditional covariance between distinct unit-rounds](goal) is the
covariance of the state parts: the noise drops out. -/
theorem full_cc (hε : ∀ a, (ν a).E (ε a) = 0) {i i' : U} {t t' : Fin S.T}
    (hne : (i, t) ≠ (i', t')) (w : U → Fin S.T → Bool) :
    (Mk.fullModel ν ε).cc i t i' t' w
      = (prodDesign fun j => Mk.pathLaw Mk.init Mk.init_isProb j w S.T).Cov
          (fun θ => Mk.μ i t (Path.get (θ i) (t.val + 1)) (col w t.val))
          (fun θ => Mk.μ i' t' (Path.get (θ i') (t'.val + 1)) (col w t'.val)) := by
  unfold Model.cc fullModel
  simp only
  rw [cov_mixDesign]
  have h1 : ∀ θ : U → Path St S.T, (prodDesign (α := fun _ => E) ν).Cov
      (fun ω => Mk.μ i t (Path.get (θ i) (t.val + 1)) (col w t.val) + ε (i, t) (ω (i, t)))
      (fun ω => Mk.μ i' t' (Path.get (θ i') (t'.val + 1)) (col w t'.val)
        + ε (i', t') (ω (i', t'))) = 0 := by
    intro θ
    rw [cov_const_add]
    exact cov_prod_apply_ne (α := fun _ => E) ν hne _ _
  have h2 : ∀ (a : U) (s : Fin S.T) (θ : U → Path St S.T),
      (prodDesign (α := fun _ => E) ν).E
        (fun ω => Mk.μ a s (Path.get (θ a) (s.val + 1)) (col w s.val) + ε (a, s) (ω (a, s)))
      = Mk.μ a s (Path.get (θ a) (s.val + 1)) (col w s.val) := by
    intro a s θ
    rw [E_const_add, FiniteDesign.E_prod_apply (α := fun _ => E) ν (a, s) (ε (a, s)),
      hε, add_zero]
  rw [FiniteDesign.E_congr _ h1, FiniteDesign.E_const, zero_add]
  exact FiniteDesign.Cov_congr _ (h2 i t) (h2 i' t')

/-- **`CondCov ρ` holds for the full model.** Under [rapid mixing at rate `ρ ≥ 0`](hyp:hρ,hc)
and [mean-zero noise](hyp:hε), [same-unit conditional covariances are at most `ρ^{|t−t'|}`
and cross-unit ones vanish](goal). -/
theorem full_condCov (hε : ∀ a, (ν a).E (ε a) = 0) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hc : Mk.Contraction ρ) : (Mk.fullModel ν ε).CondCov ρ := by
  intro i t i' t' w hne
  rw [Mk.full_cc ν ε hε hne]
  by_cases hii : i = i'
  · subst hii
    have hcp := cov_prod_apply (fun j => Mk.pathLaw Mk.init Mk.init_isProb j w S.T) i
      (fun x => Mk.μ i t (Path.get x (t.val + 1)) (col w t.val))
      (fun x => Mk.μ i t' (Path.get x (t'.val + 1)) (col w t'.val))
    beta_reduce at hcp
    rw [if_pos rfl, hcp]
    rcases le_total t.val t'.val with hle | hle
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
      have hg : Model.gap t t' = k := by unfold Model.gap; omega
      have hk' : t'.val + 1 = t.val + 1 + k := by omega
      rw [hg]
      simp only [hk']
      exact Mk.abs_cov_path_le Mk.init Mk.init_isProb i w hρ hc S.T t.val k (by omega)
        (fun s => Mk.μ_mem i t s _) (fun s => Mk.μ_mem i t' s _)
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
      have hg : Model.gap t t' = k := by unfold Model.gap; omega
      have hk' : t.val + 1 = t'.val + 1 + k := by omega
      rw [hg, FiniteDesign.Cov_comm]
      simp only [hk']
      exact Mk.abs_cov_path_le Mk.init Mk.init_isProb i w hρ hc S.T t'.val k (by omega)
        (fun s => Mk.μ_mem i t' s _) (fun s => Mk.μ_mem i t s _)
  · have hcp := cov_prod_apply_ne (fun j => Mk.pathLaw Mk.init Mk.init_isProb j w S.T) hii
      (fun x => Mk.μ i t (Path.get x (t.val + 1)) (col w t.val))
      (fun x => Mk.μ i' t' (Path.get x (t'.val + 1)) (col w t'.val))
    beta_reduce at hcp
    rw [if_neg hii, hcp, abs_zero]

omit [Fintype K] [DecidableEq K] [DecidableEq St] in
/-- **Second moments.** With [mean-zero noise of variance at most `σ²`](hyp:hε,hσ), [`E[Y²|W]
≤ 1 + σ²`](goal). -/
theorem full_secondMoment (hε : ∀ a, (ν a).E (ε a) = 0) {σ2 : ℝ}
    (hσ : ∀ a, (ν a).E (fun e => ε a e ^ 2) ≤ σ2) : (Mk.fullModel ν ε).SecondMoment (1 + σ2) := by
  intro i t w
  unfold fullModel
  simp only
  rw [E_mixDesign]
  refine (FiniteDesign.E_mono _ fun θ => ?_).trans (FiniteDesign.E_const _ (1 + σ2)).le
  set c := Mk.μ i t (Path.get (θ i) (t.val + 1)) (col w t.val)
  have hc := Mk.μ_mem i t (Path.get (θ i) (t.val + 1)) (col w t.val)
  have h : (fun ω : U × Fin S.T → E => (c + ε (i, t) (ω (i, t))) ^ 2)
      = fun ω => c ^ 2 + (2 * c * ε (i, t) (ω (i, t)) + (fun e => ε (i, t) e ^ 2) (ω (i, t))) := by
    funext ω; ring
  rw [h, E_const_add, FiniteDesign.E_add,
    FiniteDesign.E_const_mul, FiniteDesign.E_prod_apply (α := fun _ => E) ν (i, t) (ε (i, t)),
    FiniteDesign.E_prod_apply (α := fun _ => E) ν (i, t) (fun e => ε (i, t) e ^ 2), hε]
  have : c ^ 2 ≤ 1 := by nlinarith [hc.1, hc.2]
  linarith [hσ (i, t)]

/-! ### Joint initial laws -/

variable {Θ : Type*} [Fintype Θ]

/-- The [model with a joint initial law](goal): [a latent `θ ~ Dθ`](hyp:Dθ) and [unit `i`
started from `D θ i`](hyp:D,hD), then the same per-unit transitions, independent across units
given `θ` and `W`. Every law on `S^N` is of this form (`Θ = S^N`, `D θ i = δ_{θ_i}`). -/
noncomputable def latentModel (Dθ : FiniteDesign Θ) (D : Θ → U → St → ℝ)
    (hD : ∀ θ i, IsProb (D θ i)) : Model S (Θ × (U → Path St S.T)) where
  κ w := mixDesign Dθ (fun θ => prodDesign fun j => Mk.pathLaw (D θ) (hD θ) j w S.T)
  Y i t w z := Mk.μ i t (Path.get (z.2 i) (t.val + 1)) (col w t.val)

variable (Dθ : FiniteDesign Θ) (Dl : Θ → U → St → ℝ) (hDl : ∀ θ i, IsProb (Dl θ i))

theorem latent_m (i : U) (t : Fin S.T) (w : U → Fin S.T → Bool) :
    (Mk.latentModel Dθ Dl hDl).m i t w = Dθ.E (fun θ => Mk.mean (Dl θ) i t w) := by
  unfold Model.m latentModel
  simp only
  rw [E_mixDesign]
  exact FiniteDesign.E_congr _ fun θ => Mk.E_prodPath_mu (Dl θ) (hDl θ) i w t

/-- [Across units, the conditional covariance is the covariance of the conditional means over
the latent initial configuration](goal). -/
theorem latent_cc_ne {i i' : U} (hii : i ≠ i') (t t' : Fin S.T) (w : U → Fin S.T → Bool) :
    (Mk.latentModel Dθ Dl hDl).cc i t i' t' w
      = Dθ.Cov (fun θ => Mk.mean (Dl θ) i t w) (fun θ => Mk.mean (Dl θ) i' t' w) := by
  unfold Model.cc latentModel
  simp only
  rw [cov_mixDesign]
  have h1 : ∀ θ, (prodDesign fun j => Mk.pathLaw (Dl θ) (hDl θ) j w S.T).Cov
      (fun x => Mk.μ i t (Path.get (x i) (t.val + 1)) (col w t.val))
      (fun x => Mk.μ i' t' (Path.get (x i') (t'.val + 1)) (col w t'.val)) = 0 := fun θ =>
    cov_prod_apply_ne (fun j => Mk.pathLaw (Dl θ) (hDl θ) j w S.T) hii
      (fun x => Mk.μ i t (Path.get x (t.val + 1)) (col w t.val))
      (fun x => Mk.μ i' t' (Path.get x (t'.val + 1)) (col w t'.val))
  rw [FiniteDesign.E_congr _ h1, FiniteDesign.E_const, zero_add]
  exact FiniteDesign.Cov_congr _ (fun θ => Mk.E_prodPath_mu (Dl θ) (hDl θ) i w t)
    (fun θ => Mk.E_prodPath_mu (Dl θ) (hDl θ) i' w t')

end Markov

omit [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K] in
/-- [For `0/1` outcomes, `Var(Y | W) = m(1 − m)`](goal): if [`Y² = Y`](hyp:h) then
`cc_{it,it} = m − m²`. -/
lemma Model.cc_self_of_sq {S : Setup U K} {Ω : Type*} [Fintype Ω] (M : Model S Ω) (i : U)
    (t : Fin S.T) (w : U → Fin S.T → Bool) (h : ∀ e, M.Y i t w e * M.Y i t w e = M.Y i t w e) :
    M.cc i t i t w = M.m i t w - M.m i t w ^ 2 := by
  unfold Model.cc Model.m
  rw [FiniteDesign.Cov_eq, FiniteDesign.E_congr _ h]
  ring

/-! ### The copy chain in the full model -/

namespace CopyChain

variable (S : Setup U K) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (D : U → Bool → ℝ)
  (hD : ∀ i, IsProb (D i))

/-- [Starting the copy chain in state 1 rather than 0 raises `P(S_{a+k} = 1)` by exactly
`ρ^k`](goal). -/
lemma fwd_true_sub (i : U) (w : U → Fin S.T → Bool) (a : ℕ) : ∀ k,
    (copyChain S ρ hρ0 hρ1 D hD).fwd i w a k (dirac true) true
      - (copyChain S ρ hρ0 hρ1 D hD).fwd i w a k (dirac false) true = ρ ^ k
  | 0 => by simp [Markov.fwd, dirac]
  | k + 1 => by
      have h1 := (copyChain S ρ hρ0 hρ1 D hD).fwd_isProb i w a (dirac_isProb true) k
      have h0 := (copyChain S ρ hρ0 hρ1 D hD).fwd_isProb i w a (dirac_isProb false) k
      show push _ (copyP ρ i (Markov.col w (a + k))) true
        - push _ (copyP ρ i (Markov.col w (a + k))) true = _
      rw [push_copyP h1, push_copyP h0, pow_succ]
      have := fwd_true_sub i w a k
      linear_combination ρ * this

/-- **Same-unit conditional covariance of the copy chain.** With `Y_{it} = S_{it} W_{it}` and
[`t ≤ t'`](hyp:hle), [`Cov(Y_{it}, Y_{it'} | W) = W_{it} W_{it'} p_t (1 − p_t) ρ^{t'−t}`](goal),
where `p_t = P(S_{it} = 1 | W)`. -/
theorem full_cc {E : Type*} [Fintype E] (ν : U × Fin S.T → FiniteDesign E)
    (ε : U × Fin S.T → E → ℝ) (hε : ∀ a, (ν a).E (ε a) = 0) (i : U) {t t' : Fin S.T}
    (hlt : t.val < t'.val) (w : U → Fin S.T → Bool) :
    ((copyChain S ρ hρ0 hρ1 D hD).fullModel ν ε).cc i t i t' w
      = (if w i t then 1 else 0) * (if w i t' then 1 else 0)
        * ((copyChain S ρ hρ0 hρ1 D hD).law D i w t.val true
          * (copyChain S ρ hρ0 hρ1 D hD).law D i w t.val false) * ρ ^ (t'.val - t.val) := by
  set Mk := copyChain S ρ hρ0 hρ1 D hD
  have hne : (i, t) ≠ (i, t') := by
    intro h; have := congrArg (fun x => x.2.val) h; simp at this; omega
  have hcp := cov_prod_apply (fun j => Mk.pathLaw Mk.init Mk.init_isProb j w S.T) i
    (fun x => Mk.μ i t (Path.get x (t.val + 1)) (Markov.col w t.val))
    (fun x => Mk.μ i t' (Path.get x (t'.val + 1)) (Markov.col w t'.val))
  beta_reduce at hcp
  rw [Mk.full_cc ν ε hε hne, hcp]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hlt.le
  have hk' : t'.val + 1 = t.val + 1 + k := by omega
  have hkk : t'.val - t.val = k := by omega
  simp only [hk', hkk]
  have hcov := Mk.cov_path_eq Mk.init Mk.init_isProb i w S.T t.val k (by omega)
    (fun s => Mk.μ i t s (Markov.col w t.val)) (fun s => Mk.μ i t' s (Markov.col w t'.val))
  beta_reduce at hcov
  rw [hcov]
  have hcol : ∀ s : Fin S.T, Markov.col w s.val i = w i s := fun s => by
    unfold Markov.col; rw [dif_pos s.isLt]
  have hμ : ∀ (s : Fin S.T) (b : Bool), Mk.μ i s b (Markov.col w s.val)
      = if b && w i s then 1 else 0 := fun s b => by
    show (if b && Markov.col w s.val i then (1 : ℝ) else 0) = _
    rw [hcol]
  simp only [hμ, Fintype.sum_bool]
  have hdiff := fwd_true_sub S hρ0 hρ1 D hD i w (t.val + 1) k
  have hL := (Mk.law_isProb Mk.init_isProb i w t.val).2
  simp only [Fintype.sum_bool] at hL
  have hinit : Mk.init = D := rfl
  rw [hinit] at hL ⊢
  cases w i t <;> cases w i t' <;> simp
  linear_combination (Mk.law D i w t.val true * Mk.law D i w t.val false) * hdiff
    - (Mk.law D i w t.val true * Mk.fwd i w (t.val + 1) k (dirac true) true) * hL

end CopyChain

end JiaKallusYu
