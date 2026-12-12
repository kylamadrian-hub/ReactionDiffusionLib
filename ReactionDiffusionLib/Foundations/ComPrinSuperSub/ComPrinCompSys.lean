/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.ComPrinSuperSub.CompSysTouchingBarrier
public import ReactionDiffusionLib.Foundations.ComPrinSuperSub.ComPrinGenSuperSub

/-!
# Comparison principle for competitive systems

`compComparison` [Lam–Lou, Thm. 3.3.4, on a general open domain
`D ⊆ {t > T₀}` with the order given on `∂D`]: a generalized sub-pair `(u₁, v₁)` and a generalized
super-pair `(u₂, v₂)` of

    u_t − d₁ u_xx − b₁ u_x = f₁(t,x,u,v),   v_t − d₂ v_xx − b₂ v_x = f₂(t,x,u,v),

with `f₁` nonincreasing in `v`, `f₂` nonincreasing in `u`, bounded on `D̄ ∩ {t ≤ T₁}`, with
`u₁ ≤ u₂`, `v₁ ≥ v₂` on `∂D`, satisfy `u₁ ≤ u₂`, `v₁ ≥ v₂` on `D̄ ∩ {t ≤ T₁}`.

The proof follows `genComparison` for the pair `(u₁ − u₂, v₂ − v₁)`, which is the
cooperative reduction `(u, v) ↦ (u, −v)` of Lam–Lou, Thm. 3.3.1. With
`F₁ = e^{−Lt}(u₁ − u₂) − Φ`, `F₂ = e^{−Lt}(v₂ − v₁) − Φ` and the barrier
`Φ = e^{κ(t−T₀)} ε (1 + x²)`, the function `max(F₁, F₂)` would attain a positive maximum in
`D`; at that point the larger component is touched (`touching_maxD`) and the competitive signs
with two Lipschitz steps (`reaction_sub_le_of_competitive`) bound its reaction difference by `L`
times its difference, contradicting the barrier inequality.
-/

public section

namespace ReactionDiffusionLib.Comparison

open Set Filter Topology

/-- Two Lipschitz steps and the competitive sign: if `b₂ − b₁ ≤ a₁ − a₂` with `a₂ < a₁`, then
`f(a₁, b₁) − f(a₂, b₂) ≤ 2L (a₁ − a₂)`. -/
theorem reaction_sub_le_of_competitive {L a₁ a₂ b₁ b₂ : ℝ} {f : ℝ → ℝ → ℝ} (hL : 0 ≤ L)
    (hA : f a₁ b₁ - f a₂ b₁ ≤ L * |a₁ - a₂|) (hB : f a₂ b₁ - f a₂ b₂ ≤ L * |b₁ - b₂|)
    (hmono : b₂ ≤ b₁ → f a₂ b₁ ≤ f a₂ b₂) (ha : a₂ < a₁) (hb : b₂ - b₁ ≤ a₁ - a₂) :
    f a₁ b₁ - f a₂ b₂ ≤ 2 * L * (a₁ - a₂) := by
  rw [abs_of_pos (sub_pos.2 ha)] at hA
  have h0 : 0 ≤ L * (a₁ - a₂) := mul_nonneg hL (by linarith)
  rcases le_or_gt b₂ b₁ with h | h
  · have := hmono h
    linarith
  · rw [abs_of_neg (sub_neg.2 h)] at hB
    have : L * (-(b₁ - b₂)) ≤ L * (a₁ - a₂) := mul_le_mul_of_nonneg_left (by linarith) hL
    linarith

/-- The touching contradiction for one component: a generalized subsolution `x` and a
generalized supersolution `y` (diffusion `a`, reactions `fsub`, `fsup`) cannot make
`e^{−Lt}(x − y) − Φ` attain at `p ∈ D` its maximum over the past of `D` if the reactions satisfy
`fsub(x) − fsup(y) ≤ L (x − y)` at `p`. -/
theorem false_of_touching_comp {a L κ ε T₀ B : ℝ} {bk : ℝ × ℝ → ℝ} {fsub fsup : ℝ × ℝ → ℝ → ℝ}
    {x y : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} {p : ℝ × ℝ} (ha : 0 ≤ a) (hp : p ∈ D) (hε : 0 < ε)
    (hBp : |bk p| ≤ B) (hκ : 2 * a + B + 1 ≤ κ)
    (hx : IsGenSubD a bk fsub x D) (hy : IsGenSuperD a bk fsup y D)
    (hmax : ∀ q ∈ D, q.1 ≤ p.1 →
      Real.exp (-L * q.1) * (x q - y q) - compBarrier T₀ κ ε q ≤
        Real.exp (-L * p.1) * (x p - y p) - compBarrier T₀ κ ε p)
    (hreact : fsub p (x p) - fsup p (y p) ≤ L * (x p - y p)) : False := by
  have htouch := touching_maxD (O := univ) L ha hx hy hp isOpen_univ trivial
    (hasC21_compBarrier T₀ κ ε) (fun q hq hqp => hmax q hq.1 hqp)
  beta_reduce at htouch
  have hlhs := compBarrier_ineq (T₀ := T₀) (ε := ε) p hε ha hBp hκ
  have hrhs : Real.exp (-L * p.1) * (fsub p (x p) - fsup p (y p) - L * (x p - y p)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  linarith

/-- A Lipschitz bound in one variable from `PairCoeffHyp`-type joint Lipschitz bounds. -/
theorem lipschitz_first_of_pairCoeffHyp {g : ℝ → ℝ → ℝ} {L M z z' w : ℝ}
    (h : ∀ z z' w w' : ℝ, |z| ≤ M → |z'| ≤ M → |w| ≤ M → |w'| ≤ M →
      |g z w - g z' w'| ≤ L * (|z - z'| + |w - w'|))
    (hz : |z| ≤ M) (hz' : |z'| ≤ M) (hw : |w| ≤ M) : g z w - g z' w ≤ L * |z - z'| := by
  have := h z z' w w hz hz' hw hw
  rw [sub_self, abs_zero, add_zero] at this
  exact (le_abs_self _).trans this

theorem lipschitz_second_of_pairCoeffHyp {g : ℝ → ℝ → ℝ} {L M z w w' : ℝ}
    (h : ∀ z z' w w' : ℝ, |z| ≤ M → |z'| ≤ M → |w| ≤ M → |w'| ≤ M →
      |g z w - g z' w'| ≤ L * (|z - z'| + |w - w'|))
    (hz : |z| ≤ M) (hw : |w| ≤ M) (hw' : |w'| ≤ M) : g z w - g z w' ≤ L * |w - w'| := by
  have := h z z w w' hz hz hw hw'
  rw [sub_self, abs_zero, zero_add] at this
  exact (le_abs_self _).trans this

/-- Common Lipschitz constant for both reactions on `|·| ≤ M`. -/
theorem exists_common_lipschitz {b₁ b₂ : ℝ × ℝ → ℝ} {f₁ f₂ : ℝ × ℝ → ℝ → ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hC : PairCoeffHyp b₁ b₂ f₁ f₂ D) {M : ℝ} (hM : 0 < M) :
    ∃ Lf : ℝ, 0 ≤ Lf ∧
      (∀ p ∈ D, ∀ z z' w w' : ℝ, |z| ≤ M → |z'| ≤ M → |w| ≤ M → |w'| ≤ M →
        |f₁ p z w - f₁ p z' w'| ≤ Lf * (|z - z'| + |w - w'|)) ∧
      (∀ p ∈ D, ∀ z z' w w' : ℝ, |z| ≤ M → |z'| ≤ M → |w| ≤ M → |w'| ≤ M →
        |f₂ p z w - f₂ p z' w'| ≤ Lf * (|z - z'| + |w - w'|)) := by
  obtain ⟨L₁, hL₁⟩ := hC.lip_f₁ M hM
  obtain ⟨L₂, hL₂⟩ := hC.lip_f₂ M hM
  refine ⟨max (max L₁ L₂) 0, le_max_right _ _, fun p hp z z' w w' a b c e => ?_,
    fun p hp z z' w w' a b c e => ?_⟩
  · exact (hL₁ p hp z z' w w' a b c e).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_left _ _)) (by positivity))
  · exact (hL₂ p hp z z' w w' a b c e).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_left _ _)) (by positivity))

/-- Common drift bound on `D ∩ {t ≤ T}`. -/
theorem exists_common_drift_bound {b₁ b₂ : ℝ × ℝ → ℝ} {f₁ f₂ : ℝ × ℝ → ℝ → ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hC : PairCoeffHyp b₁ b₂ f₁ f₂ D) (T : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ p ∈ D, p.1 ≤ T → |b₁ p| ≤ B) ∧ ∀ p ∈ D, p.1 ≤ T → |b₂ p| ≤ B := by
  obtain ⟨B₁, hB₁⟩ := hC.bdd_b₁ T
  obtain ⟨B₂, hB₂⟩ := hC.bdd_b₂ T
  exact ⟨max (max B₁ B₂) 0, le_max_right _ _, fun p hp ht =>
    (hB₁ p hp ht).trans ((le_max_left _ _).trans (le_max_left _ _)), fun p hp ht =>
    (hB₂ p hp ht).trans ((le_max_right _ _).trans (le_max_left _ _))⟩

/-- For `a > 0` there is `ε > 0` with `Φ(ps) = a/2`. -/
theorem exists_eps_barrier (T₀ κ : ℝ) (ps : ℝ × ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ ε : ℝ, 0 < ε ∧ compBarrier T₀ κ ε ps = a / 2 := by
  have hA : 0 < Real.exp (κ * (ps.1 - T₀)) * (1 + ps.2 ^ 2) := by
    have := Real.exp_pos (κ * (ps.1 - T₀)); positivity
  refine ⟨a / (2 * (Real.exp (κ * (ps.1 - T₀)) * (1 + ps.2 ^ 2))), by positivity, ?_⟩
  unfold compBarrier
  field_simp

/-- Growth of one component: `e^{−Lt}(x − y) − Φ ≤ e^{−L T₀}·2M − ε x²` for `t ≥ T₀`. -/
theorem comp_growth_le {L T₀ M ε κ x y : ℝ} {q : ℝ × ℝ} (hL : 0 ≤ L) (hq : T₀ ≤ q.1)
    (hx : |x| ≤ M) (hy : |y| ≤ M) (hκ : 0 ≤ κ) (hε : 0 ≤ ε) :
    Real.exp (-L * q.1) * (x - y) - compBarrier T₀ κ ε q ≤
      Real.exp (-L * T₀) * (2 * M) - ε * q.2 ^ 2 := by
  have he : Real.exp (-L * q.1) ≤ Real.exp (-L * T₀) := Real.exp_le_exp.2 (by nlinarith)
  have hep := Real.exp_pos (-L * q.1)
  have h4 := compBarrier_ge (T₀ := T₀) (κ := κ) (q := q) hκ hq hε
  have hM : 0 ≤ M := (abs_nonneg _).trans hx
  have k1 : x - y ≤ 2 * M := by linarith [le_abs_self x, neg_abs_le y]
  have e1 : Real.exp (-L * q.1) * (x - y) ≤ Real.exp (-L * T₀) * (2 * M) :=
    (mul_le_mul_of_nonneg_left k1 hep.le).trans (mul_le_mul_of_nonneg_right he (by positivity))
  nlinarith

/-- A function on `S = D̄ ∩ {t ≤ T₁}` (`D ⊆ {t > T₀}`), continuous, positive somewhere and with
quadratic decay `F ≤ C − εx²`, attains a positive maximum over `S`. -/
theorem exists_max_of_growth {T₀ T₁ C ε : ℝ} {D : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ} {ps : ℝ × ℝ}
    (hD : D ⊆ {p | T₀ < p.1}) (hε : 0 < ε) (hC0 : 0 ≤ C)
    (hF : ContinuousOn F (closure D ∩ {p | p.1 ≤ T₁}))
    (hps : ps ∈ closure D ∩ {p | p.1 ≤ T₁}) (hFps : 0 < F ps)
    (hgrow : ∀ q ∈ closure D ∩ {p | p.1 ≤ T₁}, F q ≤ C - ε * q.2 ^ 2) :
    ∃ p ∈ closure D ∩ {p | p.1 ≤ T₁}, 0 < F p ∧
      ∀ q ∈ closure D ∩ {p | p.1 ≤ T₁}, F q ≤ F p := by
  set R := |ps.2| + C / ε + 1 with hRdef
  have hCe : 0 ≤ C / ε := div_nonneg hC0 hε.le
  have hneg : ∀ q ∈ closure D ∩ {p | p.1 ≤ T₁}, R < |q.2| → F q < 0 := by
    intro q hq hqR
    have h1 : C / ε < R := by have := abs_nonneg ps.2; linarith
    have hR1 : 1 ≤ R := by have := abs_nonneg ps.2; linarith
    have h2 : R ≤ q.2 ^ 2 := by rw [← sq_abs]; nlinarith
    have h3 : C < ε * q.2 ^ 2 := by rw [div_lt_iff₀ hε] at h1; nlinarith
    linarith [hgrow q hq]
  have hK : IsCompact (closure D ∩ {p | p.1 ≤ T₁} ∩ {p : ℝ × ℝ | |p.2| ≤ R}) :=
    isCompact_closure_inter_ball hD
  have hpsK : ps ∈ closure D ∩ {p | p.1 ≤ T₁} ∩ {p : ℝ × ℝ | |p.2| ≤ R} :=
    ⟨hps, by simp only [mem_ofPred_eq, hRdef]; linarith⟩
  obtain ⟨p, hpK, hpmax⟩ := hK.exists_isMaxOn ⟨ps, hpsK⟩ (hF.mono inter_subset_left)
  have hFp : 0 < F p := hFps.trans_le (hpmax hpsK)
  refine ⟨p, hpK.1, hFp, fun q hq => ?_⟩
  by_cases hqR : |q.2| ≤ R
  · exact hpmax ⟨hq, hqR⟩
  · exact ((hneg q hq (lt_of_not_ge hqR)).trans hFp).le

/-- **Comparison principle for competitive systems** [Lam–Lou, Thm. 3.3.4], on an open
space-time domain `D ⊆ {t > T₀}`, with the order given on `∂D`. -/
theorem compComparison (T₀ T₁ : ℝ) (D : Set (ℝ × ℝ)) {d₁ d₂ : ℝ} {b₁ b₂ : ℝ × ℝ → ℝ}
    {f₁ f₂ : ℝ × ℝ → ℝ → ℝ → ℝ} {u₁ v₁ u₂ v₂ : ℝ × ℝ → ℝ}
    (hDo : IsOpen D) (hD : D ⊆ {p | T₀ < p.1}) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hC : PairCoeffHyp b₁ b₂ f₁ f₂ D) (hcomp : IsCompetitive f₁ f₂ D)
    (hcu₁ : ContinuousOn u₁ (closure D ∩ {p | p.1 ≤ T₁}))
    (hcv₁ : ContinuousOn v₁ (closure D ∩ {p | p.1 ≤ T₁}))
    (hcu₂ : ContinuousOn u₂ (closure D ∩ {p | p.1 ≤ T₁}))
    (hcv₂ : ContinuousOn v₂ (closure D ∩ {p | p.1 ≤ T₁}))
    (hM : ∃ M : ℝ, ∀ p ∈ closure D ∩ {p | p.1 ≤ T₁},
      |u₁ p| ≤ M ∧ |v₁ p| ≤ M ∧ |u₂ p| ≤ M ∧ |v₂ p| ≤ M)
    (hsub : IsGenSubPair d₁ d₂ b₁ b₂ f₁ f₂ u₁ v₁ D)
    (hsup : IsGenSuperPair d₁ d₂ b₁ b₂ f₁ f₂ u₂ v₂ D)
    (hbd : ∀ p ∈ frontier D, p.1 ≤ T₁ → u₁ p ≤ u₂ p ∧ v₂ p ≤ v₁ p) :
    ∀ p ∈ closure D, p.1 ≤ T₁ → u₁ p ≤ u₂ p ∧ v₂ p ≤ v₁ p := by
  intro ps hps hpsT
  by_contra hcon
  have hpsS : ps ∈ closure D ∩ {p | p.1 ≤ T₁} := ⟨hps, hpsT⟩
  obtain ⟨M₀, hM₀⟩ := hM
  obtain ⟨M, hMpos, hMb⟩ : ∃ M : ℝ, 0 < M ∧ ∀ q ∈ closure D ∩ {p | p.1 ≤ T₁},
      |u₁ q| ≤ M ∧ |v₁ q| ≤ M ∧ |u₂ q| ≤ M ∧ |v₂ q| ≤ M := by
    refine ⟨max M₀ 0 + 1, by positivity, fun q hq => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hM₀ q hq
    have : M₀ ≤ max M₀ 0 + 1 := by have := le_max_left M₀ 0; linarith
    exact ⟨h1.trans this, h2.trans this, h3.trans this, h4.trans this⟩
  obtain ⟨Lf, hLf, hlip₁, hlip₂⟩ := exists_common_lipschitz hC hMpos
  obtain ⟨B, hB0, hbB₁, hbB₂⟩ := exists_common_drift_bound hC T₁
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = 2 * Lf := ⟨_, rfl⟩
  have hL : 0 ≤ L := by rw [hLdef]; positivity
  obtain ⟨κ, hκ, hκ₁, hκ₂⟩ : ∃ κ : ℝ, 0 ≤ κ ∧ 2 * d₁ + B + 1 ≤ κ ∧ 2 * d₂ + B + 1 ≤ κ :=
    ⟨2 * max d₁ d₂ + B + 1, by have := le_max_left d₁ d₂; positivity,
      by have := le_max_left d₁ d₂; linarith, by have := le_max_right d₁ d₂; linarith⟩
  have hδ : 0 < max (u₁ ps - u₂ ps) (v₂ ps - v₁ ps) := by
    by_contra h
    push Not at h
    exact hcon ⟨by linarith [le_max_left (u₁ ps - u₂ ps) (v₂ ps - v₁ ps)],
      by linarith [le_max_right (u₁ ps - u₂ ps) (v₂ ps - v₁ ps)]⟩
  obtain ⟨ε, hε, hΦps⟩ := exists_eps_barrier T₀ κ ps
    (mul_pos (Real.exp_pos (-L * ps.1)) hδ)
  obtain ⟨F₁, hF₁⟩ : ∃ F₁ : ℝ × ℝ → ℝ,
      F₁ = fun q => Real.exp (-L * q.1) * (u₁ q - u₂ q) - compBarrier T₀ κ ε q := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F₂ : ℝ × ℝ → ℝ,
      F₂ = fun q => Real.exp (-L * q.1) * (v₂ q - v₁ q) - compBarrier T₀ κ ε q := ⟨_, rfl⟩
  have hFps : 0 < max (F₁ ps) (F₂ ps) := by
    have e := Real.exp_pos (-L * ps.1)
    rcases le_total (u₁ ps - u₂ ps) (v₂ ps - v₁ ps) with h | h
    · rw [max_eq_right h] at hΦps
      have hd : 0 < v₂ ps - v₁ ps := by have := hδ; rwa [max_eq_right h] at this
      have : 0 < F₂ ps := by rw [hF₂]; beta_reduce; rw [hΦps]; nlinarith [mul_pos e hd]
      exact this.trans_le (le_max_right _ _)
    · rw [max_eq_left h] at hΦps
      have hd : 0 < u₁ ps - u₂ ps := by have := hδ; rwa [max_eq_left h] at this
      have : 0 < F₁ ps := by rw [hF₁]; beta_reduce; rw [hΦps]; nlinarith [mul_pos e hd]
      exact this.trans_le (le_max_left _ _)
  have hgrow : ∀ q ∈ closure D ∩ {p | p.1 ≤ T₁},
      max (F₁ q) (F₂ q) ≤ Real.exp (-L * T₀) * (2 * M) - ε * q.2 ^ 2 := by
    intro q hq
    have hq0 := (closure_inter_subset_slab hD hq).1
    obtain ⟨hu₁, hv₁, hu₂, hv₂⟩ := hMb q hq
    rw [hF₁, hF₂]
    exact max_le (comp_growth_le hL hq0 hu₁ hu₂ hκ hε.le) (comp_growth_le hL hq0 hv₂ hv₁ hκ hε.le)
  have hFc : ContinuousOn (fun q => max (F₁ q) (F₂ q)) (closure D ∩ {p | p.1 ≤ T₁}) := by
    rw [hF₁, hF₂]
    exact ((ContinuousOn.mul (Continuous.continuousOn (by fun_prop)) (hcu₁.sub hcu₂)).sub
      (continuous_compBarrier T₀ κ ε).continuousOn).sup
      ((ContinuousOn.mul (Continuous.continuousOn (by fun_prop)) (hcv₂.sub hcv₁)).sub
      (continuous_compBarrier T₀ κ ε).continuousOn)
  obtain ⟨p, hpS, hFp, hglob⟩ := exists_max_of_growth (F := fun q => max (F₁ q) (F₂ q))
    hD hε (by positivity) hFc hpsS hFps hgrow
  have hΦp := compBarrier_pos (T₀ := T₀) (κ := κ) p hε
  have hep := Real.exp_pos (-L * p.1)
  have hpD : p ∈ D := by
    by_contra h
    have hfr : p ∈ frontier D := by rw [hDo.frontier_eq]; exact ⟨hpS.1, h⟩
    obtain ⟨h1, h2⟩ := hbd p hfr hpS.2
    have e1 : F₁ p < 0 := by
      rw [hF₁]; beta_reduce
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hep.le (sub_nonpos.2 h1)]
    have e2 : F₂ p < 0 := by
      rw [hF₂]; beta_reduce
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hep.le (sub_nonpos.2 h2)]
    linarith [max_lt e1 e2]
  obtain ⟨hu₁p, hv₁p, hu₂p, hv₂p⟩ := hMb p hpS
  rcases le_total (F₂ p) (F₁ p) with h | h
  · rw [max_eq_left h] at hFp
    have hz : u₂ p < u₁ p := by
      by_contra hn
      push Not at hn
      have : F₁ p < 0 := by
        rw [hF₁]; beta_reduce
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hep.le (sub_nonpos.2 hn)]
      linarith
    have hb : v₂ p - v₁ p ≤ u₁ p - u₂ p := by
      rw [hF₁, hF₂] at h; beta_reduce at h
      exact le_of_mul_le_mul_left (by linarith) hep
    have hreact : frozenV f₁ v₁ p (u₁ p) - frozenV f₁ v₂ p (u₂ p) ≤ L * (u₁ p - u₂ p) := by
      simp only [frozenV, hLdef]
      exact reaction_sub_le_of_competitive (f := f₁ p) hLf
        (lipschitz_first_of_pairCoeffHyp (hlip₁ p hpD) hu₁p hu₂p hv₁p)
            (lipschitz_second_of_pairCoeffHyp (hlip₁ p hpD) hu₂p hv₁p hv₂p)
        (fun hle => hcomp.1 p hpD (u₂ p) (v₂ p) (v₁ p) hle) hz hb
    refine false_of_touching_comp (T₀ := T₀) (L := L) hd₁ hpD hε (hbB₁ p hpD hpS.2)
        hκ₁ hsub.1 hsup.1
      (fun q hq hqp => ?_) hreact
    have hqS : q ∈ closure D ∩ {p | p.1 ≤ T₁} := ⟨subset_closure hq, hqp.trans hpS.2⟩
    have k := (le_max_left (F₁ q) (F₂ q)).trans ((hglob q hqS).trans (max_eq_left h).le)
    rw [hF₁] at k
    exact k
  · rw [max_eq_right h] at hFp
    have hz : v₁ p < v₂ p := by
      by_contra hn
      push Not at hn
      have : F₂ p < 0 := by
        rw [hF₂]; beta_reduce
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hep.le (sub_nonpos.2 hn)]
      linarith
    have hb : u₁ p - u₂ p ≤ v₂ p - v₁ p := by
      rw [hF₁, hF₂] at h; beta_reduce at h
      exact le_of_mul_le_mul_left (by linarith) hep
    have hreact : frozenU f₂ u₂ p (v₂ p) - frozenU f₂ u₁ p (v₁ p) ≤ L * (v₂ p - v₁ p) := by
      simp only [frozenU, hLdef]
      exact reaction_sub_le_of_competitive (f := fun x y => f₂ p y x) hLf
        (lipschitz_second_of_pairCoeffHyp (hlip₂ p hpD) hu₂p hv₂p hv₁p)
            (lipschitz_first_of_pairCoeffHyp (hlip₂ p hpD) hu₂p hu₁p hv₁p)
        (fun hle => hcomp.2 p hpD (u₁ p) (u₂ p) (v₁ p) hle) hz hb
    refine false_of_touching_comp (T₀ := T₀) (L := L) hd₂ hpD hε (hbB₂ p hpD hpS.2)
        hκ₂ hsup.2 hsub.2
      (fun q hq hqp => ?_) hreact
    have hqS : q ∈ closure D ∩ {p | p.1 ≤ T₁} := ⟨subset_closure hq, hqp.trans hpS.2⟩
    have k := (le_max_right (F₁ q) (F₂ q)).trans ((hglob q hqS).trans (max_eq_right h).le)
    rw [hF₂] at k
    exact k

end ReactionDiffusionLib.Comparison

end
