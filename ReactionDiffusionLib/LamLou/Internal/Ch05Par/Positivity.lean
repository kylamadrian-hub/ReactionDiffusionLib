/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch05Par.Compare
import ReactionDiffusionLib.LamLou.Internal.Ch01Hopf.StrongMaxZero

/-!
# Positivity of nonnegative nontrivial solutions of the logistic equation

A classical supersolution `u` of `u_t + Lu = u (m − g u)` in `Ω × (0, T]` with `Bu ≥ 0`
classically on `∂Ω × (0, T]` (`C^{1,0}` up to the boundary), `u(·, 0) ≥ 0` and `u(·, 0) ≢ 0` in
`Ω`, is positive on `Ω̄ × (0, T]`.

Route: `u ≥ 0` by comparison (`nonneg_of_logistic`); `w = −u` is a generalized subsolution of the
linear equation `w_t + Lw − (m − g u) w ≤ 0`, so an interior zero propagates
(`Ch01Hopf.eq_zero_of_eq_zero_interior`) and contradicts `u(·, 0) ≢ 0`. At a boundary zero, the
boundary point lemma (`Ch01Hopf.boundary_point_lemma`, direction `β = p`) gives a lower bound for
the difference quotients of `u` along `−p`, hence `Du · p < 0` there (`le_of_slope_le`, through
the continuous extension of `Du` to `∂Ω`), which contradicts `Bu = Du · p ≥ 0`. The book's
Theorem 1.1.9(2) asks for generalized boundary data (touching `C^{2,1}` functions); here the
boundary data are classical `C^{1,0}` data, so the last step is done directly.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch05Par.le_of_slope_le`
* `ReactionDiffusionLib.LamLou.Internal.Ch05Par.pos_of_logistic`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch05Par

open Filter Set Topology Metric TauCeti.PDE ReactionDiffusionLib.LamLou
open ReactionDiffusionLib.LamLou.Internal.Ch01Gen ReactionDiffusionLib.LamLou.Internal.Ch01Hopf
open scoped RealInnerProductSpace

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- A lower bound `δ ≤ (k(h) − k(0))/h` for small `h > 0` bounds the right limit of `k'` from
below, if `k` is continuous on `[0, h₀]` and differentiable on `(0, h₀)`. -/
theorem le_of_slope_le {k k' : ℝ → ℝ} {h₀ δ L : ℝ} (hh₀ : 0 < h₀)
    (hk : ContinuousOn k (Icc 0 h₀)) (hk' : ∀ s ∈ Ioo 0 h₀, HasDerivAt k (k' s) s)
    (hL : Tendsto k' (𝓝[>] 0) (𝓝 L)) (hq : ∀ᶠ h in 𝓝[>] (0 : ℝ), δ ≤ (k h - k 0) / h) :
    δ ≤ L := by
  by_contra hlt
  push Not at hlt
  have hη : ∀ᶠ s in 𝓝[>] (0 : ℝ), k' s < (δ + L) / 2 := hL (Iio_mem_nhds (by linarith))
  have hsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < h₀ :=
    Filter.mem_of_superset (Ioo_mem_nhdsGT hh₀) fun s hs => hs.2
  obtain ⟨h₁, hh₁, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hη.and hsmall)
  obtain ⟨h, hqh, hh⟩ := (hq.and (Ioo_mem_nhdsGT hh₁)).exists
  have hhh₀ : h < h₀ := (hsub hh).2
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope k k' hh.1
    (hk.mono (Icc_subset_Icc le_rfl hhh₀.le)) fun s hs => hk' s ⟨hs.1, hs.2.trans hhh₀⟩
  have hkc : k' c < (δ + L) / 2 := (hsub ⟨hc.1, hc.2.trans hh.2⟩).1
  rw [sub_zero] at hc'
  linarith

variable {Ω : Set E} {a : E → Matrix (Fin N) (Fin N) ℝ} {b p : E → E} {p0 m g : E → ℝ}

/-- **Positivity** of nonnegative, nontrivial (super)solutions of the logistic equation on
`Ω̄ × (0, T]`. -/
theorem pos_of_logistic (hset : IsObliqueEllipticSetting Ω a b (fun _ => 0) p p0)
    (hm : ContinuousOn m (closure Ω)) (hg : ContinuousOn g (closure Ω)) {T : ℝ} (hT : 0 < T)
    {u : E × ℝ → ℝ} (hu_c : ContinuousOn u (closure Ω ×ˢ Icc 0 T))
    (hu : IsParabolicClassicalSupersolution (Ω ×ˢ Ioc 0 T) (fun X => a X.1) (fun X => b X.1)
      (fun _ => 0) (fun X s _ => s * (m X.1 - g X.1 * s)) u)
    (huB : IsParabolicClassicalBoundarySupersolution Ω (Ioc 0 T) (Ioc 0 T) (fun X => p X.1)
      (fun X => p0 X.1) (fun _ => 0) u)
    (h0 : ∀ x ∈ Ω, 0 ≤ u (x, 0)) (hne : ∃ x ∈ Ω, u (x, 0) ≠ 0) :
    ∀ X ∈ closure Ω ×ˢ Ioc 0 T, 0 < u X := by
  have hnn := nonneg_of_logistic hset hm hg hT.le hu_c hu huB h0
  obtain ⟨hΩsc, ha, hb, -, ⟨lam0, hlam0, hell⟩, hobl, -⟩ := hset
  rw [isSmoothConnectedDomain_def] at hΩsc
  obtain ⟨hΩs, hΩconn⟩ := hΩsc
  obtain ⟨hΩo, hΩb, -⟩ := isSmoothBoundedDomain_iff.1 hΩs
  set K := closure Ω ×ˢ Icc 0 T with hK
  have hKc : IsCompact K := hΩb.isCompact_closure.prod isCompact_Icc
  set c₁ : E × ℝ → ℝ := fun X => m X.1 - g X.1 * u X with hc₁
  have hfst : MapsTo (fun X : E × ℝ => X.1) K (closure Ω) := fun X hX => hX.1
  have hac : ContinuousOn (fun X : E × ℝ => a X.1) K := ha.comp continuousOn_fst hfst
  have hbc : ContinuousOn (fun X : E × ℝ => b X.1) K := hb.comp continuousOn_fst hfst
  have hcc : ContinuousOn c₁ K :=
    (hm.comp continuousOn_fst hfst).sub ((hg.comp continuousOn_fst hfst).mul hu_c)
  obtain ⟨Λ, Λ₁, Λ₂, hΛ₁, hΛ₂, hbd⟩ := exists_coeff_bounds hKc hac hbc hcc
  -- `w = −u` is a generalized subsolution of the linear equation with `c = m − g u`
  have hsub : IsParabolicGenSubsolution (Ω ×ˢ Ioc 0 T) (fun X => a X.1) (fun X => b X.1) c₁
      (fun _ _ _ => 0) (fun X => -u X) := by
    intro X₀ hX₀
    obtain ⟨V, hX₀V, θ, hθ, heq, hineq⟩ := hu X₀ hX₀
    have hθX₀ : θ X₀ = u X₀ := heq ⟨hX₀V, hX₀⟩
    refine ⟨V, hX₀V, fun X => -θ X, IsC21On.neg hθ, fun X hX => by dsimp only; rw [heq hX],
      by simp only [hθX₀], ?_⟩
    have h1 : θ X₀ * (m X₀.1 - g X₀.1 * θ X₀) ≤
        parabolicOp (fun X => a X.1) (fun X => b X.1) (fun _ => 0) θ X₀ := hineq
    have e : parabolicOp (fun X => a X.1) (fun X => b X.1) c₁ θ X₀ =
        parabolicOp (fun X => a X.1) (fun X => b X.1) (fun _ => 0) θ X₀ - c₁ X₀ * θ X₀ := by
      simp only [parabolicOp_apply']
      ring
    rw [parabolicOp_neg, e]
    change -(parabolicOp (fun X => a X.1) (fun X => b X.1) (fun _ => 0) θ X₀ -
      (m X₀.1 - g X₀.1 * u X₀) * θ X₀) ≤ 0
    rw [hθX₀] at h1 ⊢
    linear_combination h1
  have hd : SMPData Ω T (fun X => a X.1) (fun X => b X.1) c₁ (fun X => -u X) lam0 Λ Λ₁ Λ₂ :=
    ⟨hΩo, hlam0, hΛ₂, fun X hX ξ => hell X.1 hX.1 ξ, hbd, hu_c.neg, hsub,
      fun X hX => by simpa using hnn X hX⟩
  -- interior positivity
  obtain ⟨x₀, hx₀, hx₀ne⟩ := hne
  have hint : ∀ x ∈ Ω, ∀ t ∈ Ioc 0 T, 0 < u (x, t) := by
    intro x hx t ht
    refine lt_of_le_of_ne (hnn _ ⟨subset_closure hx, ht.1.le, ht.2⟩) fun h => hx₀ne ?_
    have hz := eq_zero_of_eq_zero_interior hd hΩconn.isPreconnected hx ht.1 ht.2
      (by simp [← h])
    have hcs : ContinuousOn (fun s => u (x₀, s)) (Icc 0 t) :=
      hu_c.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs =>
        ⟨subset_closure hx₀, hs.1, hs.2.trans ht.2⟩
    have h' := EqOn.of_subset_closure (f := fun s => u (x₀, s)) (g := fun _ => (0 : ℝ))
      (fun s hs => by simpa using hz x₀ hx₀ s hs) hcs continuousOn_const Ioc_subset_Icc_self
      (closure_Ioc ht.1.ne).ge ⟨le_rfl, ht.1.le⟩
    simpa using h'
  -- boundary positivity
  rintro ⟨x₁, t₀⟩ hX
  simp only [mem_prod] at hX
  obtain ⟨hx₁, ht₀⟩ := hX
  by_cases hx₁Ω : x₁ ∈ Ω
  · exact hint x₁ hx₁Ω t₀ ht₀
  have hfr : x₁ ∈ frontier Ω := ⟨hx₁, by rwa [hΩo.interior_eq]⟩
  refine lt_of_le_of_ne (hnn _ ⟨hx₁, ht₀.1.le, ht₀.2⟩) fun hX0 => ?_
  obtain ⟨R, hR, hRle, hball, hν⟩ := exists_small_ball_at_frontier hΩs hfr
    (show (0 : ℝ) < min 1 (t₀ / 2) by have := ht₀.1; positivity)
  set ν := inwardUnitNormal Ω x₁ with hνdef
  set y := x₁ + R • ν with hy
  have hR1 : R ≤ 1 := hRle.trans (min_le_left _ _)
  have hR2 : R ^ 2 < t₀ - 0 := by
    have : R ≤ t₀ / 2 := hRle.trans (min_le_right _ _)
    nlinarith [ht₀.1]
  obtain ⟨hPsub, hPcl⟩ := paraboloid_subset hR hball hR2 ht₀.2 le_rfl
  set P := {X : E × ℝ | ‖X.1 - y‖ ^ 2 + (t₀ - X.2) < R ^ 2 ∧ X.2 < t₀} with hP
  have hPK : P ⊆ K := hPsub.trans (prod_mono subset_closure Ioc_subset_Icc_self)
  have hx₁y : ‖x₁ - y‖ = R := by
    rw [hy, sub_add_cancel_left, norm_neg, norm_smul, hν, Real.norm_eq_abs, abs_of_pos hR,
      mul_one]
  have hβ : 0 < ⟪p x₁, x₁ - y⟫ := by
    have h1 := hobl x₁ hfr
    rw [hy, sub_add_cancel_left, ← neg_smul, inner_smul_right]
    have : ⟪p x₁, -ν⟫ = -⟪p x₁, ν⟫ := inner_neg_right _ _
    rw [this] at h1
    nlinarith
  obtain ⟨δ, hδ, hq⟩ := boundary_point_lemma (a := fun X => a X.1) (b := fun X => b X.1)
    (c := c₁) (u := fun X => -u X) (lam := lam0) (Λ := Λ) (Λ₁ := Λ₁) (Λ₂ := Λ₂) hR y t₀ hlam0
    hΛ₁ hΛ₂
    (fun X hX => hell X.1 (hPsub hX).1) (fun X hX => (hbd X (hPK hX)).1)
    (fun X hX => (hbd X (hPK hX)).2.1) (fun X hX => (hbd X (hPK hX)).2.2)
    (hu_c.neg.mono hPcl)
    (fun X hX => by
      obtain ⟨V, hXV, θ, hθ, hle, heq, hop⟩ := hsub X (hPsub hX)
      exact ⟨V, hXV, θ, hθ, fun Y hY => hle Y ⟨hY.1, hPsub hY.2⟩, heq, hop⟩)
    x₁ hx₁y
    (fun X hX => by
      rw [← hX0, neg_zero, neg_neg_iff_pos]
      exact hint X.1 (hPsub hX).1 X.2 (hPsub hX).2)
    (fun X hX => by rw [← hX0, neg_zero, mul_zero])
    (p x₁) hβ
  -- the segment `x₁ − s p(x₁)`, `0 < s < h₀`, lies in `Ω`
  obtain ⟨h₀, hh₀, hseg⟩ :=
    mem_nhdsGT_iff_exists_Ioo_subset.1 (eventually_sub_smul_mem_ball hR hx₁y hβ)
  have hh₀' : (0 : ℝ) < h₀ := hh₀
  have hsegΩ : ∀ s ∈ Ioo 0 h₀, x₁ - s • p x₁ ∈ Ω := fun s hs => hball (hseg hs)
  obtain ⟨-, Du, hDu, hDuu, hB⟩ := huB
  set β := p x₁ with hβdef
  have hline : Continuous fun s : ℝ => x₁ - s • β := by fun_prop
  have hmapsI : ∀ s ∈ Icc 0 (h₀ / 2), ((x₁ - s • β, t₀) : E × ℝ) ∈ closure Ω ×ˢ Icc 0 T := by
    intro s hs
    refine ⟨?_, ht₀.1.le, ht₀.2⟩
    rcases hs.1.eq_or_lt with h | h
    · rw [← h, zero_smul, sub_zero]
      exact hx₁
    · exact subset_closure (hsegΩ s ⟨h, by linarith [hs.2]⟩)
  have hk : ContinuousOn (fun s : ℝ => u (x₁ - s • β, t₀)) (Icc 0 (h₀ / 2)) :=
    hu_c.comp (hline.prodMk continuous_const).continuousOn hmapsI
  have hk' : ∀ s ∈ Ioo 0 (h₀ / 2), HasDerivAt (fun s : ℝ => u (x₁ - s • β, t₀))
      (Du (x₁ - s • β, t₀) (-β)) s := by
    intro s hs
    have hl : HasDerivAt (fun s : ℝ => x₁ - s • β) (-β) s := by
      simpa using ((hasDerivAt_id s).smul_const β).const_sub x₁
    have hF : HasFDerivAt (fun z => u (z, t₀)) (Du (x₁ - s • β, t₀)) (x₁ - s • β) :=
      hDuu (x₁ - s • β, t₀) ⟨hsegΩ s ⟨hs.1, by linarith [hs.2]⟩, ht₀⟩
    exact hF.comp_hasDerivAt s hl
  have hL : Tendsto (fun s : ℝ => Du (x₁ - s • β, t₀) (-β)) (𝓝[>] 0) (𝓝 (Du (x₁, t₀) (-β))) := by
    have hγ : Tendsto (fun s : ℝ => ((x₁ - s • β, t₀) : E × ℝ)) (𝓝[>] 0)
        (𝓝[closure Ω ×ˢ Ioc 0 T] (x₁, t₀)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h := ((hline.prodMk (continuous_const (y := t₀))).tendsto (0 : ℝ)).mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa using h
      · filter_upwards [Ioo_mem_nhdsGT hh₀'] with s hs
        exact ⟨subset_closure (hsegΩ s hs), ht₀⟩
    exact ((ContinuousLinearMap.apply ℝ ℝ (-β)).continuous.tendsto (Du (x₁, t₀))).comp
      ((hDu (x₁, t₀) ⟨hx₁, ht₀⟩).tendsto.comp hγ)
  have hq' : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      δ ≤ (u (x₁ - h • β, t₀) - u (x₁ - (0 : ℝ) • β, t₀)) / h := by
    filter_upwards [hq] with h hh
    rw [zero_smul, sub_zero]
    convert hh using 2
    ring
  have hle := le_of_slope_le (by positivity) hk hk' hL hq'
  have hBx := hB (x₁, t₀) ⟨hfr, ht₀⟩
  simp only at hBx
  rw [← hX0, mul_zero, add_zero] at hBx
  rw [map_neg] at hle
  linarith

end ReactionDiffusionLib.LamLou.Internal.Ch05Par

end
