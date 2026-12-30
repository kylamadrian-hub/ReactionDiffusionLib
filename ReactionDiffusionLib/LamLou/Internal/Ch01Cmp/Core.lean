/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Cmp.Boundary
public import ReactionDiffusionLib.LamLou.Internal.Ch01Gen.Operator
import ReactionDiffusionLib.LamLou.Internal.Ch01Gen.LocalMax

/-!
# A parabolic comparison core with local data

Let `Ω` be a smooth bounded connected domain and `Ω_T = Ω × (0, T]`, `Ω̄_T = Ω̄ × [0, T]`. For
`w₁, w₂ ∈ C(Ω̄_T)` with `w₁ ≤ w₂` at `t = 0`, `le_of_data` proves `w₁ ≤ w₂` in `Ω̄_T` from local
data only:

* at interior points (`IsIntSub`, `IsIntSuper`): `C^{2,1}` functions `θ₁ ≤ w₁`, `θ₂ ≥ w₂`
  touching at `X₀` with `θ₁,t + L θ₁ ≤ f(X₀, θ₁, Dθ₁)` and `θ₂,t + L θ₂ ≥ f(X₀, θ₂, Dθ₂)`, where
  for each `t₁ > 0` one of the two gradients is bounded uniformly at the points with `t ≥ t₁`;
* at points of `∂Ω × (0, T]`: either `w₁ ≤ w₂`, or one-sided boundary data (`IsBdrySub`,
  `IsBdrySuper`) for an oblique operator `v · D + r` with `v` outward and `r ≥ 0`; each datum is
  a sum `A + F` of a function differentiable at the point and a `C^{1,0}` function, so it covers
  touching functions (generalized sense) and classical `C^{1,0}` solutions alike.

`f` is continuous and one-sided Lipschitz in `s` on bounded sets, uniformly in the gradient.

The argument is the classical one: if `w₁ − w₂` is positive somewhere, take a maximum point of
`e^{−λt}(w₁ − w₂) + ε h` with `h` the boundary weight of `exists_uniform_boundary_weight`; at an
interior maximum the touching calculus (`Ch01Gen.neg_mul_le_parabolicOp_of_isLocalMaxOn_past`)
contradicts the differential inequalities for `λ` large and `ε` small, and at a boundary maximum
the oblique derivative of the touching combination is nonnegative
(`apply_le_of_isMaxOn_sub`), while the data and `B h < 0` make it negative.
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Cmp

open Filter Set Topology Metric TauCeti.PDE ReactionDiffusionLib.LamLou
open ReactionDiffusionLib.LamLou.Internal.Ch01Gen
open scoped RealInnerProductSpace

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-! ### Local data -/

/-- Interior subsolution datum at `X₀` for `w`: a `C^{2,1}` function `θ ≤ w` on `V ∩ S`
touching at `X₀` with `θ_t + L θ ≤ f(X₀, θ, Dθ)` at `X₀`; if `bdd` holds, `‖Dθ(X₀)‖ ≤ R`. -/
@[expose] def IsIntSub (S : Set (E × ℝ)) (a : E × ℝ → Matrix (Fin N) (Fin N) ℝ)
    (b : E × ℝ → E) (c : E × ℝ → ℝ) (f : E × ℝ → ℝ → E → ℝ) (w : E × ℝ → ℝ) (X₀ : E × ℝ)
    (bdd : Prop) (R : ℝ) : Prop :=
  ∃ V : Set (E × ℝ), X₀ ∈ V ∧ ∃ θ : E × ℝ → ℝ, IsC21On V θ ∧
    (∀ X ∈ V ∩ S, θ X ≤ w X) ∧ θ X₀ = w X₀ ∧
    parabolicOp a b c θ X₀ ≤ f X₀ (θ X₀) (gradient (fun y => θ (y, X₀.2)) X₀.1) ∧
    (bdd → ‖gradient (fun y => θ (y, X₀.2)) X₀.1‖ ≤ R)

/-- Interior supersolution datum at `X₀` for `w` (as `IsIntSub`, with `θ ≥ w` and
`θ_t + L θ ≥ f(X₀, θ, Dθ)`). -/
@[expose] def IsIntSuper (S : Set (E × ℝ)) (a : E × ℝ → Matrix (Fin N) (Fin N) ℝ)
    (b : E × ℝ → E) (c : E × ℝ → ℝ) (f : E × ℝ → ℝ → E → ℝ) (w : E × ℝ → ℝ) (X₀ : E × ℝ)
    (bdd : Prop) (R : ℝ) : Prop :=
  ∃ V : Set (E × ℝ), X₀ ∈ V ∧ ∃ θ : E × ℝ → ℝ, IsC21On V θ ∧
    (∀ X ∈ V ∩ S, w X ≤ θ X) ∧ θ X₀ = w X₀ ∧
    f X₀ (θ X₀) (gradient (fun y => θ (y, X₀.2)) X₀.1) ≤ parabolicOp a b c θ X₀ ∧
    (bdd → ‖gradient (fun y => θ (y, X₀.2)) X₀.1‖ ≤ R)

/-- Boundary subsolution datum at `z ∈ ∂Ω` for `v · Dg + r g ≤ 0`: a function `A + F ≤ g` on
`Ω̄` near `z`, touching at `z`, with `A` differentiable at `z` and `F` of class `C^{1,0}` (`C¹`
in `Ω`, derivative continuous on `Ω̄`), and `v · D(A + F)(z) + r (A + F)(z) ≤ 0`. -/
@[expose] def IsBdrySub (Ω : Set E) (v : E) (r : ℝ) (g : E → ℝ) (z : E) : Prop :=
  ∃ (A F : E → ℝ) (A' : E →L[ℝ] ℝ) (DF : E → E →L[ℝ] ℝ), HasFDerivAt A A' z ∧
    ContinuousOn F (closure Ω) ∧ ContinuousOn DF (closure Ω) ∧
    (∀ x ∈ Ω, HasFDerivAt F (DF x) x) ∧
    (∀ᶠ x in 𝓝[closure Ω] z, A x + F x ≤ g x) ∧ A z + F z = g z ∧
    A' v + DF z v + r * (A z + F z) ≤ 0

/-- Boundary supersolution datum at `z ∈ ∂Ω` for `v · Dg + r g ≥ 0` (as `IsBdrySub`, with
`A + F ≥ g` and the reversed inequality). -/
@[expose] def IsBdrySuper (Ω : Set E) (v : E) (r : ℝ) (g : E → ℝ) (z : E) : Prop :=
  ∃ (A F : E → ℝ) (A' : E →L[ℝ] ℝ) (DF : E → E →L[ℝ] ℝ), HasFDerivAt A A' z ∧
    ContinuousOn F (closure Ω) ∧ ContinuousOn DF (closure Ω) ∧
    (∀ x ∈ Ω, HasFDerivAt F (DF x) x) ∧
    (∀ᶠ x in 𝓝[closure Ω] z, g x ≤ A x + F x) ∧ A z + F z = g z ∧
    0 ≤ A' v + DF z v + r * (A z + F z)

/-- Boundary data for `g₁ ≤` and `g₂ ≥` combine to data for `g₁ − g₂`. -/
theorem IsBdrySub.sub_super {Ω : Set E} {v : E} {r : ℝ} {g₁ g₂ : E → ℝ} {z : E}
    (h₁ : IsBdrySub Ω v r g₁ z) (h₂ : IsBdrySuper Ω v r g₂ z) :
    IsBdrySub Ω v r (fun x => g₁ x - g₂ x) z := by
  obtain ⟨A₁, F₁, A₁', DF₁, hA₁, hF₁, hDF₁, hF₁d, hev₁, heq₁, hB₁⟩ := h₁
  obtain ⟨A₂, F₂, A₂', DF₂, hA₂, hF₂, hDF₂, hF₂d, hev₂, heq₂, hB₂⟩ := h₂
  refine ⟨fun x => A₁ x - A₂ x, fun x => F₁ x - F₂ x, A₁' - A₂', fun x => DF₁ x - DF₂ x,
    hA₁.sub hA₂, hF₁.sub hF₂, hDF₁.sub hDF₂, fun x hx => (hF₁d x hx).sub (hF₂d x hx), ?_, ?_,
    ?_⟩
  · filter_upwards [hev₁, hev₂] with x h1 h2
    linarith
  · linarith
  · simp only [sub_apply]
    linarith

/-! ### Auxiliary facts -/

/-- A function of `x` alone is `C^{2,1}` on every open set. -/
theorem isC21On_weight {h : E → ℝ} (hh : ContDiff ℝ 2 h) {V : Set (E × ℝ)} (hV : IsOpen V) :
    IsC21On V (fun X => h X.1) := by
  have h1 := isC21On_comp_fst (isOpen_univ : IsOpen (univ : Set E)) hh.contDiffOn
  exact IsC21On.mono h1 hV (by rw [univ_prod_univ]; exact subset_univ _)

/-- A value `≤ 0` on `Ω × {0}` stays `≤ 0` on `Ω̄ × {0}` by continuity. -/
theorem le_zero_closure {Ω : Set E} {T : ℝ} (hT : 0 ≤ T) {w : E × ℝ → ℝ}
    (hw : ContinuousOn w (closure Ω ×ˢ Icc 0 T)) (h0 : ∀ x ∈ Ω, w (x, 0) ≤ 0) :
    ∀ x ∈ closure Ω, w (x, 0) ≤ 0 := by
  intro x hx
  have hc : ContinuousOn (fun y => w (y, 0)) (closure Ω) :=
    hw.comp (Continuous.continuousOn (by fun_prop))
      (fun y hy => ⟨hy, left_mem_Icc.2 hT⟩)
  have := mem_closure_iff_nhdsWithin_neBot.1 hx
  exact le_of_tendsto ((hc x hx).tendsto.mono_left (nhdsWithin_mono _ subset_closure))
    (eventually_nhdsWithin_of_forall h0)

/-- `θ_t + L θ` of a function of `x` alone, plus `c h`, is bounded on a compact set where the
coefficients are continuous. -/
theorem exists_bound_parabolicOp_weight {K : Set (E × ℝ)} (hK : IsCompact K)
    {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b : E × ℝ → E} (c : E × ℝ → ℝ)
    (ha : ContinuousOn a K) (hb : ContinuousOn b K) {h : E → ℝ} (hh : ContDiff ℝ 2 h) :
    ∃ C, ∀ X ∈ K, |parabolicOp a b c (fun Y => h Y.1) X + c X * h X.1| ≤ C := by
  have hf1 : ContDiff ℝ 1 (fderiv ℝ h) := hh.fderiv_right (by norm_num)
  have hD2 : Continuous (fderiv ℝ (fderiv ℝ h)) := hf1.continuous_fderiv (by norm_num)
  have hD1 : Continuous (fderiv ℝ h) := hh.continuous_fderiv (by norm_num)
  have hcont : ContinuousOn (fun X : E × ℝ => ∑ i, ∑ j, a X i j *
      fderiv ℝ (fderiv ℝ h) X.1 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      fderiv ℝ h X.1 (b X)) K := by
    refine (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_).add ?_
    · refine ((continuous_apply j).comp_continuousOn
        ((continuous_apply i).comp_continuousOn ha)).mul ?_
      exact (((hD2.comp continuous_fst).clm_apply continuous_const).clm_apply
        continuous_const).continuousOn
    · exact ((hD1.comp continuous_fst).continuousOn).clm_apply hb
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨C, fun X hX => ?_⟩
  have e : parabolicOp a b c (fun Y => h Y.1) X + c X * h X.1 =
      -(∑ i, ∑ j, a X i j * fderiv ℝ (fderiv ℝ h) X.1 (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ h X.1 (b X)) := by
    rw [parabolicOp_apply']
    simp only [deriv_const']
    ring
  rw [e, abs_neg, ← Real.norm_eq_abs]
  exact hC X hX

/-- Uniform continuity of `f` in the gradient variable on bounded sets. -/
theorem exists_abs_sub_lt {K : Set (E × ℝ)} (hK : IsCompact K) {f : E × ℝ → ℝ → E → ℝ}
    (hf : ContinuousOn (fun z : (E × ℝ) × ℝ × E => f z.1 z.2.1 z.2.2) (K ×ˢ univ))
    (M R : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ δ > (0 : ℝ), ∀ X ∈ K, ∀ s ∈ Icc (-M) M, ∀ q ∈ closedBall (0 : E) R,
      ∀ q' ∈ closedBall (0 : E) R, ‖q - q'‖ < δ → |f X s q - f X s q'| < η := by
  have hS : IsCompact (K ×ˢ (Icc (-M) M ×ˢ closedBall (0 : E) R)) :=
    hK.prod (isCompact_Icc.prod (isCompact_closedBall 0 R))
  have uc := hS.uniformContinuousOn_of_continuous
    (hf.mono (prod_mono subset_rfl (subset_univ _)))
  obtain ⟨δ, hδ, H⟩ := Metric.uniformContinuousOn_iff.1 uc η hη
  refine ⟨δ, hδ, fun X hX s hs q hq q' hq' hqq => ?_⟩
  have hd : dist ((X, s, q) : (E × ℝ) × ℝ × E) (X, s, q') < δ := by
    have e : dist ((X, s, q) : (E × ℝ) × ℝ × E) (X, s, q') = dist q q' := by
      simp [Prod.dist_eq, dist_nonneg]
    rw [e, dist_eq_norm]
    exact hqq
  have := H (X, s, q) ⟨hX, hs, hq⟩ (X, s, q') ⟨hX, hs, hq'⟩ hd
  rwa [Real.dist_eq] at this

/-! ### The shell: a positive maximum of the weighted difference -/

/-- **Shell of the comparison argument.** Let `w ∈ C(Ω̄_T)` with `w ≤ 0` on `Ω̄ × {0}`, and let
`h ≤ 0` be continuous on `Ω̄`. Suppose that for every `m₀ > 0` there is `ε₀ > 0` such that for
`0 < ε < ε₀` no point `X₀ ∈ Ω̄ × (0, T]` is a maximum point over `Ω̄_T` of
`W = e^{−λt} w + ε h` with `W(X₀) ≥ m₀`. Then `w ≤ 0` on `Ω̄_T`. -/
theorem nonpos_of_forall_isMaxOn {Ω : Set E} (hΩc : IsCompact (closure Ω)) {T : ℝ}
    {w : E × ℝ → ℝ} (hw : ContinuousOn w (closure Ω ×ˢ Icc 0 T))
    (h0 : ∀ x ∈ closure Ω, w (x, 0) ≤ 0) {h : E → ℝ} (hh : ContinuousOn h (closure Ω))
    (hh0 : ∀ x ∈ closure Ω, h x ≤ 0) (lam : ℝ)
    (hloc : ∀ m₀ > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo 0 ε₀, ∀ X₀ ∈ closure Ω ×ˢ Ioc 0 T,
      (∀ X ∈ closure Ω ×ˢ Icc 0 T, Real.exp (-lam * X.2) * w X + ε * h X.1 ≤
        Real.exp (-lam * X₀.2) * w X₀ + ε * h X₀.1) →
      m₀ ≤ Real.exp (-lam * X₀.2) * w X₀ + ε * h X₀.1 → False) :
    ∀ X ∈ closure Ω ×ˢ Icc 0 T, w X ≤ 0 := by
  intro X hX
  by_contra hpos
  push Not at hpos
  set m₀ := Real.exp (-lam * X.2) * w X / 2 with hm₀def
  have hm₀ : 0 < m₀ := by positivity
  obtain ⟨ε₀, hε₀, hloc'⟩ := hloc m₀ hm₀
  obtain ⟨H, hH⟩ := hΩc.exists_bound_of_continuousOn hh
  have hH0 : 0 ≤ H := (norm_nonneg _).trans (hH X.1 hX.1)
  set ε := min (ε₀ / 2) (m₀ / (H + 1)) with hεdef
  have hεpos : 0 < ε := lt_min (by linarith) (by positivity)
  have hε : ε ∈ Ioo 0 ε₀ := ⟨hεpos, (min_le_left _ _).trans_lt (by linarith)⟩
  have hεH : ε * H < m₀ := by
    have h1 : ε * (H + 1) ≤ m₀ := by
      have := min_le_right (ε₀ / 2) (m₀ / (H + 1))
      rw [← hεdef, le_div_iff₀ (by linarith)] at this
      exact this
    nlinarith
  have hK : IsCompact (closure Ω ×ˢ Icc 0 T) := hΩc.prod isCompact_Icc
  have hWc : ContinuousOn (fun X : E × ℝ => Real.exp (-lam * X.2) * w X + ε * h X.1)
      (closure Ω ×ˢ Icc 0 T) :=
    ((Continuous.continuousOn (by fun_prop)).mul hw).add
      (continuousOn_const.mul (hh.comp continuousOn_fst fun Y hY => hY.1))
  obtain ⟨X₀, hX₀K, hX₀max⟩ := hK.exists_isMaxOn ⟨X, hX⟩ hWc
  have hhX : -H ≤ h X.1 := by
    have := hH X.1 hX.1
    rw [Real.norm_eq_abs] at this
    linarith [neg_abs_le (h X.1)]
  have hWX : m₀ < Real.exp (-lam * X.2) * w X + ε * h X.1 := by
    have : -(ε * H) ≤ ε * h X.1 := by nlinarith
    linarith
  have hWX₀ := hWX.trans_le (hX₀max hX)
  have ht0 : X₀.2 ≠ 0 := by
    intro ht
    have e1 : w X₀ = w (X₀.1, 0) := congrArg w (Prod.ext rfl ht)
    have e2 : Real.exp (-lam * X₀.2) = 1 := by rw [ht, mul_zero, Real.exp_zero]
    have h1 := h0 X₀.1 hX₀K.1
    have h2 : ε * h X₀.1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hεpos.le (hh0 X₀.1 hX₀K.1)
    beta_reduce at hWX₀
    rw [e1, e2] at hWX₀
    linarith
  exact hloc' ε hε X₀ ⟨hX₀K.1, lt_of_le_of_ne hX₀K.2.1 (Ne.symm ht0), hX₀K.2.2⟩
    (fun Y hY => hX₀max hY) hWX₀.le

/-! ### The interior step -/

/-- **Interior step.** Let `θ ∈ C^{2,1}(V)` and let `ψ = e^{−λt} θ + ε h(x)` touch `W` from
below on `V ∩ Ω_T` at `X₀ ∈ Ω_T`, where `W ≤ W(X₀)` on `Ω_T`. Then at `X₀`
`(λ − c) e^{−λt} θ ≤ e^{−λt} (θ_t + L θ) + ε (h_t + L h + c h)` and
`e^{−λt} D_x θ + ε D h = 0`. -/
theorem interior_step {Ω : Set E} (hΩ : IsOpen Ω) {T : ℝ}
    {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b : E × ℝ → E} {c : E × ℝ → ℝ}
    {V : Set (E × ℝ)} {θ : E × ℝ → ℝ} (hθ : IsC21On V θ) {X₀ : E × ℝ} (hX₀V : X₀ ∈ V)
    (hX₀ : X₀ ∈ Ω ×ˢ Ioc 0 T) {h : E → ℝ} (hh : ContDiff ℝ 2 h) {lam ε : ℝ}
    {W : E × ℝ → ℝ}
    (hle : ∀ X ∈ V ∩ (Ω ×ˢ Ioc 0 T), Real.exp (-lam * X.2) * θ X + ε * h X.1 ≤ W X)
    (heq : Real.exp (-lam * X₀.2) * θ X₀ + ε * h X₀.1 = W X₀)
    (hmax : ∀ X ∈ Ω ×ˢ Ioc 0 T, W X ≤ W X₀)
    (hA : ∀ ξ : E, 0 ≤ ∑ i, ∑ j, a X₀ i j * ξ i * ξ j) :
    (lam - c X₀) * (Real.exp (-lam * X₀.2) * θ X₀) ≤
        Real.exp (-lam * X₀.2) * parabolicOp a b c θ X₀ +
          ε * (parabolicOp a b c (fun Y => h Y.1) X₀ + c X₀ * h X₀.1) ∧
      Real.exp (-lam * X₀.2) • fderiv ℝ (fun y => θ (y, X₀.2)) X₀.1 +
        ε • fderiv ℝ h X₀.1 = 0 := by
  set g : ℝ → ℝ := fun t => Real.exp (-lam * t) with hgdef
  have hg : ContDiff ℝ 1 g := by rw [hgdef]; fun_prop
  have hV := IsC21On.isOpen hθ
  have h1 : IsC21On V (fun X => g X.2 * θ X) := IsC21On.time_mul hθ hg
  have h2 : IsC21On V (fun X => ε * h X.1) := IsC21On.const_mul (isC21On_weight hh hV) ε
  have hψ : IsC21On V (fun X => g X.2 * θ X + ε * h X.1) := IsC21On.add h1 h2
  have hmax' : IsLocalMaxOn W (Ω ×ˢ Ioc 0 T) X₀ := (isMaxOn_iff.2 hmax).isLocalMaxOn
  have hloc := isLocalMaxOn_past_of_touch (θ := fun X => g X.2 * θ X + ε * h X.1) hV hX₀V
    hle heq hmax' (prod_Ioc_mem_nhdsWithin_past hΩ hX₀)
  refine ⟨?_, ?_⟩
  · have key := neg_mul_le_parabolicOp_of_isLocalMaxOn_past (b := b) (c := c) hψ hX₀V hA hloc
    rw [parabolicOp_add h1 h2 hX₀V,
      parabolicOp_time_mul hθ hX₀V (hg.differentiable (by norm_num) X₀.2),
      parabolicOp_const_mul] at key
    have hd : deriv g X₀.2 = g X₀.2 * (-lam * 1) := by
      have := ((hasDerivAt_id X₀.2).const_mul (-lam)).exp
      exact this.deriv
    rw [hd] at key
    linear_combination key
  · have hz := fderiv_slice_eq_zero_of_isLocalMaxOn_past hloc
    have hD : HasFDerivAt (fun y => g X₀.2 * θ (y, X₀.2) + ε * h y)
        (g X₀.2 • fderiv ℝ (fun y => θ (y, X₀.2)) X₀.1 + ε • fderiv ℝ h X₀.1) X₀.1 :=
      ((IsC21On.differentiableAt_slice hθ hX₀V).hasFDerivAt.const_mul (g X₀.2)).add
        ((hh.differentiable (by norm_num) X₀.1).hasFDerivAt.const_mul ε)
    rw [← hD.fderiv]
    exact hz

/-! ### The comparison core -/

/-- **Comparison with local data.** See the module docstring. -/
theorem le_of_data {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {T : ℝ} (hT : 0 ≤ T)
    {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b : E × ℝ → E} {c : E × ℝ → ℝ}
    (ha : ContinuousOn a (closure Ω ×ˢ Icc 0 T)) (hb : ContinuousOn b (closure Ω ×ˢ Icc 0 T))
    (hc : ContinuousOn c (closure Ω ×ˢ Icc 0 T))
    (hell : ∀ X ∈ Ω ×ˢ Ioc 0 T, ∀ ξ : E, 0 ≤ ∑ i, ∑ j, a X i j * ξ i * ξ j)
    {f : E × ℝ → ℝ → E → ℝ}
    (hf : ContinuousOn (fun z : (E × ℝ) × ℝ × E => f z.1 z.2.1 z.2.2)
      ((closure Ω ×ˢ Icc 0 T) ×ˢ univ))
    (hfs : ∀ M : ℝ, ∃ K : ℝ, ∀ X ∈ closure Ω ×ˢ Icc 0 T, ∀ q : E, ∀ s₁ ∈ Icc (-M) M,
      ∀ s₂ ∈ Icc (-M) M, s₂ ≤ s₁ → f X s₁ q - f X s₂ q ≤ K * (s₁ - s₂))
    {w₁ w₂ : E × ℝ → ℝ} (hw₁ : ContinuousOn w₁ (closure Ω ×ˢ Icc 0 T))
    (hw₂ : ContinuousOn w₂ (closure Ω ×ˢ Icc 0 T)) (h0 : ∀ x ∈ Ω, w₁ (x, 0) ≤ w₂ (x, 0))
    (hint : ∀ t₁ > (0 : ℝ), ∃ R : ℝ, ∀ X₀ ∈ Ω ×ˢ Ioc 0 T, t₁ ≤ X₀.2 →
      ∃ P₁ P₂ : Prop, (P₁ ∨ P₂) ∧ IsIntSub (Ω ×ˢ Ioc 0 T) a b c f w₁ X₀ P₁ R ∧
        IsIntSuper (Ω ×ˢ Ioc 0 T) a b c f w₂ X₀ P₂ R)
    (hbd : ∀ X₀ ∈ frontier Ω ×ˢ Ioc 0 T, w₁ X₀ ≤ w₂ X₀ ∨ ∃ v : E, ∃ r : ℝ,
      0 < ⟪v, -inwardUnitNormal Ω X₀.1⟫ ∧ 0 ≤ r ∧
      IsBdrySub Ω v r (fun x => w₁ (x, X₀.2) - w₂ (x, X₀.2)) X₀.1) :
    ∀ X ∈ closure Ω ×ˢ Icc 0 T, w₁ X ≤ w₂ X := by
  have hΩb := (isSmoothConnectedDomain_iff.mp hΩ).1
  have hΩo := hΩb.isOpen
  have hΩc := hΩb.isBounded.isCompact_closure
  have hK : IsCompact (closure Ω ×ˢ Icc 0 T) := hΩc.prod isCompact_Icc
  set w : E × ℝ → ℝ := fun X => w₁ X - w₂ X with hwdef
  have hw : ContinuousOn w (closure Ω ×ˢ Icc 0 T) := hw₁.sub hw₂
  have h0' : ∀ x ∈ closure Ω, w (x, 0) ≤ 0 :=
    le_zero_closure hT hw (fun x hx => sub_nonpos.2 (h0 x hx))
  obtain ⟨h, hh2, hh0, hhB⟩ := exists_uniform_boundary_weight hΩ
  obtain ⟨Kc, hKc⟩ := hK.exists_bound_of_continuousOn hc
  obtain ⟨C, hC⟩ := exists_bound_parabolicOp_weight hK c ha hb hh2
  obtain ⟨G, hG⟩ :=
    hΩc.exists_bound_of_continuousOn (hh2.continuous_fderiv (by norm_num)).continuousOn
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn hw₁
  obtain ⟨M₂, hM₂⟩ := hK.exists_bound_of_continuousOn hw₂
  obtain ⟨Kf, hKf⟩ := hfs (max M₁ M₂)
  set lam := max 0 (Kc + Kf + 1) with hlamdef
  have hlam0 : 0 ≤ lam := le_max_left _ _
  have hlamc : ∀ X ∈ closure Ω ×ˢ Icc 0 T, 1 ≤ lam - c X - Kf := fun X hX => by
    have h1 := hKc X hX
    rw [Real.norm_eq_abs] at h1
    have h2 := le_abs_self (c X)
    have h3 := le_max_right 0 (Kc + Kf + 1)
    linarith
  have hMw : ∀ X ∈ closure Ω ×ˢ Icc 0 T, w₁ X ∈ Icc (-max M₁ M₂) (max M₁ M₂) ∧
      w₂ X ∈ Icc (-max M₁ M₂) (max M₁ M₂) := fun X hX => by
    have h1 := hM₁ X hX
    have h2 := hM₂ X hX
    rw [Real.norm_eq_abs] at h1 h2
    have := le_max_left M₁ M₂
    have := le_max_right M₁ M₂
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [abs_le.1 h1, abs_le.1 h2]
  intro X hX
  refine sub_nonpos.1 (nonpos_of_forall_isMaxOn hΩc hw h0' hh2.continuous.continuousOn hh0 lam
    ?_ X hX)
  intro m₀ hm₀
  obtain ⟨δw, hδw, hδw'⟩ :=
    Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous hw) m₀ hm₀
  obtain ⟨R, hR⟩ := hint δw hδw
  obtain ⟨δ, hδ, hδf⟩ := exists_abs_sub_lt hK hf (max M₁ M₂) (R + 1)
    (show 0 < m₀ / 3 by positivity)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC X hX)
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG X.1 hX.1)
  have hEpos : 0 < (G + 1) * Real.exp (lam * T) := by positivity
  refine ⟨min (m₀ / (3 * (C + 1))) (min 1 δ / ((G + 1) * Real.exp (lam * T))),
    lt_min (by positivity) (div_pos (lt_min one_pos hδ) hEpos), ?_⟩
  intro ε hε X₀ hX₀ hmax hm
  have hε1 : ε * (3 * (C + 1)) < m₀ :=
    (lt_div_iff₀ (by positivity)).1 (hε.2.trans_le (min_le_left _ _))
  have hε2 : ε * ((G + 1) * Real.exp (lam * T)) < min 1 δ :=
    (lt_div_iff₀ hEpos).1 (hε.2.trans_le (min_le_right _ _))
  have hX₀K : X₀ ∈ closure Ω ×ˢ Icc 0 T := ⟨hX₀.1, hX₀.2.1.le, hX₀.2.2⟩
  set e := Real.exp (-lam * X₀.2) with hedef
  have he0 : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 := Real.exp_le_one_iff.2
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hlam0) hX₀.2.1.le)
  have heT : Real.exp (-lam * T) ≤ e := Real.exp_le_exp.2 (by
    have := mul_le_mul_of_nonneg_left hX₀.2.2 hlam0
    linarith)
  have hεh : ε * h X₀.1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε.1.le (hh0 X₀.1 hX₀.1)
  have hew : m₀ ≤ e * w X₀ := by linarith
  have hwnn : 0 < w X₀ := by
    by_contra hneg
    push Not at hneg
    nlinarith [mul_nonpos_of_nonneg_of_nonpos he0.le hneg]
  have hwpos : m₀ ≤ w X₀ := by nlinarith [mul_nonneg (sub_nonneg.2 he1) hwnn.le]
  have ht₁ : δw ≤ X₀.2 := by
    by_contra hlt
    push Not at hlt
    have hY : (X₀.1, (0 : ℝ)) ∈ closure Ω ×ˢ Icc 0 T := ⟨hX₀.1, left_mem_Icc.2 hT⟩
    have hd : dist X₀ (X₀.1, 0) < δw := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_pos hX₀.2.1,
        max_eq_right hX₀.2.1.le]
      exact hlt
    have h1 := hδw' X₀ hX₀K _ hY hd
    rw [Real.dist_eq] at h1
    have h2 := h0' X₀.1 hX₀.1
    have h3 := le_abs_self (w X₀ - w (X₀.1, 0))
    linarith
  by_cases hxΩ : X₀.1 ∈ Ω
  · -- an interior maximum point
    have hX₀Ω : X₀ ∈ Ω ×ˢ Ioc 0 T := ⟨hxΩ, hX₀.2⟩
    obtain ⟨P₁, P₂, hP, ⟨V₁, hV₁, θ₁, hθ₁, hle₁, heq₁, hineq₁, hb₁⟩,
      ⟨V₂, hV₂, θ₂, hθ₂, hle₂, heq₂, hineq₂, hb₂⟩⟩ := hR X₀ hX₀Ω ht₁
    have hV₁o := IsC21On.isOpen hθ₁
    have hV₂o := IsC21On.isOpen hθ₂
    have hθ₁' : IsC21On (V₁ ∩ V₂) θ₁ := IsC21On.inter hθ₁ hV₂o
    have hθ₂' : IsC21On (V₁ ∩ V₂) θ₂ :=
      IsC21On.mono hθ₂ (hV₁o.inter hV₂o) inter_subset_right
    have hΘ := IsC21On.sub hθ₁' hθ₂'
    have hX₀V : X₀ ∈ V₁ ∩ V₂ := ⟨hV₁, hV₂⟩
    obtain ⟨hstep, hgrad⟩ := interior_step (a := a) (b := b) (c := c) hΩo hΘ hX₀V hX₀Ω hh2
      (lam := lam) (ε := ε) (W := fun X => Real.exp (-lam * X.2) * w X + ε * h X.1)
      (fun Y hY => by
        have h1 := hle₁ Y ⟨hY.1.1, hY.2⟩
        have h2 := hle₂ Y ⟨hY.1.2, hY.2⟩
        have h3 := mul_le_mul_of_nonneg_left (show θ₁ Y - θ₂ Y ≤ w₁ Y - w₂ Y by linarith)
          (Real.exp_pos (-lam * Y.2)).le
        simp only [hwdef]
        linarith)
      (by simp only [hwdef, heq₁, heq₂])
      (fun Y hY => hmax Y ⟨subset_closure hY.1, hY.2.1.le, hY.2.2⟩)
      (hell X₀ hX₀Ω)
    rw [← hedef] at hstep hgrad
    rw [parabolicOp_sub hθ₁' hθ₂' hX₀V] at hstep
    simp only [heq₁, heq₂] at hstep
    -- the gradients
    set q₁ := gradient (fun y => θ₁ (y, X₀.2)) X₀.1 with hq₁
    set q₂ := gradient (fun y => θ₂ (y, X₀.2)) X₀.1 with hq₂
    have hD : HasFDerivAt (fun y => θ₁ (y, X₀.2) - θ₂ (y, X₀.2))
        (fderiv ℝ (fun y => θ₁ (y, X₀.2)) X₀.1 - fderiv ℝ (fun y => θ₂ (y, X₀.2)) X₀.1) X₀.1 :=
      (IsC21On.differentiableAt_slice hθ₁' hX₀V).hasFDerivAt.sub
        (IsC21On.differentiableAt_slice hθ₂' hX₀V).hasFDerivAt
    rw [hD.fderiv] at hgrad
    have hqq : ‖q₁ - q₂‖ = ‖fderiv ℝ (fun y => θ₁ (y, X₀.2)) X₀.1 -
        fderiv ℝ (fun y => θ₂ (y, X₀.2)) X₀.1‖ := by
      rw [hq₁, hq₂, gradient, gradient, ← map_sub, LinearIsometryEquiv.norm_map]
    have hnorm : e * ‖q₁ - q₂‖ ≤ ε * G := by
      have h1 := congrArg norm (eq_neg_of_add_eq_zero_left hgrad)
      rw [norm_smul, norm_neg, norm_smul, Real.norm_of_nonneg he0.le,
        Real.norm_of_nonneg hε.1.le] at h1
      rw [hqq, h1]
      exact mul_le_mul_of_nonneg_left (hG X₀.1 hX₀.1) hε.1.le
    have hEE : Real.exp (-lam * T) * Real.exp (lam * T) = 1 := by
      rw [← Real.exp_add]
      simp
    have hdq : ‖q₁ - q₂‖ < min 1 δ := by
      have h1 : ‖q₁ - q₂‖ * Real.exp (-lam * T) ≤ ε * G := by
        nlinarith [norm_nonneg (q₁ - q₂)]
      have h2 : ‖q₁ - q₂‖ ≤ ε * G * Real.exp (lam * T) := by
        have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (lam * T)).le
        rw [mul_assoc, hEE, mul_one] at this
        exact this
      have h3 : ε * G * Real.exp (lam * T) ≤ ε * ((G + 1) * Real.exp (lam * T)) := by
        have := Real.exp_pos (lam * T)
        nlinarith [hε.1]
      linarith
    -- the nonlinearity
    obtain ⟨hs₁, hs₂⟩ := hMw X₀ hX₀K
    have hsle : w₂ X₀ ≤ w₁ X₀ := by
      have : w X₀ = w₁ X₀ - w₂ X₀ := rfl
      linarith
    have hfd : f X₀ (w₁ X₀) q₁ - f X₀ (w₂ X₀) q₂ ≤ Kf * (w₁ X₀ - w₂ X₀) + m₀ / 3 := by
      have hd1 : ‖q₁ - q₂‖ < 1 := hdq.trans_le (min_le_left _ _)
      have hdδ : ‖q₁ - q₂‖ < δ := hdq.trans_le (min_le_right _ _)
      rcases hP with hp | hp
      · have hq1 := hb₁ hp
        have hq2 : ‖q₂‖ ≤ R + 1 := by
          have := norm_sub_norm_le q₂ q₁
          rw [norm_sub_rev] at this
          linarith
        have h1 := hδf X₀ hX₀K (w₁ X₀) hs₁ q₁ (mem_closedBall_zero_iff.2 (by linarith)) q₂
          (mem_closedBall_zero_iff.2 hq2) hdδ
        have h2 := hKf X₀ hX₀K q₂ (w₁ X₀) hs₁ (w₂ X₀) hs₂ hsle
        linarith [le_abs_self (f X₀ (w₁ X₀) q₁ - f X₀ (w₁ X₀) q₂)]
      · have hq2 := hb₂ hp
        have hq1 : ‖q₁‖ ≤ R + 1 := by
          have := norm_sub_norm_le q₁ q₂
          linarith
        have h1 := hδf X₀ hX₀K (w₂ X₀) hs₂ q₁ (mem_closedBall_zero_iff.2 hq1) q₂
          (mem_closedBall_zero_iff.2 (by linarith)) hdδ
        have h2 := hKf X₀ hX₀K q₁ (w₁ X₀) hs₁ (w₂ X₀) hs₂ hsle
        linarith [le_abs_self (f X₀ (w₂ X₀) q₁ - f X₀ (w₂ X₀) q₂)]
    rw [heq₁] at hineq₁
    rw [heq₂] at hineq₂
    have hew' : m₀ ≤ e * (w₁ X₀ - w₂ X₀) := hew
    have hP1 : e * (parabolicOp a b c θ₁ X₀ - parabolicOp a b c θ₂ X₀) ≤
        e * (Kf * (w₁ X₀ - w₂ X₀) + m₀ / 3) :=
      mul_le_mul_of_nonneg_left (by linarith) he0.le
    have hP2 : 0 ≤ (lam - c X₀ - Kf - 1) * (e * (w₁ X₀ - w₂ X₀)) :=
      mul_nonneg (by linarith [hlamc X₀ hX₀K]) (by linarith)
    have hP3 : e * (m₀ / 3) ≤ m₀ / 3 := mul_le_of_le_one_left (by positivity) he1
    have hP4 : ε * (parabolicOp a b c (fun Y => h Y.1) X₀ + c X₀ * h X₀.1) ≤ ε * C :=
      mul_le_mul_of_nonneg_left (le_of_abs_le (hC X₀ hX₀K)) hε.1.le
    have hP5 : ε * C < m₀ / 3 := by linarith [hε.1]
    linarith
  · -- a boundary maximum point
    have hfr : X₀.1 ∈ frontier Ω := ⟨hX₀.1, by rwa [hΩo.interior_eq]⟩
    rcases hbd X₀ ⟨hfr, hX₀.2⟩ with hle |
      ⟨v, r, hv, hr, ⟨A, F, A', DF, hA, hF, hDF, hFd, hev, heqA, hB⟩⟩
    · have : w X₀ ≤ 0 := sub_nonpos.2 hle
      linarith
    · simp only [Prod.mk.eta] at heqA
      have hwz : w X₀ = A X₀.1 + F X₀.1 := by rw [heqA]
      have hAA : HasFDerivAt (fun x => e * A x + ε * h x) (e • A' + ε • fderiv ℝ h X₀.1) X₀.1 :=
        (hA.const_mul e).add ((hh2.differentiable (by norm_num) X₀.1).hasFDerivAt.const_mul ε)
      have hFF : ContinuousOn (fun x => -e * F x) (closure Ω) := continuousOn_const.mul hF
      have hDFF : ContinuousOn (fun x => (-e) • DF x) (closure Ω) := hDF.const_smul (-e)
      have hFFd : ∀ x ∈ Ω, HasFDerivAt (fun x => -e * F x) ((-e) • DF x) x :=
        fun x hx => (hFd x hx).const_mul (-e)
      have key := apply_le_of_isMaxOn_sub hΩb hfr hv hAA hFF hDFF hFFd
        (by
          filter_upwards [hev, self_mem_nhdsWithin] with x hx₁ hx
          have hxK : (x, X₀.2) ∈ closure Ω ×ˢ Icc 0 T := ⟨hx, hX₀K.2⟩
          have h1 : e * w (x, X₀.2) + ε * h x ≤ e * w X₀ + ε * h X₀.1 := hmax (x, X₀.2) hxK
          simp only [hwdef] at h1
          have h2 := mul_le_mul_of_nonneg_left hx₁ he0.le
          simp only [hwdef] at hwz
          rw [hwz] at h1
          linarith)
      simp only [add_apply, smul_apply, smul_eq_mul] at key
      have hP1 := mul_le_mul_of_nonneg_left hB he0.le
      have hP3 : 0 ≤ r * (e * (A X₀.1 + F X₀.1) + ε * h X₀.1) := by
        rw [← hwz]
        exact mul_nonneg hr (by linarith)
      have hP4 := mul_lt_mul_of_pos_left (hhB X₀.1 hfr v hv r hr) hε.1
      linarith

end ReactionDiffusionLib.LamLou.Internal.Ch01Cmp

end
