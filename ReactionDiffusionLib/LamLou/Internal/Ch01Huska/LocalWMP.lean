/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.HopfShift
public import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.WMPMain
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicStrongSubsolution

/-!
# A local weak maximum principle for the oblique problem (internal)

Let `Ω` be a smooth bounded domain, `G` open and `U = Ω ∩ G`. A strong subsolution `u` of
`u_t − aⁱʲ D_{ij} u − bⁱ D_i u − c u ≤ 0` on `U × (τ, T)` (bounded measurable coefficients,
`|c| ≤ Λ`), continuous on `Ū × [τ, T]` with spatial gradient continuous on `Ū × (τ, T]`,
with `p · D u + p⁰ u ≤ 0` on `(∂Ω ∩ G) × (τ, T]` (`p · n < 0` for the inward normal `n`,
`p⁰ ≥ 0`), `u ≤ 0` at `t = τ` and `u ≤ 0` on `(Ū \ G) × [τ, T]`, satisfies `u ≤ 0` on
`Ū × [τ, T]` (`local_wmp`).

The proof is that of `wmp_upper` (with `M = 0`): at a positive maximum of
`z = e^{−Λ t} u − ε e^t` the point is not interior (`no_backward_max`), not on `Ū \ G`
(where `u ≤ 0`), and not on `∂Ω ∩ G` (boundary point lemma in a ball inside `U`,
`hopf_barrier_le_shift`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.local_wmp`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Huska

open MeasureTheory Set Filter TauCeti TauCeti.PDE Metric ReactionDiffusionLib.ParabolicEmbedding
open ReactionDiffusionLib.LamLou.Internal.Ch01KS
open scoped ENNReal Topology RealInnerProductSpace

/-- Bounded measurable uniformly elliptic coefficients on a set `S`. -/
structure CoeffBdOn {N : ℕ} (S : Set (EuclideanSpace ℝ (Fin N) × ℝ)) (lam Λ : ℝ)
    (a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
    (c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) : Prop where
  hell : ∀ X ∈ S, ∀ ξ : EuclideanSpace ℝ (Fin N), lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a X i j * ξ i * ξ j
  hbd : ∀ X ∈ S, (∀ i j, |a X i j| ≤ Λ) ∧ ‖b X‖ ≤ Λ ∧ |c X| ≤ Λ
  ham : ∀ i j, AEStronglyMeasurable (fun X => a X i j) (volume.restrict S)
  hbm : ∀ i, AEStronglyMeasurable (fun X => b X i) (volume.restrict S)

theorem CoeffBdOn.mono {N : ℕ} {S S' : Set (EuclideanSpace ℝ (Fin N) × ℝ)} {lam Λ : ℝ}
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (h : CoeffBdOn S lam Λ a b c) (hS : S' ⊆ S) :
    CoeffBdOn S' lam Λ a b c where
  hell X hX := h.hell X (hS hX)
  hbd X hX := h.hbd X (hS hX)
  ham i j := (h.ham i j).mono_measure (Measure.restrict_mono hS le_rfl)
  hbm i := (h.hbm i).mono_measure (Measure.restrict_mono hS le_rfl)

/-- The fields of `z = e^{−k t} u − M − ε e^t` for a strong subsolution `u` on `Q₀`, with
`z_t − aⁱʲ D_{ij} z − bⁱ D_i z ≤ (c − k) e^{−k t} u − ε e^t` a.e. -/
theorem z_fields_sub {N : ℕ} {Q₀ : Set (EuclideanSpace ℝ (Fin N) × ℝ)} {τ T : ℝ}
    (hQ₀ : IsOpen Q₀) (hQ₀b : Bornology.IsBounded Q₀) (hQ₀T : Q₀ ⊆ univ ×ˢ Icc τ T)
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hsub : LamLou.IsParabolicStrongSubsolution ((N : ℝ) + 1) Q₀ a b c (fun _ => 0) u)
    (k M ε : ℝ) :
    ∃ (zt : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (zx : Fin N → EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
      (zxx : Fin N → Fin N → EuclideanSpace ℝ (Fin N) × ℝ → ℝ),
      IsW21pSobolev ((N : ℝ) + 1) Q₀
        (fun X => ((Real.exp (-k * X.2) * u X + (-M + -ε * Real.exp X.2) : ℝ) : ℂ))
        (fun X => (zt X : ℂ)) (fun i X => (zx i X : ℂ)) (fun i j X => (zxx i j X : ℂ)) ∧
      ∀ᵐ X ∂(volume.restrict Q₀),
        zt X - ∑ i, ∑ l, a X i l * zxx i l X - ∑ i, b X i * zx i X ≤
          (c X - k) * (Real.exp (-k * X.2) * u X) - ε * Real.exp X.2 := by
  obtain ⟨wt, wx, wxx, hW, hle⟩ := Ch01KS.IsParabolicStrongSubsolution.exp_mul hQ₀T k hsub
  have hG := isW21pSobolev_time_exp (p := (N : ℝ) + 1) hQ₀ hQ₀b (-M) (-ε)
  refine ⟨_, _, _, isW21pSobolev_add hW hG, ?_⟩
  filter_upwards [hle] with X hX
  simp only [add_zero, mul_zero] at hX ⊢
  linarith

/-- A small closed cylinder around a point of `U × (τ, T)`, inside `U × (τ, T)`. -/
theorem exists_cyl_loc {N : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U) {τ T : ℝ}
    {Y : EuclideanSpace ℝ (Fin N) × ℝ} (hY : Y ∈ U ×ˢ Ioo τ T) :
    ∃ r > 0, closedBall Y.1 r ×ˢ Icc (Y.2 - r) (Y.2 + r) ⊆ U ×ˢ Ioo τ T := by
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU _ hY.1
  refine ⟨min (ε / 2) (min ((Y.2 - τ) / 2) ((T - Y.2) / 2)), lt_min (by positivity)
    (lt_min (by linarith [hY.2.1]) (by linarith [hY.2.2])), ?_⟩
  rintro ⟨x, t⟩ ⟨hx, ht⟩
  have h1 := min_le_left (ε / 2) (min ((Y.2 - τ) / 2) ((T - Y.2) / 2))
  have h2 := (min_le_right (ε / 2) (min ((Y.2 - τ) / 2) ((T - Y.2) / 2))).trans
    (min_le_left _ _)
  have h3 := (min_le_right (ε / 2) (min ((Y.2 - τ) / 2) ((T - Y.2) / 2))).trans
    (min_le_right _ _)
  refine ⟨hεU (mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (by linarith))), ?_, ?_⟩
  · have := ht.1; linarith [hY.2.1]
  · have := ht.2; linarith [hY.2.2]

/-- **No positive interior maximum of `z`** (subsolutions, time origin `τ`). -/
theorem z_no_interior_max_loc {N : ℕ} (hN : 0 < N) {U : Set (EuclideanSpace ℝ (Fin N))}
    (hU : IsOpen U) {τ T lam Λ k M ε t₁ : ℝ} (hlam : 0 < lam) (hε : 0 < ε) (hM : 0 ≤ M)
    (ht₁ : t₁ < T)
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hco : CoeffBdOn (U ×ˢ Ioo τ T) lam Λ a b c)
    (hck : ∀ X ∈ U ×ˢ Ioo τ T, c X ≤ k) (hu : ContinuousOn u (closure U ×ˢ Icc τ T))
    (hsub : ∀ Q' : Set (EuclideanSpace ℝ (Fin N) × ℝ), IsOpen Q' → IsCompact (closure Q') →
      closure Q' ⊆ U ×ˢ Ioo τ T →
      LamLou.IsParabolicStrongSubsolution ((N : ℝ) + 1) Q' a b c (fun _ => 0) u)
    {Y : EuclideanSpace ℝ (Fin N) × ℝ} (hY : Y ∈ U ×ˢ Ioc τ t₁)
    (hYpos : 0 < Real.exp (-k * Y.2) * u Y + (-M + -ε * Real.exp Y.2))
    (hmax : ∀ Z ∈ closure U ×ˢ Icc τ t₁,
      Real.exp (-k * Z.2) * u Z + (-M + -ε * Real.exp Z.2) ≤
        Real.exp (-k * Y.2) * u Y + (-M + -ε * Real.exp Y.2)) : False := by
  set z : EuclideanSpace ℝ (Fin N) × ℝ → ℝ :=
    fun X => Real.exp (-k * X.2) * u X + (-M + -ε * Real.exp X.2) with hz
  have hYT : Y ∈ U ×ˢ Ioo τ T := ⟨hY.1, hY.2.1, hY.2.2.trans_lt ht₁⟩
  obtain ⟨r, hr, hcyl⟩ := exists_cyl_loc hU hYT
  set Q₀ : Set (EuclideanSpace ℝ (Fin N) × ℝ) := ball Y.1 r ×ˢ Ioo (Y.2 - r) (Y.2 + r) with hQ₀
  have hQ₀o : IsOpen Q₀ := isOpen_ball.prod isOpen_Ioo
  have hQ₀cl : closure Q₀ ⊆ U ×ˢ Ioo τ T := by
    rw [hQ₀, closure_prod_eq, closure_ball _ hr.ne', closure_Ioo (by linarith)]
    exact hcyl
  have hQ₀c : IsCompact (closure Q₀) := by
    rw [hQ₀, closure_prod_eq, closure_ball _ hr.ne', closure_Ioo (by linarith)]
    exact (isCompact_closedBall _ _).prod isCompact_Icc
  have hQ₀U : Q₀ ⊆ U ×ˢ Ioo τ T := subset_closure.trans hQ₀cl
  have hQ₀T : Q₀ ⊆ univ ×ˢ Icc τ T := fun X hX =>
    ⟨mem_univ _, (hQ₀U hX).2.1.le, (hQ₀U hX).2.2.le⟩
  have hzc : ContinuousOn z Q₀ := by
    have h1 : ContinuousOn u Q₀ := hu.mono fun X hX =>
      ⟨subset_closure (hQ₀U hX).1, (hQ₀U hX).2.1.le, (hQ₀U hX).2.2.le⟩
    exact ((by fun_prop : Continuous fun X : EuclideanSpace ℝ (Fin N) × ℝ =>
      Real.exp (-k * X.2)).continuousOn.mul h1).add (by fun_prop)
  set Q := Q₀ ∩ z ⁻¹' Ioi 0 with hQ
  have hQo : IsOpen Q := hzc.isOpen_inter_preimage hQ₀o isOpen_Ioi
  have hQQ₀ : Q ⊆ Q₀ := inter_subset_left
  have hYQ : Y ∈ Q := ⟨⟨mem_ball_self hr, by linarith, by linarith⟩, hYpos⟩
  obtain ⟨zt, zx, zxx, hW, heq⟩ := z_fields_sub hQ₀o (hQ₀c.isBounded.subset subset_closure)
    hQ₀T (hsub Q₀ hQ₀o hQ₀c hQ₀cl) k M ε
  have hco' := hco.mono (hQQ₀.trans hQ₀U)
  refine no_backward_max hN hlam (le_max_right Λ 0) (mul_pos hε (Real.exp_pos τ)) hQo
    (Λ := max Λ 0) hco'.hell
    (fun X hX => ⟨fun i j => ((hco'.hbd X hX).1 i j).trans (le_max_left _ _),
      (hco'.hbd X hX).2.1.trans (le_max_left _ _)⟩)
    hco'.ham hco'.hbm (isW21pSobolev_mono hQQ₀ hW) ?_ (hzc.mono hQQ₀) hYQ ?_
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset hQQ₀ heq,
      ae_restrict_mem hQo.measurableSet] with X hX hXQ
    have hXU := hQ₀U (hQQ₀ hXQ)
    have hck' := hck X hXU
    have hzpos : 0 < z X := hXQ.2
    have hw : 0 ≤ Real.exp (-k * X.2) * u X := by
      have : 0 ≤ ε * Real.exp X.2 := by positivity
      simp only [hz] at hzpos; linarith
    have h1 : (c X - k) * (Real.exp (-k * X.2) * u X) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hw
    have h2 : ε * Real.exp τ ≤ ε * Real.exp X.2 :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hXU.2.1.le) hε.le
    linarith
  · intro Z hZ hZt
    have hZU := hQ₀U (hQQ₀ hZ)
    exact hmax Z ⟨subset_closure hZU.1, hZU.2.1.le, hZt.trans hY.2.2⟩

/-- **No positive boundary maximum of `z` on `∂Ω ∩ G`** when the values in `U = Ω ∩ G` are
strictly smaller. -/
theorem z_no_boundary_max_loc {N : ℕ} (hN : 0 < N) {Ω G : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain Ω) (hG : IsOpen G) {τ T lam Λ k M ε t₁ : ℝ} (hlam : 0 < lam)
    (hε : 0 < ε) (hM : 0 ≤ M) (ht₁ : t₁ < T)
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c p0 u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {Du : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ}
    (hco : CoeffBdOn ((Ω ∩ G) ×ˢ Ioo τ T) lam Λ a b c)
    (hck : ∀ X ∈ (Ω ∩ G) ×ˢ Ioo τ T, c X ≤ k)
    (hu : ContinuousOn u (closure (Ω ∩ G) ×ˢ Icc τ T))
    (hsub : ∀ Q' : Set (EuclideanSpace ℝ (Fin N) × ℝ), IsOpen Q' → IsCompact (closure Q') →
      closure Q' ⊆ (Ω ∩ G) ×ˢ Ioo τ T →
      LamLou.IsParabolicStrongSubsolution ((N : ℝ) + 1) Q' a b c (fun _ => 0) u)
    (hDc : ContinuousOn Du (closure (Ω ∩ G) ×ˢ Ioc τ T))
    (hDd : ∀ X ∈ (Ω ∩ G) ×ˢ Ioc τ T, HasFDerivAt (fun y => u (y, X.2)) (Du X) X.1)
    (hBc : ∀ X ∈ (frontier Ω ∩ G) ×ˢ Ioc τ T, Du X (p X) + p0 X * u X ≤ 0)
    (hobl : ∀ X ∈ (frontier Ω ∩ G) ×ˢ Ioc τ T,
      0 < inner ℝ (p X) (-inwardUnitNormal Ω X.1) ∧ 0 ≤ p0 X)
    {X' : EuclideanSpace ℝ (Fin N) × ℝ} (hX'f : X'.1 ∈ frontier Ω) (hX'G : X'.1 ∈ G)
    (hX't : X'.2 ∈ Ioc τ t₁)
    (hzpos : 0 < Real.exp (-k * X'.2) * u X' + (-M + -ε * Real.exp X'.2))
    (hmax : ∀ Z ∈ closure (Ω ∩ G) ×ˢ Icc τ t₁,
      Real.exp (-k * Z.2) * u Z + (-M + -ε * Real.exp Z.2) ≤
        Real.exp (-k * X'.2) * u X' + (-M + -ε * Real.exp X'.2))
    (hint : ∀ Y ∈ (Ω ∩ G) ×ˢ Ioc τ t₁,
      Real.exp (-k * Y.2) * u Y + (-M + -ε * Real.exp Y.2) <
        Real.exp (-k * X'.2) * u X' + (-M + -ε * Real.exp X'.2)) : False := by
  obtain ⟨x', t'⟩ := X'
  simp only at hX'f hX'G hX't hzpos hmax hint
  set U := Ω ∩ G with hUdef
  have hUo : IsOpen U := hΩ.isOpen.inter hG
  set z : EuclideanSpace ℝ (Fin N) × ℝ → ℝ :=
    fun X => Real.exp (-k * X.2) * u X + (-M + -ε * Real.exp X.2) with hz
  set zs := z (x', t') with hzs
  set Λ' := max Λ 0 with hΛ'
  have hΛ'0 : 0 ≤ Λ' := le_max_right _ _
  set ν := inwardUnitNormal Ω x' with hν
  have ht'0 : 0 < t' - τ := by linarith [hX't.1]
  obtain ⟨d, hd, hdG⟩ := Metric.isOpen_iff.mp hG _ hX'G
  obtain ⟨R, hR, hRle, hballΩ, hνn⟩ :=
    Ch01Hopf.exists_small_ball_at_frontier hΩ hX'f (r := min (√(t' - τ) / 2) (d / 4))
      (lt_min (by positivity) (by positivity))
  have hRt : R ^ 2 < t' - τ := by
    have h1 : R ^ 2 ≤ (√(t' - τ) / 2) ^ 2 :=
      pow_le_pow_left₀ hR.le (hRle.trans (min_le_left _ _)) 2
    rw [div_pow, Real.sq_sqrt ht'0.le] at h1
    linarith
  have hRd : R ≤ d / 4 := hRle.trans (min_le_right _ _)
  set y := x' + R • ν with hy
  have hxy : x' - y = -(R • ν) := by rw [hy]; abel
  have hxyn : ‖x' - y‖ = R := by
    rw [hxy, norm_neg, norm_smul, hνn, Real.norm_eq_abs, abs_of_pos hR, mul_one]
  have hballG : ball y R ⊆ G := by
    intro w hw
    refine hdG (mem_ball.mpr ?_)
    have h1 : dist w y < R := mem_ball.mp hw
    have h2 : dist y x' = R := by rw [dist_comm, dist_eq_norm, hxyn]
    have := dist_triangle w y x'
    linarith
  have hballU : ball y R ⊆ U := fun w hw => ⟨hballΩ hw, hballG hw⟩
  have hcbU : closedBall y R ⊆ closure U := by
    rw [← closure_ball y hR.ne']; exact closure_mono hballU
  have hcylK : closedBall y R ×ˢ Icc (t' - R ^ 2) t' ⊆ closure U ×ˢ Icc τ t₁ :=
    prod_mono hcbU (Icc_subset_Icc (by linarith) hX't.2)
  have hKT : closure U ×ˢ Icc τ t₁ ⊆ closure U ×ˢ Icc τ T :=
    prod_mono le_rfl (Icc_subset_Icc le_rfl ht₁.le)
  have hzc := continuousOn_z hu k M ε
  set v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ :=
    fun X => -1 * z X + (zs + 0 * Real.exp X.2) with hv
  have hvz : ∀ X, v X = zs - z X := fun X => by simp only [hv]; ring
  have hsubT : U ×ˢ Ioo τ t' ⊆ U ×ˢ Ioo τ T :=
    prod_mono le_rfl (Ioo_subset_Ioo le_rfl (hX't.2.trans_lt ht₁).le)
  have hco' := hco.mono hsubT
  have hvc : ContinuousOn v (closedBall y R ×ˢ Icc (t' - R ^ 2) t') := by
    have h1 : ContinuousOn z (closedBall y R ×ˢ Icc (t' - R ^ 2) t') :=
      hzc.mono (hcylK.trans hKT)
    exact (continuousOn_const.mul h1).add (continuousOn_const.add (continuousOn_const.mul
      (Real.continuous_exp.comp continuous_snd).continuousOn))
  have hvnn : ∀ X ∈ closedBall y R ×ˢ Icc (t' - R ^ 2) t', 0 ≤ v X := fun X hX => by
    rw [hvz]; have := hmax X (hcylK hX); simp only [hz, hzs]; linarith
  have hvpos : ∀ X ∈ ball y R ×ˢ Ioc (t' - R ^ 2) t', 0 < v X := fun X hX => by
    rw [hvz]
    have := hint X ⟨hballU hX.1, by linarith [hX.2.1], hX.2.2.trans hX't.2⟩
    simp only [hz, hzs]; linarith
  have hsup : ∀ Q' : Set (EuclideanSpace ℝ (Fin N) × ℝ), IsOpen Q' → IsCompact (closure Q') →
      closure Q' ⊆ U ×ˢ Ioo τ t' →
      ∃ (vt : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (vx : Fin N → EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
        (vxx : Fin N → Fin N → EuclideanSpace ℝ (Fin N) × ℝ → ℝ),
        IsW21pSobolev ((N : ℝ) + 1) Q' (fun X => (v X : ℂ)) (fun X => (vt X : ℂ))
          (fun i X => (vx i X : ℂ)) (fun i j X => (vxx i j X : ℂ)) ∧
        ∀ᵐ X ∂(volume.restrict Q'),
          0 ≤ vt X - ∑ i, ∑ l, a X i l * vxx i l X - ∑ i, b X i * vx i X +
            (Λ' + |k|) * v X := by
    intro Q' hQ'o hQ'c hQ'sub
    have hQ'b : Bornology.IsBounded Q' := hQ'c.isBounded.subset subset_closure
    have hQ'U : Q' ⊆ U ×ˢ Ioo τ t' := subset_closure.trans hQ'sub
    obtain ⟨zt, zx, zxx, hW, heq⟩ := z_fields_sub hQ'o hQ'b
      (fun X hX => ⟨mem_univ _, (hsubT (hQ'U hX)).2.1.le, (hsubT (hQ'U hX)).2.2.le⟩)
      (hsub Q' hQ'o hQ'c (hQ'sub.trans hsubT)) k M ε
    refine ⟨_, _, _, isW21pSobolev_const_sub hQ'o hQ'b zs hW, ?_⟩
    filter_upwards [heq, ae_restrict_mem hQ'o.measurableSet] with X hX hXQ
    have hXU := hQ'U hXQ
    have hck' := hck X (hsubT hXU)
    have hcb := (hco.hbd X (hsubT hXU)).2.2
    have hvX : 0 ≤ v X := by
      rw [hvz]
      have := hmax X ⟨subset_closure hXU.1, hXU.2.1.le, hXU.2.2.le.trans hX't.2⟩
      linarith
    have hP : 0 ≤ zs + M + ε * Real.exp X.2 := by
      have : 0 ≤ ε * Real.exp X.2 := by positivity
      linarith
    have h1 : 0 ≤ -(c X - k) * (zs + M + ε * Real.exp X.2) :=
      mul_nonneg (by linarith) hP
    have hK1 : 0 ≤ c X - k + (Λ' + |k|) := by
      have := neg_abs_le (c X); have := le_abs_self k
      have : |c X| ≤ Λ' := hcb.trans (le_max_left _ _)
      linarith
    have h2 : 0 ≤ (c X - k + (Λ' + |k|)) * v X := mul_nonneg hK1 hvX
    have h3 : 0 ≤ ε * Real.exp X.2 := by positivity
    have hsplit : (-1 * zt X + 0 * Real.exp X.2) -
        ∑ i, ∑ l, a X i l * (-1 * zxx i l X + 0) - ∑ i, b X i * (-1 * zx i X + 0) +
        (Λ' + |k|) * v X =
        -(zt X - ∑ i, ∑ l, a X i l * zxx i l X - ∑ i, b X i * zx i X) +
        (Λ' + |k|) * v X := by
      simp only [add_zero, zero_mul, mul_neg, neg_mul, one_mul, Finset.sum_neg_distrib]
      ring
    rw [hsplit]
    have hvexp : v X = zs - (Real.exp (-k * X.2) * u X + (-M + -ε * Real.exp X.2)) :=
      hvz X
    have hw : Real.exp (-k * X.2) * u X = zs + M + ε * Real.exp X.2 - v X := by
      rw [hvexp]; ring
    have hid : (c X - k) * (Real.exp (-k * X.2) * u X) - ε * Real.exp X.2 =
        -(-(c X - k) * (zs + M + ε * Real.exp X.2) +
          (c X - k + (Λ' + |k|)) * v X + ε * Real.exp X.2) + (Λ' + |k|) * v X := by
      rw [hw]; ring
    linarith
  obtain ⟨ε', α, hε', hα, hbar⟩ := hopf_barrier_le_shift hN hlam hΛ'0 (K := Λ' + |k|)
    (by positivity) hUo hR hballU hRt (a := a) (b := b) hco'.hell
    (fun X hX => ⟨fun i j => ((hco'.hbd X hX).1 i j).trans (le_max_left _ _),
      (hco'.hbd X hX).2.1.trans (le_max_left _ _)⟩)
    hco'.ham hco'.hbm hvc hvnn hvpos hsup
  have ht'T : t' ∈ Ioc τ T := ⟨hX't.1, hX't.2.trans ht₁.le⟩
  have hobl' := hobl (x', t') ⟨⟨hX'f, hX'G⟩, ht'T⟩
  have hp : 0 < ⟪p (x', t'), x' - y⟫ := by
    rw [hxy, inner_neg_right, inner_smul_right]
    have := hobl'.1
    rw [inner_neg_right] at this
    nlinarith
  have hek : 0 < Real.exp (k * t') := Real.exp_pos _
  have hx'cl : x' ∈ closure U := by
    have : x' ∈ closedBall y R := by rw [mem_closedBall, dist_eq_norm, hxyn]
    exact hcbU this
  have hlt := fderiv_neg_of_barrier (Ω := U) (I := Ioc τ T) (f := fun X => -u X)
    (Df := fun X => -Du X) (x₁ := x') (y := y) (p := p (x', t')) (s := t')
    (ε := Real.exp (k * t') * ε') (α := α) hR (by positivity) hα hxyn hp hballU ht'T
    ((hDc _ ⟨hx'cl, ht'T⟩).neg)
    ((hu _ ⟨hx'cl, ht'T.1.le, ht'T.2⟩).mono
      (prod_mono le_rfl Ioc_subset_Icc_self)).neg
    (fun X hX => (hDd X hX).neg) (fun x hx1 hx2 => by
      have h := hbar x hx1 hx2
      rw [hvz] at h
      have h3 : zs - z (x, t') = Real.exp (-k * t') * (u (x', t') - u (x, t')) := by
        simp only [hzs, hz]; ring
      have e1 : Real.exp (k * t') * Real.exp (-k * t') = 1 := by
        rw [← Real.exp_add]; simp
      have h2 := mul_le_mul_of_nonneg_left h hek.le
      rw [h3, ← mul_assoc (Real.exp (k * t')) (Real.exp (-k * t')), e1, one_mul] at h2
      linarith)
  have hBX := hBc (x', t') ⟨⟨hX'f, hX'G⟩, ht'T⟩
  change -(Du (x', t') (p (x', t'))) < 0 at hlt
  have hupos : 0 < u (x', t') := by
    have h1 : 0 < Real.exp (-k * t') * u (x', t') := by
      have : 0 < ε * Real.exp t' := by positivity
      linarith
    exact pos_of_mul_pos_right h1 (Real.exp_pos _).le
  have := mul_nonneg hobl'.2 hupos.le
  linarith

/-- **Local weak maximum principle for the oblique problem** (strong subsolutions, `N ≥ 1`).
On `U = Ω ∩ G`: if `u ≤ 0` at `t = τ` and on `(Ū \ G) × [τ, T]`, `|c| ≤ Λ`, and
`p · D u + p⁰ u ≤ 0` on `(∂Ω ∩ G) × (τ, T]` with `p · n < 0` (`n` inward) and `p⁰ ≥ 0`, then
`u ≤ 0` on `Ū × [τ, T]`. -/
theorem local_wmp {N : ℕ} (hN : 0 < N) {Ω G : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain Ω) (hG : IsOpen G) {τ T lam Λ : ℝ} (hlam : 0 < lam)
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c p0 u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {Du : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ}
    (hco : CoeffBdOn ((Ω ∩ G) ×ˢ Ioo τ T) lam Λ a b c)
    (hu : ContinuousOn u (closure (Ω ∩ G) ×ˢ Icc τ T))
    (hsub : ∀ Q' : Set (EuclideanSpace ℝ (Fin N) × ℝ), IsOpen Q' → IsCompact (closure Q') →
      closure Q' ⊆ (Ω ∩ G) ×ˢ Ioo τ T →
      LamLou.IsParabolicStrongSubsolution ((N : ℝ) + 1) Q' a b c (fun _ => 0) u)
    (hDc : ContinuousOn Du (closure (Ω ∩ G) ×ˢ Ioc τ T))
    (hDd : ∀ X ∈ (Ω ∩ G) ×ˢ Ioc τ T, HasFDerivAt (fun y => u (y, X.2)) (Du X) X.1)
    (hBc : ∀ X ∈ (frontier Ω ∩ G) ×ˢ Ioc τ T, Du X (p X) + p0 X * u X ≤ 0)
    (hobl : ∀ X ∈ (frontier Ω ∩ G) ×ˢ Ioc τ T,
      0 < inner ℝ (p X) (-inwardUnitNormal Ω X.1) ∧ 0 ≤ p0 X)
    (h0 : ∀ x ∈ closure (Ω ∩ G), u (x, τ) ≤ 0)
    (hside : ∀ x ∈ closure (Ω ∩ G), x ∉ G → ∀ t ∈ Icc τ T, u (x, t) ≤ 0) :
    ∀ x ∈ closure (Ω ∩ G), ∀ t ∈ Icc τ T, u (x, t) ≤ 0 := by
  set U := Ω ∩ G with hUdef
  have hUo : IsOpen U := hΩ.isOpen.inter hG
  have hck : ∀ X ∈ U ×ˢ Ioo τ T, c X ≤ Λ := fun X hX =>
    (le_abs_self _).trans (hco.hbd X hX).2.2
  intro x hx t ht
  by_contra hlt
  rw [not_le] at hlt
  have htτ : τ < t := by
    rcases ht.1.lt_or_eq with h | h
    · exact h
    · subst h; have := h0 x hx; linarith
  -- a time `t₁ < T` with `u(x, t₁) > 0`
  obtain ⟨t₁, ht₁, hlt₁⟩ : ∃ t₁ ∈ Ioo τ T, 0 < u (x, t₁) := by
    rcases ht.2.lt_or_eq with h | h
    · exact ⟨t, ⟨htτ, h⟩, hlt⟩
    · subst h
      have hf : ContinuousWithinAt (fun s => u (x, s)) (Icc τ t) t :=
        (hu _ ⟨hx, ht⟩).comp (Continuous.prodMk_right x).continuousWithinAt
          fun s hs => ⟨hx, hs⟩
      obtain ⟨δ, hδ, hδf⟩ := Metric.mem_nhdsWithin_iff.1 (hf.eventually (lt_mem_nhds hlt))
      set s := max ((τ + t) / 2) (t - δ / 2) with hsdef
      have h1 : (τ + t) / 2 ≤ s := le_max_left _ _
      have h2 : t - δ / 2 ≤ s := le_max_right _ _
      have h3 : s < t := max_lt (by linarith) (by linarith)
      refine ⟨s, ⟨by linarith, h3⟩, hδf ⟨?_, ⟨by linarith, h3.le⟩⟩⟩
      rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
  set w₁ := Real.exp (-Λ * t₁) * u (x, t₁) with hw₁
  have hw₁0 : 0 < w₁ := mul_pos (Real.exp_pos _) hlt₁
  set ε := w₁ / (2 * Real.exp t₁) with hεdef
  have hε : 0 < ε := div_pos hw₁0 (by positivity)
  set z : EuclideanSpace ℝ (Fin N) × ℝ → ℝ :=
    fun X => Real.exp (-Λ * X.2) * u X + (-0 + -ε * Real.exp X.2) with hz
  have hzX₁ : 0 < z (x, t₁) := by
    have : ε * Real.exp t₁ = w₁ / 2 := by rw [hεdef]; field_simp
    simp only [hz]; rw [← hw₁]; linarith
  set K' := closure U ×ˢ Icc τ t₁ with hK'
  have hK'c : IsCompact K' :=
    (hΩ.isCompact_closure.of_isClosed_subset isClosed_closure
      (closure_mono inter_subset_left)).prod isCompact_Icc
  have hK'T : K' ⊆ closure U ×ˢ Icc τ T := prod_mono le_rfl (Icc_subset_Icc le_rfl ht₁.2.le)
  have hzc : ContinuousOn z K' := continuousOn_z (hu.mono hK'T) Λ 0 ε
  have hX₁K : (x, t₁) ∈ K' := ⟨hx, ht₁.1.le, le_rfl⟩
  obtain ⟨⟨x', t'⟩, hX'K, hmax⟩ := hK'c.exists_isMaxOn ⟨(x, t₁), hX₁K⟩ hzc
  have hmax' : ∀ Z ∈ K', z Z ≤ z (x', t') := fun Z hZ => hmax hZ
  have hz' : 0 < z (x', t') := lt_of_lt_of_le hzX₁ (hmax' _ hX₁K)
  have hu' : 0 < u (x', t') := by
    have h1 : 0 < Real.exp (-Λ * t') * u (x', t') := by
      have : 0 < ε * Real.exp t' := by positivity
      simp only [hz] at hz'; linarith
    exact pos_of_mul_pos_right h1 (Real.exp_pos _).le
  have ht' : τ < t' := by
    rcases hX'K.2.1.lt_or_eq with h | h
    · exact h
    · exfalso
      subst h
      have := h0 x' hX'K.1
      linarith
  by_cases hxU : x' ∈ U
  · exact z_no_interior_max_loc hN hUo hlam hε le_rfl ht₁.2 hco hck hu hsub
      ⟨hxU, ht', hX'K.2.2⟩ hz' hmax'
  · by_cases hxG : x' ∈ G
    · have hxf : x' ∈ frontier Ω := by
        rw [frontier, hΩ.isOpen.interior_eq]
        exact ⟨closure_mono inter_subset_left hX'K.1, fun h => hxU ⟨h, hxG⟩⟩
      refine z_no_boundary_max_loc hN hΩ hG hlam hε le_rfl ht₁.2 hco hck hu hsub hDc hDd hBc
        hobl (X' := (x', t')) hxf hxG ⟨ht', hX'K.2.2⟩ hz' hmax' ?_
      intro Y hY
      by_contra hge
      rw [not_lt] at hge
      exact z_no_interior_max_loc hN hUo hlam hε le_rfl ht₁.2 hco hck hu hsub hY
        (lt_of_lt_of_le hz' hge) fun Z hZ => (hmax' Z hZ).trans hge
    · have := hside x' hX'K.1 hxG t' ⟨hX'K.2.1, hX'K.2.2.trans ht₁.2.le⟩
      linarith

end ReactionDiffusionLib.LamLou.Internal.Ch01Huska

end
