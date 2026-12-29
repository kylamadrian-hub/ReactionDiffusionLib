/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.Hopf
public import ReactionDiffusionLib.LamLou.Internal.Ch01KS.ExpTransform
public import ReactionDiffusionLib.LamLou.Internal.Ch01KS.KSUnit
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySubsolution

/-!
# Weak maximum principle for the oblique problem, strong solutions (internal)

For `N ≥ 1`, `Ω` a smooth bounded domain, a strong solution `u ∈ C(Ω̄ × [0, T])` of
`u_t − aⁱʲ D_{ij} u − bⁱ D_i u − c u = 0` (bounded measurable coefficients, `c ≤ k`) with
`u ∈ C^{1,0}(Ω̄ × (0, T])`, `p · D u + p⁰ u ≤ 0` on `∂Ω × (0, T]`, `p · n > 0`, `p⁰ ≥ 0`, and
`u(·, 0) ≤ M` with `M ≥ 0` satisfies `u ≤ e^{k t} M` (`wmp_upper`).

Proof (as for Lam–Lou, Theorem 1.1.9, with the ABP estimate replacing pointwise second
derivatives): `z = e^{−k t} u − M − ε e^{t}` satisfies `z_t − aⁱʲ D_{ij} z − bⁱ D_i z ≤ −ε`
where `z > 0`. A positive maximum of `z` on `Ω̄ × [0, t₁]` cannot be attained in `Ω × (0, t₁]`
(`no_backward_max`), hence it is attained on `∂Ω` with `z` strictly smaller inside; the boundary
point lemma (`hopf_barrier_le`, `fderiv_neg_of_barrier`) then gives `D u · p > 0` there, against
the boundary inequality.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.wmp_upper`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Huska

open MeasureTheory Set Filter TauCeti TauCeti.PDE Metric ReactionDiffusionLib.ParabolicEmbedding
open ReactionDiffusionLib.LamLou.Internal.Ch01KS
open scoped ENNReal Topology RealInnerProductSpace

/-- Bounded measurable uniformly elliptic coefficients on `Ω × (0, T)`. -/
structure CoeffBd {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (T lam Λ : ℝ)
    (a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
    (c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) : Prop where
  hell : ∀ X ∈ Ω ×ˢ Ioo 0 T, ∀ ξ : EuclideanSpace ℝ (Fin N),
    lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a X i j * ξ i * ξ j
  hbd : ∀ X ∈ Ω ×ˢ Ioo 0 T, (∀ i j, |a X i j| ≤ Λ) ∧ ‖b X‖ ≤ Λ ∧ |c X| ≤ Λ
  ham : ∀ i j, AEStronglyMeasurable (fun X => a X i j) (volume.restrict (Ω ×ˢ Ioo 0 T))
  hbm : ∀ i, AEStronglyMeasurable (fun X => b X i) (volume.restrict (Ω ×ˢ Ioo 0 T))
  hcm : AEStronglyMeasurable c (volume.restrict (Ω ×ˢ Ioo 0 T))

/-- `A + B e^{t}` is in `W^{2,1}_p(Q)` for bounded open `Q`, with `∂_t = B e^t`, `D = 0`. -/
theorem isW21pSobolev_time_exp {n : ℕ} {p : ℝ} {Q : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hQ : IsOpen Q) (hQb : Bornology.IsBounded Q) (A B : ℝ) :
    IsW21pSobolev p Q (fun X => ((A + B * Real.exp X.2 : ℝ) : ℂ))
      (fun X => ((B * Real.exp X.2 : ℝ) : ℂ)) (fun _ _ => ((0 : ℝ) : ℂ))
      (fun _ _ _ => ((0 : ℝ) : ℂ)) := by
  refine isW21pSobolev_of_classical (Fx := fun _ _ => 0) (Fxx := fun _ _ _ => 0) hQ
    hQb.isCompact_closure subset_closure (by fun_prop) (by fun_prop)
    (fun _ => continuousOn_const) (fun _ _ => continuousOn_const) (fun X _ => ?_)
    (fun X _ i => ?_) (fun X _ i l => ?_)
  · unfold HasLineDerivAt
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one]
    have h := ((((hasDerivAt_id (0 : ℝ)).const_add X.2).exp).const_mul B).const_add A
    simpa using h
  · unfold HasLineDerivAt
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, add_zero]
    exact hasDerivAt_const _ _
  · unfold HasLineDerivAt
    exact hasDerivAt_const _ _

/-- The fields of `z = e^{−k t} u − M − ε e^t` on `Q₀ ⋐ Ω × (0, T)`, with
`z_t − aⁱʲ D_{ij} z − bⁱ D_i z = (c − k) e^{−k t} u − ε e^t` a.e. -/
theorem z_fields {N : ℕ} {Q₀ : Set (EuclideanSpace ℝ (Fin N) × ℝ)} {T : ℝ}
    (hQ₀ : IsOpen Q₀) (hQ₀b : Bornology.IsBounded Q₀) (hQ₀T : Q₀ ⊆ univ ×ˢ Icc 0 T)
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hsol : LamLou.IsParabolicStrongSolution ((N : ℝ) + 1) Q₀ a b c (fun _ => 0) u)
    (k M ε : ℝ) :
    ∃ (zt : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (zx : Fin N → EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
      (zxx : Fin N → Fin N → EuclideanSpace ℝ (Fin N) × ℝ → ℝ),
      IsW21pSobolev ((N : ℝ) + 1) Q₀
        (fun X => ((Real.exp (-k * X.2) * u X + (-M + -ε * Real.exp X.2) : ℝ) : ℂ))
        (fun X => (zt X : ℂ)) (fun i X => (zx i X : ℂ)) (fun i j X => (zxx i j X : ℂ)) ∧
      ∀ᵐ X ∂(volume.restrict Q₀),
        zt X - ∑ i, ∑ l, a X i l * zxx i l X - ∑ i, b X i * zx i X =
          (c X - k) * (Real.exp (-k * X.2) * u X) - ε * Real.exp X.2 := by
  obtain ⟨wt, wx, wxx, hW, heq⟩ := Ch01KS.IsParabolicStrongSolution.exp_mul hQ₀T k hsol
  have hG := isW21pSobolev_time_exp (p := (N : ℝ) + 1) hQ₀ hQ₀b (-M) (-ε)
  refine ⟨_, _, _, isW21pSobolev_add hW hG, ?_⟩
  filter_upwards [heq] with X hX
  simp only [add_zero, mul_zero] at hX ⊢
  linarith

/-- Fields of `C − z` from those of `z`. -/
theorem isW21pSobolev_const_sub {n : ℕ} {p : ℝ} {Q : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hQ : IsOpen Q) (hQb : Bornology.IsBounded Q) (C : ℝ) {z zt : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {zx : Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {zxx : Fin n → Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hW : IsW21pSobolev p Q (fun X => (z X : ℂ)) (fun X => (zt X : ℂ))
      (fun i X => (zx i X : ℂ)) (fun i j X => (zxx i j X : ℂ))) :
    IsW21pSobolev p Q (fun X => ((-1 * z X + (C + 0 * Real.exp X.2) : ℝ) : ℂ))
      (fun X => ((-1 * zt X + 0 * Real.exp X.2 : ℝ) : ℂ))
      (fun i X => ((-1 * zx i X + 0 : ℝ) : ℂ)) (fun i j X => ((-1 * zxx i j X + 0 : ℝ) : ℂ)) :=
  isW21pSobolev_add (isW21pSobolev_const_mul (-1) hW) (isW21pSobolev_time_exp hQ hQb C 0)

/-- A small open cylinder around an interior point, compactly inside `Ω × (0, T)`. -/
theorem exists_cyl {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) {T : ℝ}
    {Y : EuclideanSpace ℝ (Fin N) × ℝ} (hY : Y ∈ Ω ×ˢ Ioo 0 T) :
    ∃ r > 0, closedBall Y.1 r ×ˢ Icc (Y.2 - r) (Y.2 + r) ⊆ Ω ×ˢ Ioo 0 T := by
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.mp hΩ _ hY.1
  refine ⟨min (ε / 2) (min (Y.2 / 2) ((T - Y.2) / 2)), lt_min (by positivity)
    (lt_min (by linarith [hY.2.1]) (by linarith [hY.2.2])), ?_⟩
  rintro ⟨x, t⟩ ⟨hx, ht⟩
  have h1 := min_le_left (ε / 2) (min (Y.2 / 2) ((T - Y.2) / 2))
  have h2 := (min_le_right (ε / 2) (min (Y.2 / 2) ((T - Y.2) / 2))).trans (min_le_left _ _)
  have h3 := (min_le_right (ε / 2) (min (Y.2 / 2) ((T - Y.2) / 2))).trans (min_le_right _ _)
  refine ⟨hεΩ (mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (by linarith))), ?_, ?_⟩
  · have := ht.1; linarith [hY.2.1]
  · have := ht.2; linarith [hY.2.2]

/-- **No positive interior maximum of `z`.** -/
theorem z_no_interior_max {N : ℕ} (hN : 0 < N) {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsOpen Ω) {T lam Λ k M ε t₁ : ℝ} (hlam : 0 < lam) (hε : 0 < ε) (hM : 0 ≤ M)
    (ht₁ : t₁ < T)
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hco : CoeffBd Ω T lam Λ a b c)
    (hck : ∀ X ∈ Ω ×ˢ Ioo 0 T, c X ≤ k) (hu : ContinuousOn u (closure Ω ×ˢ Icc 0 T))
    (hsol : ∀ Q' : Set (EuclideanSpace ℝ (Fin N) × ℝ), IsOpen Q' → IsCompact (closure Q') →
      closure Q' ⊆ Ω ×ˢ Ioo 0 T →
      LamLou.IsParabolicStrongSolution ((N : ℝ) + 1) Q' a b c (fun _ => 0) u)
    {Y : EuclideanSpace ℝ (Fin N) × ℝ} (hY : Y ∈ Ω ×ˢ Ioc 0 t₁)
    (hYpos : 0 < Real.exp (-k * Y.2) * u Y + (-M + -ε * Real.exp Y.2))
    (hmax : ∀ Z ∈ closure Ω ×ˢ Icc 0 t₁,
      Real.exp (-k * Z.2) * u Z + (-M + -ε * Real.exp Z.2) ≤
        Real.exp (-k * Y.2) * u Y + (-M + -ε * Real.exp Y.2)) : False := by
  set z : EuclideanSpace ℝ (Fin N) × ℝ → ℝ :=
    fun X => Real.exp (-k * X.2) * u X + (-M + -ε * Real.exp X.2) with hz
  have hYT : Y ∈ Ω ×ˢ Ioo 0 T := ⟨hY.1, hY.2.1, hY.2.2.trans_lt ht₁⟩
  obtain ⟨r, hr, hcyl⟩ := exists_cyl hΩ hYT
  set Q₀ : Set (EuclideanSpace ℝ (Fin N) × ℝ) := ball Y.1 r ×ˢ Ioo (Y.2 - r) (Y.2 + r) with hQ₀
  have hQ₀o : IsOpen Q₀ := isOpen_ball.prod isOpen_Ioo
  have hQ₀cl : closure Q₀ ⊆ Ω ×ˢ Ioo 0 T := by
    rw [hQ₀, closure_prod_eq, closure_ball _ hr.ne', closure_Ioo (by linarith)]
    exact hcyl
  have hQ₀c : IsCompact (closure Q₀) := by
    rw [hQ₀, closure_prod_eq, closure_ball _ hr.ne', closure_Ioo (by linarith)]
    exact (isCompact_closedBall _ _).prod isCompact_Icc
  have hQ₀Ω : Q₀ ⊆ Ω ×ˢ Ioo 0 T := subset_closure.trans hQ₀cl
  have hQ₀T : Q₀ ⊆ univ ×ˢ Icc 0 T := fun X hX =>
    ⟨mem_univ _, (hQ₀Ω hX).2.1.le, (hQ₀Ω hX).2.2.le⟩
  have hzc : ContinuousOn z Q₀ := by
    have h1 : ContinuousOn u Q₀ := hu.mono fun X hX =>
      ⟨subset_closure (hQ₀Ω hX).1, (hQ₀Ω hX).2.1.le, (hQ₀Ω hX).2.2.le⟩
    exact ((by fun_prop : Continuous fun X : EuclideanSpace ℝ (Fin N) × ℝ =>
      Real.exp (-k * X.2)).continuousOn.mul h1).add (by fun_prop)
  set Q := Q₀ ∩ z ⁻¹' Ioi 0 with hQ
  have hQo : IsOpen Q := hzc.isOpen_inter_preimage hQ₀o isOpen_Ioi
  have hQQ₀ : Q ⊆ Q₀ := inter_subset_left
  have hYQ : Y ∈ Q := ⟨⟨mem_ball_self hr, by linarith, by linarith⟩, hYpos⟩
  obtain ⟨zt, zx, zxx, hW, heq⟩ := z_fields hQ₀o (hQ₀c.isBounded.subset subset_closure) hQ₀T
    (hsol Q₀ hQ₀o hQ₀c hQ₀cl) k M ε
  have hrs : volume.restrict Q ≤ volume.restrict (Ω ×ˢ Ioo 0 T) :=
    Measure.restrict_mono (hQQ₀.trans hQ₀Ω) le_rfl
  refine no_backward_max hN hlam (le_max_right Λ 0) hε hQo (Λ := max Λ 0)
    (fun X hX => hco.hell X (hQ₀Ω (hQQ₀ hX)))
    (fun X hX => ⟨fun i j => ((hco.hbd X (hQ₀Ω (hQQ₀ hX))).1 i j).trans (le_max_left _ _),
      (hco.hbd X (hQ₀Ω (hQQ₀ hX))).2.1.trans (le_max_left _ _)⟩)
    (fun i j => (hco.ham i j).mono_measure hrs) (fun i => (hco.hbm i).mono_measure hrs)
    (isW21pSobolev_mono hQQ₀ hW) ?_ (hzc.mono hQQ₀) hYQ ?_
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset hQQ₀ heq,
      ae_restrict_mem hQo.measurableSet] with X hX hXQ
    rw [hX]
    have hXΩ := hQ₀Ω (hQQ₀ hXQ)
    have hck' := hck X hXΩ
    have hzpos : 0 < z X := hXQ.2
    have hw : 0 ≤ Real.exp (-k * X.2) * u X := by
      have : 0 ≤ ε * Real.exp X.2 := by positivity
      simp only [hz] at hzpos; linarith
    have h1 : (c X - k) * (Real.exp (-k * X.2) * u X) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hw
    have h2 : ε ≤ ε * Real.exp X.2 := le_mul_of_one_le_right hε.le
      (Real.one_le_exp hXΩ.2.1.le)
    linarith
  · intro Z hZ hZt
    have hZΩ := hQ₀Ω (hQQ₀ hZ)
    exact hmax Z ⟨subset_closure hZΩ.1, hZΩ.2.1.le, hZt.trans hY.2.2⟩

end ReactionDiffusionLib.LamLou.Internal.Ch01Huska
