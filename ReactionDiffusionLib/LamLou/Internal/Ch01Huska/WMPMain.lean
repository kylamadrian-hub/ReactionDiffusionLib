/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.WMP
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySupersolution

/-!
# Weak maximum principle for the oblique problem: boundary step and main statement (internal)

* `z_no_boundary_max`: a positive maximum of `z = e^{−k t} u − M − ε e^t` on `Ω̄ × [0, t₁]`,
  strictly larger than all interior values, is not attained on `∂Ω × (0, t₁]` (boundary point
  lemma against `p · D u + p⁰ u ≤ 0`).
* `wmp_upper`: `u ≤ e^{k t} M` on `Ω̄ × [0, T]` (Húska 2006, Lemma 3.1, one-sided form).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.wmp_upper`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Huska

open MeasureTheory Set Filter TauCeti TauCeti.PDE Metric ReactionDiffusionLib.ParabolicEmbedding
open ReactionDiffusionLib.LamLou.Internal.Ch01KS
open scoped ENNReal Topology RealInnerProductSpace

/-- `z` is continuous on `Ω̄ × [0, T]`. -/
theorem continuousOn_z {N : ℕ} {S : Set (EuclideanSpace ℝ (Fin N) × ℝ)}
    {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hu : ContinuousOn u S) (k M ε : ℝ) :
    ContinuousOn (fun X => Real.exp (-k * X.2) * u X + (-M + -ε * Real.exp X.2)) S :=
  ((by fun_prop : Continuous fun X : EuclideanSpace ℝ (Fin N) × ℝ =>
    Real.exp (-k * X.2)).continuousOn.mul hu).add (by fun_prop)

/-- **No positive boundary maximum of `z`** when interior values are strictly smaller. -/
theorem z_no_boundary_max {N : ℕ} (hN : 0 < N) {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain Ω) {T lam Λ k M ε t₁ : ℝ} (hlam : 0 < lam) (hε : 0 < ε)
    (hM : 0 ≤ M) (ht₁ : t₁ < T)
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c p0 u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hco : CoeffBd Ω T lam Λ a b c)
    (hck : ∀ X ∈ Ω ×ˢ Ioo 0 T, c X ≤ k) (hu : ContinuousOn u (closure Ω ×ˢ Icc 0 T))
    (hsol : ∀ Q' : Set (EuclideanSpace ℝ (Fin N) × ℝ), IsOpen Q' → IsCompact (closure Q') →
      closure Q' ⊆ Ω ×ˢ Ioo 0 T →
      LamLou.IsParabolicStrongSolution ((N : ℝ) + 1) Q' a b c (fun _ => 0) u)
    (hB : LamLou.IsParabolicClassicalBoundarySubsolution Ω (Ioc 0 T) (Ioc 0 T) p p0
      (fun _ => 0) u)
    (hobl : ∀ X ∈ frontier Ω ×ˢ Ioc 0 T,
      0 < inner ℝ (p X) (-inwardUnitNormal Ω X.1) ∧ 0 ≤ p0 X)
    {X' : EuclideanSpace ℝ (Fin N) × ℝ} (hX'f : X'.1 ∈ frontier Ω) (hX't : X'.2 ∈ Ioc 0 t₁)
    (hzpos : 0 < Real.exp (-k * X'.2) * u X' + (-M + -ε * Real.exp X'.2))
    (hmax : ∀ Z ∈ closure Ω ×ˢ Icc 0 t₁,
      Real.exp (-k * Z.2) * u Z + (-M + -ε * Real.exp Z.2) ≤
        Real.exp (-k * X'.2) * u X' + (-M + -ε * Real.exp X'.2))
    (hint : ∀ Y ∈ Ω ×ˢ Ioc 0 t₁,
      Real.exp (-k * Y.2) * u Y + (-M + -ε * Real.exp Y.2) <
        Real.exp (-k * X'.2) * u X' + (-M + -ε * Real.exp X'.2)) : False := by
  obtain ⟨x', t'⟩ := X'
  simp only at hX'f hX't hzpos hmax hint
  set z : EuclideanSpace ℝ (Fin N) × ℝ → ℝ :=
    fun X => Real.exp (-k * X.2) * u X + (-M + -ε * Real.exp X.2) with hz
  set zs := z (x', t') with hzs
  set Λ' := max Λ 0 with hΛ'
  have hΛ'0 : 0 ≤ Λ' := le_max_right _ _
  set ν := inwardUnitNormal Ω x' with hν
  have ht'0 : 0 < t' := hX't.1
  obtain ⟨R, hR, hRle, hballΩ, hνn⟩ :=
    Ch01Hopf.exists_small_ball_at_frontier hΩ hX'f (r := √t' / 2) (by positivity)
  have hRt : R ^ 2 < t' := by
    have h1 : R ^ 2 ≤ (√t' / 2) ^ 2 := pow_le_pow_left₀ hR.le hRle 2
    rw [div_pow, Real.sq_sqrt ht'0.le] at h1
    linarith
  set y := x' + R • ν with hy
  have hxy : x' - y = -(R • ν) := by rw [hy]; abel
  have hxyn : ‖x' - y‖ = R := by
    rw [hxy, norm_neg, norm_smul, hνn, Real.norm_eq_abs, abs_of_pos hR, mul_one]
  have hcbΩ : closedBall y R ⊆ closure Ω := by
    rw [← closure_ball y hR.ne']; exact closure_mono hballΩ
  have hcylK : closedBall y R ×ˢ Icc (t' - R ^ 2) t' ⊆ closure Ω ×ˢ Icc 0 t₁ :=
    prod_mono hcbΩ (Icc_subset_Icc (by linarith) hX't.2)
  have hKT : closure Ω ×ˢ Icc 0 t₁ ⊆ closure Ω ×ˢ Icc 0 T :=
    prod_mono le_rfl (Icc_subset_Icc le_rfl ht₁.le)
  have hzc := continuousOn_z hu k M ε
  set v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ :=
    fun X => -1 * z X + (zs + 0 * Real.exp X.2) with hv
  have hvz : ∀ X, v X = zs - z X := fun X => by simp only [hv]; ring
  have hsubT : Ω ×ˢ Ioo 0 t' ⊆ Ω ×ˢ Ioo 0 T :=
    prod_mono le_rfl (Ioo_subset_Ioo le_rfl (hX't.2.trans_lt ht₁).le)
  have hrs : volume.restrict (Ω ×ˢ Ioo 0 t') ≤ volume.restrict (Ω ×ˢ Ioo 0 T) :=
    Measure.restrict_mono hsubT le_rfl
  have hvc : ContinuousOn v (closedBall y R ×ˢ Icc (t' - R ^ 2) t') := by
    have h1 : ContinuousOn z (closedBall y R ×ˢ Icc (t' - R ^ 2) t') := hzc.mono (hcylK.trans hKT)
    exact (continuousOn_const.mul h1).add (continuousOn_const.add (continuousOn_const.mul
      (Real.continuous_exp.comp continuous_snd).continuousOn))
  have hvnn : ∀ X ∈ closedBall y R ×ˢ Icc (t' - R ^ 2) t', 0 ≤ v X := fun X hX => by
    rw [hvz]; have := hmax X (hcylK hX); simp only [hz, hzs]; linarith
  have hvpos : ∀ X ∈ ball y R ×ˢ Ioc (t' - R ^ 2) t', 0 < v X := fun X hX => by
    rw [hvz]
    have := hint X ⟨hballΩ hX.1, by linarith [hX.2.1], hX.2.2.trans hX't.2⟩
    simp only [hz, hzs]; linarith
  have hsup : ∀ Q' : Set (EuclideanSpace ℝ (Fin N) × ℝ), IsOpen Q' → IsCompact (closure Q') →
      closure Q' ⊆ Ω ×ˢ Ioo 0 t' →
      ∃ (vt : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (vx : Fin N → EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
        (vxx : Fin N → Fin N → EuclideanSpace ℝ (Fin N) × ℝ → ℝ),
        IsW21pSobolev ((N : ℝ) + 1) Q' (fun X => (v X : ℂ)) (fun X => (vt X : ℂ))
          (fun i X => (vx i X : ℂ)) (fun i j X => (vxx i j X : ℂ)) ∧
        ∀ᵐ X ∂(volume.restrict Q'),
          0 ≤ vt X - ∑ i, ∑ l, a X i l * vxx i l X - ∑ i, b X i * vx i X +
            (Λ' + |k|) * v X := by
    intro Q' hQ'o hQ'c hQ'sub
    have hQ'b : Bornology.IsBounded Q' := hQ'c.isBounded.subset subset_closure
    have hQ'Ω : Q' ⊆ Ω ×ˢ Ioo 0 t' := subset_closure.trans hQ'sub
    obtain ⟨zt, zx, zxx, hW, heq⟩ := z_fields hQ'o hQ'b
      (fun X hX => ⟨mem_univ _, (hsubT (hQ'Ω hX)).2.1.le, (hsubT (hQ'Ω hX)).2.2.le⟩)
      (hsol Q' hQ'o hQ'c (hQ'sub.trans hsubT)) k M ε
    refine ⟨_, _, _, isW21pSobolev_const_sub hQ'o hQ'b zs hW, ?_⟩
    filter_upwards [heq, ae_restrict_mem hQ'o.measurableSet] with X hX hXQ
    have hXΩ := hQ'Ω hXQ
    have hck' := hck X (hsubT hXΩ)
    have hcb := (hco.hbd X (hsubT hXΩ)).2.2
    have hvX : 0 ≤ v X := by
      rw [hvz]
      have := hmax X ⟨subset_closure hXΩ.1, hXΩ.2.1.le, hXΩ.2.2.le.trans hX't.2⟩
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
    rw [hsplit, hX]
    have hvexp : v X = zs - (Real.exp (-k * X.2) * u X + (-M + -ε * Real.exp X.2)) :=
      hvz X
    nlinarith
  obtain ⟨ε', α, hε', hα, hbar⟩ := hopf_barrier_le hN hlam hΛ'0 (K := Λ' + |k|)
    (by positivity) hR hballΩ hRt (a := a) (b := b)
    (fun X hX => hco.hell X (hsubT hX))
    (fun X hX => ⟨fun i j => ((hco.hbd X (hsubT hX)).1 i j).trans (le_max_left _ _),
      (hco.hbd X (hsubT hX)).2.1.trans (le_max_left _ _)⟩)
    (fun i j => (hco.ham i j).mono_measure hrs) (fun i => (hco.hbm i).mono_measure hrs)
    hvc hvnn hvpos hsup
  -- the derivative of `u` along `p` at the boundary point
  obtain ⟨_, Du, hDc, hDd, hBi⟩ := hB
  have ht'T : t' ∈ Ioc 0 T := ⟨ht'0, hX't.2.trans ht₁.le⟩
  have hobl' := hobl (x', t') ⟨hX'f, ht'T⟩
  have hp : 0 < ⟪p (x', t'), x' - y⟫ := by
    rw [hxy, inner_neg_right, inner_smul_right]
    have := hobl'.1
    rw [inner_neg_right] at this
    nlinarith
  have hek : 0 < Real.exp (k * t') := Real.exp_pos _
  have hlt := fderiv_neg_of_barrier (Ω := Ω) (I := Ioc 0 T) (f := fun X => -u X)
    (Df := fun X => -Du X) (x₁ := x') (y := y) (p := p (x', t')) (s := t')
    (ε := Real.exp (k * t') * ε') (α := α) hR (by positivity) hα hxyn hp hballΩ ht'T
    ((hDc _ ⟨frontier_subset_closure hX'f, ht'T⟩).neg)
    ((hu _ ⟨frontier_subset_closure hX'f, ht'T.1.le, ht'T.2⟩).mono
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
  have hBX := hBi (x', t') ⟨hX'f, ht'T⟩
  change -(Du (x', t') (p (x', t'))) < 0 at hlt
  have hupos : 0 < u (x', t') := by
    have h1 : 0 < Real.exp (-k * t') * u (x', t') := by
      have : 0 < ε * Real.exp t' := by positivity
      linarith
    exact pos_of_mul_pos_right h1 (Real.exp_pos _).le
  have := mul_nonneg hobl'.2 hupos.le
  linarith

/-- A continuous function positive at the right end `T` of `[0, T]` is positive somewhere
in `(0, T)`. -/
theorem exists_pos_before {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hf : ContinuousWithinAt f (Icc 0 T) T) (hpos : 0 < f T) :
    ∃ t ∈ Ioo 0 T, 0 < f t := by
  obtain ⟨δ, hδ, hδf⟩ := Metric.mem_nhdsWithin_iff.1 (hf.eventually (lt_mem_nhds hpos))
  set t := max (T / 2) (T - δ / 2) with htdef
  have h1 : T / 2 ≤ t := le_max_left _ _
  have h2 : T - δ / 2 ≤ t := le_max_right _ _
  have h3 : t < T := max_lt (by linarith) (by linarith)
  refine ⟨t, ⟨by linarith, h3⟩, hδf ⟨?_, ⟨by linarith, h3.le⟩⟩⟩
  rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith

/-- **Weak maximum principle for the oblique problem** (strong solutions, `N ≥ 1`): if
`u(·, 0) ≤ M` with `M ≥ 0`, `c ≤ k`, `p · D u + p⁰ u ≤ 0` on `∂Ω × (0, T]` with `p · n > 0`
and `p⁰ ≥ 0`, then `u ≤ e^{k t} M` on `Ω̄ × [0, T]`. -/
theorem wmp_upper {N : ℕ} (hN : 0 < N) {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain Ω) {T lam Λ k M : ℝ} (hlam : 0 < lam)
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c p0 u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hco : CoeffBd Ω T lam Λ a b c)
    (hck : ∀ X ∈ Ω ×ˢ Ioo 0 T, c X ≤ k) (hu : ContinuousOn u (closure Ω ×ˢ Icc 0 T))
    (hsol : ∀ Q' : Set (EuclideanSpace ℝ (Fin N) × ℝ), IsOpen Q' → IsCompact (closure Q') →
      closure Q' ⊆ Ω ×ˢ Ioo 0 T →
      LamLou.IsParabolicStrongSolution ((N : ℝ) + 1) Q' a b c (fun _ => 0) u)
    (hB : LamLou.IsParabolicClassicalBoundarySubsolution Ω (Ioc 0 T) (Ioc 0 T) p p0
      (fun _ => 0) u)
    (hobl : ∀ X ∈ frontier Ω ×ˢ Ioc 0 T,
      0 < inner ℝ (p X) (-inwardUnitNormal Ω X.1) ∧ 0 ≤ p0 X)
    (hM : 0 ≤ M) (h0 : ∀ x ∈ Ω, u (x, 0) ≤ M) :
    ∀ x ∈ closure Ω, ∀ t ∈ Icc 0 T, u (x, t) ≤ Real.exp (k * t) * M := by
  intro x hx t ht
  by_contra hlt
  rw [not_le] at hlt
  have hT0 : 0 ≤ T := ht.1.trans ht.2
  have hcl0 : ∀ x ∈ closure Ω, u (x, 0) ≤ M := by
    intro x' hx'
    have hc : ContinuousWithinAt (fun y => u (y, 0)) Ω x' :=
      ((hu _ ⟨hx', le_rfl, hT0⟩).comp (Continuous.prodMk_left (0 : ℝ) |>.continuousWithinAt)
        fun y hy => ⟨subset_closure hy, le_rfl, hT0⟩)
    exact ContinuousWithinAt.closure_le hx' hc continuousWithinAt_const h0
  have ht0 : 0 < t := by
    rcases ht.1.lt_or_eq with h | h
    · exact h
    · subst h; have := hcl0 x hx; simp at hlt; linarith
  -- a time `t₁ < T` with the same strict inequality
  obtain ⟨t₁, ht₁, hlt₁⟩ : ∃ t₁ ∈ Ioo 0 T, Real.exp (k * t₁) * M < u (x, t₁) := by
    rcases ht.2.lt_or_eq with h | h
    · exact ⟨t, ⟨ht0, h⟩, hlt⟩
    · subst h
      have hf : ContinuousWithinAt (fun s => u (x, s) - Real.exp (k * s) * M) (Icc 0 t) t := by
        refine ContinuousWithinAt.sub ?_ (by fun_prop)
        exact (hu _ ⟨hx, ht⟩).comp (Continuous.prodMk_right x).continuousWithinAt
          fun s hs => ⟨hx, hs⟩
      obtain ⟨t₁, h1, h2⟩ := exists_pos_before ht0 hf (by linarith)
      exact ⟨t₁, h1, by linarith⟩
  set w₁ := Real.exp (-k * t₁) * u (x, t₁) with hw₁
  have hw₁M : M < w₁ := by
    have e1 : Real.exp (-k * t₁) * Real.exp (k * t₁) = 1 := by rw [← Real.exp_add]; simp
    have := mul_lt_mul_of_pos_left hlt₁ (Real.exp_pos (-k * t₁))
    rw [← mul_assoc, e1, one_mul] at this; exact this
  set ε := (w₁ - M) / (2 * Real.exp t₁) with hεdef
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  set z : EuclideanSpace ℝ (Fin N) × ℝ → ℝ :=
    fun X => Real.exp (-k * X.2) * u X + (-M + -ε * Real.exp X.2) with hz
  have hzX₁ : 0 < z (x, t₁) := by
    have : ε * Real.exp t₁ = (w₁ - M) / 2 := by rw [hεdef]; field_simp
    simp only [hz]; rw [← hw₁]; linarith
  set K' := closure Ω ×ˢ Icc 0 t₁ with hK'
  have hK'c : IsCompact K' := hΩ.isCompact_closure.prod isCompact_Icc
  have hK'T : K' ⊆ closure Ω ×ˢ Icc 0 T := prod_mono le_rfl (Icc_subset_Icc le_rfl ht₁.2.le)
  have hzc : ContinuousOn z K' := continuousOn_z (hu.mono hK'T) k M ε
  have hX₁K : (x, t₁) ∈ K' := ⟨hx, ht₁.1.le, le_rfl⟩
  obtain ⟨⟨x', t'⟩, hX'K, hmax⟩ := hK'c.exists_isMaxOn ⟨(x, t₁), hX₁K⟩ hzc
  have hmax' : ∀ Z ∈ K', z Z ≤ z (x', t') := fun Z hZ => hmax hZ
  have hz' : 0 < z (x', t') := lt_of_lt_of_le hzX₁ (hmax' _ hX₁K)
  have ht' : 0 < t' := by
    rcases hX'K.2.1.lt_or_eq with h | h
    · exact h
    · exfalso
      subst h
      have h0' := hcl0 x' hX'K.1
      have : z (x', 0) = u (x', 0) - M - ε := by simp only [hz]; simp; ring
      linarith
  by_cases hxΩ : x' ∈ Ω
  · exact z_no_interior_max hN hΩ.isOpen hlam hε hM ht₁.2 hco hck hu hsol
      ⟨hxΩ, ht', hX'K.2.2⟩ hz' hmax'
  · have hxf : x' ∈ frontier Ω := by
      rw [frontier, hΩ.isOpen.interior_eq]; exact ⟨hX'K.1, hxΩ⟩
    refine z_no_boundary_max hN hΩ hlam hε hM ht₁.2 hco hck hu hsol hB hobl (X' := (x', t'))
      hxf ⟨ht', hX'K.2.2⟩ hz' hmax' ?_
    intro Y hY
    by_contra hge
    rw [not_lt] at hge
    exact z_no_interior_max hN hΩ.isOpen hlam hε hM ht₁.2 hco hck hu hsol hY
      (lt_of_lt_of_le hz' hge) fun Z hZ => (hmax' Z hZ).trans hge

/-- The negative of a strong solution (with `f = 0`) is a strong solution. -/
theorem strongSol_neg {N : ℕ} {q : ℝ} {Q : Set (EuclideanSpace ℝ (Fin N) × ℝ)}
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (h : LamLou.IsParabolicStrongSolution q Q a b c (fun _ => 0) u) :
    LamLou.IsParabolicStrongSolution q Q a b c (fun _ => 0) (fun X => -u X) := by
  obtain ⟨ut, ux, uxx, hW, heq⟩ := h
  have hW' := isW21pSobolev_const_mul (-1) hW
  refine ⟨fun X => -1 * ut X, fun i X => -1 * ux i X, fun i j X => -1 * uxx i j X, ?_, ?_⟩
  · have e : (fun X => ((-u X : ℝ) : ℂ)) = fun X => ((-1 * u X : ℝ) : ℂ) := by
      funext X; simp
    rw [e]; exact hW'
  · filter_upwards [heq] with X hX
    rw [show -1 * ut X - ∑ i, ∑ j, a X i j * (-1 * uxx i j X) - ∑ i, b X i * (-1 * ux i X) -
        c X * -u X = -(ut X - ∑ i, ∑ j, a X i j * uxx i j X - ∑ i, b X i * ux i X -
          c X * u X) by
      simp only [mul_neg, neg_mul, one_mul, Finset.sum_neg_distrib]; ring, hX,
      neg_zero]

/-- The negative of a boundary supersolution (with `g = 0`) is a boundary subsolution. -/
theorem boundarySub_neg {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {I J : Set ℝ}
    {p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {p0 u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (h : LamLou.IsParabolicClassicalBoundarySupersolution Ω I J p p0 (fun _ => 0) u) :
    LamLou.IsParabolicClassicalBoundarySubsolution Ω I J p p0 (fun _ => 0) (fun X => -u X) := by
  obtain ⟨hc, Du, hDc, hDd, hBi⟩ := h
  refine ⟨hc.neg, fun X => -Du X, hDc.neg, fun X hX => (hDd X hX).neg, fun X hX => ?_⟩
  have := hBi X hX
  change -(Du X (p X)) + p0 X * -u X ≤ 0
  linarith

end ReactionDiffusionLib.LamLou.Internal.Ch01Huska
