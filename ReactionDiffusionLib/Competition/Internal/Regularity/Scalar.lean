/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.Internal.Regularity.Deriv
public import ReactionDiffusionLib.Competition.Internal.Regularity.Time
public import ReactionDiffusionLib.Foundations.ComPrinSuperSub.GenSuperSubDefs

/-!
# Classical regularity of scalar mild solutions

For `st_Mild w Q a b M` (`w_t − w_xx = Q` in Duhamel form on `(a, b)`, `Q` bounded measurable) and
a time step `T > 0`:

* `lv_level1`: on `(a + T, b)`, `w_x = lvDx w` exists and is bounded; `w(t, ·)` is Lipschitz;
* `lv_level2`: if `Q(t, ·)` is Lipschitz on `(a + T, b)`, then on `(a + 2T, b)` `w_x(t, ·)` is
  Lipschitz and `w_x` is jointly continuous;
* `lv_scalar_C21` (**the bootstrap**): if moreover on `(a + 2T, b)` `Q(t, ·)` has a bounded,
  Lipschitz, continuous derivative `Q_x`, and `Q` is continuous on `(a + 4T, b) × ℝ`, then `w` is
  `C^{2,1}` on `(a + 4T, b) × ℝ` (`HasC21`) with `w_t = w_xx + Q`.

The derivatives are the explicit functions `lvDx w`, `lvDx (lvDx w)` and `lvDx (lvDx w) + Q`,
which do not depend on `a`, `b`, `T`.
-/

public section

open ReactionDiffusionLib.Cauchy ReactionDiffusionLib.Comparison

namespace ReactionDiffusionLib.Competition.Internal.Regularity

open Set Filter Topology MeasureTheory ReactionDiffusionLib.Competition.Internal.Cauchy

/-- `F(t, ·)` is Lipschitz, uniformly for `t ∈ I`. -/
@[expose] def SlabLip (F : ℝ × ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∃ L, 0 ≤ L ∧ ∀ t ∈ I, ∀ x y, |F (t, x) - F (t, y)| ≤ L * |x - y|

/-- `F` is bounded on `I × ℝ`. -/
@[expose] def SlabBdd (F : ℝ × ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∃ K, 0 ≤ K ∧ ∀ t ∈ I, ∀ x, |F (t, x)| ≤ K

/-- The space derivative `∂ₓ w(t, x)`. -/
@[expose] noncomputable def lvDx (w : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun y => w (p.1, y)) p.2

theorem SlabLip.mono {F : ℝ × ℝ → ℝ} {I J : Set ℝ} (h : SlabLip F I) (hJ : J ⊆ I) :
    SlabLip F J := by
  obtain ⟨L, hL, h⟩ := h; exact ⟨L, hL, fun t ht => h t (hJ ht)⟩

theorem SlabBdd.mono {F : ℝ × ℝ → ℝ} {I J : Set ℝ} (h : SlabBdd F I) (hJ : J ⊆ I) :
    SlabBdd F J := by
  obtain ⟨L, hL, h⟩ := h; exact ⟨L, hL, fun t ht => h t (hJ ht)⟩

theorem lv_mild_nonneg {w Q : ℝ × ℝ → ℝ} {a b M : ℝ} (hw : IsWholeLineMild w Q a b M) : 0 ≤ M :=
  (abs_nonneg _).trans (hw.src_bound 0)

/-- **Level 1**: `w_x` exists and is bounded on `(a + T, b)`, and `w(t, ·)` is Lipschitz. -/
theorem lv_level1 {w Q : ℝ × ℝ → ℝ} {a b M T : ℝ} (hw : IsWholeLineMild w Q a b M) (hT : 0 < T) :
    (∀ t ∈ Ioo (a + T) b, ∀ x, HasDerivAt (fun y => w (t, y)) (lvDx w (t, x)) x) ∧
      SlabBdd (lvDx w) (Ioo (a + T) b) ∧ SlabLip w (Ioo (a + T) b) := by
  have hd : ∀ t ∈ Ioo (a + T) b, ∀ x, HasDerivAt (fun y => w (t, y)) (lvDx w (t, x)) x ∧
      |lvDx w (t, x)| ≤ lvC M T := fun t ht x =>
    wholeLineMild_hasDerivAt_space hw hT (by linarith [ht.1]) ht.2 x
  have hC := lvC_nonneg (T := T) (lv_mild_nonneg hw)
  exact ⟨fun t ht x => (hd t ht x).1, ⟨_, hC, fun t ht x => (hd t ht x).2⟩,
    ⟨_, hC, fun t ht => lip_of_hasDerivAt (fun x => (hd t ht x).1) fun x => (hd t ht x).2⟩⟩

/-- **Level 2**: `w_x(t, ·)` is Lipschitz and `w_x` is continuous on `(a + 2T, b)`. -/
theorem lv_level2 {w Q : ℝ × ℝ → ℝ} {a b M T : ℝ} (hw : IsWholeLineMild w Q a b M) (hT : 0 < T)
    (hQL : SlabLip Q (Ioo (a + T) b)) :
    SlabLip (lvDx w) (Ioo (a + 2 * T) b) ∧
      ContinuousOn (lvDx w) (Ioo (a + 2 * T) b ×ˢ univ) := by
  obtain ⟨-, -, L₁, hL₁, hwL⟩ := lv_level1 hw hT
  obtain ⟨B, hB, hQL⟩ := hQL
  have hN : 0 ≤ max L₁ B := le_max_of_le_left hL₁
  have hw' : IsWholeLineMild w Q (a + T) b M := hw.mono (by linarith) le_rfl
  have hlip : ∀ t ∈ Ioo (a + 2 * T) b, ∀ x y,
      |lvDx w (t, x) - lvDx w (t, y)| ≤ lvC (max L₁ B) T * |x - y| := fun t ht x y =>
    lv_dx_lip hw' hN hT
      (fun s hs x y => (hwL s hs x y).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)))
      (fun s hs x y => (hQL s hs x y).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)))
      (by linarith [ht.1]) ht.2 x y
  have hC := lvC_nonneg (T := T) hN
  exact ⟨⟨_, hC, hlip⟩, wholeLineMild_deriv_continuousOn (hw.mono (by linarith) le_rfl) hC
    fun t ht x x' => hlip t ht x' x⟩

/-- **Classical regularity of a scalar mild solution** (the bootstrap). -/
theorem lv_scalar_C21 {w Q Qx : ℝ × ℝ → ℝ} {a b M T : ℝ} (hw : IsWholeLineMild w Q a b M)
    (hT : 0 < T) (hQL : SlabLip Q (Ioo (a + T) b))
    (hQx : ∀ t ∈ Ioo (a + 2 * T) b, ∀ x, HasDerivAt (fun y => Q (t, y)) (Qx (t, x)) x)
    (hQxL : SlabLip Qx (Ioo (a + 2 * T) b)) (hQxB : SlabBdd Qx (Ioo (a + 2 * T) b))
    (hQxc : ContinuousOn Qx (Ioo (a + 2 * T) b ×ˢ univ))
    (hQc : ContinuousOn Q (Ioo (a + 4 * T) b ×ˢ univ)) :
    HasC21 w (fun p => lvDx (lvDx w) p + Q p) (lvDx w) (lvDx (lvDx w))
      (Ioo (a + 4 * T) b ×ˢ univ) := by
  obtain ⟨hwx, ⟨K₁, hK₁, hwxB⟩, -⟩ := lv_level1 hw hT
  obtain ⟨⟨Λ, hΛ, hwxL⟩, hwxc⟩ := lv_level2 hw hT hQL
  obtain ⟨B, hB, hQL'⟩ := hQL
  obtain ⟨B₂, hB₂, hQxL'⟩ := hQxL
  obtain ⟨K₂, hK₂, hQxB'⟩ := hQxB
  set M' := max K₁ K₂ with hM'
  have hM'0 : 0 ≤ M' := le_max_of_le_left hK₁
  have e2 : a + T + T = a + 2 * T := by ring
  have hsub2 : Ioo (a + 2 * T) b ⊆ Ioo (a + T) b := Ioo_subset_Ioo_left (by linarith)
  -- `w_x` is a mild solution with the cut-off source `Q_x`
  have hwxm : IsWholeLineMild (lvDx w) (lvCut (a + 2 * T) b Qx) (a + 2 * T) b M' := by
    have h := lv_dx_mild (Qx := lvCut (a + 2 * T) b Qx)
      (hw.mono (show a ≤ a + T by linarith) le_rfl) (T := T) hT hΛ hB hM'0 (by rw [e2]; exact hwxL)
      (by rw [e2]; exact fun t ht x => (hwxB t (hsub2 ht) x).trans (le_max_left _ _))
      (by rw [e2]; exact fun t ht => hQL' t (hsub2 ht))
      (by rw [e2]; exact fun t ht x => by rw [lvCut_of_mem Qx ht]; exact hQx t ht x)
      (measurable_lvCut_of_continuousOn hQxc)
      (abs_lvCut_le hM'0 fun t ht x => (hQxB' t ht x).trans (le_max_right _ _))
    rw [e2] at h
    exact h
  have hQxL'' : SlabLip (lvCut (a + 2 * T) b Qx) (Ioo (a + 2 * T + T) b) :=
    ⟨B₂, hB₂, fun t ht x y => by
      have ht' : t ∈ Ioo (a + 2 * T) b := ⟨by linarith [ht.1], ht.2⟩
      rw [lvCut_of_mem Qx ht', lvCut_of_mem Qx ht']; exact hQxL' t ht' x y⟩
  obtain ⟨hwxx, ⟨K₃, hK₃, hwxxB⟩, -⟩ := lv_level1 hwxm hT
  obtain ⟨⟨C₂, hC₂, hwxxL⟩, hwxxc⟩ := lv_level2 hwxm hT hQxL''
  have e4 : a + 2 * T + 2 * T = a + 4 * T := by ring
  have e3 : a + 2 * T + T = a + 3 * T := by ring
  rw [e4] at hwxxL hwxxc
  rw [e3] at hwxx hwxxB
  have hsub4 : ∀ {c : ℝ}, c ≤ 4 * T → Ioo (a + 4 * T) b ⊆ Ioo (a + c) b := fun hc =>
    Ioo_subset_Ioo_left (by linarith)
  have hw4 : IsWholeLineMild w Q (a + 4 * T) b M := hw.mono (by linarith) le_rfl
  have htime := fun t (ht : t ∈ Ioo (a + 4 * T) b) x => lv_time_deriv hw4 hB
    (fun s hs => hQL' s (hsub4 (by linarith) hs))
    (fun s hs => hwx s (hsub4 (by linarith) hs)) (fun s hs => hwxx s (hsub4 (by linarith) hs))
    (fun s hs => hwxB s (hsub4 (by linarith) hs)) (fun s hs => hwxxB s (hsub4 (by linarith) hs))
    hC₂ hwxxL hQc hwxxc ht x
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, ?_, ?_, hwxxc⟩
  · exact htime p.1 hp.1 p.2
  · exact hwx p.1 (hsub4 (by linarith) hp.1) p.2
  · exact hwxx p.1 (hsub4 (by linarith) hp.1) p.2
  · exact hwxxc.add hQc
  · exact hwxc.mono (prod_mono (hsub4 (by linarith)) Subset.rfl)

end ReactionDiffusionLib.Competition.Internal.Regularity
