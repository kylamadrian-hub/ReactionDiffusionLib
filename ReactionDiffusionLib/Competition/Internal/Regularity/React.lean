/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.Internal.Regularity.Scalar

/-!
# The reaction terms on slabs

The reactions of the competition system are of the form `P (c₁ + c₂ P + c₃ R)` (`P` the own
component, `R` the other one): `u(1 − u − av)` and `rv(1 − bu − v)`. With the cut-off to `t > 0`,

    lvSrc c₁ c₂ c₃ P R = 1_{t > 0} · P (c₁ + c₂ P + c₃ R),
    lvSrcX c₁ c₂ c₃ P R Px Rx = Px (c₁ + c₂ P + c₃ R) + P (c₂ Px + c₃ Rx).

On a slab `I × ℝ` with `I ⊆ (0, ∞)`:
* `slabLip_lvSrc`: `lvSrc` is Lipschitz in `x` if `P`, `R` are bounded and Lipschitz;
* `hasDerivAt_lvSrc`: its `x`-derivative is `lvSrcX`;
* `slabLip_lvSrcX`, `slabBdd_lvSrcX`, `continuousOn_lvSrcX`, `continuousOn_lvSrc`.
The algebra of `SlabLip` / `SlabBdd` (sums, products, constants) and the scaling
`x ↦ c x` (`SlabLip.scale`, ...) are proved first.
-/

public section

namespace ReactionDiffusionLib.Competition.Internal.Regularity

open Set Filter Topology MeasureTheory

/-! ### Algebra of slab bounds -/

theorem slabLip_const (c : ℝ) (I : Set ℝ) : SlabLip (fun _ => c) I :=
  ⟨0, le_rfl, fun _ _ _ _ => by simp⟩

theorem slabBdd_const (c : ℝ) (I : Set ℝ) : SlabBdd (fun _ => c) I :=
  ⟨|c|, abs_nonneg _, fun _ _ _ => le_rfl⟩

theorem SlabLip.add {F G : ℝ × ℝ → ℝ} {I : Set ℝ} (hF : SlabLip F I) (hG : SlabLip G I) :
    SlabLip (fun p => F p + G p) I := by
  obtain ⟨L₁, h1, hF⟩ := hF
  obtain ⟨L₂, h2, hG⟩ := hG
  refine ⟨L₁ + L₂, by positivity, fun t ht x y => ?_⟩
  have := hF t ht x y
  have := hG t ht x y
  calc |F (t, x) + G (t, x) - (F (t, y) + G (t, y))|
      ≤ |F (t, x) - F (t, y)| + |G (t, x) - G (t, y)| := by
        rw [show F (t, x) + G (t, x) - (F (t, y) + G (t, y)) =
          (F (t, x) - F (t, y)) + (G (t, x) - G (t, y)) by ring]
        exact abs_add_le _ _
    _ ≤ (L₁ + L₂) * |x - y| := by linarith

theorem SlabBdd.add {F G : ℝ × ℝ → ℝ} {I : Set ℝ} (hF : SlabBdd F I) (hG : SlabBdd G I) :
    SlabBdd (fun p => F p + G p) I := by
  obtain ⟨L₁, h1, hF⟩ := hF
  obtain ⟨L₂, h2, hG⟩ := hG
  exact ⟨L₁ + L₂, by positivity, fun t ht x =>
    (abs_add_le _ _).trans (add_le_add (hF t ht x) (hG t ht x))⟩

theorem SlabBdd.mul {F G : ℝ × ℝ → ℝ} {I : Set ℝ} (hF : SlabBdd F I) (hG : SlabBdd G I) :
    SlabBdd (fun p => F p * G p) I := by
  obtain ⟨L₁, h1, hF⟩ := hF
  obtain ⟨L₂, h2, hG⟩ := hG
  exact ⟨L₁ * L₂, by positivity, fun t ht x => by
    rw [abs_mul]; exact mul_le_mul (hF t ht x) (hG t ht x) (abs_nonneg _) h1⟩

theorem SlabLip.mul {F G : ℝ × ℝ → ℝ} {I : Set ℝ} (hF : SlabLip F I) (hG : SlabLip G I)
    (hFb : SlabBdd F I) (hGb : SlabBdd G I) : SlabLip (fun p => F p * G p) I := by
  obtain ⟨L₁, h1, hF⟩ := hF
  obtain ⟨L₂, h2, hG⟩ := hG
  obtain ⟨A, hA, hFb⟩ := hFb
  obtain ⟨B, hB, hGb⟩ := hGb
  refine ⟨A * L₂ + B * L₁, by positivity, fun t ht x y => ?_⟩
  have e : F (t, x) * G (t, x) - F (t, y) * G (t, y) =
      F (t, x) * (G (t, x) - G (t, y)) + G (t, y) * (F (t, x) - F (t, y)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have k1 := mul_le_mul (hFb t ht x) (hG t ht x y) (abs_nonneg _) hA
  have k2 := mul_le_mul (hGb t ht y) (hF t ht x y) (abs_nonneg _) hB
  linarith

theorem SlabLip.const_mul {F : ℝ × ℝ → ℝ} {I : Set ℝ} (hF : SlabLip F I) (c : ℝ) :
    SlabLip (fun p => c * F p) I := by
  obtain ⟨L, hL, h⟩ := hF
  exact ⟨|c| * L, by positivity, fun t ht x y => by
    rw [← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h t ht x y) (abs_nonneg _)⟩

theorem SlabBdd.const_mul {F : ℝ × ℝ → ℝ} {I : Set ℝ} (hF : SlabBdd F I) (c : ℝ) :
    SlabBdd (fun p => c * F p) I :=
  (slabBdd_const c I).mul hF

/-! ### Scaling `x ↦ c x` -/

theorem SlabLip.scale {F : ℝ × ℝ → ℝ} {I : Set ℝ} (hF : SlabLip F I) (c : ℝ) :
    SlabLip (fun p => F (p.1, c * p.2)) I := by
  obtain ⟨L, hL, h⟩ := hF
  refine ⟨L * |c|, by positivity, fun t ht x y => ?_⟩
  have := h t ht (c * x) (c * y)
  rw [← mul_sub, abs_mul] at this
  simp only
  linarith

theorem SlabBdd.scale {F : ℝ × ℝ → ℝ} {I : Set ℝ} (hF : SlabBdd F I) (c : ℝ) :
    SlabBdd (fun p => F (p.1, c * p.2)) I := by
  obtain ⟨L, hL, h⟩ := hF
  exact ⟨L, hL, fun t ht x => h t ht (c * x)⟩

theorem ContinuousOn.lv_scale {F : ℝ × ℝ → ℝ} {I : Set ℝ} (hF : ContinuousOn F (I ×ˢ univ))
    (c : ℝ) : ContinuousOn (fun p => F (p.1, c * p.2)) (I ×ˢ univ) :=
  hF.comp (continuous_fst.prodMk (continuous_const.mul continuous_snd)).continuousOn
    fun _ hp => ⟨(mem_prod.1 hp).1, mem_univ _⟩

theorem lv_hasDerivAt_scale {F Fx : ℝ × ℝ → ℝ} {I : Set ℝ}
    (hF : ∀ t ∈ I, ∀ x, HasDerivAt (fun y => F (t, y)) (Fx (t, x)) x) (c : ℝ) :
    ∀ t ∈ I, ∀ x, HasDerivAt (fun y => F (t, c * y)) (c * Fx (t, c * x)) x := by
  intro t ht x
  have h2 : HasDerivAt (fun y => c * y) c x := by
    simpa using (hasDerivAt_id x).const_mul c
  exact ((hF t ht (c * x)).comp x h2).congr_deriv (mul_comm _ _)

/-! ### The reaction terms -/

/-- The reaction `P (c₁ + c₂ P + c₃ R)`, cut off to `t > 0`. -/
@[expose] noncomputable def lvSrc (c₁ c₂ c₃ : ℝ) (P R : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  (Ioi 0 ×ˢ univ).indicator fun p => P p * (c₁ + c₂ * P p + c₃ * R p)

/-- Its `x`-derivative `Px (c₁ + c₂ P + c₃ R) + P (c₂ Px + c₃ Rx)`. -/
@[expose] noncomputable def lvSrcX (c₁ c₂ c₃ : ℝ) (P R Px Rx : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Px p * (c₁ + c₂ * P p + c₃ * R p) + P p * (c₂ * Px p + c₃ * Rx p)

theorem lvSrc_of_pos {c₁ c₂ c₃ : ℝ} {P R : ℝ × ℝ → ℝ} {t : ℝ} (ht : 0 < t) (x : ℝ) :
    lvSrc c₁ c₂ c₃ P R (t, x) = P (t, x) * (c₁ + c₂ * P (t, x) + c₃ * R (t, x)) :=
  Set.indicator_of_mem (show ((t, x) : ℝ × ℝ) ∈ Ioi 0 ×ˢ univ from ⟨ht, mem_univ _⟩) _

theorem measurable_lvSrc {c₁ c₂ c₃ : ℝ} {P R : ℝ × ℝ → ℝ} (hP : Measurable P)
    (hR : Measurable R) : Measurable (lvSrc c₁ c₂ c₃ P R) := by
  unfold lvSrc
  exact (hP.mul ((measurable_const.add (measurable_const.mul hP)).add
    (measurable_const.mul hR))).indicator (measurableSet_Ioi.prod MeasurableSet.univ)

/-- A global bound for the cut-off reaction. -/
theorem abs_lvSrc_le {c₁ c₂ c₃ M : ℝ} {P R : ℝ × ℝ → ℝ} (hM : 0 ≤ M)
    (hP : ∀ t x, 0 < t → |P (t, x)| ≤ M) (hR : ∀ t x, 0 < t → |R (t, x)| ≤ M) (q : ℝ × ℝ) :
    |lvSrc c₁ c₂ c₃ P R q| ≤ M * (|c₁| + |c₂| * M + |c₃| * M) := by
  unfold lvSrc
  by_cases hq : q ∈ Ioi 0 ×ˢ univ
  · rw [indicator_of_mem hq]
    have h1 := hP q.1 q.2 (mem_prod.1 hq).1
    have h2 := hR q.1 q.2 (mem_prod.1 hq).1
    rw [abs_mul]
    refine mul_le_mul h1 ?_ (abs_nonneg _) hM
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl ?_)) ?_)
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  · rw [indicator_of_notMem hq, abs_zero]; positivity

theorem slabLip_lvSrc {c₁ c₂ c₃ : ℝ} {P R : ℝ × ℝ → ℝ} {I : Set ℝ} (hI : I ⊆ Ioi 0)
    (hPl : SlabLip P I) (hRl : SlabLip R I) (hPb : SlabBdd P I) (hRb : SlabBdd R I) :
    SlabLip (lvSrc c₁ c₂ c₃ P R) I := by
  have hS : SlabLip (fun p => c₁ + c₂ * P p + c₃ * R p) I :=
    ((slabLip_const c₁ I).add (hPl.const_mul c₂)).add (hRl.const_mul c₃)
  have hSb : SlabBdd (fun p => c₁ + c₂ * P p + c₃ * R p) I :=
    ((slabBdd_const c₁ I).add (hPb.const_mul c₂)).add (hRb.const_mul c₃)
  obtain ⟨L, hL, h⟩ := hPl.mul hS hPb hSb
  exact ⟨L, hL, fun t ht x y => by
    rw [lvSrc_of_pos (hI ht), lvSrc_of_pos (hI ht)]; exact h t ht x y⟩

theorem hasDerivAt_lvSrc {c₁ c₂ c₃ : ℝ} {P R Px Rx : ℝ × ℝ → ℝ} {I : Set ℝ} (hI : I ⊆ Ioi 0)
    (hP : ∀ t ∈ I, ∀ x, HasDerivAt (fun y => P (t, y)) (Px (t, x)) x)
    (hR : ∀ t ∈ I, ∀ x, HasDerivAt (fun y => R (t, y)) (Rx (t, x)) x) :
    ∀ t ∈ I, ∀ x, HasDerivAt (fun y => lvSrc c₁ c₂ c₃ P R (t, y))
      (lvSrcX c₁ c₂ c₃ P R Px Rx (t, x)) x := by
  intro t ht x
  have e : (fun y => lvSrc c₁ c₂ c₃ P R (t, y)) =
      fun y => P (t, y) * (c₁ + c₂ * P (t, y) + c₃ * R (t, y)) :=
    funext fun y => lvSrc_of_pos (hI ht) y
  rw [e]
  have h := (hP t ht x).mul (((hasDerivAt_const x c₁).add ((hP t ht x).const_mul c₂)).add
    ((hR t ht x).const_mul c₃))
  unfold lvSrcX
  convert h using 1
  simp only [Pi.add_apply]
  ring

theorem slabLip_lvSrcX {c₁ c₂ c₃ : ℝ} {P R Px Rx : ℝ × ℝ → ℝ} {I : Set ℝ}
    (hPl : SlabLip P I) (hRl : SlabLip R I) (hPb : SlabBdd P I) (hRb : SlabBdd R I)
    (hPxl : SlabLip Px I) (hRxl : SlabLip Rx I) (hPxb : SlabBdd Px I) (hRxb : SlabBdd Rx I) :
    SlabLip (lvSrcX c₁ c₂ c₃ P R Px Rx) I ∧ SlabBdd (lvSrcX c₁ c₂ c₃ P R Px Rx) I := by
  have hS : SlabLip (fun p => c₁ + c₂ * P p + c₃ * R p) I :=
    ((slabLip_const c₁ I).add (hPl.const_mul c₂)).add (hRl.const_mul c₃)
  have hSb : SlabBdd (fun p => c₁ + c₂ * P p + c₃ * R p) I :=
    ((slabBdd_const c₁ I).add (hPb.const_mul c₂)).add (hRb.const_mul c₃)
  have hT : SlabLip (fun p => c₂ * Px p + c₃ * Rx p) I :=
    (hPxl.const_mul c₂).add (hRxl.const_mul c₃)
  have hTb : SlabBdd (fun p => c₂ * Px p + c₃ * Rx p) I :=
    (hPxb.const_mul c₂).add (hRxb.const_mul c₃)
  exact ⟨(hPxl.mul hS hPxb hSb).add (hPl.mul hT hPb hTb), (hPxb.mul hSb).add (hPb.mul hTb)⟩

theorem continuousOn_lvSrcX {c₁ c₂ c₃ : ℝ} {P R Px Rx : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hP : ContinuousOn P S) (hR : ContinuousOn R S) (hPx : ContinuousOn Px S)
    (hRx : ContinuousOn Rx S) : ContinuousOn (lvSrcX c₁ c₂ c₃ P R Px Rx) S := by
  unfold lvSrcX
  exact (hPx.mul ((continuousOn_const.add (continuousOn_const.mul hP)).add
    (continuousOn_const.mul hR))).add (hP.mul ((continuousOn_const.mul hPx).add
    (continuousOn_const.mul hRx)))

theorem continuousOn_lvSrc {c₁ c₂ c₃ : ℝ} {P R : ℝ × ℝ → ℝ} {I : Set ℝ} (hI : I ⊆ Ioi 0)
    (hP : ContinuousOn P (I ×ˢ univ)) (hR : ContinuousOn R (I ×ˢ univ)) :
    ContinuousOn (lvSrc c₁ c₂ c₃ P R) (I ×ˢ univ) := by
  refine ContinuousOn.congr (f := fun p => P p * (c₁ + c₂ * P p + c₃ * R p))
    (hP.mul ((continuousOn_const.add (continuousOn_const.mul hP)).add
      (continuousOn_const.mul hR))) fun p hp => ?_
  have hp1 : 0 < p.1 := hI (mem_prod.1 hp).1
  exact lvSrc_of_pos hp1 p.2

end ReactionDiffusionLib.Competition.Internal.Regularity
