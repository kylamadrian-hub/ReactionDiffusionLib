/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.Internal.N.PicardN
public import ReactionDiffusionLib.Competition.Internal.N.IsLVnMild
public import ReactionDiffusionLib.Competition.Internal.Cauchy.Mild2

/-!
# Existence of mild solutions of the `n`-species competition system

Let `dᵢ > 0`, `rᵢ ≥ 0`, `Aᵢⱼ ≥ 0`, `Aᵢᵢ > 0`, and let `R i` satisfy `1 ≤ Aᵢᵢ Rᵢ`. The box
`∏ᵢ [0, Rᵢ]` is invariant: on the face `uᵢ = Rᵢ` the reaction is
`rᵢRᵢ(1 − AᵢᵢRᵢ − Σ_{j≠i} Aᵢⱼuⱼ) ≤ 0`, and it vanishes on `uᵢ = 0`. The smallest such box is
`Rᵢ = 1/Aᵢᵢ`.

* `lvnF`: the reaction with every component clipped to `[0, Rᵢ]`,
  `rᵢ c(uᵢ)(1 − Σⱼ Aᵢⱼ c(uⱼ))`; it satisfies `PicardData` (`lvnF_picardData`), so the Picard
  iterates converge to a solution `lvnLim` of the clipped Duhamel system;
* `lvnLim_mem`: `0 ≤ uᵢ ≤ Rᵢ` for `t > 0` if the data lie in the box. For each `i` change time,
  `w(s, x) = uᵢ(s/dᵢ, x)`, write the clipped reaction as `κ c(w)(γ − c(w))` with
  `κ = rᵢAᵢᵢ/dᵢ`, `γ = (1 − Σ_{j≠i} Aᵢⱼ c(uⱼ))/Aᵢᵢ ≤ 1/Aᵢᵢ ≤ Rᵢ`, and apply the scalar comparison
  `lv_scalar_mem`;
* `exists_isLVnMild`: the clip is inactive, so `lvnLim` lies in the class `IsLVnMild`.
-/

public section

open ReactionDiffusionLib.Cauchy

namespace ReactionDiffusionLib.Competition.Internal.N

open Set Filter Topology MeasureTheory ReactionDiffusionLib.Competition.Internal.Cauchy

variable {n : ℕ}

/-! ## The clipped reaction -/

/-- The clipped reaction `rᵢ c(uᵢ)(1 − Σⱼ Aᵢⱼ c(uⱼ))`, `c(uⱼ) = clipTo (R j) (u j)`. -/
@[expose] noncomputable def lvnF (R r : Fin n → ℝ) (A : Fin n → Fin n → ℝ)
    (u : Fin n → ℝ × ℝ → ℝ) (i : Fin n) (q : ℝ × ℝ) : ℝ :=
  r i * (clipTo (R i) (u i q) * (1 - ∑ j, A i j * clipTo (R j) (u j q)))

/-- The bound `1 + Σⱼ Aᵢⱼ Rⱼ` of `|1 − Σⱼ Aᵢⱼ cⱼ|` on the box. -/
@[expose] noncomputable def lvnG (R : Fin n → ℝ) (A : Fin n → Fin n → ℝ) (i : Fin n) : ℝ :=
  1 + ∑ j, A i j * R j

/-- A bound of the clipped reactions. -/
@[expose] noncomputable def lvnB (R r : Fin n → ℝ) (A : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, r i * (R i * lvnG R A i)

/-- A Lipschitz constant of the clipped reactions. -/
@[expose] noncomputable def lvnΛ (R r : Fin n → ℝ) (A : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, r i * (lvnG R A i + R i * ∑ j, A i j)

variable {R r : Fin n → ℝ} {A : Fin n → Fin n → ℝ}

lemma lvnF_measurable {u : Fin n → ℝ × ℝ → ℝ} (hu : ∀ j, Measurable (u j)) (i : Fin n) :
    Measurable (lvnF R r A u i) :=
  measurable_const.mul ((lv_clip_measurable (R i) (hu i)).mul (measurable_const.sub
    (Finset.measurable_fun_sum _ fun j _ =>
      measurable_const.mul (lv_clip_measurable (R j) (hu j)))))

/-- `|1 − Σⱼ Aᵢⱼ cⱼ| ≤ 1 + Σⱼ Aᵢⱼ Rⱼ` for `0 ≤ cⱼ ≤ Rⱼ`. -/
lemma lvn_one_sub_abs_le (hA : ∀ i j, 0 ≤ A i j) (i : Fin n) {c : Fin n → ℝ}
    (hc0 : ∀ j, 0 ≤ c j) (hc1 : ∀ j, c j ≤ R j) : |1 - ∑ j, A i j * c j| ≤ lvnG R A i := by
  have h0 : 0 ≤ ∑ j, A i j * c j := Finset.sum_nonneg fun j _ => mul_nonneg (hA i j) (hc0 j)
  have h1 : ∑ j, A i j * c j ≤ ∑ j, A i j * R j :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hc1 j) (hA i j)
  unfold lvnG
  rw [abs_le]; constructor <;> linarith

lemma lvnG_nonneg (hR : ∀ i, 0 ≤ R i) (hA : ∀ i j, 0 ≤ A i j) (i : Fin n) : 0 ≤ lvnG R A i :=
  add_nonneg zero_le_one (Finset.sum_nonneg fun j _ => mul_nonneg (hA i j) (hR j))

lemma lvnF_abs_le (hR : ∀ i, 0 ≤ R i) (hr : ∀ i, 0 ≤ r i) (hA : ∀ i j, 0 ≤ A i j)
    (u : Fin n → ℝ × ℝ → ℝ) (i : Fin n) (q : ℝ × ℝ) : |lvnF R r A u i q| ≤ lvnB R r A := by
  have hG := lvn_one_sub_abs_le (R := R) hA i (c := fun j => clipTo (R j) (u j q))
    (fun j => exClip_nonneg _ _) (fun j => exClip_le (hR j) _)
  have h1 : |lvnF R r A u i q| ≤ r i * (R i * lvnG R A i) := by
    unfold lvnF
    rw [abs_mul, abs_of_nonneg (hr i), abs_mul, abs_of_nonneg (exClip_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (exClip_le (hR i) _) hG (abs_nonneg _) (hR i)) (hr i)
  exact h1.trans (Finset.single_le_sum (f := fun i => r i * (R i * lvnG R A i))
    (fun i _ => mul_nonneg (hr i) (mul_nonneg (hR i) (lvnG_nonneg hR hA i))) (Finset.mem_univ i))

lemma lvnΛ_nonneg (hR : ∀ i, 0 ≤ R i) (hr : ∀ i, 0 ≤ r i) (hA : ∀ i j, 0 ≤ A i j) :
    0 ≤ lvnΛ R r A :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hr i) (add_nonneg (lvnG_nonneg hR hA i)
    (mul_nonneg (hR i) (Finset.sum_nonneg fun j _ => hA i j)))

lemma lvnF_lip (hR : ∀ i, 0 ≤ R i) (hr : ∀ i, 0 ≤ r i) (hA : ∀ i j, 0 ≤ A i j)
    (u u' : Fin n → ℝ × ℝ → ℝ) (i : Fin n) (q : ℝ × ℝ) :
    |lvnF R r A u i q - lvnF R r A u' i q| ≤ lvnΛ R r A * ∑ j, |u j q - u' j q| := by
  have hDj : ∀ j, |u j q - u' j q| ≤ ∑ j, |u j q - u' j q| := fun j =>
    Finset.single_le_sum (f := fun j => |u j q - u' j q|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ j)
  have hD0 : 0 ≤ ∑ j, |u j q - u' j q| := Finset.sum_nonneg fun j _ => abs_nonneg _
  generalize (∑ j, |u j q - u' j q|) = D at hDj hD0 ⊢
  have hcc : ∀ j, |clipTo (R j) (u j q) - clipTo (R j) (u' j q)| ≤ D := fun j =>
    (exClip_lip _ _ _).trans (hDj j)
  have hG := lvn_one_sub_abs_le (R := R) hA i (c := fun j => clipTo (R j) (u j q))
    (fun j => exClip_nonneg _ _) (fun j => exClip_le (hR j) _)
  have hS : |(1 - ∑ j, A i j * clipTo (R j) (u j q)) - (1 - ∑ j, A i j * clipTo (R j) (u' j q))|
      ≤ (∑ j, A i j) * D := by
    rw [show (1 - ∑ j, A i j * clipTo (R j) (u j q)) - (1 - ∑ j, A i j * clipTo (R j) (u' j q)) =
      ∑ j, A i j * (clipTo (R j) (u' j q) - clipTo (R j) (u j q)) by
        simp only [mul_sub, Finset.sum_sub_distrib]; ring, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_of_nonneg (hA i j), abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (hcc j) (hA i j)
  have hG0 := lvnG_nonneg hR hA i
  have ha0 : 0 ≤ ∑ j, A i j := Finset.sum_nonneg fun j _ => hA i j
  have key : |clipTo (R i) (u i q) * (1 - ∑ j, A i j * clipTo (R j) (u j q)) -
      clipTo (R i) (u' i q) * (1 - ∑ j, A i j * clipTo (R j) (u' j q))| ≤
      (lvnG R A i + R i * ∑ j, A i j) * D := by
    rw [show clipTo (R i) (u i q) * (1 - ∑ j, A i j * clipTo (R j) (u j q)) -
        clipTo (R i) (u' i q) * (1 - ∑ j, A i j * clipTo (R j) (u' j q)) =
      (clipTo (R i) (u i q) - clipTo (R i) (u' i q)) * (1 - ∑ j, A i j * clipTo (R j) (u j q)) +
        clipTo (R i) (u' i q) * ((1 - ∑ j, A i j * clipTo (R j) (u j q)) -
          (1 - ∑ j, A i j * clipTo (R j) (u' j q))) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (exClip_nonneg (R i) (u' i q))]
    have k1 := mul_le_mul (hcc i) hG (abs_nonneg _) hD0
    have k2 := mul_le_mul (exClip_le (hR i) (u' i q)) hS (abs_nonneg _) (hR i)
    linarith
  unfold lvnF
  rw [← mul_sub, abs_mul, abs_of_nonneg (hr i)]
  calc r i * _ ≤ r i * ((lvnG R A i + R i * ∑ j, A i j) * D) :=
        mul_le_mul_of_nonneg_left key (hr i)
    _ = r i * (lvnG R A i + R i * ∑ j, A i j) * D := by ring
    _ ≤ lvnΛ R r A * D := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun i => r i * (lvnG R A i + R i * ∑ j, A i j))
          (fun i _ => mul_nonneg (hr i) (add_nonneg (lvnG_nonneg hR hA i)
            (mul_nonneg (hR i) (Finset.sum_nonneg fun j _ => hA i j)))) (Finset.mem_univ i)) hD0

/-- The clipped reaction satisfies the hypotheses of the Picard iteration. -/
theorem lvnF_picardData (hR : ∀ i, 0 ≤ R i) (hr : ∀ i, 0 ≤ r i) (hA : ∀ i j, 0 ≤ A i j) :
    PicardData (lvnF R r A) (lvnB R r A) (lvnΛ R r A) where
  measurable _ hu i := lvnF_measurable hu i
  bound := lvnF_abs_le hR hr hA
  lip := lvnF_lip hR hr hA
  lip_nonneg := lvnΛ_nonneg hR hr hA

/-- The solution of the clipped Duhamel system. -/
@[expose] noncomputable def lvnLim (d r R : Fin n → ℝ) (A : Fin n → Fin n → ℝ)
    (u₀ : Fin n → ℝ → ℝ) : Fin n → ℝ × ℝ → ℝ :=
  picLim d u₀ (lvnF R r A)

/-! ## The invariant box -/

/-- **Bounds for the limit**: `0 ≤ uᵢ ≤ Rᵢ` for `t > 0`, if `1 ≤ Aᵢᵢ Rᵢ` and the data lie in
`[0, Rᵢ]`. -/
theorem lvnLim_mem {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) (hr : ∀ i, 0 ≤ r i)
    (hA : ∀ i j, 0 ≤ A i j) (hAii : ∀ i, 0 < A i i) (hR1 : ∀ i, 1 ≤ A i i * R i)
    {u₀ : Fin n → ℝ → ℝ} (hu₀ : ∀ i, Measurable (u₀ i)) (hu₀0 : ∀ i x, 0 ≤ u₀ i x)
    (hu₀R : ∀ i x, u₀ i x ≤ R i) (i : Fin n) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    0 ≤ lvnLim d r R A u₀ i (t, x) ∧ lvnLim d r R A u₀ i (t, x) ≤ R i := by
  have hR : ∀ i, 0 ≤ R i := fun i => by
    by_contra h
    nlinarith [hAii i, hR1 i, mul_nonneg_iff_of_pos_left (c := A i i) (b := R i) (hAii i)]
  have hP := lvnF_picardData hR hr hA
  have hUm := picLim_measurable (φ := u₀) hP (fun i => (hd i).le) hu₀
  have hDuh := picLim_duhamel (φ := u₀) hP (fun i => (hd i).le) hu₀
  have hUd : ∀ j, Measurable (fun q : ℝ × ℝ => lvnLim d r R A u₀ j (q.1 / d i, q.2)) :=
    fun j => (hUm j).comp ((measurable_fst.div_const (d i)).prodMk measurable_snd)
  have hs0 : ∀ q : ℝ × ℝ, 0 ≤ ∑ j ∈ Finset.univ.erase i,
      A i j * clipTo (R j) (lvnLim d r R A u₀ j (q.1 / d i, q.2)) := fun q =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hA i j) (exClip_nonneg _ _)
  have hs1 : ∀ q : ℝ × ℝ, ∑ j ∈ Finset.univ.erase i,
      A i j * clipTo (R j) (lvnLim d r R A u₀ j (q.1 / d i, q.2)) ≤ ∑ j, A i j * R j := fun q =>
    (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (exClip_le (hR j) _) (hA i j)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        fun j _ _ => mul_nonneg (hA i j) (hR j))
  have hT0 : 0 ≤ ∑ j, A i j * R j := Finset.sum_nonneg fun j _ => mul_nonneg (hA i j) (hR j)
  have hmem := lv_scalar_mem (n := fun q => lvnLim d r R A u₀ i (q.1 / d i, q.2))
    (κ := r i * A i i / d i) (M := (∑ j, A i j * R j) / A i i)
    (γ := fun q => (1 - ∑ j ∈ Finset.univ.erase i,
      A i j * clipTo (R j) (lvnLim d r R A u₀ j (q.1 / d i, q.2))) / A i i) (hR i)
    (div_nonneg (mul_nonneg (hr i) (hAii i).le) (hd i).le) (div_nonneg hT0 (hAii i).le) (hUd i)
    ((measurable_const.sub (Finset.measurable_fun_sum _ fun j _ =>
      measurable_const.mul (lv_clip_measurable (R j) (hUd j)))).div_const _)
    (fun q => by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (by linarith [hs1 q]) (hAii i).le)
    (fun q => by
      rw [div_le_iff₀ (hAii i)]
      linarith [hs0 q, hR1 i, mul_comm (A i i) (R i)])
    (hu₀ i) (hu₀0 i) (hu₀R i) (fun s y _ => ?_) (mul_pos (hd i) ht) x
  · simp only [mul_div_cancel_left₀ t (hd i).ne'] at hmem
    exact hmem
  · simp only
    rw [lvnLim, hDuh i (s / d i) y, lv_duh_rescale (hd i), mul_div_cancel₀ s (hd i).ne']
    unfold lvConv
    rw [mul_div_cancel₀ s (hd i).ne']
    congr 1
    unfold duhamelTerm
    refine intervalIntegral.integral_congr fun σ _ => ?_
    refine congrArg _ (funext fun z => ?_)
    simp only [lvnF, lvF]
    rw [← Finset.add_sum_erase Finset.univ
      (fun j => A i j * clipTo (R j) (picLim d u₀ (lvnF R r A) j (σ / d i, z))) (Finset.mem_univ i)]
    have hne := (hAii i).ne'
    have hdne := (hd i).ne'
    field_simp
    ring

/-! ## Existence -/

/-- **Existence of mild solutions.** For `dᵢ > 0`, `rᵢ ≥ 0`, `Aᵢⱼ ≥ 0`, `Aᵢᵢ > 0`, a box with
`1 ≤ Aᵢᵢ Rᵢ` and measurable data `0 ≤ u₀ᵢ ≤ Rᵢ`, the `n`-species competition system has a solution
in the class `IsLVnMild` with `uᵢ ≤ Rᵢ` for `t > 0`. -/
theorem exists_isLVnMild {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) (hr : ∀ i, 0 ≤ r i)
    (hA : ∀ i j, 0 ≤ A i j) (hAii : ∀ i, 0 < A i i) (hR1 : ∀ i, 1 ≤ A i i * R i)
    {u₀ : Fin n → ℝ → ℝ} (hu₀ : ∀ i, Measurable (u₀ i)) (hu₀0 : ∀ i x, 0 ≤ u₀ i x)
    (hu₀R : ∀ i x, u₀ i x ≤ R i) :
    ∃ u : Fin n → ℝ × ℝ → ℝ, IsLVnMild d r A u₀ u ∧ ∀ i t x, 0 < t → u i (t, x) ≤ R i := by
  have hR : ∀ i, 0 ≤ R i := fun i => by
    by_contra h
    nlinarith [hAii i, hR1 i, mul_nonneg_iff_of_pos_left (c := A i i) (b := R i) (hAii i)]
  have hP := lvnF_picardData hR hr hA
  have hmem := fun i t x (ht : 0 < t) =>
    lvnLim_mem hd hr hA hAii hR1 hu₀ hu₀0 hu₀R i ht x
  have hc : ∀ j τ z, 0 < τ →
      clipTo (R j) (lvnLim d r R A u₀ j (τ, z)) = lvnLim d r R A u₀ j (τ, z) := fun j τ z hτ =>
    exClip_of_mem (hmem j τ z hτ).1 (hmem j τ z hτ).2
  refine ⟨lvnLim d r R A u₀, fun i => ⟨picLim_measurable hP (fun i => (hd i).le) hu₀ i,
    fun t x ht => (hmem i t x ht).1, ⟨R i, fun t x ht => (hmem i t x ht).2⟩, fun t x ht => ?_⟩,
    fun i t x ht => (hmem i t x ht).2⟩
  have hD := picLim_duhamel (φ := u₀) hP (fun i => (hd i).le) hu₀ i t x
  rw [lvnLim, hD]
  unfold lvConv heatConv lvDuh
  congr 1
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ => ?_)
  rw [uIoc_of_le ht.le] at hτ
  refine congrArg _ (funext fun z => ?_)
  have hc' : ∀ j, clipTo (R j) (picLim d u₀ (lvnF R r A) j (τ, z)) =
      picLim d u₀ (lvnF R r A) j (τ, z) := fun j => hc j τ z hτ.1
  simp only [lvnF, hc']
  ring

end ReactionDiffusionLib.Competition.Internal.N

end
