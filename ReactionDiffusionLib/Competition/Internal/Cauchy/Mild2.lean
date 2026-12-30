/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.Internal.Cauchy.Picard2
public import ReactionDiffusionLib.Competition.Internal.IsLVMild
public import ReactionDiffusionLib.Competition.Internal.Cauchy.KernelHelpers

/-!
# Existence of mild solutions in the class `IsLVMild`

Let `d > 0`, `r, a, b ≥ 0` and `u₀, v₀` measurable with `0 ≤ u₀, v₀ ≤ K`. Put `R = max K 1`
and let `(u, v) = (lvLimU, lvLimV)` be the limit of the Picard iterates of the clipped system
(`ReactionDiffusionLib.Competition.Internal.Cauchy.Picard2`).

* `lv_scalar_mem`: a scalar comparison argument. If `n = G_t ∗ φ₀ + ∫₀ᵗ G_{t−τ} ∗ κ c(n)(γ − c(n))`
  for `t > 0`, with `−M ≤ γ ≤ R`, `κ, M ≥ 0` and `0 ≤ φ₀ ≤ R`, then `0 ≤ n ≤ R` for `t > 0`
  (cut the source off after `T`, compare with `0` and `R` by
  `dh_compare`; algebra in `lv_upper_alg`, `lv_lower_alg`).
* `lvLim_mem`: `0 ≤ u, v ≤ R` for `t > 0`. For `u` apply `lv_scalar_mem` with
  `γ = 1 − a c(v) ∈ [−aR, 1]`, `κ = 1`. For `v` change time, `w(s, x) = v(s/d, x)`, which solves
  the unit-diffusion equation with source `(r/d) c(w)(1 − b c(u(s/d)) − c(w))`
  (`lv_duh_rescale`), and apply `lv_scalar_mem` with `κ = r/d`.
* `exists_isLVMild`: the clip is inactive for `t > 0`, so `(u, v)` lies in `IsLVMild`
  with `u, v ≤ max K 1` for `t > 0`.
-/

public section

open ReactionDiffusionLib.Cauchy

namespace ReactionDiffusionLib.Competition.Internal.Cauchy

open Set Filter Topology MeasureTheory

/-! ## A scalar comparison with a clipped logistic source -/

/-- Upper algebra: `κ c(γ − c) + L u − L R ≤ L (u − R)₊` when `γ ≤ R`, `κ R ≤ L`. -/
lemma lv_upper_alg {R L κ γ u : ℝ} (hR : 0 ≤ R) (hκ : 0 ≤ κ) (hγ : γ ≤ R) (hL : κ * R ≤ L) :
    κ * (clipTo R u * (γ - clipTo R u)) + L * u - L * R ≤ L * max (u - R) 0 := by
  have hL0 : 0 ≤ L := (mul_nonneg hκ hR).trans hL
  have hm := mul_nonneg hL0 (le_max_right (u - R) 0)
  rcases le_or_gt u 0 with h0 | h0
  · rw [exClip_of_nonpos h0]
    nlinarith [mul_nonneg hL0 (show 0 ≤ R - u by linarith)]
  rcases le_or_gt u R with h1 | h1
  · rw [exClip_of_mem h0.le h1]
    have hκu : 0 ≤ κ * u := mul_nonneg hκ h0.le
    have hκuL : κ * u ≤ L := (mul_le_mul_of_nonneg_left h1 hκ).trans hL
    nlinarith [mul_le_mul_of_nonneg_left hγ hκu,
      mul_le_mul_of_nonneg_right hκuL (show 0 ≤ R - u by linarith)]
  · rw [exClip_of_ge hR h1.le, max_eq_left (by linarith)]
    nlinarith [mul_nonneg (mul_nonneg hκ hR) (show 0 ≤ R - γ by linarith)]

/-- Lower algebra: `−(κ c(γ − c) + L u) ≤ L (−u)₊` when `−M ≤ γ`, `κ (M + R) ≤ L`. -/
lemma lv_lower_alg {R L κ M γ u : ℝ} (hR : 0 ≤ R) (hκ : 0 ≤ κ) (hM : 0 ≤ M) (hγ : -M ≤ γ)
    (hL : κ * (M + R) ≤ L) :
    -(κ * (clipTo R u * (γ - clipTo R u)) + L * u) ≤ L * max (-u) 0 := by
  have hL0 : 0 ≤ L := (mul_nonneg hκ (add_nonneg hM hR)).trans hL
  have hm := mul_nonneg hL0 (le_max_right (-u) 0)
  rcases le_or_gt u 0 with h0 | h0
  · rw [exClip_of_nonpos h0]
    nlinarith [mul_le_mul_of_nonneg_left (le_max_left (-u) 0) hL0]
  · have hc0 := exClip_nonneg R u
    have hc1 := exClip_le hR u
    have hcu := exClip_le_self (R := R) h0.le
    have hκc : 0 ≤ κ * clipTo R u := mul_nonneg hκ hc0
    have hκMR : 0 ≤ κ * (M + R) := mul_nonneg hκ (add_nonneg hM hR)
    nlinarith [mul_le_mul_of_nonneg_left (show clipTo R u - γ ≤ M + R by linarith) hκc,
      mul_le_mul_of_nonneg_left hcu hκMR, mul_le_mul_of_nonneg_right hL h0.le]

/-- **Scalar bounds.** A mild solution of `n_t = n_xx + κ c(n)(γ − c(n))` (clip `c` to
`[0, R]`), `−M ≤ γ ≤ R`, with data in `[0, R]`, stays in `[0, R]` for `t > 0`. -/
theorem lv_scalar_mem {n γ : ℝ × ℝ → ℝ} {φ₀ : ℝ → ℝ} {R κ M : ℝ} (hR : 0 ≤ R) (hκ : 0 ≤ κ)
    (hM : 0 ≤ M) (hn : Measurable n) (hγ : Measurable γ) (hγl : ∀ q, -M ≤ γ q)
    (hγu : ∀ q, γ q ≤ R) (hφ₀ : Measurable φ₀) (hφ0 : ∀ x, 0 ≤ φ₀ x) (hφR : ∀ x, φ₀ x ≤ R)
    (hD : ∀ t x, 0 < t → n (t, x) = heatConv t φ₀ x + duhamelTerm (fun q => κ * lvF R γ n q) t x)
    {t : ℝ} (ht : 0 < t) (x : ℝ) : 0 ≤ n (t, x) ∧ n (t, x) ≤ R := by
  set F : ℝ × ℝ → ℝ := fun q => κ * lvF R γ n q with hFdef
  have hFm : Measurable F := measurable_const.mul (lvF_measurable hγ hn)
  set B := κ * (R * ((M + R) + R)) with hBdef
  have hB : 0 ≤ B := by positivity
  have hFB : ∀ q, |F q| ≤ B := fun q => by
    simp only [hFdef]
    rw [abs_mul, abs_of_nonneg hκ]
    refine mul_le_mul_of_nonneg_left (lvF_abs_le hR n ?_) hκ
    rw [abs_le]; constructor <;> linarith [hγl q, hγu q]
  set T := t with hT
  set FT : ℝ × ℝ → ℝ := fun q => if q.1 ≤ T then F q else 0 with hFT
  have hFTm : Measurable FT :=
    Measurable.ite (measurableSet_le measurable_fst measurable_const) hFm measurable_const
  have hFTB : ∀ q, |FT q| ≤ B := fun q => by
    simp only [hFT]; split_ifs
    · exact hFB q
    · simpa using hB
  set m : ℝ × ℝ → ℝ := fun q => heatConv q.1 φ₀ q.2 + duhamelTerm FT q.1 q.2 with hm
  have hmm : Measurable m := (ex_conv_measurable hφ₀).add (ex_duh_measurable hFTm)
  have hφabs : ∀ z, |φ₀ z| ≤ R := fun z => by rw [abs_of_nonneg (hφ0 z)]; exact hφR z
  have hmB : ∀ q, |m q| ≤ R + B * T := fun q =>
    (abs_add_le _ _).trans (add_le_add (dh_conv_abs_le _ _ hφabs)
      (ex_duh_cut_abs_le hFTm ht.le hFTB (fun τ z hτ => by simp [hFT, not_le.2 hτ]) _ _))
  have hmn : ∀ τ z, 0 < τ → τ ≤ T → m (τ, z) = n (τ, z) := by
    intro τ z hτ hτT
    rw [hD τ z hτ]
    simp only [hm]
    congr 1
    unfold duhamelTerm
    refine intervalIntegral.integral_congr fun σ hσ => ?_
    rw [uIcc_of_le hτ.le] at hσ
    simp only [hFT, hσ.2.trans hτT, ↓reduceIte, hFdef]
  set Mc := R + B * T + R + B with hMc
  have hTB : 0 ≤ B * T := by positivity
  have hmM : ∀ q, |m q| ≤ Mc := fun q => (hmB q).trans (by linarith)
  have hRM : ∀ q : ℝ × ℝ, |(fun _ => R) q| ≤ Mc := fun _ => by
    rw [abs_of_nonneg hR]; linarith
  have hR0M : ∀ z : ℝ, |(fun _ => R) z| ≤ Mc := fun _ => by
    rw [abs_of_nonneg hR]; linarith
  have h0M : ∀ q : ℝ × ℝ, |(fun _ => (0 : ℝ)) q| ≤ Mc := fun _ => by
    simp only [abs_zero]; linarith
  have h00M : ∀ z : ℝ, |(fun _ => (0 : ℝ)) z| ≤ Mc := fun _ => by
    simp only [abs_zero]; linarith
  have hφM : ∀ z, |φ₀ z| ≤ Mc := fun z => (hφabs z).trans (by linarith)
  have hFTM : ∀ q, |FT q| ≤ Mc := fun q => (hFTB q).trans (by linarith)
  set Lc := κ * (M + R) with hLc
  have hLc0 : 0 ≤ Lc := by positivity
  have hmt : m (t, x) = n (t, x) := hmn t x ht le_rfl
  constructor
  · -- lower bound: compare `0` with `m`
    have := mild_comparison_from_zero (u₁ := fun _ => 0) (u₂ := m) (F₁ := fun _ => 0) (F₂ := FT)
      (u₀₁ := fun _ => 0) (u₀₂ := φ₀) (L := Lc) (K := Lc) measurable_const h0M hmm hmM
      measurable_const h00M hφ₀ hφM measurable_const h0M hFTm hFTM
      (fun t x _ => by rw [ex_duh_zero]; unfold heatConv; simp) (fun _ _ _ => rfl) hφ0 hLc0 hLc0
      (fun τ z hτ => ?_) t x ht
    · rw [← hmt]; exact this
    · by_cases hτT : τ ≤ T
      · simp only [hFT, hτT, ↓reduceIte, hmn τ z hτ hτT, mul_zero, add_zero, zero_sub, hFdef]
        exact lv_lower_alg hR hκ hM (hγl _) (le_refl _)
      · simp only [hFT, hτT, ↓reduceIte, mul_zero, add_zero, zero_add, zero_sub]
        rw [neg_mul_eq_mul_neg]
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) hLc0
  · -- upper bound: compare `m` with `R`
    have := mild_comparison_from_zero (u₁ := m) (u₂ := fun _ => R) (F₁ := FT) (F₂ := fun _ => 0)
      (u₀₁ := φ₀) (u₀₂ := fun _ => R) (L := Lc) (K := Lc) hmm hmM measurable_const hRM
      hφ₀ hφM measurable_const hR0M hFTm hFTM measurable_const h0M
      (fun _ _ _ => rfl) (fun t x ht => by rw [ex_conv_const ht, ex_duh_zero, add_zero])
      hφR hLc0 hLc0 (fun τ z hτ => ?_) t x ht
    · rw [← hmt]; exact this
    · by_cases hτT : τ ≤ T
      · simp only [hFT, hτT, ↓reduceIte, hmn τ z hτ hτT, zero_add, hFdef]
        exact lv_upper_alg hR hκ (hγu _)
          (mul_le_mul_of_nonneg_left (by linarith) hκ)
      · simp only [hFT, hτT, ↓reduceIte, zero_add]
        rw [← mul_sub]
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) hLc0

/-! ## Bounds for the limit of the Picard iterates -/

lemma lv_gamma_mem {R a : ℝ} (hR : 1 ≤ R) (ha : 0 ≤ a) (w : ℝ) :
    -(a * R) ≤ 1 - a * clipTo R w ∧ 1 - a * clipTo R w ≤ R := by
  have h0 := mul_nonneg ha (exClip_nonneg R w)
  have h1 := mul_le_mul_of_nonneg_left (exClip_le (zero_le_one.trans hR) w) ha
  constructor <;> linarith

/-- **Bounds for the limit**: `0 ≤ u, v ≤ R = max K 1` for `t > 0`. -/
theorem lvLim_mem {d r a b K : ℝ} (hd : 0 < d) (hr : 0 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {u₀ v₀ : ℝ → ℝ} (hu₀ : Measurable u₀) (hv₀ : Measurable v₀) (hu₀0 : ∀ x, 0 ≤ u₀ x)
    (hu₀K : ∀ x, u₀ x ≤ K) (hv₀0 : ∀ x, 0 ≤ v₀ x) (hv₀K : ∀ x, v₀ x ≤ K) {t : ℝ} (ht : 0 < t)
    (x : ℝ) :
    (0 ≤ lvLimU d r a b (max K 1) u₀ v₀ (t, x) ∧
        lvLimU d r a b (max K 1) u₀ v₀ (t, x) ≤ max K 1) ∧
      (0 ≤ lvLimV d r a b (max K 1) u₀ v₀ (t, x) ∧
        lvLimV d r a b (max K 1) u₀ v₀ (t, x) ≤ max K 1) := by
  set R := max K 1 with hRdef
  have hR1 : 1 ≤ R := le_max_right _ _
  have hR : 0 ≤ R := zero_le_one.trans hR1
  have hUV := lvLim_measurable hd.le hR hr ha hb hu₀ hv₀
  have hDuh := lvLim_duhamel hd.le hR hr ha hb hu₀ hv₀
  set U := lvLimU d r a b R u₀ v₀ with hU
  set V := lvLimV d r a b R u₀ v₀ with hV
  constructor
  · -- the `u`-component, `κ = 1`, `γ = 1 − a c(v)`
    refine lv_scalar_mem (κ := 1) (M := a * R) (γ := fun q => 1 - a * clipTo R (V q)) hR
      zero_le_one (mul_nonneg ha hR) hUV.1
      (measurable_const.sub (measurable_const.mul (lv_clip_measurable R hUV.2)))
      (fun q => (lv_gamma_mem hR1 ha _).1) (fun q => (lv_gamma_mem hR1 ha _).2) hu₀ hu₀0
      (fun z => (hu₀K z).trans (le_max_left _ _)) (fun s y _ => ?_) ht x
    rw [(hDuh s y).1, lv_conv_one, lv_duh_one]
    simp only [one_mul]
    rfl
  · -- the `v`-component, after the time change `w(s, y) = v(s/d, y)`, `κ = r/d`
    set W : ℝ × ℝ → ℝ := fun q => V (q.1 / d, q.2) with hW
    have hWm : Measurable W :=
      hUV.2.comp ((measurable_fst.div_const d).prodMk measurable_snd)
    have hUd : Measurable (fun q : ℝ × ℝ => U (q.1 / d, q.2)) :=
      hUV.1.comp ((measurable_fst.div_const d).prodMk measurable_snd)
    have hmem := lv_scalar_mem (n := W) (κ := r / d) (M := b * R)
      (γ := fun q => 1 - b * clipTo R (U (q.1 / d, q.2))) hR (div_nonneg hr hd.le)
      (mul_nonneg hb hR) hWm (measurable_const.sub (measurable_const.mul
        (lv_clip_measurable R hUd)))
      (fun q => (lv_gamma_mem hR1 hb _).1) (fun q => (lv_gamma_mem hR1 hb _).2) hv₀ hv₀0
      (fun z => (hv₀K z).trans (le_max_left _ _)) (fun s y _ => ?_) (mul_pos hd ht) x
    · simp only [hW, mul_div_cancel_left₀ t hd.ne'] at hmem
      exact hmem
    · simp only [hW]
      rw [(hDuh (s / d) y).2, lv_duh_rescale hd, mul_div_cancel₀ s hd.ne']
      unfold lvConv
      rw [mul_div_cancel₀ s hd.ne']
      congr 1
      unfold duhamelTerm
      refine intervalIntegral.integral_congr fun σ _ => ?_
      refine congrArg _ (funext fun z => ?_)
      simp only [lvFv, lvF]
      ring

/-! ## Existence -/

/-- **Existence of mild solutions.** For `d > 0`, `r, a, b ≥ 0` and measurable data
`0 ≤ u₀, v₀ ≤ K`, the Lotka–Volterra competition system has a solution `(u, v)` in the class
`IsLVMild`, with `u, v ≤ max K 1` for `t > 0`. -/
theorem exists_isLVMild {d r a b K : ℝ} (hd : 0 < d) (hr : 0 ≤ r) (ha : 0 ≤ a)
    (hb : 0 ≤ b) {u₀ v₀ : ℝ → ℝ} (hu₀ : Measurable u₀) (hv₀ : Measurable v₀)
    (hu₀0 : ∀ x, 0 ≤ u₀ x) (hu₀K : ∀ x, u₀ x ≤ K) (hv₀0 : ∀ x, 0 ≤ v₀ x)
    (hv₀K : ∀ x, v₀ x ≤ K) :
    ∃ u v : ℝ × ℝ → ℝ, IsLVMild d r a b u₀ v₀ u v ∧
      ∀ t x, 0 < t → u (t, x) ≤ max K 1 ∧ v (t, x) ≤ max K 1 := by
  set R := max K 1 with hRdef
  have hR : 0 ≤ R := zero_le_one.trans (le_max_right _ _)
  have hmem := fun t x (ht : 0 < t) =>
    lvLim_mem hd hr ha hb hu₀ hv₀ hu₀0 hu₀K hv₀0 hv₀K ht x
  have hUV := lvLim_measurable hd.le hR hr ha hb hu₀ hv₀
  have hDuh := lvLim_duhamel hd.le hR hr ha hb hu₀ hv₀
  set U := lvLimU d r a b R u₀ v₀ with hU
  set V := lvLimV d r a b R u₀ v₀ with hV
  have hcU : ∀ τ z, 0 < τ → clipTo R (U (τ, z)) = U (τ, z) := fun τ z hτ =>
    exClip_of_mem (hmem τ z hτ).1.1 (hmem τ z hτ).1.2
  have hcV : ∀ τ z, 0 < τ → clipTo R (V (τ, z)) = V (τ, z) := fun τ z hτ =>
    exClip_of_mem (hmem τ z hτ).2.1 (hmem τ z hτ).2.2
  refine ⟨U, V, ⟨hUV.1, hUV.2, fun t x ht => ⟨(hmem t x ht).1.1, (hmem t x ht).2.1⟩,
    ⟨R, fun t x ht => ⟨(hmem t x ht).1.2, (hmem t x ht).2.2⟩⟩, fun t x ht => ?_,
    fun t x ht => ?_⟩, fun t x ht => ⟨(hmem t x ht).1.2, (hmem t x ht).2.2⟩⟩
  · rw [(hDuh t x).1, lv_conv_one, lv_duh_one]
    unfold heatConv duhamelTerm
    congr 1
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ => ?_)
    rw [uIoc_of_le ht.le] at hτ
    refine congrArg _ (funext fun z => ?_)
    simp only [lvFu, lvF]
    rw [hcU τ z hτ.1, hcV τ z hτ.1]
    ring
  · rw [(hDuh t x).2]
    unfold lvConv heatConv lvDuh
    congr 1
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ => ?_)
    rw [uIoc_of_le ht.le] at hτ
    refine congrArg _ (funext fun z => ?_)
    simp only [lvFv, lvF]
    rw [hcU τ z hτ.1, hcV τ z hτ.1]
    ring

end ReactionDiffusionLib.Competition.Internal.Cauchy

end
