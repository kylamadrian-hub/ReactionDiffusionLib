/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.DensityW1

/-!
# The Hestenes–Lions reflection across `{x_k = 0}`

Density step of the boundary-straightening argument (second order). For `F` continuous on `Q̄`,
`Q = {x_k > 0}`, and `a + b = 1`, the reflected function (`hext k a b F`)
`F̃(z) = F(z)` for `x_k ≥ 0`, `F̃(z) = a F(z₁) + b F(z_{1/2})` for `x_k < 0`, where
`z_c = (t, x with x_k replaced by −c x_k)` (`reflA k c`), is continuous (`continuous_hext`).
With `(a, b) = (−3, 4)` it matches the value and `D_k` across the boundary (Hestenes/Lions),
so its first derivatives are again of this form with coefficients summing to `1`:
`D_i F̃ = (D_i F)~` with `(a, b)` for `i ≠ k` and the time direction, and with `(−a, −b/2)` for
`i = k` (`hasDerivAt_hext_flat`, `hasDerivAt_hext_normal`, off the null hyperplane).
Lipschitz bounds along the axes pass to `F̃` (`lip_hext_flat`, `lip_hext_normal`).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening

open MeasureTheory Filter Topology Set Function Metric ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {d : ℕ}

/-- `z_c = (t, x with x_k replaced by −c x_k)`. -/
def reflA (k : Fin d) (c : ℝ) (z : ℝ × (Fin d → ℝ)) : ℝ × (Fin d → ℝ) :=
  (z.1, Function.update z.2 k (-c * z.2 k))

/-- The Hestenes–Lions reflection. -/
noncomputable def hext (k : Fin d) (a b : ℂ) (F : ℝ × (Fin d → ℝ) → ℂ)
    (z : ℝ × (Fin d → ℝ)) : ℂ :=
  if 0 ≤ z.2 k then F z else a * F (reflA k 1 z) + b * F (reflA k (1 / 2) z)

theorem continuous_reflA (k : Fin d) (c : ℝ) : Continuous (reflA k c) := by
  unfold reflA
  refine continuous_fst.prodMk (continuous_pi fun j => ?_)
  by_cases hj : j = k
  · subst hj
    simp only [Function.update_self]
    fun_prop
  · simp only [Function.update_apply, hj, ↓reduceIte]
    fun_prop

theorem reflA_snd_self (k : Fin d) (c : ℝ) (z : ℝ × (Fin d → ℝ)) :
    (reflA k c z).2 k = -c * z.2 k := by
  simp [reflA]

theorem reflA_of_zero {k : Fin d} (c : ℝ) {z : ℝ × (Fin d → ℝ)} (hz : z.2 k = 0) :
    reflA k c z = z := by
  refine Prod.ext rfl (funext fun j => ?_)
  by_cases hj : j = k
  · subst hj; simp [reflA, hz]
  · simp [reflA, hj]

theorem reflA_mem_closure {k : Fin d} {c : ℝ} (hc : 0 ≤ c) {z : ℝ × (Fin d → ℝ)}
    (hz : z.2 k ≤ 0) : reflA k c z ∈ closure (halfCyl k) :=
  mem_closure_halfCyl (by rw [reflA_snd_self]; nlinarith)

theorem reflA_mem_halfCyl {k : Fin d} {c : ℝ} (hc : 0 < c) {z : ℝ × (Fin d → ℝ)}
    (hz : z.2 k < 0) : reflA k c z ∈ halfCyl k := by
  rw [mem_halfCyl_iff, reflA_snd_self]; nlinarith

theorem continuous_hext {k : Fin d} {a b : ℂ} (hab : a + b = 1)
    {F : ℝ × (Fin d → ℝ) → ℂ} (hF : ContinuousOn F (closure (halfCyl k))) :
    Continuous (hext k a b F) := by
  have hcl : {z : ℝ × (Fin d → ℝ) | (0 : ℝ) ≤ z.2 k} ⊆ closure (halfCyl k) :=
    fun z hz => mem_closure_halfCyl hz
  refine continuous_if_le continuous_const ((continuous_apply k).comp continuous_snd)
    (hF.mono hcl) ?_ ?_
  · refine (continuousOn_const.mul (hF.comp (continuous_reflA k 1).continuousOn
      fun z hz => reflA_mem_closure zero_le_one hz)).add
      (continuousOn_const.mul (hF.comp (continuous_reflA k (1 / 2)).continuousOn
      fun z hz => reflA_mem_closure (by norm_num) hz))
  · intro z hz
    have hz' : z.2 k = 0 := hz.symm
    simp only [reflA_of_zero _ hz', ← add_mul, hab, one_mul]

theorem reflA_add_smul_of_flat {k : Fin d} (c : ℝ) {w : ℝ × (Fin d → ℝ)} (hw : w.2 k = 0)
    (z : ℝ × (Fin d → ℝ)) (h : ℝ) : reflA k c (z + h • w) = reflA k c z + h • w := by
  refine Prod.ext (by simp [reflA]) (funext fun j => ?_)
  by_cases hj : j = k
  · subst hj; simp [reflA, hw]
  · simp [reflA, hj]

theorem reflA_add_smul_self (k : Fin d) (c : ℝ) (z : ℝ × (Fin d → ℝ)) (h : ℝ) :
    reflA k c (z + h • dirX k) =
      (z.1, Function.update z.2 k 0) + (-c * (z.2 k + h)) • dirX k := by
  rw [add_smul_dirX]
  refine Prod.ext (by simp [reflA, dirX]) (funext fun j => ?_)
  by_cases hj : j = k
  · subst hj; simp [reflA, dirX]
  · simp [reflA, dirX, hj]

theorem dirT_snd (k : Fin d) : (dirT : ℝ × (Fin d → ℝ)).2 k = 0 := by simp [dirT]

theorem dirX_snd_of_ne {k i : Fin d} (hik : i ≠ k) : (dirX i : ℝ × (Fin d → ℝ)).2 k = 0 := by
  simp [dirX, Ne.symm hik]

/-- Lipschitz along a direction parallel to the boundary. -/
theorem lip_hext_flat {k : Fin d} {a b : ℂ} {F : ℝ × (Fin d → ℝ) → ℂ} {L : ℝ} (hL0 : 0 ≤ L)
    {w : ℝ × (Fin d → ℝ)} (hw : w.2 k = 0)
    (hFL : ∀ z₀ (s s' : ℝ), 0 ≤ z₀.2 k → ‖F (z₀ + s • w) - F (z₀ + s' • w)‖ ≤ L * |s - s'|)
    (z : ℝ × (Fin d → ℝ)) (s s' : ℝ) :
    ‖hext k a b F (z + s • w) - hext k a b F (z + s' • w)‖ ≤
      (1 + ‖a‖ + ‖b‖) * L * |s - s'| := by
  have hk : ∀ s : ℝ, (z + s • w).2 k = z.2 k := fun s => by simp [hw]
  have hd : 0 ≤ L * |s - s'| := mul_nonneg hL0 (abs_nonneg _)
  by_cases hz : 0 ≤ z.2 k
  · simp only [hext, hk, hz, ↓reduceIte]
    refine (hFL z s s' hz).trans ?_
    nlinarith [norm_nonneg a, norm_nonneg b]
  · simp only [hext, hk, hz, ↓reduceIte, reflA_add_smul_of_flat _ hw]
    have h1 : 0 ≤ (reflA k 1 z).2 k := by rw [reflA_snd_self]; linarith
    have h2 : 0 ≤ (reflA k (1 / 2) z).2 k := by rw [reflA_snd_self]; linarith
    have e : a * F (reflA k 1 z + s • w) + b * F (reflA k (1 / 2) z + s • w) -
        (a * F (reflA k 1 z + s' • w) + b * F (reflA k (1 / 2) z + s' • w)) =
        a * (F (reflA k 1 z + s • w) - F (reflA k 1 z + s' • w)) +
          b * (F (reflA k (1 / 2) z + s • w) - F (reflA k (1 / 2) z + s' • w)) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have e1 := mul_le_mul_of_nonneg_left (hFL _ s s' h1) (norm_nonneg a)
    have e2 := mul_le_mul_of_nonneg_left (hFL _ s s' h2) (norm_nonneg b)
    nlinarith

/-- Lipschitz along the normal direction `e_k` (the line may cross the boundary). -/
theorem lip_hext_normal {k : Fin d} {a b : ℂ} (hab : a + b = 1) {F : ℝ × (Fin d → ℝ) → ℂ}
    {L : ℝ} (hL0 : 0 ≤ L)
    (hFL : ∀ z₀ (s s' : ℝ), 0 ≤ (z₀ + s • dirX k).2 k → 0 ≤ (z₀ + s' • dirX k).2 k →
      ‖F (z₀ + s • dirX k) - F (z₀ + s' • dirX k)‖ ≤ L * |s - s'|)
    (z : ℝ × (Fin d → ℝ)) (s s' : ℝ) :
    ‖hext k a b F (z + s • dirX k) - hext k a b F (z + s' • dirX k)‖ ≤
      (1 + ‖a‖ + ‖b‖) * L * |s - s'| := by
  set C := (1 + ‖a‖ + ‖b‖) * L
  have hC1 : L ≤ C := by nlinarith [norm_nonneg a, norm_nonneg b]
  have hC0 : 0 ≤ C := hL0.trans hC1
  have hk : ∀ s : ℝ, (z + s • dirX k).2 k = z.2 k + s := fun s => by
    rw [add_smul_dirX_snd]; simp
  set z₀ : ℝ × (Fin d → ℝ) := (z.1, Function.update z.2 k 0)
  have hz₀ : ∀ r : ℝ, (z₀ + r • dirX k).2 k = r := fun r => by
    rw [add_smul_dirX_snd]; simp [z₀]
  -- on the closed lower half the formula holds
  have hlow : ∀ s : ℝ, z.2 k + s ≤ 0 → hext k a b F (z + s • dirX k) =
      a * F (z₀ + (-1 * (z.2 k + s)) • dirX k) +
        b * F (z₀ + (-(1 / 2) * (z.2 k + s)) • dirX k) := by
    intro s hs
    simp only [hext, hk]
    split_ifs with h
    · have h0 : z.2 k + s = 0 := le_antisymm hs h
      have e : ∀ c : ℝ, z₀ + (-c * (z.2 k + s)) • dirX k = z + s • dirX k := fun c => by
        rw [h0, mul_zero, zero_smul, add_zero, add_smul_dirX]
        refine Prod.ext rfl (funext fun j => ?_)
        by_cases hj : j = k
        · subst hj; simp [z₀, ← h0]
        · simp [z₀, hj]
      rw [show (-1 * (z.2 k + s)) = -(1 : ℝ) * (z.2 k + s) by ring, e, e, ← add_mul, hab,
        one_mul]
    · rw [reflA_add_smul_self, reflA_add_smul_self]
  have hupp : ∀ s : ℝ, 0 ≤ z.2 k + s → hext k a b F (z + s • dirX k) = F (z + s • dirX k) := by
    intro s hs; simp [hext, hk, hs]
  -- Lipschitz on each closed half
  have hlowL : ∀ s s' : ℝ, z.2 k + s ≤ 0 → z.2 k + s' ≤ 0 →
      ‖hext k a b F (z + s • dirX k) - hext k a b F (z + s' • dirX k)‖ ≤ C * |s - s'| := by
    intro s s' hs hs'
    rw [hlow s hs, hlow s' hs']
    have e : a * F (z₀ + (-1 * (z.2 k + s)) • dirX k) +
        b * F (z₀ + (-(1 / 2) * (z.2 k + s)) • dirX k) -
        (a * F (z₀ + (-1 * (z.2 k + s')) • dirX k) +
          b * F (z₀ + (-(1 / 2) * (z.2 k + s')) • dirX k)) =
        a * (F (z₀ + (-1 * (z.2 k + s)) • dirX k) - F (z₀ + (-1 * (z.2 k + s')) • dirX k)) +
          b * (F (z₀ + (-(1 / 2) * (z.2 k + s)) • dirX k) -
            F (z₀ + (-(1 / 2) * (z.2 k + s')) • dirX k)) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have e1 := hFL z₀ (-1 * (z.2 k + s)) (-1 * (z.2 k + s'))
      (by rw [hz₀]; linarith) (by rw [hz₀]; linarith)
    have e2 := hFL z₀ (-(1 / 2) * (z.2 k + s)) (-(1 / 2) * (z.2 k + s'))
      (by rw [hz₀]; linarith) (by rw [hz₀]; linarith)
    have a1 : |-1 * (z.2 k + s) - -1 * (z.2 k + s')| = |s - s'| := by
      rw [show -1 * (z.2 k + s) - -1 * (z.2 k + s') = -(s - s') by ring, abs_neg]
    have a2 : |-(1 / 2) * (z.2 k + s) - -(1 / 2) * (z.2 k + s')| = 1 / 2 * |s - s'| := by
      rw [show -(1 / 2) * (z.2 k + s) - -(1 / 2) * (z.2 k + s') = -(1 / 2) * (s - s') by ring,
        abs_mul]; norm_num
    rw [a1] at e1
    rw [a2] at e2
    have b1 := mul_le_mul_of_nonneg_left e1 (norm_nonneg a)
    have b2 := mul_le_mul_of_nonneg_left e2 (norm_nonneg b)
    have hd := abs_nonneg (s - s')
    have hfin : ‖a‖ * (L * |s - s'|) + ‖b‖ * (L * (1 / 2 * |s - s'|)) ≤ C * |s - s'| := by
      simp only [C]
      nlinarith [mul_nonneg hL0 hd, norm_nonneg a, norm_nonneg b,
        mul_nonneg (norm_nonneg b) (mul_nonneg hL0 hd)]
    linarith
  have huppL : ∀ s s' : ℝ, 0 ≤ z.2 k + s → 0 ≤ z.2 k + s' →
      ‖hext k a b F (z + s • dirX k) - hext k a b F (z + s' • dirX k)‖ ≤ C * |s - s'| := by
    intro s s' hs hs'
    rw [hupp s hs, hupp s' hs']
    exact (hFL z s s' (by rw [hk]; exact hs) (by rw [hk]; exact hs')).trans
      (mul_le_mul_of_nonneg_right hC1 (abs_nonneg _))
  -- crossing
  have key : ∀ s s' : ℝ, s ≤ s' →
      ‖hext k a b F (z + s • dirX k) - hext k a b F (z + s' • dirX k)‖ ≤ C * |s - s'| := by
    intro s s' hss
    by_cases h1 : 0 ≤ z.2 k + s
    · exact huppL s s' h1 (by linarith)
    by_cases h2 : z.2 k + s' ≤ 0
    · exact hlowL s s' (by linarith) h2
    rw [not_le] at h1 h2
    set c₀ := -z.2 k
    have t1 := hlowL s c₀ h1.le (by simp [c₀])
    have t2 := huppL c₀ s' (by simp [c₀]) h2.le
    calc _ ≤ ‖hext k a b F (z + s • dirX k) - hext k a b F (z + c₀ • dirX k)‖ +
          ‖hext k a b F (z + c₀ • dirX k) - hext k a b F (z + s' • dirX k)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ C * |s - c₀| + C * |c₀ - s'| := add_le_add t1 t2
      _ = C * |s - s'| := by
          rw [abs_of_nonpos (by simp [c₀]; linarith), abs_of_nonpos (by simp [c₀]; linarith),
            abs_of_nonpos (by linarith)]
          ring
  rcases le_total s s' with h | h
  · exact key s s' h
  · rw [norm_sub_rev, abs_sub_comm]; exact key s' s h

theorem reflA_add_smul_self' (k : Fin d) (c : ℝ) (z : ℝ × (Fin d → ℝ)) (h : ℝ) :
    reflA k c (z + h • dirX k) = reflA k c z + (-c * h) • dirX k := by
  rw [add_smul_dirX, add_smul_dirX]
  refine Prod.ext (by simp [reflA]) (funext fun j => ?_)
  by_cases hj : j = k
  · subst hj; simp [reflA]; ring
  · simp [reflA, hj]

/-- Line derivative of the reflection along a flat direction, off `{x_k = 0}`. -/
theorem hasDerivAt_hext_flat {k : Fin d} {a b : ℂ} {F G : ℝ × (Fin d → ℝ) → ℂ}
    {w : ℝ × (Fin d → ℝ)} (hw : w.2 k = 0)
    (hFd : ∀ z ∈ halfCyl k, HasDerivAt (fun h : ℝ => F (z + h • w)) (G z) 0)
    {z : ℝ × (Fin d → ℝ)} (hz : z.2 k ≠ 0) :
    HasDerivAt (fun h : ℝ => hext k a b F (z + h • w)) (hext k a b G z) 0 := by
  have hk : ∀ s : ℝ, (z + s • w).2 k = z.2 k := fun s => by simp [hw]
  rcases lt_or_gt_of_ne hz with hn | hp
  · have e : (fun h : ℝ => hext k a b F (z + h • w)) =
        fun h => a * F (reflA k 1 z + h • w) + b * F (reflA k (1 / 2) z + h • w) := by
      funext h
      simp only [hext, hk, not_le.2 hn, ↓reduceIte, reflA_add_smul_of_flat _ hw]
    rw [e]
    have hv : hext k a b G z = a * G (reflA k 1 z) + b * G (reflA k (1 / 2) z) := by
      simp [hext, not_le.2 hn]
    rw [hv]
    exact ((hFd _ (reflA_mem_halfCyl one_pos hn)).const_mul a).add
      ((hFd _ (reflA_mem_halfCyl (by norm_num) hn)).const_mul b)
  · have e : (fun h : ℝ => hext k a b F (z + h • w)) = fun h => F (z + h • w) := by
      funext h
      simp [hext, hk, hp.le]
    rw [e, show hext k a b G z = G z by simp [hext, hp.le]]
    exact hFd z hp

/-- Line derivative of the reflection along `e_k`, off `{x_k = 0}`. -/
theorem hasDerivAt_hext_normal {k : Fin d} {a b : ℂ} {F G : ℝ × (Fin d → ℝ) → ℂ}
    (hFd : ∀ z ∈ halfCyl k, HasDerivAt (fun h : ℝ => F (z + h • dirX k)) (G z) 0)
    {z : ℝ × (Fin d → ℝ)} (hz : z.2 k ≠ 0) :
    HasDerivAt (fun h : ℝ => hext k a b F (z + h • dirX k)) (hext k (-a) (-b / 2) G z) 0 := by
  have hk : ∀ s : ℝ, (z + s • dirX k).2 k = z.2 k + s := fun s => by
    rw [add_smul_dirX_snd]; simp
  have hc : Continuous fun h : ℝ => (z + h • dirX k).2 k := by
    simp_rw [hk]; fun_prop
  rcases lt_or_gt_of_ne hz with hn | hp
  · have hev : ∀ᶠ h in 𝓝 (0 : ℝ), (z + h • dirX k).2 k < 0 :=
      (hc.tendsto 0).eventually ((isOpen_lt continuous_id continuous_const).mem_nhds
        (by simpa using hn))
    have e : (fun h : ℝ => hext k a b F (z + h • dirX k)) =ᶠ[𝓝 0]
        fun h => a * F (reflA k 1 z + (-1 * h) • dirX k) +
          b * F (reflA k (1 / 2) z + (-(1 / 2) * h) • dirX k) := by
      filter_upwards [hev] with h hh
      simp only [hext, not_le.2 hh, ↓reduceIte, reflA_add_smul_self']
    have hv : hext k (-a) (-b / 2) G z =
        -a * G (reflA k 1 z) + -b / 2 * G (reflA k (1 / 2) z) := by
      simp [hext, not_le.2 hn]
    rw [hv]
    have d1 : ∀ c : ℝ, 0 < c → HasDerivAt (fun h : ℝ => F (reflA k c z + (-c * h) • dirX k))
        ((-c : ℝ) • G (reflA k c z)) 0 := by
      intro c hc
      have h1 := hFd _ (reflA_mem_halfCyl hc hn)
      have h0 : HasDerivAt (fun r : ℝ => F (reflA k c z + r • dirX k)) (G (reflA k c z))
          (-c * 0) := by simpa using h1
      exact h0.scomp 0 ((hasDerivAt_id (0 : ℝ)).const_mul (-c) |>.congr_deriv (by simp))
    have d := ((d1 1 one_pos).const_mul a).add ((d1 (1 / 2) (by norm_num)).const_mul b)
    refine (d.congr_of_eventuallyEq e).congr_deriv ?_
    simp only [Complex.real_smul]
    push_cast
    ring
  · have hev : ∀ᶠ h in 𝓝 (0 : ℝ), 0 < (z + h • dirX k).2 k :=
      (hc.tendsto 0).eventually ((isOpen_lt continuous_const continuous_id).mem_nhds
        (by simpa using hp))
    have e : (fun h : ℝ => hext k a b F (z + h • dirX k)) =ᶠ[𝓝 0]
        fun h => F (z + h • dirX k) := by
      filter_upwards [hev] with h hh
      simp only [hext, hh.le, ↓reduceIte]
    rw [show hext k (-a) (-b / 2) G z = G z by simp [hext, hp.le]]
    exact (hFd z hp).congr_of_eventuallyEq e

/-- A bound on `Q` passes to `Q̄` for functions continuous on `Q̄`. -/
theorem norm_le_on_closure {k : Fin d} {F : ℝ × (Fin d → ℝ) → ℂ}
    (hF : ContinuousOn F (closure (halfCyl k))) {M : ℝ} (hM : ∀ z ∈ halfCyl k, ‖F z‖ ≤ M)
    {z : ℝ × (Fin d → ℝ)} (hz : z ∈ closure (halfCyl k)) : ‖F z‖ ≤ M := by
  have hne : (𝓝[halfCyl k] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hz
  have h := ((hF z hz).mono subset_closure).tendsto.norm
  exact le_of_tendsto h (eventually_nhdsWithin_of_forall hM)

theorem hext_absK (k : Fin d) (a b : ℂ) (F : ℝ × (Fin d → ℝ) → ℂ) :
    hext k a b F = hext k a b (F ∘ absK k) := by
  funext z
  have h1 : ∀ c : ℝ, 0 ≤ c → z.2 k < 0 → absK k (reflA k c z) = reflA k c z := by
    intro c hc hz
    refine Prod.ext rfl (funext fun j => ?_)
    by_cases hj : j = k
    · subst hj
      rw [absK_snd_self, reflA_snd_self, abs_of_nonneg (by nlinarith)]
    · simp [absK, reflA, hj]
  by_cases hz : 0 ≤ z.2 k
  · have : absK k z = z := by
      refine Prod.ext rfl (funext fun j => ?_)
      by_cases hj : j = k
      · subst hj; simp [absK, abs_of_nonneg hz]
      · simp [absK, hj]
    simp [hext, hz, this]
  · have hz' : z.2 k < 0 := lt_of_not_ge hz
    simp [hext, hz, Function.comp, h1 1 zero_le_one hz', h1 2⁻¹ (by norm_num) hz']

theorem measurable_hext {k : Fin d} (a b : ℂ) {F : ℝ × (Fin d → ℝ) → ℂ}
    (hF : ContinuousOn F (closure (halfCyl k))) : Measurable (hext k a b F) := by
  have hc : Continuous (F ∘ absK k) := hF.comp_continuous (continuous_absK k) fun z =>
    mem_closure_halfCyl (by rw [absK_snd_self]; exact abs_nonneg _)
  rw [hext_absK]
  refine Measurable.ite (measurableSet_le measurable_const
    ((measurable_pi_apply k).comp measurable_snd)) hc.measurable ?_
  exact (measurable_const.mul (hc.measurable.comp (continuous_reflA k 1).measurable)).add
    (measurable_const.mul (hc.measurable.comp (continuous_reflA k (1 / 2)).measurable))

theorem norm_hext_le {k : Fin d} {a b : ℂ} {F : ℝ × (Fin d → ℝ) → ℂ} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z ∈ closure (halfCyl k), ‖F z‖ ≤ M) (z : ℝ × (Fin d → ℝ)) :
    ‖hext k a b F z‖ ≤ (1 + ‖a‖ + ‖b‖) * M := by
  unfold hext
  split_ifs with hz
  · refine (hM z (mem_closure_halfCyl hz)).trans ?_
    nlinarith [norm_nonneg a, norm_nonneg b]
  · have hz' : z.2 k ≤ 0 := (lt_of_not_ge hz).le
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have e1 := mul_le_mul_of_nonneg_left (hM _ (reflA_mem_closure zero_le_one hz')) (norm_nonneg a)
    have e2 := mul_le_mul_of_nonneg_left (hM _ (reflA_mem_closure (c := 1 / 2) (by norm_num) hz'))
      (norm_nonneg b)
    nlinarith

theorem norm_le_two_mul_norm_reflA (k : Fin d) {c : ℝ} (hc : 1 / 2 ≤ c)
    (z : ℝ × (Fin d → ℝ)) : ‖z‖ ≤ 2 * ‖reflA k c z‖ := by
  have hcomp : ∀ j, ‖z.2 j‖ ≤ 2 * ‖(reflA k c z).2 j‖ := by
    intro j
    by_cases hj : j = k
    · subst hj
      simp only [reflA, Function.update_self, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_pos (by linarith : (0 : ℝ) < c)]
      nlinarith [abs_nonneg (z.2 j)]
    · simp only [reflA, Function.update_apply, hj, ↓reduceIte]
      linarith [norm_nonneg (z.2 j)]
  have h2 : ‖z.2‖ ≤ 2 * ‖(reflA k c z).2‖ :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j =>
      (hcomp j).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ j) (by norm_num))
  rw [Prod.norm_def, Prod.norm_def]
  refine max_le ?_ (h2.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)))
  have : ‖z.1‖ = ‖(reflA k c z).1‖ := rfl
  rw [this]
  linarith [le_max_left ‖(reflA k c z).1‖ ‖(reflA k c z).2‖, norm_nonneg (reflA k c z).1]

theorem hext_eq_zero_of_far {k : Fin d} {a b : ℂ} {F : ℝ × (Fin d → ℝ) → ℂ} {R : ℝ}
    (hR : ∀ z ∈ closure (halfCyl k), R < ‖z‖ → F z = 0) {z : ℝ × (Fin d → ℝ)}
    (hz : 2 * |R| < ‖z‖) : hext k a b F z = 0 := by
  have hRz : R < ‖z‖ := by linarith [le_abs_self R, abs_nonneg R]
  unfold hext
  split_ifs with h
  · exact hR z (mem_closure_halfCyl h) hRz
  · have h' : z.2 k ≤ 0 := (lt_of_not_ge h).le
    have e1 := norm_le_two_mul_norm_reflA k (c := 1) (by norm_num) z
    have e2 := norm_le_two_mul_norm_reflA k (c := 1 / 2) le_rfl z
    rw [hR _ (reflA_mem_closure zero_le_one h') (by linarith [le_abs_self R]),
      hR _ (reflA_mem_closure (by norm_num) h') (by linarith [le_abs_self R])]
    simp

end ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
