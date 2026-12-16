/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.SmoothApprox
public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.VanishingFactor
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.IsBddContExtendsToClosure
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceNeumann.Doubling

/-!
# First-order smooth approximation on the half-cylinder by even reflection

Density step of the boundary-straightening argument. Let `w` be bounded and continuous on
`Q = {x_k > 0}` with a continuous extension `W` to `Q̄`, with bounded continuous coordinate
derivatives `w_i` on `Q`, vanishing for large `|z|`. The even reflection `W̃ = W ∘ |·|_k` (`absK`)
is continuous, Lipschitz along every space axis (`lip_reflect`), with line derivative
`± W_i ∘ |·|_k` off the null hyperplane `{x_k = 0}`. Mollifying `W̃` (`exists_smooth_approx_lip`)
gives `C^∞` functions with compact support approximating `w` and `w_i` in `L_p(Q)`
(`exists_smooth_approx_reflect`).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening

open MeasureTheory Filter Topology Set Function ContinuousLinearMap Metric
  ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {d : ℕ}

theorem add_smul_dirX (z : ℝ × (Fin d → ℝ)) (i : Fin d) (h : ℝ) :
    z + h • dirX i = (z.1, Function.update z.2 i (z.2 i + h)) := by
  refine Prod.ext (by simp [dirX]) (funext fun j => ?_)
  by_cases hj : j = i
  · subst hj; simp [dirX]
  · simp [dirX, hj]

theorem add_smul_dirX_snd (z : ℝ × (Fin d → ℝ)) (i k : Fin d) (h : ℝ) :
    (z + h • dirX i).2 k = z.2 k + if k = i then h else 0 := by
  rw [add_smul_dirX]
  by_cases hk : k = i
  · subst hk; simp
  · simp [hk]

/-- A coordinate-line derivative as a derivative along `h ↦ z + h e_i` at `0`. -/
theorem hasDerivAt_line_of_coord {g : ℝ × (Fin d → ℝ) → ℂ} {g' : ℂ} {z : ℝ × (Fin d → ℝ)}
    (i : Fin d) (h : HasDerivAt (fun s : ℝ => g (z.1, Function.update z.2 i s)) g' (z.2 i)) :
    HasDerivAt (fun h : ℝ => g (z + h • dirX i)) g' 0 := by
  have h1 : HasDerivAt (fun h : ℝ => z.2 i + h) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (z.2 i)
  have h2 : HasDerivAt (fun s : ℝ => g (z.1, Function.update z.2 i s)) g' (z.2 i + 0) := by
    simpa using h
  have h3 := h2.scomp 0 h1
  simp only [one_smul] at h3
  convert h3 using 1
  funext h
  simp [add_smul_dirX]

theorem mem_halfCyl_iff (k : Fin d) (z : ℝ × (Fin d → ℝ)) : z ∈ halfCyl k ↔ 0 < z.2 k :=
  Iff.rfl

theorem mem_closure_halfCyl {k : Fin d} {z : ℝ × (Fin d → ℝ)} (hz : 0 ≤ z.2 k) :
    z ∈ closure (halfCyl k) := by
  have hc : Continuous fun t : ℝ => z + t • dirX k := by fun_prop
  have h := hc.tendsto 0
  simp only [zero_smul, add_zero] at h
  refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ)) (h.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [mem_halfCyl_iff, add_smul_dirX_snd]
  simp only [ite_true]
  have : (0 : ℝ) < t := ht
  linarith

/-- Derivative along an axis line inside `Q`. -/
theorem hasDerivAt_axis {w : ℝ × (Fin d → ℝ) → ℂ} {wx : ℝ × (Fin d → ℝ) → ℂ} {k i : Fin d}
    (hder : ∀ z ∈ halfCyl k, HasDerivAt (fun s => w (z.1, Function.update z.2 i s)) (wx z)
      (z.2 i)) (q : ℝ × (Fin d → ℝ)) (s₀ : ℝ) (hq : q + s₀ • dirX i ∈ halfCyl k) :
    HasDerivAt (fun s : ℝ => w (q + s • dirX i)) (wx (q + s₀ • dirX i)) s₀ := by
  have h1 := hasDerivAt_line_of_coord i (hder _ hq)
  have h2 : HasDerivAt (fun h : ℝ => w (q + s₀ • dirX i + h • dirX i))
      (wx (q + s₀ • dirX i)) (s₀ - s₀) := by rwa [sub_self]
  have h3 := h2.comp_sub_const s₀ s₀
  convert h3 using 2 with s
  congr 1
  rw [add_assoc, ← add_smul, add_sub_cancel]

/-- **Lipschitz along axes on `Q̄`.** -/
theorem lip_closure {w W : ℝ × (Fin d → ℝ) → ℂ} {wx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {k : Fin d} {B : ℝ}
    (hW : ContinuousOn W (closure (halfCyl k))) (hWw : EqOn W w (halfCyl k))
    (hder : ∀ i, ∀ z ∈ halfCyl k, HasDerivAt (fun s => w (z.1, Function.update z.2 i s))
      (wx i z) (z.2 i))
    (hB : ∀ i, ∀ z ∈ halfCyl k, ‖wx i z‖ ≤ B) (z₀ : ℝ × (Fin d → ℝ)) (i : Fin d) {a b : ℝ}
    (ha : 0 ≤ (z₀ + a • dirX i).2 k) (hb : 0 ≤ (z₀ + b • dirX i).2 k) :
    ‖W (z₀ + a • dirX i) - W (z₀ + b • dirX i)‖ ≤ B * |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [norm_sub_rev, abs_sub_comm]
    exact this hb ha (le_of_not_ge hab)
  rw [add_smul_dirX_snd] at ha hb
  -- shifted points are in `Q`
  have hin : ∀ t : ℝ, 0 < t → ∀ s ∈ Icc a b, z₀ + t • dirX k + s • dirX i ∈ halfCyl k := by
    intro t ht s hs
    rw [mem_halfCyl_iff, add_smul_dirX_snd, add_smul_dirX_snd]
    simp only [ite_true]
    split_ifs at ha hb ⊢ <;> linarith [hs.1, hs.2]
  have hbound : ∀ t : ℝ, 0 < t →
      ‖W (z₀ + t • dirX k + a • dirX i) - W (z₀ + t • dirX k + b • dirX i)‖ ≤ B * |a - b| := by
    intro t ht
    set q := z₀ + t • dirX k
    have hd : ∀ s ∈ Icc a b, HasDerivWithinAt (fun s : ℝ => w (q + s • dirX i))
        (wx i (q + s • dirX i)) (Icc a b) s := fun s hs =>
      (hasDerivAt_axis (hder i) q s (hin t ht s hs)).hasDerivWithinAt
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hd
      (fun s hs => hB i _ (hin t ht s (Ico_subset_Icc_self hs))) b ⟨hab, le_rfl⟩
    rw [hWw (hin t ht a ⟨le_rfl, hab⟩), hWw (hin t ht b ⟨hab, le_rfl⟩), norm_sub_rev,
      abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hab)]
    exact hmvt
  -- limit `t → 0⁺`
  have hlim : ∀ s : ℝ, 0 ≤ (z₀ + s • dirX i).2 k →
      Tendsto (fun t : ℝ => W (z₀ + t • dirX k + s • dirX i)) (𝓝[>] (0 : ℝ))
        (𝓝 (W (z₀ + s • dirX i))) := by
    intro s hs
    have hmem := mem_closure_halfCyl hs
    have hc : Tendsto (fun t : ℝ => z₀ + t • dirX k + s • dirX i) (𝓝[>] (0 : ℝ))
        (𝓝[closure (halfCyl k)] (z₀ + s • dirX i)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have hc : Continuous fun t : ℝ => z₀ + t • dirX k + s • dirX i := by fun_prop
        have := hc.tendsto 0
        simp only [zero_smul, add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        refine mem_closure_halfCyl ?_
        rw [add_smul_dirX_snd, add_smul_dirX_snd] at *
        simp only [ite_true] at *
        have : (0 : ℝ) < t := ht
        split_ifs at hs ⊢ <;> linarith
    exact (hW _ hmem).tendsto.comp hc
  have ha' : 0 ≤ (z₀ + a • dirX i).2 k := by rw [add_smul_dirX_snd]; exact ha
  have hb' : 0 ≤ (z₀ + b • dirX i).2 k := by rw [add_smul_dirX_snd]; exact hb
  refine le_of_tendsto ((hlim a ha').sub (hlim b hb')).norm ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact hbound t ht

/-- `|·|_k : (t, x) ↦ (t, x with x_k replaced by |x_k|)`. -/
def absK (k : Fin d) (z : ℝ × (Fin d → ℝ)) : ℝ × (Fin d → ℝ) :=
  (z.1, Function.update z.2 k |z.2 k|)

theorem continuous_absK (k : Fin d) : Continuous (absK k) := by
  unfold absK
  refine continuous_fst.prodMk (continuous_pi fun j => ?_)
  by_cases hj : j = k
  · subst hj
    simp only [Function.update_self]
    fun_prop
  · simp only [Function.update_apply, hj, ↓reduceIte]
    fun_prop

theorem absK_snd_self (k : Fin d) (z : ℝ × (Fin d → ℝ)) : (absK k z).2 k = |z.2 k| := by
  simp [absK]

theorem absK_of_pos {k : Fin d} {z : ℝ × (Fin d → ℝ)} (hz : 0 < z.2 k) : absK k z = z := by
  refine Prod.ext rfl (funext fun j => ?_)
  by_cases hj : j = k
  · subst hj; simp [absK, abs_of_pos hz]
  · simp [absK, hj]

theorem norm_absK (k : Fin d) (z : ℝ × (Fin d → ℝ)) : ‖absK k z‖ = ‖z‖ := by
  have hc : ∀ j, ‖(absK k z).2 j‖ = ‖z.2 j‖ := fun j => by
    by_cases hj : j = k
    · subst hj; simp [absK]
    · simp [absK, hj]
  have h2 : ‖(absK k z).2‖ = ‖z.2‖ := le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => (hc j).le.trans (norm_le_pi_norm _ j))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => (hc j).ge.trans (norm_le_pi_norm _ j))
  rw [Prod.norm_def, Prod.norm_def, h2]
  rfl

theorem absK_add_smul_of_ne {k i : Fin d} (hik : i ≠ k) (z : ℝ × (Fin d → ℝ)) (h : ℝ) :
    absK k (z + h • dirX i) = absK k z + h • dirX i := by
  rw [add_smul_dirX, add_smul_dirX]
  refine Prod.ext rfl (funext fun j => ?_)
  simp only [absK]
  by_cases hj : j = k
  · subst hj; simp [Function.update_apply, Ne.symm hik]
  · by_cases hji : j = i
    · subst hji; simp [Function.update_apply, hj]
    · simp [Function.update_apply, hj, hji]

theorem absK_add_smul_self (k : Fin d) (z : ℝ × (Fin d → ℝ)) (h : ℝ) :
    absK k (z + h • dirX k) = (z.1, Function.update z.2 k 0) + |z.2 k + h| • dirX k := by
  rw [add_smul_dirX, add_smul_dirX]
  refine Prod.ext rfl (funext fun j => ?_)
  by_cases hj : j = k
  · subst hj; simp [absK]
  · simp [absK, hj]

/-- The even reflection is Lipschitz along every space axis. -/
theorem lip_reflect {w W : ℝ × (Fin d → ℝ) → ℂ} {wx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {k : Fin d} {B : ℝ} (hB0 : 0 ≤ B)
    (hW : ContinuousOn W (closure (halfCyl k))) (hWw : EqOn W w (halfCyl k))
    (hder : ∀ i, ∀ z ∈ halfCyl k, HasDerivAt (fun s => w (z.1, Function.update z.2 i s))
      (wx i z) (z.2 i))
    (hB : ∀ i, ∀ z ∈ halfCyl k, ‖wx i z‖ ≤ B) (i : Fin d) (z : ℝ × (Fin d → ℝ)) (a b : ℝ) :
    ‖W (absK k (z + a • dirX i)) - W (absK k (z + b • dirX i))‖ ≤ B * |a - b| := by
  by_cases hik : i = k
  · subst hik
    rw [absK_add_smul_self, absK_add_smul_self]
    refine (lip_closure hW hWw hder hB _ i ?_ ?_).trans ?_
    · rw [add_smul_dirX_snd]; simp
    · rw [add_smul_dirX_snd]; simp
    · exact mul_le_mul_of_nonneg_left
        ((abs_abs_sub_abs_le_abs_sub _ _).trans (by rw [add_sub_add_left_eq_sub])) hB0
  · rw [absK_add_smul_of_ne hik, absK_add_smul_of_ne hik]
    refine lip_closure hW hWw hder hB _ i ?_ ?_
    · rw [add_smul_dirX_snd, absK_snd_self]; simp [Ne.symm hik]
    · rw [add_smul_dirX_snd, absK_snd_self]; simp [Ne.symm hik]

/-- A function vanishing on `Q ∩ {‖z‖ > R}` has continuous extension vanishing on
`Q̄ ∩ {‖z‖ > R}`. -/
theorem ext_eq_zero_of_far {g G : ℝ × (Fin d → ℝ) → ℂ} {k : Fin d} {R : ℝ}
    (hG : ContinuousOn G (closure (halfCyl k))) (hGg : EqOn G g (halfCyl k))
    (hg : ∀ z ∈ halfCyl k, R < ‖z‖ → g z = 0) {p : ℝ × (Fin d → ℝ)} (hp : 0 ≤ p.2 k)
    (hpR : R < ‖p‖) : G p = 0 := by
  have hc : Continuous fun t : ℝ => p + t • dirX k := by fun_prop
  have h0 : Tendsto (fun t : ℝ => p + t • dirX k) (𝓝[>] (0 : ℝ)) (𝓝 p) := by
    have := hc.tendsto 0
    simp only [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), p + t • dirX k ∈ halfCyl k ∧ R < ‖p + t • dirX k‖ := by
    have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), R < ‖p + t • dirX k‖ :=
      h0.eventually ((isOpen_lt continuous_const continuous_norm).mem_nhds hpR)
    filter_upwards [h1, self_mem_nhdsWithin] with t h1 ht
    refine ⟨?_, h1⟩
    rw [mem_halfCyl_iff, add_smul_dirX_snd]
    simp only [ite_true]
    have : (0 : ℝ) < t := ht
    linarith
  have hlim : Tendsto (fun t : ℝ => G (p + t • dirX k)) (𝓝[>] (0 : ℝ)) (𝓝 (G p)) := by
    refine (hG p (mem_closure_halfCyl hp)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h0, ?_⟩)
    filter_upwards [hev] with t ht using subset_closure ht.1
  have hzero : ∀ᶠ t in 𝓝[>] (0 : ℝ), G (p + t • dirX k) = 0 := by
    filter_upwards [hev] with t ht
    rw [hGg ht.1, hg _ ht.1 ht.2]
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hzero.mono fun t ht => ht.symm))

/-- The line derivative of `W ∘ |·|_k` off the hyperplane `{x_k = 0}`. -/
theorem hasDerivAt_reflect {w W : ℝ × (Fin d → ℝ) → ℂ} {wx WX : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {k : Fin d} (hWw : EqOn W w (halfCyl k)) (hWXw : ∀ i, EqOn (WX i) (wx i) (halfCyl k))
    (hder : ∀ i, ∀ z ∈ halfCyl k, HasDerivAt (fun s => w (z.1, Function.update z.2 i s))
      (wx i z) (z.2 i)) (i : Fin d) {z : ℝ × (Fin d → ℝ)} (hz : z.2 k ≠ 0) :
    HasDerivAt (fun h : ℝ => W (absK k (z + h • dirX i)))
      ((if i = k ∧ z.2 k < 0 then -1 else 1) * WX i (absK k z)) 0 := by
  have hc : Continuous fun h : ℝ => z + h • dirX i := by fun_prop
  rcases lt_or_gt_of_ne hz with hn | hp
  · -- `x_k < 0`: reflected side
    set z' := absK k z
    have hz' : z' ∈ halfCyl k := by
      rw [mem_halfCyl_iff, absK_snd_self]; exact abs_pos.2 hz
    have hnear : ∀ᶠ h in 𝓝 (0 : ℝ), (z + h • dirX i).2 k < 0 := by
      have := (hc.tendsto 0).eventually
        ((isOpen_lt ((continuous_apply k).comp continuous_snd) continuous_const).mem_nhds
          (show (z + (0 : ℝ) • dirX i).2 k < 0 by simpa using hn))
      exact this
    by_cases hik : i = k
    · subst hik
      have hd := hasDerivAt_line_of_coord i (hder i z' hz')
      have hd0 : HasDerivAt (fun h : ℝ => w (z' + h • dirX i)) (wx i z') (-0) := by
        rwa [neg_zero]
      have hd' := hd0.scomp 0 (hasDerivAt_neg (0 : ℝ))
      simp only [neg_one_smul] at hd'
      have heq : (fun h : ℝ => W (absK i (z + h • dirX i))) =ᶠ[𝓝 0]
          (fun h : ℝ => w (z' + h • dirX i)) ∘ fun h => -h := by
        filter_upwards [hnear] with h hh
        have e : absK i (z + h • dirX i) = z' + (-h) • dirX i := by
          rw [absK_add_smul_self]
          simp only [z']
          rw [show absK i z = (z.1, Function.update z.2 i 0) + |z.2 i| • dirX i by
            simpa using absK_add_smul_self i z 0, add_assoc, ← add_smul]
          congr 2
          have : z.2 i + h < 0 := by
            have := add_smul_dirX_snd z i i h; simp only [ite_true] at this; linarith
          rw [abs_of_neg this, abs_of_neg hn]; ring
        simp only [Function.comp_apply]
        rw [e, hWw]
        rw [mem_halfCyl_iff, add_smul_dirX_snd]
        simp only [ite_true]
        rw [absK_snd_self, abs_of_neg hn]
        have : z.2 i + h < 0 := by
          have := add_smul_dirX_snd z i i h; simp only [ite_true] at this; linarith
        linarith
      refine (hd'.congr_of_eventuallyEq heq).congr_deriv ?_
      rw [hWXw i hz']
      simp [hn]
    · have hd := hasDerivAt_line_of_coord i (hder i z' hz')
      have heq : (fun h : ℝ => W (absK k (z + h • dirX i))) =ᶠ[𝓝 0]
          fun h : ℝ => w (z' + h • dirX i) := by
        refine Eventually.of_forall fun h => ?_
        change W (absK k (z + h • dirX i)) = w (z' + h • dirX i)
        rw [absK_add_smul_of_ne hik, hWw]
        rw [mem_halfCyl_iff, add_smul_dirX_snd]
        simp only [Ne.symm hik, ↓reduceIte, add_zero]
        exact hz'
      refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
      rw [hWXw i hz']
      simp [hik]
  · -- `x_k > 0`: inside `Q`
    have hd := hasDerivAt_line_of_coord i (hder i z hp)
    have heq : (fun h : ℝ => W (absK k (z + h • dirX i))) =ᶠ[𝓝 0]
        fun h : ℝ => w (z + h • dirX i) := by
      have := (hc.tendsto 0).eventually ((isOpen_halfCyl k).mem_nhds
        (show z + (0 : ℝ) • dirX i ∈ halfCyl k by rw [zero_smul, add_zero]; exact hp))
      filter_upwards [this] with h hh
      rw [absK_of_pos hh, hWw hh]
    refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
    rw [absK_of_pos hp, hWXw i hp]
    simp [not_lt.2 hp.le]

/-- **First-order smooth approximation on `Q = {x_k > 0}`.** -/
theorem exists_smooth_approx_reflect {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {k : Fin d}
    {w : ℝ × (Fin d → ℝ) → ℂ} {wx : Fin d → ℝ × (Fin d → ℝ) → ℂ} {R : ℝ}
    (hw : IsBddContExtendsToClosure (halfCyl k) w)
    (hwx : ∀ i, IsBddContExtendsToClosure (halfCyl k) (wx i))
    (hder : ∀ i, ∀ z ∈ halfCyl k, HasDerivAt (fun s => w (z.1, Function.update z.2 i s))
      (wx i z) (z.2 i))
    (hR : ∀ z ∈ halfCyl k, R < ‖z‖ → w z = 0) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ ψ : ℝ × (Fin d → ℝ) → ℂ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧
      eLpNorm (ψ - w) p (volume.restrict (halfCyl k)) ≤ δ ∧
      ∀ i, eLpNorm (fun z => fderiv ℝ ψ z (dirX i) - wx i z) p
        (volume.restrict (halfCyl k)) ≤ δ := by
  obtain ⟨-, -, W, hWc, hWw⟩ := hw
  choose hCx _ WX hWXc hWXw using hwx
  choose Cx hCx using hCx
  set Bx : ℝ := ∑ i, max (Cx i) 0
  have hBx0 : 0 ≤ Bx := Finset.sum_nonneg fun i _ => le_max_right _ _
  have hBx : ∀ i, ∀ z ∈ halfCyl k, ‖wx i z‖ ≤ Bx := fun i z hz =>
    (hCx i z hz).trans ((le_max_left _ _).trans
      (Finset.single_le_sum (f := fun i => max (Cx i) 0) (fun i _ => le_max_right _ _)
        (Finset.mem_univ i)))
  -- `wx i` vanishes where `w` does
  have hwx0 : ∀ i, ∀ z ∈ halfCyl k, R < ‖z‖ → wx i z = 0 := by
    intro i z hz hzR
    have hU : IsOpen (halfCyl k ∩ {z : ℝ × (Fin d → ℝ) | R < ‖z‖}) :=
      (isOpen_halfCyl k).inter (isOpen_lt continuous_const continuous_norm)
    have hc : Continuous fun s : ℝ => ((z.1, Function.update z.2 i s) : ℝ × (Fin d → ℝ)) := by
      fun_prop
    have hmem : ((z.1, Function.update z.2 i (z.2 i)) : ℝ × (Fin d → ℝ)) ∈
        halfCyl k ∩ {z | R < ‖z‖} := by
      rw [Function.update_eq_self]; exact ⟨hz, hzR⟩
    have hev : (fun s : ℝ => w (z.1, Function.update z.2 i s)) =ᶠ[𝓝 (z.2 i)] fun _ => 0 := by
      have := (hc.tendsto (z.2 i)).eventually (hU.mem_nhds hmem)
      filter_upwards [this] with s hs using hR _ hs.1 hs.2
    exact (hder i z hz).unique ((hasDerivAt_const _ _).congr_of_eventuallyEq hev)
  have hmemc : ∀ z, absK k z ∈ closure (halfCyl k) := fun z =>
    mem_closure_halfCyl (by rw [absK_snd_self]; exact abs_nonneg _)
  set Wt : ℝ × (Fin d → ℝ) → ℂ := fun z => W (absK k z)
  have hWtc : Continuous Wt := hWc.comp_continuous (continuous_absK k) hmemc
  have hWtR : ∀ z, R < ‖z‖ → Wt z = 0 := fun z hz =>
    ext_eq_zero_of_far hWc hWw hR (by rw [absK_snd_self]; exact abs_nonneg _)
      (by rw [norm_absK]; exact hz)
  set sg : Fin d → ℝ × (Fin d → ℝ) → ℂ := fun i z => if i = k ∧ z.2 k < 0 then -1 else 1
  set G : Fin d → ℝ × (Fin d → ℝ) → ℂ := fun i z => sg i z * WX i (absK k z)
  have hWXtc : ∀ i, Continuous fun z => WX i (absK k z) := fun i =>
    (hWXc i).comp_continuous (continuous_absK k) hmemc
  have hsgm : ∀ i, Measurable (sg i) := fun i => by
    refine Measurable.ite ?_ measurable_const measurable_const
    by_cases hik : i = k
    · simp only [hik, true_and]
      exact measurableSet_lt ((measurable_pi_apply k).comp measurable_snd) measurable_const
    · simp [hik]
  have hGm : ∀ i, Measurable (G i) := fun i => (hsgm i).mul (hWXtc i).measurable
  have hsg1 : ∀ i z, ‖sg i z‖ = 1 := fun i z => by
    simp only [sg]; split_ifs <;> simp
  have hGR : ∀ i z, R < ‖z‖ → G i z = 0 := fun i z hz => by
    simp only [G]
    rw [ext_eq_zero_of_far (hWXc i) (hWXw i) (hwx0 i) (by rw [absK_snd_self]; exact abs_nonneg _)
      (by rw [norm_absK]; exact hz), mul_zero]
  -- bounds
  have hcs : ∀ {f : ℝ × (Fin d → ℝ) → ℂ}, Continuous f → (∀ z, R < ‖z‖ → f z = 0) →
      ∃ C, ∀ z, ‖f z‖ ≤ C := fun hf hfR =>
    hf.bounded_above_of_compact_support (HasCompactSupport.intro (isCompact_closedBall 0 R)
      fun z hz => hfR z (by rw [mem_closedBall, dist_zero_right, not_le] at hz; exact hz))
  obtain ⟨BW, hBW⟩ := hcs hWtc hWtR
  choose BG hBG using fun i => hcs (hWXtc i) fun z hz => by
    rw [ext_eq_zero_of_far (hWXc i) (hWXw i) (hwx0 i)
      (by rw [absK_snd_self]; exact abs_nonneg _) (by rw [norm_absK]; exact hz)]
  set B : ℝ := max BW 0 + ∑ i, max (BG i) 0 + Bx
  have hB0 : 0 ≤ B := add_nonneg (add_nonneg (le_max_right _ _)
    (Finset.sum_nonneg fun i _ => le_max_right _ _)) hBx0
  have hBW' : ∀ z, ‖Wt z‖ ≤ B := fun z => (hBW z).trans (by
    have := Finset.sum_nonneg (s := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
      le_max_right (BG i) 0
    linarith [le_max_left BW 0])
  have hBG' : ∀ i z, ‖G i z‖ ≤ B := fun i z => by
    simp only [G]
    rw [norm_mul, hsg1, one_mul]
    refine (hBG i z).trans ?_
    have h1 : max (BG i) 0 ≤ ∑ i, max (BG i) 0 :=
      Finset.single_le_sum (f := fun i => max (BG i) 0) (fun i _ => le_max_right _ _)
        (Finset.mem_univ i)
    linarith [le_max_left (BG i) 0, le_max_right BW 0]
  have hlip : ∀ i z (h h' : ℝ), ‖Wt (z + h • dirX i) - Wt (z + h' • dirX i)‖ ≤ B * |h - h'| :=
    fun i z h h' => (lip_reflect hBx0 hWc hWw hder hBx i z h h').trans
      (mul_le_mul_of_nonneg_right (by
        have := Finset.sum_nonneg (s := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
          le_max_right (BG i) 0
        linarith [le_max_right BW 0]) (abs_nonneg _))
  have hae : ∀ᵐ z ∂(volume : Measure (ℝ × (Fin d → ℝ))), z.2 k ≠ 0 := by
    have := HalfSpaceNeumann.volume_coord_eq_zero k
    rw [ae_iff]
    simpa using this
  have hderG : ∀ i, ∀ᵐ z ∂(volume : Measure (ℝ × (Fin d → ℝ))),
      HasDerivAt (fun h : ℝ => Wt (z + h • dirX i)) (G i z) 0 := fun i => by
    filter_upwards [hae] with z hz
    exact hasDerivAt_reflect hWw hWXw hder i hz
  -- apply the smoothing lemma to the real and imaginary parts
  obtain ⟨ψ, hψs, hψR, hψ1, hψ2⟩ := exists_smooth_approx_lip hp1 hp (B := B) (R := R)
    (gr := fun z => (Wt z).re) (gi := fun z => (Wt z).im)
    (Gr := fun i z => (G i z).re) (Gi := fun i z => (G i z).im) hB0
    (Complex.continuous_re.comp hWtc) (Complex.continuous_im.comp hWtc)
    (fun z hz => by simp [hWtR z hz]) (fun z hz => by simp [hWtR z hz])
    (fun z => (Complex.abs_re_le_norm _).trans (hBW' z))
    (fun z => (Complex.abs_im_le_norm _).trans (hBW' z))
    (fun i => Complex.measurable_re.comp (hGm i)) (fun i => Complex.measurable_im.comp (hGm i))
    (fun i z => (Complex.abs_re_le_norm _).trans (hBG' i z))
    (fun i z => (Complex.abs_im_le_norm _).trans (hBG' i z))
    (fun i z hz => by simp [hGR i z hz]) (fun i z hz => by simp [hGR i z hz])
    (fun i z h h' => by
      rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans (hlip i z h h'))
    (fun i z h h' => by
      rw [← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans (hlip i z h h'))
    (fun i => by
      filter_upwards [hderG i] with z hz
      exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hz)
    (fun i => by
      filter_upwards [hderG i] with z hz
      exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hz) hδ
  have hWtQ : ∀ z ∈ halfCyl k, (fun z => ((Wt z).re : ℂ) + Complex.I * (Wt z).im) z = w z := by
    intro z hz
    simp only
    rw [mul_comm, Complex.re_add_im]
    simp only [Wt]
    rw [absK_of_pos hz, hWw hz]
  have hGQ : ∀ i, ∀ z ∈ halfCyl k, ((G i z).re : ℂ) + Complex.I * (G i z).im = wx i z := by
    intro i z hz
    rw [mul_comm, Complex.re_add_im]
    have hz' : 0 < z.2 k := hz
    simp only [G, sg, absK_of_pos hz', hWXw i hz, not_lt.2 hz'.le, and_false, ↓reduceIte,
      one_mul]
  refine ⟨ψ, hψs, HasCompactSupport.intro (isCompact_closedBall 0 (R + 2)) fun z hz =>
    hψR z (by rw [mem_closedBall, dist_zero_right, not_le] at hz; exact hz), ?_, fun i => ?_⟩
  · refine le_trans (le_of_eq ?_) ((eLpNorm_mono_measure _
      (Measure.restrict_le_self (s := halfCyl k))).trans hψ1)
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem (isOpen_halfCyl k).measurableSet] with z hz
    simp only [Pi.sub_apply]
    rw [show ((Wt z).re : ℂ) + Complex.I * (Wt z).im = w z from hWtQ z hz]
  · refine le_trans (le_of_eq ?_) ((eLpNorm_mono_measure _
      (Measure.restrict_le_self (s := halfCyl k))).trans
      (hψ2 i))
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem (isOpen_halfCyl k).measurableSet] with z hz
    rw [hGQ i z hz]

end ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
