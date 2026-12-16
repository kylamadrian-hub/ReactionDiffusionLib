/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.ReflectApprox
public import ReactionDiffusionLib.Krylov.Internal.Ch02.DensityW12p

/-!
# First-order `C_c^∞` density on the half-cylinder

Density step of the boundary-straightening argument. For `u ∈ W^{1,2}_p(Q)`, `Q = {x_k > 0}`,
`1 ≤ p < ∞`, there are `C^∞` functions with compact support converging to `u` with their spatial
gradients in `L_p(Q)` (`IsW12pSobolev.exists_smooth_seq`), and likewise for `D_j u` with the second
derivatives `D_i D_j u` (`IsW12pSobolev.exists_smooth_seq_dx`). These are exactly the approximants
that Lemma W (`isW01pZero_lipschitz_mul`) consumes. Proof: compactly supported `C^{1,2}`-witnesses
(`IsW12pSobolev.exists_C0_seq`), even reflection and mollification
(`exists_smooth_approx_reflect`), diagonal choice.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening

open MeasureTheory Filter Topology Set Function Metric ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {d : ℕ}

/-- A coordinate-line derivative vanishes where the function vanishes on an open set. -/
theorem lineDeriv_eq_zero_of_far {w : ℝ × (Fin d → ℝ) → ℂ} {wx : ℂ} {R : ℝ}
    (hw : ∀ z, R < |z.1| + ‖z.2‖ → w z = 0) {z : ℝ × (Fin d → ℝ)} (i : Fin d)
    (hz : R < |z.1| + ‖z.2‖)
    (hd : HasDerivAt (fun s => w (z.1, Function.update z.2 i s)) wx (z.2 i)) : wx = 0 := by
  have hU : IsOpen {z : ℝ × (Fin d → ℝ) | R < |z.1| + ‖z.2‖} :=
    isOpen_lt continuous_const (by fun_prop)
  have hc : Continuous fun s : ℝ => ((z.1, Function.update z.2 i s) : ℝ × (Fin d → ℝ)) := by
    fun_prop
  have hmem : ((z.1, Function.update z.2 i (z.2 i)) : ℝ × (Fin d → ℝ)) ∈
      {z : ℝ × (Fin d → ℝ) | R < |z.1| + ‖z.2‖} := by
    rw [Function.update_eq_self]; exact hz
  have hev : (fun s : ℝ => w (z.1, Function.update z.2 i s)) =ᶠ[𝓝 (z.2 i)] fun _ => 0 := by
    have := (hc.tendsto (z.2 i)).eventually (hU.mem_nhds hmem)
    filter_upwards [this] with s hs using hw _ hs
  exact hd.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq hev)

theorem lt_sum_of_lt_norm {R : ℝ} {z : ℝ × (Fin d → ℝ)} (hz : R < ‖z‖) :
    R < |z.1| + ‖z.2‖ := by
  rw [Prod.norm_def, Real.norm_eq_abs] at hz
  rcases le_total |z.1| ‖z.2‖ with h | h
  · rw [max_eq_right h] at hz; linarith [abs_nonneg z.1]
  · rw [max_eq_left h] at hz; linarith [norm_nonneg z.2]

/-- **Diagonal smoothing.** -/
theorem exists_smooth_seq_of_C1bar {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {k : Fin d}
    {w : ℝ × (Fin d → ℝ) → ℂ} {wx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {v : ℕ → ℝ × (Fin d → ℝ) → ℂ} {vx : ℕ → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hv : ∀ n, IsBddContExtendsToClosure (halfCyl k) (v n))
    (hvx : ∀ n i, IsBddContExtendsToClosure (halfCyl k) (vx n i))
    (hder : ∀ n i, ∀ z ∈ halfCyl k, HasDerivAt (fun s => v n (z.1, Function.update z.2 i s))
      (vx n i z) (z.2 i))
    (hR : ∀ n, ∃ R, ∀ z ∈ halfCyl k, R < ‖z‖ → v n z = 0)
    (hc : Tendsto (fun n => eLpNorm (v n - w) p (volume.restrict (halfCyl k))) atTop (𝓝 0))
    (hcx : ∀ i, Tendsto (fun n => eLpNorm (vx n i - wx i) p (volume.restrict (halfCyl k)))
      atTop (𝓝 0)) :
    ∃ φ : ℕ → ℝ × (Fin d → ℝ) → ℂ, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n) ∧ HasCompactSupport (φ n)) ∧
      Tendsto (fun n => eLpNorm (φ n - w) p (volume.restrict (halfCyl k))) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun n => eLpNorm (fun z => fderiv ℝ (φ n) z (0, Pi.single i 1) - wx i z) p
        (volume.restrict (halfCyl k))) atTop (𝓝 0) := by
  have hpos : ∀ n : ℕ, 0 < (n : ℝ≥0∞)⁻¹ := fun n => ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n)
  have happ := fun n => (exists_smooth_approx_reflect hp1 hp (hv n) (hvx n) (hder n)
    (hR n).choose_spec (hpos n))
  choose φ hφs hφc hφ1 hφ2 using happ
  refine ⟨φ, fun n => ⟨hφs n, hφc n⟩, ?_, fun i => ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.tendsto_inv_nat_nhds_zero.add hc) (fun n => bot_le) fun n => ?_
    calc eLpNorm (φ n - w) p (volume.restrict (halfCyl k))
        = eLpNorm ((φ n - v n) + (v n - w)) p (volume.restrict (halfCyl k)) := by
          rw [sub_add_sub_cancel]
      _ ≤ _ := eLpNorm_add_le hp1
      _ ≤ _ := add_le_add (hφ1 n) le_rfl
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.tendsto_inv_nat_nhds_zero.add (hcx i)) (fun n => bot_le)
      fun n => ?_
    calc eLpNorm (fun z => fderiv ℝ (φ n) z (0, Pi.single i 1) - wx i z) p
          (volume.restrict (halfCyl k))
        = eLpNorm ((fun z => fderiv ℝ (φ n) z (dirX i) - vx n i z) + (vx n i - wx i)) p
          (volume.restrict (halfCyl k)) := by
          congr 1; funext z; simp [dirX]
      _ ≤ _ := eLpNorm_add_le hp1
      _ ≤ _ := add_le_add (hφ2 n i) le_rfl

/-- **First-order density for `u`.** -/
theorem IsW12pSobolev.exists_smooth_seq {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {k : Fin d}
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p (halfCyl k) u ut ux uxx) :
    ∃ φ : ℕ → ℝ × (Fin d → ℝ) → ℂ, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n) ∧ HasCompactSupport (φ n)) ∧
      Tendsto (fun n => eLpNorm (φ n - u) p (volume.restrict (halfCyl k))) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun n => eLpNorm (fun z => fderiv ℝ (φ n) z (0, Pi.single i 1) - ux i z) p
        (volume.restrict (halfCyl k))) atTop (𝓝 0) := by
  obtain ⟨v, vt, vx, vxx, hW, hR, -, hlim⟩ := hu.exists_C0_seq hp1 hp
  have sq : ∀ {e : ℕ → ℝ≥0∞}, (∀ n, e n ≤ w12pNorm p (halfCyl k) (v n - u) (vt n - ut)
      (vx n - ux) (vxx n - uxx)) → Tendsto e atTop (𝓝 0) := fun he =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) he
  refine exists_smooth_seq_of_C1bar hp1 hp (v := v) (vx := vx) (fun n => (hW n).2.2.2.1)
    (fun n i => (hW n).2.2.2.2.2.1 i) (fun n => (hW n).2.1)
    (fun n => ⟨(hR n).choose, fun z _ hz => (hR n).choose_spec z (lt_sum_of_lt_norm hz)⟩)
    (sq fun n => (le_w12pNorm (u := v n - u) (ut := vt n - ut) (ux := vx n - ux)
      (uxx := vxx n - uxx)).1)
    (fun i => sq fun n => (le_w12pNorm (u := v n - u) (ut := vt n - ut) (ux := vx n - ux)
      (uxx := vxx n - uxx)).2.2.1 i)

/-- **First-order density for `D_j u`** (with the second derivatives `D_i D_j u`). -/
theorem IsW12pSobolev.exists_smooth_seq_dx {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {k : Fin d}
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p (halfCyl k) u ut ux uxx) (j : Fin d) :
    ∃ φ : ℕ → ℝ × (Fin d → ℝ) → ℂ, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n) ∧ HasCompactSupport (φ n)) ∧
      Tendsto (fun n => eLpNorm (φ n - ux j) p (volume.restrict (halfCyl k))) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun n => eLpNorm (fun z => fderiv ℝ (φ n) z (0, Pi.single i 1) -
        uxx j i z) p (volume.restrict (halfCyl k))) atTop (𝓝 0) := by
  obtain ⟨v, vt, vx, vxx, hW, hR, -, hlim⟩ := hu.exists_C0_seq hp1 hp
  have sq : ∀ {e : ℕ → ℝ≥0∞}, (∀ n, e n ≤ w12pNorm p (halfCyl k) (v n - u) (vt n - ut)
      (vx n - ux) (vxx n - uxx)) → Tendsto e atTop (𝓝 0) := fun he =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) he
  refine exists_smooth_seq_of_C1bar hp1 hp (v := fun n => vx n j) (vx := fun n i => vxx n j i)
    (fun n => (hW n).2.2.2.2.2.1 j) (fun n i => (hW n).2.2.2.2.2.2 j i)
    (fun n i z hz => (hW n).2.2.1 j i z hz) (fun n => ⟨(hR n).choose, fun z hz hzR =>
      lineDeriv_eq_zero_of_far (hR n).choose_spec j (lt_sum_of_lt_norm hzR)
        ((hW n).2.1 j z hz)⟩)
    (sq fun n => (le_w12pNorm (u := v n - u) (ut := vt n - ut) (ux := vx n - ux)
      (uxx := vxx n - uxx)).2.2.1 j)
    (fun i => sq fun n => (le_w12pNorm (u := v n - u) (ut := vt n - ut) (ux := vx n - ux)
      (uxx := vxx n - uxx)).2.2.2 j i)

end ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
