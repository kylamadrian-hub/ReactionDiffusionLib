/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.WeakEq
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Testing a weak equation on the half-space with functions that vanish on the boundary

Our own lemma (Step 2 (b) of the oblique model). Let `Q = {x^k > 0}` and let `z ∈ L_p(Q)`,
`p ≥ 1`, satisfy `∫_Q z L*ψ = 0` for every real `ψ ∈ C_0^∞` with support in `Q`
(`L*ψ = −ψ_t + A^{ij} D_{ij} ψ − λψ`, any constant matrix `A`). Assume moreover the boundary
condition in the averaged form
`δ⁻¹ ∫_{Q ∩ K ∩ {x^k ≤ 2δ}} |z| → 0` (`δ ↓ 0`) for every compact `K`
(which holds when `z` vanishes on `{x^k = 0}` in the trace sense). Then `∫_Q z L*φ = 0` for every
real `φ ∈ C_0^∞` vanishing on `{x^k = 0}` (`integral_adjOp_eq_zero_of_strip`).

Proof: `φ e_δ`, `e_δ(x) = η(x^k/δ)` with a smooth cut-off `η` (`0` on `(−∞,1]`, `1` on
`[2,∞)`), is an admissible test function, and `|L*φ − L*(φ e_δ)| ≤ B/δ` on
`K ∩ {0 < x^k ≤ 2δ}` and `0` elsewhere in `Q`, because `|φ| ≤ C x^k`, `|e_δ'| ≤ C/δ`,
`|e_δ''| ≤ C/δ²`.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal ContDiff

variable {n : ℕ}

/-! ### Product rules -/

section Product

variable {f g : ℝ × (Fin n → ℝ) → ℝ}

theorem dT_mul (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (z : ℝ × (Fin n → ℝ)) :
    dT (fun w => f w * g w) z = f z * dT g z + g z * dT f z := by
  simp only [dT]
  rw [fderiv_fun_mul (hf z) (hg z)]
  simp [smul_eq_mul]

theorem dX_mul_fun (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (i : Fin n) :
    dX (fun w => f w * g w) i = fun w => f w * dX g i w + g w * dX f i w := by
  funext z
  simp only [dX]
  rw [fderiv_fun_mul (hf z) (hg z)]
  simp [smul_eq_mul]

theorem differentiable_dX (hf : ContDiff ℝ ∞ f) (i : Fin n) : Differentiable ℝ (dX f i) :=
  ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable (by simp)

theorem dXX_mul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i j : Fin n)
    (z : ℝ × (Fin n → ℝ)) :
    dXX (fun w => f w * g w) i j z =
      f z * dXX g i j z + dX f j z * dX g i z + (g z * dXX f i j z + dX g j z * dX f i z) := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by simp)
  have hg1 : Differentiable ℝ g := hg.differentiable (by simp)
  have hfx := differentiable_dX hf i
  have hgx := differentiable_dX hg i
  have e : dXX (fun w => f w * g w) i j z =
      fderiv ℝ (fun w => f w * dX g i w + g w * dX f i w) z (dirX j) := by
    simp only [dXX]
    rw [dX_mul_fun hf1 hg1 i]
  have h : HasFDerivAt (fun w => f w * dX g i w + g w * dX f i w)
      (f z • fderiv ℝ (dX g i) z + dX g i z • fderiv ℝ f z +
        (g z • fderiv ℝ (dX f i) z + dX f i z • fderiv ℝ g z)) z :=
    ((hf1 z).hasFDerivAt.mul (hgx z).hasFDerivAt).fun_add
      ((hg1 z).hasFDerivAt.mul (hfx z).hasFDerivAt)
  rw [e, h.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  simp only [dXX, dX]
  ring

end Product

/-! ### Functions of `x^k` -/

section Coord

/-- The coordinate `z ↦ z.2 k` as a continuous linear map. -/
noncomputable def coordL (k : Fin n) : ℝ × (Fin n → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ))

theorem coordL_apply (k : Fin n) (z : ℝ × (Fin n → ℝ)) : coordL k z = z.2 k := rfl

theorem fderiv_coord_comp {c : ℝ → ℝ} (hc : Differentiable ℝ c) (k : Fin n)
    (z v : ℝ × (Fin n → ℝ)) :
    fderiv ℝ (fun w : ℝ × (Fin n → ℝ) => c (w.2 k)) z v = deriv c (z.2 k) * v.2 k := by
  have h : HasFDerivAt (fun w : ℝ × (Fin n → ℝ) => c (w.2 k))
      (deriv c (z.2 k) • coordL k) z :=
    (hc (z.2 k)).hasDerivAt.comp_hasFDerivAt z (coordL k).hasFDerivAt
  rw [h.fderiv]
  simp [coordL_apply]

theorem dT_coord {c : ℝ → ℝ} (hc : Differentiable ℝ c) (k : Fin n) :
    dT (fun w : ℝ × (Fin n → ℝ) => c (w.2 k)) = 0 := by
  funext z
  simp only [dT, fderiv_coord_comp hc k, dirT]
  simp

theorem dX_coord {c : ℝ → ℝ} (hc : Differentiable ℝ c) (k i : Fin n) :
    dX (fun w : ℝ × (Fin n → ℝ) => c (w.2 k)) i =
      fun w => deriv c (w.2 k) * (Pi.single i (1 : ℝ) : Fin n → ℝ) k := by
  funext z
  simp only [dX, fderiv_coord_comp hc k, dirX]

theorem dXX_coord {c : ℝ → ℝ} (hc : Differentiable ℝ c) (hc' : Differentiable ℝ (deriv c))
    (k i j : Fin n) (z : ℝ × (Fin n → ℝ)) :
    dXX (fun w : ℝ × (Fin n → ℝ) => c (w.2 k)) i j z =
      deriv (deriv c) (z.2 k) * (Pi.single i (1 : ℝ) : Fin n → ℝ) k *
        (Pi.single j (1 : ℝ) : Fin n → ℝ) k := by
  simp only [dXX, dX_coord hc k i]
  set a := (Pi.single i (1 : ℝ) : Fin n → ℝ) k
  have h2 : Differentiable ℝ fun s => deriv c s * a := hc'.mul_const a
  have e := fderiv_coord_comp h2 k z (dirX j)
  rw [e, deriv_mul_const (hc' _)]
  rfl

end Coord

/-! ### The cut-off -/

/-- `η(s) = 0` for `s ≤ 1`, `η(s) = 1` for `s ≥ 2`, smooth. -/
noncomputable def cutη (s : ℝ) : ℝ := Real.smoothTransition (s - 1)

theorem contDiff_cutη : ContDiff ℝ ∞ cutη :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp (contDiff_id.sub contDiff_const)

theorem cutη_of_le {s : ℝ} (hs : s ≤ 1) : cutη s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem cutη_of_ge {s : ℝ} (hs : 2 ≤ s) : cutη s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem deriv_cutη_eq_zero {s : ℝ} (hs : s < 1 ∨ 2 < s) : deriv cutη s = 0 := by
  rcases hs with hs | hs
  · have h : cutη =ᶠ[𝓝 s] fun _ => 0 :=
      Filter.eventually_of_mem (Iio_mem_nhds hs) fun t ht => cutη_of_le (le_of_lt ht)
    rw [h.deriv_eq]; simp
  · have h : cutη =ᶠ[𝓝 s] fun _ => 1 :=
      Filter.eventually_of_mem (Ioi_mem_nhds hs) fun t ht => cutη_of_ge (le_of_lt ht)
    rw [h.deriv_eq]; simp

theorem deriv2_cutη_eq_zero {s : ℝ} (hs : s < 1 ∨ 2 < s) : deriv (deriv cutη) s = 0 := by
  rcases hs with hs | hs
  · have h : deriv cutη =ᶠ[𝓝 s] fun _ => 0 :=
      Filter.eventually_of_mem (Iio_mem_nhds hs) fun t ht => deriv_cutη_eq_zero (Or.inl ht)
    rw [h.deriv_eq]; simp
  · have h : deriv cutη =ᶠ[𝓝 s] fun _ => 0 :=
      Filter.eventually_of_mem (Ioi_mem_nhds hs) fun t ht => deriv_cutη_eq_zero (Or.inr ht)
    rw [h.deriv_eq]; simp

theorem exists_bound_deriv_cutη : ∃ M : ℝ, ∀ s, |deriv cutη s| ≤ M := by
  have hc : Continuous (deriv cutη) := contDiff_cutη.continuous_deriv (by simp)
  have hs : HasCompactSupport (deriv cutη) := HasCompactSupport.intro (isCompact_Icc (a := 1)
    (b := 2)) fun s hs => deriv_cutη_eq_zero (by
      simp only [mem_Icc, not_and_or, not_le] at hs; exact hs)
  obtain ⟨M, hM⟩ := hc.bounded_above_of_compact_support hs
  exact ⟨M, fun s => by simpa using hM s⟩

theorem exists_bound_deriv2_cutη : ∃ M : ℝ, ∀ s, |deriv (deriv cutη) s| ≤ M := by
  have hc : Continuous (deriv (deriv cutη)) :=
    (contDiff_cutη.iterate_deriv 2).continuous
  have hs : HasCompactSupport (deriv (deriv cutη)) := HasCompactSupport.intro
    (isCompact_Icc (a := 1) (b := 2)) fun s hs => deriv2_cutη_eq_zero (by
      simp only [mem_Icc, not_and_or, not_le] at hs; exact hs)
  obtain ⟨M, hM⟩ := hc.bounded_above_of_compact_support hs
  exact ⟨M, fun s => by simpa using hM s⟩

/-- The rescaled cut-off `s ↦ η(s/δ)`. -/
noncomputable def cutδ (δ : ℝ) (s : ℝ) : ℝ := cutη (s / δ)

theorem contDiff_cutδ (δ : ℝ) : ContDiff ℝ ∞ (cutδ δ) :=
  contDiff_cutη.comp (contDiff_id.div_const δ)

theorem deriv_cutδ (δ : ℝ) : deriv (cutδ δ) = fun s => deriv cutη (s / δ) * δ⁻¹ := by
  funext s
  have h1 : HasDerivAt (fun s : ℝ => s / δ) δ⁻¹ s := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id s).div_const δ
  have h := ((contDiff_cutη.differentiable (by simp)) (s / δ)).hasDerivAt.comp s h1
  exact h.deriv

theorem deriv2_cutδ (δ : ℝ) :
    deriv (deriv (cutδ δ)) = fun s => deriv (deriv cutη) (s / δ) * δ⁻¹ * δ⁻¹ := by
  funext s
  rw [deriv_cutδ]
  have h1 : HasDerivAt (fun s : ℝ => s / δ) δ⁻¹ s := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id s).div_const δ
  have hd : Differentiable ℝ (deriv cutη) :=
    (contDiff_cutη.iterate_deriv 1).differentiable (by simp)
  have h := ((hd (s / δ)).hasDerivAt.comp s h1).mul_const δ⁻¹
  exact h.deriv

/-! ### The main lemma -/

/-- **Testing with functions vanishing on the boundary.** -/
theorem integral_adjOp_eq_zero_of_strip {p : ℝ≥0∞} (hp : 1 ≤ p) (k : Fin n)
    (A : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) {z : ℝ × (Fin n → ℝ) → ℂ}
    (hz : MemLp z p (volume.restrict {x | 0 < x.2 k}))
    (h1 : ∀ ψ : ℝ × (Fin n → ℝ) → ℝ, IsTestR ψ → tsupport ψ ⊆ {x | 0 < x.2 k} →
      ∫ x in {x | 0 < x.2 k}, z x * (adjOp A lam ψ x : ℂ) = 0)
    (h2 : ∀ K : Set (ℝ × (Fin n → ℝ)), IsCompact K →
      Tendsto (fun δ : ℝ => δ⁻¹ * ∫ x in {x | 0 < x.2 k} ∩ (K ∩ {x | x.2 k ≤ 2 * δ}), ‖z x‖)
        (𝓝[>] 0) (𝓝 0))
    {φ : ℝ × (Fin n → ℝ) → ℝ} (hφ : IsTestR φ) (hφ0 : ∀ x, x.2 k = 0 → φ x = 0) :
    ∫ x in {x | 0 < x.2 k}, z x * (adjOp A lam φ x : ℂ) = 0 := by
  set Q : Set (ℝ × (Fin n → ℝ)) := {x | 0 < x.2 k} with hQ
  set K := tsupport φ with hK
  have hKc : IsCompact K := hφ.2
  -- bounds
  have hb : ∀ i, ∃ C : ℝ, ∀ x, |dX φ i x| ≤ C := fun i => by
    obtain ⟨C, hC⟩ := (hφ.dX i).continuous.bounded_above_of_compact_support (hφ.dX i).2
    exact ⟨C, fun x => by simpa using hC x⟩
  choose Ci hCi using hb
  set C1 := ∑ i, |Ci i|
  have hC1 : ∀ i x, |dX φ i x| ≤ C1 := fun i x =>
    (hCi i x).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun j => |Ci j|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ i)))
  have hC1n : 0 ≤ C1 := Finset.sum_nonneg fun j _ => abs_nonneg _
  obtain ⟨C3, hC3⟩ := (IsTestR.adjOp hφ A lam).continuous.bounded_above_of_compact_support
    (IsTestR.adjOp hφ A lam).2
  obtain ⟨M1, hM1⟩ := exists_bound_deriv_cutη
  obtain ⟨M2, hM2⟩ := exists_bound_deriv2_cutη
  set CA := ∑ i, ∑ j, |A i j|
  have hCA : 0 ≤ CA := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  have hM1n : 0 ≤ M1 := (abs_nonneg _).trans (hM1 0)
  have hM2n : 0 ≤ M2 := (abs_nonneg _).trans (hM2 0)
  have hC3n : 0 ≤ C3 := (norm_nonneg _).trans (hC3 0)
  set B := C3 + CA * (2 * C1 * M2 + 2 * C1 * M1)
  -- `|φ x| ≤ C1 x^k`
  have hlin : ∀ x : ℝ × (Fin n → ℝ), 0 ≤ x.2 k → |φ x| ≤ C1 * x.2 k := fun x hx => by
    set g : ℝ → ℝ := fun s => φ (x.1, Function.update x.2 k s)
    have hd : Differentiable ℝ φ := hφ.1.differentiable (by simp)
    have hg : ∀ s ∈ (univ : Set ℝ), HasDerivWithinAt g
        (dX φ k (x.1, Function.update x.2 k s)) univ s := fun s _ => by
      have hl : HasDerivAt (fun r : ℝ => ((x.1, Function.update x.2 k r) : ℝ × (Fin n → ℝ)))
          (dirX k) s :=
        HasDerivAt.prodMk (hasDerivAt_const s x.1) (hasDerivAt_update x.2 k s)
      exact ((hd (x.1, Function.update x.2 k s)).hasFDerivAt.comp_hasDerivAt s hl).hasDerivWithinAt
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg
      (fun s _ => by simpa using hC1 k _) convex_univ (mem_univ 0) (mem_univ (x.2 k))
    have h0 : g 0 = 0 := hφ0 _ (by simp)
    have hx' : g (x.2 k) = φ x := by simp [g]
    rw [h0, hx', sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero,
      abs_of_nonneg hx] at h
    exact h
  -- the key pointwise estimate
  set e : ℝ → ℝ × (Fin n → ℝ) → ℝ := fun δ w => cutδ δ (w.2 k)
  have hcd : ∀ δ, Differentiable ℝ (cutδ δ) := fun δ => (contDiff_cutδ δ).differentiable
    (by simp)
  have hcd' : ∀ δ, Differentiable ℝ (deriv (cutδ δ)) := fun δ =>
    ((contDiff_cutδ δ).iterate_deriv 1).differentiable (by simp)
  have he : ∀ δ, ContDiff ℝ ∞ (e δ) := fun δ =>
    (contDiff_cutδ δ).comp (coordL k).contDiff
  have hψ : ∀ δ, IsTestR fun w => φ w * e δ w := fun δ =>
    ⟨hφ.1.mul (he δ), hφ.2.mono' fun w hw => subset_tsupport φ (left_ne_zero_of_mul hw)⟩
  have hψQ : ∀ δ, 0 < δ → tsupport (fun w => φ w * e δ w) ⊆ Q := fun δ hδ => by
    have hsub : Function.support (fun w => φ w * e δ w) ⊆ {w | δ ≤ w.2 k} := fun w hw => by
      by_contra hlt
      simp only [mem_ofPred_eq, not_le] at hlt
      apply hw
      have : e δ w = 0 := cutη_of_le (by rw [div_le_one hδ]; exact hlt.le)
      simp [this]
    have hcl : IsClosed {w : ℝ × (Fin n → ℝ) | δ ≤ w.2 k} :=
      isClosed_le continuous_const ((continuous_apply k).comp continuous_snd)
    exact (closure_minimal hsub hcl).trans fun w hw => lt_of_lt_of_le hδ hw
  have hpt : ∀ δ, 0 < δ → δ ≤ 1 → ∀ x ∈ Q,
      ‖adjOp A lam φ x - adjOp A lam (fun w => φ w * e δ w) x‖ ≤
        B / δ * (K ∩ {x | x.2 k ≤ 2 * δ}).indicator 1 x := fun δ hδ hδ1 x hx => by
    have hxk : 0 < x.2 k := hx
    by_cases hxK : x ∈ K ∩ {x | x.2 k ≤ 2 * δ}
    · rw [indicator_of_mem hxK, Pi.one_apply, mul_one]
      have hcδ := hcd δ
      -- the difference formula
      have hdiff : adjOp A lam (fun w => φ w * e δ w) x - e δ x * adjOp A lam φ x =
          ∑ i, ∑ j, A i j * (φ x * dXX (e δ) i j x + dX φ j x * dX (e δ) i x +
            dX (e δ) j x * dX φ i x) := by
        simp only [adjOp, dT_mul (hφ.1.differentiable (by simp))
          ((he δ).differentiable (by simp)), dXX_mul hφ.1 (he δ)]
        have hT : dT (e δ) x = 0 := by
          have := congrFun (dT_coord hcδ k) x; simpa [e] using this
        rw [hT]
        have key : ∀ i j, A i j * (φ x * dXX (e δ) i j x + dX φ j x * dX (e δ) i x +
            (e δ x * dXX φ i j x + dX (e δ) j x * dX φ i x)) =
            A i j * (φ x * dXX (e δ) i j x + dX φ j x * dX (e δ) i x +
              dX (e δ) j x * dX φ i x) + e δ x * (A i j * dXX φ i j x) := fun i j => by ring
        simp only [key, Finset.sum_add_distrib, ← Finset.mul_sum]
        ring
      have hdx : ∀ i, |dX (e δ) i x| ≤ M1 / δ := fun i => by
        have h := congrFun (dX_coord hcδ k i) x
        simp only [e] at h ⊢
        rw [h, deriv_cutδ]
        have hs : |(Pi.single i (1 : ℝ) : Fin n → ℝ) k| ≤ 1 := by
          by_cases hik : k = i
          · subst hik; simp
          · simp [hik]
        calc |deriv cutη (x.2 k / δ) * δ⁻¹ * (Pi.single i (1 : ℝ) : Fin n → ℝ) k|
            ≤ M1 * δ⁻¹ * 1 := by
              rw [abs_mul, abs_mul, abs_inv, abs_of_pos hδ]
              gcongr
              exact hM1 _
          _ = M1 / δ := by ring
      have hdxx : ∀ i j, |dXX (e δ) i j x| ≤ M2 / δ / δ := fun i j => by
        have h := dXX_coord hcδ (hcd' δ) k i j x
        simp only [e] at h ⊢
        rw [h, deriv2_cutδ]
        have hs : ∀ i, |(Pi.single i (1 : ℝ) : Fin n → ℝ) k| ≤ 1 := fun i => by
          by_cases hik : k = i
          · subst hik; simp
          · simp [hik]
        calc |deriv (deriv cutη) (x.2 k / δ) * δ⁻¹ * δ⁻¹ * (Pi.single i (1 : ℝ) : Fin n → ℝ) k *
              (Pi.single j (1 : ℝ) : Fin n → ℝ) k|
            ≤ M2 * δ⁻¹ * δ⁻¹ * 1 * 1 := by
              rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_inv, abs_of_pos hδ]
              gcongr
              · exact hM2 _
              · exact hs i
              · exact hs j
          _ = M2 / δ / δ := by ring
      have hφx : |φ x| ≤ C1 * (2 * δ) :=
        (hlin x hxk.le).trans (mul_le_mul_of_nonneg_left hxK.2 hC1n)
      have hterm : ∀ i j, |φ x * dXX (e δ) i j x + dX φ j x * dX (e δ) i x +
          dX (e δ) j x * dX φ i x| ≤ (2 * C1 * M2 + 2 * C1 * M1) / δ := fun i j => by
        have t1 : |φ x * dXX (e δ) i j x| ≤ C1 * (2 * δ) * (M2 / δ / δ) := by
          rw [abs_mul]; exact mul_le_mul hφx (hdxx i j) (abs_nonneg _) (by positivity)
        have t2 : |dX φ j x * dX (e δ) i x| ≤ C1 * (M1 / δ) := by
          rw [abs_mul]; exact mul_le_mul (hC1 j x) (hdx i) (abs_nonneg _) hC1n
        have t3 : |dX (e δ) j x * dX φ i x| ≤ M1 / δ * C1 := by
          rw [abs_mul]; exact mul_le_mul (hdx j) (hC1 i x) (abs_nonneg _) (by positivity)
        calc _ ≤ |φ x * dXX (e δ) i j x| + |dX φ j x * dX (e δ) i x| +
              |dX (e δ) j x * dX φ i x| := abs_add_three _ _ _
          _ ≤ C1 * (2 * δ) * (M2 / δ / δ) + C1 * (M1 / δ) + M1 / δ * C1 := by linarith
          _ = (2 * C1 * M2 + 2 * C1 * M1) / δ := by field_simp; ring
      have hsum : |∑ i, ∑ j, A i j * (φ x * dXX (e δ) i j x + dX φ j x * dX (e δ) i x +
            dX (e δ) j x * dX φ i x)| ≤ CA * ((2 * C1 * M2 + 2 * C1 * M1) / δ) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        simp only [CA, Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hterm i j) (abs_nonneg _)
      have he01 : |1 - e δ x| ≤ 1 := by
        have h0 := Real.smoothTransition.nonneg (x.2 k / δ - 1)
        have h1' := Real.smoothTransition.le_one (x.2 k / δ - 1)
        simp only [e, cutδ, cutη]
        rw [abs_le]; constructor <;> linarith
      have hA3 : |adjOp A lam φ x| ≤ C3 := by simpa using hC3 x
      rw [Real.norm_eq_abs]
      calc |adjOp A lam φ x - adjOp A lam (fun w => φ w * e δ w) x|
          = |(1 - e δ x) * adjOp A lam φ x -
              (adjOp A lam (fun w => φ w * e δ w) x - e δ x * adjOp A lam φ x)| := by
            congr 1; ring
        _ ≤ |(1 - e δ x) * adjOp A lam φ x| +
              |adjOp A lam (fun w => φ w * e δ w) x - e δ x * adjOp A lam φ x| :=
            abs_sub _ _
        _ ≤ 1 * C3 + CA * ((2 * C1 * M2 + 2 * C1 * M1) / δ) := by
            rw [abs_mul, hdiff]
            gcongr
        _ ≤ B / δ := by
            rw [div_eq_mul_inv B, show B = C3 + CA * (2 * C1 * M2 + 2 * C1 * M1) from rfl,
              add_mul]
            have hi : 1 ≤ δ⁻¹ := one_le_inv_iff₀.2 ⟨hδ, hδ1⟩
            have : C3 ≤ C3 * δ⁻¹ := le_mul_of_one_le_right hC3n hi
            rw [div_eq_mul_inv]
            nlinarith
    · rw [indicator_of_notMem hxK, mul_zero]
      simp only [mem_inter_iff, mem_ofPred_eq, not_and_or, not_le] at hxK
      rcases hxK with hxK | hxK
      · -- outside the support of `φ`
        have h0 : adjOp A lam φ x = 0 := by
          by_contra h; exact hxK (support_adjOp_subset A lam φ h)
        have h0' : adjOp A lam (fun w => φ w * e δ w) x = 0 := by
          by_contra h
          have := support_adjOp_subset A lam _ h
          exact hxK ((closure_minimal (fun w hw => subset_tsupport φ (left_ne_zero_of_mul hw))
            (isClosed_tsupport φ)) this)
        simp [h0, h0']
      · -- above the strip, `e_δ = 1` near `x`
        have hev : (fun w => φ w * e δ w) =ᶠ[𝓝 x] φ := by
          have hopen : IsOpen {w : ℝ × (Fin n → ℝ) | 2 * δ < w.2 k} :=
            isOpen_lt continuous_const ((continuous_apply k).comp continuous_snd)
          refine Filter.eventually_of_mem (hopen.mem_nhds hxK) fun w hw => ?_
          have hw' : 2 * δ < w.2 k := hw
          have : e δ w = 1 := cutη_of_ge (by rw [le_div_iff₀ hδ]; linarith)
          simp [this]
        have hadj : adjOp A lam (fun w => φ w * e δ w) x = adjOp A lam φ x := by
          have hT : dT (fun w => φ w * e δ w) x = dT φ x := by
            simp only [dT]; rw [hev.fderiv_eq]
          have hX : ∀ i, dX (fun w => φ w * e δ w) i =ᶠ[𝓝 x] dX φ i := fun i =>
            hev.eventuallyEq_nhds.mono fun w hw => by simp only [dX]; rw [hw.fderiv_eq]
          have hXX : ∀ i j, dXX (fun w => φ w * e δ w) i j x = dXX φ i j x := fun i j => by
            simp only [dXX]; rw [(hX i).fderiv_eq]
          simp only [adjOp, hT, hXX, hev.eq_of_nhds]
        simp [hadj]
  -- integrate
  have hδbound : ∀ δ, 0 < δ → δ ≤ 1 →
      ‖∫ x in Q, z x * (adjOp A lam φ x : ℂ)‖ ≤
        B * (δ⁻¹ * ∫ x in Q ∩ (K ∩ {x | x.2 k ≤ 2 * δ}), ‖z x‖) := fun δ hδ hδ1 => by
    have hS : MeasurableSet (K ∩ {x : ℝ × (Fin n → ℝ) | x.2 k ≤ 2 * δ}) :=
      (isClosed_tsupport φ).measurableSet.inter (measurableSet_le
        ((measurable_pi_apply k).comp measurable_snd) measurable_const)
    have hQm : MeasurableSet Q :=
      measurableSet_lt measurable_const ((measurable_pi_apply k).comp measurable_snd)
    have hzi : ∀ {g : ℝ × (Fin n → ℝ) → ℝ}, IsTestR g →
        Integrable (fun x => z x * (g x : ℂ)) (volume.restrict Q) := fun hg =>
      integrable_mul_test hp hz hg.continuous hg.2
    have hz1 : IntegrableOn (fun x => ‖z x‖) (K ∩ {x | x.2 k ≤ 2 * δ}) (volume.restrict Q) := by
      have hl : LocallyIntegrable z (volume.restrict Q) := hz.locallyIntegrable hp
      exact (hl.integrableOn_isCompact (hKc.inter_right (isClosed_le
        ((continuous_apply k).comp continuous_snd) continuous_const))).norm
    have e0 : ∫ x in Q, z x * (adjOp A lam φ x : ℂ) =
        ∫ x in Q, z x * ((adjOp A lam φ x - adjOp A lam (fun w => φ w * e δ w) x : ℝ) : ℂ) := by
      have h := h1 _ (hψ δ) (hψQ δ hδ)
      rw [← sub_zero (∫ x in Q, z x * (adjOp A lam φ x : ℂ)), ← h,
        ← integral_sub (hzi (IsTestR.adjOp hφ A lam)) (hzi (IsTestR.adjOp (hψ δ) A lam))]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      push_cast; ring
    rw [e0]
    set S := K ∩ {x : ℝ × (Fin n → ℝ) | x.2 k ≤ 2 * δ}
    have hgi : Integrable (fun x => B / δ * S.indicator (fun x => ‖z x‖) x)
        (volume.restrict Q) := ((integrable_indicator_iff hS).2 hz1).const_mul _
    have hle : ‖∫ x in Q, z x *
        ((adjOp A lam φ x - adjOp A lam (fun w => φ w * e δ w) x : ℝ) : ℂ)‖ ≤
        ∫ x in Q, B / δ * S.indicator (fun x => ‖z x‖) x :=
      norm_integral_le_of_norm_le hgi ((ae_restrict_mem hQm).mono fun x hx => by
      rw [norm_mul, Complex.norm_real]
      calc ‖z x‖ * ‖adjOp A lam φ x - adjOp A lam (fun w => φ w * e δ w) x‖
          ≤ ‖z x‖ * (B / δ * S.indicator 1 x) :=
            mul_le_mul_of_nonneg_left (hpt δ hδ hδ1 x hx) (norm_nonneg _)
        _ = B / δ * S.indicator (fun x => ‖z x‖) x := by
            by_cases hxS : x ∈ S
            · simp only [indicator_of_mem hxS, Pi.one_apply]; ring
            · simp only [indicator_of_notMem hxS]; ring)
    refine hle.trans (le_of_eq ?_)
    rw [integral_const_mul, integral_indicator hS, Measure.restrict_restrict hS, inter_comm]
    ring
  -- conclude
  have hlim : Tendsto (fun δ : ℝ => B * (δ⁻¹ * ∫ x in Q ∩ (K ∩ {x | x.2 k ≤ 2 * δ}), ‖z x‖))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (h2 K hKc).const_mul B
  have hev : ∀ᶠ δ : ℝ in 𝓝[>] 0, ‖∫ x in Q, z x * (adjOp A lam φ x : ℂ)‖ ≤
      B * (δ⁻¹ * ∫ x in Q ∩ (K ∩ {x | x.2 k ≤ 2 * δ}), ‖z x‖) :=
    Filter.eventually_of_mem (Ioc_mem_nhdsGT zero_lt_one) fun δ hδ => hδbound δ hδ.1 hδ.2
  have h0 := ge_of_tendsto hlim hev
  exact norm_le_zero_iff.1 h0

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

end
