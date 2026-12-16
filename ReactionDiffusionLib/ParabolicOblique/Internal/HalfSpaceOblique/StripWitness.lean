/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.StripCond
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.ObliqueAssembly

/-!
# The averaged boundary condition for a directional derivative

Our own lemma (Step 2 (b) of the oblique model). Let `v_m` be `C^{1,2}` witnesses on the whole
space (Krylov's `IsC12BarWitness univ`) whose first and second derivatives converge in
`L_p(Q)`, `Q = {x^k > 0}`, to `ux`, `uxx`, and assume that the directional derivative
`D_ℓ v_m = ℓ^i D_i v_m` vanishes on `{x^k = 0}` for every `m`. Then `D_ℓ u = ℓ^i ux_i` satisfies
the averaged boundary condition of `integral_adjOp_eq_zero_of_strip`
(`tendsto_strip_dir_of_witness`).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open scoped ENNReal

variable {d : ℕ}

/-- `L_p` convergence of linear combinations. -/
theorem tendsto_eLpNorm_sum_const_mul {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℝ≥0∞} (hp : 1 ≤ p) (s : Finset ι) (c : ι → ℂ) {f : ℕ → ι → X → ℂ} {g : ι → X → ℂ}
    (hlim : ∀ i, Tendsto (fun m => eLpNorm (f m i - g i) p μ) atTop (𝓝 0)) :
    Tendsto (fun m => eLpNorm ((fun x => ∑ i ∈ s, c i * f m i x) -
      fun x => ∑ i ∈ s, c i * g i x) p μ) atTop (𝓝 0) := by
  have hle : ∀ m, eLpNorm ((fun x => ∑ i ∈ s, c i * f m i x) - fun x => ∑ i ∈ s, c i * g i x)
      p μ ≤ ∑ i ∈ s, ‖c i‖ₑ * eLpNorm (f m i - g i) p μ := fun m => by
    have e : ((fun x => ∑ i ∈ s, c i * f m i x) - fun x => ∑ i ∈ s, c i * g i x) =
        fun x => ∑ i ∈ s, c i * (f m i - g i) x := by
      funext x; simp [Finset.sum_sub_distrib, mul_sub]
    rw [e]
    exact eLpNorm_sum_const_mul_le hp s c (fun i => f m i - g i)
  have ht : Tendsto (fun m => ∑ i ∈ s, ‖c i‖ₑ * eLpNorm (f m i - g i) p μ) atTop (𝓝 0) := by
    have := tendsto_finsetSum s fun i _ =>
      ENNReal.Tendsto.const_mul (hlim i) (Or.inr (eNorm_ne_top (x := c i)))
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => zero_le) hle

/-- **The averaged boundary condition for `D_ℓ u`** from witnesses with `D_ℓ v_m = 0` on
`{x^k = 0}`. -/
theorem tendsto_strip_dir_of_witness (k : Fin (d + 1)) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (ℓ : Fin (d + 1) → ℝ) {ux : Fin (d + 1) → ℝ × (Fin (d + 1) → ℝ) → ℂ}
    {uxx : Fin (d + 1) → Fin (d + 1) → ℝ × (Fin (d + 1) → ℝ) → ℂ}
    (hux : ∀ i, MemLp (ux i) p (volume.restrict {x | 0 < x.2 k}))
    (huxx : ∀ i, MemLp (uxx i k) p (volume.restrict {x | 0 < x.2 k}))
    (v vt : ℕ → ℝ × (Fin (d + 1) → ℝ) → ℂ) (vx : ℕ → Fin (d + 1) → ℝ × (Fin (d + 1) → ℝ) → ℂ)
    (vxx : ℕ → Fin (d + 1) → Fin (d + 1) → ℝ × (Fin (d + 1) → ℝ) → ℂ)
    (hw : ∀ m, IsC12BarWitness univ (v m) (vt m) (vx m) (vxx m))
    (hcx : ∀ i, Tendsto (fun m => eLpNorm (vx m i - ux i) p
      (volume.restrict {x | 0 < x.2 k})) atTop (𝓝 0))
    (hcxx : ∀ i, Tendsto (fun m => eLpNorm (vxx m i k - uxx i k) p
      (volume.restrict {x | 0 < x.2 k})) atTop (𝓝 0))
    (h0 : ∀ m (x : ℝ × (Fin (d + 1) → ℝ)), x.2 k = 0 → ∑ i, (ℓ i : ℂ) * vx m i x = 0)
    (K : Set (ℝ × (Fin (d + 1) → ℝ))) (hK : IsCompact K) :
    Tendsto (fun δ : ℝ => δ⁻¹ * ∫ x in {x | 0 < x.2 k} ∩ (K ∩ {x | x.2 k ≤ 2 * δ}),
      ‖∑ i, (ℓ i : ℂ) * ux i x‖) (𝓝[>] 0) (𝓝 0) := by
  have hcont : ∀ {f : ℝ × (Fin (d + 1) → ℝ) → ℂ}, IsBddContExtendsToClosure univ f →
      Continuous f := fun hf => continuousOn_univ.1 hf.2.1
  have hcx' : ∀ m i, Continuous (vx m i) := fun m i => hcont ((hw m).2.2.2.2.2.1 i)
  have hcxx' : ∀ m i, Continuous (vxx m i k) := fun m i => hcont ((hw m).2.2.2.2.2.2 i k)
  refine tendsto_strip_of_approx k hp
    (memLp_finsetSum _ fun i _ => (hux i).const_mul _)
    (memLp_finsetSum _ fun i _ => (huxx i).const_mul _)
    (fun m x => ∑ i, (ℓ i : ℂ) * vx m i x) (fun m x => ∑ i, (ℓ i : ℂ) * vxx m i k x)
    (fun m => continuous_finsetSum _ fun i _ => continuous_const.mul (hcx' m i))
    (fun m => continuous_finsetSum _ fun i _ => continuous_const.mul (hcxx' m i))
    (fun m w => h0 m _ (by simp [sliceIncl]))
    (fun m w r => ?_)
    (tendsto_eLpNorm_sum_const_mul hp _ _ hcx)
    (tendsto_eLpNorm_sum_const_mul hp _ _ hcxx)
    K hK
  have hd : ∀ i, HasDerivAt (fun s => vx m i (sliceIncl k s w)) (vxx m i k (sliceIncl k r w)) r :=
    fun i => by
      have h := (hw m).2.2.1 i k (sliceIncl k r w) (mem_univ _)
      have e : (fun s : ℝ => vx m i ((sliceIncl k r w).1,
          Function.update (sliceIncl k r w).2 k s)) = fun s => vx m i (sliceIncl k s w) := by
        funext s; simp [sliceIncl, Fin.update_insertNth]
      rw [e] at h
      simpa [sliceIncl] using h
  exact HasDerivAt.fun_sum fun i _ => (hd i).const_mul _

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

end
