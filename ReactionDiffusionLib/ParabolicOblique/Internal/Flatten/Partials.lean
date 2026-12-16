/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Complex.Basic

/-!
# Fréchet derivatives from continuous partial derivatives

Flattening layer of the bounded-domain assembly. Krylov's witnesses (`IsC12BarWitness`) carry
only the partial derivatives along the coordinate axes. To compose them with a nonlinear chart
one needs the Fréchet derivative in `x`. The classical fact: if the partial derivatives
`D_i g` exist in an open set `Ω ⊆ ℝ × ℝ^d` and are continuous there, then `g(t, ·)` is
Fréchet differentiable at every point of `Ω` with derivative `h ↦ ∑_i h_i D_i g`
(`hasFDerivAt_of_partials`). The proof telescopes over the coordinates; each step is the
first-order estimate `isLittleO_sub_sub_deriv_filter` (a local form of Mathlib's
`isLittleO_sub_sub_fderiv`).

## References

- W. Rudin, *Principles of Mathematical Analysis*, 3rd ed., McGraw–Hill, 1976, Theorem 9.21.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Flatten

open Filter Topology Asymptotics Set Function

variable {d : ℕ}

/-- `x + single a (h a)` written as an update. -/
theorem add_single_eq_update (x : Fin d → ℝ) (a : Fin d) (c : ℝ) :
    x + (Pi.single a c : Fin d → ℝ) = Function.update x a (x a + c) := by
  ext i
  by_cases hi : i = a
  · subst hi; simp
  · simp [hi]

/-- A one-dimensional mean value estimate with moving base points along a filter `l` (the
pattern of Mathlib's `isLittleO_sub_sub_fderiv`, which is not exported): if `F s` has
derivative `F' s τ` at `τ` for `(s, τ)` near `l × u`, `F' → G` there, and `v s, w s → u`, then
`F s (v s) − F s (w s) − (v s − w s) G = o(v s − w s)` along `l`. -/
theorem isLittleO_sub_sub_deriv_filter {α : Type*} {l : Filter α} {F F' : α → ℝ → ℂ} {G : ℂ}
    {u : ℝ} {v w : α → ℝ} (hv : Tendsto v l (𝓝 u)) (hw : Tendsto w l (𝓝 u))
    (hd : ∀ᶠ q in l ×ˢ 𝓝 u, HasDerivAt (F q.1) (F' q.1 q.2) q.2)
    (hc : Tendsto (fun q : α × ℝ => F' q.1 q.2) (l ×ˢ 𝓝 u) (𝓝 G)) :
    (fun s => F s (v s) - F s (w s) - (v s - w s) • G) =o[l] fun s => v s - w s := by
  rw [isLittleO_iff]
  intro ε hε
  have h1 : ∀ᶠ q in l ×ˢ 𝓝 u, HasDerivAt (F q.1) (F' q.1 q.2) q.2 ∧ dist (F' q.1 q.2) G ≤ ε :=
    hd.and (hc.eventually (Metric.closedBall_mem_nhds G hε))
  obtain ⟨pa, hpa, pb, hpb, hball⟩ := Filter.eventually_prod_iff.1 h1
  obtain ⟨δ, hδ, hδb⟩ := Metric.mem_nhds_iff.1 hpb
  filter_upwards [hpa, hv (Metric.ball_mem_nhds u hδ), hw (Metric.ball_mem_nhds u hδ)] with
    s hs1 hs2 hs3
  have hder : ∀ τ ∈ Metric.ball u δ, HasDerivWithinAt (fun τ => F s τ - τ • G)
      (F' s τ - G) (Metric.ball u δ) τ := fun τ hτ => by
    have h2 := (hball hs1 (hδb hτ)).1.sub ((hasDerivAt_id τ).smul_const G)
    rw [one_smul] at h2
    exact h2.hasDerivWithinAt
  have hb : ∀ τ ∈ Metric.ball u δ, ‖F' s τ - G‖ ≤ ε := fun τ hτ => by
    simpa [dist_eq_norm] using (hball hs1 (hδb hτ)).2
  have h3 := (convex_ball u δ).norm_image_sub_le_of_norm_hasDerivWithin_le hder hb hs3 hs2
  calc ‖F s (v s) - F s (w s) - (v s - w s) • G‖ =
        ‖(F s (v s) - v s • G) - (F s (w s) - w s • G)‖ := by rw [sub_smul]; congr 1; abel
    _ ≤ ε * ‖v s - w s‖ := h3

/-- Telescoping over a finite set `S` of coordinates. -/
theorem isLittleO_partials_finset {Ω : Set (ℝ × (Fin d → ℝ))} (hΩ : IsOpen Ω)
    {g : ℝ × (Fin d → ℝ) → ℂ} {gx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hg : ∀ i, ∀ z ∈ Ω,
      HasDerivAt (fun s : ℝ => g (z.1, Function.update z.2 i s)) (gx i z) (z.2 i))
    (hgc : ∀ i, ContinuousOn (gx i) Ω) {z : ℝ × (Fin d → ℝ)} (hz : z ∈ Ω)
    (S : Finset (Fin d)) :
    (fun h : Fin d → ℝ => g (z.1, z.2 + ∑ i ∈ S, Pi.single i (h i)) - g z -
      ∑ i ∈ S, h i • gx i z) =o[𝓝 0] fun h => h := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    set P : (Fin d → ℝ) → Fin d → ℝ := fun h => z.2 + ∑ i ∈ S, Pi.single i (h i) with hP
    have hPc : Continuous P := continuous_const.add (continuous_finsetSum S fun i _ =>
      (continuous_single i).comp (continuous_apply i))
    have hPa : ∀ h, P h a = z.2 a := fun h => by
      simp only [hP, Pi.add_apply, Finset.sum_apply]
      rw [Finset.sum_eq_zero fun i hi => by
        rw [Pi.single_apply]
        split_ifs with e
        · exact absurd (e ▸ hi) ha
        · rfl, add_zero]
    have hP0 : P 0 = z.2 := by simp [hP]
    -- the map `(h, τ) ↦ (t, P h with coordinate a replaced by τ)`
    set W : (Fin d → ℝ) × ℝ → ℝ × (Fin d → ℝ) := fun q => (z.1, Function.update (P q.1) a q.2)
      with hW
    have hWc : Continuous W :=
      continuous_const.prodMk ((hPc.comp continuous_fst).update a continuous_snd)
    have hW0 : W (0, z.2 a) = z := by
      simp only [hW, hP0, Function.update_eq_self]
    have hev : ∀ᶠ q in 𝓝 (0 : Fin d → ℝ) ×ˢ 𝓝 (z.2 a), W q ∈ Ω := by
      rw [← nhds_prod_eq]
      exact hWc.continuousAt.preimage_mem_nhds (by rw [hW0]; exact hΩ.mem_nhds hz)
    have key := isLittleO_sub_sub_deriv_filter (l := 𝓝 (0 : Fin d → ℝ))
      (u := z.2 a) (v := fun h => z.2 a + h a) (w := fun _ => z.2 a)
      (F := fun h τ => g (W (h, τ))) (F' := fun h τ => gx a (W (h, τ))) (G := gx a z)
      (by
        have h1 : Tendsto (fun h : Fin d → ℝ => z.2 a + h a) (𝓝 0)
            (𝓝 (z.2 a + (0 : Fin d → ℝ) a)) :=
          (continuous_const.add (continuous_apply a)).tendsto 0
        simpa using h1)
      tendsto_const_nhds
      (by
        filter_upwards [hev] with q hq
        have h1 := hg a _ hq
        have e : (fun s : ℝ => g ((W q).1, Function.update (W q).2 a s)) =
            fun s => g (W (q.1, s)) := by
          funext s
          simp [hW]
        rw [e] at h1
        have e2 : (W q).2 a = q.2 := by simp [hW]
        rw [e2] at h1
        exact h1)
      (by
        rw [← nhds_prod_eq]
        have hc : ContinuousAt (fun q => gx a (W q)) ((0 : Fin d → ℝ), z.2 a) := by
          refine ContinuousAt.comp (f := W) (g := gx a) ?_ hWc.continuousAt
          rw [hW0]
          exact (hgc a).continuousAt (hΩ.mem_nhds hz)
        have h2 := hc.tendsto
        rw [hW0] at h2
        exact h2)
    have hbig : (fun h : Fin d → ℝ => z.2 a + h a - z.2 a) =O[𝓝 0] fun h => h := by
      refine IsBigO.of_bound 1 (Eventually.of_forall fun h => ?_)
      simpa using norm_le_pi_norm h a
    refine ((key.trans_isBigO hbig).add ih).congr_left fun h => ?_
    have e : z.2 + ∑ i ∈ insert a S, Pi.single i (h i) =
        Function.update (P h) a (z.2 a + h a) := by
      rw [Finset.sum_insert ha, show ∀ A B : Fin d → ℝ, z.2 + (A + B) = (z.2 + B) + A from
        fun A B => by abel, add_single_eq_update]
      change Function.update (P h) a (P h a + h a) = _
      rw [hPa]
    have e2 : W (h, z.2 a) = (z.1, z.2 + ∑ i ∈ S, Pi.single i (h i)) := by
      simp only [hW]
      rw [Function.update_eq_self_iff.2 (hPa h).symm]
    have e3 : W (h, z.2 a + h a) = (z.1, z.2 + ∑ i ∈ insert a S, Pi.single i (h i)) := by
      simp only [hW]
      rw [e]
    rw [e2, e3]
    simp only [Finset.sum_insert ha]
    simp only [add_sub_cancel_left]
    abel

/-- **Fréchet differentiability from continuous partial derivatives.** If the partial
derivatives `gx i = D_i g` along the coordinate lines of `x` exist in the open set `Ω` and are
continuous on `Ω`, then at every `z ∈ Ω` the map `x ↦ g(t, x)` (`t = z.1`) has Fréchet
derivative `h ↦ ∑_i h_i D_i g(z)`. -/
theorem hasFDerivAt_of_partials {Ω : Set (ℝ × (Fin d → ℝ))} (hΩ : IsOpen Ω)
    {g : ℝ × (Fin d → ℝ) → ℂ} {gx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hg : ∀ i, ∀ z ∈ Ω,
      HasDerivAt (fun s : ℝ => g (z.1, Function.update z.2 i s)) (gx i z) (z.2 i))
    (hgc : ∀ i, ContinuousOn (gx i) Ω) {z : ℝ × (Fin d → ℝ)} (hz : z ∈ Ω) :
    HasFDerivAt (fun x => g (z.1, x))
      (∑ i, (ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ).smulRight (gx i z)) z.2 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have h := isLittleO_partials_finset hΩ hg hgc hz Finset.univ
  refine h.congr_left fun x => ?_
  rw [Finset.univ_sum_single]
  simp

end ReactionDiffusionLib.ParabolicOblique.Flatten

end
