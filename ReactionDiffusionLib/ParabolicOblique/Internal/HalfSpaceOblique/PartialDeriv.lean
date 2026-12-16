/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Complex.Basic

/-!
# Directional derivatives from continuous partial derivatives in `x`

For `g : ℝ × ℝ^d → ℂ` whose partial derivatives `D_i g` along the coordinate lines of `x`
exist at every point of an open set `Ω` and are continuous on `Ω`, the derivative of `g` along
every spatial direction `w ∈ ℝ^d` exists at every point of `Ω` and equals `∑_i w^i D_i g`
(`hasDerivAt_dir_of_partials`). Consequently, for a matrix `M`, the coordinate partial
derivatives of `g(t, M x)` are `∑_i M^{ij} (D_i g)(t, M x)` (`hasDerivAt_comp_mulVec`).

The proof is the classical telescoping argument: the increment along `w` is split into
increments along the coordinate directions, each controlled by the continuity of the partial
derivative (`isLittleO_sub_sub_deriv`).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

open Filter Topology Asymptotics Set

variable {d : ℕ}

theorem add_smul_single_eq_update (x : Fin d → ℝ) (a : Fin d) (c r : ℝ) :
    x + c • Pi.single a r = Function.update x a (x a + c * r) := by
  ext j
  by_cases hj : j = a
  · subst hj; simp
  · simp [hj]

/-- A one-dimensional mean value estimate with moving base points (a special case of
Mathlib's private `isLittleO_sub_sub_fderiv`, reproved here): if `F s` has derivative
`F' s τ` at `τ` for `(s, τ)` near `(0, u)`, `F'` is continuous at `(0, u)` with value `G`, and
`v s, w s → u`, then `F s (v s) − F s (w s) − (v s − w s) G = o(v s − w s)` as `s → 0`. -/
theorem isLittleO_sub_sub_deriv {F F' : ℝ → ℝ → ℂ} {G : ℂ} {u : ℝ} {v w : ℝ → ℝ}
    (hv : Tendsto v (𝓝 0) (𝓝 u)) (hw : Tendsto w (𝓝 0) (𝓝 u))
    (hd : ∀ᶠ q in 𝓝 ((0 : ℝ), u), HasDerivAt (F q.1) (F' q.1 q.2) q.2)
    (hc : Tendsto (fun q : ℝ × ℝ => F' q.1 q.2) (𝓝 ((0 : ℝ), u)) (𝓝 G)) :
    (fun s => F s (v s) - F s (w s) - (v s - w s) • G) =o[𝓝 0] fun s => v s - w s := by
  rw [isLittleO_iff]
  intro ε hε
  have h1 : ∀ᶠ q in 𝓝 ((0 : ℝ), u),
      HasDerivAt (F q.1) (F' q.1 q.2) q.2 ∧ dist (F' q.1 q.2) G ≤ ε :=
    hd.and (hc.eventually (Metric.closedBall_mem_nhds G hε))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 h1
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ, hv (Metric.ball_mem_nhds u hδ),
    hw (Metric.ball_mem_nhds u hδ)] with s hs1 hs2 hs3
  have hq : ∀ τ ∈ Metric.ball u δ, HasDerivAt (F s) (F' s τ) τ ∧ dist (F' s τ) G ≤ ε :=
    fun τ hτ => hball (s, τ) (by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨hs1, hτ⟩)
  have hder : ∀ τ ∈ Metric.ball u δ, HasDerivWithinAt (fun τ => F s τ - τ • G)
      (F' s τ - G) (Metric.ball u δ) τ := fun τ hτ => by
    have h2 := (hq τ hτ).1.sub ((hasDerivAt_id τ).smul_const G)
    rw [one_smul] at h2
    exact h2.hasDerivWithinAt
  have hb : ∀ τ ∈ Metric.ball u δ, ‖F' s τ - G‖ ≤ ε := fun τ hτ => by
    simpa [dist_eq_norm] using (hq τ hτ).2
  have h3 := (convex_ball u δ).norm_image_sub_le_of_norm_hasDerivWithin_le hder hb hs3 hs2
  calc ‖F s (v s) - F s (w s) - (v s - w s) • G‖ =
        ‖(F s (v s) - v s • G) - (F s (w s) - w s • G)‖ := by rw [sub_smul]; congr 1; abel
    _ ≤ ε * ‖v s - w s‖ := h3

/-- One coordinate step of the telescoping argument. -/
theorem isLittleO_coord_step {Ω : Set (ℝ × (Fin d → ℝ))} (hΩ : IsOpen Ω)
    {g : ℝ × (Fin d → ℝ) → ℂ} {gx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hg : ∀ i, ∀ z ∈ Ω,
      HasDerivAt (fun s : ℝ => g (z.1, Function.update z.2 i s)) (gx i z) (z.2 i))
    (hgc : ∀ i, ContinuousOn (gx i) Ω) {z : ℝ × (Fin d → ℝ)} (hz : z ∈ Ω) (a : Fin d)
    {P : ℝ → Fin d → ℝ} (hP : Continuous P) (hP0 : P 0 = z.2) (c : ℝ) :
    (fun s : ℝ => g (z.1, Function.update (P s) a (P s a + s * c)) - g (z.1, P s) -
      (s * c) • gx a z) =o[𝓝 0] fun s => s := by
  set Ψ : ℝ × ℝ → ℝ × (Fin d → ℝ) := fun q => (z.1, Function.update (P q.1) a q.2) with hΨ
  have hΨc : Continuous Ψ :=
    continuous_const.prodMk ((hP.comp continuous_fst).update a continuous_snd)
  have hΨ0 : Ψ (0, z.2 a) = z := by simp [hΨ, hP0]
  have hev : ∀ᶠ q in 𝓝 ((0 : ℝ), z.2 a), Ψ q ∈ Ω :=
    hΨc.continuousAt.preimage_mem_nhds (by rw [hΨ0]; exact hΩ.mem_nhds hz)
  have key := isLittleO_sub_sub_deriv (u := z.2 a)
    (v := fun s : ℝ => P s a + s * c) (w := fun s : ℝ => P s a)
    (F := fun s τ => g (Ψ (s, τ))) (F' := fun s τ => gx a (Ψ (s, τ))) (G := gx a z)
    (by
      have h1 : Tendsto (fun s : ℝ => P s a + s * c) (𝓝 0) (𝓝 (P 0 a + 0 * c)) :=
        (((continuous_apply a).comp hP).add (continuous_id.mul continuous_const)).tendsto 0
      simpa [hP0] using h1)
    (by
      have h1 : Tendsto (fun s : ℝ => P s a) (𝓝 0) (𝓝 (P 0 a)) :=
        ((continuous_apply a).comp hP).tendsto 0
      simpa [hP0] using h1)
    (by
      filter_upwards [hev] with q hq
      simpa [hΨ] using hg a _ hq)
    (by
      have hc : ContinuousAt (fun q => gx a (Ψ q)) ((0 : ℝ), z.2 a) := by
        refine ContinuousAt.comp (f := Ψ) (g := gx a) ?_ hΨc.continuousAt
        rw [hΨ0]
        exact (hgc a).continuousAt (hΩ.mem_nhds hz)
      have h2 := hc.tendsto
      rw [hΨ0] at h2
      exact h2)
  have hbig : (fun s : ℝ => P s a + s * c - P s a) =O[𝓝 0] fun s : ℝ => s := by
    refine IsBigO.of_bound |c| (Eventually.of_forall fun s => ?_)
    simp [mul_comm]
  refine (key.trans_isBigO hbig).congr_left fun s => ?_
  simp [hΨ, Function.update_eq_self]

/-- The telescoping argument over a finite set `S` of coordinates. -/
theorem isLittleO_dir_finset {Ω : Set (ℝ × (Fin d → ℝ))} (hΩ : IsOpen Ω)
    {g : ℝ × (Fin d → ℝ) → ℂ} {gx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hg : ∀ i, ∀ z ∈ Ω,
      HasDerivAt (fun s : ℝ => g (z.1, Function.update z.2 i s)) (gx i z) (z.2 i))
    (hgc : ∀ i, ContinuousOn (gx i) Ω) {z : ℝ × (Fin d → ℝ)} (hz : z ∈ Ω) (w : Fin d → ℝ)
    (S : Finset (Fin d)) :
    (fun s : ℝ => g (z.1, z.2 + s • ∑ i ∈ S, Pi.single i (w i)) - g z -
      s • ∑ i ∈ S, w i • gx i z) =o[𝓝 0] fun s => s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have hP : Continuous fun s : ℝ => z.2 + s • ∑ i ∈ S, Pi.single i (w i) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have step := isLittleO_coord_step hΩ hg hgc hz a hP (by simp) (w a)
    refine (step.add ih).congr_left fun s => ?_
    have e : z.2 + s • ∑ i ∈ insert a S, Pi.single i (w i) =
        Function.update (z.2 + s • ∑ i ∈ S, Pi.single i (w i)) a
          ((z.2 + s • ∑ i ∈ S, Pi.single i (w i)) a + s * w a) := by
      rw [Finset.sum_insert ha, smul_add,
        show ∀ A B : Fin d → ℝ, z.2 + (A + B) = (z.2 + B) + A from fun A B => by abel,
        add_smul_single_eq_update]
    rw [e, Finset.sum_insert ha, smul_add, mul_smul]
    abel

/-- **Directional derivatives from continuous partials.** If the partial derivatives
`gx i = D_i g` along the coordinate lines of `x` exist in the open set `Ω` and are continuous
on `Ω`, then for `z ∈ Ω` and `w ∈ ℝ^d`, `s ↦ g(t, x + s w)` has derivative `∑_i w^i D_i g(z)`
at `s = 0`. -/
theorem hasDerivAt_dir_of_partials {Ω : Set (ℝ × (Fin d → ℝ))} (hΩ : IsOpen Ω)
    {g : ℝ × (Fin d → ℝ) → ℂ} {gx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hg : ∀ i, ∀ z ∈ Ω,
      HasDerivAt (fun s : ℝ => g (z.1, Function.update z.2 i s)) (gx i z) (z.2 i))
    (hgc : ∀ i, ContinuousOn (gx i) Ω) {z : ℝ × (Fin d → ℝ)} (hz : z ∈ Ω) (w : Fin d → ℝ) :
    HasDerivAt (fun s : ℝ => g (z.1, z.2 + s • w)) (∑ i, w i • gx i z) 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have h := isLittleO_dir_finset hΩ hg hgc hz w Finset.univ
  rw [Finset.univ_sum_single] at h
  refine h.congr_left fun s => ?_
  simp

/-- `M (update x j s) = M x + (s − x_j) M e_j`. -/
theorem mulVec_update (M : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) (j : Fin d) (s : ℝ) :
    M.mulVec (Function.update x j s) = M.mulVec x + (s - x j) • fun i => M i j := by
  have hx : Function.update x j s = x + (Pi.single j (s - x j) : Fin d → ℝ) := by
    ext i
    by_cases hi : i = j
    · subst hi; simp
    · simp [hi]
  rw [hx, Matrix.mulVec_add, Matrix.mulVec_single]
  ext i
  simp [mul_comm]

/-- **Coordinate partials of `g(t, M x)`.** Under the hypotheses of
`hasDerivAt_dir_of_partials`, if `(t, M x) ∈ Ω`, then
`D_j [g(t, M x)] = ∑_i M^{ij} (D_i g)(t, M x)`. -/
theorem hasDerivAt_comp_mulVec {Ω : Set (ℝ × (Fin d → ℝ))} (hΩ : IsOpen Ω)
    {g : ℝ × (Fin d → ℝ) → ℂ} {gx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hg : ∀ i, ∀ z ∈ Ω,
      HasDerivAt (fun s : ℝ => g (z.1, Function.update z.2 i s)) (gx i z) (z.2 i))
    (hgc : ∀ i, ContinuousOn (gx i) Ω) (M : Matrix (Fin d) (Fin d) ℝ)
    {z : ℝ × (Fin d → ℝ)} (hz : (z.1, M.mulVec z.2) ∈ Ω) (j : Fin d) :
    HasDerivAt (fun s : ℝ => g (z.1, M.mulVec (Function.update z.2 j s)))
      (∑ i, (M i j : ℂ) * gx i (z.1, M.mulVec z.2)) (z.2 j) := by
  have h := hasDerivAt_dir_of_partials hΩ hg hgc hz fun i => M i j
  have hs : HasDerivAt (fun s : ℝ => s - z.2 j) 1 (z.2 j) := (hasDerivAt_id _).sub_const _
  have h' : HasDerivAt (fun s : ℝ => g (z.1, M.mulVec z.2 + s • fun i => M i j))
      (∑ i, M i j • gx i (z.1, M.mulVec z.2)) ((fun s : ℝ => s - z.2 j) (z.2 j)) := by
    simpa using h
  have hc := HasDerivAt.scomp (h := fun s : ℝ => s - z.2 j) (z.2 j) h' hs
  simp only [one_smul] at hc
  convert hc using 1
  funext s; simp [Function.comp, mulVec_update]

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

end
