/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LVTravelingWaves.LVWaveEntireDefs
public import ReactionDiffusionLib.LVTravelingWaves.LVAsCoopSys
public import ReactionDiffusionLib.Foundations.StrongMaxPrinCoopSys.ClassicalTranslateDiffHasC21
public import ReactionDiffusionLib.Foundations.HeatKernelDuhamel.SystemTranslatesCompact

/-!
# Entire Lotka–Volterra solutions: cooperative form and limits of translates

* `IsLVC21 d r a b c u v`: `(u, v)` is `C^{2,1}` on `ℝ²` (with named partial derivatives) and
  solves `u_t − u_yy − cu_y = u(1 − u − av)`, `v_t − dv_yy − cv_y = rv(1 − v − bu)`;
  `IsLVEntire.isLVC21`: every `IsLVEntire` solution is one.
* `lvCoopSol u v = (u, 1 − v)`: the solution in the cooperative variables of `LVAsCoopSys`
  (`H = lvH r a b`, diffusion `lvDiffusion d`); `lvCoopSol_isClassicalC12`, `lvCoopSol_eq`: its
  regularity and the equation `W_t = D̃ W_yy + c W_y + H(W)` componentwise.
* `isLVC21_of_coopSol`: back from a classical solution of the cooperative system.
* `exists_tendsto_translates_entire` (parabolic regularity, through `system_compactness`): a
  subsequence of the translates `(u, v)(· + sₙ)` of a bounded entire solution converges pointwise to
  a `C^{2,1}` solution.
-/

public section

namespace ReactionDiffusionLib.Liouville

open Set Filter Topology Comparison LV

/-- `(u, v)` is a `C^{2,1}` solution of the Lotka–Volterra system on `ℝ²`, with the
partial derivatives named. -/
@[expose] def IsLVC21 (d r a b c : ℝ) (u v : ℝ × ℝ → ℝ) : Prop :=
  ∃ ut uy uyy vt vy vyy : ℝ × ℝ → ℝ, HasC21 u ut uy uyy univ ∧ HasC21 v vt vy vyy univ ∧
    (∀ p, ut p - uyy p - c * uy p = u p * (1 - u p - a * v p)) ∧
    ∀ p, vt p - d * vyy p - c * vy p = r * v p * (1 - v p - b * u p)

theorem IsLVEntire.isLVC21 {d r a b c : ℝ} {u v : ℝ × ℝ → ℝ} (h : IsLVEntire d r a b c u v) :
    IsLVC21 d r a b c u v := by
  obtain ⟨hu, hv, heu, hev⟩ := h
  refine ⟨_, _, _, _, _, _, MaxPrin.hasC21_of_classical hu, MaxPrin.hasC21_of_classical hv,
    fun p => ?_, fun p => ?_⟩
  · rw [heu p.1 p.2]; ring
  · rw [hev p.1 p.2]; ring

/-- The solution in the cooperative variables `(u, 1 − v)`. -/
@[expose] def lvCoopSol (u v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Fin 1 ⊕ Fin 1 → ℝ :=
  Sum.elim (fun _ => u p) (fun _ => 1 - v p)

private theorem isClassicalC12_one_sub {f : ℝ × ℝ → ℝ} (h : IsClassicalC12 f) :
    IsClassicalC12 (fun p => 1 - f p) := by
  obtain ⟨hc, ht, hy, hyy, ct, cy, cyy⟩ := h
  have e1 : ∀ t y, deriv (fun s => 1 - f (s, y)) t = -deriv (fun s => f (s, y)) t :=
    fun t y => deriv_const_sub 1
  have e2 : ∀ t, deriv (fun z => 1 - f (t, z)) = fun y => -deriv (fun z => f (t, z)) y :=
    fun t => funext fun y => deriv_const_sub 1
  have e3 : ∀ t y, deriv (deriv (fun z => 1 - f (t, z))) y =
      -deriv (deriv (fun z => f (t, z))) y := fun t y => by rw [e2]; exact deriv.neg
  refine ⟨continuous_const.sub hc, fun t y => (ht t y).const_sub 1,
    fun t y => (hy t y).const_sub 1, fun t y => ?_, ?_, ?_, ?_⟩
  · rw [e2]; exact (hyy t y).neg
  · simp only [e1]; exact ct.neg
  · simp only [e2]; exact cy.neg
  · simp only [e3]; exact cyy.neg

theorem lvCoopSol_isClassicalC12 {d r a b c : ℝ} {u v : ℝ × ℝ → ℝ} (h : IsLVEntire d r a b c u v) :
    ∀ i, IsClassicalC12 (fun p => lvCoopSol u v p i) := by
  intro i
  rcases i with i | i
  · exact h.1
  · exact isClassicalC12_one_sub h.2.1

theorem lvCoopSol_eq {d r a b c : ℝ} {u v : ℝ × ℝ → ℝ} (h : IsLVEntire d r a b c u v) :
    ∀ t y i, deriv (fun s => lvCoopSol u v (s, y) i) t =
      lvDiffusion d i * deriv (deriv (fun z => lvCoopSol u v (t, z) i)) y +
        c * deriv (fun z => lvCoopSol u v (t, z) i) y + lvH r a b (lvCoopSol u v (t, y)) i := by
  obtain ⟨-, -, heu, hev⟩ := h
  intro t y i
  rcases i with i | i
  · simp only [lvCoopSol, Sum.elim_inl, lvDiffusion, lvH_inl, lvF₁Vec, idxU, idxW, Sum.elim_inr]
    rw [heu t y]; ring
  · simp only [lvCoopSol, Sum.elim_inr, lvDiffusion, lvH_inr, lvF₂Vec, idxU, idxW, Sum.elim_inl]
    have e2 : deriv (fun z => 1 - v (t, z)) = fun y => -deriv (fun z => v (t, z)) y :=
      funext fun y => deriv_const_sub 1
    have e3 : deriv (deriv (fun z => 1 - v (t, z))) y = -deriv (deriv (fun z => v (t, z))) y := by
      rw [e2]; exact deriv.neg
    rw [deriv_const_sub, e3, e2, hev t y]
    ring

theorem lvCoopSol_bounded {u v : ℝ × ℝ → ℝ} {M : ℝ} (hu : ∀ p, |u p| ≤ M) (hv : ∀ p, |v p| ≤ M) :
    ∀ p i, |lvCoopSol u v p i| ≤ 1 + M := by
  intro p i
  rcases i with i | i
  · simp only [lvCoopSol, Sum.elim_inl]; have := abs_nonneg (v p); linarith [hu p]
  · simp only [lvCoopSol, Sum.elim_inr]
    calc |1 - v p| ≤ |1| + |v p| := abs_sub _ _
      _ ≤ 1 + M := by rw [abs_one]; linarith [hv p]

theorem lvDiffusion_pos {d : ℝ} (hd : 0 < d) : ∀ i, 0 < lvDiffusion d i := fun i => by
  rcases i with i | i <;> simp [lvDiffusion, hd]

/-- Back from a classical solution of the cooperative system. -/
theorem isLVC21_of_coopSol {d r a b c : ℝ} {W : ℝ × ℝ → Fin 1 ⊕ Fin 1 → ℝ}
    (hcl : ∀ i, IsClassicalC12 (fun p => W p i))
    (heq : ∀ t y i, deriv (fun s => W (s, y) i) t =
      lvDiffusion d i * deriv (deriv (fun z => W (t, z) i)) y + c * deriv (fun z => W (t, z) i) y +
        lvH r a b (W (t, y)) i) :
    IsLVC21 d r a b c (fun p => W p idxU) (fun p => 1 - W p idxW) := by
  have hU := MaxPrin.hasC21_of_classical (hcl idxU)
  have hW := MaxPrin.hasC21_of_classical (hcl idxW)
  have h1 : HasC21 (fun _ : ℝ × ℝ => (1 : ℝ)) (fun _ => 0) (fun _ => 0) (fun _ => 0) univ :=
    ⟨fun _ _ => hasDerivAt_const _ _, fun _ _ => hasDerivAt_const _ _,
      fun _ _ => hasDerivAt_const _ _, continuousOn_const, continuousOn_const,
      continuousOn_const⟩
  refine ⟨_, _, _, _, _, _, hU, MaxPrin.hasC21_sub h1 hW, fun p => ?_, fun p => ?_⟩
  · have h := heq p.1 p.2 idxU
    simp only [lvDiffusion, lvH_inl, lvF₁Vec, idxU, idxW, Sum.elim_inl] at h ⊢
    rw [h]; ring
  · have h := heq p.1 p.2 idxW
    simp only [lvDiffusion, lvH_inr, lvF₂Vec, idxU, idxW, Sum.elim_inr] at h ⊢
    rw [h]; ring

/-- **Compactness**: a subsequence of translates of a
bounded entire solution converges pointwise to a `C^{2,1}` solution of the Lotka–Volterra
system. -/
theorem exists_tendsto_translates_entire {d r a b c M : ℝ} {u v : ℝ × ℝ → ℝ} (hd : 0 < d)
    (h : IsLVEntire d r a b c u v) (hu : ∀ p, |u p| ≤ M) (hv : ∀ p, |v p| ≤ M)
    (s : ℕ → ℝ × ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ U V : ℝ × ℝ → ℝ, IsLVC21 d r a b c U V ∧
      (∀ p, Tendsto (fun n => u (p + s (φ n))) atTop (𝓝 (U p))) ∧
      ∀ p, Tendsto (fun n => v (p + s (φ n))) atTop (𝓝 (V p)) := by
  obtain ⟨φ, hφ, W, hcl, heq, -, hconv⟩ := Heat.system_compactness (lvDiffusion_pos hd)
    (lvH_contDiff r a b) (lvCoopSol_isClassicalC12 h) (lvCoopSol_eq h)
        ⟨1 + M, lvCoopSol_bounded hu hv⟩ s
  have hpt : ∀ p i, Tendsto (fun n => lvCoopSol u v (p + s (φ n)) i) atTop (𝓝 (W p i)) := by
    intro p i
    obtain ⟨j, hj⟩ := Heat.box_mem_nhds p
    exact ((hconv i j).1).tendsto_at (mem_of_mem_nhds hj)
  refine ⟨φ, hφ, _, _, isLVC21_of_coopSol hcl heq, fun p => ?_, fun p => ?_⟩
  · simpa [lvCoopSol] using hpt p idxU
  · have := (hpt p idxW).const_sub 1
    simpa [lvCoopSol] using this

end ReactionDiffusionLib.Liouville
