/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.EllipticOblique.Internal.Existence.AverageLinear
public import ReactionDiffusionLib.EllipticOblique.IsW2pSobolevOn

/-!
# Time averages of `C^{1,2}(Q̄₀)` witnesses are `C^2(Ω̄)` witnesses

Step (i).3 of the derivation (existence part of `elliptic_obliqueRobin_W2p`): for a
`C^{1,2}(Q̄₀)` witness `v` on `Q₀ = (0, ∞) × Ω` (`Ω` bounded and open), the time average
`tavg v (x) = ∫_0^1 e^t v(t, x) dt` is a `C^2(Ω̄)` witness with derivatives `tavg (D_i v)`,
`tavg (D_j D_i v)` (differentiation under the integral sign; the continuous extension to `Ω̄`
is the average of the extension of `v` to `Q̄₀ ⊇ [0, 1] × Ω̄`). Consequently `tavg` maps
`W^{1,2}_p(Q₀)` to `W^2_p(Ω)` (`isW2pSobolevOn_tavg`).

## Main statements

* `isC2BarWitnessOn_tavg`, `isW2pSobolevOn_tavg`.

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  Definitions 1.3.1–1.3.2, 2.2.1.
-/

@[expose] public section

namespace ReactionDiffusionLib.EllipticOblique.Existence

open MeasureTheory Filter Topology Set Metric ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique
open scoped ENNReal

variable {d : ℕ}

theorem mem_Q0_of_mem {Ω : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Ω) {t : ℝ} (ht : 0 < t) :
    ((t, WithLp.ofLp x) : ℝ × (Fin d → ℝ)) ∈ parabolicCyl Ω ((0 : ℝ) : WithBot ℝ) :=
  mem_Q0.2 ⟨ht, by simpa using hx⟩

theorem mem_closure_Q0_of_mem {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure Ω) {t : ℝ} (ht : 0 ≤ t) :
    ((t, WithLp.ofLp x) : ℝ × (Fin d → ℝ)) ∈ closure (parabolicCyl Ω ((0 : ℝ) : WithBot ℝ)) := by
  have hc : Continuous fun q : ℝ × EuclideanSpace ℝ (Fin d) => (q.1, WithLp.ofLp q.2) :=
    continuous_fst.prodMk ((PiLp.continuous_ofLp 2 _).comp continuous_snd)
  have hmem : (t, x) ∈ closure (Ioi (0 : ℝ) ×ˢ Ω) := by
    rw [closure_prod_eq, closure_Ioi]
    exact ⟨ht, hx⟩
  exact map_mem_closure (f := fun q : ℝ × EuclideanSpace ℝ (Fin d) => (q.1, WithLp.ofLp q.2))
    hc hmem fun q (hq : q ∈ Ioi (0 : ℝ) ×ˢ Ω) => mem_Q0_of_mem hq.2 hq.1

theorem integrable_Ioo01_of_bound {f : ℝ → ℂ} (hf : ContinuousOn f (Ioo (0 : ℝ) 1)) {C : ℝ}
    (hC : ∀ t ∈ Ioo (0 : ℝ) 1, ‖f t‖ ≤ C) : Integrable f (volume.restrict (Ioo (0 : ℝ) 1)) :=
  Integrable.of_bound (hf.aestronglyMeasurable measurableSet_Ioo) C
    ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall hC))

theorem norm_exp_mul_le {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {a : ℂ} {C : ℝ} (ha : ‖a‖ ≤ C) :
    ‖(Real.exp t : ℂ) * a‖ ≤ Real.exp 1 * C := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos t).le]
  exact mul_le_mul (Real.exp_le_exp.2 ht.2.le) ha (norm_nonneg _) (Real.exp_pos 1).le

/-- Boundedness of the average. -/
theorem norm_tavg_le {g : ℝ × (Fin d → ℝ) → ℂ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {C : ℝ}
    (hC : ∀ z ∈ parabolicCyl Ω ((0 : ℝ) : WithBot ℝ), ‖g z‖ ≤ C) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Ω) : ‖tavg g x‖ ≤ Real.exp 1 * C := by
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioo (0 : ℝ) 1)
    (f := fun t => (Real.exp t : ℂ) * g (t, WithLp.ofLp x)) (by simp)
    fun t ht => norm_exp_mul_le ht (hC _ (mem_Q0_of_mem hx ht.1))
  exact h.trans (le_of_eq (by simp [Real.volume_real_Ioo]))

theorem ofLp_add_smul_single (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) (σ σ₀ : ℝ) :
    WithLp.ofLp (x + σ • EuclideanSpace.single i (1 : ℝ)) =
      Function.update (WithLp.ofLp (x + σ₀ • EuclideanSpace.single i (1 : ℝ))) i
        (WithLp.ofLp (x + σ₀ • EuclideanSpace.single i (1 : ℝ)) i + (σ - σ₀)) := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj]

/-- **Differentiation of the average along a coordinate line.** -/
theorem hasDerivAt_tavg_line {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {g g' : ℝ × (Fin d → ℝ) → ℂ} (i : Fin d)
    (hd : ∀ z ∈ parabolicCyl Ω ((0 : ℝ) : WithBot ℝ),
      HasDerivAt (fun r : ℝ => g (z.1, Function.update z.2 i r)) (g' z) (z.2 i))
    (hgc : ContinuousOn g (parabolicCyl Ω ((0 : ℝ) : WithBot ℝ)))
    (hg'c : ContinuousOn g' (parabolicCyl Ω ((0 : ℝ) : WithBot ℝ))) {Cg Cg' : ℝ}
    (hCg : ∀ z ∈ parabolicCyl Ω ((0 : ℝ) : WithBot ℝ), ‖g z‖ ≤ Cg)
    (hCg' : ∀ z ∈ parabolicCyl Ω ((0 : ℝ) : WithBot ℝ), ‖g' z‖ ≤ Cg')
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    HasDerivAt (fun s : ℝ => tavg g (x + s • EuclideanSpace.single i (1 : ℝ))) (tavg g' x) 0 := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩ x hx
  set e := EuclideanSpace.single i (1 : ℝ)
  have hmem : ∀ σ ∈ ball (0 : ℝ) r, x + σ • e ∈ Ω := fun σ hσ => hball (by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    simpa [e] using hσ)
  have hcont : ∀ {h : ℝ × (Fin d → ℝ) → ℂ},
      ContinuousOn h (parabolicCyl Ω ((0 : ℝ) : WithBot ℝ)) → ∀ y ∈ Ω,
      ContinuousOn (fun t => (Real.exp t : ℂ) * h (t, WithLp.ofLp y)) (Ioo (0 : ℝ) 1) :=
    fun hc y hy => (Complex.continuous_ofReal.comp Real.continuous_exp).continuousOn.mul
      (hc.comp (continuous_id.prodMk continuous_const).continuousOn
        fun t ht => mem_Q0_of_mem hy ht.1)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioo (0 : ℝ) 1)) (x₀ := (0 : ℝ))
    (F := fun σ t => (Real.exp t : ℂ) * g (t, WithLp.ofLp (x + σ • e)))
    (F' := fun σ t => (Real.exp t : ℂ) * g' (t, WithLp.ofLp (x + σ • e)))
    (bound := fun _ => Real.exp 1 * Cg') (ball_mem_nhds 0 hr) ?_ ?_ ?_ ?_
    (integrable_const _) ?_
  · simpa [tavg] using key.2
  · refine eventually_of_mem (ball_mem_nhds 0 hr) fun σ hσ => ?_
    exact (hcont hgc _ (hmem σ hσ)).aestronglyMeasurable measurableSet_Ioo
  · refine integrable_Ioo01_of_bound (hcont hgc _ (hmem 0 (mem_ball_self hr))) fun t ht =>
      norm_exp_mul_le ht (hCg _ (mem_Q0_of_mem (hmem 0 (mem_ball_self hr)) ht.1))
  · exact (hcont hg'c _ (hmem 0 (mem_ball_self hr))).aestronglyMeasurable measurableSet_Ioo
  · refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht σ hσ => ?_)
    exact norm_exp_mul_le ht (hCg' _ (mem_Q0_of_mem (hmem σ hσ) ht.1))
  · refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht σ hσ => ?_)
    set y := WithLp.ofLp (x + σ • e)
    have h1 := hd (t, y) (mem_Q0_of_mem (hmem σ hσ) ht.1)
    simp only at h1
    have h2 : HasDerivAt (fun σ' : ℝ => y i + (σ' - σ)) 1 σ := by
      simpa using ((hasDerivAt_id σ).sub_const σ).const_add (y i)
    have h3 : (fun σ' : ℝ => y i + (σ' - σ)) σ = y i := by simp
    rw [← h3] at h1
    have h4 := (h1.scomp σ h2).const_mul (Real.exp t : ℂ)
    simp only [one_smul] at h4
    convert h4 using 1
    funext σ'
    simp only [Function.comp_apply]
    rw [ofLp_add_smul_single x i σ' σ]

/-- Continuity on `Ω̄` of the average of a function continuous on `Q̄₀`. -/
theorem continuousOn_tavg_closure {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩb : Bornology.IsBounded Ω) {G : ℝ × (Fin d → ℝ) → ℂ}
    (hG : ContinuousOn G (closure (parabolicCyl Ω ((0 : ℝ) : WithBot ℝ)))) :
    ContinuousOn (tavg G) (closure Ω) := by
  set K : Set (ℝ × (Fin d → ℝ)) := Icc (0 : ℝ) 1 ×ˢ (WithLp.ofLp '' closure Ω)
  have hK : IsCompact K := isCompact_Icc.prod
    (hΩb.isCompact_closure.image (PiLp.continuous_ofLp 2 _))
  have hKsub : K ⊆ closure (parabolicCyl Ω ((0 : ℝ) : WithBot ℝ)) := by
    rintro ⟨t, y⟩ ⟨ht, x, hx, rfl⟩
    exact mem_closure_Q0_of_mem hx ht.1
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hG.mono hKsub)
  have hmaps : ∀ x ∈ closure Ω, ∀ t ∈ Ioo (0 : ℝ) 1,
      ((t, WithLp.ofLp x) : ℝ × (Fin d → ℝ)) ∈ closure (parabolicCyl Ω ((0 : ℝ) : WithBot ℝ)) :=
    fun x hx t ht => mem_closure_Q0_of_mem hx ht.1.le
  refine continuousOn_of_dominated (bound := fun _ => Real.exp 1 * C) ?_ ?_
    (integrable_const _) ?_
  · intro x hx
    exact ((Complex.continuous_ofReal.comp Real.continuous_exp).continuousOn.mul
      (hG.comp (continuous_id.prodMk continuous_const).continuousOn
        fun t ht => hmaps x hx t ht)).aestronglyMeasurable measurableSet_Ioo
  · intro x hx
    refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht => ?_)
    exact norm_exp_mul_le ht (hC _ ⟨Ioo_subset_Icc_self ht, x, hx, rfl⟩)
  · refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht => ?_)
    exact continuousOn_const.mul (hG.comp (continuous_const.prodMk
      (PiLp.continuous_ofLp 2 _)).continuousOn fun x hx => hmaps x hx t ht)

/-- The average of a bounded continuous function on `Q₀` with a continuous extension to `Q̄₀`
has the same properties on `Ω`. -/
theorem isBddContExtendsToClosureOn_tavg {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩb : Bornology.IsBounded Ω) {g : ℝ × (Fin d → ℝ) → ℂ}
    (hg : IsBddContExtendsToClosure (parabolicCyl Ω ((0 : ℝ) : WithBot ℝ)) g) :
    IsBddContExtendsToClosureOn Ω (tavg g) := by
  obtain ⟨⟨C, hC⟩, -, G, hG, hGe⟩ := hg
  have heq : EqOn (tavg G) (tavg g) Ω := fun x hx =>
    setIntegral_congr_fun measurableSet_Ioo fun t ht => by
      rw [hGe (mem_Q0_of_mem hx ht.1)]
  have hc := continuousOn_tavg_closure hΩb hG
  exact ⟨⟨Real.exp 1 * C, fun x hx => norm_tavg_le hC hx⟩,
    (hc.mono subset_closure).congr heq.symm, tavg G, hc, heq⟩

/-- **Averages of `C^{1,2}(Q̄₀)` witnesses are `C^2(Ω̄)` witnesses.** -/
theorem isC2BarWitnessOn_tavg {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {v vt : ℝ × (Fin d → ℝ) → ℂ}
    {vx : Fin d → ℝ × (Fin d → ℝ) → ℂ} {vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hv : IsC12BarWitness (parabolicCyl Ω ((0 : ℝ) : WithBot ℝ)) v vt vx vxx) :
    IsC2BarWitnessOn Ω (tavg v) (fun i => tavg (vx i)) (fun i j => tavg (vxx i j)) := by
  obtain ⟨-, h1, h2, h3, -, h5, h6⟩ := hv
  obtain ⟨⟨C3, hC3⟩, hc3, -⟩ := id h3
  refine ⟨fun i x hx => ?_, fun i j x hx => ?_, isBddContExtendsToClosureOn_tavg hΩb h3,
    fun i => isBddContExtendsToClosureOn_tavg hΩb (h5 i),
    fun i j => isBddContExtendsToClosureOn_tavg hΩb (h6 i j)⟩
  · obtain ⟨⟨C5, hC5⟩, hc5, -⟩ := id (h5 i)
    exact hasDerivAt_tavg_line hΩ i (h1 i) hc3 hc5 hC3 hC5 hx
  · obtain ⟨⟨C5, hC5⟩, hc5, -⟩ := id (h5 i)
    obtain ⟨⟨C6, hC6⟩, hc6, -⟩ := h6 i j
    exact hasDerivAt_tavg_line hΩ j (h2 i j) hc5 hc6 hC5 hC6 hx

end ReactionDiffusionLib.EllipticOblique.Existence

end
