/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.SolBridge
public import ReactionDiffusionLib.ParabolicEmbedding.Defs.W21Norm
import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.GradRep
import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.KrylovToChen
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.ContRep
import ReactionDiffusionLib.ParabolicEmbedding.SobolevEmbeddingBounded
import ReactionDiffusionLib.ParabolicEmbedding.Internal.Bounded.Cylinder

/-!
# Uniform bound of the boundary expression by the `W^{1,2}_q` norm (internal)

`bc_sup_bound`: for `q > N + 2`, a Krylov tuple `u ∈ W^{1,2}_q((0, T) × Ω)` and a function `H`
continuous on `Ω̄ × (0, T)` that agrees a.e. with `β · D u + γ u` satisfy
`|H| ≤ C ‖u‖_{W^{2,1}_q}` on `Ω̄ × (0, T)`, with `C` independent of `u` (parabolic Sobolev
embedding into `C^{1+α, (1+α)/2}`, weak derivative = classical derivative, and continuity).
`w21Norm_le_of_le` and `eLpNorm_comp_toTimeFirst_Ioc` compare Chen's norm with Krylov's
`L_q` norms.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Eig

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique ReactionDiffusionLib.ParabolicEmbedding
  ReactionDiffusionLib.LamLou.Internal.Ch02Evol
open scoped ENNReal NNReal

variable {N : ℕ}

/-- A bound on a set passes to the closure for a function continuous on the closure. -/
theorem enorm_le_of_mem_closure {X F : Type*} [TopologicalSpace X] [NormedAddCommGroup F]
    {S : Set X} {f : X → F} {c : ℝ≥0∞} (hf : ContinuousOn f (closure S))
    (h : ∀ x ∈ S, ‖f x‖ₑ ≤ c) {x : X} (hx : x ∈ closure S) : ‖f x‖ₑ ≤ c := by
  have := mem_closure_iff_nhdsWithin_neBot.1 hx
  have ht : Tendsto f (𝓝[S] x) (𝓝 (f x)) := ((hf x hx).mono subset_closure).tendsto
  exact le_of_tendsto (continuous_eNorm.tendsto _ |>.comp ht)
    (eventually_nhdsWithin_of_forall h)

/-- Chen's norm is bounded by the common bound of the `L_q` norms of the components. -/
theorem w21Norm_le_of_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {q : ℝ} (hq : 0 < q)
    {u ut : X → ℂ} {ux : Fin N → X → ℂ} {uxx : Fin N → Fin N → X → ℂ} {s : ℝ≥0∞}
    (h1 : eLpNorm u (ENNReal.ofReal q) μ ≤ s) (h2 : eLpNorm ut (ENNReal.ofReal q) μ ≤ s)
    (h3 : ∀ i, eLpNorm (ux i) (ENNReal.ofReal q) μ ≤ s)
    (h4 : ∀ i j, eLpNorm (uxx i j) (ENNReal.ofReal q) μ ≤ s) :
    w21Norm μ q u ut ux uxx ≤ ((2 + N + N * N : ℕ) : ℝ≥0∞) ^ (1 / q) * s := by
  have hp : ∀ {a : ℝ≥0∞}, a ≤ s → a ^ q ≤ s ^ q := fun h => ENNReal.rpow_le_rpow h hq.le
  have hsum : eLpNorm u (ENNReal.ofReal q) μ ^ q + ∑ i, eLpNorm (ux i) (ENNReal.ofReal q) μ ^ q +
      ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i ≤ j), eLpNorm (uxx i j) (ENNReal.ofReal q) μ ^ q +
      eLpNorm ut (ENNReal.ofReal q) μ ^ q ≤ ((2 + N + N * N : ℕ) : ℝ≥0∞) * s ^ q := by
    have e3 : ∑ i : Fin N, eLpNorm (ux i) (ENNReal.ofReal q) μ ^ q ≤ (N : ℝ≥0∞) * s ^ q := by
      calc _ ≤ ∑ _i : Fin N, s ^ q := Finset.sum_le_sum fun i _ => hp (h3 i)
        _ = _ := by simp
    have e4 : ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i ≤ j),
        eLpNorm (uxx i j) (ENNReal.ofReal q) μ ^ q ≤ (N : ℝ≥0∞) * ((N : ℝ≥0∞) * s ^ q) := by
      calc _ ≤ ∑ _i : Fin N, ∑ _j : Fin N, s ^ q := Finset.sum_le_sum fun i _ =>
            (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans
              (Finset.sum_le_sum fun j _ => hp (h4 i j))
        _ = _ := by simp
    calc _ ≤ s ^ q + (N : ℝ≥0∞) * s ^ q + (N : ℝ≥0∞) * ((N : ℝ≥0∞) * s ^ q) + s ^ q :=
          add_le_add (add_le_add (add_le_add (hp h1) e3) e4) (hp h2)
      _ = _ := by push_cast; ring
  unfold w21Norm
  calc _ ≤ (((2 + N + N * N : ℕ) : ℝ≥0∞) * s ^ q) ^ (1 / q) :=
        ENNReal.rpow_le_rpow hsum (by positivity)
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), one_div,
          ENNReal.rpow_rpow_inv hq.ne']

/-- Krylov's `L_q` norm on the cylinder is Chen's on `Ω × (0, T]`. -/
theorem eLpNorm_comp_toTimeFirst_Ioc {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {T : ℝ} {r : ℝ≥0∞} {f : ℝ × (Fin N → ℝ) → ℂ}
    (hf : AEStronglyMeasurable f (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T}))) :
    eLpNorm (f ∘ toTimeFirst) r (volume.restrict (Ω ×ˢ Ioc 0 T)) =
      eLpNorm f r (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) := by
  have hQ := measurableSet_cyl hΩ T
  have hmeas : (volume : Measure (EuclideanSpace ℝ (Fin N) × ℝ)).restrict (Ω ×ˢ Ioc 0 T) =
      volume.restrict (toTimeFirst ⁻¹' (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) := by
    rw [← Bounded.restrict_interior_prod_Ioc hΩ, Bounded.interior_prod_Ioc hΩ,
      preimage_toTimeFirst_cyl]
  rw [hmeas]
  exact eLpNorm_comp_toTimeFirst hQ hf

/-- **Uniform bound of the boundary expression** (see the module docstring). -/
theorem bc_sup_bound (hN : 0 < N) {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ2 : EllipticPDE.IsC2Domain hN Ω) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {q : ℝ} (hq : (N : ℝ) + 2 < q) {T : ℝ} (hT : 0 < T)
    {β : Fin N → ℝ × (Fin N → ℝ) → ℝ} {γ : ℝ × (Fin N → ℝ) → ℝ}
    {p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hβ : ∀ X ∈ closure Ω ×ˢ Icc 0 T, ∀ i, β i (toTimeFirst X) = p X i)
    (hγ : ∀ X ∈ closure Ω ×ˢ Icc 0 T, γ (toTimeFirst X) = p0 X)
    (hpc : ContinuousOn p (closure Ω ×ˢ Icc 0 T))
    (hp0c : ContinuousOn p0 (closure Ω ×ˢ Icc 0 T)) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (u ut : ℝ × (Fin N → ℝ) → ℂ) (ux : Fin N → ℝ × (Fin N → ℝ) → ℂ)
      (uxx : Fin N → Fin N → ℝ × (Fin N → ℝ) → ℂ) (H : EuclideanSpace ℝ (Fin N) × ℝ → ℂ),
      IsW12pSobolev (ENNReal.ofReal q) (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T}) u ut ux uxx →
      ContinuousOn H (closure Ω ×ˢ Ioo 0 T) →
      (fun z => ∑ i, (β i z : ℂ) * ux i z + (γ z : ℂ) * u z) ∘ toTimeFirst
        =ᵐ[volume.restrict (Ω ×ˢ Ioo 0 T)] H →
      ∀ X ∈ closure Ω ×ˢ Ioo 0 T, ‖H X‖ₑ ≤ C * w21Norm (volume.restrict (Ω ×ˢ Ioc 0 T)) q
        (u ∘ toTimeFirst) (ut ∘ toTimeFirst) (fun i => ux i ∘ toTimeFirst)
        (fun i j => uxx i j ∘ toTimeFirst) := by
  have hq0 : 0 < q := by linarith
  have hq1 : 1 ≤ q := by linarith
  have hfrac : ((N : ℝ) + 2) / q < 1 := (div_lt_one hq0).2 hq
  have hfrac0 : 0 < ((N : ℝ) + 2) / q := by positivity
  have hm0 : 0 < 2 - ((N : ℝ) + 2) / q := by linarith
  have hm1 : 1 < 2 - ((N : ℝ) + 2) / q := by linarith
  have hmZ : ∀ k : ℤ, 2 - ((N : ℝ) + 2) / q ≠ k := by
    intro k hk
    have h1 : (1 : ℝ) < k := hk ▸ hm1
    have h2 : (k : ℝ) < 2 := by rw [← hk]; linarith
    have h1' : (1 : ℤ) < k := by exact_mod_cast h1
    have h2' : k < (2 : ℤ) := by exact_mod_cast h2
    omega
  have hα0 : 0 < 1 - ((N : ℝ) + 2) / q := by linarith
  obtain ⟨C, hC⟩ := parabolic_sobolev_embedding hN hΩ2 hq1 hm0 hmZ hT
  have hKc : IsCompact (closure Ω ×ˢ Icc 0 T) := hΩb.isCompact_closure.prod isCompact_Icc
  obtain ⟨Kp, hKp⟩ := hKc.exists_bound_of_continuousOn hpc
  obtain ⟨K0, hK0⟩ := hKc.exists_bound_of_continuousOn hp0c
  refine ⟨ENNReal.ofReal (N * |Kp| + |K0|) * C, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ENNReal.coe_ne_top, fun u ut ux uxx H hu hHc hHae X hX => ?_⟩
  have hA := isW21pSobolev_of_isW12pSobolev_cyl hΩ hΩb hq1 hu
  obtain ⟨U, hUc, hUae, -, hG⟩ := hC T le_rfl _ _ _ _ hA
  obtain ⟨G, hGd, hGb⟩ := hG hm1
  rw [closure_prod_eq, closure_Ioc hT.ne] at hUc
  have hWt := PrincipalEigen.w21Norm_lt_top hq0 hA.1 hA.2.2.2.1 hA.2.1 hA.2.2.1
  set Bv : ℝ≥0∞ := (C : ℝ≥0∞) * w21Norm (volume.restrict (Ω ×ˢ Ioc 0 T)) q
    (u ∘ toTimeFirst) (ut ∘ toTimeFirst) (fun i => ux i ∘ toTimeFirst)
    (fun i j => uxx i j ∘ toTimeFirst) with hBv
  have hB : Bv ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top hWt.ne
  unfold holderNormOnePlus at hGb
  have hsupU : supNormOn (Ω ×ˢ Ioc 0 T) U ≤ Bv :=
    le_trans (le_self_add.trans (le_self_add.trans le_self_add)) hGb
  have hsupG : ∀ i, supNormOn (Ω ×ˢ Ioc 0 T) (G i) ≤ Bv := fun i =>
    le_trans (le_trans (Finset.single_le_sum (f := fun i => supNormOn (Ω ×ˢ Ioc 0 T) (G i))
      (fun _ _ => bot_le) (Finset.mem_univ i)) (le_add_self.trans le_self_add |>.trans
        le_self_add)) hGb
  have hsem : ∀ i, holderSeminormOn (1 - ((N : ℝ) + 2) / q) (Ω ×ˢ Ioc 0 T) (G i) ≤ Bv :=
    fun i => le_trans (le_trans (Finset.single_le_sum (f := fun i =>
      holderSeminormOn (1 - ((N : ℝ) + 2) / q) (Ω ×ˢ Ioc 0 T) (G i)) (fun _ _ => bot_le)
        (Finset.mem_univ i)) (le_trans le_add_self le_self_add)) hGb
  choose Gx hGxc hGxe using fun i =>
    exists_continuousOn_closure_of_uniform (uniformContinuousOn_of_holderSeminormOn hα0 hB
      (hsem i))
  have hcl : closure (Ω ×ˢ Ioc (0 : ℝ) T) = closure Ω ×ˢ Icc 0 T := by
    rw [closure_prod_eq, closure_Ioc hT.ne]
  rw [hcl] at hGxc
  have hO : IsOpen (Ω ×ˢ Ioo (0 : ℝ) T) := hΩ.prod isOpen_Ioo
  have hint : interior (Ω ×ˢ Ioc (0 : ℝ) T) = Ω ×ˢ Ioo 0 T := Bounded.interior_prod_Ioc hΩ T
  have hsubO : Ω ×ˢ Ioo (0 : ℝ) T ⊆ Ω ×ˢ Ioc 0 T := prod_mono subset_rfl Ioo_subset_Ioc_self
  have hUae' := ae_restrict_of_ae_restrict_of_subset hsubO hUae
  -- weak derivative = classical derivative
  have hder : ∀ i, (fun X => ux i (toTimeFirst X)) =ᵐ[volume.restrict (Ω ×ˢ Ioo 0 T)]
      Gx i := by
    intro i
    have hW := hA.2.2.2.2.1 i
    have e : (⟨interior (Ω ×ˢ Ioc 0 T), isOpen_interior⟩ :
        TopologicalSpace.Opens (EuclideanSpace ℝ (Fin N) × ℝ)) = ⟨Ω ×ˢ Ioo 0 T, hO⟩ := by
      ext1; exact hint
    rw [e] at hW
    have hW' : HasWeakLineDerivOn volume ⟨Ω ×ˢ Ioo 0 T, hO⟩ U
        (fun X => ux i (toTimeFirst X)) (EuclideanSpace.single i 1, 0) :=
      hW.congr_ae (hUae'.mono fun X hX => hX.symm)
    have hc : ContinuousOn (Gx i) (Ω ×ˢ Ioo 0 T) :=
      (hGxc i).mono (prod_mono subset_closure Ioo_subset_Icc_self)
    have hline : ∀ X ∈ (⟨Ω ×ˢ Ioo 0 T, hO⟩ :
        TopologicalSpace.Opens (EuclideanSpace ℝ (Fin N) × ℝ)),
        HasLineDerivAt ℝ U (Gx i X) X (EuclideanSpace.single i 1, 0) := by
      intro X hX
      have hXc : X ∈ Ω ×ˢ Ioc 0 T := hsubO hX
      rw [hGxe i hXc]
      unfold HasLineDerivAt
      refine (hGd i X hXc).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      simp only [Prod.smul_mk, smul_zero]
      congr 1
      exact Prod.ext rfl (add_zero _)
    have hweak := hasWeakLineDerivOn_of_hasLineDerivAt hW'.locallyIntegrableOn
      (hc.locallyIntegrableOn hO.measurableSet) hline
    exact hW'.ae_eq hweak
  -- the classical boundary expression
  set Kf : EuclideanSpace ℝ (Fin N) × ℝ → ℂ :=
    fun Y => ∑ i, ((p Y i : ℝ) : ℂ) * Gx i Y + ((p0 Y : ℝ) : ℂ) * U Y with hKf
  have hKfc : ContinuousOn Kf (closure Ω ×ˢ Icc 0 T) := by
    refine (continuousOn_finsetSum _ fun i _ => ?_).add
      ((Complex.continuous_ofReal.comp_continuousOn hp0c).mul hUc)
    refine (Complex.continuous_ofReal.comp_continuousOn ?_).mul (hGxc i)
    exact (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).continuous.comp_continuousOn
      hpc
  have hHK : H =ᵐ[volume.restrict (Ω ×ˢ Ioo 0 T)] Kf := by
    have hall := ae_all_iff.2 hder
    filter_upwards [hall, hUae', hHae, ae_restrict_mem hO.measurableSet] with Y h1 h2 h3 hY
    have hYc : Y ∈ closure Ω ×ˢ Icc 0 T := ⟨subset_closure hY.1, Ioo_subset_Icc_self hY.2⟩
    rw [← h3]
    simp only [Function.comp_apply, hKf, h2]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [hβ Y hYc i, h1 i]
    · rw [hγ Y hYc]
  have hEq : EqOn H Kf (closure Ω ×ˢ Ioo 0 T) := by
    have hsub : Ω ×ˢ Ioo (0 : ℝ) T ⊆ closure Ω ×ˢ Ioo 0 T := prod_mono subset_closure subset_rfl
    have h1 : EqOn H Kf (Ω ×ˢ Ioo 0 T) := Measure.eqOn_open_of_ae_eq hHK hO (hHc.mono hsub)
      (hKfc.mono (hsub.trans (prod_mono subset_rfl Ioo_subset_Icc_self)))
    refine h1.of_subset_closure hHc (hKfc.mono (prod_mono subset_rfl Ioo_subset_Icc_self)) hsub ?_
    rw [closure_prod_eq, closure_Ioo hT.ne]
    exact prod_mono subset_rfl Ioo_subset_Icc_self
  -- the bound
  have hXc : X ∈ closure Ω ×ˢ Icc 0 T := ⟨hX.1, Ioo_subset_Icc_self hX.2⟩
  have hXcl : X ∈ closure (Ω ×ˢ Ioc (0 : ℝ) T) := by rw [hcl]; exact hXc
  have hGX : ∀ i, ‖Gx i X‖ ≤ Bv.toReal := by
    intro i
    have h := enorm_le_of_mem_closure (S := Ω ×ˢ Ioc 0 T) (by rw [hcl]; exact hGxc i)
      (fun Y hY => by
        rw [hGxe i hY]
        exact (le_iSup₂ (f := fun Y (_ : Y ∈ Ω ×ˢ Ioc 0 T) => ‖G i Y‖ₑ) Y hY).trans
          (hsupG i)) hXcl
    rw [← toReal_eNorm]
    exact ENNReal.toReal_mono hB h
  have hUX : ‖U X‖ ≤ Bv.toReal := by
    have h := enorm_le_of_mem_closure (S := Ω ×ˢ Ioc 0 T) (by rw [hcl]; exact hUc)
      (fun Y hY => (le_iSup₂ (f := fun Y (_ : Y ∈ Ω ×ˢ Ioc 0 T) => ‖U Y‖ₑ) Y hY).trans
        hsupU) hXcl
    rw [← toReal_eNorm]
    exact ENNReal.toReal_mono hB h
  have hpX : ∀ i, |p X i| ≤ |Kp| := fun i =>
    ((PiLp.norm_apply_le (p X) i).trans ((hKp X hXc).trans (le_abs_self _)))
  have hp0X : |p0 X| ≤ |K0| := by
    have := hK0 X hXc
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_abs_self _)
  have hB0 : 0 ≤ Bv.toReal := ENNReal.toReal_nonneg
  have hKX : ‖Kf X‖ ≤ (N * |Kp| + |K0|) * Bv.toReal := by
    have h1 : ‖∑ i, ((p X i : ℝ) : ℂ) * Gx i X‖ ≤ N * (|Kp| * Bv.toReal) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i, ‖((p X i : ℝ) : ℂ) * Gx i X‖ ≤ ∑ _i : Fin N, |Kp| * Bv.toReal :=
            Finset.sum_le_sum fun i _ => by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul (hpX i) (hGX i) (norm_nonneg _) (abs_nonneg _)
        _ = _ := by simp
    have h2 : ‖((p0 X : ℝ) : ℂ) * U X‖ ≤ |K0| * Bv.toReal := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul hp0X hUX (norm_nonneg _) (abs_nonneg _)
    calc ‖Kf X‖ ≤ _ := norm_add_le _ _
      _ ≤ N * (|Kp| * Bv.toReal) + |K0| * Bv.toReal := add_le_add h1 h2
      _ = _ := by ring
  rw [hEq hX, ← ofReal_norm]
  calc ENNReal.ofReal ‖Kf X‖ ≤ ENNReal.ofReal ((N * |Kp| + |K0|) * Bv.toReal) :=
        ENNReal.ofReal_le_ofReal hKX
    _ = ENNReal.ofReal (N * |Kp| + |K0|) * Bv := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hB]
    _ = _ := by rw [hBv, mul_assoc]

end ReactionDiffusionLib.LamLou.Internal.Ch02Eig

end
