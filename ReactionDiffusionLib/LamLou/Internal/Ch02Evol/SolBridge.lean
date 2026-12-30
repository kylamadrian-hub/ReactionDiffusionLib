/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.EvolClass
public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.BoundaryBridge
public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.KrylovToStrong
public import PaperLib.Analysis.EllipticPDE.TubularProjection
import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.StrongAux
import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.GradRep
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.ContRep
import ReactionDiffusionLib.ParabolicEmbedding.SobolevEmbeddingBounded
import ReactionDiffusionLib.ParabolicEmbedding.Internal.Bounded.Cylinder

/-!
# Krylov solutions are in the solution class of the evolution operator (internal)

Let `u ∈ W^{1,2}_q((0, T) × Ω)` (Krylov, time first, complex), `q > N + 2`, solve
`u_t = aᵢⱼ D_{ij} u + bᵢ D_i u + c u` a.e. with `β · D u + γ u − g ∈ W̊^{0,1}_q` (the output of
the sealed IVP theorem (B) with `f = 0`), where the Krylov coefficients agree with the
Lam–Lou coefficients `a, b, c` on `Ω × (0, T)` and `β, γ` agree with `p, p⁰` on `Ω̄ × [0, T]`
(`p, p⁰` continuous there). The boundary datum `g` may be nonzero in Krylov's sense, as long as
it agrees a.e. with a function continuous on `Ω̄ × (0, T)` vanishing on `∂Ω × (0, T)` (e.g.
`g = B v` for a lift `v` satisfying the classical boundary condition). Then the continuous
representative `U` of `u` (parabolic Sobolev
embedding) has `Re U ∈ IsEvolSol Ω a b p c p0 0 T` (`isEvolSol_of_krylov`): strong solution in
`W^{2,1}_{N+1}` on compact subcylinders, continuous spatial gradient on `Ω̄ × (0, T]`, and the
classical boundary condition `p · D(Re U) + p⁰ Re U = 0` on `∂Ω × (0, T]` (the trace lemma
gives it on `∂Ω × (0, T)`, continuity at `t = T`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Evol.isEvolSol_of_krylov`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Evol

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique ReactionDiffusionLib.ParabolicEmbedding
open scoped ENNReal NNReal

variable {N : ℕ}

/-- Evaluation of `Σᵢ gᵢ eᵢ*` at a vector. -/
theorem sum_smul_proj_apply (g : Fin N → ℝ) (v : EuclideanSpace ℝ (Fin N)) :
    (∑ i, g i • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ)) v =
      ∑ i, g i * v i := by
  simp

/-- **Krylov solution ⇒ solution class.** See the module docstring. -/
theorem isEvolSol_of_krylov (hN : 0 < N) {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ2 : EllipticPDE.IsC2Domain hN Ω) {α : ℝ≥0} (hΩα : IsC2AlphaDomain hN Ω α)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {q : ℝ} (hq : (N : ℝ) + 2 < q) {T : ℝ}
    (hT : 0 < T)
    {aK : ℝ × (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ} {bK : Fin N → ℝ × (Fin N → ℝ) → ℝ}
    {cK : ℝ × (Fin N → ℝ) → ℝ} {β : Fin N → ℝ × (Fin N → ℝ) → ℝ} {γ : ℝ × (Fin N → ℝ) → ℝ}
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (ha : ∀ X ∈ Ω ×ˢ Ioo 0 T, ∀ i j, aK (toTimeFirst X) i j = a X i j)
    (hb : ∀ X ∈ Ω ×ˢ Ioo 0 T, ∀ i, bK i (toTimeFirst X) = b X i)
    (hc : ∀ X ∈ Ω ×ˢ Ioo 0 T, cK (toTimeFirst X) = c X)
    (hβ : ∀ X ∈ closure Ω ×ˢ Icc 0 T, ∀ i, β i (toTimeFirst X) = p X i)
    (hγ : ∀ X ∈ closure Ω ×ˢ Icc 0 T, γ (toTimeFirst X) = p0 X)
    (hpc : ContinuousOn p (closure Ω ×ˢ Icc 0 T)) (hp0c : ContinuousOn p0 (closure Ω ×ˢ Icc 0 T))
    {u ut : ℝ × (Fin N → ℝ) → ℂ} {ux : Fin N → ℝ × (Fin N → ℝ) → ℂ}
    {uxx : Fin N → Fin N → ℝ × (Fin N → ℝ) → ℂ}
    (hu : IsW12pSobolev (ENNReal.ofReal q) (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T}) u ut ux uxx)
    (hpde : ∀ᵐ z ∂(volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})),
      ut z = ∑ i, ∑ j, (aK z i j : ℂ) * uxx i j z + ∑ i, (bK i z : ℂ) * ux i z +
        (cK z : ℂ) * u z + 0)
    {g : ℝ × (Fin N → ℝ) → ℂ} {Gt : EuclideanSpace ℝ (Fin N) × ℝ → ℂ}
    (hGc : ContinuousOn Gt (closure Ω ×ˢ Ioo 0 T)) (hG0 : ∀ X ∈ frontier Ω ×ˢ Ioo 0 T, Gt X = 0)
    (hgae : g ∘ toTimeFirst =ᵐ[volume.restrict (Ω ×ˢ Ioo 0 T)] Gt)
    (hbc : IsW01pZero (ENNReal.ofReal q) (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})
      (fun z => ∑ i, (β i z : ℂ) * ux i z + (γ z : ℂ) * u z - g z)) :
    ∃ U : EuclideanSpace ℝ (Fin N) × ℝ → ℂ, ContinuousOn U (closure Ω ×ˢ Icc 0 T) ∧
      U =ᵐ[volume.restrict (Ω ×ˢ Ioc 0 T)] u ∘ toTimeFirst ∧
      IsEvolSol Ω a b p c p0 0 T (fun X => (U X).re) ∧
      ∃ h : EuclideanSpace ℝ (Fin N) × ℝ → ℝ, ContinuousOn h (closure Ω ×ˢ Icc 0 T) ∧
        (∀ X ∈ frontier Ω ×ˢ Ioc 0 T, h X = 0) ∧
        (fun z => ((∑ i, (β i z : ℂ) * ux i z + (γ z : ℂ) * u z).re : ℂ)) ∘ toTimeFirst
          =ᵐ[volume.restrict (Ω ×ˢ Ioo 0 T)] fun X => (h X : ℂ) := by
  -- exponents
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
  -- Chen class and embedding
  have hA := isW21pSobolev_of_isW12pSobolev_cyl hΩ hΩb hq1 hu
  obtain ⟨C, hC⟩ := parabolic_sobolev_embedding hN hΩ2 hq1 hm0 hmZ hT
  obtain ⟨U, hUc, hUae, -, hG⟩ := hC T le_rfl _ _ _ _ hA
  obtain ⟨G, hGd, hGb⟩ := hG hm1
  rw [closure_prod_eq, closure_Ioc hT.ne] at hUc
  have hfin : IsFiniteMeasure (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) T)) := by
    refine isFiniteMeasure_restrict.2 ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top hΩb.measure_lt_top.ne (by simp)
  obtain ⟨hAu, hAux, hAuxx, hAut, hAd1, -, -⟩ := hA
  have hWt := PrincipalEigen.w21Norm_lt_top hq0 hAu hAut hAux hAuxx
  set Bv : ℝ≥0∞ := (C : ℝ≥0∞) * w21Norm (volume.restrict (Ω ×ˢ Ioc 0 T)) q
    (u ∘ toTimeFirst) (ut ∘ toTimeFirst) (fun i => ux i ∘ toTimeFirst)
    (fun i j => uxx i j ∘ toTimeFirst) with hBv
  have hB : Bv ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top hWt.ne
  have hα0 : 0 < 1 - ((N : ℝ) + 2) / q := by linarith
  unfold holderNormOnePlus at hGb
  have hsem : ∀ i, holderSeminormOn (1 - ((N : ℝ) + 2) / q) (Ω ×ˢ Ioc 0 T) (G i) ≤ Bv :=
    fun i => le_trans (le_trans (Finset.single_le_sum (f := fun i =>
      holderSeminormOn (1 - ((N : ℝ) + 2) / q) (Ω ×ˢ Ioc 0 T) (G i)) (fun _ _ => zero_le)
        (Finset.mem_univ i)) (le_trans le_add_self le_self_add)) hGb
  obtain ⟨gr, hgc, hgeq, hgd⟩ := exists_grad_rep hΩ hT hα0 hB hGd hsem
  set Du : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
    fun X => ∑ i, gr i X • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) with hDu
  have hDuc : ContinuousOn Du (closure Ω ×ˢ Icc 0 T) :=
    continuousOn_finsetSum _ fun i _ => (hgc i).smul continuousOn_const
  have hUre : (fun X => (u (toTimeFirst X)).re) =ᵐ[volume.restrict (Ω ×ˢ Ioc 0 T)]
      fun X => (U X).re := hUae.mono fun X hX => by simp only [hX, Function.comp_apply]
  -- the boundary condition on `∂Ω × (0, T)`
  set ht : EuclideanSpace ℝ (Fin N) × ℝ → ℂ :=
    fun X => ((∑ i, gr i X * p X i + p0 X * (U X).re : ℝ) : ℂ) with hht
  have hhtc : ContinuousOn ht (closure Ω ×ˢ Icc 0 T) := by
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    refine (continuousOn_finsetSum _ fun i _ => (hgc i).mul ?_).add
      (hp0c.mul (Complex.continuous_re.comp_continuousOn hUc))
    exact (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).continuous.comp_continuousOn
      hpc
  have hO : IsOpen (Ω ×ˢ Ioo (0 : ℝ) T) := hΩ.prod isOpen_Ioo
  have hint : interior (Ω ×ˢ Ioc (0 : ℝ) T) = Ω ×ˢ Ioo 0 T := Bounded.interior_prod_Ioc hΩ T
  have hder : ∀ i, (fun X => ((ux i (toTimeFirst X)).re : ℂ)) =ᵐ[volume.restrict (Ω ×ˢ Ioo 0 T)]
      fun X => ((gr i X : ℝ) : ℂ) := by
    intro i
    have hW := (hAd1 i).clm_comp reC
    have hW' : HasWeakLineDerivOn volume ⟨Ω ×ˢ Ioo 0 T, hO⟩ (fun X => ((U X).re : ℂ))
        (fun X => ((ux i (toTimeFirst X)).re : ℂ)) (EuclideanSpace.single i 1, 0) := by
      have e : (⟨interior (Ω ×ˢ Ioc 0 T), isOpen_interior⟩ :
          TopologicalSpace.Opens (EuclideanSpace ℝ (Fin N) × ℝ)) = ⟨Ω ×ˢ Ioo 0 T, hO⟩ := by
        ext1; exact hint
      rw [e] at hW
      refine hW.congr_ae ?_
      have := ae_restrict_of_ae_restrict_of_subset (prod_mono subset_rfl Ioo_subset_Ioc_self)
        hUre
      exact this.mono fun X hX => by simp only [Function.comp_apply, reC_apply, hX]
    have h := weak_ae_eq_classical (U := ⟨Ω ×ˢ Ioo 0 T, hO⟩) (Dw := Du) i hW'
      (hDuc.mono (prod_mono subset_closure Ioo_subset_Icc_self))
      (fun X hX => hgd X ⟨hX.1, Ioo_subset_Ioc_self hX.2⟩)
    refine h.mono fun X hX => ?_
    beta_reduce at hX ⊢
    rw [hX, sum_smul_proj_apply]
    simp
  have hae : (fun z => ((∑ i, (β i z : ℂ) * ux i z + (γ z : ℂ) * u z - g z).re : ℂ)) ∘
      toTimeFirst =ᵐ[volume.restrict (Ω ×ˢ Ioo 0 T)] fun X => ht X - ((Gt X).re : ℂ) := by
    have hall := ae_all_iff.2 hder
    have hUre' := ae_restrict_of_ae_restrict_of_subset
      (prod_mono subset_rfl Ioo_subset_Ioc_self) hUre
    filter_upwards [hall, hUre', hgae, ae_restrict_mem hO.measurableSet] with X hX hX2 hX3 hXm
    have hXc : X ∈ closure Ω ×ˢ Icc 0 T := ⟨subset_closure hXm.1, Ioo_subset_Icc_self hXm.2⟩
    simp only [Function.comp_apply] at hX3
    simp only [Function.comp_apply, hht, Complex.sub_re, Complex.add_re, Complex.re_sum,
      Complex.re_ofReal_mul, hX3]
    rw [← hX2, hγ X hXc]
    push_cast
    congr 2
    · refine Finset.sum_congr rfl fun i _ => ?_
      have := congrArg Complex.re (hX i)
      simp only [Complex.ofReal_re] at this
      rw [hβ X hXc i, this, mul_comm]
  have hbt' := eqOn_lateral_zero_of_ae_eq hΩα (q := ENNReal.ofReal q) ?_ ENNReal.ofReal_ne_top
    hbc.re hae (((hhtc.mono (prod_mono subset_rfl Ioo_subset_Icc_self))).sub
      (Complex.continuous_ofReal.comp_continuousOn (Complex.continuous_re.comp_continuousOn hGc)))
  rotate_left
  · have : ((N : ℝ) + 1) < q := by linarith
    calc (N : ℝ≥0∞) + 1 = ENNReal.ofReal ((N : ℝ) + 1) := by
          rw [ENNReal.ofReal_add (by positivity) zero_le_one]; simp
      _ < ENNReal.ofReal q := (ENNReal.ofReal_lt_ofReal_iff hq0).2 this
  have hbt : ∀ x ∈ frontier Ω, ∀ t ∈ Ioo 0 T, ht (x, t) = 0 := fun x hx t ht' => by
    have h1 : ht (x, t) - ((Gt (x, t)).re : ℂ) = 0 := hbt' x hx t ht'
    rw [hG0 (x, t) ⟨hx, ht'⟩] at h1
    simpa using h1
  -- extend to `t = T`
  have hbT : ∀ X ∈ frontier Ω ×ˢ Ioc 0 T, ht X = 0 := by
    rintro ⟨x, t⟩ ⟨hx, ht0, htT⟩
    have hxc : x ∈ closure Ω := frontier_subset_closure hx
    have hcont : ContinuousOn (fun s => ht (x, s)) (Icc 0 T) :=
      hhtc.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs => ⟨hxc, hs⟩
    have h0 : EqOn (fun s => ht (x, s)) (fun _ => 0) (Ioo 0 T) := fun s hs => hbt x hx s hs
    have heq : EqOn (fun s => ht (x, s)) (fun _ => 0) (Icc 0 T) :=
      h0.of_subset_closure hcont continuousOn_const Ioo_subset_Icc_self
        (by rw [closure_Ioo hT.ne])
    exact heq ⟨ht0.le, htT⟩
  have hexp : (fun z => ((∑ i, (β i z : ℂ) * ux i z + (γ z : ℂ) * u z).re : ℂ)) ∘ toTimeFirst
      =ᵐ[volume.restrict (Ω ×ˢ Ioo 0 T)] ht := by
    filter_upwards [hae, hgae] with X h1 h2
    simp only [Function.comp_apply, Complex.sub_re, Complex.ofReal_sub] at h1 h2 ⊢
    rw [h2] at h1
    linear_combination h1
  refine ⟨U, hUc, hUae, ⟨Complex.continuous_re.comp_continuousOn hUc, fun Q' h1 h2 h3 => ?_,
    ⟨Du, hDuc.mono (prod_mono subset_rfl Ioc_subset_Icc_self), hgd, fun X hX => ?_⟩⟩,
    fun X => ∑ i, gr i X * p X i + p0 X * (U X).re,
    (continuousOn_finsetSum _ fun i _ => (hgc i).mul ((EuclideanSpace.proj i :
      EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).continuous.comp_continuousOn hpc)).add
      (hp0c.mul (Complex.continuous_re.comp_continuousOn hUc)),
    fun X hX => by
      have h0 := hbT X hX
      simp only [hht, Complex.ofReal_eq_zero] at h0
      exact h0, hexp⟩
  · have hS := isParabolicStrongSolution_of_krylov (F := fun _ => 0) hΩ hΩb hq1 ha hb hc hu hpde
    have e : (fun X : EuclideanSpace ℝ (Fin N) × ℝ =>
        ((fun _ : ℝ × (Fin N → ℝ) => (0 : ℂ)) (toTimeFirst X)).re) = fun _ => (0 : ℝ) := by
      funext X; simp
    rw [e] at hS
    have hS' := strongSol_congr_ae hS hUre
    refine strongSol_restrict ((subset_closure.trans h3).trans
      (prod_mono subset_rfl Ioo_subset_Ioc_self))
      ((measure_mono subset_closure).trans_lt h2.measure_lt_top).ne (by linarith) hS'
  · have h0 := hbT X hX
    simp only [hht, Complex.ofReal_eq_zero] at h0
    rw [hDu, sum_smul_proj_apply]
    exact h0

end ReactionDiffusionLib.LamLou.Internal.Ch02Evol

end
