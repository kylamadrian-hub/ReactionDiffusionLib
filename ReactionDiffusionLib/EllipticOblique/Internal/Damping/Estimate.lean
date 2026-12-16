/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.EllipticOblique.Internal.Damping.Data
public import ReactionDiffusionLib.ParabolicOblique.ObliqueRobinW12p
public import PaperLib.Analysis.EllipticPDE.C11BoundaryGeometry

/-!
# The elliptic oblique/Robin `W^2_p` estimate from the parabolic one

The estimate clause (ii) of `ReactionDiffusionLib.EllipticOblique.elliptic_obliqueRobin_W2p`,
derived from the parabolic theorem
`ReactionDiffusionLib.ParabolicOblique.parabolic_obliqueRobin_W12p` as in Krylov, GSM 96,
Exercise 5.2.3: "Prove (5) by taking `T = 0` and substituting `e^{−εt}u(x)` into (4) and
letting `ε ↓ 0`."

The coefficients are lifted as `t`-independent functions (`β`, `γ` are then Hölder in `t` with
constant `0`, and bounded on `Ω̄` since they are Lipschitz on the bounded set `Ω̄`); the parabolic
theorem gives `λ₀ᴾ`, `Nᴾ`. For `λ ≥ λ₀ᴾ`, `ε > 0`, `u ∈ W^2_p(Ω)`, `g ∈ W^1_p(Ω)` with
`Bu − g ∈ W̊^1_p(Ω)`, the functions `v = e^{−εt}u(x)`, `G = e^{−εt}g(x)` satisfy the hypotheses of
the parabolic estimate on `Q = (0, ∞) × Ω`, with `v_t + Lv − λv = e^{−εt}(Lu − λu − εu)`,
`G_t = −εG`. All `L_p(Q)` norms factor as `‖e^{−εt}‖_{L_p(0, ∞)}` times the `L_p(Ω)` norm, so
`‖D²u‖ + √λ‖Du‖ + λ‖u‖ ≤ Nᴾ(‖Lu − λu‖ + ‖Dg‖ + √λ‖g‖) + ε Nᴾ(‖u‖ + λ^{−1/2}‖g‖)`, and `ε ↓ 0`
gives the estimate with `λ₀ = λ₀ᴾ`, `N = Nᴾ`.

## Main statements

* `ReactionDiffusionLib.EllipticOblique.Internal.estimate_of_parabolic`

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  Exercise 5.2.3 (pp. 121–122), Section 9.3.
-/

@[expose] public section

namespace ReactionDiffusionLib.EllipticOblique.Internal

open MeasureTheory Filter Topology Set TauCeti.PDE ReactionDiffusionLib.ParabolicOblique
open ReactionDiffusionLib.Krylov hiding gradNorm
open scoped ENNReal NNReal

variable {d : ℕ}

/-- A function Lipschitz on the closure of a bounded set is bounded there. -/
theorem exists_bound_of_lip {Ω : Set (EuclideanSpace ℝ (Fin d))} (hb : Bornology.IsBounded Ω)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∃ L : ℝ≥0, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |f x - f y| ≤ L * dist x y) :
    ∃ C : ℝ, ∀ x ∈ closure Ω, |f x| ≤ C := by
  obtain ⟨L, hL⟩ := hf
  rcases (closure Ω).eq_empty_or_nonempty with he | ⟨x0, hx0⟩
  · exact ⟨0, by simp [he]⟩
  obtain ⟨R, hR⟩ := hb.closure.subset_closedBall x0
  refine ⟨|f x0| + L * R, fun x hx => ?_⟩
  have h1 := hL x hx x0 hx0
  have h2 : dist x x0 ≤ R := hR hx
  have h3 : |f x| ≤ |f x - f x0| + |f x0| := by
    have := abs_add_le (f x - f x0) (f x0); simpa using this
  nlinarith [L.coe_nonneg]

/-- Continuity on `Ω̄`, `Ω` bounded, gives uniform continuity of the `t`-independent lift. -/
theorem uniformContinuousOn_lift_of_continuousOn {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hb : Bornology.IsBounded Ω) {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (ha : ContinuousOn a (closure Ω)) :
    ∀ i j, UniformContinuousOn (fun z : ℝ × (Fin d → ℝ) => a (WithLp.toLp 2 z.2) i j)
      (parabolicCyl Ω ⊥) := by
  intro i j
  have hK : IsCompact (closure Ω) := hb.isCompact_closure
  have hc : ContinuousOn (fun x => a x i j) (closure Ω) :=
    (continuous_id.matrix_elem i j).comp_continuousOn ha
  have hu : UniformContinuousOn (fun x => a x i j) Ω :=
    (hK.uniformContinuousOn_of_continuous hc).mono subset_closure
  have hP : UniformContinuous (fun z : ℝ × (Fin d → ℝ) => WithLp.toLp 2 z.2) :=
    (PiLp.uniformContinuous_toLp 2 _).comp uniformContinuous_snd
  have hmaps : MapsTo (fun z : ℝ × (Fin d → ℝ) => WithLp.toLp 2 z.2) (parabolicCyl Ω ⊥) Ω :=
    fun z hz => hz.2
  exact hu.comp hP.uniformContinuousOn hmaps

theorem opE_liftE (ε lam : ℝ) (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℂ) (Du : Fin d → EuclideanSpace ℝ (Fin d) → ℂ)
    (D2u : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℂ) (z : ℝ × (Fin d → ℝ)) :
    liftE (Ch04c.expW' ε) u z +
        ∑ i, ∑ j, (a (WithLp.toLp 2 z.2) i j : ℂ) * liftE (Ch04c.expW ε) (D2u i j) z +
        ∑ i, (b i (WithLp.toLp 2 z.2) : ℂ) * liftE (Ch04c.expW ε) (Du i) z +
        (c (WithLp.toLp 2 z.2) : ℂ) * liftE (Ch04c.expW ε) u z -
        (lam : ℂ) * liftE (Ch04c.expW ε) u z =
      liftE (Ch04c.expW ε) (fun x => (∑ i, ∑ j, (a x i j : ℂ) * D2u i j x +
        ∑ i, (b i x : ℂ) * Du i x + (c x : ℂ) * u x - (lam : ℂ) * u x) - (ε : ℂ) * u x) z := by
  set e : ℂ := (Ch04c.expW ε z.1 : ℂ)
  set x := WithLp.toLp 2 z.2
  have h1 : ∑ i, ∑ j, (a x i j : ℂ) * liftE (Ch04c.expW ε) (D2u i j) z =
      e * ∑ i, ∑ j, (a x i j : ℂ) * D2u i j x := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      simp only [liftE]; ring
  have h2 : ∑ i, (b i x : ℂ) * liftE (Ch04c.expW ε) (Du i) z = e * ∑ i, (b i x : ℂ) * Du i x := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [liftE]; ring
  rw [h1, h2]
  simp only [liftE, Ch04c.expW', e, x, Ch04c.expW]
  push_cast
  ring

theorem bc_liftE (ζ : ℝ → ℝ) (β : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : EuclideanSpace ℝ (Fin d) → ℝ) (u g : EuclideanSpace ℝ (Fin d) → ℂ)
    (Du : Fin d → EuclideanSpace ℝ (Fin d) → ℂ) :
    (fun z : ℝ × (Fin d → ℝ) => ∑ i, (β i (WithLp.toLp 2 z.2) : ℂ) * liftE ζ (Du i) z +
        (γ (WithLp.toLp 2 z.2) : ℂ) * liftE ζ u z - liftE ζ g z) =
      liftE ζ (fun x => ∑ i, (β i x : ℂ) * Du i x + (γ x : ℂ) * u x - g x) := by
  funext z
  have h : ∑ i, (β i (WithLp.toLp 2 z.2) : ℂ) * liftE ζ (Du i) z =
      (ζ z.1 : ℂ) * ∑ i, (β i (WithLp.toLp 2 z.2) : ℂ) * Du i (WithLp.toLp 2 z.2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [liftE]; ring
  rw [h]
  simp only [liftE]
  ring

theorem expW'_eq_smul (ε : ℝ) : Ch04c.expW' ε = (-ε) • Ch04c.expW ε := by
  funext t
  simp [Ch04c.expW', Ch04c.expW]

/-- **The estimate clause of `elliptic_obliqueRobin_W2p`**, derived from the parabolic
theorem `ParabolicOblique.parabolic_obliqueRobin_W12p` by Krylov's Exercise 5.2.3 (damping
`e^{−εt}` on `T = 0`, `ε ↓ 0`). Same binders and the same quantifier structure as
`elliptic_obliqueRobin_W2p`; the conclusion is its clause (ii). -/
theorem estimate_of_parabolic (d : ℕ) (hd : 0 < d) {p : ℝ≥0∞} (hp : 1 < p) (hp' : p < ∞)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsC11Domain hd Ω)
    {κ K δ : ℝ} (hκ : 0 < κ ∧ κ < 1) (hK : 0 ≤ K) (hδ : 0 < δ)
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (β : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (γ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ha_symm : ∀ x ∈ Ω, ∀ i j, a x i j = a x j i)
    (ha_ell : ∀ x ∈ Ω, ∀ ξ : Fin d → ℝ,
      κ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j ∧
        ∑ i, ∑ j, a x i j * ξ i * ξ j ≤ κ⁻¹ * ∑ i, ξ i ^ 2)
    (ha_cont : ContinuousOn a (closure Ω))
    (hb_meas : ∀ i, AEMeasurable (b i) (volume.restrict Ω))
    (hb_bdd : ∀ i, ∀ x ∈ Ω, |b i x| ≤ K)
    (hc_meas : AEMeasurable c (volume.restrict Ω))
    (hc_bdd : ∀ x ∈ Ω, |c x| ≤ K)
    (hβ_lip : ∀ i, ∃ L : ℝ≥0, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |β i x - β i y| ≤ L * dist x y)
    (hγ_lip : ∃ L : ℝ≥0, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |γ x - γ y| ≤ L * dist x y)
    (hobl : ∀ x ∈ frontier Ω, δ ≤ |∑ i, β i x * c1OutwardNormal hd Ω x i|) :
    ∃ lam0 : ℝ, 0 < lam0 ∧ ∃ N : ℝ≥0, ∀ lam : ℝ, lam0 ≤ lam →
      ∀ u Du D2u, IsW2pSobolevOn p Ω u Du D2u →
        ∀ g Dg, IsW1pSobolevOn p Ω g Dg →
          IsW1pZeroOn p Ω (fun x => ∑ i, (β i x : ℂ) * Du i x + (γ x : ℂ) * u x - g x) →
          eLpNorm (hessNorm D2u) p (volume.restrict Ω) +
              ENNReal.ofReal (Real.sqrt lam) * eLpNorm (gradNorm Du) p (volume.restrict Ω) +
              ENNReal.ofReal lam * eLpNorm u p (volume.restrict Ω) ≤
            (N : ℝ≥0∞) *
              (eLpNorm (fun x => ∑ i, ∑ j, (a x i j : ℂ) * D2u i j x +
                  ∑ i, (b i x : ℂ) * Du i x + (c x : ℂ) * u x - (lam : ℂ) * u x) p
                  (volume.restrict Ω) +
                eLpNorm (gradNorm Dg) p (volume.restrict Ω) +
                ENNReal.ofReal (Real.sqrt lam) * eLpNorm g p (volume.restrict Ω)) := by
  have hp1 : 1 ≤ p := hp.le
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hpt : p ≠ ∞ := hp'.ne
  have hΩo : IsOpen Ω := hΩ.isOpen
  have hΩm : MeasurableSet Ω := hΩo.measurableSet
  have hΩb : Bornology.IsBounded Ω := hΩ.isBounded
  -- bounds for `β`, `γ` on `Ω̄`
  choose Cβ hCβ using fun i => exists_bound_of_lip hΩb (hβ_lip i)
  obtain ⟨Cγ, hCγ⟩ := exists_bound_of_lip hΩb hγ_lip
  set K' : ℝ := K + ∑ i, |Cβ i| + |Cγ| with hK'
  have hK'0 : 0 ≤ K' := by positivity
  have hKK' : K ≤ K' := by
    have : 0 ≤ ∑ i, |Cβ i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    linarith [abs_nonneg Cγ]
  have hmapsc : ∀ z ∈ closure (parabolicCyl Ω ⊥), WithLp.toLp 2 z.2 ∈ closure Ω := fun z hz =>
    map_mem_closure (f := fun z : ℝ × (Fin d → ℝ) => WithLp.toLp 2 z.2) continuous_toLp_snd' hz
      fun w hw => hw.2
  have hqmp := quasiMeasurePreserving_toLp_snd hΩm (⊥ : WithBot ℝ)
  -- the parabolic theorem for the `t`-independent lifts
  obtain ⟨lam0, hlam0, N, hP⟩ := parabolic_obliqueRobin_W12p d hd hp hp' hΩ hκ hK'0 hδ
    (θ := 1) (by norm_num)
    (fun z => a (WithLp.toLp 2 z.2)) (fun i z => b i (WithLp.toLp 2 z.2))
    (fun z => c (WithLp.toLp 2 z.2)) (fun i z => β i (WithLp.toLp 2 z.2))
    (fun z => γ (WithLp.toLp 2 z.2))
    (fun z hz i j => ha_symm _ hz.2 i j) (fun z hz ξ => ha_ell _ hz.2 ξ)
    (uniformContinuousOn_lift_of_continuousOn hΩb ha_cont)
    (fun i => (hb_meas i).comp_quasiMeasurePreserving hqmp)
    (fun i z hz => (hb_bdd i _ hz.2).trans hKK')
    (hc_meas.comp_quasiMeasurePreserving hqmp)
    (fun z hz => (hc_bdd _ hz.2).trans hKK')
    (fun i => by
      obtain ⟨L, hL⟩ := hβ_lip i
      exact ⟨L, fun t x hx y hy => by simpa using hL x hx y hy⟩)
    (fun i => ⟨0, fun t s x hx => by simp⟩)
    (fun i z hz => by
      refine (hCβ i _ (hmapsc z hz)).trans ((le_abs_self _).trans ?_)
      have h1 : |Cβ i| ≤ ∑ j, |Cβ j| :=
        Finset.single_le_sum (f := fun j => |Cβ j|) (fun j _ => abs_nonneg _)
          (Finset.mem_univ i)
      linarith [abs_nonneg Cγ])
    (by
      obtain ⟨L, hL⟩ := hγ_lip
      exact ⟨L, fun t x hx y hy => by simpa using hL x hx y hy⟩)
    ⟨0, fun t s x hx => by simp⟩
    (fun z hz => by
      refine (hCγ _ (hmapsc z hz)).trans ((le_abs_self _).trans ?_)
      have : 0 ≤ ∑ i, |Cβ i| := Finset.sum_nonneg fun i _ => abs_nonneg _
      linarith)
    (fun t x hx => by simpa using hobl x hx)
  refine ⟨lam0, hlam0, N, fun lam hlam u Du D2u hu g Dg hg hbc => ?_⟩
  have hlam_pos : 0 < lam := hlam0.trans_le hlam
  -- measurability of the data
  have mu := hu.1.aestronglyMeasurable
  have mDu := fun i => (hu.2.1 i).aestronglyMeasurable
  have mD2u := fun i j => (hu.2.2.1 i j).aestronglyMeasurable
  have mg := hg.1.aestronglyMeasurable
  have mDg := fun i => (hg.2.1 i).aestronglyMeasurable
  have ma : ∀ i j, AEStronglyMeasurable (fun x => (a x i j : ℂ)) (volume.restrict Ω) :=
    fun i j => (Complex.continuous_ofReal.comp_continuousOn
      (((continuous_id.matrix_elem i j).comp_continuousOn ha_cont).mono subset_closure)
      ).aestronglyMeasurable hΩm
  have mb : ∀ i, AEStronglyMeasurable (fun x => (b i x : ℂ)) (volume.restrict Ω) := fun i =>
    Complex.continuous_ofReal.comp_aestronglyMeasurable (hb_meas i).aestronglyMeasurable
  have mc : AEStronglyMeasurable (fun x => (c x : ℂ)) (volume.restrict Ω) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hc_meas.aestronglyMeasurable
  set F : EuclideanSpace ℝ (Fin d) → ℂ := fun x => ∑ i, ∑ j, (a x i j : ℂ) * D2u i j x +
    ∑ i, (b i x : ℂ) * Du i x + (c x : ℂ) * u x - (lam : ℂ) * u x with hFdef
  have mF : AEStronglyMeasurable F (volume.restrict Ω) := by
    refine ((((Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
      Finset.aestronglyMeasurable_fun_sum _ fun j _ => (ma i j).mul (mD2u i j)).add
      (Finset.aestronglyMeasurable_fun_sum _ fun i _ => (mb i).mul (mDu i))).add
      (mc.mul mu)).sub (mu.const_mul _))
  set H := eLpNorm (hessNorm D2u) p (volume.restrict Ω)
  set G := eLpNorm (gradNorm Du) p (volume.restrict Ω)
  set U := eLpNorm u p (volume.restrict Ω)
  set R := eLpNorm F p (volume.restrict Ω)
  set DG := eLpNorm (gradNorm Dg) p (volume.restrict Ω)
  set Gn := eLpNorm g p (volume.restrict Ω)
  set s := ENNReal.ofReal (Real.sqrt lam)
  set si := ENNReal.ofReal (Real.sqrt lam)⁻¹
  set M : ℝ≥0∞ := (N : ℝ≥0∞) * (U + si * Gn)
  have hMt : M ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.add_ne_top.2 ⟨hu.1.eLpNorm_lt_top.ne,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.1.eLpNorm_lt_top.ne⟩)
  -- the damped estimate, for every `ε > 0`
  have key : ∀ ε : ℝ, 0 < ε →
      H + s * G + ENNReal.ofReal lam * U ≤
        (N : ℝ≥0∞) * (R + DG + s * Gn) + ENNReal.ofReal ε * M := by
    intro ε hε
    have hw := Ch04c.isWeight_expW hε hp0 hpt
    have hc := Ch04c.continuous_expW ε
    set cc := eLpNorm (Ch04c.expW ε) p (volume.restrict (halfLine ((0 : ℝ) : WithBot ℝ)))
    have hc0 : cc ≠ 0 := Ch04c.eLpNorm_expW_ne_zero hp0
    have hct : cc ≠ ∞ := hw.memLp.eLpNorm_lt_top.ne
    have hv := isW12pSobolev_liftE hp0 hpt hΩm hw hu
    have hG := isLiftClassG_liftE hp0 hpt hΩm hw (contDiff_expW ε) hg
    have hB := isW01pZero_liftE hp1 hpt hΩo hε hbc
    rw [← bc_liftE] at hB
    have est := (hP ((0 : ℝ) : WithBot ℝ) lam hlam).2 _ _ _ _ hv _ _ _ hG hB
    have eop : (fun z => liftE (Ch04c.expW' ε) u z +
        ∑ i, ∑ j, (a (WithLp.toLp 2 z.2) i j : ℂ) * liftE (Ch04c.expW ε) (D2u i j) z +
        ∑ i, (b i (WithLp.toLp 2 z.2) : ℂ) * liftE (Ch04c.expW ε) (Du i) z +
        (c (WithLp.toLp 2 z.2) : ℂ) * liftE (Ch04c.expW ε) u z -
        (lam : ℂ) * liftE (Ch04c.expW ε) u z) =
        liftE (Ch04c.expW ε) (fun x => F x - (ε : ℂ) * u x) :=
      funext (opE_liftE ε lam a b c u Du D2u)
    rw [eop, eLpNorm_liftE hp0 hpt hΩm _ hc (show AEStronglyMeasurable
        (fun x => F x - (ε : ℂ) * u x) (volume.restrict Ω) from mF.sub (mu.const_mul _)),
      eLpNorm_hessNorm_liftE hp0 hpt hΩm _ hc mD2u,
      eLpNorm_gradNorm_liftE hp0 hpt hΩm _ hc mDu,
      eLpNorm_liftE hp0 hpt hΩm _ hc mu,
      eLpNorm_gradNorm_liftE hp0 hpt hΩm _ hc mDg,
      eLpNorm_liftE hp0 hpt hΩm _ hc mg,
      eLpNorm_liftE hp0 hpt hΩm _ hw.continuous' mg, expW'_eq_smul,
      eLpNorm_const_smul] at est
    have hR : eLpNorm (fun x => F x - (ε : ℂ) * u x) p (volume.restrict Ω) ≤
        R + ENNReal.ofReal ε * U := by
      refine (eLpNorm_sub_le (f := F) (g := fun x => (ε : ℂ) * u x) hp1).trans ?_
      gcongr
      change eLpNorm ((ε : ℂ) • u) p (volume.restrict Ω) ≤ _
      rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hε.le]
    have hε' : ‖-ε‖ₑ = ENNReal.ofReal ε := by
      rw [eNorm_neg, Real.eNorm_of_nonneg hε.le]
    rw [hε'] at est
    have h2 : cc * (H + s * G + ENNReal.ofReal lam * U) ≤
        cc * ((N : ℝ≥0∞) * (R + DG + s * Gn) + ENNReal.ofReal ε * M) := by
      calc cc * (H + s * G + ENNReal.ofReal lam * U)
          = cc * H + s * (cc * G) + ENNReal.ofReal lam * (cc * U) := by ring
        _ ≤ _ := ((le_add_left (le_refl _) : cc * H + s * (cc * G) + ENNReal.ofReal lam * (cc * U)
              ≤ eLpNorm (liftE ((-ε) • Ch04c.expW ε) u) p
                (volume.restrict (parabolicCyl Ω ((0 : ℝ) : WithBot ℝ))) +
                (cc * H + s * (cc * G) + ENNReal.ofReal lam * (cc * U))).trans_eq
                (by ring)).trans est
        _ ≤ (N : ℝ≥0∞) * (cc * (R + ENNReal.ofReal ε * U) + cc * DG + s * (cc * Gn) +
              si * (ENNReal.ofReal ε * cc * Gn)) := by
            gcongr
        _ = cc * ((N : ℝ≥0∞) * (R + DG + s * Gn) + ENNReal.ofReal ε * M) := by ring
    exact (ENNReal.mul_le_mul_iff_right hc0 hct).1 h2
  -- `ε ↓ 0`
  have hlim : Tendsto (fun n : ℕ => (N : ℝ≥0∞) * (R + DG + s * Gn) +
      ENNReal.ofReal (1 / ((n : ℝ) + 1)) * M) atTop
      (𝓝 ((N : ℝ≥0∞) * (R + DG + s * Gn))) := by
    have h0 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using (ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat)
    have := (tendsto_const_nhds (x := (N : ℝ≥0∞) * (R + DG + s * Gn))).add
      (ENNReal.Tendsto.mul_const h0 (Or.inr hMt))
    simpa using this
  exact ge_of_tendsto hlim (Eventually.of_forall fun n => key _ Nat.one_div_pos_of_nat)

end ReactionDiffusionLib.EllipticOblique.Internal

end
