/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch02.Translation
public import ReactionDiffusionLib.Krylov.Internal.Ch04b.Half
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.FunctionSpaces
public import ReactionDiffusionLib.ParabolicOblique.Internal.Flatten.FiniteT

/-!
# Time shifts of solutions of `t`-independent parabolic oblique problems

Step (i).1 of the derivation of the elliptic oblique/Robin theorem from the parabolic one
(existence part of `elliptic_obliqueRobin_W2p`). On `Q₀ = (0, ∞) × Ω` let `w ∈ W^{1,2}_p(Q₀)` solve
`w_t + A^{ij}D_{ij}w + B^iD_iw + Cw − λw = e^{−t}f(x)` with
`β^iD_iw + γw − e^{−t}g(x) ∈ W̊^{0,1}_p(Q₀)`, the coefficients depending on `x` only. If this
problem has at most one solution, then `e^{s}w(t + s, x) = w(t, x)` a.e. in `Q₀` for every
`s ≥ 0` (`shift_ae_eq_of_unique`): the shifted function solves the same problem.

## Main statements

* `isW01pZero_comp_add`: translation in `W̊^{0,1}_p`.
* `isW12pSobolev_shift_Q0`, `isW01pZero_shift_Q0`: forward time shifts preserve the classes on
  `Q₀`.
* `shift_ae_eq_of_unique`: time-shift invariance of the unique solution.

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  Exercise 5.2.3 (elliptic estimates from parabolic ones via `e^{−εt}u(x)`).
-/

@[expose] public section

namespace ReactionDiffusionLib.EllipticOblique.Existence

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique
open scoped ENNReal

variable {d : ℕ}

attribute [local instance] volume_isAddRightInvariant_prod

/-- The forward time shift by `s`: `z ↦ z + (s, 0)`. -/
abbrev tshift (s : ℝ) : ℝ × (Fin d → ℝ) := (s, 0)

/-- **Translation in `W̊^{0,1}_p`**: `h(· + w) ∈ W̊^{0,1}_p(Q − w)`. -/
theorem isW01pZero_comp_add {p : ℝ≥0∞} {Q : Set (ℝ × (Fin d → ℝ))} {h : ℝ × (Fin d → ℝ) → ℂ}
    (H : IsW01pZero p Q h) (w : ℝ × (Fin d → ℝ)) :
    IsW01pZero p ((· + w) ⁻¹' Q) (fun z => h (z + w)) := by
  obtain ⟨hh, hx, φ, hxL, hφ, hc, hcx⟩ := H
  have hm : ∀ g : ℝ × (Fin d → ℝ) → ℂ, MemLp g p (volume.restrict Q) →
      MemLp (fun z => g (z + w)) p (volume.restrict ((· + w) ⁻¹' Q)) := fun g hg => by
    exact hg.comp_measurePreserving (MeasurePreserving.restrict_preimage_emb
      (measurePreserving_add_right volume w)
      (MeasurableEquiv.addRight w).measurableEmbedding Q)
  refine ⟨hm h hh, fun i z => hx i (z + w), fun n z => φ n (z + w), fun i => hm _ (hxL i),
    fun n => ⟨(hφ n).1.comp (contDiff_id.add contDiff_const), ?_, ?_⟩, ?_, fun i => ?_⟩
  · exact (hφ n).2.1.comp_homeomorph (Homeomorph.addRight w)
  · change tsupport (φ n ∘ (Homeomorph.addRight w)) ⊆ _
    rw [tsupport_comp_eq_preimage]
    exact fun z hz => (hφ n).2.2 hz
  · refine hc.congr fun n => ?_
    exact (eLpNorm_comp_add Q (φ n - h) w p).symm
  · refine (hcx i).congr fun n => ?_
    have := eLpNorm_comp_add Q
      (fun z => fderiv ℝ (φ n) z (0, Pi.single i 1) - hx i z) w p
    rw [← this]
    congr 1
    funext z
    simp only [fderiv_comp_add_right]

theorem preimage_tshift_Q0 (Ω : Set (EuclideanSpace ℝ (Fin d))) (s : ℝ) :
    (· + tshift s) ⁻¹' parabolicCyl Ω ((0 : ℝ) : WithBot ℝ) =
      parabolicCyl Ω ((-s : ℝ) : WithBot ℝ) := by
  have h := Flatten.preimage_add_dirT_parabolicCyl Ω 0 s
  simp only [Krylov.dirT, Prod.smul_mk, smul_eq_mul, mul_one, smul_zero, zero_sub] at h
  exact h

theorem parabolicCyl_neg_inter_Q0 (Ω : Set (EuclideanSpace ℝ (Fin d))) {s : ℝ} (hs : 0 ≤ s) :
    parabolicCyl Ω ((-s : ℝ) : WithBot ℝ) ∩ {z | (0 : ℝ) < z.1} =
      parabolicCyl Ω ((0 : ℝ) : WithBot ℝ) := by
  ext z
  simp only [parabolicCyl, halfSpace, mem_inter_iff, mem_ofPred_eq, WithBot.coe_lt_coe]
  constructor
  · rintro ⟨⟨-, h2⟩, h3⟩
    exact ⟨h3, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨by linarith, h2⟩, h1⟩

theorem Q0_subset_parabolicCyl_neg (Ω : Set (EuclideanSpace ℝ (Fin d))) {s : ℝ} (hs : 0 ≤ s) :
    parabolicCyl Ω ((0 : ℝ) : WithBot ℝ) ⊆ parabolicCyl Ω ((-s : ℝ) : WithBot ℝ) := by
  rw [← parabolicCyl_neg_inter_Q0 Ω hs]
  exact inter_subset_left

/-- Forward time shifts preserve `W^{1,2}_p(Q₀)`. -/
theorem isW12pSobolev_shift_Q0 {p : ℝ≥0∞} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p (parabolicCyl Ω ((0 : ℝ) : WithBot ℝ)) u ut ux uxx) {s : ℝ}
    (hs : 0 ≤ s) :
    IsW12pSobolev p (parabolicCyl Ω ((0 : ℝ) : WithBot ℝ)) (fun z => u (z + tshift s))
      (fun z => ut (z + tshift s)) (fun i z => ux i (z + tshift s))
      (fun i j z => uxx i j (z + tshift s)) := by
  have h := hu.comp_add (tshift s)
  rw [preimage_tshift_Q0] at h
  exact h.mono (Q0_subset_parabolicCyl_neg Ω hs)

/-- Forward time shifts preserve `W̊^{0,1}_p(Q₀)`. -/
theorem isW01pZero_shift_Q0 {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {h : ℝ × (Fin d → ℝ) → ℂ}
    (H : IsW01pZero p (parabolicCyl Ω ((0 : ℝ) : WithBot ℝ)) h) {s : ℝ} (hs : 0 ≤ s) :
    IsW01pZero p (parabolicCyl Ω ((0 : ℝ) : WithBot ℝ)) (fun z => h (z + tshift s)) := by
  have h1 := isW01pZero_comp_add H (tshift s)
  rw [preimage_tshift_Q0] at h1
  have h2 := h1.restrict_time hp1 hp 0
  rwa [parabolicCyl_neg_inter_Q0 Ω hs] at h2

/-- A.e. statements on `Q₀` transfer to forward shifts. -/
theorem ae_shift_Q0 {Ω : Set (EuclideanSpace ℝ (Fin d))} {P : ℝ × (Fin d → ℝ) → Prop}
    (hP : ∀ᵐ z ∂(volume.restrict (parabolicCyl Ω ((0 : ℝ) : WithBot ℝ))), P z) {s : ℝ}
    (hs : 0 ≤ s) :
    ∀ᵐ z ∂(volume.restrict (parabolicCyl Ω ((0 : ℝ) : WithBot ℝ))), P (z + tshift s) := by
  have hmp := MeasurePreserving.restrict_preimage_emb
    (measurePreserving_add_right (volume : Measure (ℝ × (Fin d → ℝ))) (tshift s))
    (MeasurableEquiv.addRight (tshift s)).measurableEmbedding
    (parabolicCyl Ω ((0 : ℝ) : WithBot ℝ))
  have h1 := hmp.quasiMeasurePreserving.ae hP
  rw [preimage_tshift_Q0] at h1
  exact ae_restrict_of_ae_restrict_of_subset (Q0_subset_parabolicCyl_neg Ω hs) h1

theorem tshift_snd (z : ℝ × (Fin d → ℝ)) (s : ℝ) : (z + tshift s).2 = z.2 := by
  simp [tshift]

theorem tshift_fst (z : ℝ × (Fin d → ℝ)) (s : ℝ) : (z + tshift s).1 = z.1 + s := by
  simp [tshift]

/-- The parabolic operator `w_t + A^{ij}D_{ij}w + B^iD_iw + Cw − λw` with coefficients depending
on `x` only. -/
noncomputable def opP (A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (B : Fin d → (Fin d → ℝ) → ℝ)
    (C : (Fin d → ℝ) → ℝ) (lam : ℝ) (u ut : ℝ × (Fin d → ℝ) → ℂ)
    (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ) (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (z : ℝ × (Fin d → ℝ)) : ℂ :=
  ut z + ∑ i, ∑ j, (A z.2 i j : ℂ) * uxx i j z + ∑ i, (B i z.2 : ℂ) * ux i z +
    (C z.2 : ℂ) * u z - (lam : ℂ) * u z

/-- The boundary operator `β^iD_iw + γw` with coefficients depending on `x` only. -/
noncomputable def opB (β : Fin d → (Fin d → ℝ) → ℝ) (γ : (Fin d → ℝ) → ℝ)
    (u : ℝ × (Fin d → ℝ) → ℂ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ) (z : ℝ × (Fin d → ℝ)) : ℂ :=
  ∑ i, (β i z.2 : ℂ) * ux i z + (γ z.2 : ℂ) * u z

/-- The damped lift `e^{−t}h(x)`. -/
noncomputable def expLift (h : (Fin d → ℝ) → ℂ) (z : ℝ × (Fin d → ℝ)) : ℂ :=
  (Real.exp (-z.1) : ℂ) * h z.2

theorem expLift_shift (h : (Fin d → ℝ) → ℂ) (z : ℝ × (Fin d → ℝ)) (s : ℝ) :
    (Real.exp s : ℂ) * expLift h (z + tshift s) = expLift h z := by
  simp only [expLift, tshift_snd, tshift_fst]
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 3
  ring

theorem opP_shift (A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (B : Fin d → (Fin d → ℝ) → ℝ)
    (C : (Fin d → ℝ) → ℝ) (lam : ℝ) (u ut : ℝ × (Fin d → ℝ) → ℂ)
    (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ) (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) (c : ℂ)
    (s : ℝ) (z : ℝ × (Fin d → ℝ)) :
    opP A B C lam (fun z => c * u (z + tshift s)) (fun z => c * ut (z + tshift s))
        (fun i z => c * ux i (z + tshift s)) (fun i j z => c * uxx i j (z + tshift s)) z =
      c * opP A B C lam u ut ux uxx (z + tshift s) := by
  simp only [opP, tshift_snd, mul_add, mul_sub, Finset.mul_sum]
  congr 1
  · congr 1
    · congr 1
      · congr 1
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      · refine Finset.sum_congr rfl fun i _ => ?_
        ring
    · ring
  · ring

theorem opB_shift (β : Fin d → (Fin d → ℝ) → ℝ) (γ : (Fin d → ℝ) → ℝ)
    (u : ℝ × (Fin d → ℝ) → ℂ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ) (c : ℂ) (s : ℝ)
    (z : ℝ × (Fin d → ℝ)) :
    opB β γ (fun z => c * u (z + tshift s)) (fun i z => c * ux i (z + tshift s)) z =
      c * opB β γ u ux (z + tshift s) := by
  simp only [opB, tshift_snd, mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · ring

/-- **Time-shift invariance of the unique solution.** If the `t`-independent problem on `Q₀`
with data `e^{−t}f(x)`, `e^{−t}g(x)` has the solution `w` and at most one solution, then
`e^{s}w(· + (s, 0)) = w` a.e. in `Q₀`, for every `s ≥ 0`. -/
theorem shift_ae_eq_of_unique {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (B : Fin d → (Fin d → ℝ) → ℝ)
    (C : (Fin d → ℝ) → ℝ) (β : Fin d → (Fin d → ℝ) → ℝ) (γ : (Fin d → ℝ) → ℝ) (lam : ℝ)
    (f g : (Fin d → ℝ) → ℂ) {w wt : ℝ × (Fin d → ℝ) → ℂ} {wx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {wxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hw : IsW12pSobolev p (parabolicCyl Ω ((0 : ℝ) : WithBot ℝ)) w wt wx wxx)
    (heq : ∀ᵐ z ∂(volume.restrict (parabolicCyl Ω ((0 : ℝ) : WithBot ℝ))),
      opP A B C lam w wt wx wxx z = expLift f z)
    (hbd : IsW01pZero p (parabolicCyl Ω ((0 : ℝ) : WithBot ℝ))
      (fun z => opB β γ w wx z - expLift g z))
    (huniq : ∀ u' ut' ux' uxx',
      IsW12pSobolev p (parabolicCyl Ω ((0 : ℝ) : WithBot ℝ)) u' ut' ux' uxx' →
      (∀ᵐ z ∂(volume.restrict (parabolicCyl Ω ((0 : ℝ) : WithBot ℝ))),
        opP A B C lam u' ut' ux' uxx' z = expLift f z) →
      IsW01pZero p (parabolicCyl Ω ((0 : ℝ) : WithBot ℝ))
        (fun z => opB β γ u' ux' z - expLift g z) →
      u' =ᵐ[volume.restrict (parabolicCyl Ω ((0 : ℝ) : WithBot ℝ))] w)
    {s : ℝ} (hs : 0 ≤ s) :
    (fun z => (Real.exp s : ℂ) * w (z + tshift s)) =ᵐ[volume.restrict
      (parabolicCyl Ω ((0 : ℝ) : WithBot ℝ))] w := by
  set c : ℂ := (Real.exp s : ℂ)
  refine huniq _ (fun z => c * wt (z + tshift s)) (fun i z => c * wx i (z + tshift s))
    (fun i j z => c * wxx i j (z + tshift s)) ?_ ?_ ?_
  · have h := (isW12pSobolev_shift_Q0 hw hs).const_smul c
    exact h
  · filter_upwards [ae_shift_Q0 heq hs] with z hz
    rw [opP_shift, hz, expLift_shift]
  · have h := (isW01pZero_shift_Q0 hp1 hp hbd hs).smul c
    convert h using 1
    funext z
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [opB_shift, mul_sub, expLift_shift]

end ReactionDiffusionLib.EllipticOblique.Existence

end
