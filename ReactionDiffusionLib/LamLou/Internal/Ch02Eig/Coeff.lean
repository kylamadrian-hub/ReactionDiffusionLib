/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicObliqueSetting
public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.Coord
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.Periodic
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.HolderExt
import ReactionDiffusionLib.LamLou.Internal.Comparison.Weight
import ReactionDiffusionLib.ObliqueProblem.Internal.DomainBridge.Normal
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Setting

/-!
# Coefficients of Lam–Lou, Theorem 2.1.1, on all times (internal)

Consequences of the hypotheses of Lam–Lou, Theorem 2.1.1 (the Chapter 1 setting on
`Ω̄ × [0, T]` and `T`-periodicity), for all times:

* `symmT a`: the symmetric part `(a + aᵀ)/2` of the coefficient matrix (same quadratic form);
* `coeff_facts`: `a, b, c` continuous on `Ω̄ × ℝ`, bounded by some `Λ`, and `a` uniformly
  elliptic on `Ω × ℝ`;
* `boundary_facts`: `p, p⁰` continuous and bounded on `∂Ω × ℝ`, and the uniform obliqueness
  `δ ≤ ⟪p, −n_in⟫` on `∂Ω × ℝ` for some `δ > 0`.
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Eig

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE
  ReactionDiffusionLib.LamLou.Internal.Ch02Evol
open scoped ENNReal NNReal RealInnerProductSpace

variable {N : ℕ}

/-- The symmetric part `(a + aᵀ)/2` of a matrix-valued coefficient. -/
def symmT (a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ) :
    EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ :=
  fun X => Matrix.of fun i j => (a X i j + a X j i) / 2

theorem symmT_apply (a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
    (X : EuclideanSpace ℝ (Fin N) × ℝ) (i j : Fin N) : symmT a X i j = (a X i j + a X j i) / 2 :=
  rfl

theorem symmT_symm (a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
    (X : EuclideanSpace ℝ (Fin N) × ℝ) (i j : Fin N) : symmT a X i j = symmT a X j i := by
  simp only [symmT_apply]; ring

/-- Contracting the symmetric part with a symmetric array gives the same value. -/
theorem sum_symmT_mul (a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
    (X : EuclideanSpace ℝ (Fin N) × ℝ) {M : Fin N → Fin N → ℝ} (hM : ∀ i j, M i j = M j i) :
    ∑ i, ∑ j, symmT a X i j * M i j = ∑ i, ∑ j, a X i j * M i j :=
  PrincipalEigen.sum_symmPart_mul_of_symm (a := fun _ => a X) 0 hM

theorem sum_symmT_quad (a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
    (X : EuclideanSpace ℝ (Fin N) × ℝ) (ξ : Fin N → ℝ) :
    ∑ i, ∑ j, symmT a X i j * ξ i * ξ j = ∑ i, ∑ j, a X i j * ξ i * ξ j := by
  have := sum_symmT_mul a X (M := fun i j => ξ i * ξ j) fun i j => mul_comm _ _
  simpa only [mul_assoc] using this

/-- The entries of a continuous matrix-valued map are continuous. -/
theorem continuousOn_entry {A : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {s : Set (EuclideanSpace ℝ (Fin N) × ℝ)} (hA : ContinuousOn A s) (i j : Fin N) :
    ContinuousOn (fun X => A X i j) s :=
  (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hA)

theorem continuousOn_symmT {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {s : Set (EuclideanSpace ℝ (Fin N) × ℝ)} (ha : ContinuousOn a s) :
    ContinuousOn (symmT a) s :=
  continuousOn_pi.2 fun i => continuousOn_pi.2 fun j =>
    ((continuousOn_entry ha i j).add (continuousOn_entry ha j i)).div_const 2

variable {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
  {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}

theorem setting_isCompact_closure (hset : IsParabolicObliqueSetting Ω T a b c p p0) :
    IsCompact (closure Ω) :=
  (isSmoothConnectedDomain_iff.mp hset.1.1).1.isBounded.isCompact_closure

theorem setting_isCompact_frontier (hset : IsParabolicObliqueSetting Ω T a b c p p0) :
    IsCompact (frontier Ω) :=
  (setting_isCompact_closure hset).of_isClosed_subset isClosed_frontier frontier_subset_closure

/-- **Interior coefficients on all times**: continuity on `Ω̄ × ℝ`, bounds and ellipticity. -/
theorem coeff_facts (hset : IsParabolicObliqueSetting Ω T a b c p p0)
    (hper : ∀ x ∈ closure Ω, ∀ t : ℝ,
      a (x, t + T) = a (x, t) ∧ b (x, t + T) = b (x, t) ∧ c (x, t + T) = c (x, t)) :
    ContinuousOn a (closure Ω ×ˢ univ) ∧ ContinuousOn b (closure Ω ×ˢ univ) ∧
      ContinuousOn c (closure Ω ×ˢ univ) ∧
      (∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ x ∈ closure Ω, ∀ t : ℝ,
        (∀ i j, |a (x, t) i j| ≤ Λ) ∧ ‖b (x, t)‖ ≤ Λ ∧ |c (x, t)| ≤ Λ) ∧
      ∃ lam0 : ℝ, 0 < lam0 ∧ ∀ x ∈ Ω, ∀ t : ℝ, ∀ ξ : EuclideanSpace ℝ (Fin N),
        lam0 * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a (x, t) i j * ξ i * ξ j := by
  have hK := setting_isCompact_closure hset
  obtain ⟨⟨-, hT, hac, hbc, hcc, lam0, hlam0, hell⟩, -, -⟩ := hset
  have hcl : IsClosed (closure Ω) := isClosed_closure
  have hpa : ∀ x ∈ closure Ω, ∀ t, a (x, t + T) = a (x, t) := fun x hx t => (hper x hx t).1
  have hpb : ∀ x ∈ closure Ω, ∀ t, b (x, t + T) = b (x, t) := fun x hx t => (hper x hx t).2.1
  have hpc : ∀ x ∈ closure Ω, ∀ t, c (x, t + T) = c (x, t) := fun x hx t => (hper x hx t).2.2
  refine ⟨continuousOn_univ_of_periodic hcl hT hac hpa,
    continuousOn_univ_of_periodic hcl hT hbc hpb, continuousOn_univ_of_periodic hcl hT hcc hpc,
    ?_, lam0, hlam0, forall_of_periodic_Ioc (S := Ω) (f := a) hT
      (fun x hx t => hpa x (subset_closure hx) t)
      (P := fun _ v => ∀ ξ : EuclideanSpace ℝ (Fin N), lam0 * ‖ξ‖ ^ 2 ≤
        ∑ i, ∑ j, v i j * ξ i * ξ j) fun x hx s hs ξ => hell (x, s) ⟨hx, hs⟩ ξ⟩
  have hae : ∀ i j, ∃ C, 0 ≤ C ∧ ∀ x ∈ closure Ω, ∀ t, ‖a (x, t) i j‖ ≤ C := fun i j =>
    exists_bound_of_periodic (f := fun X => a X i j) hK hT
      (continuousOn_entry hac i j)
      fun x hx t => by simp only [hpa x hx t]
  choose Ca hCa0 hCa using hae
  obtain ⟨Cb, hCb0, hCb⟩ := exists_bound_of_periodic hK hT hbc hpb
  obtain ⟨Cc, hCc0, hCc⟩ := exists_bound_of_periodic hK hT hcc hpc
  have hs0 : 0 ≤ ∑ i, ∑ j, Ca i j := Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => hCa0 i j
  have hsum : ∀ i j, Ca i j ≤ ∑ i, ∑ j, Ca i j := fun i j =>
    (Finset.single_le_sum (f := fun j => Ca i j) (fun j _ => hCa0 i j)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, Ca i j)
        (fun i _ => Finset.sum_nonneg fun j _ => hCa0 i j) (Finset.mem_univ i))
  refine ⟨∑ i, ∑ j, Ca i j + Cb + Cc, by positivity, fun x hx t => ⟨fun i j => ?_, ?_, ?_⟩⟩
  · have := hCa i j x hx t
    rw [Real.norm_eq_abs] at this
    linarith [hsum i j]
  · linarith [hCb x hx t]
  · have := hCc x hx t
    rw [Real.norm_eq_abs] at this
    linarith

/-- **Boundary coefficients on all times**: continuity and bounds on `∂Ω × ℝ`, uniform
obliqueness. -/
theorem boundary_facts (hN : 0 < N) (hset : IsParabolicObliqueSetting Ω T a b c p p0)
    (hpper : ∀ x ∈ frontier Ω, ∀ t : ℝ, p (x, t + T) = p (x, t) ∧ p0 (x, t + T) = p0 (x, t))
    (hp : ∃ θ L : ℝ, 1 / 2 < θ ∧ θ ≤ 1 ∧ ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω, ∀ t s : ℝ,
      ‖p (x, t) - p (y, s)‖ ≤ L * (dist x y + |t - s| ^ θ) ∧
        |p0 (x, t) - p0 (y, s)| ≤ L * (dist x y + |t - s| ^ θ)) :
    ContinuousOn p (frontier Ω ×ˢ univ) ∧ ContinuousOn p0 (frontier Ω ×ˢ univ) ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ frontier Ω, ∀ t : ℝ, ‖p (x, t)‖ ≤ B ∧ |p0 (x, t)| ≤ B) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ frontier Ω, ∀ t : ℝ, δ ≤ ⟪p (x, t), -inwardUnitNormal Ω x⟫ := by
  obtain ⟨θ, L, hθ, -, hpL⟩ := hp
  have hθ0 : 0 < θ := by linarith
  have hT := hset.1.2.1
  have hKf := setting_isCompact_frontier hset
  have hpc : ContinuousOn p (frontier Ω ×ˢ univ) :=
    continuousOn_of_hdist (L := L) hθ0 fun X hX Y hY => (hpL X.1 hX.1 Y.1 hY.1 X.2 Y.2).1
  have hp0c : ContinuousOn p0 (frontier Ω ×ˢ univ) :=
    continuousOn_of_hdist (L := L) hθ0 fun X hX Y hY => by
      rw [Real.norm_eq_abs]; exact (hpL X.1 hX.1 Y.1 hY.1 X.2 Y.2).2
  have hsub : frontier Ω ×ˢ Icc 0 T ⊆ frontier Ω ×ˢ univ := prod_mono subset_rfl (subset_univ _)
  obtain ⟨B1, hB10, hB1⟩ := exists_bound_of_periodic hKf hT (hpc.mono hsub)
    fun x hx t => (hpper x hx t).1
  obtain ⟨B2, hB20, hB2⟩ := exists_bound_of_periodic hKf hT (hp0c.mono hsub)
    fun x hx t => (hpper x hx t).2
  refine ⟨hpc, hp0c, ⟨B1 + B2, by positivity, fun x hx t => ⟨?_, ?_⟩⟩, ?_⟩
  · linarith [hB1 x hx t]
  · have := hB2 x hx t
    rw [Real.norm_eq_abs] at this
    linarith
  -- uniform obliqueness
  rcases (frontier Ω).eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, fun x hx => by simp [he] at hx⟩
  have hα := Comparison.isC2AlphaDomain_of_smooth hset.1.1 hN
  set f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ := fun X => ⟪p X, -inwardUnitNormal Ω X.1⟫ with hf
  have hfc : ContinuousOn f (frontier Ω ×ˢ Icc 0 T) := by
    have hn : ContinuousOn (fun X : EuclideanSpace ℝ (Fin N) × ℝ => c1OutwardNormal hN Ω X.1)
        (frontier Ω ×ˢ Icc 0 T) :=
      (continuousOn_c1OutwardNormal hα.isC11Domain.isC1Domain).comp continuous_fst.continuousOn
        fun X hX => hX.1
    refine ((hpc.mono hsub).inner hn).congr fun X _ => ?_
    simp only [hf, ObliqueProblem.c1OutwardNormal_eq_neg_inwardUnitNormal hα]
  obtain ⟨X₀, hX₀, hmin⟩ := (hKf.prod isCompact_Icc).exists_isMinOn
    (hne.prod (nonempty_Icc.2 hT.le)) hfc
  refine ⟨f X₀, hset.2.1 X₀ hX₀, forall_of_periodic_Icc (S := frontier Ω) (f := p) hT
    (fun x hx t => (hpper x hx t).1) (P := fun x v => f X₀ ≤ ⟪v, -inwardUnitNormal Ω x⟫)
    fun x hx s hs => hmin (show (x, s) ∈ frontier Ω ×ˢ Icc 0 T from ⟨hx, hs⟩)⟩

end ReactionDiffusionLib.LamLou.Internal.Ch02Eig

end
