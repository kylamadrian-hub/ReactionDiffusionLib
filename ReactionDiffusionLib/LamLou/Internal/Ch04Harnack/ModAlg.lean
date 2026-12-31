/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Bounded functions with a parabolic modulus (Lam–Lou, Theorem 4.2.2(1), internal)

Bookkeeping for the boundary data of the Harnack argument: `IsBddOn S f` (`‖f‖ ≤ M` on `S`)
and `HasModOn γ S f` (`‖f X − f Y‖ ≤ K (|x − y| + |t − s|^γ)` on `S`), closed under sums,
products of bounded functions, scalar multiples, time reversal and restriction.
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch04Harnack

open Set

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

variable {F : Type*} [NormedAddCommGroup F]

/-- `f` is bounded on `S`. -/
@[expose] def IsBddOn (S : Set (E × ℝ)) (f : E × ℝ → F) : Prop :=
  ∃ M : ℝ, ∀ X ∈ S, ‖f X‖ ≤ M

/-- `f` has the modulus `K (|x − y| + |t − s|^γ)` on `S`. -/
@[expose] def HasModOn (γ : ℝ) (S : Set (E × ℝ)) (f : E × ℝ → F) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ X ∈ S, ∀ Y ∈ S, ‖f X - f Y‖ ≤ K * (dist X.1 Y.1 + |X.2 - Y.2| ^ γ)

variable {S T : Set (E × ℝ)} {γ : ℝ}

namespace IsBddOn

theorem mono {f : E × ℝ → F} (h : IsBddOn S f) (hT : T ⊆ S) : IsBddOn T f := by
  obtain ⟨M, hM⟩ := h
  exact ⟨M, fun X hX => hM X (hT hX)⟩

theorem const (c : F) : IsBddOn S (fun _ => c) := ⟨‖c‖, fun _ _ => le_rfl⟩

theorem add {f g : E × ℝ → F} (hf : IsBddOn S f) (hg : IsBddOn S g) :
    IsBddOn S (fun X => f X + g X) := by
  obtain ⟨M, hM⟩ := hf
  obtain ⟨M', hM'⟩ := hg
  exact ⟨M + M', fun X hX => (norm_add_le _ _).trans (add_le_add (hM X hX) (hM' X hX))⟩

theorem neg {f : E × ℝ → F} (hf : IsBddOn S f) : IsBddOn S (fun X => -f X) := by
  obtain ⟨M, hM⟩ := hf
  exact ⟨M, fun X hX => by rw [norm_neg]; exact hM X hX⟩

theorem sub {f g : E × ℝ → F} (hf : IsBddOn S f) (hg : IsBddOn S g) :
    IsBddOn S (fun X => f X - g X) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem smul [NormedSpace ℝ F] {f : E × ℝ → ℝ} {g : E × ℝ → F} (hf : IsBddOn S f)
    (hg : IsBddOn S g) :
    IsBddOn S (fun X => f X • g X) := by
  obtain ⟨M, hM⟩ := hf
  obtain ⟨M', hM'⟩ := hg
  refine ⟨M * M', fun X hX => ?_⟩
  rw [norm_smul]
  exact mul_le_mul (hM X hX) (hM' X hX) (norm_nonneg _) ((norm_nonneg _).trans (hM X hX))

theorem mul {f g : E × ℝ → ℝ} (hf : IsBddOn S f) (hg : IsBddOn S g) :
    IsBddOn S (fun X => f X * g X) :=
  hf.smul hg

theorem sum {ι : Type*} (s : Finset ι) {f : ι → E × ℝ → F} (hf : ∀ i ∈ s, IsBddOn S (f i)) :
    IsBddOn S (fun X => ∑ i ∈ s, f i X) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (S := S) (0 : F)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem clm_apply {L : E × ℝ → E →L[ℝ] ℝ} {v : E × ℝ → E} (hL : IsBddOn S L)
    (hv : IsBddOn S v) : IsBddOn S (fun X => L X (v X)) := by
  obtain ⟨M, hM⟩ := hL
  obtain ⟨M', hM'⟩ := hv
  refine ⟨M * M', fun X hX => ((L X).le_opNorm _).trans ?_⟩
  exact mul_le_mul (hM X hX) (hM' X hX) (norm_nonneg _) ((norm_nonneg _).trans (hM X hX))

theorem timeReverse {f : E × ℝ → F} (hf : IsBddOn S f)
    (hS : ∀ X ∈ T, ((X.1, -X.2) : E × ℝ) ∈ S) :
    IsBddOn T (fun X => f (X.1, -X.2)) := by
  obtain ⟨M, hM⟩ := hf
  exact ⟨M, fun X hX => hM _ (hS X hX)⟩

end IsBddOn

namespace HasModOn

theorem mono {f : E × ℝ → F} (h : HasModOn γ S f) (hT : T ⊆ S) : HasModOn γ T f := by
  obtain ⟨K, hK, h⟩ := h
  exact ⟨K, hK, fun X hX Y hY => h X (hT hX) Y (hT hY)⟩

theorem const (c : F) : HasModOn γ S (fun _ => c) :=
  ⟨0, le_rfl, fun _ _ _ _ => by simp⟩

theorem add {f g : E × ℝ → F} (hf : HasModOn γ S f) (hg : HasModOn γ S g) :
    HasModOn γ S (fun X => f X + g X) := by
  obtain ⟨K, hK, hf⟩ := hf
  obtain ⟨K', hK', hg⟩ := hg
  refine ⟨K + K', add_nonneg hK hK', fun X hX Y hY => ?_⟩
  calc ‖f X + g X - (f Y + g Y)‖ = ‖(f X - f Y) + (g X - g Y)‖ := by congr 1; abel
    _ ≤ ‖f X - f Y‖ + ‖g X - g Y‖ := norm_add_le _ _
    _ ≤ _ := by rw [add_mul]; exact add_le_add (hf X hX Y hY) (hg X hX Y hY)

theorem neg {f : E × ℝ → F} (hf : HasModOn γ S f) : HasModOn γ S (fun X => -f X) := by
  obtain ⟨K, hK, hf⟩ := hf
  refine ⟨K, hK, fun X hX Y hY => ?_⟩
  rw [show -f X - -f Y = -(f X - f Y) by abel, norm_neg]
  exact hf X hX Y hY

theorem sub {f g : E × ℝ → F} (hf : HasModOn γ S f) (hg : HasModOn γ S g) :
    HasModOn γ S (fun X => f X - g X) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem smul [NormedSpace ℝ F] {f : E × ℝ → ℝ} {g : E × ℝ → F} (hf : HasModOn γ S f)
    (hg : HasModOn γ S g)
    (hfb : IsBddOn S f) (hgb : IsBddOn S g) : HasModOn γ S (fun X => f X • g X) := by
  obtain ⟨K, hK, hf⟩ := hf
  obtain ⟨K', hK', hg⟩ := hg
  obtain ⟨M, hM⟩ := hfb
  obtain ⟨M', hM'⟩ := hgb
  set M₁ := max M 0
  set M₂ := max M' 0
  refine ⟨M₁ * K' + M₂ * K, by positivity, fun X hX Y hY => ?_⟩
  have hd : 0 ≤ dist X.1 Y.1 + |X.2 - Y.2| ^ γ :=
    add_nonneg dist_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
  have h1 : ‖f X‖ ≤ M₁ := (hM X hX).trans (le_max_left _ _)
  have h2 : ‖g Y‖ ≤ M₂ := (hM' Y hY).trans (le_max_left _ _)
  calc ‖f X • g X - f Y • g Y‖ = ‖f X • (g X - g Y) + (f X - f Y) • g Y‖ := by
        congr 1; rw [smul_sub, sub_smul]; abel
    _ ≤ ‖f X‖ * ‖g X - g Y‖ + ‖f X - f Y‖ * ‖g Y‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul]
    _ ≤ M₁ * (K' * (dist X.1 Y.1 + |X.2 - Y.2| ^ γ)) +
        (K * (dist X.1 Y.1 + |X.2 - Y.2| ^ γ)) * M₂ :=
        add_le_add (mul_le_mul h1 (hg X hX Y hY) (norm_nonneg _) (le_max_right _ _))
          (mul_le_mul (hf X hX Y hY) h2 (norm_nonneg _) (by positivity))
    _ = _ := by ring

theorem mul {f g : E × ℝ → ℝ} (hf : HasModOn γ S f) (hg : HasModOn γ S g)
    (hfb : IsBddOn S f) (hgb : IsBddOn S g) : HasModOn γ S (fun X => f X * g X) :=
  hf.smul hg hfb hgb

theorem smul_const [NormedSpace ℝ F] {f : E × ℝ → ℝ} (hf : HasModOn γ S f) (v : F) :
    HasModOn γ S (fun X => f X • v) := by
  obtain ⟨K, hK, hf⟩ := hf
  refine ⟨K * ‖v‖, by positivity, fun X hX Y hY => ?_⟩
  rw [← sub_smul, norm_smul, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (hf X hX Y hY) (norm_nonneg _)

theorem const_mul {f : E × ℝ → ℝ} (hf : HasModOn γ S f) (r : ℝ) :
    HasModOn γ S (fun X => r * f X) := by
  obtain ⟨K, hK, hf⟩ := hf
  refine ⟨|r| * K, by positivity, fun X hX Y hY => ?_⟩
  rw [← mul_sub, norm_mul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf X hX Y hY) (abs_nonneg _)

theorem sum {ι : Type*} (s : Finset ι) {f : ι → E × ℝ → F}
    (hf : ∀ i ∈ s, HasModOn γ S (f i)) : HasModOn γ S (fun X => ∑ i ∈ s, f i X) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (γ := γ) (S := S) (0 : F)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem norm {f : E × ℝ → F} (hf : HasModOn γ S f) : HasModOn γ S (fun X => ‖f X‖) := by
  obtain ⟨K, hK, hf⟩ := hf
  exact ⟨K, hK, fun X hX Y hY => (abs_norm_sub_norm_le _ _).trans (hf X hX Y hY)⟩

/-- A function of `x` only, Lipschitz on the spatial projection. -/
theorem of_lipschitz {g : E → F} {L : ℝ} (hL : 0 ≤ L) {U : Set E}
    (hg : ∀ x ∈ U, ∀ y ∈ U, ‖g x - g y‖ ≤ L * dist x y) (hS : ∀ X ∈ S, X.1 ∈ U) :
    HasModOn γ S (fun X => g X.1) := by
  refine ⟨L, hL, fun X hX Y hY => (hg _ (hS X hX) _ (hS Y hY)).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))
    hL

theorem timeReverse {f : E × ℝ → F} (hf : HasModOn γ S f)
    (hS : ∀ X ∈ T, ((X.1, -X.2) : E × ℝ) ∈ S) :
    HasModOn γ T (fun X => f (X.1, -X.2)) := by
  obtain ⟨K, hK, hf⟩ := hf
  refine ⟨K, hK, fun X hX Y hY => ?_⟩
  have h := hf _ (hS X hX) _ (hS Y hY)
  rwa [show -X.2 - -Y.2 = -(X.2 - Y.2) by ring, abs_neg] at h

end HasModOn

end ReactionDiffusionLib.LamLou.Internal.Ch04Harnack

end
