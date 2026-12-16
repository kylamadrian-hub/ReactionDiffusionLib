/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch02.HigherKDefs
public import ReactionDiffusionLib.Krylov.Internal.Ch02.Lemma2_1_1

/-!
# Basic facts on `C^{1,k+2}` and `W^{1,k+2}_p` for general `k`

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96, §2.1–2.2.

* Since the coefficients `a = a(t)` do not depend on `x`, the spatial derivatives of a function
  of the class `C^{1,k+2}` (resp. `W^{1,k+2}_p`) are of the class `C^{1,2}` (resp. `W^{1,2}_p`):
  for `|α| ≤ k`, `D^α u` has the derivatives `∂_t D^α u`, `D_i D^α u`, `D_j D_i D^α u`
  (`IsC1k2Witness.isC12Witness`, `IsW1k2pSobolev.isW12pSobolev`). This is the reduction to
  `k = 0` in Krylov's proofs of Lemma 2.1.1 and Theorem 2.2.12.
* Derivatives of a function vanishing for large `|t| + |x|` vanish there as well.
* The `L_2` norm of `|Dⁿ v|` and the norms `‖ |D^α v| ‖` in terms of `gradNorm`, `hessNorm`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov.HigherK

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

variable {d : ℕ}

theorem sum_add_single (α : Fin d → ℕ) (j : Fin d) :
    ∑ i, (α + (Pi.single j 1 : Fin d → ℕ)) i = ∑ i, α i + 1 := by
  simp [Finset.sum_add_distrib]

/-! ### Reduction to `k = 0` -/

/-- `C^{1,k+2}(Ω) ∋ u ↦ D^α u ∈ C^{1,2}(Ω)` for `|α| ≤ k`. -/
theorem _root_.ReactionDiffusionLib.Krylov.IsC1k2Witness.isC12Witness
    {Ω : Set (ℝ × (Fin d → ℝ))} {k : ℕ}
    {D Dt : (Fin d → ℕ) → ℝ × (Fin d → ℝ) → ℂ} (h : IsC1k2Witness k Ω D Dt)
    {α : Fin d → ℕ} (hα : ∑ i, α i ≤ k) :
    IsC12Witness Ω (D α) (Dt α) (fun i => D (α + Pi.single i 1))
      (fun i j => D (α + Pi.single i 1 + Pi.single j 1)) :=
  ⟨h.2.1 α hα, fun i => h.1 α i (by omega),
    fun i j => h.1 _ j (by rw [sum_add_single]; omega),
    h.2.2.1 α (by omega), h.2.2.2 α hα, fun i => h.2.2.1 _ (by rw [sum_add_single]; omega),
    fun i j => h.2.2.1 _ (by rw [sum_add_single, sum_add_single]; omega)⟩

/-- `C^{1,k+2}(Ω̄) ∋ u ↦ D^α u ∈ C^{1,2}(Ω̄)` for `|α| ≤ k`. -/
theorem _root_.ReactionDiffusionLib.Krylov.IsC1k2BarWitness.isC12BarWitness
    {Ω : Set (ℝ × (Fin d → ℝ))} {k : ℕ}
    {D Dt : (Fin d → ℕ) → ℝ × (Fin d → ℝ) → ℂ} (h : IsC1k2BarWitness k Ω D Dt)
    {α : Fin d → ℕ} (hα : ∑ i, α i ≤ k) :
    IsC12BarWitness Ω (D α) (Dt α) (fun i => D (α + Pi.single i 1))
      (fun i j => D (α + Pi.single i 1 + Pi.single j 1)) :=
  ⟨h.2.1 α hα, fun i => h.1.1 α i (by omega),
    fun i j => h.1.1 _ j (by rw [sum_add_single]; omega),
    h.1.2 α (by omega), h.2.2 α hα, fun i => h.1.2 _ (by rw [sum_add_single]; omega),
    fun i j => h.1.2 _ (by rw [sum_add_single, sum_add_single]; omega)⟩

/-- **`W^{1,k+2}_p(Ω) ∋ u ↦ D^α u ∈ W^{1,2}_p(Ω)`** for `|α| ≤ k`, with the Sobolev derivatives
`∂_t D^α u`, `D_i D^α u`, `D_j D_i D^α u`. -/
theorem _root_.ReactionDiffusionLib.Krylov.IsW1k2pSobolev.isW12pSobolev
    {p : ℝ≥0∞} {Ω : Set (ℝ × (Fin d → ℝ))} {k : ℕ}
    {D Dt : (Fin d → ℕ) → ℝ × (Fin d → ℝ) → ℂ} (h : IsW1k2pSobolev p k Ω D Dt)
    {α : Fin d → ℕ} (hα : ∑ i, α i ≤ k) :
    IsW12pSobolev p Ω (D α) (Dt α) (fun i => D (α + Pi.single i 1))
      (fun i j => D (α + Pi.single i 1 + Pi.single j 1)) := by
  obtain ⟨h1, h2, v, vt, hv, hvL, hvtL, hc, hct⟩ := h
  have l1 : ∀ i : Fin d, ∑ l, (α + (Pi.single i 1 : Fin d → ℕ)) l ≤ k + 2 := fun i => by
    rw [sum_add_single]; omega
  have l2 : ∀ i j : Fin d,
      ∑ l, (α + (Pi.single i 1 : Fin d → ℕ) + (Pi.single j 1 : Fin d → ℕ)) l ≤ k + 2 :=
      fun i j => by
    rw [sum_add_single, sum_add_single]; omega
  exact ⟨h1 α (by omega), h2 α hα, fun i => h1 _ (l1 i), fun i j => h1 _ (l2 i j),
    fun n => v n α, fun n => vt n α, fun n i => v n (α + Pi.single i 1),
    fun n i j => v n (α + Pi.single i 1 + Pi.single j 1),
    fun n => (hv n).isC12BarWitness hα, fun n => ⟨hvL n α (by omega), hvtL n α hα,
      fun i => hvL n _ (l1 i), fun i j => hvL n _ (l2 i j)⟩,
    hc α (by omega), hct α hα, fun i => hc _ (l1 i), fun i j => hc _ (l2 i j)⟩

/-! ### Vanishing for large `|t| + |x|` -/

/-- If `u ∈ C^{1,k+2}(ℝ^{d+1}_T)` vanishes for `|t| + |x| > R`, so do all `D^α u`,
`|α| ≤ k + 2`. -/
theorem _root_.ReactionDiffusionLib.Krylov.IsC1k2Witness.eq_zero_of_large {T : WithBot ℝ} {k : ℕ}
    {D Dt : (Fin d → ℕ) → ℝ × (Fin d → ℝ) → ℂ} (h : IsC1k2Witness k (halfSpace d T) D Dt)
    {R : ℝ} (hR : ∀ z ∈ halfSpace d T, R < |z.1| + ‖z.2‖ → D 0 z = 0) :
    ∀ α : Fin d → ℕ, ∑ i, α i ≤ k + 2 →
      ∀ z ∈ halfSpace d T, R < |z.1| + ‖z.2‖ → D α z = 0 := by
  set U := halfSpace d T ∩ {z : ℝ × (Fin d → ℝ) | R < |z.1| + ‖z.2‖}
  have hU : IsOpen U := (isOpen_halfSpace d T).inter (isOpen_lt continuous_const (by fun_prop))
  suffices H : ∀ m, ∀ α : Fin d → ℕ, ∑ i, α i = m → m ≤ k + 2 →
      ∀ z ∈ halfSpace d T, R < |z.1| + ‖z.2‖ → D α z = 0 from
    fun α hα => H _ α rfl hα
  intro m
  induction m with
  | zero =>
    intro α hα _
    have : α = 0 := funext fun i => by
      have := (Finset.sum_eq_zero_iff.1 hα) i (Finset.mem_univ i); simpa using this
    subst this
    exact hR
  | succ m ih =>
    intro α hα hm z hz hzR
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ i, α i ≠ 0)
    set β : Fin d → ℕ := α - Pi.single j 1
    have hβ : β + Pi.single j 1 = α := funext fun i => by
      by_cases hi : i = j
      · subst hi; simp [β]; omega
      · simp [β, hi]
    have hβs : ∑ i, β i = m := by
      have := sum_add_single β j; rw [hβ] at this; omega
    have h0 : ∀ y ∈ U, D β y = 0 := fun y hy => ih β hβs (by omega) y hy.1 hy.2
    have hd := h.1 β j (by omega) z hz
    rw [hβ] at hd
    exact hasDerivAt_line_eq_zero hU ⟨hz, hzR⟩ h0 (hasDerivAt_dir_space j hd)

/-- If `u ∈ C^{1,k+2}(ℝ^{d+1}_T)` vanishes for `|t| + |x| > R`, then for `|α| ≤ k` the
functions `D^α u`, `∂_t D^α u`, `D_i D^α u`, `D_j D_i D^α u` are of the class `C_0`. -/
theorem _root_.ReactionDiffusionLib.Krylov.IsC1k2Witness.isC0On {T : WithBot ℝ} {k : ℕ}
    {D Dt : (Fin d → ℕ) → ℝ × (Fin d → ℝ) → ℂ} (h : IsC1k2Witness k (halfSpace d T) D Dt)
    {R : ℝ} (hR : ∀ z ∈ halfSpace d T, R < |z.1| + ‖z.2‖ → D 0 z = 0) {α : Fin d → ℕ}
    (hα : ∑ i, α i ≤ k) :
    IsC0On (halfSpace d T) R (D α) ∧ IsC0On (halfSpace d T) R (Dt α) ∧
      (∀ i, IsC0On (halfSpace d T) R (D (α + Pi.single i 1))) ∧
      ∀ i j, IsC0On (halfSpace d T) R (D (α + Pi.single i 1 + Pi.single j 1)) :=
  (h.isC12Witness hα).isC0On (h.eq_zero_of_large hR α (by omega))

/-! ### Norms -/

theorem sqrt_sum_unit (g : ℝ × (Fin d → ℝ) → ℂ) :
    (fun z => Real.sqrt (∑ _c : Unit, ‖g z‖ ^ 2)) = fun z => ‖g z‖ := by
  funext z
  simp [Real.sqrt_sq (norm_nonneg _)]

theorem eLpNorm_sqrt_sum_unit {p : ℝ≥0∞} {μ : Measure (ℝ × (Fin d → ℝ))}
    {g : ℝ × (Fin d → ℝ) → ℂ} (hg : AEStronglyMeasurable g μ) :
    eLpNorm (fun z => Real.sqrt (∑ _c : Unit, ‖g z‖ ^ 2)) p μ = eLpNorm g p μ := by
  rw [sqrt_sum_unit, eLpNorm_norm g hg]

theorem sqrt_sum_pair (V : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) :
    (fun z => Real.sqrt (∑ c : Fin d × Fin d, ‖V c.1 c.2 z‖ ^ 2)) = hessNorm V := by
  funext z
  rw [hessNorm, Fintype.sum_prod_type]

/-- `‖ |Dⁿ v| ‖²_{L_2} = Σ_{|α| = n} ‖ |D^α v| ‖²_{L_2}`. -/
theorem eLpNorm_dnNorm_sq {X ι : Type*} [MeasurableSpace X] [Fintype ι] {μ : Measure X}
    (n : ℕ) {V : (Fin d → ℕ) → ι → X → ℂ}
    (hV : ∀ α ∈ Finset.Nat.antidiagonalTuple d n, ∀ c, AEStronglyMeasurable (V α c) μ) :
    eLpNorm (dnNorm n V) 2 μ ^ 2 = ∑ α ∈ Finset.Nat.antidiagonalTuple d n,
      eLpNorm (fun z => Real.sqrt (∑ c, ‖V α c z‖ ^ 2)) 2 μ ^ 2 := by
  have hs : ∀ α ∈ Finset.Nat.antidiagonalTuple d n,
      AEStronglyMeasurable (fun z => ∑ c, ‖V α c z‖ ^ 2) μ := fun α hα =>
    Finset.aestronglyMeasurable_fun_sum _ fun c _ => (hV α hα c).norm.pow 2
  have hm : AEStronglyMeasurable (dnNorm n V) μ := by
    unfold dnNorm
    exact Real.continuous_sqrt.comp_aestronglyMeasurable
      (Finset.aestronglyMeasurable_fun_sum _ fun α hα => hs α hα)
  have hmα : ∀ α ∈ Finset.Nat.antidiagonalTuple d n,
      AEStronglyMeasurable (fun z => Real.sqrt (∑ c, ‖V α c z‖ ^ 2)) μ := fun α hα =>
    Real.continuous_sqrt.comp_aestronglyMeasurable (hs α hα)
  rw [eLpNorm_two_sq hm, Finset.sum_congr rfl fun α hα => eLpNorm_two_sq (hmα α hα),
    ← lintegral_finsetSum' _ fun α hα => (hmα α hα).eNorm.pow_const 2]
  refine lintegral_congr fun z => ?_
  have hsq : ∀ (s : ℝ), 0 ≤ s → ‖Real.sqrt s‖ₑ ^ 2 = ENNReal.ofReal s := fun s hs => by
    rw [eNorm_sq_eq_ofReal, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hs]
  rw [dnNorm, hsq _ (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
    ENNReal.ofReal_sum_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _]
  exact Finset.sum_congr rfl fun α _ =>
    (hsq _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm

/-- Summing termwise bounds in `ℓ²`: if `A² = Σ X_i²`, `B² = Σ Y_i²` and `c X_i ≤ M Y_i`, then
`c A ≤ M B`. -/
theorem mul_le_mul_of_sq_sum {ι : Type*} {s : Finset ι} {c M A B : ℝ≥0∞} {X Y : ι → ℝ≥0∞}
    (hA : A ^ 2 = ∑ i ∈ s, X i ^ 2) (hB : B ^ 2 = ∑ i ∈ s, Y i ^ 2)
    (h : ∀ i ∈ s, c * X i ≤ M * Y i) : c * A ≤ M * B := by
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, mul_pow, mul_pow, hA, hB, Finset.mul_sum,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => by
    rw [← mul_pow, ← mul_pow]; exact pow_le_pow_left' (h i hi) 2

end ReactionDiffusionLib.Krylov.HigherK

end
