/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch02.HigherKMolApprox
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Kernel families for the mollification in `x`

A *kernel family* `K : (Fin d → ℕ) → (Fin d → ℝ) → ℝ` is a family of continuous compactly
supported kernels with `D_j (K β) = K (β + e_j)` along the coordinate lines; `K β` plays the role
of `D^β K 0`. Product kernels `K β x = Π_i ψ^{(β_i)}(x_i)` are kernel families; this avoids the
symmetry of mixed derivatives. The mollifiers `ρ_n = K_n 0` are products of normed bumps on `ℝ`
supported in `[−1/(n+1), 1/(n+1)]`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov.HigherK

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

variable {d : ℕ}

/-- A kernel family: `K β` continuous with compact support and `D_j (K β) = K (β + e_j)`. -/
def IsKernelFamily (K : (Fin d → ℕ) → (Fin d → ℝ) → ℝ) : Prop :=
  ∀ β, Continuous (K β) ∧ HasCompactSupport (K β) ∧ ∀ (j : Fin d) (x : Fin d → ℝ),
    HasDerivAt (fun s => K β (Function.update x j s)) (K (β + Pi.single j 1) x) (x j)

theorem IsKernelFamily.sub {K L : (Fin d → ℕ) → (Fin d → ℝ) → ℝ} (hK : IsKernelFamily K)
    (hL : IsKernelFamily L) : IsKernelFamily fun β => K β - L β := fun β =>
  ⟨(hK β).1.sub (hL β).1, (hK β).2.1.sub (hL β).2.1, fun j x => ((hK β).2.2 j x).sub
    ((hL β).2.2 j x)⟩

theorem IsKernelFamily.shift {K : (Fin d → ℕ) → (Fin d → ℝ) → ℝ} (hK : IsKernelFamily K)
    (γ : Fin d → ℕ) : IsKernelFamily fun β => K (γ + β) := fun β =>
  ⟨(hK _).1, (hK _).2.1, fun j x => by
    have h := (hK (γ + β)).2.2 j x
    rw [add_assoc] at h
    exact h⟩

/-- The product kernel `K β x = Π_i ψ^{(β_i)}(x_i)`. -/
noncomputable def prodKernel (ψ : ℝ → ℝ) (β : Fin d → ℕ) (x : Fin d → ℝ) : ℝ :=
  ∏ i, iteratedDeriv (β i) ψ (x i)

theorem iteratedDeriv_eq_zero_of_abs {ψ : ℝ → ℝ} {r : ℝ} (hψ : tsupport ψ ⊆ Metric.closedBall 0 r)
    (m : ℕ) {s : ℝ} (hs : r < |s|) : iteratedDeriv m ψ s = 0 := by
  rw [iteratedDeriv_eq_iteratedFDeriv]
  have : s ∉ Function.support (iteratedFDeriv ℝ m ψ) := fun h => by
    have := hψ (support_iteratedFDeriv_subset m h)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
    linarith
  simp [Function.notMem_support.1 this]

theorem isKernelFamily_prodKernel {ψ : ℝ → ℝ} (hψ : ∀ m : ℕ, ContDiff ℝ m ψ) {r : ℝ} (hr : 0 ≤ r)
    (hs : tsupport ψ ⊆ Metric.closedBall 0 r) : IsKernelFamily (prodKernel (d := d) ψ) := by
  have hc : ∀ m, Continuous (iteratedDeriv m ψ) := fun m =>
    (hψ m).continuous_iteratedDeriv m le_rfl
  have hd : ∀ m, Differentiable ℝ (iteratedDeriv m ψ) := fun m =>
    (hψ (m + 1)).differentiable_iteratedDeriv m (by exact_mod_cast Nat.lt_succ_self m)
  intro β
  refine ⟨continuous_finsetProd _ fun i _ => (hc _).comp (continuous_apply i),
    HasCompactSupport.intro (isCompact_closedBall (0 : Fin d → ℝ) r) fun x hx => ?_,
    fun j x => ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hr] at hx
    simp only [not_forall, not_le] at hx
    obtain ⟨i, hi⟩ := hx
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (iteratedDeriv_eq_zero_of_abs hs _ (by rwa [Real.norm_eq_abs] at hi))
  · have e : ∀ (γ : Fin d → ℕ) (s : ℝ), prodKernel ψ γ (Function.update x j s) =
        iteratedDeriv (γ j) ψ s * ∏ i ∈ {j}ᶜ, iteratedDeriv (γ i) ψ (x i) := fun γ s => by
      rw [prodKernel, Fintype.prod_eq_mul_prod_compl j, Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (by simpa using hi)]
    simp_rw [e]
    have e2 : prodKernel ψ (β + Pi.single j 1) x =
        iteratedDeriv (β j + 1) ψ (x j) * ∏ i ∈ {j}ᶜ, iteratedDeriv (β i) ψ (x i) := by
      rw [← Function.update_eq_self j x, e, Function.update_eq_self]
      congr 1
      · simp
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hij : i ≠ j := by simpa using hi
        simp [hij]
    rw [e2]
    refine HasDerivAt.mul_const ?_ _
    rw [iteratedDeriv_succ]
    exact ((hd (β j)) (x j)).hasDerivAt

/-- A smooth normed bump on `ℝ` supported in `[−r, r]`. -/
noncomputable def bumpR (r : ℝ) (hr : 0 < r) : ℝ → ℝ :=
  (⟨r / 2, r, half_pos hr, half_lt_self hr⟩ : ContDiffBump (0 : ℝ)).normed (volume : Measure ℝ)

/-- The mollifier `ρ_n x = Π_i φ_n(x_i)`, `φ_n` a normed bump supported in `[−r_n, r_n]`,
`r_n = 1/(n+1)`. -/
noncomputable def molKernel (n : ℕ) : (Fin d → ℕ) → (Fin d → ℝ) → ℝ :=
  prodKernel (bumpR (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat)

theorem isKernelFamily_molKernel (n : ℕ) : IsKernelFamily (molKernel (d := d) n) :=
  isKernelFamily_prodKernel (fun _ => ContDiffBump.contDiff_normed _)
    (Nat.one_div_pos_of_nat).le (by rw [bumpR, ContDiffBump.tsupport_normed_eq])

theorem molKernel_zero (n : ℕ) (x : Fin d → ℝ) :
    molKernel n 0 x = ∏ i, bumpR (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat (x i) := by
  simp [molKernel, prodKernel]

theorem molKernel_nonneg (n : ℕ) (x : Fin d → ℝ) : 0 ≤ molKernel n 0 x := by
  rw [molKernel_zero]
  exact Finset.prod_nonneg fun i _ => ContDiffBump.nonneg_normed _ _

theorem integral_molKernel (n : ℕ) : ∫ x, molKernel (d := d) n 0 x = 1 := by
  simp_rw [molKernel_zero]
  rw [integral_fintype_prod_volume_eq_prod
    (f := fun _ => bumpR (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat)]
  simp [bumpR, ContDiffBump.integral_normed]

theorem norm_lt_of_molKernel_ne (n : ℕ) (x : Fin d → ℝ) (h : molKernel n 0 x ≠ 0) :
    ‖x‖ < 1 / ((n : ℝ) + 1) := by
  rw [molKernel_zero] at h
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
  refine (pi_norm_lt_iff hpos).2 fun i => ?_
  have hi : bumpR (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat (x i) ≠ 0 := fun h0 =>
    h (Finset.prod_eq_zero (Finset.mem_univ i) h0)
  have := Function.mem_support.2 hi
  rw [bumpR, ContDiffBump.support_normed_eq, Metric.mem_ball, dist_zero_right] at this
  exact this

/-- **Mollification by `molKernel n 0` converges in `L_2(ℝ^{d+1}_T)`.** -/
theorem tendsto_eLpNorm_xmol_molKernel {T : WithBot ℝ} {g : ℝ × (Fin d → ℝ) → ℂ}
    (hg : MemLp g 2 (volume.restrict (halfSpace d T))) :
    Tendsto (fun n => eLpNorm (xmol g (molKernel n 0) - g) 2 (volume.restrict (halfSpace d T)))
      atTop (𝓝 0) :=
  tendsto_eLpNorm_xmol_sub hg (fun n => ((isKernelFamily_molKernel n) 0).1)
    (fun n => ((isKernelFamily_molKernel n) 0).2.1) molKernel_nonneg integral_molKernel
    norm_lt_of_molKernel_ne tendsto_one_div_add_atTop_nhds_zero_nat

end ReactionDiffusionLib.Krylov.HigherK

end
