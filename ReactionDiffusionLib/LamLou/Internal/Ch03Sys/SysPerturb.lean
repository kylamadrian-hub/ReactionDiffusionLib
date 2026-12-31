/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Comparison.Weight
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting

/-!
# Perturbation of a positive eigenfunction of a cooperative system

For a componentwise positive strong solution `φ` of the system
`L_k φ_k = ∑_l c_{kl} φ_l + λ₁ φ_k` in `Ω` (Lam–Lou, (3.11)), and `ε > 0`, the functions
`ψ_k = φ_k + t δ h_k` (`|t| ≤ 1`), with `h_k` a boundary weight for `B_k`
(`B_k h_k < 0` on `∂Ω`, `Comparison.exists_boundary_weight`) and `δ > 0` small, stay positive on
`Ω̄` and satisfy `|L_k ψ_k − ∑_l c_{kl} ψ_l − λ₁ ψ_k| ≤ (ε/2) ψ_k` a.e. in `Ω`. This is the
system form of `Comparison.exists_perturbation`, used in the comparison arguments behind
Lam–Lou, Lemmas 3.2.9 and 3.2.10.

## Main statements

* `exists_pos_le_of_pos`, `exists_sys_bounds`, `exists_sys_perturbation`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Sys

open MeasureTheory Metric Set Filter Topology TauCeti.PDE ReactionDiffusionLib.GilbargTrudinger
open ReactionDiffusionLib.LamLou.Internal.Comparison
open scoped ENNReal RealInnerProductSpace ContDiff NNReal

variable {N K : ℕ}

/-- Finitely many positive numbers have a common positive lower bound. -/
theorem exists_pos_le_of_pos (f : Fin K → ℝ) (hf : ∀ k, 0 < f k) :
    ∃ m > 0, ∀ k, m ≤ f k := by
  set S := ∑ k, (f k)⁻¹ with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => (inv_pos.2 (hf k)).le
  refine ⟨(1 + S)⁻¹, by positivity, fun k => ?_⟩
  have h1 : (f k)⁻¹ ≤ S := Finset.single_le_sum (f := fun k => (f k)⁻¹)
    (fun k _ => (inv_pos.2 (hf k)).le) (Finset.mem_univ k)
  rw [inv_le_comm₀ (by positivity) (hf k)]
  linarith

/-- Positive continuous functions on a compact closure have a common positive lower bound;
continuous functions have a common upper bound. -/
theorem exists_sys_bounds {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hcpt : IsCompact (closure Ω)) (hne : Ω.Nonempty) {φ : Fin K → EuclideanSpace ℝ (Fin N) → ℝ}
    (hφc : ∀ k, ContinuousOn (φ k) (closure Ω)) (hφpos : ∀ k, ∀ x ∈ closure Ω, 0 < φ k x) :
    ∃ m > 0, ∀ k, ∀ x ∈ closure Ω, m ≤ φ k x := by
  have h : ∀ k, ∃ m > 0, ∀ x ∈ closure Ω, m ≤ φ k x := fun k => by
    obtain ⟨z, hz, hmin⟩ := hcpt.exists_isMinOn hne.closure (hφc k)
    exact ⟨φ k z, hφpos k z hz, fun x hx => hmin hx⟩
  choose m hm hmle using h
  obtain ⟨m₀, hm₀, hle⟩ := exists_pos_le_of_pos m hm
  exact ⟨m₀, hm₀, fun k x hx => (hle k).trans (hmle k x hx)⟩

/-- **Perturbation of a positive eigenfunction of a cooperative system** (system form of
`Comparison.exists_perturbation`). -/
theorem exists_sys_perturbation {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω)
    {a : Fin K → EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {b p : Fin K → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p0 : Fin K → EuclideanSpace ℝ (Fin N) → ℝ}
    {C : EuclideanSpace ℝ (Fin N) → Matrix (Fin K) (Fin K) ℝ} {B B' : ℝ}
    (hB : ∀ k, ∀ x ∈ Ω, (∀ i j, |a k x i j| ≤ B) ∧ ‖b k x‖ ≤ B ∧ |(0 : ℝ)| ≤ B)
    (hCB : ∀ x ∈ Ω, ∀ k l, |C x k l| ≤ B')
    (hp : ∀ k, ∀ x ∈ frontier Ω, 0 < ⟪p k x, -inwardUnitNormal Ω x⟫)
    (hp0 : ∀ k, ∀ x ∈ frontier Ω, 0 ≤ p0 k x) {lam1 : ℝ}
    {φ : Fin K → EuclideanSpace ℝ (Fin N) → ℝ}
    {Dφ : Fin K → Fin N → EuclideanSpace ℝ (Fin N) → ℝ}
    {D2φ : Fin K → Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ}
    (hφc : ∀ k, ContinuousOn (φ k) (closure Ω))
    (hφL : ∀ k, ∀ᵐ x ∂(volume.restrict Ω), -strongOp (a k) (b k) (fun _ => 0) (φ k) (Dφ k)
      (D2φ k) x = ∑ l, C x k l * φ l x + lam1 * φ k x)
    (hφpos : ∀ k, ∀ x ∈ closure Ω, 0 < φ k x) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : Fin K → EuclideanSpace ℝ (Fin N) → ℝ, ∃ δ > 0, (∀ k, ContDiff ℝ 2 (h k)) ∧
      (∀ k, ∀ z ∈ frontier Ω, ∑ i, p k z i * classD (h k) i z + p0 k z * h k z < 0) ∧
      ∀ t : ℝ, |t| ≤ 1 → (∀ k, ∀ x ∈ closure Ω, 0 < φ k x + t * δ * h k x) ∧
        ∀ k, ∀ᵐ x ∂(volume.restrict Ω), |-strongOp (a k) (b k) (fun _ => 0)
          (fun x => 1 * φ k x + t * δ * h k x)
          (fun i x => 1 * Dφ k i x + t * δ * classD (h k) i x)
          (fun i j x => 1 * D2φ k i j x + t * δ * classD2 (h k) i j x) x -
            ∑ l, C x k l * (φ l x + t * δ * h l x) - lam1 * (φ k x + t * δ * h k x)| ≤
          ε / 2 * (φ k x + t * δ * h k x) := by
  have hΩb := (isSmoothConnectedDomain_iff.mp hΩ).1
  have hΩo := hΩb.isOpen
  have hcpt := hΩb.isBounded.isCompact_closure
  have hne := (isSmoothConnectedDomain_iff.mp hΩ).2.nonempty
  choose h hh2 _hh0 hhB using fun k => exists_boundary_weight hΩ (hp k) (hp0 k)
  choose M hM using fun k => exists_abs_nonDivergenceOp_le hΩb.isBounded (hB k) (hh2 k)
  have hHk : ∀ k, ∃ H, ∀ x ∈ closure Ω, |h k x| ≤ H := fun k => by
    obtain ⟨H, hH⟩ := hcpt.exists_bound_of_continuousOn (hh2 k).continuous.continuousOn
    exact ⟨H, fun x hx => (Real.norm_eq_abs _) ▸ hH x hx⟩
  choose Hk hHk using hHk
  set H := ∑ k, |Hk k| with hHdef
  have hH0 : 0 ≤ H := Finset.sum_nonneg fun k _ => abs_nonneg _
  have hHx : ∀ k, ∀ x ∈ closure Ω, |h k x| ≤ H := fun k x hx =>
    (hHk k x hx).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun k => |Hk k|)
      (fun k _ => abs_nonneg _) (Finset.mem_univ k)))
  obtain ⟨m, hm, hmφ⟩ := exists_sys_bounds hcpt hne hφc hφpos
  set Mt := ∑ k, |M k| + K * (|B'| * H) + |lam1| * H with hMt
  have hMk : ∀ k, |M k| ≤ ∑ k, |M k| := fun k => Finset.single_le_sum
    (f := fun k => |M k|) (fun k _ => abs_nonneg _) (Finset.mem_univ k)
  have hMt0 : 0 ≤ Mt := by
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => abs_nonneg (M k)
    positivity
  set δ := min (m / (2 * (H + 1))) (ε * m / (4 * (Mt + 1))) with hδdef
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ1 : δ * H ≤ m / 2 := by
    have h1 : δ ≤ m / (2 * (H + 1)) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hδ2 : δ * Mt ≤ ε * m / 4 := by
    have h1 : δ ≤ ε * m / (4 * (Mt + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hpert : ∀ t : ℝ, |t| ≤ 1 → ∀ k, ∀ x ∈ closure Ω, |t * δ * h k x| ≤ m / 2 :=
    fun t ht k x hx => by
      rw [abs_mul, abs_mul, abs_of_pos hδ]
      calc |t| * δ * |h k x| ≤ 1 * δ * H :=
            mul_le_mul (mul_le_mul_of_nonneg_right ht hδ.le) (hHx k x hx) (abs_nonneg _)
              (by positivity)
        _ ≤ m / 2 := by linarith
  refine ⟨h, δ, hδ, hh2, hhB, fun t ht => ⟨fun k x hx => ?_, fun k => ?_⟩⟩
  · have h1 := hpert t ht k x hx
    have h2 := hmφ k x hx
    linarith [neg_abs_le (t * δ * h k x)]
  · filter_upwards [hφL k, ae_restrict_mem hΩo.measurableSet] with x hx hxΩ
    rw [strongOp_lin, strongOp_classD]
    have hxc := subset_closure hxΩ
    set Nh := nonDivergenceOp (a k) (b k) (fun _ => 0) (h k) x
    set Sh := ∑ l, C x k l * h l x
    have hsum : ∑ l, C x k l * (φ l x + t * δ * h l x) = ∑ l, C x k l * φ l x + t * δ * Sh := by
      simp only [Sh, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun l _ => by ring
    have e : -(1 * strongOp (a k) (b k) (fun _ => 0) (φ k) (Dφ k) (D2φ k) x + t * δ * Nh) -
        ∑ l, C x k l * (φ l x + t * δ * h l x) - lam1 * (φ k x + t * δ * h k x) =
        -(t * δ) * (Nh + Sh + lam1 * h k x) := by
      rw [hsum]
      have := hx
      linear_combination this
    rw [e, abs_mul, abs_neg, abs_mul, abs_of_pos hδ]
    have hS : |Sh| ≤ K * (|B'| * H) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ l, |C x k l * h l x| ≤ ∑ _l : Fin K, |B'| * H := Finset.sum_le_sum fun l _ => by
            rw [abs_mul]
            exact mul_le_mul ((hCB x hxΩ k l).trans (le_abs_self B')) (hHx l x hxc)
              (abs_nonneg _) (abs_nonneg _)
        _ = K * (|B'| * H) := by simp
    have hN : |Nh + Sh + lam1 * h k x| ≤ Mt := by
      refine (abs_add_le _ _).trans ?_
      refine add_le_add ((abs_add_le _ _).trans (add_le_add
        (((hM k) x hxΩ).trans ((le_abs_self _).trans (hMk k))) hS)) ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hHx k x hxc) (abs_nonneg _)
    have h1 := hpert t ht k x hxc
    have h2 := hmφ k x hxc
    calc |t| * δ * |Nh + Sh + lam1 * h k x| ≤ 1 * δ * Mt :=
          mul_le_mul (mul_le_mul_of_nonneg_right ht hδ.le) hN (abs_nonneg _) (by positivity)
      _ ≤ ε * m / 4 := by linarith
      _ ≤ ε / 2 * (φ k x + t * δ * h k x) := by
          have : m / 2 ≤ φ k x + t * δ * h k x := by linarith [neg_abs_le (t * δ * h k x)]
          nlinarith

end ReactionDiffusionLib.LamLou.Internal.Ch03Sys

end
