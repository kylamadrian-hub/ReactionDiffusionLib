/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Comparison.Core
public import ReactionDiffusionLib.LamLou.Internal.Ch03Sys.SysPerturb
import ReactionDiffusionLib.LamLou.Internal.StrongMax.Lemma135Main
import ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.Cor924Setup

/-!
# Comparison of a positive eigenfunction of a cooperative system with a supersolution

The core of Lam–Lou, Lemma 3.2.9 (p. 65; "analogous to Lemma 1.3.12"): let `φ` be a
componentwise positive strong solution of `L_k φ_k = ∑_l c_{kl} φ_l + λ₁ φ_k`, `B_k φ_k = 0`,
with `c_{kl} ≥ 0` for `k ≠ l`, and let `w > 0` be continuous on `Ω̄`, with local
supersolution data (`Comparison.IsSuperDatumAt`) for `L_k w_k ≥ ∑_l c_{kl} w_l + λ w_k`,
`B_k w_k ≥ 0` at every point (the coupling evaluated at the touching point). Then `λ ≤ λ₁`.

The argument is that of `Comparison.le_of_isSuperDatumAt`, with the maximum of `ψ_k / w_k` taken
over the components and the points of `Ω̄` (`ψ = φ + δh` the perturbed eigenfunction of
`exists_sys_perturbation`). At an interior maximum in the component `k₀` the coupling terms
`c_{k₀l}(s w_l − ψ_l) ≥ 0` (`l ≠ k₀`) have the right sign.

## Main statements

* `exists_abs_entry_le`, `sys_le_of_superDatum`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Sys

open MeasureTheory Metric Set Filter Topology TauCeti.PDE ReactionDiffusionLib.GilbargTrudinger
open ReactionDiffusionLib.LamLou.Internal.Comparison
open scoped ENNReal RealInnerProductSpace ContDiff NNReal

variable {N K : ℕ}

/-- A coupling matrix continuous on a compact closure has bounded entries. -/
theorem exists_abs_entry_le {Ω : Set (EuclideanSpace ℝ (Fin N))} (hcpt : IsCompact (closure Ω))
    {C : EuclideanSpace ℝ (Fin N) → Matrix (Fin K) (Fin K) ℝ} (hC : ContinuousOn C (closure Ω)) :
    ∃ B, ∀ x ∈ closure Ω, ∀ k l, |C x k l| ≤ B := by
  have hc : ContinuousOn (fun x => ∑ k, ∑ l, |C x k l|) (closure Ω) :=
    continuousOn_finsetSum _ fun k _ => continuousOn_finsetSum _ fun l _ =>
      ((continuous_apply l).comp_continuousOn ((continuous_apply k).comp_continuousOn hC)).abs
  obtain ⟨B, hB⟩ := hcpt.exists_bound_of_continuousOn hc
  refine ⟨B, fun x hx k l => ?_⟩
  have h1 := hB x hx
  rw [Real.norm_eq_abs] at h1
  have h2 : |C x k l| ≤ ∑ l, |C x k l| := Finset.single_le_sum (f := fun l => |C x k l|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ l)
  have h3 : ∑ l, |C x k l| ≤ ∑ k, ∑ l, |C x k l| := Finset.single_le_sum
    (f := fun k => ∑ l, |C x k l|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (Finset.mem_univ k)
  linarith [le_abs_self (∑ k, ∑ l, |C x k l|)]

/-- **Comparison with a supersolution of a cooperative system** (core of Lam–Lou, Lemma 3.2.9). -/
theorem sys_le_of_superDatum {Ω : Set (EuclideanSpace ℝ (Fin N))} (hK : 1 ≤ K)
    (hΩ : IsSmoothConnectedDomain Ω)
    {a : Fin K → EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {b p : Fin K → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p0 : Fin K → EuclideanSpace ℝ (Fin N) → ℝ}
    {C : EuclideanSpace ℝ (Fin N) → Matrix (Fin K) (Fin K) ℝ} {lamE B : ℝ} (hlamE : 0 < lamE)
    (hell : ∀ k, ∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin N),
      lamE * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a k x i j * ξ i * ξ j)
    (hB : ∀ k, ∀ x ∈ Ω, (∀ i j, |a k x i j| ≤ B) ∧ ‖b k x‖ ≤ B ∧ |(0 : ℝ)| ≤ B)
    (hC : ContinuousOn C (closure Ω)) (hcoop : ∀ k l, k ≠ l → ∀ x ∈ Ω, 0 ≤ C x k l)
    (hp : ∀ k, ∀ x ∈ frontier Ω, 0 < ⟪p k x, -inwardUnitNormal Ω x⟫)
    (hp0 : ∀ k, ∀ x ∈ frontier Ω, 0 ≤ p0 k x) {lam1 : ℝ}
    {φ : Fin K → EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ : ∀ k, IsObliqueStrongSolution Ω (a k) (b k) (fun _ => 0) (p k) (p0 k) (φ k)
      (fun x => ∑ l, C x k l * φ l x + lam1 * φ k x))
    (hφpos : ∀ k, ∀ x ∈ closure Ω, 0 < φ k x) {lam : ℝ}
    {w : Fin K → EuclideanSpace ℝ (Fin N) → ℝ} (hwc : ∀ k, ContinuousOn (w k) (closure Ω))
    (hwpos : ∀ k, ∀ x ∈ closure Ω, 0 < w k x)
    (hw : ∀ k, ∀ x₀ ∈ closure Ω, ∃ μ : ℝ, ∑ l, C x₀ k l * w l x₀ + lam * w k x₀ ≤ μ * w k x₀ ∧
      IsSuperDatumAt Ω (a k) (b k) (fun _ => 0) (p k) (p0 k) μ (w k) x₀) :
    lam ≤ lam1 := by
  by_contra hlt
  push Not at hlt
  have hΩb := (isSmoothConnectedDomain_iff.mp hΩ).1
  have hΩo := hΩb.isOpen
  have hcpt := hΩb.isBounded.isCompact_closure
  obtain ⟨x₁, hx₁⟩ := (isSmoothConnectedDomain_iff.mp hΩ).2.nonempty
  obtain ⟨B', hB'⟩ := exists_abs_entry_le hcpt hC
  choose hφc Dφ D2φ hφW hDφc hφL hφB using hφ
  set ε := lam - lam1 with hεdef
  have hε : 0 < ε := by linarith
  obtain ⟨h, δ, hδ, hh2, hhB, hpert⟩ := exists_sys_perturbation hΩ hB
    (fun x hx k l => hB' x (subset_closure hx) k l) hp hp0 hφc hφL hφpos hε
  obtain ⟨hψpos, hψL⟩ := hpert 1 (by norm_num)
  set ψ : Fin K → EuclideanSpace ℝ (Fin N) → ℝ := fun k x => φ k x + 1 * δ * h k x
    with hψdef
  have hψpos' : ∀ k, ∀ x ∈ closure Ω, 0 < ψ k x := fun k x hx => by
    simp only [hψdef]; linarith [hψpos k x hx]
  have hq1 : (1 : ℝ≥0∞) ≤ ((N + 2 : ℕ) : ℝ≥0∞) := by exact_mod_cast (by omega : 1 ≤ N + 2)
  have hφWq : ∀ k, HasW2pWeakDerivs Ω ((N + 2 : ℕ) : ℝ≥0∞) (φ k) (Dφ k) (D2φ k) := fun k =>
    hφW k _ (by exact_mod_cast (by omega : 1 < N + 2)) (ENNReal.natCast_lt_top _)
  have hψW := fun k => hasW2pWeakDerivs_lin (hφWq k)
    (hasW2pWeakDerivs_of_contDiff hΩb.isBounded hq1 (hh2 k)) 1 (1 * δ)
  have hψc : ∀ k, ContinuousOn (ψ k) (closure Ω) := fun k =>
    (hφc k).add (continuousOn_const.mul (hh2 k).continuous.continuousOn)
  have hψc1 : ∀ k, ContinuousOn (fun x => 1 * φ k x + 1 * δ * h k x) (closure Ω) := fun k =>
    (continuousOn_const.mul (hφc k)).add (continuousOn_const.mul (hh2 k).continuous.continuousOn)
  -- the touching point: maximum of `ψ_k / w_k` over components and points
  have hmaxk : ∀ k, ∃ x ∈ closure Ω, IsMaxOn (fun x => ψ k x / w k x) (closure Ω) x :=
    fun k => hcpt.exists_isMaxOn ⟨x₁, subset_closure hx₁⟩
      ((hψc k).div (hwc k) fun x hx => (hwpos k x hx).ne')
  choose xk hxk hmaxxk using hmaxk
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  obtain ⟨k₀, hk₀⟩ := Finite.exists_max fun k => ψ k (xk k) / w k (xk k)
  set x₀ := xk k₀
  have hx₀ : x₀ ∈ closure Ω := hxk k₀
  set s := ψ k₀ x₀ / w k₀ x₀ with hsdef
  have hs : 0 < s := div_pos (hψpos' k₀ x₀ hx₀) (hwpos k₀ x₀ hx₀)
  have hle : ∀ k, ∀ x ∈ closure Ω, ψ k x ≤ s * w k x := fun k x hx => by
    have h1 : ψ k x / w k x ≤ s := (hmaxxk k hx).trans (hk₀ k)
    rwa [div_le_iff₀ (hwpos k x hx)] at h1
  have hx₀eq : ψ k₀ x₀ = s * w k₀ x₀ := (div_mul_cancel₀ _ (hwpos k₀ x₀ hx₀).ne').symm
  obtain ⟨μ, hμ, hdat⟩ := hw k₀ x₀ hx₀
  by_cases hx₀Ω : x₀ ∈ Ω
  · -- interior touching point
    have hψ₀ : 0 < (ψ k₀ x₀) := hψpos' k₀ x₀ hx₀
    set G : EuclideanSpace ℝ (Fin N) → ℝ :=
      fun x => ∑ l, C x k₀ l * ψ l x + (lam1 + ε / 2) * ψ k₀ x with hG
    have hGc : ContinuousOn G (closure Ω) := (continuousOn_finsetSum _ fun l _ =>
      ((continuous_apply l).comp_continuousOn ((continuous_apply k₀).comp_continuousOn hC)).mul
        (hψc l)).add (continuousOn_const.mul (hψc k₀))
    have hGx₀ : G x₀ + ε / 2 * (ψ k₀ x₀) ≤ s * (μ * w k₀ x₀) := by
      have h1 : ∑ l, C x₀ k₀ l * ψ l x₀ ≤ ∑ l, C x₀ k₀ l * (s * w l x₀) :=
        Finset.sum_le_sum fun l _ => by
          by_cases hl : l = k₀
          · rw [hl, hx₀eq]
          · exact mul_le_mul_of_nonneg_left (hle l x₀ hx₀) (hcoop k₀ l (Ne.symm hl) x₀ hx₀Ω)
      have h2 : ∑ l, C x₀ k₀ l * (s * w l x₀) = s * ∑ l, C x₀ k₀ l * w l x₀ := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
      have h3 := mul_le_mul_of_nonneg_left hμ hs.le
      simp only [hG]
      rw [h2] at h1
      have e : (ψ k₀ x₀) = s * w k₀ x₀ := hx₀eq
      have e2 : (lam1 + ε / 2) * ψ k₀ x₀ + ε / 2 * ψ k₀ x₀ = s * (lam * w k₀ x₀) := by
        rw [e, hεdef]; ring
      rw [mul_add] at h3
      linarith
    obtain ⟨r, hr, hrΩ, θ, Dθ, D2θ, hθW, hθc, hwθ, hθ0, hθL⟩ :=
      hdat.1 hx₀Ω (ε / 8 * (ψ k₀ x₀) / s) (by positivity)
    have hGca : ContinuousAt G x₀ :=
      hGc.continuousAt (mem_of_superset (hΩo.mem_nhds hx₀Ω) subset_closure)
    obtain ⟨r2, hr2, hr2'⟩ := Metric.continuousAt_iff.1 hGca (ε / 8 * (ψ k₀ x₀)) (by positivity)
    set ρ := min r r2
    have hρ : 0 < ρ := lt_min hr hr2
    have hρr : ball x₀ ρ ⊆ ball x₀ r := ball_subset_ball (min_le_left _ _)
    have hρΩ : ball x₀ ρ ⊆ Ω := hρr.trans hrΩ
    refine false_of_strongOp_neg (a := a k₀) (b := b k₀) (c := fun _ => 0) hlamE hρ
      (fun x hx => hell k₀ x (hρΩ hx)) (fun x hx => hB k₀ x (hρΩ hx))
      (hasW2pWeakDerivs_lin
        (ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.HasW2pWeakDerivs.mono' hθW hρr)
        (ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.HasW2pWeakDerivs.mono'
          (hψW k₀) hρΩ) s (-1))
      ((continuousOn_const.mul (hθc.mono hρr)).add
        (continuousOn_const.mul ((hψc1 k₀).mono (hρΩ.trans subset_closure))))
      (fun x hx => ?_) ?_ ?_
    · have h1 := mul_le_mul_of_nonneg_left (hwθ x (hρr hx)) hs.le
      have h2 := hle k₀ x (subset_closure (hρΩ hx))
      simp only [hψdef] at h2
      linarith
    · rw [hθ0]
      have e : ψ k₀ x₀ = s * w k₀ x₀ := hx₀eq
      simp only [hψdef] at e
      linarith
    · filter_upwards [ae_restrict_of_ae_restrict_of_subset hρΩ (hψL k₀),
        ae_restrict_of_ae_restrict_of_subset hρr hθL, ae_restrict_mem measurableSet_ball]
        with x hx1 hx2 hx
      rw [strongOp_lin]
      have hd := hr2' (show dist x x₀ < r2 from lt_of_lt_of_le hx (min_le_right _ _))
      rw [Real.dist_eq] at hd
      have f1 : -strongOp (a k₀) (b k₀) (fun _ => 0) (fun x => 1 * φ k₀ x + 1 * δ * h k₀ x)
          (fun i x => 1 * Dφ k₀ i x + 1 * δ * classD (h k₀) i x)
          (fun i j x => 1 * D2φ k₀ i j x + 1 * δ * classD2 (h k₀) i j x) x ≤ G x := by
        have := (abs_le.1 hx1).2
        simp only [hG, hψdef]
        linarith
      have f2 := mul_le_mul_of_nonneg_left hx2 hs.le
      have e3 : s * (μ * θ x₀ - ε / 8 * (ψ k₀ x₀) / s) = s * (μ * w k₀ x₀) - ε / 8 * (ψ k₀ x₀) := by
        rw [hθ0]; field_simp
      rw [e3] at f2
      have f3 := (abs_lt.1 hd).2
      nlinarith
  · -- boundary touching point
    have hfr : x₀ ∈ frontier Ω := ⟨hx₀, by rwa [hΩo.interior_eq]⟩
    obtain ⟨r, hr, θ, Dθ, hθc, hDθc, hθfd, hwθ, hθ0, hθB⟩ := hdat.2 hfr
    have hφfd := Internal.hasFDerivAt_of_hasW2pWeakDerivs hΩo (hφWq k₀)
      ((hφc k₀).mono subset_closure) fun i => (hDφc k₀ i).mono subset_closure
    have key := sum_mul_nonneg_of_isMaxOn hΩb hfr hr
      (y := fun x => 1 * (1 * φ k₀ x + 1 * δ * h k₀ x) + (-s) * θ x)
      (Dy := fun i x => 1 * (1 * Dφ k₀ i x + 1 * δ * classD (h k₀) i x) + (-s) * Dθ i x)
      ((continuousOn_const.mul ((hψc1 k₀).mono inter_subset_left)).add
        (continuousOn_const.mul hθc))
      (fun i => (continuousOn_const.mul ((continuousOn_const.mul
        ((hDφc k₀ i).mono inter_subset_left)).add (continuousOn_const.mul
          (continuous_classD (hh2 k₀) i).continuousOn))).add (continuousOn_const.mul (hDθc i)))
      (fun x hx => hasFDerivAt_lin (u := fun x => 1 * φ k₀ x + 1 * δ * h k₀ x)
        (Du := fun i x => 1 * Dφ k₀ i x + 1 * δ * classD (h k₀) i x)
        (hasFDerivAt_lin (hφfd x hx.1) (hasFDerivAt_classD (hh2 k₀) x) 1 (1 * δ))
        (hθfd x hx) 1 (-s))
      (fun x hx => by
        have h1 := mul_le_mul_of_nonneg_left (hwθ x hx) hs.le
        have h2 := hle k₀ x hx.1
        have h3 : 1 * (1 * φ k₀ x₀ + 1 * δ * h k₀ x₀) + -s * θ x₀ = 0 := by
          rw [hθ0]
          have e : ψ k₀ x₀ = s * w k₀ x₀ := hx₀eq
          simp only [hψdef] at e
          linarith
        simp only [hψdef] at h2
        change 1 * (1 * φ k₀ x + 1 * δ * h k₀ x) + -s * θ x ≤
          1 * (1 * φ k₀ x₀ + 1 * δ * h k₀ x₀) + -s * θ x₀
        rw [h3]
        linarith)
      (hp k₀ x₀ hfr)
    rw [sum_mul_lin, sum_mul_lin] at key
    have hB1 := hφB k₀ x₀ hfr
    have hB2 := mul_lt_mul_of_pos_left (hhB k₀ x₀ hfr) hδ
    have hB3 := mul_le_mul_of_nonneg_left hθB hs.le
    have e : p0 k₀ x₀ * (1 * φ k₀ x₀ + 1 * δ * h k₀ x₀) = p0 k₀ x₀ * (s * w k₀ x₀) := by
      have e' : ψ k₀ x₀ = s * w k₀ x₀ := hx₀eq
      simp only [hψdef] at e'
      rw [← e']
      ring
    rw [hθ0] at hB3
    nlinarith

end ReactionDiffusionLib.LamLou.Internal.Ch03Sys

end
