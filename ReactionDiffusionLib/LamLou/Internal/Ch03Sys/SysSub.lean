/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch03Sys.SysSuper
import ReactionDiffusionLib.LamLou.Internal.StrongMax.Lemma135Main
import ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.Cor924Setup

/-!
# Comparison of a positive eigenfunction of a cooperative system with a subsolution

The core of Lam–Lou, Lemma 3.2.10 (p. 66; "analogous to Lemma 1.3.13"): let `φ` be a
componentwise positive strong solution of `L_k φ_k = ∑_l c_{kl} φ_l + λ₁ φ_k`, `B_k φ_k = 0`,
with `c_{kl} ≥ 0` for `k ≠ l`, and let `w ≥ 0`, `w ≢ 0`, be continuous on `Ω̄`, with local
subsolution data (`Comparison.IsSubDatumAt`) for `L_k w_k ≤ ∑_l c_{kl} w_l + λ w_k`,
`B_k w_k ≤ 0` at every point where `w_k > 0`. Then `λ₁ ≤ λ`.

As in `sys_le_of_superDatum`, with the maximum of `w_k / ψ_k` over components and points
(`ψ = φ − δh`).

## Main statements

* `sys_le_of_subDatum`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Sys

open MeasureTheory Metric Set Filter Topology TauCeti.PDE ReactionDiffusionLib.GilbargTrudinger
open ReactionDiffusionLib.LamLou.Internal.Comparison
open scoped ENNReal RealInnerProductSpace ContDiff NNReal

variable {N K : ℕ}

/-- **Comparison with a subsolution of a cooperative system** (core of Lam–Lou, Lemma 3.2.10). -/
theorem sys_le_of_subDatum {Ω : Set (EuclideanSpace ℝ (Fin N))} (hK : 1 ≤ K)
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
    (hwnn : ∀ k, ∀ x ∈ closure Ω, 0 ≤ w k x) (hwne : ∃ k, ∃ x ∈ closure Ω, w k x ≠ 0)
    (hw : ∀ k, ∀ x₀ ∈ closure Ω, 0 < w k x₀ → ∃ μ : ℝ,
      μ * w k x₀ ≤ ∑ l, C x₀ k l * w l x₀ + lam * w k x₀ ∧
      IsSubDatumAt Ω (a k) (b k) (fun _ => 0) (p k) (p0 k) μ (w k) x₀) :
    lam1 ≤ lam := by
  by_contra hlt
  push Not at hlt
  have hΩb := (isSmoothConnectedDomain_iff.mp hΩ).1
  have hΩo := hΩb.isOpen
  have hcpt := hΩb.isBounded.isCompact_closure
  obtain ⟨k₂, x₂, hx₂, hwx₂⟩ := hwne
  have hwx₂pos : 0 < w k₂ x₂ := lt_of_le_of_ne (hwnn k₂ x₂ hx₂) (Ne.symm hwx₂)
  obtain ⟨B', hB'⟩ := exists_abs_entry_le hcpt hC
  choose hφc Dφ D2φ hφW hDφc hφL hφB using hφ
  set ε := lam1 - lam with hεdef
  have hε : 0 < ε := by linarith
  obtain ⟨h, δ, hδ, hh2, hhB, hpert⟩ := exists_sys_perturbation hΩ hB
    (fun x hx k l => hB' x (subset_closure hx) k l) hp hp0 hφc hφL hφpos hε
  obtain ⟨hψpos, hψL⟩ := hpert (-1) (by norm_num)
  set ψ : Fin K → EuclideanSpace ℝ (Fin N) → ℝ := fun k x => φ k x + -1 * δ * h k x
    with hψdef
  have hψpos' : ∀ k, ∀ x ∈ closure Ω, 0 < ψ k x := fun k x hx => hψpos k x hx
  have hq1 : (1 : ℝ≥0∞) ≤ ((N + 2 : ℕ) : ℝ≥0∞) := by exact_mod_cast (by omega : 1 ≤ N + 2)
  have hφWq : ∀ k, HasW2pWeakDerivs Ω ((N + 2 : ℕ) : ℝ≥0∞) (φ k) (Dφ k) (D2φ k) := fun k =>
    hφW k _ (by exact_mod_cast (by omega : 1 < N + 2)) (ENNReal.natCast_lt_top _)
  have hψW := fun k => hasW2pWeakDerivs_lin (hφWq k)
    (hasW2pWeakDerivs_of_contDiff hΩb.isBounded hq1 (hh2 k)) 1 (-1 * δ)
  have hψc : ∀ k, ContinuousOn (ψ k) (closure Ω) := fun k =>
    (hφc k).add (continuousOn_const.mul (hh2 k).continuous.continuousOn)
  have hψc1 : ∀ k, ContinuousOn (fun x => 1 * φ k x + -1 * δ * h k x) (closure Ω) := fun k =>
    (continuousOn_const.mul (hφc k)).add (continuousOn_const.mul (hh2 k).continuous.continuousOn)
  -- the touching point: maximum of `w_k / ψ_k` over components and points
  have hmaxk : ∀ k, ∃ x ∈ closure Ω, IsMaxOn (fun x => w k x / ψ k x) (closure Ω) x :=
    fun k => hcpt.exists_isMaxOn ⟨x₂, hx₂⟩
      ((hwc k).div (hψc k) fun x hx => (hψpos' k x hx).ne')
  choose xk hxk hmaxxk using hmaxk
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  obtain ⟨k₀, hk₀⟩ := Finite.exists_max fun k => w k (xk k) / ψ k (xk k)
  set x₀ := xk k₀
  have hx₀ : x₀ ∈ closure Ω := hxk k₀
  set s := w k₀ x₀ / ψ k₀ x₀ with hsdef
  have hle : ∀ k, ∀ x ∈ closure Ω, w k x ≤ s * ψ k x := fun k x hx => by
    have h1 : w k x / ψ k x ≤ s := (hmaxxk k hx).trans (hk₀ k)
    rwa [div_le_iff₀ (hψpos' k x hx)] at h1
  have hs : 0 < s := by
    have h1 := hle k₂ x₂ hx₂
    have h2 := hψpos' k₂ x₂ hx₂
    by_contra hs
    push Not at hs
    nlinarith
  have hx₀eq : w k₀ x₀ = s * ψ k₀ x₀ := (div_mul_cancel₀ _ (hψpos' k₀ x₀ hx₀).ne').symm
  have hwx₀ : 0 < w k₀ x₀ := by rw [hx₀eq]; exact mul_pos hs (hψpos' k₀ x₀ hx₀)
  obtain ⟨μ, hμ, hdat⟩ := hw k₀ x₀ hx₀ hwx₀
  by_cases hx₀Ω : x₀ ∈ Ω
  · -- interior touching point
    have hψ₀ : 0 < ψ k₀ x₀ := hψpos' k₀ x₀ hx₀
    set G : EuclideanSpace ℝ (Fin N) → ℝ :=
      fun x => ∑ l, C x k₀ l * ψ l x + (lam1 - ε / 2) * ψ k₀ x with hG
    have hGc : ContinuousOn G (closure Ω) := (continuousOn_finsetSum _ fun l _ =>
      ((continuous_apply l).comp_continuousOn ((continuous_apply k₀).comp_continuousOn hC)).mul
        (hψc l)).add (continuousOn_const.mul (hψc k₀))
    have hGx₀ : μ * w k₀ x₀ + s * (ε / 2 * ψ k₀ x₀) ≤ s * G x₀ := by
      have h1 : ∑ l, C x₀ k₀ l * w l x₀ ≤ ∑ l, C x₀ k₀ l * (s * ψ l x₀) :=
        Finset.sum_le_sum fun l _ => by
          by_cases hl : l = k₀
          · rw [hl, hx₀eq]
          · exact mul_le_mul_of_nonneg_left (hle l x₀ hx₀) (hcoop k₀ l (Ne.symm hl) x₀ hx₀Ω)
      have h2 : ∑ l, C x₀ k₀ l * (s * ψ l x₀) = s * ∑ l, C x₀ k₀ l * ψ l x₀ := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
      rw [h2] at h1
      have e2 : lam * w k₀ x₀ + s * (ε / 2 * ψ k₀ x₀) = s * ((lam1 - ε / 2) * ψ k₀ x₀) := by
        rw [hx₀eq, hεdef]; ring
      simp only [hG, mul_add]
      linarith
    obtain ⟨r, hr, hrΩ, θ, Dθ, D2θ, hθW, hθc, hθw, hθ0, hθL⟩ :=
      hdat.1 hx₀Ω (s * (ε / 8 * ψ k₀ x₀)) (by positivity)
    have hGca : ContinuousAt G x₀ :=
      hGc.continuousAt (mem_of_superset (hΩo.mem_nhds hx₀Ω) subset_closure)
    obtain ⟨r2, hr2, hr2'⟩ := Metric.continuousAt_iff.1 hGca (ε / 8 * ψ k₀ x₀) (by positivity)
    set ρ := min r r2
    have hρ : 0 < ρ := lt_min hr hr2
    have hρr : ball x₀ ρ ⊆ ball x₀ r := ball_subset_ball (min_le_left _ _)
    have hρΩ : ball x₀ ρ ⊆ Ω := hρr.trans hrΩ
    refine false_of_strongOp_neg (a := a k₀) (b := b k₀) (c := fun _ => 0) hlamE hρ
      (fun x hx => hell k₀ x (hρΩ hx)) (fun x hx => hB k₀ x (hρΩ hx))
      (hasW2pWeakDerivs_lin
        (ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.HasW2pWeakDerivs.mono'
          (hψW k₀) hρΩ)
        (ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.HasW2pWeakDerivs.mono' hθW hρr)
        s (-1))
      ((continuousOn_const.mul ((hψc1 k₀).mono (hρΩ.trans subset_closure))).add
        (continuousOn_const.mul (hθc.mono hρr)))
      (fun x hx => ?_) ?_ ?_
    · have h1 := hθw x (hρr hx)
      have h2 := hle k₀ x (subset_closure (hρΩ hx))
      simp only [hψdef] at h2
      linarith
    · rw [hθ0]
      have e : w k₀ x₀ = s * ψ k₀ x₀ := hx₀eq
      simp only [hψdef] at e
      linarith
    · filter_upwards [ae_restrict_of_ae_restrict_of_subset hρΩ (hψL k₀),
        ae_restrict_of_ae_restrict_of_subset hρr hθL, ae_restrict_mem measurableSet_ball]
        with x hx1 hx2 hx
      rw [strongOp_lin]
      have hd := hr2' (show dist x x₀ < r2 from lt_of_lt_of_le hx (min_le_right _ _))
      rw [Real.dist_eq] at hd
      have f1 : G x ≤ -strongOp (a k₀) (b k₀) (fun _ => 0) (fun x => 1 * φ k₀ x + -1 * δ * h k₀ x)
          (fun i x => 1 * Dφ k₀ i x + -1 * δ * classD (h k₀) i x)
          (fun i j x => 1 * D2φ k₀ i j x + -1 * δ * classD2 (h k₀) i j x) x := by
        have := (abs_le.1 hx1).1
        simp only [hG, hψdef]
        linarith
      have f2 := mul_le_mul_of_nonneg_left f1 hs.le
      rw [hθ0] at hx2
      have f3 := (abs_lt.1 hd).1
      have f4 : s * (G x - G x₀) ≥ s * (-(ε / 8 * ψ k₀ x₀)) :=
        mul_le_mul_of_nonneg_left f3.le hs.le
      nlinarith
  · -- boundary touching point
    have hfr : x₀ ∈ frontier Ω := ⟨hx₀, by rwa [hΩo.interior_eq]⟩
    obtain ⟨r, hr, θ, Dθ, hθc, hDθc, hθfd, hθw, hθ0, hθB⟩ := hdat.2 hfr
    have hφfd := Internal.hasFDerivAt_of_hasW2pWeakDerivs hΩo (hφWq k₀)
      ((hφc k₀).mono subset_closure) fun i => (hDφc k₀ i).mono subset_closure
    have key := sum_mul_nonneg_of_isMaxOn hΩb hfr hr
      (y := fun x => 1 * θ x + (-s) * (1 * φ k₀ x + -1 * δ * h k₀ x))
      (Dy := fun i x => 1 * Dθ i x + (-s) * (1 * Dφ k₀ i x + -1 * δ * classD (h k₀) i x))
      ((continuousOn_const.mul hθc).add
        (continuousOn_const.mul ((hψc1 k₀).mono inter_subset_left)))
      (fun i => (continuousOn_const.mul (hDθc i)).add (continuousOn_const.mul
        ((continuousOn_const.mul ((hDφc k₀ i).mono inter_subset_left)).add
          (continuousOn_const.mul (continuous_classD (hh2 k₀) i).continuousOn))))
      (fun x hx => hasFDerivAt_lin (v := fun x => 1 * φ k₀ x + -1 * δ * h k₀ x)
        (Dv := fun i x => 1 * Dφ k₀ i x + -1 * δ * classD (h k₀) i x) (hθfd x hx)
        (hasFDerivAt_lin (hφfd x hx.1) (hasFDerivAt_classD (hh2 k₀) x) 1 (-1 * δ)) 1 (-s))
      (fun x hx => by
        have h1 := hθw x hx
        have h2 := hle k₀ x hx.1
        have h3 : 1 * θ x₀ + -s * (1 * φ k₀ x₀ + -1 * δ * h k₀ x₀) = 0 := by
          rw [hθ0]
          have e : w k₀ x₀ = s * ψ k₀ x₀ := hx₀eq
          simp only [hψdef] at e
          linarith
        simp only [hψdef] at h2
        change 1 * θ x + -s * (1 * φ k₀ x + -1 * δ * h k₀ x) ≤
          1 * θ x₀ + -s * (1 * φ k₀ x₀ + -1 * δ * h k₀ x₀)
        rw [h3]
        linarith)
      (hp k₀ x₀ hfr)
    rw [sum_mul_lin, sum_mul_lin] at key
    have hB1 := hφB k₀ x₀ hfr
    have hB2 := mul_lt_mul_of_pos_left (hhB k₀ x₀ hfr) (mul_pos hs hδ)
    have e : p0 k₀ x₀ * w k₀ x₀ = p0 k₀ x₀ * (s * (1 * φ k₀ x₀ + -1 * δ * h k₀ x₀)) := by
      have e' : w k₀ x₀ = s * ψ k₀ x₀ := hx₀eq
      simp only [hψdef] at e'
      rw [e']
      ring
    rw [hθ0] at hθB
    have hB1' := congrArg (fun t => s * t) hB1
    simp only [mul_zero] at hB1'
    nlinarith

end ReactionDiffusionLib.LamLou.Internal.Ch03Sys

end
