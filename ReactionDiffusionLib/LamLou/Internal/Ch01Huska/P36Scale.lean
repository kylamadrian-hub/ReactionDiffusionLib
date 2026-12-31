/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.P36Phase
public import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.BdryGeom
import ReactionDiffusionLib.LamLou.Internal.GenMaxPrinciple.SmoothBall

/-!
# The geometry at scale `r` near a boundary point (internal)

`P36Scale` bundles the uniform boundary data of `Ω` (quadratic trap of radius `r₀` and constant
`K`, Lipschitz constant `L` of the normal) and the smallness of the scale `r` used by the
Harnack chains, with `H = r/64`:

* `P36Scale.slab`: `B̄(w, H/4) ⊆ Ω ∩ B(x₀, 4r)` on the slab
  `{⟪w − x₀, ν₀⟫ ≥ H/2, ‖w − x₀‖ ≤ 3r}`;
* `P36Scale.normal_slab`: `x' + H ν(x')` lies in the slab for `x' ∈ ∂Ω ∩ B̄(x₀, 5r/2)`;
* `P36Scale.nl_ball`: `B(x' + t ν(x'), t) ⊆ Ω ∩ B(x₀, 4r)` for `0 < t ≤ H`;
* `P36Scale.foot`: every `y ∈ Ω` is `x_y + d ν(x_y)` with `d = dist(y, Ωᶜ)` and `B(y, d) ⊆ Ω`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.P36Scale`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Huska

open MeasureTheory Set Filter TauCeti TauCeti.PDE Metric
open scoped ENNReal Topology RealInnerProductSpace

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- Uniform boundary data and smallness of the scale `r` at the boundary point `x₀`. -/
structure P36Scale (Ω : Set 𝔼) (r₀ K L r : ℝ) (x₀ : 𝔼) : Prop where
  htrap : ∀ y ∈ frontier Ω, ‖inwardUnitNormal Ω y‖ = 1 ∧
    (∀ x ∈ ball y r₀, x ∈ closure Ω → -(K * ‖x - y‖ ^ 2) ≤ ⟪x - y, inwardUnitNormal Ω y⟫) ∧
    (∀ x ∈ ball y r₀, K * ‖x - y‖ ^ 2 < ⟪x - y, inwardUnitNormal Ω y⟫ → x ∈ Ω) ∧
    (∀ x ∈ ball y r₀, ⟪x - y, inwardUnitNormal Ω y⟫ < -(K * ‖x - y‖ ^ 2) → x ∉ closure Ω)
  hLip : ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω,
    ‖inwardUnitNormal Ω x - inwardUnitNormal Ω y‖ ≤ L * ‖x - y‖
  hΩo : IsOpen Ω
  hne : (Ωᶜ).Nonempty
  hK : 1 ≤ K
  hL : 0 ≤ L
  hr₀ : 0 < r₀
  hr : 0 < r
  hr1 : r ≤ 1
  hrr₀ : 4 * r ≤ r₀
  hρK : r / 64 ≤ 1 / (2 * K)
  hKr : 4096 * K * r < 1
  hLr : 5 * L * r ≤ 1
  hx₀ : x₀ ∈ frontier Ω

theorem P36Scale.slab {Ω : Set 𝔼} {r₀ K L r : ℝ} {x₀ : 𝔼}
    (h : P36Scale Ω r₀ K L r x₀) {w : 𝔼}
    (hw1 : r / 64 / 2 ≤ ⟪w - x₀, inwardUnitNormal Ω x₀⟫) (hw2 : ‖w - x₀‖ ≤ 3 * r) :
    closedBall w (r / 64 / 4) ⊆ Ω ∩ ball x₀ (4 * r) := by
  obtain ⟨hν, -, hin, -⟩ := h.htrap x₀ h.hx₀
  have hK0 : (0 : ℝ) ≤ K := by linarith [h.hK]
  refine slab_closedBall_subset hν hin hK0 (by linarith [h.hr]) h.hrr₀ ?_ hw1 hw2
  have h1 : 4096 * K * r ^ 2 < r := by nlinarith [h.hKr, h.hr]
  nlinarith [h.hr]

theorem P36Scale.normal_slab {Ω : Set 𝔼} {r₀ K L r : ℝ} {x₀ : 𝔼}
    (h : P36Scale Ω r₀ K L r x₀) {x' : 𝔼} (hx' : x' ∈ frontier Ω)
    (hxx : ‖x' - x₀‖ ≤ 5 * r / 2) :
    r / 64 / 2 ≤ ⟪x' + (r / 64) • inwardUnitNormal Ω x' - x₀, inwardUnitNormal Ω x₀⟫ ∧
      ‖x' + (r / 64) • inwardUnitNormal Ω x' - x₀‖ ≤ 3 * r := by
  obtain ⟨hν₀, hlow₀, -, -⟩ := h.htrap x₀ h.hx₀
  obtain ⟨hν', -, -, -⟩ := h.htrap x' hx'
  have hK0 : (0 : ℝ) ≤ K := by linarith [h.hK]
  have hr := h.hr
  refine normal_mem_slab hν₀ hν' (hlow₀ x' ?_ (frontier_subset_closure hx')) hK0 hxx ?_
    (by positivity) (by linarith) ?_
  · rw [mem_ball, dist_eq_norm]; linarith [h.hrr₀]
  · have := h.hLip x' hx' x₀ h.hx₀
    have h2 : L * ‖x' - x₀‖ ≤ L * (5 * r / 2) := mul_le_mul_of_nonneg_left hxx h.hL
    linarith [h.hLr]
  · have h1 : 4096 * K * r ^ 2 < r := by nlinarith [h.hKr]
    nlinarith

theorem P36Scale.hub_slab {Ω : Set 𝔼} {r₀ K L r : ℝ} {x₀ : 𝔼}
    (h : P36Scale Ω r₀ K L r x₀) :
    r / 64 / 2 ≤ ⟪x₀ + (r / 64) • inwardUnitNormal Ω x₀ - x₀, inwardUnitNormal Ω x₀⟫ ∧
      ‖x₀ + (r / 64) • inwardUnitNormal Ω x₀ - x₀‖ ≤ 3 * r := by
  obtain ⟨hν₀, -, -, -⟩ := h.htrap x₀ h.hx₀
  have hr := h.hr
  rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν₀, norm_smul,
    hν₀, Real.norm_of_nonneg (by positivity)]
  constructor <;> nlinarith

theorem P36Scale.nl_ball {Ω : Set 𝔼} {r₀ K L r : ℝ} {x₀ : 𝔼}
    (h : P36Scale Ω r₀ K L r x₀) {x' : 𝔼} (hx' : x' ∈ frontier Ω)
    (hxx : ‖x' - x₀‖ ≤ 5 * r / 2) {t : ℝ} (ht : 0 < t) (htH : t ≤ r / 64) :
    ball (x' + t • inwardUnitNormal Ω x') t ⊆ Ω ∩ ball x₀ (4 * r) := by
  obtain ⟨hν, -, hin, -⟩ := h.htrap x' hx'
  have hr := h.hr
  have hK0 : 0 < K := by linarith [h.hK]
  set ρ₀ := min (1 / (2 * K)) (r₀ / 2) with hρ₀
  have hρ₀0 : 0 < ρ₀ := lt_min (by positivity) (by linarith [h.hr₀])
  have hball := ball_subset_of_trap hK0 hρ₀0 (min_le_left _ _) (min_le_right _ _) hν hin
  have htρ : t ≤ ρ₀ := le_min (htH.trans h.hρK) (by linarith [h.hrr₀])
  refine fun u hu => ⟨hball (ball_add_smul_subset hν htρ hu), ?_⟩
  rw [mem_ball, dist_eq_norm] at hu ⊢
  have h1 : ‖u - x₀‖ ≤ ‖u - (x' + t • inwardUnitNormal Ω x')‖ + ‖t • inwardUnitNormal Ω x'‖ +
      ‖x' - x₀‖ := by
    have e : u - x₀ = (u - (x' + t • inwardUnitNormal Ω x')) + t • inwardUnitNormal Ω x' +
        (x' - x₀) := by abel
    rw [e]
    exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
  rw [norm_smul, hν, Real.norm_of_nonneg ht.le, mul_one] at h1
  linarith

theorem P36Scale.foot {Ω : Set 𝔼} {r₀ K L r : ℝ} {x₀ : 𝔼}
    (h : P36Scale Ω r₀ K L r x₀) {y : 𝔼} (hy : y ∈ Ω) :
    ∃ xy ∈ frontier Ω, y = xy + infDist y Ωᶜ • inwardUnitNormal Ω xy ∧
      ball y (infDist y Ωᶜ) ⊆ Ω ∧ 0 < infDist y Ωᶜ := by
  have hd : 0 < infDist y Ωᶜ := by
    rw [← h.hΩo.isClosed_compl.notMem_iff_infDist_pos h.hne]
    exact fun h' => h' hy
  have hK0 : 0 < K := by linarith [h.hK]
  obtain ⟨xy, hxy, he, hb⟩ := exists_frontier_eq_add_smul h.hΩo h.hne hd h.hr₀ hK0 rfl
    (fun z hz => ⟨(h.htrap z hz).1, (h.htrap z hz).2.2.2⟩)
  exact ⟨xy, hxy, he, hb, hd⟩

end ReactionDiffusionLib.LamLou.Internal.Ch01Huska

end
