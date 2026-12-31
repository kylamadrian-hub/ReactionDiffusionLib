/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.P36PT
public import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.CellEst
public import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.CellSum
public import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.WLayer
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Lattice cells near the boundary (internal)

Geometry of the lattice cells `pcell x₀ (t₀ − 3r²) ρ h₀ (κ, j)` meeting the layer
`S_k = {r/2^{k+1} < dist(x, Ωᶜ) ≤ r/2^k, ‖x − x₀‖ < r} × (t₀ − 3r², t₀ − 2r²)`:

* `pcell_mem_sub`: two points of a cell are `√n ρ`-close in space and `h₀ρ²`-close in time;
  `pcell_corner_sub`: the same with the corner;
* `norm_le_sqrt_mul`: `‖u‖ ≤ √n M` when every coordinate is at most `M`;
* `norm_eCenter_le`: `‖c₀‖ ≤ √n` for the centre of the unit cube.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.pcell_mem_sub`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Huska

open MeasureTheory Set Filter TauCeti TauCeti.PDE Metric ReactionDiffusionLib.ParabolicEmbedding
open ReactionDiffusionLib.LamLou.Internal.Ch01KS
open scoped ENNReal Topology RealInnerProductSpace

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

theorem norm_le_sqrt_mul {u : 𝔼} {M : ℝ} (hM : 0 ≤ M) (h : ∀ i, |u i| ≤ M) :
    ‖u‖ ≤ √(n : ℝ) * M := by
  have h1 : ‖u‖ ^ 2 ≤ (√(n : ℝ) * M) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    calc ∑ i, ‖u i‖ ^ 2 ≤ ∑ _i : Fin n, M ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
      _ = n * M ^ 2 := by simp
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h1

theorem norm_eCenter_le : ‖eCenter (0 : ℤ) (0 : Fin n → ℤ)‖ ≤ √(n : ℝ) := by
  have := norm_le_sqrt_mul (u := eCenter (0 : ℤ) (0 : Fin n → ℤ)) zero_le_one fun i => by
    simp [eCenter, abs_of_pos]; norm_num
  simpa using this

theorem pcell_mem_sub {xL : 𝔼} {τL ρ h₀ : ℝ} (hρ : 0 < ρ) {ij : (Fin n → ℤ) × ℤ}
    {z z' : 𝔼 × ℝ} (hz : z ∈ pcell xL τL ρ h₀ ij) (hz' : z' ∈ pcell xL τL ρ h₀ ij) :
    ‖z.1 - z'.1‖ ≤ √(n : ℝ) * ρ ∧ |z.2 - z'.2| ≤ h₀ * ρ ^ 2 := by
  obtain ⟨h1, h2⟩ := hz
  obtain ⟨h1', h2'⟩ := hz'
  refine ⟨norm_le_sqrt_mul hρ.le fun i => ?_, ?_⟩
  · have e : (z.1 - z'.1) i = (z.1 - xL) i - (z'.1 - xL) i := by
      simp [PiLp.sub_apply]
    rw [e, abs_le]
    constructor <;> linarith [(h1 i).1, (h1 i).2, (h1' i).1, (h1' i).2]
  · rw [abs_le]
    constructor <;> linarith [h2.1, h2.2, h2'.1, h2'.2]

theorem pcell_corner_sub {xL : 𝔼} {τL ρ h₀ : ℝ} (hρ : 0 < ρ) {ij : (Fin n → ℤ) × ℤ}
    {z : 𝔼 × ℝ} (hz : z ∈ pcell xL τL ρ h₀ ij) :
    ‖z.1 - (pcellCorner xL τL ρ h₀ ij).1‖ ≤ √(n : ℝ) * ρ ∧
      (pcellCorner xL τL ρ h₀ ij).2 ≤ z.2 ∧ z.2 < (pcellCorner xL τL ρ h₀ ij).2 + h₀ * ρ ^ 2 := by
  obtain ⟨h1, h2⟩ := hz
  refine ⟨norm_le_sqrt_mul hρ.le fun i => ?_, ?_, ?_⟩
  · have e : (z.1 - (pcellCorner xL τL ρ h₀ ij).1) i = (z.1 - xL) i - ρ * ij.1 i := by
      simp [pcellCorner, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply]; ring
    rw [e, abs_le]
    constructor <;> linarith [(h1 i).1, (h1 i).2]
  · simp only [pcellCorner]; linarith [h2.1]
  · simp only [pcellCorner]; linarith [h2.2]

/-- `⌈45 |log(r/(64 d))|⌉ ≤ 32k + 219` for `r/2^{k+2} ≤ d ≤ 2r/2^k`. -/
theorem ceil_log_le {r d : ℝ} (hr : 0 < r) {k : ℕ} (hd1 : r / 2 ^ (k + 2) ≤ d)
    (hd2 : d ≤ 2 * r / 2 ^ k) : ⌈45 * |Real.log (r / 64 / d)|⌉₊ ≤ 32 * k + 219 := by
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hd1
  have hx0 : 0 < r / 64 / d := by positivity
  have hl2 := Real.log_two_lt_d9
  have hl2' := Real.log_two_gt_d9
  have hup : Real.log (r / 64 / d) ≤ k * Real.log 2 := by
    have h1 : r / 64 / d ≤ 2 ^ k := by
      rw [div_le_iff₀ hd0]
      have : r / 64 ≤ 2 ^ k * (r / 2 ^ (k + 2)) := by
        rw [pow_succ, pow_succ]; field_simp; nlinarith
      nlinarith
    calc Real.log (r / 64 / d) ≤ Real.log (2 ^ k) := Real.log_le_log hx0 h1
      _ = k * Real.log 2 := by rw [Real.log_pow]
  have hlow : -(7 * Real.log 2) ≤ Real.log (r / 64 / d) := by
    have h1 : (1 : ℝ) / 2 ^ 7 ≤ r / 64 / d := by
      rw [le_div_iff₀ hd0]
      have : 2 * r / 2 ^ k ≤ 2 * r := div_le_self (by positivity) (one_le_pow₀ (by norm_num))
      nlinarith
    have := Real.log_le_log (by positivity) h1
    rw [one_div, Real.log_inv, Real.log_pow] at this
    push_cast at this
    linarith
  have habs : |Real.log (r / 64 / d)| ≤ (k + 7) * Real.log 2 := by
    rw [abs_le]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    constructor <;> nlinarith
  apply Nat.ceil_le.2
  push_cast
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

/-- The layer `S_k` of `Q_r(X₁)`. -/
@[expose] def p36Layer (Ω : Set 𝔼) (r : ℝ) (X₀ : 𝔼 × ℝ) (k : ℕ) : Set (𝔼 × ℝ) :=
  {x | x ∈ Ω ∩ ball X₀.1 r ∧ r / 2 ^ (k + 1) < infDist x Ωᶜ ∧ infDist x Ωᶜ ≤ r / 2 ^ k} ×ˢ
    Ioo (X₀.2 - 3 * r ^ 2) (X₀.2 - 2 * r ^ 2)

/-- In positive dimension `1 ≤ √n`. -/
theorem one_le_sqrt_of_frontier {Ω : Set 𝔼} {x : 𝔼} (hx : x ∈ frontier Ω) : 1 ≤ √(n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with hn0 | hn0
  · exfalso
    subst hn0
    have hsub : ∀ y z : EuclideanSpace ℝ (Fin 0), y = z := fun y z => PiLp.ext fun i => i.elim0
    rcases Set.eq_empty_or_nonempty Ω with he | ⟨x', hx'⟩
    · rw [he, frontier_empty] at hx; exact hx
    · have : Ω = univ := eq_univ_of_forall fun y => hsub x' y ▸ hx'
      rw [this, frontier_univ] at hx; exact hx
  · rw [Real.one_le_sqrt]; exact_mod_cast hn0

theorem infDist_lip (S : Set 𝔼) (y z : 𝔼) : infDist y S ≤ infDist z S + ‖y - z‖ := by
  rw [← dist_eq_norm]; exact infDist_le_infDist_add_dist

theorem mem_of_infDist_compl_pos {Ω : Set 𝔼} {z : 𝔼} (hz : 0 < infDist z Ωᶜ) : z ∈ Ω := by
  by_contra hz'
  have := infDist_zero_of_mem (s := Ωᶜ) (x := z) hz'
  linarith

/-- The data of a cell meeting the layer `S_k`: a point `(x, t)` of `S_k` in the cell. -/
structure CellPt (Ω : Set 𝔼) (r : ℝ) (X₀ : 𝔼 × ℝ) (k : ℕ) (ρ h₀ : ℝ) (ij : (Fin n → ℤ) × ℤ)
    (x : 𝔼) (t : ℝ) : Prop where
  hxΩ : x ∈ Ω
  hxr : ‖x - X₀.1‖ < r
  hxd1 : r / 2 ^ k / 2 < infDist x Ωᶜ
  hxd2 : infDist x Ωᶜ ≤ r / 2 ^ k
  ht1 : X₀.2 - 3 * r ^ 2 < t
  ht2 : t < X₀.2 - 2 * r ^ 2
  hxc : (x, t) ∈ pcell X₀.1 (X₀.2 - 3 * r ^ 2) ρ h₀ ij

theorem CellPt.of_mem {Ω : Set 𝔼} {r : ℝ} {X₀ : 𝔼 × ℝ} {k : ℕ} {ρ h₀ : ℝ}
    {ij : (Fin n → ℤ) × ℤ} {z : 𝔼 × ℝ}
    (hz : z ∈ p36Layer Ω r X₀ k ∩ pcell X₀.1 (X₀.2 - 3 * r ^ 2) ρ h₀ ij) :
    CellPt Ω r X₀ k ρ h₀ ij z.1 z.2 := by
  obtain ⟨⟨⟨⟨hxΩ, hxr⟩, hxd1, hxd2⟩, ht1, ht2⟩, hxc⟩ := hz
  rw [mem_ball, dist_eq_norm] at hxr
  have hrk : r / 2 ^ (k + 1) = r / 2 ^ k / 2 := by rw [pow_succ]; ring
  rw [hrk] at hxd1
  exact ⟨hxΩ, hxr, hxd1, hxd2, ht1, ht2, hxc⟩

/-- The centre of a cell meeting `S_k`. -/
theorem CellPt.center {Ω : Set 𝔼} {r : ℝ} {X₀ : 𝔼 × ℝ} {k : ℕ} {ρ h₀ : ℝ}
    {ij : (Fin n → ℤ) × ℤ} {x : 𝔼} {t : ℝ} (hc : CellPt Ω r X₀ k ρ h₀ ij x t) (hr : 0 < r)
    (hρ0 : 0 < ρ) (hρn : √(n : ℝ) * ρ ≤ r / 2 ^ k / 44) :
    let w := (pcellCorner X₀.1 (X₀.2 - 3 * r ^ 2) ρ h₀ ij).1 +
      ρ • eCenter (0 : ℤ) (0 : Fin n → ℤ)
    ‖w - x‖ ≤ 2 * (√(n : ℝ) * ρ) ∧ w ∈ Ω ∧ ‖w - X₀.1‖ ≤ 5 * r / 4 ∧
      r / 2 ^ k / 4 ≤ infDist w Ωᶜ ∧ infDist w Ωᶜ ≤ 2 * r / 2 ^ k := by
  intro w
  have hrk0 : r / 2 ^ k ≤ r := div_le_self hr.le (one_le_pow₀ (by norm_num))
  have hrk1 : 0 < r / 2 ^ k := by positivity
  obtain ⟨hxcorner, -, -⟩ := pcell_corner_sub hρ0 hc.hxc
  simp only at hxcorner
  have hwc : ‖w - (pcellCorner X₀.1 (X₀.2 - 3 * r ^ 2) ρ h₀ ij).1‖ ≤ √(n : ℝ) * ρ := by
    simp only [w]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ0.le]
    have := norm_eCenter_le (n := n)
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right this hρ0.le
  have hwx : ‖w - x‖ ≤ 2 * (√(n : ℝ) * ρ) := by
    have := norm_sub_le_norm_sub_add_norm_sub w (pcellCorner X₀.1 (X₀.2 - 3 * r ^ 2) ρ h₀ ij).1 x
    rw [norm_sub_rev (pcellCorner X₀.1 (X₀.2 - 3 * r ^ 2) ρ h₀ ij).1 x] at this
    linarith
  have hd1 : r / 2 ^ k / 4 ≤ infDist w Ωᶜ := by
    have := infDist_lip Ωᶜ x w; rw [norm_sub_rev] at this; linarith [hc.hxd1]
  have hd2 : infDist w Ωᶜ ≤ 2 * r / 2 ^ k := by
    have := infDist_lip Ωᶜ w x
    have : 2 * r / 2 ^ k = r / 2 ^ k + r / 2 ^ k := by ring
    linarith [hc.hxd2]
  refine ⟨hwx, mem_of_infDist_compl_pos (by linarith), ?_, hd1, hd2⟩
  have := norm_sub_le_norm_sub_add_norm_sub w x X₀.1
  linarith [hc.hxr]

/-- The weak Harnack cylinder of a cell meeting `S_k` lies in `D`. -/
theorem CellPt.cyl {Ω : Set 𝔼} {r : ℝ} {X₀ : 𝔼 × ℝ} {k : ℕ} {ρ h₀ : ℝ}
    {ij : (Fin n → ℤ) × ℤ} {x : 𝔼} {t : ℝ} (hc : CellPt Ω r X₀ k ρ h₀ ij x t) (hr : 0 < r)
    (hρ0 : 0 < ρ) (hsqn : 1 ≤ √(n : ℝ)) (hρd : 11 * √(n : ℝ) * ρ ≤ r / 2 ^ k / 4)
    (hρt : h₀ * ρ ^ 2 ≤ r ^ 2 / 64) (hh₀ : 1 ≤ h₀) :
    closedBall (pcellCorner X₀.1 (X₀.2 - 3 * r ^ 2) ρ h₀ ij).1 (ρ * (9 * √(n : ℝ) + 1)) ×ˢ
      Icc ((pcellCorner X₀.1 (X₀.2 - 3 * r ^ 2) ρ h₀ ij).2 - ρ ^ 2)
        ((pcellCorner X₀.1 (X₀.2 - 3 * r ^ 2) ρ h₀ ij).2 + ρ ^ 2 * (13 * h₀)) ⊆
      (Ω ∩ ball X₀.1 (4 * r)) ×ˢ Ioo (X₀.2 - (4 * r) ^ 2) X₀.2 := by
  have hrk0 : r / 2 ^ k ≤ r := div_le_self hr.le (one_le_pow₀ (by norm_num))
  have hrk1 : 0 < r / 2 ^ k := by positivity
  obtain ⟨hxcorner, htc1, htc2⟩ := pcell_corner_sub hρ0 hc.hxc
  simp only at hxcorner htc1 htc2
  have hρ2 : ρ ^ 2 ≤ r ^ 2 / 64 := by nlinarith
  rintro ⟨z, s'⟩ ⟨hz, hs'⟩
  rw [mem_closedBall, dist_eq_norm] at hz
  have hzx : ‖z - x‖ ≤ 11 * √(n : ℝ) * ρ := by
    have := norm_sub_le_norm_sub_add_norm_sub z (pcellCorner X₀.1 (X₀.2 - 3 * r ^ 2) ρ h₀ ij).1 x
    rw [norm_sub_rev (pcellCorner X₀.1 (X₀.2 - 3 * r ^ 2) ρ h₀ ij).1 x] at this
    nlinarith
  refine ⟨⟨mem_of_infDist_compl_pos ?_, ?_⟩, ?_, ?_⟩
  · have := infDist_lip Ωᶜ x z; rw [norm_sub_rev] at this
    linarith [hc.hxd1]
  · rw [mem_ball, dist_eq_norm]
    have := norm_sub_le_norm_sub_add_norm_sub z x X₀.1
    linarith [hc.hxr]
  · have e : (4 * r) ^ 2 = 16 * r ^ 2 := by ring
    simp only at hs' ⊢
    rw [e]
    linarith [hs'.1, hc.ht1]
  · simp only at hs' ⊢
    have : ρ ^ 2 * (13 * h₀) ≤ 13 * (r ^ 2 / 64) := by nlinarith
    linarith [hs'.2, hc.ht2]

/-- A cell meeting `S_k` lies in the enlarged layer. -/
theorem CellPt.sub_layer {Ω : Set 𝔼} {r : ℝ} {X₀ : 𝔼 × ℝ} {k : ℕ} {ρ h₀ : ℝ}
    {ij : (Fin n → ℤ) × ℤ} {x : 𝔼} {t : ℝ} (hc : CellPt Ω r X₀ k ρ h₀ ij x t) (hr : 0 < r)
    (hρ0 : 0 < ρ) (hρn : √(n : ℝ) * ρ ≤ r / 2 ^ k / 44) (hρt : h₀ * ρ ^ 2 ≤ r ^ 2 / 64) :
    pcell X₀.1 (X₀.2 - 3 * r ^ 2) ρ h₀ ij ⊆
      bdryLayer Ω X₀.1 (2 * r) (2 * r / 2 ^ k) ×ˢ Icc (X₀.2 - 4 * r ^ 2) (X₀.2 - r ^ 2) := by
  have hrk0 : r / 2 ^ k ≤ r := div_le_self hr.le (one_le_pow₀ (by norm_num))
  have hrk1 : 0 < r / 2 ^ k := by positivity
  intro z hz
  obtain ⟨hzx, hzt⟩ := pcell_mem_sub hρ0 hz hc.hxc
  simp only at hzx hzt
  rw [abs_le] at hzt
  have hzd1 := infDist_lip Ωᶜ z.1 x
  have hzd2 := infDist_lip Ωᶜ x z.1
  rw [norm_sub_rev] at hzd2
  refine ⟨⟨⟨mem_of_infDist_compl_pos (by linarith [hc.hxd1]), ?_⟩, ?_⟩, ?_, ?_⟩
  · rw [mem_ball, dist_eq_norm]
    have := norm_sub_le_norm_sub_add_norm_sub z.1 x X₀.1
    linarith [hc.hxr]
  · have : 2 * r / 2 ^ k = r / 2 ^ k + r / 2 ^ k := by ring
    linarith [hc.hxd2]
  · linarith [hc.ht1]
  · linarith [hc.ht2]


theorem measurableSet_p36Layer {Ω : Set 𝔼} (hΩo : IsOpen Ω) (r : ℝ) (X₀ : 𝔼 × ℝ) (k : ℕ) :
    MeasurableSet (p36Layer Ω r X₀ k) := by
  have hc : Continuous fun x : 𝔼 => infDist x Ωᶜ := continuous_infDist_pt _
  refine MeasurableSet.prod ?_ measurableSet_Ioo
  have e : {x : 𝔼 | x ∈ Ω ∩ ball X₀.1 r ∧ r / 2 ^ (k + 1) < infDist x Ωᶜ ∧
      infDist x Ωᶜ ≤ r / 2 ^ k} = (Ω ∩ ball X₀.1 r) ∩
        ((fun x => infDist x Ωᶜ) ⁻¹' Ioi (r / 2 ^ (k + 1)) ∩
          (fun x => infDist x Ωᶜ) ⁻¹' Iic (r / 2 ^ k)) := by
    ext x; simp
  rw [e]
  exact ((hΩo.inter isOpen_ball).measurableSet).inter
    ((measurableSet_Ioi.preimage hc.measurable).inter (measurableSet_Iic.preimage hc.measurable))

/-- **The top point of a cell**: the minimum of `v` over `B̄(w, ρ/8) × {τ + 5h₀ρ²}` is at most
`(v(Y) + ε)/(c₀ g^{32k+219} g'^A)`. -/
theorem cell_top {Ω : Set 𝔼} {κ lam Λ : ℝ} {ω : ℝ → ℝ} {r r₀ K L : ℝ} {X₀ : 𝔼 × ℝ}
    {a : 𝔼 × ℝ → Matrix (Fin n) (Fin n) ℝ} {b p : 𝔼 × ℝ → 𝔼} {c p0 v : 𝔼 × ℝ → ℝ}
    (hs : P36Scale Ω r₀ K L r X₀.1) (h : P36Hyp Ω κ lam Λ ω r X₀ a b p c p0 v)
    {g g' c₀ h₀ : ℝ} {A : ℕ} (hg0 : 0 < g) (hg1 : g ≤ 1) (hg'0 : 0 < g')
    (hc₀ : 0 < c₀) (hh₀ : 1 ≤ h₀) {Y : 𝔼 × ℝ}
    (htrans : ∀ (w : 𝔼) (ts m ρ₀ : ℝ), w ∈ Ω → ‖w - X₀.1‖ ≤ 5 * r / 4 →
      X₀.2 - 4 * r ^ 2 ≤ ts → ts + (infDist w Ωᶜ / 16) ^ 2 ≤ X₀.2 - 19 / 10 * r ^ 2 →
      0 ≤ m → infDist w Ωᶜ / 16 ≤ ρ₀ * 4 ^ A →
      (∀ x ∈ ball w (ρ₀ / 8), m ≤ v (x, ts)) →
      c₀ * g ^ ⌈45 * |Real.log (r / 64 / infDist w Ωᶜ)|⌉₊ * (g' ^ A * m) ≤ v Y)
    (k : ℕ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρd : 11 * √(n : ℝ) * ρ ≤ r / 2 ^ k / 4)
    (hρA : r / 2 ^ k / 8 ≤ ρ * 4 ^ A) (hρt : h₀ * ρ ^ 2 ≤ r ^ 2 / 64) {ε : ℝ} (hε : 0 < ε)
    {ij : (Fin n → ℤ) × ℤ} {x : 𝔼} {t : ℝ} (hcp : CellPt Ω r X₀ k ρ h₀ ij x t) :
    ∃ xs : 𝔼, ‖xs - ((pcellCorner X₀.1 (X₀.2 - 3 * r ^ 2) ρ h₀ ij).1 +
        ρ • eCenter (0 : ℤ) (0 : Fin n → ℤ))‖ ≤ ρ / 8 ∧
      0 ≤ v (xs, (pcellCorner X₀.1 (X₀.2 - 3 * r ^ 2) ρ h₀ ij).2 + ρ ^ 2 * (5 * h₀)) ∧
      v (xs, (pcellCorner X₀.1 (X₀.2 - 3 * r ^ 2) ρ h₀ ij).2 + ρ ^ 2 * (5 * h₀)) ≤
        (v Y + ε) / (c₀ * g ^ (32 * k + 219) * g' ^ A) := by
  have hr := hs.hr
  have hsqn := one_le_sqrt_of_frontier hs.hx₀
  have e11 : 11 * √(n : ℝ) * ρ = 11 * (√(n : ℝ) * ρ) := by ring
  have hρn : √(n : ℝ) * ρ ≤ r / 2 ^ k / 44 := by rw [e11] at hρd; linarith
  have hcyl := hcp.cyl hr hρ0 hsqn hρd hρt hh₀
  obtain ⟨hwx, hwΩ, hwx₀, hdw1, hdw2⟩ := hcp.center hr hρ0 hρn
  set corner := pcellCorner X₀.1 (X₀.2 - 3 * r ^ 2) ρ h₀ ij with hcorner
  set w : 𝔼 := corner.1 + ρ • eCenter (0 : ℤ) (0 : Fin n → ℤ) with hw
  obtain ⟨-, htc1, htc2⟩ := pcell_corner_sub hρ0 hcp.hxc
  rw [← hcorner] at htc1 htc2
  simp only at htc1 htc2
  set ts : ℝ := corner.2 + ρ ^ 2 * (5 * h₀) with hts
  have hrk0 : r / 2 ^ k ≤ r := div_le_self hr.le (one_le_pow₀ (by norm_num))
  have hρ2 : ρ ^ 2 ≤ r ^ 2 / 64 := by
    have : ρ ^ 2 ≤ h₀ * ρ ^ 2 := le_mul_of_one_le_left (sq_nonneg ρ) hh₀
    linarith
  have h5 : ρ ^ 2 * (5 * h₀) = 5 * (h₀ * ρ ^ 2) := by ring
  have hts0 : X₀.2 - 4 * r ^ 2 ≤ ts := by
    have h1 : 0 ≤ h₀ * ρ ^ 2 := by positivity
    rw [hts, h5]; linarith [hcp.ht1]
  have hts1 : ts + (infDist w Ωᶜ / 16) ^ 2 ≤ X₀.2 - 19 / 10 * r ^ 2 := by
    have h1 : (infDist w Ωᶜ / 16) ^ 2 ≤ (2 * r / 16) ^ 2 := by
      have h0 : 0 ≤ infDist w Ωᶜ := infDist_nonneg
      have : 2 * r / 2 ^ k ≤ 2 * r := div_le_self (by positivity) (one_le_pow₀ (by norm_num))
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    have e : (2 * r / 16) ^ 2 = r ^ 2 / 64 := by ring
    rw [hts, h5]; linarith [hcp.ht2]
  have hwc : ‖w - corner.1‖ ≤ √(n : ℝ) * ρ := by
    rw [hw, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ0.le]
    have := norm_eCenter_le (n := n)
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right this hρ0.le
  have hKtD : ∀ z ∈ closedBall w (ρ / 8), (z, ts) ∈
      (Ω ∩ ball X₀.1 (4 * r)) ×ˢ Ioo (X₀.2 - (4 * r) ^ 2) X₀.2 := by
    intro z hz
    have hρ9 : ρ / 8 + √(n : ℝ) * ρ ≤ ρ * (9 * √(n : ℝ) + 1) := by
      have : ρ * (9 * √(n : ℝ) + 1) = 9 * (√(n : ℝ) * ρ) + ρ := by ring
      have : 0 ≤ √(n : ℝ) * ρ := by positivity
      linarith
    refine hcyl ⟨?_, ?_, ?_⟩
    · rw [mem_closedBall, dist_eq_norm] at hz ⊢
      have h1 := norm_sub_le_norm_sub_add_norm_sub z w corner.1
      linarith
    · simp only [hts]
      have : 0 ≤ ρ ^ 2 * (5 * h₀) := by positivity
      have : 0 ≤ ρ ^ 2 := sq_nonneg ρ
      linarith
    · simp only [hts]
      have : ρ ^ 2 * (5 * h₀) ≤ ρ ^ 2 * (13 * h₀) := by
        apply mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg ρ)
      linarith
  have hvcont : ContinuousOn (fun z => v (z, ts)) (closedBall w (ρ / 8)) :=
    (h.hvc.mono subset_closure).comp (Continuous.prodMk_left ts).continuousOn
      (fun z hz => hKtD z hz)
  obtain ⟨xs, hxsK, hxsmin⟩ := (isCompact_closedBall w (ρ / 8)).exists_isMinOn
    ⟨w, mem_closedBall_self (by positivity)⟩ hvcont
  have hm0 : 0 ≤ v (xs, ts) := h.hv0 _ (hKtD xs hxsK)
  have hd16 : infDist w Ωᶜ / 16 ≤ ρ * 4 ^ A := by
    have e : 2 * r / 2 ^ k / 16 = r / 2 ^ k / 8 := by ring
    linarith
  have hT := htrans w ts (v (xs, ts)) ρ hwΩ hwx₀ hts0 hts1 hm0 hd16
    (fun z hz => hxsmin (ball_subset_closedBall hz))
  have hJ := ceil_log_le (k := k) hr (by
    have : r / 2 ^ (k + 2) = r / 2 ^ k / 4 := by rw [pow_succ, pow_succ]; ring
    rw [this]; exact hdw1) hdw2
  have hgJ : g ^ (32 * k + 219) ≤ g ^ ⌈45 * |Real.log (r / 64 / infDist w Ωᶜ)|⌉₊ :=
    pow_le_pow_of_le_one hg0.le hg1 hJ
  have hden : 0 < c₀ * g ^ (32 * k + 219) * g' ^ A := by positivity
  refine ⟨xs, by rw [← dist_eq_norm]; exact hxsK, hm0, ?_⟩
  rw [le_div_iff₀ hden]
  have h1 : c₀ * g ^ (32 * k + 219) * (g' ^ A * v (xs, ts)) ≤
      c₀ * g ^ ⌈45 * |Real.log (r / 64 / infDist w Ωᶜ)|⌉₊ * (g' ^ A * v (xs, ts)) := by
    gcongr
  have e : v (xs, ts) * (c₀ * g ^ (32 * k + 219) * g' ^ A) =
      c₀ * g ^ (32 * k + 219) * (g' ^ A * v (xs, ts)) := by ring
  linarith

/-- **The bound on one cell of the layer `S_k`.** -/
theorem cell_bound {Ω : Set 𝔼} {κ lam Λ : ℝ} {ω : ℝ → ℝ} {r r₀ K L : ℝ} {X₀ : 𝔼 × ℝ}
    {a : 𝔼 × ℝ → Matrix (Fin n) (Fin n) ℝ} {b p : 𝔼 × ℝ → 𝔼} {c p0 v : 𝔼 × ℝ → ℝ}
    (hs : P36Scale Ω r₀ K L r X₀.1) (h : P36Hyp Ω κ lam Λ ω r X₀ a b p c p0 v)
    {g g' c₀ h₀ C q : ℝ} {A : ℕ} (hg0 : 0 < g) (hg1 : g ≤ 1) (hg'0 : 0 < g')
    (hc₀ : 0 < c₀) (hh₀ : 1 ≤ h₀) (hC : 0 < C) {Y : 𝔼 × ℝ} (hY0 : 0 ≤ v Y)
    (htrans : ∀ (w : 𝔼) (ts m ρ₀ : ℝ), w ∈ Ω → ‖w - X₀.1‖ ≤ 5 * r / 4 →
      X₀.2 - 4 * r ^ 2 ≤ ts → ts + (infDist w Ωᶜ / 16) ^ 2 ≤ X₀.2 - 19 / 10 * r ^ 2 →
      0 ≤ m → infDist w Ωᶜ / 16 ≤ ρ₀ * 4 ^ A →
      (∀ x ∈ ball w (ρ₀ / 8), m ≤ v (x, ts)) →
      c₀ * g ^ ⌈45 * |Real.log (r / 64 / infDist w Ωᶜ)|⌉₊ * (g' ^ A * m) ≤ v Y)
    (hce : ∀ (x₀c : 𝔼) (τ ρ : ℝ) (y_top : 𝔼) (t_top : ℝ) (B : Set (𝔼 × ℝ)) (M : ℝ),
      0 < ρ → ρ ≤ 1 →
      closedBall x₀c (ρ * (9 * √(n : ℝ) + 1)) ×ˢ Icc (τ - ρ ^ 2) (τ + ρ ^ 2 * (13 * h₀)) ⊆
        (Ω ∩ ball X₀.1 (4 * r)) ×ˢ Ioo (X₀.2 - (4 * r) ^ 2) X₀.2 →
      dist y_top (eCenter (0 : ℤ) (0 : Fin n → ℤ)) ≤ 2 * √(n : ℝ) → 5 * h₀ ≤ t_top →
      t_top ≤ 12 * h₀ → MeasurableSet B →
      (fun z => pscale x₀c τ ρ (toE z)) ⁻¹' B ⊆
        dyadicCube (0 : ℤ) (0 : Fin n → ℤ) ×ˢ Ico 0 h₀ →
      0 < M → 0 ≤ v (pscale x₀c τ ρ (y_top, t_top)) →
      v (pscale x₀c τ ρ (y_top, t_top)) ≤ M →
      B ⊆ (Ω ∩ ball X₀.1 (4 * r)) ×ˢ Ioo (X₀.2 - (4 * r) ^ 2) X₀.2 →
      ∫⁻ X in B, ENNReal.ofReal (v X ^ q) ≤ ENNReal.ofReal (M ^ q * (h₀ + C) * ρ ^ (n + 2)))
    (k : ℕ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hρd : 11 * √(n : ℝ) * ρ ≤ r / 2 ^ k / 4)
    (hρA : r / 2 ^ k / 8 ≤ ρ * 4 ^ A) (hρt : h₀ * ρ ^ 2 ≤ r ^ 2 / 64) {ε : ℝ} (hε : 0 < ε)
    (ij : (Fin n → ℤ) × ℤ)
    (hne : (p36Layer Ω r X₀ k ∩ pcell X₀.1 (X₀.2 - 3 * r ^ 2) ρ h₀ ij).Nonempty) :
    ∫⁻ z in p36Layer Ω r X₀ k ∩ pcell X₀.1 (X₀.2 - 3 * r ^ 2) ρ h₀ ij,
        ENNReal.ofReal (v z ^ q) ≤
      ENNReal.ofReal (((v Y + ε) / (c₀ * g ^ (32 * k + 219) * g' ^ A)) ^ q * (h₀ + C) / h₀) *
        volume (pcell X₀.1 (X₀.2 - 3 * r ^ 2) ρ h₀ ij) := by
  have hr := hs.hr
  have hsqn := one_le_sqrt_of_frontier hs.hx₀
  obtain ⟨⟨x, t⟩, hz⟩ := hne
  have hcp := CellPt.of_mem hz
  simp only at hcp
  have hcyl := hcp.cyl hr hρ0 hsqn hρd hρt hh₀
  obtain ⟨xs, hxsw, hm0, hmM⟩ :=
    cell_top hs h hg0 hg1 hg'0 hc₀ hh₀ htrans k hρ0 hρd hρA hρt hε hcp
  set corner := pcellCorner X₀.1 (X₀.2 - 3 * r ^ 2) ρ h₀ ij with hcorner
  set Mk := (v Y + ε) / (c₀ * g ^ (32 * k + 219) * g' ^ A) with hMk
  have hden : 0 < c₀ * g ^ (32 * k + 219) * g' ^ A := by positivity
  have hMk0 : 0 < Mk := by rw [hMk]; positivity
  have hP : pscale corner.1 corner.2 ρ (ρ⁻¹ • (xs - corner.1), 5 * h₀) =
      (xs, corner.2 + ρ ^ 2 * (5 * h₀)) := by
    simp only [pscale, smul_smul, mul_inv_cancel₀ hρ0.ne', one_smul, add_sub_cancel]
  have hytop : dist (ρ⁻¹ • (xs - corner.1)) (eCenter (0 : ℤ) (0 : Fin n → ℤ)) ≤
      2 * √(n : ℝ) := by
    rw [dist_eq_norm]
    have e : ρ⁻¹ • (xs - corner.1) - eCenter (0 : ℤ) (0 : Fin n → ℤ) =
        ρ⁻¹ • (xs - (corner.1 + ρ • eCenter (0 : ℤ) (0 : Fin n → ℤ))) := by
      rw [smul_sub, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hρ0.ne', one_smul]; abel
    rw [e, norm_smul, Real.norm_of_nonneg (by positivity)]
    have h2 : ρ⁻¹ * ‖xs - (corner.1 + ρ • eCenter (0 : ℤ) (0 : Fin n → ℤ))‖ ≤ 1 / 8 := by
      rw [inv_mul_le_iff₀ hρ0]; linarith
    linarith
  have hBmeas : MeasurableSet (p36Layer Ω r X₀ k ∩ pcell X₀.1 (X₀.2 - 3 * r ^ 2) ρ h₀ ij) :=
    (measurableSet_p36Layer hs.hΩo r X₀ k).inter (measurableSet_pcell _ _ _ _ _)
  have hBpre : (fun z => pscale corner.1 corner.2 ρ (toE z)) ⁻¹'
      (p36Layer Ω r X₀ k ∩ pcell X₀.1 (X₀.2 - 3 * r ^ 2) ρ h₀ ij) ⊆
        dyadicCube (0 : ℤ) (0 : Fin n → ℤ) ×ˢ Ico 0 h₀ := by
    rw [← pcell_preimage X₀.1 (X₀.2 - 3 * r ^ 2) hρ0 ij]
    exact preimage_mono inter_subset_right
  have hBD : p36Layer Ω r X₀ k ∩ pcell X₀.1 (X₀.2 - 3 * r ^ 2) ρ h₀ ij ⊆
      (Ω ∩ ball X₀.1 (4 * r)) ×ˢ Ioo (X₀.2 - (4 * r) ^ 2) X₀.2 := by
    intro z hz'
    obtain ⟨⟨⟨hzΩ, hzr⟩, -, -⟩, hzt1, hzt2⟩ := hz'.1
    have hr2 : 0 < r ^ 2 := by positivity
    refine ⟨⟨hzΩ, ball_subset_ball (by linarith) hzr⟩, ?_, ?_⟩
    · have e : (4 * r) ^ 2 = 16 * r ^ 2 := by ring
      rw [e]; linarith
    · linarith
  have hI := hce corner.1 corner.2 ρ (ρ⁻¹ • (xs - corner.1)) (5 * h₀) _ Mk hρ0 hρ1 hcyl hytop
    le_rfl (by linarith) hBmeas hBpre hMk0 (by rw [hP]; exact hm0) (by rw [hP]; exact hmM) hBD
  rw [volume_pcell X₀.1 (X₀.2 - 3 * r ^ 2) h₀ hρ0 ij, ← ENNReal.ofReal_mul (by
    have : 0 ≤ Mk ^ q := Real.rpow_nonneg hMk0.le q
    positivity)]
  calc _ ≤ ENNReal.ofReal (Mk ^ q * (h₀ + C) * ρ ^ (n + 2)) := hI
    _ = ENNReal.ofReal (Mk ^ q * (h₀ + C) / h₀ * (h₀ * ρ ^ (n + 2))) := by
        congr 1; field_simp

end ReactionDiffusionLib.LamLou.Internal.Ch01Huska

end
