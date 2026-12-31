/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Harnack.Steps

/-!
# The global Harnack inequality with lag (internal)

`lagged`: for `N ≥ 1` there are `ℓ ∈ (0, δ₀/4]` and `C ≥ 1`, depending only on `Ω, κ, ω, δ₀, λ,
Λ`, such that `u(x, s) ≤ C u(y, t)` for all `x, y ∈ Ω`, `s ≥ δ₀/2`, `ℓ ≤ t − s ≤ 2ℓ`, `t < T`,
under `HData`. The chain (Húska 2006, (3.13)–(3.26), at one scale `r`): if `x` is within `α₂ r/4`
of `∂Ω`, a boundary step (`bdry_step`) from `x` to an interior point `x₁` near the nearest
boundary point (`up_step`); an interior step (`int_step`) from `x₁` to `x₂`; if `y` is within
`α₂ r/4` of `∂Ω`, a boundary step from an interior point `x₂` to `y` (`down_step`). The last
boundary step ends at the time `t < T` itself, using the data only up to `t + η ≤ T`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Harnack.lagged`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Harnack

open MeasureTheory Set Filter Metric Topology TauCeti TauCeti.PDE

/-- The boundary step at scale `r` (the conclusion of `bdry_step`). -/
def BStep {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (lam Λ κ : ℝ) (ω : ℝ → ℝ)
    (r α₂ C₅ : ℝ) : Prop :=
  ∀ x₀ ∈ frontier Ω, ∀ (T : ℝ)
    (a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
    (b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
    (c p0 u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ), HData Ω T lam Λ κ ω a b p c p0 u →
    ∀ τ : ℝ, 16 * r ^ 2 ≤ τ → τ ≤ T →
    ∀ x ∈ Ω ∩ ball x₀ (α₂ * r), ∀ s ∈ Ioo (τ - 2 * r ^ 2 - (α₂ * r) ^ 2) (τ - 2 * r ^ 2),
    ∀ y ∈ Ω ∩ ball x₀ r, ∀ t ∈ Ioo (τ - r ^ 2) τ, u (x, s) ≤ C₅ * u (y, t)

/-- Interior points near the boundary at all heights `h ≤ R`. -/
def IPt {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (R : ℝ) : Prop :=
  ∀ y ∈ frontier Ω, ∀ h : ℝ, 0 < h → h ≤ R →
    ∃ w ∈ Ω, ‖w - y‖ ≤ h ∧ h ≤ infDist w (frontier Ω)

theorem scale_facts {r α₂ : ℝ} (hr : 0 < r) (hα0 : 0 < α₂) (hα1 : α₂ < 1) :
    0 < α₂ * r ∧ α₂ * r < r ∧ (α₂ * r) ^ 2 < r ^ 2 ∧ 0 < r ^ 2 := by
  have h1 : 0 < α₂ * r := mul_pos hα0 hr
  have h2 : α₂ * r < r := by nlinarith
  exact ⟨h1, h2, by nlinarith, by positivity⟩

/-- **From a point near the boundary to an interior point** (one boundary step). -/
theorem up_step {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsSmoothConnectedDomain Ω)
    (hN : 0 < N) {lam Λ κ : ℝ} {ω : ℝ → ℝ} {r α₂ C₅ R : ℝ} (hr : 0 < r) (hα0 : 0 < α₂)
    (hα1 : α₂ < 1) (hrR : r ≤ R) (HB : BStep Ω lam Λ κ ω r α₂ C₅) (HI : IPt Ω R) {T : ℝ}
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c p0 u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hd : HData Ω T lam Λ κ ω a b p c p0 u) {x : EuclideanSpace ℝ (Fin N)} {s : ℝ}
    (hx : x ∈ Ω) (hs : 14 * r ^ 2 ≤ s) (hsT : s + 3 * r ^ 2 ≤ T) :
    ∃ x₁ ∈ Ω, α₂ * r / 4 < infDist x₁ (frontier Ω) ∧ ∃ s₁, s ≤ s₁ ∧ s₁ ≤ s + 2 * r ^ 2 ∧
      u (x, s) ≤ max C₅ 1 * u (x₁, s₁) := by
  obtain ⟨h1, h2, h3, h4⟩ := scale_facts hr hα0 hα1
  by_cases hfar : α₂ * r / 4 < infDist x (frontier Ω)
  · have hu0 : 0 ≤ u (x, s) := hd.hpos _ ⟨hx, by linarith, by linarith⟩
    exact ⟨x, hx, hfar, s, le_rfl, by linarith,
      le_mul_of_one_le_left hu0 (le_max_right _ _)⟩
  rw [not_lt] at hfar
  obtain ⟨y₀, hy₀, hd0⟩ := exists_nearest hΩ hN x
  obtain ⟨w, hw, hwy, hwd⟩ := HI y₀ hy₀ (α₂ * r / 2) (by positivity) (by linarith)
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (α₂ * r) ^ 2 / 2 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hxb : x ∈ Ω ∩ ball y₀ (α₂ * r) := ⟨hx, by rw [mem_ball]; linarith⟩
  have hwb : w ∈ Ω ∩ ball y₀ r := ⟨hw, by rw [mem_ball, dist_eq_norm]; linarith⟩
  have key := HB y₀ hy₀ T a b p c p0 u hd (s + ε + 2 * r ^ 2) (by linarith) (by linarith)
    x hxb s ⟨by linarith, by linarith⟩ w hwb (s + ε + 3 / 2 * r ^ 2)
    ⟨by linarith, by linarith⟩
  have hu1 : 0 ≤ u (w, s + ε + 3 / 2 * r ^ 2) := hd.hpos _ ⟨hw, by linarith, by linarith⟩
  exact ⟨w, hw, by linarith, s + ε + 3 / 2 * r ^ 2, by linarith, by linarith,
    key.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hu1)⟩

/-- **From an interior point to a point near the boundary** (one boundary step ending at
`t < T`). -/
theorem down_step {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsSmoothConnectedDomain Ω)
    (hN : 0 < N) {lam Λ κ : ℝ} {ω : ℝ → ℝ} {r α₂ C₅ R : ℝ} (hr : 0 < r) (hα0 : 0 < α₂)
    (hα1 : α₂ < 1) (hrR : r ≤ R) (HB : BStep Ω lam Λ κ ω r α₂ C₅) (HI : IPt Ω R) {T : ℝ}
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c p0 u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hd : HData Ω T lam Λ κ ω a b p c p0 u) {y : EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (hy : y ∈ Ω) (ht : 16 * r ^ 2 ≤ t) (htT : t < T) :
    ∃ x₂ ∈ Ω, α₂ * r / 4 < infDist x₂ (frontier Ω) ∧ ∃ s₂, t - 3 * r ^ 2 ≤ s₂ ∧ s₂ ≤ t ∧
      u (x₂, s₂) ≤ max C₅ 1 * u (y, t) := by
  obtain ⟨h1, h2, h3, h4⟩ := scale_facts hr hα0 hα1
  by_cases hfar : α₂ * r / 4 < infDist y (frontier Ω)
  · have hu0 : 0 ≤ u (y, t) := hd.hpos _ ⟨hy, by linarith, htT.le⟩
    exact ⟨y, hy, hfar, t, by linarith, le_rfl,
      le_mul_of_one_le_left hu0 (le_max_right _ _)⟩
  rw [not_lt] at hfar
  obtain ⟨y₀, hy₀, hd0⟩ := exists_nearest hΩ hN y
  obtain ⟨w, hw, hwy, hwd⟩ := HI y₀ hy₀ (α₂ * r / 2) (by positivity) (by linarith)
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (α₂ * r) ^ 2 / 2 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min (r ^ 2) (T - t) / 2 := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; exact half_pos (lt_min h4 (by linarith))
  have hη1 : η ≤ r ^ 2 / 2 := by rw [hη]; linarith [min_le_left (r ^ 2) (T - t)]
  have hη2 : η ≤ (T - t) / 2 := by rw [hη]; linarith [min_le_right (r ^ 2) (T - t)]
  have hwb : w ∈ Ω ∩ ball y₀ (α₂ * r) := ⟨hw, by rw [mem_ball, dist_eq_norm]; linarith⟩
  have hyb : y ∈ Ω ∩ ball y₀ r := ⟨hy, by rw [mem_ball]; linarith⟩
  have key := HB y₀ hy₀ T a b p c p0 u hd (t + η) (by linarith) (by linarith)
    w hwb (t + η - 2 * r ^ 2 - ε) ⟨by linarith, by linarith⟩ y hyb t
    ⟨by linarith, by linarith⟩
  have hu0 : 0 ≤ u (y, t) := hd.hpos _ ⟨hy, by linarith, htT.le⟩
  exact ⟨w, hw, by linarith, t + η - 2 * r ^ 2 - ε, by linarith, by linarith,
    key.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hu0)⟩

/-- **Global Harnack inequality with lag**, `N ≥ 1`. -/
theorem lagged {N : ℕ} (hN : 0 < N) {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) (κ : ℝ) (hκ : 0 < κ) (ω : ℝ → ℝ)
    (hω : Tendsto ω (𝓝[>] 0) (𝓝 0)) (δ₀ : ℝ) (hδ₀ : 0 < δ₀) (lam Λ : ℝ) (hlam : 0 < lam) :
    ∃ ℓ : ℝ, 0 < ℓ ∧ 4 * ℓ ≤ δ₀ ∧ ∃ C : ℝ, 1 ≤ C ∧ ∀ (T : ℝ)
      (a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
      (b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
      (c p0 u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ), HData Ω T lam Λ κ ω a b p c p0 u →
      ∀ s t : ℝ, δ₀ / 2 ≤ s → ℓ ≤ t - s → t - s ≤ 2 * ℓ → t < T →
      ∀ x ∈ Ω, ∀ y ∈ Ω, u (x, s) ≤ C * u (y, t) := by
  obtain ⟨r₁, hr₁, α₂, hα0, hα1, HBall⟩ := bdry_step hΩ κ hκ ω hω
  obtain ⟨C₅, -, HB⟩ := HBall lam Λ hlam
  obtain ⟨R, hR, HI⟩ := exists_interior_pt hΩ hN
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = min (min r₁ 1) (min R (δ₀ / 28)) := ⟨_, rfl⟩
  have hr : 0 < r := by rw [hrdef]; positivity
  have hrr₁ : r ≤ r₁ := by rw [hrdef]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hr1 : r ≤ 1 := by rw [hrdef]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hrR : r ≤ R := by rw [hrdef]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hrδ : r ≤ δ₀ / 28 := by rw [hrdef]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hr2 : r ^ 2 ≤ δ₀ / 28 := by nlinarith
  obtain ⟨h1, h2, h3, h4⟩ := scale_facts hr hα0 hα1
  have hδi : (α₂ * r / 4) ^ 2 ≤ r ^ 2 := by nlinarith
  obtain ⟨C₄, -, HInt⟩ := int_step hΩ (α₂ * r / 4) (by positivity) (14 * r ^ 2) lam Λ hlam
  have hK : 1 ≤ max C₅ 1 := le_max_right _ _
  have hK4 : 1 ≤ max C₄ 1 := le_max_right _ _
  refine ⟨6 * r ^ 2, by positivity, by linarith, max C₅ 1 * max C₄ 1 * max C₅ 1,
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hK hK4) hK, ?_⟩
  intro T a b p c p0 u hd s t hs hst1 hst2 htT x hx y hy
  have HB' : BStep Ω lam Λ κ ω r α₂ C₅ := HB r hr hrr₁
  obtain ⟨x₁, hx₁, hx₁d, s₁, hs₁a, hs₁b, hu1⟩ :=
    up_step hΩ hN hr hα0 hα1 hrR HB' HI hd (s := s) hx (by linarith) (by linarith)
  obtain ⟨x₂, hx₂, hx₂d, s₂, hs₂a, hs₂b, hu2⟩ :=
    down_step hΩ hN hr hα0 hα1 hrR HB' HI hd (t := t) hy (by linarith) htT
  have hmid := HInt T κ ω a b p c p0 u hd (s₂ - 14 * r ^ 2) (by linarith) (by linarith)
    s₁ s₂ (by linarith) (by linarith) (by linarith) x₂ hx₂ hx₂d x₁ hx₁ hx₁d
  have hu2' : 0 ≤ u (x₂, s₂) := hd.hpos _ ⟨hx₂, by linarith, by linarith⟩
  calc u (x, s) ≤ max C₅ 1 * u (x₁, s₁) := hu1
    _ ≤ max C₅ 1 * (max C₄ 1 * u (x₂, s₂)) := by
        gcongr
        exact hmid.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hu2')
    _ ≤ max C₅ 1 * (max C₄ 1 * (max C₅ 1 * u (y, t))) := by gcongr
    _ = max C₅ 1 * max C₄ 1 * max C₅ 1 * u (y, t) := by ring

end ReactionDiffusionLib.LamLou.Internal.Ch01Harnack

end
