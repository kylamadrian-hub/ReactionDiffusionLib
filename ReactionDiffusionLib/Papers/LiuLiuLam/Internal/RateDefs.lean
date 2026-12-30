/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Order.LiminfLimsup

/-!
# Rate functions of the speed

Rate-function layer (Q. Liu, S. Liu, K.-Y. Lam I–III): for a positive solution `w(t, x)`, the rate
functions of the speed `s = x/t`
`lowerRate w s = liminf_{t→∞, s'→s} −log w(t, s't)/t`,
`upperRate w s = limsup_{t→∞, s'→s} −log w(t, s't)/t` (the half-relaxed limits of
`−ε log w(t/ε, x/ε)` at `t = 1`; by 1-homogeneity no time variable is needed). Basic filter
facts: eventual bounds from the rates and conversely, semicontinuity, nonnegativity
(`0 < w ≤ 1`), all under a finiteness hypothesis `RateFin`.
-/

public section

namespace LiuLiuLam.Internal.Rate

open Set Filter Topology Real

/-- `−log w(t, st)/t` as a function of `(t, s)`. -/
@[expose] noncomputable def rateFn (w : ℝ → ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -Real.log (w p.1 (p.2 * p.1)) / p.1

/-- The lower rate function. -/
@[expose] noncomputable def lowerRate (w : ℝ → ℝ → ℝ) (s : ℝ) : ℝ :=
  liminf (rateFn w) (atTop ×ˢ 𝓝 s)

/-- The upper rate function. -/
@[expose] noncomputable def upperRate (w : ℝ → ℝ → ℝ) (s : ℝ) : ℝ :=
  limsup (rateFn w) (atTop ×ˢ 𝓝 s)

/-- Finiteness of the rates near every point of `Ω`. -/
@[expose] def RateFin (w : ℝ → ℝ → ℝ) (Ω : Set ℝ) : Prop :=
  ∀ s ∈ Ω, ∃ Q : ℝ, ∀ᶠ p in atTop ×ˢ 𝓝 s, rateFn w p ≤ Q

variable {w : ℝ → ℝ → ℝ} {Ω : Set ℝ}

theorem rateFn_nonneg (hpos : ∀ t, 0 < t → ∀ x, 0 < w t x) (h1 : ∀ t, 0 < t → ∀ x, w t x ≤ 1)
    {p : ℝ × ℝ} (hp : 0 < p.1) : 0 ≤ rateFn w p := by
  unfold rateFn
  have := Real.log_nonpos (hpos p.1 hp (p.2 * p.1)).le (h1 p.1 hp (p.2 * p.1))
  exact div_nonneg (by linarith) hp.le

theorem eventually_rateFn_nonneg (hpos : ∀ t, 0 < t → ∀ x, 0 < w t x)
    (h1 : ∀ t, 0 < t → ∀ x, w t x ≤ 1) (s : ℝ) :
    ∀ᶠ p in atTop ×ˢ 𝓝 s, 0 ≤ rateFn w p :=
  (tendsto_fst.eventually (eventually_gt_atTop 0)).mono fun _ hp =>
    rateFn_nonneg hpos h1 hp

theorem upperRate_le_of_eventually (hpos : ∀ t, 0 < t → ∀ x, 0 < w t x)
    (h1 : ∀ t, 0 < t → ∀ x, w t x ≤ 1) {s y : ℝ}
    (h : ∀ᶠ p in atTop ×ˢ 𝓝 s, rateFn w p ≤ y) : upperRate w s ≤ y :=
  limsup_le_of_le (isCoboundedUnder_le_of_eventually_le _ (eventually_rateFn_nonneg hpos h1 s)) h

theorem le_lowerRate_of_eventually {s y Q : ℝ} (hQ : ∀ᶠ p in atTop ×ˢ 𝓝 s, rateFn w p ≤ Q)
    (h : ∀ᶠ p in atTop ×ˢ 𝓝 s, y ≤ rateFn w p) : y ≤ lowerRate w s :=
  le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le _ hQ) h

theorem eventually_lt_of_upperRate_lt {s y Q : ℝ}
    (hQ : ∀ᶠ p in atTop ×ˢ 𝓝 s, rateFn w p ≤ Q) (h : upperRate w s < y) :
    ∀ᶠ p in atTop ×ˢ 𝓝 s, rateFn w p < y :=
  eventually_lt_of_limsup_lt h (isBoundedUnder_of_eventually_le hQ)

theorem eventually_gt_of_lt_lowerRate (hpos : ∀ t, 0 < t → ∀ x, 0 < w t x)
    (h1 : ∀ t, 0 < t → ∀ x, w t x ≤ 1) {s y : ℝ} (h : y < lowerRate w s) :
    ∀ᶠ p in atTop ×ˢ 𝓝 s, y < rateFn w p :=
  eventually_lt_of_lt_liminf h (isBoundedUnder_of_eventually_ge (u := rateFn w)
    (f := atTop ×ˢ 𝓝 s) (eventually_rateFn_nonneg hpos h1 s))

/-- Restriction to the ray `s` fixed. -/
theorem eventually_ray {s : ℝ} {P : ℝ × ℝ → Prop} (h : ∀ᶠ p in atTop ×ˢ 𝓝 s, P p) :
    ∀ᶠ t in atTop, P (t, s) := by
  have : (atTop : Filter ℝ) ×ˢ pure s ≤ atTop ×ˢ 𝓝 s := prod_mono le_rfl (pure_le_nhds s)
  have h2 := h.filter_mono this
  rw [prod_pure] at h2
  exact h2

theorem upperRate_nonneg (hpos : ∀ t, 0 < t → ∀ x, 0 < w t x)
    (h1 : ∀ t, 0 < t → ∀ x, w t x ≤ 1) (hfin : RateFin w Ω) {s : ℝ} (hs : s ∈ Ω) :
    0 ≤ upperRate w s := by
  obtain ⟨Q, hQ⟩ := hfin s hs
  exact le_limsup_of_le (isBoundedUnder_of_eventually_le hQ)
    fun c hc => (hc.and (eventually_rateFn_nonneg hpos h1 s)).exists.elim fun p hp =>
      hp.2.trans hp.1

theorem lowerRate_nonneg (hpos : ∀ t, 0 < t → ∀ x, 0 < w t x)
    (h1 : ∀ t, 0 < t → ∀ x, w t x ≤ 1) (hfin : RateFin w Ω) {s : ℝ} (hs : s ∈ Ω) :
    0 ≤ lowerRate w s := by
  obtain ⟨Q, hQ⟩ := hfin s hs
  exact le_lowerRate_of_eventually hQ (eventually_rateFn_nonneg hpos h1 s)

/-- An eventual property near `s` holds near every point of a neighbourhood of `s`. -/
theorem eventually_nhds_of_eventually_prod {s : ℝ} {P : ℝ × ℝ → Prop}
    (h : ∀ᶠ p in atTop ×ˢ 𝓝 s, P p) : ∀ᶠ s' in 𝓝 s, ∀ᶠ p in atTop ×ˢ 𝓝 s', P p := by
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 h
  filter_upwards [eventually_eventually_nhds.2 hB] with s' hs'
  exact mem_of_superset (prod_mem_prod hA hs') hAB

theorem upperSemicontinuousOn_upperRate (hpos : ∀ t, 0 < t → ∀ x, 0 < w t x)
    (h1 : ∀ t, 0 < t → ∀ x, w t x ≤ 1) (hfin : RateFin w Ω) :
    UpperSemicontinuousOn (upperRate w) Ω := by
  intro s hs y hy
  obtain ⟨Q, hQ⟩ := hfin s hs
  obtain ⟨y', hy1, hy2⟩ := exists_between hy
  have h := eventually_lt_of_upperRate_lt hQ hy1
  refine nhdsWithin_le_nhds ((eventually_nhds_of_eventually_prod h).mono fun s' hs' => ?_)
  exact (upperRate_le_of_eventually hpos h1 (hs'.mono fun p hp => hp.le)).trans_lt hy2

theorem lowerSemicontinuousOn_lowerRate (hpos : ∀ t, 0 < t → ∀ x, 0 < w t x)
    (h1 : ∀ t, 0 < t → ∀ x, w t x ≤ 1) (hfin : RateFin w Ω) :
    LowerSemicontinuousOn (lowerRate w) Ω := by
  intro s hs y hy
  obtain ⟨Q, hQ⟩ := hfin s hs
  obtain ⟨y', hy1, hy2⟩ := exists_between hy
  have h := (eventually_gt_of_lt_lowerRate hpos h1 hy2).and hQ
  refine nhdsWithin_le_nhds ((eventually_nhds_of_eventually_prod h).mono fun s' hs' => ?_)
  exact hy1.trans_le (le_lowerRate_of_eventually (hs'.mono fun p hp => hp.2)
    (hs'.mono fun p hp => hp.1.le))

end LiuLiuLam.Internal.Rate

end
