/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.StrongMaxPrinCoopSys.StrongMaxPrinScalar
public import ReactionDiffusionLib.Foundations.StrongMaxPrinCoopSys.CoopSysLeftHalfNonneg
import ReactionDiffusionLib.Foundations.ComPrinSuperSub.WeakMaxPrinUnboundedDomain

/-!
# Strict positivity on a left half-line

* `pos_of_leftHalfLine`: if `w ≥ 0` on `y ≤ ȳ`, `w(t, ȳ) > 0` for all `t`, and
  `w_t − d w_yy − c w_y + K w ≥ 0` on `y ≤ ȳ`, then `w > 0` on `y ≤ ȳ`.
* `coop_halfline_pos`: for a cooperative system as in `coop_halfline_nonneg`, with `B` bounded on
  `y ≤ ȳ` and `Z(t, ȳ) ≫ 0` for all `t`, `Z ≫ 0` on `ℝ × (−∞, ȳ]`.

*Proof of `pos_of_leftHalfLine`.* The Gaussian barrier of `StrongMaxPrinScalar` is centred at the
boundary point `(t₀ − 1, ȳ)` and compared with `w` on the left half-line by `comparison_leftHalf`;
on the boundary the barrier is at most `ε`, below `min_{[t₀−1, t₀]} w(·, ȳ)`.
-/

public section

namespace ReactionDiffusionLib.MaxPrin

open Set Real Filter Topology Comparison

theorem pos_of_leftHalfLine {d c K yb t₀ y₀ : ℝ} {w wt wy wyy : ℝ × ℝ → ℝ} (hd : 0 < d) (hK : 0 ≤ K)
    (hw : HasC21 w wt wy wyy univ) (hnn : ∀ t y, y ≤ yb → 0 ≤ w (t, y))
    (hbd : ∀ t, 0 < w (t, yb))
    (hsup : ∀ t y, y ≤ yb → 0 ≤ wt (t, y) - d * wyy (t, y) - c * wy (t, y) + K * w (t, y))
    (hy₀ : y₀ ≤ yb) : 0 < w (t₀, y₀) := by
  rcases hy₀.lt_or_eq with hy₀ | rfl
  swap
  · exact hbd t₀
  set t₁ := t₀ - 1
  have ht : t₁ < t₀ := by simp only [t₁]; linarith
  set sd := Real.sqrt d
  have hsd0 : 0 < sd := Real.sqrt_pos.2 hd
  have hsd2 : sd * sd = d := Real.mul_self_sqrt hd.le
  set W : ℝ × ℝ → ℝ := fun p => w (p.1, sd * p.2)
  have hW := hasC21_rescale sd hw
  have hWc : Continuous W := continuousOn_univ.1 (hW.continuousOn isOpen_univ)
  set β := c / sd
  set xb := yb / sd
  set x₀ := y₀ / sd
  have hxb : sd * xb = yb := by simp only [xb]; field_simp
  have hx₀ : sd * x₀ = y₀ := by simp only [x₀]; field_simp
  have hx₀b : x₀ < xb := by simp only [x₀, xb]; exact div_lt_div_of_pos_right hy₀ hsd0
  have hmem : ∀ x, x ≤ xb → sd * x ≤ yb := fun x hx => by
    rw [← hxb]; exact mul_le_mul_of_nonneg_left hx hsd0.le
  -- boundary minimum on `[t₁, t₀]`
  obtain ⟨tm, htm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 ht.le)
    (hWc.comp (by fun_prop : Continuous fun s : ℝ => (s, xb))).continuousOn
  have hmb : 0 < W (tm, xb) := by simp only [W, hxb]; exact hbd tm
  set m := W (t₁, xb)
  have hm : 0 < m := by simp only [m, W, hxb]; exact hbd t₁
  have hcont : ContinuousAt (fun x => W (t₁, x)) xb :=
    (hWc.comp (by fun_prop : Continuous fun x : ℝ => (t₁, x))).continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hcont (m / 2) (by positivity)
  set r := δ / 2 with hrdef
  have hr : 0 < r := by positivity
  have hnear : ∀ x, |x - xb| ≤ r → m / 2 ≤ W (t₁, x) := by
    intro x hx
    have h1 : dist x xb < δ := by rw [Real.dist_eq]; linarith [hrdef]
    have h2 := hball h1
    rw [Real.dist_eq, abs_lt] at h2
    linarith [h2.1]
  set τ₀ := t₀ - t₁
  have hτ₀ : 0 < τ₀ := by simp only [τ₀]; linarith
  set ξ₀ := x₀ - xb + β * τ₀
  set A := exp (-(ξ₀ ^ 2 / (4 * τ₀)) - log (τ₀ + 1) / 2)
  have hA : 0 < A := exp_pos _
  obtain ⟨s₀, hs₀, hs₁, hsr⟩ := exists_gaussBarrier_scale (A := A) hr
  set κ := A / 2 * exp (log s₀ / 2)
  have hκ : 0 < κ := by positivity
  have hlogκ : log κ = log (A / 2) + log s₀ / 2 := by
    simp only [κ]; rw [log_mul (by positivity) (exp_pos _).ne', log_exp]
  set ε := min (m / 2) (W (tm, xb))
  have hε : 0 < ε := lt_min (by positivity) hmb
  set u : ℝ × ℝ → ℝ := fun p => max (gaussBarrier s₀ ε κ K β t₁ xb p) 0
  set rb : ℝ → ℝ := fun _ => xb
  have hcoeff : CoeffHyp (fun _ => β) (fun _ z => -(K * z)) (openLeftHalf t₁ rb) :=
    ⟨continuousOn_const, fun _ => ⟨|β|, fun _ _ _ => le_rfl⟩, fun _ _ => ⟨|K|,
      fun _ _ z z' _ _ => by
        rw [show -(K * z) - -(K * z') = -(K * (z - z')) by ring, abs_neg, abs_mul]⟩⟩
  have hopen : IsOpen (openLeftHalf t₁ rb) :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_snd continuous_const)
  have hsubset : openLeftHalf t₁ rb ⊆ Ioi t₁ ×ˢ univ := fun p hp => ⟨hp.1, trivial⟩
  have hsub : IsGenSub (fun _ => β) (fun _ z => -(K * z)) u (openLeftHalf t₁ rb) := by
    obtain ⟨g1, g2, g3, hg, hgo⟩ :=
        gaussBarrier_isClassicalSub (s₀ := s₀) (ε := ε) (κ := κ) (K := K)
      (β := β) (t₁ := t₁) (x₁ := xb) hs₀
    obtain ⟨z1, z2, z3, hz, hzo⟩ := zero_classicalSub (β := β) (K := K) (t₁ := t₁)
    exact isGenSub_max (isGenSub_of_isClassicalSub hopen
        ⟨g1, g2, g3, Comparison.HasC21.mono hg hsubset,
        fun p hp => hgo p (hsubset hp)⟩)
      (isGenSub_of_isClassicalSub hopen ⟨z1, z2, z3, Comparison.HasC21.mono hz hsubset,
        fun p hp => hzo p (hsubset hp)⟩)
  have hsuper : IsGenSuper (fun _ => β) (fun _ z => -(K * z)) W (openLeftHalf t₁ rb) := by
    refine isGenSuper_of_isClassicalSuper hopen ⟨_, _, _, Comparison.HasC21.mono hW (subset_univ _),
      fun p hp => ?_⟩
    have h := hsup p.1 (sd * p.2) (hmem p.2 hp.2.le)
    unfold parabolicOp
    have e : wt (p.1, sd * p.2) - sd * (sd * wyy (p.1, sd * p.2)) -
        β * (sd * wy (p.1, sd * p.2)) - -(K * W p) =
        wt (p.1, sd * p.2) - d * wyy (p.1, sd * p.2) - c * wy (p.1, sd * p.2) +
          K * w (p.1, sd * p.2) := by
      simp only [β, W]; rw [← hsd2]; field_simp; ring
    rw [e]; exact h
  have hcl : ∀ p ∈ closedLeftHalf t₁ rb ∩ {p | p.1 ≤ t₀}, t₁ ≤ p.1 ∧ p.2 ≤ xb :=
    fun p hp => ⟨hp.1.1, hp.1.2⟩
  have hu : ContinuousOn u (closedLeftHalf t₁ rb ∩ {p | p.1 ≤ t₀}) := by
    intro p hp
    have hS := pos_of_mem (t₁ := t₁) hs₀ ⟨(hcl p hp).1, trivial⟩
    have h : ContinuousAt u p :=
        Filter.Tendsto.max (continuousAt_gaussBarrier hS) continuousAt_const
    exact h.continuousWithinAt
  have hubdd : BddAbove (u '' (closedLeftHalf t₁ rb ∩ {p | p.1 ≤ t₀})) := by
    refine ⟨ε, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact max_le (gaussBarrier_le hs₀ hε.le hK hκ.le (hcl p hp).1) hε.le
  have hvbdd : BddBelow (W '' (closedLeftHalf t₁ rb ∩ {p | p.1 ≤ t₀})) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact hnn _ _ (hmem _ (hcl p hp).2)
  have hinit : ∀ x : ℝ, x ≤ rb t₁ → u (t₁, x) ≤ W (t₁, x) := by
    intro x hx
    have hW0 : 0 ≤ W (t₁, x) := hnn _ _ (hmem x hx)
    rcases le_or_gt |x - xb| r with h | h
    · exact max_le ((gaussBarrier_le hs₀ hε.le hK hκ.le le_rfl).trans
        ((min_le_left _ _).trans (hnear x h))) hW0
    · have hsq : r ^ 2 < (x - xb) ^ 2 := by
        have := sq_lt_sq' (by linarith [abs_nonneg (x - xb)]) h
        simpa [sq_abs] using this
      have hle : -(4 * s₀ * log κ) ≤ (x - xb) ^ 2 := by rw [hlogκ]; nlinarith
      exact max_le ((gaussBarrier_init_nonpos (K := K) (β := β) (t₁ := t₁) hs₀ hε.le hκ hle).trans
        hW0) hW0
  have hright : ∀ t ∈ Icc t₁ t₀, u (t, rb t) ≤ W (t, rb t) := by
    intro t ht'
    have h1 : W (tm, xb) ≤ W (t, xb) := hmin ht'
    exact max_le ((gaussBarrier_le hs₀ hε.le hK hκ.le ht'.1).trans ((min_le_right _ _).trans h1))
      (hmb.le.trans h1)
  have hcmp := comparison_leftHalf (r₂ := rb) continuousOn_const hcoeff hu
    ((hWc.continuousOn)) hubdd hvbdd hsub hsuper hinit hright (t₀, x₀)
    ⟨ht.le, hx₀b.le⟩ le_rfl
  have hφ : log A + log s₀ / 2 ≤ gaussExponent s₀ β t₁ xb (t₀, x₀) := by
    have h1 : ξ₀ ^ 2 / (4 * (τ₀ + s₀)) ≤ ξ₀ ^ 2 / (4 * τ₀) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    have h2 : log (τ₀ + s₀) ≤ log (τ₀ + 1) := log_le_log (by positivity) (by linarith)
    have hA' : log A = -(ξ₀ ^ 2 / (4 * τ₀)) - log (τ₀ + 1) / 2 := log_exp _
    unfold gaussExponent
    simp only
    rw [hA']
    linarith
  have hE : 2 * κ ≤ exp (gaussExponent s₀ β t₁ xb (t₀, x₀)) := by
    calc 2 * κ = exp (log A + log s₀ / 2) := by
          simp only [κ]; rw [exp_add, exp_log hA]; ring
      _ ≤ _ := exp_le_exp.2 hφ
  have hgb : 0 < gaussBarrier s₀ ε κ K β t₁ xb (t₀, x₀) := by
    unfold gaussBarrier
    exact mul_pos (mul_pos hε (exp_pos _)) (by linarith)
  have : W (t₀, x₀) = w (t₀, y₀) := by simp only [W, hx₀]
  rw [← this]
  exact lt_of_lt_of_le (lt_of_lt_of_le hgb (le_max_left _ _)) hcmp

/-- **Strict positivity for cooperative systems on a left half-line.** -/
theorem coop_halfline_pos {ι : Type*} [Fintype ι] {c μ yb Bm : ℝ} {d a : ι → ℝ}
    {Z : ℝ × ℝ → ι → ℝ} {Zt Zy Zyy : ι → ℝ × ℝ → ℝ} {B : ℝ × ℝ → ι → ι → ℝ}
    (hd : ∀ k, 0 < d k) (hZ : ∀ k, HasC21 (fun p => Z p k) (Zt k) (Zy k) (Zyy k) univ)
    (hM : ∀ p, IsMetzler (B p)) (hμ : 0 < μ) (ha : ∀ k, 0 < a k)
    (hBb : ∀ t y, y ≤ yb → ∀ k j, |B (t, y) k j| ≤ Bm)
    (hBa : ∀ t y, y ≤ yb → ∀ k, ∑ j, B (t, y) k j * a j ≤ -(μ * a k))
    (hsup : ∀ t y, y ≤ yb → ∀ k,
      0 ≤ Zt k (t, y) - d k * Zyy k (t, y) - c * Zy k (t, y) - ∑ j, B (t, y) k j * Z (t, y) j)
    (hbdd : ∃ Mz, ∀ t y, y ≤ yb → ∀ k, |Z (t, y) k| ≤ Mz)
    (hbd : ∀ t k, 0 < Z (t, yb) k)
    (hlim : ∀ ε > (0 : ℝ), ∃ Y, ∀ t y, y ≤ Y → ∀ k, -ε ≤ Z (t, y) k) :
    ∀ t y, y ≤ yb → ∀ k, 0 < Z (t, y) k := by
  classical
  have hnn := coop_halfline_nonneg (fun k => (hd k).le) hZ hM hμ ha hBa hsup hbdd
    (fun t k => (hbd t k).le) hlim
  intro t y hy k
  have hBm : 0 ≤ Bm := (abs_nonneg _).trans (hBb t y hy k k)
  refine pos_of_leftHalfLine (d := d k) (c := c) (K := Bm) (hd k) hBm (hZ k)
      (fun t y hy => hnn t y hy k)
    (fun t => hbd t k) (fun t y hy => ?_) hy
  have h1 := hsup t y hy k
  have hsplit : B (t, y) k k * Z (t, y) k ≤ ∑ j, B (t, y) k j * Z (t, y) j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have : 0 ≤ ∑ j ∈ Finset.univ.erase k, B (t, y) k j * Z (t, y) j :=
      Finset.sum_nonneg fun j hj =>
        mul_nonneg (hM _ k j (Finset.ne_of_mem_erase hj).symm) (hnn t y hy j)
    linarith
  have h2 : -Bm ≤ B (t, y) k k := (abs_le.1 (hBb t y hy k k)).1
  have h3 := hnn t y hy k
  nlinarith

end ReactionDiffusionLib.MaxPrin
