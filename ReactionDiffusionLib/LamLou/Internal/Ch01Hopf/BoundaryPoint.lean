/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Hopf.Growth
public import ReactionDiffusionLib.LamLou.Internal.Ch01Hopf.HopfBarrier
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSubsolution
import Mathlib.Analysis.Calculus.Deriv.Slope
import TauCeti.Analysis.InnerProductSpace.SquaredDistance

/-!
# The boundary point lemma for generalized subsolutions

Lam–Lou, Theorem 1.1.7 (after G. M. Lieberman, *Second Order Parabolic Differential Equations*,
1996, Lemma 2.8), with bounded coefficients on the lower paraboloid
`P = {|x − y|² + (s − t) < R², t < s}`.

The proof: with `z = u − u(X₁)`,
1. `z < 0` also at the top points `(x, s)`, `|x − y| < R`, of `P̄` (growth lemma on a small
   cylinder below `(x, s)`);
2. on the smaller paraboloid `P' = P_{R/2}((y + x₁)/2, s)`, whose closure below `t = s` lies in
   `P`, the function `z + η v` (Gaussian barrier `v` of `HopfBarrier`, `η > 0` from step 1 on
   the inner cylinder `|x − y'| = R/4`) is `≤ 0` on `P' ∩ {|x − y'| > R/4}`;
3. the derivative of `v` along `−β` at `X₁` is positive.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Hopf.mem_closure_paraboloid`
* `ReactionDiffusionLib.LamLou.Internal.Ch01Hopf.boundary_point_lemma`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Hopf

open Filter Set Topology Metric ReactionDiffusionLib.LamLou
open ReactionDiffusionLib.LamLou.Internal.Ch01Gen
open scoped RealInnerProductSpace

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- Points of the closed paraboloid `{|x − y|² + (s − t) ≤ R², t ≤ s}` lie in the closure of the
open paraboloid `{|x − y|² + (s − t) < R², t < s}`. -/
theorem mem_closure_paraboloid {R : ℝ} (hR : 0 < R) {y : E} {s : ℝ} {X : E × ℝ}
    (hX : ‖X.1 - y‖ ^ 2 + (s - X.2) ≤ R ^ 2) (hXs : X.2 ≤ s) :
    X ∈ closure {X : E × ℝ | ‖X.1 - y‖ ^ 2 + (s - X.2) < R ^ 2 ∧ X.2 < s} := by
  set f : ℝ → E × ℝ := fun l => ((1 - l) • X.1 + l • y, (1 - l) * X.2 + l * (s - R ^ 2 / 2))
  have hf : Continuous f := by
    refine Continuous.prodMk ?_ ?_
    · exact ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    · exact ((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)
  have hf0 : f 0 = X := by simp [f]
  refine mem_closure_of_tendsto (f := f) (b := 𝓝[>] (0 : ℝ)) ?_ ?_
  · rw [← hf0]; exact (hf.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with l hl
    have h1 : f l = ((1 - l) • X.1 + l • y, (1 - l) * X.2 + l * (s - R ^ 2 / 2)) := rfl
    rw [h1]
    have hxy : (1 - l) • X.1 + l • y - y = (1 - l) • (X.1 - y) := by module
    change ‖(1 - l) • X.1 + l • y - y‖ ^ 2 + (s - ((1 - l) * X.2 + l * (s - R ^ 2 / 2))) < R ^ 2 ∧
      (1 - l) * X.2 + l * (s - R ^ 2 / 2) < s
    rw [hxy, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have hl0 := hl.1
    have hl1 := hl.2
    have hA := sq_nonneg ‖X.1 - y‖
    have hl' : (1 - l) ^ 2 ≤ 1 - l := by nlinarith
    have k1 := mul_le_mul_of_nonneg_right hl' hA
    have k2 := mul_le_mul_of_nonneg_left hX (by linarith : (0 : ℝ) ≤ 1 - l)
    have k3 : 0 < l * R ^ 2 := by positivity
    have k4 : 0 ≤ (1 - l) * (s - X.2) := mul_nonneg (by linarith) (by linarith)
    constructor
    · linear_combination k1 + k2 + (1 / 2 : ℝ) * k3
    · linear_combination k4 + (1 / 2 : ℝ) * k3

variable {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b : E × ℝ → E} {c : E × ℝ → ℝ}

/-- `k − u` is a generalized supersolution of `w_t + L w ≥ 0` on `S ⊆ P` when `u` is a generalized
subsolution of `u_t + L u ≤ 0` on `P` and `c k ≤ 0` on `P`. -/
theorem const_sub_isParabolicGenSupersolution {S P : Set (E × ℝ)} {u : E × ℝ → ℝ} {k : ℝ}
    (hu : IsParabolicGenSubsolution P a b c (fun _ _ _ => 0) u) (hcu : ∀ X ∈ P, c X * k ≤ 0)
    (hS : S ⊆ P) : IsParabolicGenSupersolution S a b c (fun _ _ _ => 0) (fun X => k - u X) := by
  intro X hX
  obtain ⟨V, hXV, θ, hθ, hle, heq, hop⟩ := hu X (hS hX)
  have hθ' : IsC21On V (fun Y => -θ Y) := IsC21On.neg hθ
  refine ⟨V, hXV, fun Y => -θ Y + k, ?_, ?_, ?_, ?_⟩
  · exact IsC21On.add hθ' (isC21On_comp_snd (IsC21On.isOpen hθ) contDiff_const)
  · intro Y hY
    have := hle Y ⟨hY.1, hS hY.2⟩
    change k - u Y ≤ -θ Y + k
    linarith
  · change -θ X + k = k - u X
    rw [heq]; ring
  · change 0 ≤ parabolicOp a b c (fun Y => -θ Y + k) X
    have hop' : parabolicOp a b c θ X ≤ 0 := hop
    rw [parabolicOp_add_const hθ' hXV, parabolicOp_neg]
    have := hcu X (hS hX)
    linarith

/-- **Step A of the boundary point lemma**: a generalized subsolution below `k` in `P` (with
`c k ≤ 0`) stays below `k` at the top points `(x, s)`, `|x − y| < R`, of `P̄` (growth lemma). -/
theorem lt_at_top_of_paraboloid {R : ℝ} (hR : 0 < R) {y : E} {s : ℝ} {lam Λ Λ₁ Λ₂ : ℝ}
    (hlam : 0 < lam) (hΛ₂ : 0 ≤ Λ₂)
    (hell : ∀ X ∈ {X : E × ℝ | ‖X.1 - y‖ ^ 2 + (s - X.2) < R ^ 2 ∧ X.2 < s},
      ∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a X i j * ξ i * ξ j)
    (htr : ∀ X ∈ {X : E × ℝ | ‖X.1 - y‖ ^ 2 + (s - X.2) < R ^ 2 ∧ X.2 < s}, ∑ i, a X i i ≤ Λ)
    (hb : ∀ X ∈ {X : E × ℝ | ‖X.1 - y‖ ^ 2 + (s - X.2) < R ^ 2 ∧ X.2 < s}, ‖b X‖ ≤ Λ₁)
    (hc : ∀ X ∈ {X : E × ℝ | ‖X.1 - y‖ ^ 2 + (s - X.2) < R ^ 2 ∧ X.2 < s}, |c X| ≤ Λ₂)
    {u : E × ℝ → ℝ} {k : ℝ}
    (hu_cont : ContinuousOn u
      (closure {X : E × ℝ | ‖X.1 - y‖ ^ 2 + (s - X.2) < R ^ 2 ∧ X.2 < s}))
    (hu : IsParabolicGenSubsolution {X : E × ℝ | ‖X.1 - y‖ ^ 2 + (s - X.2) < R ^ 2 ∧ X.2 < s}
      a b c (fun _ _ _ => 0) u)
    (hmax : ∀ X ∈ {X : E × ℝ | ‖X.1 - y‖ ^ 2 + (s - X.2) < R ^ 2 ∧ X.2 < s}, u X < k)
    (hcu : ∀ X ∈ {X : E × ℝ | ‖X.1 - y‖ ^ 2 + (s - X.2) < R ^ 2 ∧ X.2 < s}, c X * k ≤ 0)
    (x : E) (hx : ‖x - y‖ < R) : u (x, s) < k := by
  set P := {X : E × ℝ | ‖X.1 - y‖ ^ 2 + (s - X.2) < R ^ 2 ∧ X.2 < s} with hP
  set d := ‖x - y‖ with hd
  set r := (R - d) / 2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  have hd0 : 0 ≤ d := norm_nonneg _
  have hgeom : (d + r) ^ 2 + r ^ 2 < R ^ 2 := by rw [hr]; nlinarith
  have hcyl : ∀ X : E × ℝ, ‖X.1 - x‖ ≤ r → s - 1 * r ^ 2 ≤ X.2 → X.2 ≤ s →
      ‖X.1 - y‖ ^ 2 + (s - X.2) < R ^ 2 := by
    intro X h1 h2 h3
    have h4 : ‖X.1 - y‖ ≤ d + r := by
      calc ‖X.1 - y‖ = ‖(X.1 - x) + (x - y)‖ := by congr 1; abel
        _ ≤ ‖X.1 - x‖ + ‖x - y‖ := norm_add_le _ _
        _ ≤ d + r := by rw [hd]; linarith
    have h5 : ‖X.1 - y‖ ^ 2 ≤ (d + r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h4 2
    linarith
  set Qr := {X : E × ℝ | ‖X.1 - x‖ < r ∧ s - 1 * r ^ 2 < X.2 ∧ X.2 < s} with hQr
  have hQrP : Qr ⊆ P := fun X hX => ⟨hcyl X hX.1.le hX.2.1.le hX.2.2.le, hX.2.2⟩
  obtain ⟨k', hk⟩ := growth_lemma (a := a) (b := b) (c := c) (x₀ := x) (t₀ := s) (R := r)
    (α := 1) (lam := lam) (Λ := Λ) (Λ₁ := Λ₁) (Λ₂ := Λ₂) hr0 one_pos hlam hΛ₂
    (fun X hX => hell X (hQrP hX)) (fun X hX => htr X (hQrP hX))
    (fun X hX => hb X (hQrP hX)) (fun X hX => hc X (hQrP hX))
  set B := closedBall x (r / 2) ×ˢ ({s - 1 * r ^ 2} : Set ℝ) with hB
  have hr2 : 0 < 1 * r ^ 2 := by positivity
  have hBP : B ⊆ P := by
    intro X hX
    have h1 : ‖X.1 - x‖ ≤ r / 2 := by
      have := hX.1; rwa [mem_closedBall, dist_eq_norm] at this
    have h2 : X.2 = s - 1 * r ^ 2 := hX.2
    exact ⟨hcyl X (by linarith) h2.ge (by rw [h2]; linarith), by rw [h2]; linarith⟩
  have hBc : IsCompact B := (isCompact_closedBall _ _).prod isCompact_singleton
  have hBne : B.Nonempty :=
    ⟨(x, s - 1 * r ^ 2), mem_closedBall_self (by positivity), mem_singleton _⟩
  have hWc : ContinuousOn (fun X => k - u X) B :=
    continuousOn_const.sub (hu_cont.mono (hBP.trans subset_closure))
  obtain ⟨X₂, hX₂B, hX₂⟩ := hBc.exists_isMinOn hBne hWc
  set h₀ := k - u X₂ with hh₀
  have hh₀pos : 0 < h₀ := by rw [hh₀]; linarith [hmax X₂ (hBP hX₂B)]
  have hconc := hk (fun X => k - u X)
    (continuousOn_const.sub (hu_cont.mono fun X hX => mem_closure_paraboloid hR
      (hcyl X hX.1 hX.2.1 hX.2.2).le hX.2.2))
    (fun X hX => by have := hmax X (hQrP hX); change 0 ≤ k - u X; linarith)
    (const_sub_isParabolicGenSupersolution hu hcu hQrP) h₀ (1 / 2) hh₀pos (by norm_num) le_rfl
    (fun x' hx' => by
      have hmem : (x', s - 1 * r ^ 2) ∈ B := by
        refine ⟨?_, rfl⟩
        rw [mem_closedBall, dist_eq_norm]; linarith
      exact hX₂ hmem)
    x (by rw [sub_self, norm_zero]; positivity)
  have : 0 < (1 / 2 : ℝ) ^ (2 * k' + 2) * h₀ / 2 := by positivity
  have hconc' : (1 / 2 : ℝ) ^ (2 * k' + 2) * h₀ / 2 ≤ k - u (x, s) := hconc
  linarith

/-- Geometry of the smaller paraboloid: if `|y' − y| = R/2`, then
`{|x − y'|² + s − t ≤ (R/2)², t ≤ s}` lies in `P̄_R(y, s)`, and in `P_R(y, s)` below `t = s`. -/
theorem paraboloid_half_subset {R : ℝ} (hR : 0 < R) {y y' : E} {s : ℝ}
    (hyy' : ‖y' - y‖ = R / 2) (X : E × ℝ) (h1 : ‖X.1 - y'‖ ^ 2 + (s - X.2) ≤ (R / 2) ^ 2)
    (h2 : X.2 ≤ s) :
    ‖X.1 - y‖ ^ 2 + (s - X.2) ≤ R ^ 2 ∧ (X.2 < s → ‖X.1 - y‖ ^ 2 + (s - X.2) < R ^ 2) := by
  set A := ‖X.1 - y'‖ with hA
  have hA0 : 0 ≤ A := norm_nonneg _
  have h3 : ‖X.1 - y‖ ≤ A + R / 2 := by
    calc ‖X.1 - y‖ = ‖(X.1 - y') + (y' - y)‖ := by congr 1; abel
      _ ≤ ‖X.1 - y'‖ + ‖y' - y‖ := norm_add_le _ _
      _ = A + R / 2 := by rw [hyy']
  have h4 : ‖X.1 - y‖ ^ 2 ≤ (A + R / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  have hAR : A ≤ R / 2 := by
    have : A ^ 2 ≤ (R / 2) ^ 2 := by linarith
    exact (pow_le_pow_iff_left₀ hA0 (by positivity) two_ne_zero).1 this
  have h5 : A * R ≤ R / 2 * R := mul_le_mul_of_nonneg_right hAR hR.le
  refine ⟨by nlinarith, fun hlt => ?_⟩
  have hAR' : A < R / 2 := by
    have : A ^ 2 < (R / 2) ^ 2 := by linarith
    exact (pow_lt_pow_iff_left₀ hA0 (by positivity) two_ne_zero).1 this
  have h6 : A * R < R / 2 * R := mul_lt_mul_of_pos_right hAR' hR
  nlinarith

/-- **Step D of the boundary point lemma**: comparison of `u − k` with `−η v` on
`{|x − y'|² + s − t ≤ (R/2)², |x − y'| ≥ R/4, t ≤ s₁}` for every `s₁ < s`. -/
theorem le_of_hopfBarrier_comparison {R : ℝ} (hR : 0 < R) {y y' : E} {s : ℝ}
    {lam Λ Λ₁ Λ₂ η α k : ℝ} (hlam : 0 < lam) (hΛ₁ : 0 ≤ Λ₁) (hΛ₂ : 0 ≤ Λ₂) (hη : 0 < η)
    (hα1 : 1 ≤ α) (hαbig : 1 + 2 * |Λ| + 2 * (R / 2) * Λ₁ + Λ₂ ≤ α * lam * (R / 4) ^ 2)
    (hyy' : ‖y' - y‖ = R / 2)
    (hell : ∀ X ∈ {X : E × ℝ | ‖X.1 - y‖ ^ 2 + (s - X.2) < R ^ 2 ∧ X.2 < s},
      ∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a X i j * ξ i * ξ j)
    (htr : ∀ X ∈ {X : E × ℝ | ‖X.1 - y‖ ^ 2 + (s - X.2) < R ^ 2 ∧ X.2 < s}, ∑ i, a X i i ≤ Λ)
    (hb : ∀ X ∈ {X : E × ℝ | ‖X.1 - y‖ ^ 2 + (s - X.2) < R ^ 2 ∧ X.2 < s}, ‖b X‖ ≤ Λ₁)
    (hc : ∀ X ∈ {X : E × ℝ | ‖X.1 - y‖ ^ 2 + (s - X.2) < R ^ 2 ∧ X.2 < s}, |c X| ≤ Λ₂)
    {u : E × ℝ → ℝ}
    (hu_cont : ContinuousOn u
      (closure {X : E × ℝ | ‖X.1 - y‖ ^ 2 + (s - X.2) < R ^ 2 ∧ X.2 < s}))
    (hu : IsParabolicGenSubsolution {X : E × ℝ | ‖X.1 - y‖ ^ 2 + (s - X.2) < R ^ 2 ∧ X.2 < s}
      a b c (fun _ _ _ => 0) u)
    (hle : ∀ X ∈ {X : E × ℝ | ‖X.1 - y‖ ^ 2 + (s - X.2) < R ^ 2 ∧ X.2 < s}, u X ≤ k)
    (hcu : ∀ X ∈ {X : E × ℝ | ‖X.1 - y‖ ^ 2 + (s - X.2) < R ^ 2 ∧ X.2 < s}, c X * k ≤ 0)
    (hηK : ∀ X : E × ℝ, ‖X.1 - y'‖ = R / 4 → ‖X.1 - y'‖ ^ 2 + (s - X.2) ≤ (R / 2) ^ 2 →
      X.2 < s → u X - k ≤ -η)
    (s₁ : ℝ) (hs₁ : s₁ < s) :
    ∀ X : E × ℝ, ‖X.1 - y'‖ ^ 2 + (s - X.2) ≤ (R / 2) ^ 2 → R / 4 ≤ ‖X.1 - y'‖ → X.2 ≤ s₁ →
      u X - k + η * hopfBarrier y' s α (R / 2) X ≤ 0 := by
  set P := {X : E × ℝ | ‖X.1 - y‖ ^ 2 + (s - X.2) < R ^ 2 ∧ X.2 < s} with hP
  set v := hopfBarrier y' s α (R / 2) with hv
  have hvC : IsC21On univ v := isC21On_hopfBarrier y' s α (R / 2)
  have hvcont : Continuous v := continuousOn_univ.1 (IsC21On.contDiffOn hvC).continuousOn
  set K := {X : E × ℝ | ‖X.1 - y'‖ ^ 2 + (s - X.2) ≤ (R / 2) ^ 2 ∧ R / 4 ≤ ‖X.1 - y'‖ ∧
    X.2 ≤ s₁} with hK
  set G := {X : E × ℝ | ‖X.1 - y'‖ ^ 2 + (s - X.2) < (R / 2) ^ 2 ∧ R / 4 < ‖X.1 - y'‖}
    with hG
  have hn : Continuous fun X : E × ℝ => ‖X.1 - y'‖ := (continuous_fst.sub continuous_const).norm
  have hρc : Continuous fun X : E × ℝ => ‖X.1 - y'‖ ^ 2 + (s - X.2) :=
    (hn.pow 2).add (continuous_const.sub continuous_snd)
  have hKP : K ⊆ P := fun X hX =>
    ⟨(paraboloid_half_subset hR hyy' X hX.1 (hX.2.2.trans hs₁.le)).2
      (lt_of_le_of_lt hX.2.2 hs₁), lt_of_le_of_lt hX.2.2 hs₁⟩
  have hKc : IsCompact K := by
    have hsub : K ⊆ closedBall y' R ×ˢ Icc (s - R ^ 2) s := by
      intro X hX
      have hX1 := hX.1
      have hX3 := hX.2.2
      refine ⟨?_, ?_, hX3.trans hs₁.le⟩
      · rw [mem_closedBall, dist_eq_norm]
        have h1 : ‖X.1 - y'‖ ^ 2 ≤ (R / 2) ^ 2 := by linarith
        have := (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h1
        linarith
      · linarith [sq_nonneg R, sq_nonneg ‖X.1 - y'‖]
    refine ((isCompact_closedBall _ _).prod isCompact_Icc).of_isClosed_subset ?_ hsub
    exact (isClosed_le hρc continuous_const).inter ((isClosed_le continuous_const hn).inter
      (isClosed_le continuous_snd continuous_const))
  have key := nonpos_of_forall_not_isMaxOn_exp (G := G) (w := fun X => u X - k + η * v X)
    (Λ₂ + 1) hKc (((hu_cont.mono (hKP.trans subset_closure)).sub continuousOn_const).add
      (continuousOn_const.mul hvcont.continuousOn)) ?_ ?_
  · exact fun X h1 h2 h3 => key X ⟨h1, h2, h3⟩
  · intro X hX hXG
    have hXG' : ¬ (‖X.1 - y'‖ ^ 2 + (s - X.2) < (R / 2) ^ 2 ∧ R / 4 < ‖X.1 - y'‖) := hXG
    have hXP := hKP hX
    change u X - k + η * v X ≤ 0
    rcases not_and_or.1 hXG' with hρ | hin
    · have hρeq : ‖X.1 - y'‖ ^ 2 + (s - X.2) = (R / 2) ^ 2 := le_antisymm hX.1 (not_lt.1 hρ)
      have hv0 : v X = 0 := by rw [hv, hopfBarrier_eq, hρeq, sub_self]
      rw [hv0, mul_zero, add_zero]
      linarith [hle X hXP]
    · have hv1 : v X ≤ 1 := by
        rw [hv, hopfBarrier_eq]
        have h0 : 0 ≤ ‖X.1 - y'‖ ^ 2 + (s - X.2) := by
          have := hX.2.2; linarith [sq_nonneg ‖X.1 - y'‖]
        have h1 : Real.exp (-α * (‖X.1 - y'‖ ^ 2 + (s - X.2))) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have := mul_nonneg (by linarith : (0 : ℝ) ≤ α) h0
          linarith
        linarith [Real.exp_pos (-α * (R / 2) ^ 2)]
      have h1 := hηK X (le_antisymm (not_lt.1 hin) hX.2.1) hX.1 hXP.2
      have h2 : η * v X ≤ η := mul_le_of_le_one_right hη.le hv1
      linarith
  · intro X hXK hXG hwpos hmaxX
    have hXP : X ∈ P := hKP hXK
    obtain ⟨V, hXV, θ, hθ, hleθ, heq, hop⟩ := hu X hXP
    have hθk : IsC21On V (fun Y => θ Y + -k) :=
      IsC21On.add hθ (isC21On_comp_snd (IsC21On.isOpen hθ) contDiff_const)
    have hvV : IsC21On V v := IsC21On.mono hvC (IsC21On.isOpen hθ) (subset_univ _)
    have hηv : IsC21On V (fun Y => η * v Y) := IsC21On.const_mul hvV η
    have hφ : IsC21On V (fun Y => (θ Y + -k) + η * v Y) := IsC21On.add hθk hηv
    have hGo : IsOpen G := (isOpen_lt hρc continuous_const).inter (isOpen_lt continuous_const hn)
    have hRn : G ∩ {Y : E × ℝ | Y.2 ≤ s₁} ∈ 𝓝[{Y : E × ℝ | Y.2 ≤ X.2}] X := by
      rw [mem_nhdsWithin]
      exact ⟨G, hGo, hXG, fun Y hY => ⟨hY.1, hY.2.trans hXK.2.2⟩⟩
    have hGK : ∀ Y ∈ G ∩ {Y : E × ℝ | Y.2 ≤ s₁}, Y ∈ K := fun Y hY =>
      ⟨hY.1.1.le, hY.1.2.le, hY.2⟩
    have hA : ∀ ξ : E, 0 ≤ ∑ i, ∑ j, a X i j * ξ i * ξ j := fun ξ =>
      le_trans (by positivity) (hell X hXP ξ)
    have hcore := sub_mul_le_parabolicOp_of_isMaxOn_exp (a := a) (b := b) (c := c)
      (w := fun X => u X - k + η * v X) (Λ₂ + 1) hφ hXV hRn
      (fun Y hY => by
        have := hleθ Y ⟨hY.1, hKP (hGK Y hY.2)⟩
        change θ Y + -k + η * v Y ≤ u Y - k + η * v Y
        linarith)
      (by rw [heq]; ring)
      (fun Y hY => hmaxX Y (hGK Y hY)) hA
    have hX2 : ‖X.1 - y'‖ ≤ R / 2 := by
      have h0 := hXK.1
      have h3 := hXK.2.2
      have h1 : ‖X.1 - y'‖ ^ 2 ≤ (R / 2) ^ 2 := by linarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h1
    have hbar : parabolicOp a b c v X ≤ 0 :=
      parabolicOp_hopfBarrier_nonpos a b c hα1 hlam.le (by positivity) hΛ₁ hΛ₂ hαbig
        hXK.2.1 hX2 hXK.1 (hell X hXP) (htr X hXP) (hb X hXP) (hc X hXP)
    have hop' : parabolicOp a b c θ X ≤ 0 := hop
    have hopφ : parabolicOp a b c (fun Y => (θ Y + -k) + η * v Y) X ≤ 0 := by
      rw [parabolicOp_add hθk hηv hXV, parabolicOp_add_const hθ hXV, parabolicOp_const_mul]
      have h1 := hcu X hXP
      have h2 : η * parabolicOp a b c v X ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hη.le hbar
      linarith
    have hcX : c X ≤ Λ₂ := (le_abs_self _).trans (hc X hXP)
    have hφX : θ X + -k + η * v X = u X - k + η * v X := by rw [heq]; ring
    have hcore' : (Λ₂ + 1 - c X) * (θ X + -k + η * v X) ≤
        parabolicOp a b c (fun Y => (θ Y + -k) + η * v Y) X := hcore
    rw [hφX] at hcore'
    have hw : 0 < u X - k + η * v X := hwpos
    have h1 : 1 ≤ Λ₂ + 1 - c X := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hw.le
    linarith

/-- **Step F of the boundary point lemma**: along `x₁ − hβ`, `h > 0` small, the Gaussian barrier
grows at least linearly, and the points stay in `R/4 < |x − y'| < R/2`. -/
theorem eventually_hopfBarrier_ge {R : ℝ} (hR : 0 < R) {x₁ y' β : E} {s α : ℝ} (hα : 0 < α)
    (hnx : ‖x₁ - y'‖ = R / 2) (hβ' : 0 < ⟪x₁ - y', β⟫) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ), d * h ≤ hopfBarrier y' s α (R / 2) (x₁ - h • β, s) ∧
      R / 4 < ‖x₁ - h • β - y'‖ ∧ ‖x₁ - h • β - y'‖ < R / 2 := by
  set f : ℝ → ℝ := fun h => Real.exp (-α * ‖x₁ - h • β - y'‖ ^ 2) with hf
  set d := 2 * α * Real.exp (-α * (R / 2) ^ 2) * ⟪x₁ - y', β⟫ with hd
  have hdpos : 0 < d := by rw [hd]; have := Real.exp_pos (-α * (R / 2) ^ 2); positivity
  have hfd : HasDerivAt f d 0 := by
    have hl : HasDerivAt (fun h : ℝ => x₁ - h • β) (-β) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const β).const_sub x₁
    have hG := TauCeti.hasFDerivAt_exp_neg_mul_norm_sub_sq α y' (x₁ - (0 : ℝ) • β)
    have := hG.comp_hasDerivAt (0 : ℝ) hl
    convert this using 1
    · rfl
    · rw [zero_smul, sub_zero, smul_apply, innerSL_apply_apply, smul_eq_mul, hnx,
        inner_neg_right, hd]
      ring
  have hslope : ∀ᶠ h in 𝓝[>] (0 : ℝ), d / 2 ≤ (f h - f 0) / h := by
    have ht := (hasDerivAt_iff_tendsto_slope.1 hfd).mono_left
      (nhdsWithin_mono _ (fun h (hh : h ∈ Ioi (0 : ℝ)) =>
        mem_compl_singleton_iff.2 (ne_of_gt hh)))
    filter_upwards [ht.eventually (lt_mem_nhds (by linarith : d / 2 < d))] with h hh
    rw [slope_def_field, sub_zero] at hh
    exact hh.le
  have hnorm_cont : Continuous fun h : ℝ => ‖x₁ - h • β - y'‖ :=
    ((continuous_const.sub (continuous_id.smul continuous_const)).sub continuous_const).norm
  have hev1 : ∀ᶠ h in 𝓝[>] (0 : ℝ), R / 4 < ‖x₁ - h • β - y'‖ := by
    have : R / 4 < ‖x₁ - (0 : ℝ) • β - y'‖ := by rw [zero_smul, sub_zero, hnx]; linarith
    exact (hnorm_cont.continuousAt.eventually (lt_mem_nhds this)).filter_mono nhdsWithin_le_nhds
  have hβne : 0 < ‖β‖ ^ 2 := by
    have : β ≠ 0 := by rintro rfl; simp at hβ'
    positivity
  have hev2 : ∀ᶠ h in 𝓝[>] (0 : ℝ), ‖x₁ - h • β - y'‖ < R / 2 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 * ⟪x₁ - y', β⟫ / ‖β‖ ^ 2 by positivity)]
      with h hh
    have hexp : ‖x₁ - h • β - y'‖ ^ 2 =
        (R / 2) ^ 2 - 2 * h * ⟪x₁ - y', β⟫ + h ^ 2 * ‖β‖ ^ 2 := by
      rw [show x₁ - h • β - y' = (x₁ - y') - h • β by abel, norm_sub_sq_real, hnx,
        inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    have h2 : h * ‖β‖ ^ 2 < 2 * ⟪x₁ - y', β⟫ := by
      have := hh.2; rwa [lt_div_iff₀ hβne] at this
    have h3 : h * (h * ‖β‖ ^ 2) < h * (2 * ⟪x₁ - y', β⟫) := mul_lt_mul_of_pos_left h2 hh.1
    have : ‖x₁ - h • β - y'‖ ^ 2 < (R / 2) ^ 2 := by rw [hexp]; linarith
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 this
  refine ⟨d / 2, by positivity, ?_⟩
  filter_upwards [hslope, hev1, hev2, self_mem_nhdsWithin] with h hs h1 h2 hpos
  refine ⟨?_, h1, h2⟩
  have hvval : hopfBarrier y' s α (R / 2) (x₁ - h • β, s) = f h - f 0 := by
    rw [hopfBarrier_eq]
    simp only [hf, zero_smul, sub_zero, hnx, sub_self, add_zero]
  rw [hvval]
  have hpos' : (0 : ℝ) < h := hpos
  rwa [le_div_iff₀ hpos'] at hs

/-- **Boundary point lemma** (Lam–Lou, Theorem 1.1.7), internal form with explicit bounds of the
coefficients on `P`. -/
theorem boundary_point_lemma {R : ℝ} (hR : 0 < R) (y : E) (s : ℝ) {lam Λ Λ₁ Λ₂ : ℝ}
    (hlam : 0 < lam) (hΛ₁ : 0 ≤ Λ₁) (hΛ₂ : 0 ≤ Λ₂)
    (hell : ∀ X ∈ {X : E × ℝ | ‖X.1 - y‖ ^ 2 + (s - X.2) < R ^ 2 ∧ X.2 < s},
      ∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a X i j * ξ i * ξ j)
    (htr : ∀ X ∈ {X : E × ℝ | ‖X.1 - y‖ ^ 2 + (s - X.2) < R ^ 2 ∧ X.2 < s}, ∑ i, a X i i ≤ Λ)
    (hb : ∀ X ∈ {X : E × ℝ | ‖X.1 - y‖ ^ 2 + (s - X.2) < R ^ 2 ∧ X.2 < s}, ‖b X‖ ≤ Λ₁)
    (hc : ∀ X ∈ {X : E × ℝ | ‖X.1 - y‖ ^ 2 + (s - X.2) < R ^ 2 ∧ X.2 < s}, |c X| ≤ Λ₂)
    {u : E × ℝ → ℝ}
    (hu_cont : ContinuousOn u
      (closure {X : E × ℝ | ‖X.1 - y‖ ^ 2 + (s - X.2) < R ^ 2 ∧ X.2 < s}))
    (hu : IsParabolicGenSubsolution {X : E × ℝ | ‖X.1 - y‖ ^ 2 + (s - X.2) < R ^ 2 ∧ X.2 < s}
      a b c (fun _ _ _ => 0) u)
    (x₁ : E) (hx₁ : ‖x₁ - y‖ = R)
    (hmax : ∀ X ∈ {X : E × ℝ | ‖X.1 - y‖ ^ 2 + (s - X.2) < R ^ 2 ∧ X.2 < s}, u X < u (x₁, s))
    (hcu : ∀ X ∈ {X : E × ℝ | ‖X.1 - y‖ ^ 2 + (s - X.2) < R ^ 2 ∧ X.2 < s},
      c X * u (x₁, s) ≤ 0)
    (β : E) (hβ : 0 < ⟪β, x₁ - y⟫) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ h in 𝓝[>] (0 : ℝ), δ ≤ (u (x₁, s) - u (x₁ - h • β, s)) / h := by
  set P := {X : E × ℝ | ‖X.1 - y‖ ^ 2 + (s - X.2) < R ^ 2 ∧ X.2 < s} with hP
  set k₁ := u (x₁, s) with hk₁
  have htop := lt_at_top_of_paraboloid hR hlam hΛ₂ hell htr hb hc hu_cont hu hmax hcu
  set y' : E := y + (1 / 2 : ℝ) • (x₁ - y) with hy'
  have hx₁y' : x₁ - y' = (1 / 2 : ℝ) • (x₁ - y) := by rw [hy']; module
  have hnx₁y' : ‖x₁ - y'‖ = R / 2 := by
    rw [hx₁y', norm_smul, hx₁, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    ring
  have hyy' : ‖y' - y‖ = R / 2 := by
    rw [hy', add_sub_cancel_left, norm_smul, hx₁, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    ring
  -- a uniform negative bound on the inner cylinder `|x − y'| = R/4`
  set K₂ := {X : E × ℝ | ‖X.1 - y'‖ = R / 4 ∧ ‖X.1 - y'‖ ^ 2 + (s - X.2) ≤ (R / 2) ^ 2 ∧
    X.2 ≤ s} with hK₂
  have hK₂cl : K₂ ⊆ closure P := fun X hX =>
    mem_closure_paraboloid hR (paraboloid_half_subset hR hyy' X hX.2.1 hX.2.2).1 hX.2.2
  have hK₂neg : ∀ X ∈ K₂, u X < k₁ := by
    intro X hX
    rcases lt_or_eq_of_le hX.2.2 with hlt | heq
    · exact hmax X ⟨(paraboloid_half_subset hR hyy' X hX.2.1 hX.2.2).2 hlt, hlt⟩
    · have hXs : X = (X.1, s) := by rw [← heq]
      rw [hXs]
      apply htop
      calc ‖X.1 - y‖ = ‖(X.1 - y') + (y' - y)‖ := by congr 1; abel
        _ ≤ ‖X.1 - y'‖ + ‖y' - y‖ := norm_add_le _ _
        _ = R / 4 + R / 2 := by rw [hX.1, hyy']
        _ < R := by linarith
  have hK₂c : IsCompact K₂ := by
    have hsub : K₂ ⊆ closedBall y' R ×ˢ Icc (s - R ^ 2) s := by
      intro X hX
      have hX2 := hX.2.1
      refine ⟨?_, ?_, hX.2.2⟩
      · rw [mem_closedBall, dist_eq_norm, hX.1]; linarith
      · linarith [sq_nonneg R, sq_nonneg ‖X.1 - y'‖]
    refine ((isCompact_closedBall _ _).prod isCompact_Icc).of_isClosed_subset ?_ hsub
    have hn : Continuous fun X : E × ℝ => ‖X.1 - y'‖ := (continuous_fst.sub continuous_const).norm
    exact (isClosed_eq hn continuous_const).inter
      ((isClosed_le ((hn.pow 2).add (continuous_const.sub continuous_snd)) continuous_const).inter
      (isClosed_le continuous_snd continuous_const))
  obtain ⟨η, hη, hηK⟩ : ∃ η : ℝ, 0 < η ∧ ∀ X ∈ K₂, u X - k₁ ≤ -η := by
    rcases K₂.eq_empty_or_nonempty with hemp | hne
    · exact ⟨1, one_pos, fun X hX => by rw [hemp] at hX; exact absurd hX (notMem_empty X)⟩
    · obtain ⟨X₃, hX₃, hmaxX₃⟩ := hK₂c.exists_isMaxOn hne
        ((hu_cont.mono hK₂cl).sub continuousOn_const)
      refine ⟨k₁ - u X₃, by linarith [hK₂neg X₃ hX₃], fun X hX => ?_⟩
      have : u X - k₁ ≤ u X₃ - k₁ := hmaxX₃ hX
      linarith
  -- the barrier parameter
  set α := max 1 ((1 + 2 * |Λ| + 2 * (R / 2) * Λ₁ + Λ₂) / (lam * (R / 4) ^ 2)) with hαdef
  have hα1 : 1 ≤ α := le_max_left _ _
  have hαbig : 1 + 2 * |Λ| + 2 * (R / 2) * Λ₁ + Λ₂ ≤ α * lam * (R / 4) ^ 2 := by
    have hpos : 0 < lam * (R / 4) ^ 2 := by positivity
    have := le_max_right 1 ((1 + 2 * |Λ| + 2 * (R / 2) * Λ₁ + Λ₂) / (lam * (R / 4) ^ 2))
    rw [← hαdef, div_le_iff₀ hpos] at this
    linarith
  set v := hopfBarrier y' s α (R / 2) with hv
  have hvcont : Continuous v :=
    continuousOn_univ.1 (IsC21On.contDiffOn (isC21On_hopfBarrier y' s α (R / 2))).continuousOn
  have hcomp := le_of_hopfBarrier_comparison (a := a) (b := b) (c := c) hR hlam hΛ₁ hΛ₂ hη hα1
    hαbig hyy' hell htr hb hc hu_cont hu (fun X hX => (hmax X hX).le) hcu
    (fun X h1 h2 h3 => hηK X ⟨h1, h2, h3.le⟩)
  -- pass to `t = s`
  have htopw : ∀ x : E, R / 4 < ‖x - y'‖ → ‖x - y'‖ < R / 2 →
      u (x, s) - k₁ + η * v (x, s) ≤ 0 := by
    intro x h1 h2
    set gap := (R / 2) ^ 2 - ‖x - y'‖ ^ 2 with hgap
    have hgap0 : 0 < gap := by
      rw [hgap]
      have := (pow_lt_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).2 h2
      linarith
    have hρt : ∀ t ∈ Icc (s - gap) s, ‖(x, t).1 - y'‖ ^ 2 + (s - (x, t).2) ≤ (R / 2) ^ 2 :=
      fun t ht => by
        change ‖x - y'‖ ^ 2 + (s - t) ≤ (R / 2) ^ 2
        linarith [ht.1]
    have hmemcl : ∀ t ∈ Icc (s - gap) s, (x, t) ∈ closure P := fun t ht =>
      mem_closure_paraboloid hR (paraboloid_half_subset hR hyy' (x, t) (hρt t ht) ht.2).1 ht.2
    refine le_of_continuousWithinAt_lt (f := fun t => u (x, t) - k₁ + η * v (x, t))
      (g := fun _ => 0) (t₁ := s - gap) (by linarith) ?_ continuousWithinAt_const ?_
    · have hu' : ContinuousOn (fun t => u (x, t)) (Icc (s - gap) s) :=
        hu_cont.comp (continuous_const.prodMk continuous_id).continuousOn hmemcl
      refine ((hu' s ⟨by linarith, le_rfl⟩).sub continuousWithinAt_const).add ?_
      exact (continuous_const.mul (hvcont.comp (continuous_const.prodMk continuous_id)))
        |>.continuousWithinAt
    · intro t ht
      exact hcomp t ht.2 (x, t) (hρt t ⟨ht.1, ht.2.le⟩) h1.le le_rfl
  -- the derivative of the barrier along `−β`
  have hβ' : 0 < ⟪x₁ - y', β⟫ := by
    rw [hx₁y', inner_smul_left, real_inner_comm]
    have : (starRingEnd ℝ) (1 / 2 : ℝ) = 1 / 2 := conj_trivial _
    rw [this]
    positivity
  obtain ⟨d, hd, hev⟩ := eventually_hopfBarrier_ge (s := s) hR (by linarith : (0 : ℝ) < α)
    hnx₁y' hβ'
  refine ⟨η * d, by positivity, ?_⟩
  filter_upwards [hev, self_mem_nhdsWithin] with h hh hpos
  have hw := htopw (x₁ - h • β) hh.2.1 hh.2.2
  have hpos' : (0 : ℝ) < h := hpos
  rw [le_div_iff₀ hpos']
  have h3 : η * (d * h) ≤ η * v (x₁ - h • β, s) := mul_le_mul_of_nonneg_left hh.1 hη.le
  have e : η * d * h = η * (d * h) := by ring
  linarith

end ReactionDiffusionLib.LamLou.Internal.Ch01Hopf

end
