/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.GirardinLam.Internal.HatChi
public import ReactionDiffusionLib.Papers.GirardinLam.Internal.SineBump
public import ReactionDiffusionLib.Competition.IsLVClassicalSolution
import ReactionDiffusionLib.Papers.GirardinLam.Internal.LVComparison
import ReactionDiffusionLib.Papers.GirardinLam.Internal.VTools
import ReactionDiffusionLib.Papers.GirardinLam.Internal.WaveSuperPair
import ReactionDiffusionLib.Foundations.ComPrinSuperSub.WeakMaxPrinUnboundedDomain

/-!
# The sub-solution of Proposition 1.4 on a moving right half-line

L. Girardin, K.-Y. Lam, *Invasion of open space by two competitors*, Proc. London Math. Soc. 2019
(arXiv:1803.00454v5), §4.5.1. Our route differs from the paper's: the profile `χ_c` of the
interface of Lemma 4.18 is replaced by `χ̂` (`HatChi`, with a prefactor `M`), and the left
part `α_L` and the left interface (Lemma 4.17) are
replaced by the order on the boundary of the moving right half-line `{x > ℓ(t)}`, and the pair
comparison by a scalar comparison with the reaction `z(1 − z − av)`, `v` fixed (as in the
paper's treatment of case (2) in §3.1).

With `s = max(t − T, 0)`, `y = x − c̃s − P`, `ξ = x − cs − Q`, `ρ = λ(c̃ − c)`:
`u̲ = max(χ̂(ξ), Z)` for `y ≤ π/(2ω)` and `u̲ = Z` beyond, where `χ̂ = hatChi k λ` and
`Z = M e^{−ρs} e^{−c̃y/2} sin(ω clamp(y, 0, π/ω))` (`suZ`). If `λ² − cλ + (1 − a) = 0`,
`λ² < k ≤ 1 − a`, `ω² = 1 − δ + ρ − c̃²/4`, `M ≤ δ/2`, `av ≤ δ/2` in the bump region, and
`χ̂ < Z` at `y = π/(2ω)` (the interface), then `u̲` is a generalized subsolution and
`u ≥ u̲` on `{t ≥ T, x ≥ ℓ(t)}` as soon as this holds at `t = T` and on `x = ℓ(t)`.

## Main definitions

* `GirardinLam.Internal.suTau`, `suY`, `suZ`, `speedUpSub`

## Main statements

* `GirardinLam.Internal.continuous_speedUpSub`
* `GirardinLam.Internal.lvClassical_ge_speedUpSub`
-/

@[expose] public section

namespace GirardinLam.Internal

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Competition
  ReactionDiffusionLib.Comparison

/-- `s = max(t − T, 0)`. -/
noncomputable def suTau (T : ℝ) (q : ℝ × ℝ) : ℝ := max (q.1 - T) 0

/-- The bump coordinate `y = x − c̃s − P`. -/
noncomputable def suY (ct T P : ℝ) (q : ℝ × ℝ) : ℝ := q.2 - ct * suTau T q - P

/-- The clamped bump `Z = M e^{−ρs} e^{−c̃y/2} sin(ω clamp(y, 0, π/ω))`. -/
noncomputable def suZ (ct ω ρ M T P : ℝ) (q : ℝ × ℝ) : ℝ :=
  M * exp (-(ρ * suTau T q)) *
    (exp (-(ct / 2 * suY ct T P q)) * sin (ω * max 0 (min (suY ct T P q) (π / ω))))

/-- The sub-solution `u̲`. -/
noncomputable def speedUpSub (k lm c ct ω M T P Q : ℝ) (q : ℝ × ℝ) : ℝ :=
  if suY ct T P q ≤ π / (2 * ω) then
    max (hatChi k lm (q.2 - c * suTau T q - Q)) (suZ ct ω (lm * (ct - c)) M T P q)
  else suZ ct ω (lm * (ct - c)) M T P q

variable {k lm c ct ω M T P Q ρ : ℝ}

theorem continuous_suTau (T : ℝ) : Continuous (suTau T) := by
  unfold suTau; fun_prop

theorem continuous_suY (ct T P : ℝ) : Continuous (suY ct T P) := by
  unfold suY; have := continuous_suTau T; fun_prop

theorem continuous_suZ (ct ω ρ M T P : ℝ) : Continuous (suZ ct ω ρ M T P) := by
  unfold suZ; have := continuous_suTau T; have := continuous_suY ct T P; fun_prop

theorem suTau_of_le {T : ℝ} {q : ℝ × ℝ} (h : T ≤ q.1) : suTau T q = q.1 - T := by
  unfold suTau; exact max_eq_left (by linarith)

theorem suZ_nonneg (hM : 0 ≤ M) (hω : 0 < ω) (q : ℝ × ℝ) : 0 ≤ suZ ct ω ρ M T P q := by
  unfold suZ
  have h1 : 0 ≤ max 0 (min (suY ct T P q) (π / ω)) := le_max_left _ _
  have h2 : ω * max 0 (min (suY ct T P q) (π / ω)) ≤ π := by
    have : max 0 (min (suY ct T P q) (π / ω)) ≤ π / ω :=
      max_le (by positivity) (min_le_right _ _)
    rw [le_div_iff₀ hω] at this
    linarith
  have := sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hω.le h1) h2
  positivity

theorem suZ_eq_zero_of_nonpos {q : ℝ × ℝ} (h : suY ct T P q ≤ 0) : suZ ct ω ρ M T P q = 0 := by
  unfold suZ
  have : max 0 (min (suY ct T P q) (π / ω)) = 0 := max_eq_left (min_le_of_left_le h)
  simp [this]

theorem suZ_eq_zero_of_ge (hω : 0 < ω) {q : ℝ × ℝ} (h : π / ω ≤ suY ct T P q) :
    suZ ct ω ρ M T P q = 0 := by
  unfold suZ
  have : max 0 (min (suY ct T P q) (π / ω)) = π / ω := by
    rw [min_eq_right h]; exact max_eq_right (by positivity)
  rw [this, mul_div_cancel₀ _ hω.ne', sin_pi]
  simp

theorem suZ_le (hM : 0 ≤ M) (hω : 0 < ω) (hρ : 0 ≤ ρ) (hct : 0 ≤ ct) (q : ℝ × ℝ) :
    suZ ct ω ρ M T P q ≤ M := by
  by_cases hy : suY ct T P q ≤ 0
  · rw [suZ_eq_zero_of_nonpos hy]; exact hM
  push Not at hy
  unfold suZ
  have hE : exp (-(ρ * suTau T q)) ≤ 1 :=
    exp_le_one_iff.2 (by have : 0 ≤ suTau T q := le_max_right _ _; nlinarith)
  have he : exp (-(ct / 2 * suY ct T P q)) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
  have hs := sin_le_one (ω * max 0 (min (suY ct T P q) (π / ω)))
  have hs0 : 0 ≤ sin (ω * max 0 (min (suY ct T P q) (π / ω))) := by
    have h1 : 0 ≤ max 0 (min (suY ct T P q) (π / ω)) := le_max_left _ _
    have h2 : ω * max 0 (min (suY ct T P q) (π / ω)) ≤ π := by
      have : max 0 (min (suY ct T P q) (π / ω)) ≤ π / ω :=
        max_le (by positivity) (min_le_right _ _)
      rw [le_div_iff₀ hω] at this
      linarith
    exact sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hω.le h1) h2
  have h3 : exp (-(ct / 2 * suY ct T P q)) * sin (ω * max 0 (min (suY ct T P q) (π / ω))) ≤ 1 :=
    by nlinarith [exp_pos (-(ct / 2 * suY ct T P q))]
  have h4 : 0 ≤ exp (-(ct / 2 * suY ct T P q)) *
      sin (ω * max 0 (min (suY ct T P q) (π / ω))) := mul_nonneg (exp_pos _).le hs0
  have h5 : 0 ≤ M * exp (-(ρ * suTau T q)) := mul_nonneg hM (exp_pos _).le
  have h6 : M * exp (-(ρ * suTau T q)) ≤ M := by nlinarith
  calc M * exp (-(ρ * suTau T q)) * (exp (-(ct / 2 * suY ct T P q)) *
        sin (ω * max 0 (min (suY ct T P q) (π / ω))))
      ≤ M * exp (-(ρ * suTau T q)) * 1 := mul_le_mul_of_nonneg_left h3 h5
    _ ≤ M := by linarith

/-- On `{t ≥ T, 0 ≤ y ≤ π/ω}` the clamped bump is the smooth bump `ẑ`. -/
theorem suZ_eq_zhat {q : ℝ × ℝ} (hT : T ≤ q.1) (h0 : 0 ≤ suY ct T P q)
    (h1 : suY ct T P q ≤ π / ω) : suZ ct ω ρ M T P q = zhat ct ω ρ M T P q := by
  have hy : suY ct T P q = q.2 - ct * (q.1 - T) - P := by
    unfold suY; rw [suTau_of_le hT]
  unfold suZ zhat sineG
  rw [min_eq_left h1, max_eq_right h0, suTau_of_le hT, ← hy]

/-- `u̲ = χ̂(ξ)` where `y < 0`. -/
theorem speedUpSub_of_neg (hω : 0 < ω) (hlm : 0 < lm) (hk : lm ^ 2 < k) {q : ℝ × ℝ}
    (h : suY ct T P q < 0) :
    speedUpSub k lm c ct ω M T P Q q = hatChi k lm (q.2 - c * suTau T q - Q) := by
  unfold speedUpSub
  have h2 : suY ct T P q ≤ π / (2 * ω) := h.le.trans (by positivity)
  simp only [h2, ↓reduceIte]
  rw [suZ_eq_zero_of_nonpos h.le]
  exact max_eq_left ((hatChi_facts hlm hk).2.2.1 _).1.le

/-- `u̲ = 0` where `y ≥ π/ω`. -/
theorem speedUpSub_of_ge (hω : 0 < ω) {q : ℝ × ℝ} (h : π / ω ≤ suY ct T P q) :
    speedUpSub k lm c ct ω M T P Q q = 0 := by
  unfold speedUpSub
  have h2 : ¬ suY ct T P q ≤ π / (2 * ω) := by
    have : π / (2 * ω) < π / ω := by
      rw [div_lt_div_iff₀ (by positivity) hω]; nlinarith [pi_pos]
    linarith
  simp only [h2, ↓reduceIte]
  rw [suZ_eq_zero_of_ge hω h]

theorem speedUpSub_le_max (k lm c ct ω M T P Q : ℝ) (q : ℝ × ℝ) :
    speedUpSub k lm c ct ω M T P Q q ≤
      max (hatChi k lm (q.2 - c * suTau T q - Q)) (suZ ct ω (lm * (ct - c)) M T P q) := by
  unfold speedUpSub
  split_ifs
  · exact le_rfl
  · exact le_max_right _ _

theorem suZ_le_speedUpSub (k lm c ct ω M T P Q : ℝ) (q : ℝ × ℝ) :
    suZ ct ω (lm * (ct - c)) M T P q ≤ speedUpSub k lm c ct ω M T P Q q := by
  unfold speedUpSub
  split_ifs
  · exact le_max_right _ _
  · exact le_rfl

/-- The interface condition: `χ̂ < Z` at `y = π/(2ω)` for every `s ≥ 0`. -/
def SpeedUpInterface (k lm c ct ω M P Q : ℝ) : Prop :=
  ∀ s, 0 ≤ s → hatChi k lm ((ct - c) * s + P - Q + π / (2 * ω)) <
    M * exp (-(lm * (ct - c) * s)) * exp (-(ct / 2 * (π / (2 * ω))))

theorem suZ_at_interface (hω : 0 < ω) {q : ℝ × ℝ} (h : suY ct T P q = π / (2 * ω)) :
    suZ ct ω ρ M T P q = M * exp (-(ρ * suTau T q)) * exp (-(ct / 2 * (π / (2 * ω)))) := by
  unfold suZ
  have h1 : π / (2 * ω) ≤ π / ω := by
    rw [div_le_div_iff₀ (by positivity) hω]; nlinarith [pi_pos]
  rw [h, min_eq_left h1, max_eq_right (by positivity)]
  have : ω * (π / (2 * ω)) = π / 2 := by field_simp
  rw [this, sin_pi_div_two, mul_one]

theorem continuous_speedUpSub (hω : 0 < ω) (hint : SpeedUpInterface k lm c ct ω M P Q) :
    Continuous (speedUpSub k lm c ct ω M T P Q) := by
  have hχ : Continuous (hatChi k lm) := by
    unfold hatChi kppHalfWave
    split_ifs with h
    · exact (KPP.kpp_wave_existsUnique_half h.1 h.2).exists.choose_spec.1.1.continuous
    · exact continuous_const
  have hξ : Continuous fun q : ℝ × ℝ => q.2 - c * suTau T q - Q := by
    have := continuous_suTau T; fun_prop
  refine continuous_if_le (continuous_suY ct T P) continuous_const
    ((hχ.comp hξ).max (continuous_suZ _ _ _ _ _ _)).continuousOn
    (continuous_suZ _ _ _ _ _ _).continuousOn fun q hq => ?_
  apply max_eq_right
  rw [suZ_at_interface hω hq]
  have hs : 0 ≤ suTau T q := le_max_right _ _
  have e : q.2 - c * suTau T q - Q = (ct - c) * suTau T q + P - Q + π / (2 * ω) := by
    have := hq; unfold suY at this; linarith
  rw [e]
  have := hint _ hs
  rw [show lm * (ct - c) * suTau T q = lm * (ct - c) * suTau T q from rfl] at this
  linarith

variable {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}

/-- **Comparison with the sub-solution of Proposition 1.4** on a moving right half-line. -/
theorem lvClassical_ge_speedUpSub (hd : 0 < d) (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) {δ : ℝ} {ℓ : ℝ → ℝ} (hℓ : Continuous ℓ)
    (hT : 0 ≤ T) (hlm : 0 < lm) (hk : lm ^ 2 < k) (hk1 : k ≤ 1 - a)
    (hchar : lm ^ 2 - c * lm + (1 - a) = 0) (hcct : c ≤ ct) (hω : 0 < ω)
    (hωeq : ω ^ 2 = 1 - δ + lm * (ct - c) - ct ^ 2 / 4) (hM : 0 ≤ M) (hMδ : M ≤ δ / 2)
    (hvb : ∀ t, T ≤ t → ∀ x, ct * (t - T) + P ≤ x → a * v t x ≤ δ / 2)
    (hint : SpeedUpInterface k lm c ct ω M P Q)
    (h0 : ∀ x, ℓ T ≤ x → speedUpSub k lm c ct ω M T P Q (T, x) ≤ u T x)
    (hbd : ∀ t, T ≤ t → speedUpSub k lm c ct ω M T P Q (t, ℓ t) ≤ u t (ℓ t)) :
    ∀ t, T ≤ t → ∀ x, ℓ t ≤ x → speedUpSub k lm c ct ω M T P Q (t, x) ≤ u t x := by
  have hmem := lvClassical_mem_Icc hd hr ha hb hu₀I hv₀I hsol
  obtain ⟨hC2, hode, hrng, -, -, hric, -⟩ := hatChi_facts hlm hk
  obtain ⟨hχ1, hχ2⟩ := ODE.hasDerivAt_of_contDiff_two hC2
  have hχd : Continuous (deriv (hatChi k lm)) := hC2.continuous_deriv (by norm_num)
  have hχdd : Continuous (deriv (deriv (hatChi k lm))) := by
    have : ContDiff ℝ 1 (deriv (hatChi k lm)) := hC2.deriv'
    exact this.continuous_deriv le_rfl
  have hc0 : 0 < c := by
    have : c * lm = lm ^ 2 + (1 - a) := by linarith
    have h1 : 0 < lm ^ 2 + (1 - a) := by nlinarith
    by_contra hcon; push Not at hcon; nlinarith
  have hct0 : 0 ≤ ct := by linarith
  have hρ : 0 ≤ lm * (ct - c) := mul_nonneg hlm.le (by linarith)
  have hc' : hatSpeed k lm ≤ c := by
    unfold hatSpeed
    have : c = lm + (1 - a) / lm := by field_simp; linarith
    rw [this]
    have : k / lm ≤ (1 - a) / lm := div_le_div_of_nonneg_right hk1 hlm.le
    linarith
  have hc'lm : hatSpeed k lm * lm = lm ^ 2 + k := by unfold hatSpeed; field_simp
  set uS := speedUpSub k lm c ct ω M T P Q with huS
  have huSc : Continuous uS := continuous_speedUpSub hω hint
  set f : ℝ × ℝ → ℝ → ℝ := fun p z => z * (1 - z - a * v p.1 p.2) with hf
  set D := openRightHalf T ℓ with hD
  have hDo : IsOpen D := isOpen_openRightHalf hℓ.continuousOn
  have hDs : D ⊆ Ioi 0 ×ˢ univ := fun p hp => ⟨hT.trans_lt hp.1, trivial⟩
  have hχpos : ∀ ξ, 0 < hatChi k lm ξ := fun ξ => (hrng ξ).1
  have hZnn : ∀ q, 0 ≤ suZ ct ω (lm * (ct - c)) M T P q := suZ_nonneg hM hω
  have huS0 : ∀ q, 0 ≤ uS q := fun q => (hZnn q).trans (suZ_le_speedUpSub _ _ _ _ _ _ _ _ _ q)
  have huS1 : ∀ q, uS q ≤ max k M := fun q => (speedUpSub_le_max _ _ _ _ _ _ _ _ _ q).trans
    (max_le_max (hrng _).2.le (suZ_le hM hω hρ hct0 q))
  -- the subsolution property
  have hsub : IsGenSubD 1 (fun _ => 0) f uS D := by
    refine ⟨huSc.continuousOn, fun q hq => ?_⟩
    have hqT : T ≤ q.1 := hq.1.le
    have hv1 : a * v q.1 q.2 ≤ a := by
      have := (hmem q.1 (hT.trans hqT) q.2).2.2
      nlinarith
    by_cases hcase : (suY ct T P q ≤ π / (2 * ω) ∧
        suZ ct ω (lm * (ct - c)) M T P q ≤ hatChi k lm (q.2 - c * suTau T q - Q))
    · -- `χ̂`-branch
      obtain ⟨hy, hZ⟩ := hcase
      have hy' : suY ct T P q < π / (2 * ω) := by
        rcases hy.lt_or_eq with h | h
        · exact h
        · exfalso
          have h1 := suZ_at_interface (ρ := lm * (ct - c)) (M := M) hω h
          have e : q.2 - c * suTau T q - Q = (ct - c) * suTau T q + P - Q + π / (2 * ω) := by
            have := h; unfold suY at this; linarith
          rw [e, h1] at hZ
          have := hint (suTau T q) (le_max_right _ _)
          linarith
      set O := D ∩ {q | suY ct T P q < π / (2 * ω)} with hO
      have hOo : IsOpen O := hDo.inter (isOpen_lt (continuous_suY ct T P) continuous_const)
      have hξq : ∀ q' ∈ D, q'.2 - c * suTau T q' - Q = q'.2 - c * q'.1 - (Q - c * T) := by
        intro q' hq'; rw [suTau_of_le hq'.1.le]; ring
      refine ⟨O, hOo, ⟨hq, hy'⟩, inter_subset_left,
        fun q' => hatChi k lm (q'.2 - c * q'.1 - (Q - c * T)), _, _, _,
        hasC21_travel (c := c) (Y := Q - c * T) hχ1 hχ2 hχd hχdd, fun q' hq' => ?_, ?_, ?_⟩
      · beta_reduce
        rw [← hξq q' hq'.1]
        simp only [huS, speedUpSub, (show suY ct T P q' < π / (2 * ω) from hq'.2).le,
          ↓reduceIte]
        exact le_max_left _ _
      · beta_reduce
        rw [← hξq q hq]
        simp only [huS, speedUpSub, hy, ↓reduceIte]
        exact (max_eq_left hZ).symm
      · simp only [parabolicOpD, hf]
        set X := hatChi k lm (q.2 - c * q.1 - (Q - c * T))
        set D1 := deriv (hatChi k lm) (q.2 - c * q.1 - (Q - c * T))
        set D2 := deriv (deriv (hatChi k lm)) (q.2 - c * q.1 - (Q - c * T))
        have e1 := hode (q.2 - c * q.1 - (Q - c * T))
        have e2 := hric (q.2 - c * q.1 - (Q - c * T))
        have hX := hχpos (q.2 - c * q.1 - (Q - c * T))
        have p1 : (c - hatSpeed k lm) * (-D1) ≤ (c - hatSpeed k lm) * (lm * X) :=
          mul_le_mul_of_nonneg_left e2 (by linarith)
        have p2 : X * (a * v q.1 q.2) ≤ X * a := mul_le_mul_of_nonneg_left hv1 hX.le
        have e3 : D1 * -c - 1 * D2 - 0 * D1 - X * (1 - X - a * v q.1 q.2) =
            (c - hatSpeed k lm) * (-D1) + X * (k - 1) + X * (a * v q.1 q.2) := by
          linear_combination (-1 : ℝ) * e1
        rw [e3]
        have e4 : (c - hatSpeed k lm) * (lm * X) + X * (k - 1) + X * a = 0 := by
          linear_combination (-X) * hchar + (-X) * hc'lm
        linarith
    · -- bump branch or zero
      have hZpos_or : 0 < suZ ct ω (lm * (ct - c)) M T P q ∨
          (π / (2 * ω) < suY ct T P q ∧ suZ ct ω (lm * (ct - c)) M T P q = 0) := by
        rw [not_and_or] at hcase
        rcases hcase with h | h
        · push Not at h
          rcases (hZnn q).lt_or_eq with h' | h'
          · exact Or.inl h'
          · exact Or.inr ⟨h, h'.symm⟩
        · push Not at h
          exact Or.inl ((hχpos _).trans h)
      rcases hZpos_or with hZ | ⟨hy, hZ⟩
      · -- bump branch
        have hy0 : 0 < suY ct T P q := by
          by_contra hcon; push Not at hcon
          rw [suZ_eq_zero_of_nonpos hcon] at hZ; exact lt_irrefl _ hZ
        have hy1 : suY ct T P q < π / ω := by
          by_contra hcon; push Not at hcon
          rw [suZ_eq_zero_of_ge hω hcon] at hZ; exact lt_irrefl _ hZ
        set O := D ∩ {q | 0 < suY ct T P q ∧ suY ct T P q < π / ω} with hO
        have hOo : IsOpen O := hDo.inter ((isOpen_lt continuous_const (continuous_suY ct T P)).inter
          (isOpen_lt (continuous_suY ct T P) continuous_const))
        have hZz : ∀ q' ∈ O, suZ ct ω (lm * (ct - c)) M T P q' =
            zhat ct ω (lm * (ct - c)) M T P q' :=
          fun q' hq' => suZ_eq_zhat hq'.1.1.le hq'.2.1.le hq'.2.2.le
        refine ⟨O, hOo, ⟨hq, hy0, hy1⟩, inter_subset_left, zhat ct ω (lm * (ct - c)) M T P,
          _, _, _, hasC21_zhat ct ω (lm * (ct - c)) M T P O, fun q' hq' => ?_, ?_, ?_⟩
        · rw [← hZz q' hq']; exact suZ_le_speedUpSub _ _ _ _ _ _ _ _ _ q'
        · rw [← hZz q ⟨hq, hy0, hy1⟩]
          simp only [huS, speedUpSub]
          split_ifs with h
          · refine (max_eq_right ?_).symm
            by_contra hcon; push Not at hcon
            exact hcase ⟨h, hcon.le⟩
          · rfl
        · simp only [parabolicOpD, hf]
          have e := zhat_eq ct ω (lm * (ct - c)) M T P q
          rw [← hZz q ⟨hq, hy0, hy1⟩]
          rw [← hZz q ⟨hq, hy0, hy1⟩] at e
          set Z := suZ ct ω (lm * (ct - c)) M T P q
          have hZM : Z ≤ M := suZ_le hM hω hρ hct0 q
          have hvq : a * v q.1 q.2 ≤ δ / 2 := by
            refine hvb q.1 hqT q.2 ?_
            have := hy0; unfold suY at this; rw [suTau_of_le hqT] at this; linarith
          have e2 : ω ^ 2 + ct ^ 2 / 4 - lm * (ct - c) = 1 - δ := by linarith
          rw [e2] at e
          have : 0 * (M * exp (-(lm * (ct - c) * (q.1 - T))) *
              sineG1 ct ω (q.2 - ct * (q.1 - T) - P)) = 0 := zero_mul _
          rw [this, sub_zero, e]
          have : Z * (Z + a * v q.1 q.2 - δ) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hZ.le (by linarith)
          linarith
      · -- zero
        have hq0 : uS q = 0 := by
          simp only [huS, speedUpSub, not_le.2 hy, ↓reduceIte]; exact hZ
        refine ⟨D, hDo, hq, subset_rfl, fun _ => 0, _, _, _, hasC21_const 0 D,
          fun q' _ => huS0 q', hq0.symm, ?_⟩
        simp [parabolicOpD, hf]
  -- `u` is a supersolution
  obtain ⟨hU, -, hUeq, -⟩ := lvClassical_hasC21 hsol
  have hsup : IsGenSuperD 1 (fun _ => 0) f (Function.uncurry u) D :=
    (isGenSubD_superD_of_eq hDo (hU.mono hDs) fun p hp => by
      rw [hUeq p (hDs hp)]; rfl).2
  have hlip : ∀ M' > (0 : ℝ), ∃ L : ℝ, ∀ p ∈ D, ∀ z z' : ℝ, |z| ≤ M' → |z'| ≤ M' →
      |f p z - f p z'| ≤ L * |z - z'| := by
    intro M' _
    refine ⟨1 + 2 * M' + a, fun p hp z z' hz hz' => ?_⟩
    have hv := hmem p.1 (hT.trans hp.1.le) p.2
    have e1 : f p z - f p z' = (z - z') * (1 - z - z' - a * v p.1 p.2) := by
      simp only [hf]; ring
    rw [e1, abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have h1 := abs_le.1 hz
    have h2 := abs_le.1 hz'
    have h3 : 0 ≤ a * v p.1 p.2 := mul_nonneg ha hv.2.1
    have h4 : a * v p.1 p.2 ≤ a := by nlinarith [hv.2.2]
    rw [abs_le]; constructor <;> linarith
  intro t ht x hx
  have hI0 : closedRightHalf T ℓ ∩ {p | p.1 ≤ t} ⊆ Ici 0 ×ˢ univ :=
    fun p hp => ⟨hT.trans hp.1.1, trivial⟩
  exact scalar_comparisonD_rightHalf (t₀ := T) (T₁ := t) zero_le_one hℓ.continuousOn hlip
    huSc.continuousOn (hsol.1.mono hI0)
    ⟨max (max k M) 1, fun p hp => ⟨abs_le.2 ⟨by linarith [huS0 p, le_max_right (max k M) 1],
      (huS1 p).trans (le_max_left _ _)⟩, by
        have h1 := hmem p.1 (hT.trans hp.1.1) p.2
        exact (abs_le.2 ⟨by linarith [h1.1.1], h1.1.2⟩).trans (le_max_right _ _)⟩⟩
    hsub hsup (fun y hy => h0 y hy) (fun s hs => hbd s hs.1) (t, x) ⟨ht, hx⟩ le_rfl

end GirardinLam.Internal

end
