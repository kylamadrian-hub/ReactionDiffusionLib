/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.GirardinLam.Internal.SpeedUpSub
public import ReactionDiffusionLib.Foundations.ComPrinSuperSub.CompSysGenSuperSubDefs
import ReactionDiffusionLib.Papers.GirardinLam.Internal.LVComparison
import ReactionDiffusionLib.Papers.GirardinLam.Internal.WaveSuperPair
import ReactionDiffusionLib.Foundations.ComPrinSuperSub.WeakMaxPrinUnboundedDomain

/-!
# The sub-solution of Proposition 1.6

L. Girardin, K.-Y. Lam, *Invasion of open space by two competitors*, Proc. London Math. Soc. 2019
(arXiv:1803.00454v5), §4.3.2: "`u̲ = χ_{c₂}(x − c₂t + ζ₀)` if `x < x₀(t)`,
`w̲_{c₂,c₁,A,η_w}(t, x)` if `x ≥ x₀(t)`", where, as in §4.3.5 and item (4) of
Proposition 1.6, `χ_{c₂}` is the wave of `u(1 − a − u)` at speed `c₂`, here
`hatChi (1 − a) λ(c₂)` (its speed `λ + (1 − a)/λ` is `c₂`), and `w̲` (§4.1.14) is
`e^{−ρt}(e^{−Λy} − K e^{−(Λ+η)y})`, `y = x − c₁t − P`, `ρ = λ(c₂)(c₁ − c₂)`,
`Λ = Λ(c₂, c₁)`. Lean route: the pair comparison with `v̄ = min(1, e^{−λ_v(c₁)(x−c₁t)})` is
replaced by a scalar comparison with `v` fixed, using `v ≤ e^{−λ_v(c₁)(x − c₁t)}` (barrier);
the interface `x₀(t)` (Lemma 4.11) is not constructed: `u̲ = max(χ, w̲⁺)` for
`y ≤ y₁` and `u̲ = w̲⁺` beyond, with `χ < w̲` on `y = y₁` (prefactor/shift variant).

`w̲` is a subsolution where it is positive: `w̲_t − w̲_xx − w̲ = −Kη(c₁ − 2Λ − η)e^{−ρt}e^{−(Λ+η)y}`
and `w̲² + avw̲ ≤ (1 + a)e^{−ρt}e^{−(Λ+η)y}` for `y ≥ log K/η`, `η ≤ min(Λ, λ_v)`.

## Main definitions

* `GirardinLam.Internal.expG`, `terraceW`, `terraceSub`

## Main statements

* `GirardinLam.Internal.lvClassical_ge_terraceSub`
-/

@[expose] public section

namespace GirardinLam.Internal

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Competition
  ReactionDiffusionLib.Comparison

/-- The profile `g(y) = e^{−Λy} − K e^{−(Λ+η)y}`. -/
noncomputable def expG (Λ η K y : ℝ) : ℝ := exp (-(Λ * y)) - K * exp (-((Λ + η) * y))

/-- `g'`. -/
noncomputable def expG1 (Λ η K y : ℝ) : ℝ :=
  -Λ * exp (-(Λ * y)) + K * (Λ + η) * exp (-((Λ + η) * y))

/-- `g''`. -/
noncomputable def expG2 (Λ η K y : ℝ) : ℝ :=
  Λ ^ 2 * exp (-(Λ * y)) - K * (Λ + η) ^ 2 * exp (-((Λ + η) * y))

theorem hasDerivAt_expG (Λ η K y : ℝ) : HasDerivAt (expG Λ η K) (expG1 Λ η K y) y := by
  have h1 : HasDerivAt (fun y => exp (-(Λ * y))) (exp (-(Λ * y)) * (-Λ)) y := by
    have := ((hasDerivAt_id y).const_mul Λ).neg.exp
    simpa using this
  have h2 : HasDerivAt (fun y => exp (-((Λ + η) * y))) (exp (-((Λ + η) * y)) * (-(Λ + η))) y := by
    have := ((hasDerivAt_id y).const_mul (Λ + η)).neg.exp
    simpa using this
  have := h1.sub (h2.const_mul K)
  unfold expG expG1
  exact this.congr_deriv (by ring)

theorem hasDerivAt_expG1 (Λ η K y : ℝ) : HasDerivAt (expG1 Λ η K) (expG2 Λ η K y) y := by
  have h1 : HasDerivAt (fun y => exp (-(Λ * y))) (exp (-(Λ * y)) * (-Λ)) y := by
    have := ((hasDerivAt_id y).const_mul Λ).neg.exp
    simpa using this
  have h2 : HasDerivAt (fun y => exp (-((Λ + η) * y))) (exp (-((Λ + η) * y)) * (-(Λ + η))) y := by
    have := ((hasDerivAt_id y).const_mul (Λ + η)).neg.exp
    simpa using this
  have := (h1.const_mul (-Λ)).add (h2.const_mul (K * (Λ + η)))
  unfold expG1 expG2
  exact this.congr_deriv (by ring)

/-- `C^{2,1}` structure of `q ↦ M e^{−ρ(t − T)} F(x − c(t − T) − P)`. -/
theorem hasC21_expTravel {F G H : ℝ → ℝ} (hF : ∀ y, HasDerivAt F (G y) y)
    (hG : ∀ y, HasDerivAt G (H y) y) (hFc : Continuous F) (hGc : Continuous G)
    (hHc : Continuous H) (c ρ M T P : ℝ) (O : Set (ℝ × ℝ)) :
    HasC21 (fun q => M * exp (-(ρ * (q.1 - T))) * F (q.2 - c * (q.1 - T) - P))
      (fun q => M * exp (-(ρ * (q.1 - T))) * (-ρ * F (q.2 - c * (q.1 - T) - P) -
        c * G (q.2 - c * (q.1 - T) - P)))
      (fun q => M * exp (-(ρ * (q.1 - T))) * G (q.2 - c * (q.1 - T) - P))
      (fun q => M * exp (-(ρ * (q.1 - T))) * H (q.2 - c * (q.1 - T) - P)) O := by
  refine ⟨fun q _ => ?_, fun q _ => ?_, fun q _ => ?_, ?_, ?_, ?_⟩
  · have hE : HasDerivAt (fun s => M * exp (-(ρ * (s - T))))
        (M * (exp (-(ρ * (q.1 - T))) * (-ρ))) q.1 := by
      have := (((hasDerivAt_id q.1).sub_const T).const_mul ρ).neg.exp
      exact (this.const_mul M).congr_deriv (by simp)
    have hin : HasDerivAt (fun s => q.2 - c * (s - T) - P) (-c) q.1 := by
      have := ((((hasDerivAt_id q.1).sub_const T).const_mul c).const_sub q.2).sub_const P
      exact this.congr_deriv (by simp)
    have hS := (hF _).comp q.1 hin
    have := hE.mul hS
    exact this.congr_deriv (by simp only [Function.comp]; ring)
  · have hin : HasDerivAt (fun y => y - c * (q.1 - T) - P) 1 q.2 :=
      ((hasDerivAt_id q.2).sub_const _).sub_const _
    have hS := (hF _).comp q.2 hin
    have := hS.const_mul (M * exp (-(ρ * (q.1 - T))))
    exact this.congr_deriv (by simp)
  · have hin : HasDerivAt (fun y => y - c * (q.1 - T) - P) 1 q.2 :=
      ((hasDerivAt_id q.2).sub_const _).sub_const _
    have hS := (hG _).comp q.2 hin
    have := hS.const_mul (M * exp (-(ρ * (q.1 - T))))
    exact this.congr_deriv (by simp)
  · exact Continuous.continuousOn (by fun_prop)
  · exact Continuous.continuousOn (by fun_prop)
  · exact Continuous.continuousOn (by fun_prop)

theorem continuous_expG (Λ η K : ℝ) : Continuous (expG Λ η K) := by unfold expG; fun_prop

theorem continuous_expG1 (Λ η K : ℝ) : Continuous (expG1 Λ η K) := by unfold expG1; fun_prop

theorem continuous_expG2 (Λ η K : ℝ) : Continuous (expG2 Λ η K) := by unfold expG2; fun_prop

/-- `w̲ = e^{−ρs} g(y)`, `s = max(t, 0)`, `y = x − c₁s − P`. -/
noncomputable def terraceW (c₁ ρ Λ η K P : ℝ) (q : ℝ × ℝ) : ℝ :=
  exp (-(ρ * suTau 0 q)) * expG Λ η K (q.2 - c₁ * suTau 0 q - P)

/-- The sub-solution `u̲ = max(χ(ξ), w̲⁺)` for `y ≤ y₁`, `w̲⁺` beyond. -/
noncomputable def terraceSub (a lm c₂ c₁ ρ Λ η K P Q y₁ : ℝ) (q : ℝ × ℝ) : ℝ :=
  if suY c₁ 0 P q ≤ y₁ then
    max (hatChi (1 - a) lm (q.2 - c₂ * suTau 0 q - Q)) (max 0 (terraceW c₁ ρ Λ η K P q))
  else max 0 (terraceW c₁ ρ Λ η K P q)

theorem continuous_terraceW (c₁ ρ Λ η K P : ℝ) : Continuous (terraceW c₁ ρ Λ η K P) := by
  unfold terraceW; have := continuous_suTau 0; have := continuous_expG Λ η K; fun_prop

/-- The interface condition `χ < w̲` on `y = y₁`, for every `s ≥ 0`. -/
def TerraceInterface (a lm c₂ c₁ ρ Λ η K P Q y₁ : ℝ) : Prop :=
  ∀ s, 0 ≤ s → hatChi (1 - a) lm ((c₁ - c₂) * s + P - Q + y₁) < exp (-(ρ * s)) * expG Λ η K y₁

theorem expG_pos {Λ η K y : ℝ} (hη : 0 < η) (hy : Real.log K / η < y) (hK : 0 < K) :
    0 < expG Λ η K y := by
  unfold expG
  have h1 : K * exp (-(η * y)) < 1 := by
    have : Real.log K < η * y := by rwa [div_lt_iff₀ hη, mul_comm] at hy
    have h2 : K = exp (Real.log K) := (exp_log hK).symm
    calc K * exp (-(η * y)) = exp (Real.log K - η * y) := by
          rw [exp_sub, exp_neg, h2, log_exp]; field_simp
      _ < 1 := by rw [← exp_zero]; exact exp_lt_exp.2 (by linarith)
  have e : exp (-((Λ + η) * y)) = exp (-(Λ * y)) * exp (-(η * y)) := by
    rw [← exp_add]; ring_nf
  rw [e]
  have := exp_pos (-(Λ * y))
  nlinarith

theorem continuous_terraceSub {a lm c₂ c₁ ρ Λ η K P Q y₁ : ℝ}
    (hint : TerraceInterface a lm c₂ c₁ ρ Λ η K P Q y₁) :
    Continuous (terraceSub a lm c₂ c₁ ρ Λ η K P Q y₁) := by
  have hχ : Continuous (hatChi (1 - a) lm) := by
    unfold hatChi kppHalfWave
    split_ifs with h
    · exact (KPP.kpp_wave_existsUnique_half h.1 h.2).exists.choose_spec.1.1.continuous
    · exact continuous_const
  have hξ : Continuous fun q : ℝ × ℝ => q.2 - c₂ * suTau 0 q - Q := by
    have := continuous_suTau 0; fun_prop
  have hW := continuous_terraceW c₁ ρ Λ η K P
  refine continuous_if_le (continuous_suY c₁ 0 P) continuous_const
    ((hχ.comp hξ).max (continuous_const.max hW)).continuousOn
    (continuous_const.max hW).continuousOn fun q hq => ?_
  apply max_eq_right
  have hs : 0 ≤ suTau 0 q := le_max_right _ _
  have e : q.2 - c₂ * suTau 0 q - Q = (c₁ - c₂) * suTau 0 q + P - Q + y₁ := by
    have := hq; unfold suY at this; linarith
  have eW : terraceW c₁ ρ Λ η K P q = exp (-(ρ * suTau 0 q)) * expG Λ η K y₁ := by
    unfold terraceW
    have : q.2 - c₁ * suTau 0 q - P = y₁ := hq
    rw [this]
  rw [e, eW]
  exact (hint _ hs).le.trans (le_max_right _ _)

theorem terraceSub_of_neg {a lm c₂ c₁ ρ Λ η K P Q y₁ : ℝ} (hy₁ : 0 ≤ y₁) {q : ℝ × ℝ}
    (h : suY c₁ 0 P q < 0) :
    hatChi (1 - a) lm (q.2 - c₂ * suTau 0 q - Q) ≤ terraceSub a lm c₂ c₁ ρ Λ η K P Q y₁ q := by
  unfold terraceSub
  have h2 : suY c₁ 0 P q ≤ y₁ := by linarith
  simp only [h2, ↓reduceIte]
  exact le_max_left _ _

theorem expG_nonpos {Λ η K y : ℝ} (hη : 0 < η) (hK0 : 0 < K) (hy : y ≤ Real.log K / η) :
    expG Λ η K y ≤ 0 := by
  unfold expG
  have h1 : 1 ≤ K * exp (-(η * y)) := by
    have : η * y ≤ Real.log K := by rwa [le_div_iff₀ hη, mul_comm] at hy
    calc (1 : ℝ) = K * exp (-(Real.log K)) := by rw [exp_neg, exp_log hK0]; field_simp
      _ ≤ K * exp (-(η * y)) := mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) hK0.le
  have e : exp (-((Λ + η) * y)) = exp (-(Λ * y)) * exp (-(η * y)) := by
    rw [← exp_add]; ring_nf
  rw [e]
  have := exp_pos (-(Λ * y))
  nlinarith

theorem terraceW_le_one {c₁ ρ Λ η K P : ℝ} (hρ : 0 ≤ ρ) (hη : 0 < η) (hηΛ : η ≤ Λ)
    (hK1 : 1 ≤ K) (q : ℝ × ℝ) : terraceW c₁ ρ Λ η K P q ≤ 1 := by
  have hK0 : 0 < K := by linarith
  have hlogK : 0 ≤ Real.log K / η := div_nonneg (Real.log_nonneg hK1) hη.le
  unfold terraceW
  by_cases hyq : Real.log K / η < q.2 - c₁ * suTau 0 q - P
  · unfold expG
    have hy0 : 0 ≤ q.2 - c₁ * suTau 0 q - P := hlogK.trans hyq.le
    have hE : exp (-(ρ * suTau 0 q)) ≤ 1 := exp_le_one_iff.2 (by
      have := mul_nonneg hρ (le_max_right (q.1 - 0) 0); unfold suTau; linarith)
    have he : exp (-(Λ * (q.2 - c₁ * suTau 0 q - P))) ≤ 1 := exp_le_one_iff.2 (by
      have := mul_nonneg (hη.le.trans hηΛ) hy0; linarith)
    have h3 : 0 ≤ K * exp (-((Λ + η) * (q.2 - c₁ * suTau 0 q - P))) := by positivity
    have h4 := exp_pos (-(ρ * suTau 0 q))
    nlinarith
  · push Not at hyq
    have := mul_nonpos_of_nonneg_of_nonpos (exp_pos (-(ρ * suTau 0 q))).le
      (expG_nonpos (Λ := Λ) hη hK0 hyq)
    linarith

/-- The residual of `w̲` (plain real algebra). -/
theorem terraceW_residual_le {E e1 en K Λ η ρ c₁ a v : ℝ} (hE : 0 < E) (he1 : 0 < e1)
    (hen : 0 < en) (hEe1 : E * e1 ≤ en) (hvq : v ≤ en) (ha : 0 ≤ a)
    (hw0 : 0 < E * (e1 - K * (e1 * en))) (hK : 1 + a ≤ K * (η * (c₁ - 2 * Λ - η)))
    (hK0 : 0 ≤ K) (hΛ : Λ ^ 2 - c₁ * Λ + ρ + 1 = 0) :
    E * (-ρ * (e1 - K * (e1 * en)) - c₁ * (-Λ * e1 + K * (Λ + η) * (e1 * en))) -
        1 * (E * (Λ ^ 2 * e1 - K * (Λ + η) ^ 2 * (e1 * en))) -
        E * (e1 - K * (e1 * en)) * (1 - E * (e1 - K * (e1 * en)) - a * v) ≤ 0 := by
  set w := E * (e1 - K * (e1 * en)) with hw
  have hres : E * (-ρ * (e1 - K * (e1 * en)) - c₁ * (-Λ * e1 + K * (Λ + η) * (e1 * en))) -
      1 * (E * (Λ ^ 2 * e1 - K * (Λ + η) ^ 2 * (e1 * en))) - w * (1 - w - a * v) =
      -(K * (η * (c₁ - 2 * Λ - η))) * (E * (e1 * en)) + w ^ 2 + a * v * w := by
    rw [hw]
    linear_combination (E * (K * (e1 * en) - e1)) * hΛ
  rw [hres]
  have hwle : w ≤ E * e1 := by
    rw [hw]
    have : 0 ≤ K * (e1 * en) := by positivity
    nlinarith
  have h1 : w ^ 2 ≤ E * (e1 * en) := by
    have h2 : w ^ 2 ≤ (E * e1) ^ 2 := pow_le_pow_left₀ hw0.le hwle 2
    have h3 : (E * e1) ^ 2 ≤ E * e1 * en := by
      have := mul_le_mul_of_nonneg_left hEe1 (by positivity : 0 ≤ E * e1)
      nlinarith
    nlinarith
  have h3 : a * v * w ≤ a * (E * (e1 * en)) := by
    by_cases hv : v ≤ 0
    · have : a * v * w ≤ 0 := by
        have := mul_nonpos_of_nonneg_of_nonpos ha hv
        exact mul_nonpos_of_nonpos_of_nonneg this hw0.le
      have : 0 ≤ a * (E * (e1 * en)) := by positivity
      linarith
    push Not at hv
    have h4 : v * w ≤ en * (E * e1) := mul_le_mul hvq hwle hw0.le hen.le
    have := mul_le_mul_of_nonneg_left h4 ha
    nlinarith
  have h5 : (1 + a) * (E * (e1 * en)) ≤ K * (η * (c₁ - 2 * Λ - η)) * (E * (e1 * en)) :=
    mul_le_mul_of_nonneg_right hK (by positivity)
  nlinarith

/-- `u̲` is a generalized subsolution of `w_t − w_xx = w(1 − w − av)` (`v` fixed, with
`0 ≤ v ≤ 1`, `v ≤ e^{−λ_v(x − c₁t)}`) on `(0, ∞) × ℝ`. -/
theorem isGenSubD_terraceSub {a : ℝ} {v : ℝ → ℝ → ℝ} (ha : 0 ≤ a)
    {lm c₂ c₁ ρ Λ η K P Q y₁ lv : ℝ}
    (hlm : 0 < lm) (hk : lm ^ 2 < 1 - a) (hc₂ : hatSpeed (1 - a) lm = c₂) (hρ : 0 ≤ ρ)
    (hΛ : Λ ^ 2 - c₁ * Λ + ρ + 1 = 0) (hη : 0 < η) (hηΛ : η ≤ Λ) (hηv : η ≤ lv)
    (hK1 : 1 ≤ K) (hK : 1 + a ≤ K * (η * (c₁ - 2 * Λ - η))) (hP : 0 ≤ P)
    (hv01 : ∀ t, 0 ≤ t → ∀ x, 0 ≤ v t x ∧ v t x ≤ 1)
    (hvbar : ∀ t, 0 ≤ t → ∀ x, v t x ≤ exp (-(lv * (x - c₁ * t))))
    (hint : TerraceInterface a lm c₂ c₁ ρ Λ η K P Q y₁) :
    IsGenSubD 1 (fun _ => 0) (fun p z => z * (1 - z - a * v p.1 p.2))
      (terraceSub a lm c₂ c₁ ρ Λ η K P Q y₁) (Ioi 0 ×ˢ univ) := by
  obtain ⟨hC2, hode, hrng, -, -, -, -⟩ := hatChi_facts hlm hk
  obtain ⟨hχ1, hχ2⟩ := ODE.hasDerivAt_of_contDiff_two hC2
  have hχd : Continuous (deriv (hatChi (1 - a) lm)) := hC2.continuous_deriv (by norm_num)
  have hχdd : Continuous (deriv (deriv (hatChi (1 - a) lm))) := by
    have : ContDiff ℝ 1 (deriv (hatChi (1 - a) lm)) := hC2.deriv'
    exact this.continuous_deriv le_rfl
  have hK0 : 0 < K := by linarith
  have hlogK : 0 ≤ Real.log K / η := div_nonneg (Real.log_nonneg hK1) hη.le
  set uS := terraceSub a lm c₂ c₁ ρ Λ η K P Q y₁ with huS
  have huSc : Continuous uS := continuous_terraceSub hint
  set D : Set (ℝ × ℝ) := Ioi 0 ×ˢ univ with hD
  have hDo : IsOpen D := isOpen_Ioi.prod isOpen_univ
  have hχpos : ∀ ξ, 0 < hatChi (1 - a) lm ξ := fun ξ => (hrng ξ).1
  have huS0 : ∀ q, 0 ≤ uS q := by
    intro q; simp only [huS, terraceSub]; split_ifs
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact le_max_left _ _
  have hWle : ∀ q, max 0 (terraceW c₁ ρ Λ η K P q) ≤ uS q := by
    intro q; simp only [huS, terraceSub]; split_ifs
    · exact le_max_right _ _
    · exact le_rfl
  have hWsmooth : ∀ q ∈ D, terraceW c₁ ρ Λ η K P q =
      1 * exp (-(ρ * (q.1 - 0))) * expG Λ η K (q.2 - c₁ * (q.1 - 0) - P) := by
    intro q hq
    change exp (-(ρ * suTau 0 q)) * expG Λ η K (q.2 - c₁ * suTau 0 q - P) = _
    rw [suTau_of_le hq.1.le, one_mul]
  refine ⟨huSc.continuousOn, fun q hq => ?_⟩
  have hq0 : 0 ≤ q.1 := hq.1.le
  have hτ : suTau 0 q = q.1 := by rw [suTau_of_le hq0, sub_zero]
  have hv1 : a * v q.1 q.2 ≤ a := by
    have := (hv01 q.1 hq0 q.2).2
    nlinarith
  by_cases hcase : (suY c₁ 0 P q ≤ y₁ ∧
      max 0 (terraceW c₁ ρ Λ η K P q) ≤ hatChi (1 - a) lm (q.2 - c₂ * suTau 0 q - Q))
  · -- `χ`-branch
    obtain ⟨hy, hZ⟩ := hcase
    have hy' : suY c₁ 0 P q < y₁ := by
      rcases hy.lt_or_eq with h | h
      · exact h
      · exfalso
        have e : q.2 - c₂ * suTau 0 q - Q = (c₁ - c₂) * suTau 0 q + P - Q + y₁ := by
          have := h; unfold suY at this; linarith
        have eW : terraceW c₁ ρ Λ η K P q = exp (-(ρ * suTau 0 q)) * expG Λ η K y₁ := by
          unfold terraceW
          have : q.2 - c₁ * suTau 0 q - P = y₁ := h
          rw [this]
        rw [e, eW] at hZ
        have := hint (suTau 0 q) (le_max_right _ _)
        linarith [le_max_right 0 (exp (-(ρ * suTau 0 q)) * expG Λ η K y₁)]
    set O := D ∩ {q | suY c₁ 0 P q < y₁} with hO
    have hOo : IsOpen O := hDo.inter (isOpen_lt (continuous_suY c₁ 0 P) continuous_const)
    have hξq : ∀ q' ∈ D, q'.2 - c₂ * suTau 0 q' - Q = q'.2 - c₂ * q'.1 - (Q - c₂ * 0) := by
      intro q' hq'; rw [suTau_of_le hq'.1.le]; ring
    refine ⟨O, hOo, ⟨hq, hy'⟩, inter_subset_left,
      fun q' => hatChi (1 - a) lm (q'.2 - c₂ * q'.1 - (Q - c₂ * 0)), _, _, _,
      hasC21_travel (c := c₂) (Y := Q - c₂ * 0) hχ1 hχ2 hχd hχdd, fun q' hq' => ?_, ?_, ?_⟩
    · beta_reduce
      rw [← hξq q' hq'.1]
      simp only [huS, terraceSub, (show suY c₁ 0 P q' < y₁ from hq'.2).le, ↓reduceIte]
      exact le_max_left _ _
    · beta_reduce
      rw [← hξq q hq]
      simp only [huS, terraceSub, hy, ↓reduceIte]
      exact (max_eq_left hZ).symm
    · simp only [parabolicOpD]
      set X := hatChi (1 - a) lm (q.2 - c₂ * q.1 - (Q - c₂ * 0))
      set D1 := deriv (hatChi (1 - a) lm) (q.2 - c₂ * q.1 - (Q - c₂ * 0))
      set D2 := deriv (deriv (hatChi (1 - a) lm)) (q.2 - c₂ * q.1 - (Q - c₂ * 0))
      have e1 := hode (q.2 - c₂ * q.1 - (Q - c₂ * 0))
      rw [hc₂] at e1
      have hX := hχpos (q.2 - c₂ * q.1 - (Q - c₂ * 0))
      have p2 : X * (a * v q.1 q.2) ≤ X * a := mul_le_mul_of_nonneg_left hv1 hX.le
      have e3 : D1 * -c₂ - 1 * D2 - 0 * D1 - X * (1 - X - a * v q.1 q.2) =
          X * (a * v q.1 q.2) - X * a := by
        linear_combination (-1 : ℝ) * e1
      rw [e3]
      linarith
  · have hpos_or : 0 < terraceW c₁ ρ Λ η K P q ∨
        (y₁ < suY c₁ 0 P q ∧ terraceW c₁ ρ Λ η K P q ≤ 0) := by
      rw [not_and_or] at hcase
      rcases hcase with h | h
      · push Not at h
        by_cases hw : 0 < terraceW c₁ ρ Λ η K P q
        · exact Or.inl hw
        · exact Or.inr ⟨h, not_lt.1 hw⟩
      · push Not at h
        left
        have := (hχpos _).trans h
        by_contra hw; push Not at hw
        rw [max_eq_left hw] at this; exact lt_irrefl _ this
    rcases hpos_or with hW | ⟨hy, hW⟩
    · -- `w̲`-branch
      have hyK : Real.log K / η < suY c₁ 0 P q := by
        by_contra hcon; push Not at hcon
        have := mul_nonpos_of_nonneg_of_nonpos (exp_pos (-(ρ * suTau 0 q))).le
          (expG_nonpos (Λ := Λ) hη hK0 hcon)
        have e : terraceW c₁ ρ Λ η K P q =
            exp (-(ρ * suTau 0 q)) * expG Λ η K (suY c₁ 0 P q) := rfl
        linarith
      set O := D ∩ {q | Real.log K / η < suY c₁ 0 P q} with hO
      have hOo : IsOpen O := hDo.inter (isOpen_lt continuous_const (continuous_suY c₁ 0 P))
      refine ⟨O, hOo, ⟨hq, hyK⟩, inter_subset_left,
        fun q' => 1 * exp (-(ρ * (q'.1 - 0))) * expG Λ η K (q'.2 - c₁ * (q'.1 - 0) - P),
        _, _, _, hasC21_expTravel (hasDerivAt_expG Λ η K) (hasDerivAt_expG1 Λ η K)
          (continuous_expG Λ η K) (continuous_expG1 Λ η K) (continuous_expG2 Λ η K)
          c₁ ρ 1 0 P O, fun q' hq' => ?_, ?_, ?_⟩
      · beta_reduce
        rw [← hWsmooth q' hq'.1]
        exact (le_max_right _ _).trans (hWle q')
      · beta_reduce
        rw [← hWsmooth q hq]
        simp only [huS, terraceSub]
        split_ifs with h
        · rw [max_eq_right hW.le]
          refine (max_eq_right ?_).symm
          by_contra hcon; push Not at hcon
          exact hcase ⟨h, by rw [max_eq_right hW.le]; exact hcon.le⟩
        · exact (max_eq_right hW.le).symm
      · simp only [parabolicOpD]
        set y := q.2 - c₁ * (q.1 - 0) - P with hy
        set E := exp (-(ρ * (q.1 - 0))) with hE
        set e1 := exp (-(Λ * y)) with he1
        set en := exp (-(η * y)) with hen
        have he2 : exp (-((Λ + η) * y)) = e1 * en := by
          rw [he1, hen, ← exp_add]; ring_nf
        have hy0 : Real.log K / η < y := by
          have := hyK; unfold suY at this; rw [hτ] at this; rw [hy]; linarith
        have hyp : 0 ≤ y := hlogK.trans hy0.le
        have hw0 : 0 < E * (e1 - K * (e1 * en)) := by
          have := expG_pos (Λ := Λ) hη hy0 hK0
          unfold expG at this; rw [he2] at this
          exact mul_pos (exp_pos _) this
        have hEe1 : E * e1 ≤ en := by
          rw [hE, he1, hen, ← exp_add]
          apply exp_le_exp.2
          have h1 : 0 ≤ ρ * (q.1 - 0) := mul_nonneg hρ (by linarith)
          have h2 : η * y ≤ Λ * y := mul_le_mul_of_nonneg_right hηΛ hyp
          linarith
        have hvq : v q.1 q.2 ≤ en := by
          refine (hvbar q.1 hq0 q.2).trans (exp_le_exp.2 ?_)
          have e : q.2 - c₁ * q.1 = y + P := by rw [hy]; ring
          rw [e]
          have h1 : η * y ≤ lv * y := mul_le_mul_of_nonneg_right hηv hyp
          have h2 : 0 ≤ lv * P := mul_nonneg (hη.le.trans hηv) hP
          linarith
        have key := terraceW_residual_le (exp_pos _) (exp_pos _) (exp_pos _) hEe1 hvq ha hw0
          hK hK0.le hΛ (ρ := ρ)
        refine le_trans (le_of_eq ?_) key
        unfold expG expG1 expG2
        rw [he2]
        ring
    · -- zero branch
      have hq0' : uS q = 0 := by
        simp only [huS, terraceSub, not_le.2 hy, ↓reduceIte]
        exact max_eq_left hW
      refine ⟨D, hDo, hq, subset_rfl, fun _ => 0, _, _, _, hasC21_const 0 D,
        fun q' _ => huS0 q', hq0'.symm, ?_⟩
      simp [parabolicOpD]

variable {d r b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}

/-- **Comparison with the sub-solution of Proposition 1.6** on the whole line, from `t = 0`. -/
theorem lvClassical_ge_terraceSub {a : ℝ} (hd : 0 < d) (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) {lm c₂ c₁ ρ Λ η K P Q y₁ lv : ℝ}
    (hlm : 0 < lm) (hk : lm ^ 2 < 1 - a) (hc₂ : hatSpeed (1 - a) lm = c₂) (hρ : 0 ≤ ρ)
    (hΛ : Λ ^ 2 - c₁ * Λ + ρ + 1 = 0) (hη : 0 < η) (hηΛ : η ≤ Λ) (hηv : η ≤ lv)
    (hK1 : 1 ≤ K) (hK : 1 + a ≤ K * (η * (c₁ - 2 * Λ - η))) (hP : 0 ≤ P)
    (hvbar : ∀ t, 0 ≤ t → ∀ x, v t x ≤ exp (-(lv * (x - c₁ * t))))
    (hint : TerraceInterface a lm c₂ c₁ ρ Λ η K P Q y₁)
    (h0 : ∀ x, terraceSub a lm c₂ c₁ ρ Λ η K P Q y₁ (0, x) ≤ u 0 x) :
    ∀ t, 0 ≤ t → ∀ x, terraceSub a lm c₂ c₁ ρ Λ η K P Q y₁ (t, x) ≤ u t x := by
  have hmem := lvClassical_mem_Icc hd hr ha hb hu₀I hv₀I hsol
  obtain ⟨-, -, hrng, -⟩ := hatChi_facts hlm hk
  have hsub := isGenSubD_terraceSub (v := v) ha hlm hk hc₂ hρ hΛ hη hηΛ hηv hK1 hK hP
    (fun t ht x => ⟨(hmem t ht x).2.1, (hmem t ht x).2.2⟩) hvbar hint
  set f : ℝ × ℝ → ℝ → ℝ := fun p z => z * (1 - z - a * v p.1 p.2) with hf
  set D : Set (ℝ × ℝ) := Ioi 0 ×ˢ univ with hD
  have hDo : IsOpen D := isOpen_Ioi.prod isOpen_univ
  obtain ⟨hU, -, hUeq, -⟩ := lvClassical_hasC21 hsol
  have hsup : IsGenSuperD 1 (fun _ => 0) f (Function.uncurry u) D :=
    (isGenSubD_superD_of_eq hDo hU fun p hp => by rw [hUeq p hp]; rfl).2
  have hlip : ∀ M' > (0 : ℝ), ∃ L : ℝ, ∀ p ∈ D, ∀ z z' : ℝ, |z| ≤ M' → |z'| ≤ M' →
      |f p z - f p z'| ≤ L * |z - z'| := by
    intro M' _
    refine ⟨1 + 2 * M' + a, fun p hp z z' hz hz' => ?_⟩
    have hv := hmem p.1 hp.1.le p.2
    have e1 : f p z - f p z' = (z - z') * (1 - z - z' - a * v p.1 p.2) := by
      simp only [hf]; ring
    rw [e1, abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have h1 := abs_le.1 hz
    have h2 := abs_le.1 hz'
    have h3 : 0 ≤ a * v p.1 p.2 := mul_nonneg ha hv.2.1
    have h4 : a * v p.1 p.2 ≤ a := by nlinarith [hv.2.2]
    rw [abs_le]; constructor <;> linarith
  have huS0 : ∀ q, 0 ≤ terraceSub a lm c₂ c₁ ρ Λ η K P Q y₁ q := by
    intro q; simp only [terraceSub]; split_ifs
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact le_max_left _ _
  have huS1 : ∀ q, terraceSub a lm c₂ c₁ ρ Λ η K P Q y₁ q ≤ 1 := by
    intro q
    have hW1 : max 0 (terraceW c₁ ρ Λ η K P q) ≤ 1 :=
      max_le zero_le_one (terraceW_le_one hρ hη hηΛ hK1 q)
    simp only [terraceSub]
    split_ifs
    · exact max_le (by linarith [(hrng (q.2 - c₂ * suTau 0 q - Q)).2]) hW1
    · exact hW1
  intro t ht x
  have hI : Icc 0 t ×ˢ (univ : Set ℝ) ⊆ Ici 0 ×ˢ univ :=
    prod_mono Icc_subset_Ici_self subset_rfl
  exact scalar_comparisonD (t₀ := 0) (T₁ := t) zero_le_one hlip
    (continuous_terraceSub hint).continuousOn (hsol.1.mono hI)
    ⟨1, fun p hp => ⟨abs_le.2 ⟨by linarith [huS0 p], huS1 p⟩, by
        have h1 := hmem p.1 hp.1.1 p.2
        exact abs_le.2 ⟨by change -1 ≤ u p.1 p.2; linarith [h1.1.1], h1.1.2⟩⟩⟩
    hsub hsup h0 t ⟨ht, le_rfl⟩ x

end GirardinLam.Internal

end
