/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LVTravelingWaves.CorrectorCoeffAlongWave

/-!
# The corrector `(P̃, Q̃)` along a wave, on `ℝ`

`exists_corrector_alongWave`: for a strictly monotone wave of the Lotka–Volterra system with
competition coefficient `β` and the tail asymptotics of `WaveTailAsymptotics`, there is a `C²`
solution `(P̃, Q̃)` on `ℝ` of

    P̃'' + c P̃' + (1 − 2U − aV) P̃ − aU Q̃ = U',
    d Q̃'' + c Q̃' + r(1 − 2V − βU) Q̃ − rβV P̃ = V',

with `|P̃| + |P̃'| ≲ ω_P`, `|Q̃| + |Q̃'| ≲ ω_Q` on `[X, ∞)` and `P̃ < 0` near `+∞`; also
`U' ≤ −κ₀ e^{−λs}` on `[X, ∞)`. `evP`, `evQ` are the pointwise estimates used for the final
bounds in `CorrectorWithoutSpeedDeriv`.
-/

public section

namespace ReactionDiffusionLib.LV

open ReactionDiffusionLib.ODE
open Set Real

theorem exists_corrector_alongWave {d r a β c lam Lam γ ρ : ℝ} {U V : ℝ → ℝ}
    (hd : 0 < d) (hr : 0 < r)
    (ha0 : 0 ≤ a) (ha1 : a < 1) (hβ : 0 < β) (hsum : lam + Lam = c)
    (hprod : lam * Lam = 1 - a) (hlam : 0 < lam) (hLam : lam < Lam)
    (h : IsLVTravelingWave d r a β c U V) (hmono : ∀ ξ, deriv U ξ < 0 ∧ 0 < deriv V ξ)
    (hγ : 0 < γ) (hρ : 0 < ρ) (hdc : d * (γ - ρ) = c) (hdr : d * γ * ρ = r)
    {C ξs : ℝ} (hb : ∀ ξ, ξs ≤ ξ → U ξ ≤ C * exp (-(lam * ξ)))
    {a₀ ε K₁ ξ₁ : ℝ} (ha₀ : 0 < a₀) (hε : 0 < ε)
    (hT1 : ∀ ξ, ξ₁ ≤ ξ →
      |deriv U ξ + lam * a₀ * exp (-(lam * ξ))| ≤ K₁ * exp (-((lam + ε) * ξ)))
    {ξ₂ K₂ : ℝ}
    (hT2 : ∀ ξ, ξ₂ ≤ ξ → deriv V ξ ≤ K₂ * nuStar lam γ ξ ∧ 1 - V ξ ≤ K₂ * nuStar lam γ ξ) :
    ∃ X κ₀ Cc, 0 ≤ X ∧ 0 < κ₀ ∧ (∀ s, X ≤ s → deriv U s ≤ -(κ₀ * exp (-(lam * s)))) ∧
      ∃ P P₁ P₂ Q Q₁ Q₂ : ℝ → ℝ,
        (∀ ξ, HasDerivAt P (P₁ ξ) ξ) ∧ (∀ ξ, HasDerivAt P₁ (P₂ ξ) ξ) ∧ Continuous P₂ ∧
        (∀ ξ, HasDerivAt Q (Q₁ ξ) ξ) ∧ (∀ ξ, HasDerivAt Q₁ (Q₂ ξ) ξ) ∧ Continuous Q₂ ∧
        (∀ ξ, P₂ ξ + c * P₁ ξ + (1 - 2 * U ξ - a * V ξ) * P ξ - a * U ξ * Q ξ = deriv U ξ) ∧
        (∀ ξ, d * Q₂ ξ + c * Q₁ ξ + r * (1 - 2 * V ξ - β * U ξ) * Q ξ - r * β * V ξ * P ξ =
          deriv V ξ) ∧
        (∀ ξ, X ≤ ξ → |P ξ| + |P₁ ξ| ≤ Cc * weightP lam ξ ∧ |Q ξ| + |Q₁ ξ| ≤ Cc * weightQ lam γ ξ) ∧
        ∃ ξ₃, ∀ ξ, ξ₃ ≤ ξ → P ξ < 0 := by
  obtain ⟨-, -, hUb, hVb⟩ := lvWave_bounds h hmono
  have hU : ∀ x, 0 < U x := fun x => (hUb x).1
  have hV : ∀ x, 0 < V x ∧ V x < 1 := fun x =>
    ⟨lt_of_le_of_lt (lvVStar_nonneg ha0 ha1) (hVb x).1, (hVb x).2⟩
  have hV' : ∀ x, 0 < deriv V x := fun x => (hmono x).2
  obtain ⟨θ, K, X₀, hθ, hK, hX₀, hcb, hneg⟩ :=
    correctorCoeffBounds_wave (r := r) (β := β) ha0 hr hβ hlam hγ hU hV hV' hb ha₀ hε hT1 hT2
  have cU : Continuous U := h.1.continuous
  have cV : Continuous V := h.2.1.continuous
  have cU' : Continuous (deriv U) := h.1.continuous_deriv (by norm_num)
  have cV' : Continuous (deriv V) := h.2.1.continuous_deriv (by norm_num)
  have hκ₀ : 0 < lam * a₀ / 2 := by positivity
  obtain ⟨X₁, hX₀₁, p, p₁, p₂, q, q₁, q₂, hp, hp₁, cp₂, hq, hq₁, cq₂, ep, eq, ⟨Cc, hCc⟩,
      ⟨ξ₃, hξ₃⟩⟩ :=
          exists_corrector_halfLine (Lam := Lam) (ρ := ρ) (d := d) hlam hLam hγ hρ hd hθ hK
    hX₀ hκ₀ cU' cV' (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) hcb hneg
  obtain ⟨P, P₁, P₂, Q, Q₁, Q₂, hP, hP₁, cP₂, hQ, hQ₁, cQ₂, eP, eQ, hagree⟩ :=
    exists_extension_linearSys (c₁ := lam + Lam) (c₂ := d * (γ - ρ)) (X := X₁)
      (a₁₁ := fun s => lam * Lam - (2 * U s - a * (1 - V s))) (a₁₂ := fun s => -(a * U s))
      (a₂₂ := fun s => -(d * γ * ρ) - r * (β * U s - 2 * (1 - V s)))
      (a₂₁ := fun s => -(r * β * V s)) (g₁ := deriv U) (g₂ := deriv V) hd.ne'
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) cU' cV' hp hp₁ hq hq₁
      (fun ξ hξ => by have e := ep ξ hξ; beta_reduce at e ⊢; linear_combination e)
      (fun ξ hξ => by have e := eq ξ hξ; beta_reduce at e ⊢; linear_combination e)
  have hX : X₀ ≤ X₁ + 1 := by linarith
  refine ⟨X₁ + 1, lam * a₀ / 2, Cc, by linarith, hκ₀,
    fun s hs => hneg s (by linarith), P, P₁, P₂, Q, Q₁, Q₂, hP, hP₁, cP₂, hQ, hQ₁, cQ₂,
    fun ξ => ?_, fun ξ => ?_, fun ξ hξ => ?_, ⟨max ξ₃ (X₁ + 1), fun ξ hξ => ?_⟩⟩
  · have e := eP ξ
    beta_reduce at e
    linear_combination e - P₁ ξ * hsum - P ξ * hprod
  · have e := eQ ξ
    beta_reduce at e
    linear_combination e - Q₁ ξ * hdc + Q ξ * hdr
  · obtain ⟨a1, a2, a3, a4⟩ := hagree ξ (by linarith)
    rw [a1, a2, a3, a4]
    exact hCc ξ (by linarith)
  · rw [(hagree ξ (by linarith [le_max_right ξ₃ (X₁ + 1)])).1]
    exact hξ₃ ξ ((le_max_left _ _).trans hξ)

/-- The eventual `P` bound of the corrector at one point. -/
theorem evP {u up upp pt pt1 A K₄ Cc κ₀ x E : ℝ} (hup : up < 0) (hA : 0 ≤ A) (hx : 0 ≤ x)
    (hK₄ : 0 ≤ K₄) (hCc : 0 ≤ Cc) (hκ₀ : 0 < κ₀) (hu : u ≤ K₄ * -up) (hupp : |upp| ≤ K₄ * -up)
    (hpt : |pt| + |pt1| ≤ Cc * ((1 + x) * E)) (hE : κ₀ * E ≤ -up) :
    u + |A * up + pt| + |A * upp + pt1| ≤ (K₄ + A + A * K₄ + Cc / κ₀) * ((1 + |x|) * -up) := by
  have hn : 0 < -up := by linarith
  rw [abs_of_nonneg hx]
  have h1 : |A * up + pt| ≤ A * -up + |pt| := by
    calc _ ≤ |A * up| + |pt| := abs_add_le _ _
      _ = A * -up + |pt| := by rw [abs_mul, abs_of_nonneg hA, abs_of_neg hup]
  have h2 : |A * upp + pt1| ≤ A * (K₄ * -up) + |pt1| := by
    calc _ ≤ |A * upp| + |pt1| := abs_add_le _ _
      _ = A * |upp| + |pt1| := by rw [abs_mul, abs_of_nonneg hA]
      _ ≤ _ := by gcongr
  have h3 : Cc * ((1 + x) * E) ≤ Cc / κ₀ * ((1 + x) * -up) := by
    have hE' : E ≤ -up / κ₀ := by rw [le_div_iff₀ hκ₀]; linarith
    calc Cc * ((1 + x) * E) ≤ Cc * ((1 + x) * (-up / κ₀)) := by gcongr
      _ = Cc / κ₀ * ((1 + x) * -up) := by ring
  have h4 : (K₄ + A + A * K₄) * -up ≤ (K₄ + A + A * K₄) * ((1 + x) * -up) := by
    have : 0 ≤ K₄ + A + A * K₄ := by positivity
    have : -up ≤ (1 + x) * -up := by nlinarith
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have h5 : (K₄ + A + A * K₄ + Cc / κ₀) * ((1 + x) * -up) =
      (K₄ + A + A * K₄) * ((1 + x) * -up) + Cc / κ₀ * ((1 + x) * -up) := by ring
  have h6 : u + (A * -up + |pt|) + (A * (K₄ * -up) + |pt1|) =
      (K₄ * -up - (K₄ * -up - u)) + (K₄ + A + A * K₄) * -up - K₄ * -up + (|pt| + |pt1|) := by
    ring
  linarith

/-- The eventual `Q` bound of the corrector at one point. -/
theorem evQ {w vp vpp qt qt1 A K₄ Cc k x ν : ℝ} (hvp : 0 < vp) (hA : 0 ≤ A) (hx : 0 ≤ x)
    (hK₄ : 0 ≤ K₄) (hCc : 0 ≤ Cc) (hk : 0 < k) (hw : w ≤ K₄ * vp) (hvpp : |vpp| ≤ K₄ * vp)
    (hqt : |qt| + |qt1| ≤ Cc * ((1 + x) * ν)) (hν : k * ν ≤ vp) :
    w + |A * vp + qt| + |A * vpp + qt1| ≤ (K₄ + A + A * K₄ + Cc / k) * ((1 + |x|) * vp) := by
  rw [abs_of_nonneg hx]
  have h1 : |A * vp + qt| ≤ A * vp + |qt| := by
    calc _ ≤ |A * vp| + |qt| := abs_add_le _ _
      _ = A * vp + |qt| := by rw [abs_mul, abs_of_nonneg hA, abs_of_pos hvp]
  have h2 : |A * vpp + qt1| ≤ A * (K₄ * vp) + |qt1| := by
    calc _ ≤ |A * vpp| + |qt1| := abs_add_le _ _
      _ = A * |vpp| + |qt1| := by rw [abs_mul, abs_of_nonneg hA]
      _ ≤ _ := by gcongr
  have h3 : Cc * ((1 + x) * ν) ≤ Cc / k * ((1 + x) * vp) := by
    have hν' : ν ≤ vp / k := by rw [le_div_iff₀ hk]; linarith
    calc Cc * ((1 + x) * ν) ≤ Cc * ((1 + x) * (vp / k)) := by gcongr
      _ = Cc / k * ((1 + x) * vp) := by ring
  have h4 : (K₄ + A + A * K₄) * vp ≤ (K₄ + A + A * K₄) * ((1 + x) * vp) := by
    have : vp ≤ (1 + x) * vp := by nlinarith
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have h5 : (K₄ + A + A * K₄ + Cc / k) * ((1 + x) * vp) =
      (K₄ + A + A * K₄) * ((1 + x) * vp) + Cc / k * ((1 + x) * vp) := by ring
  have h6 : w + (A * vp + |qt|) + (A * (K₄ * vp) + |qt1|) =
      (K₄ * vp - (K₄ * vp - w)) + (K₄ + A + A * K₄) * vp - K₄ * vp + (|qt| + |qt1|) := by
    ring
  linarith

end ReactionDiffusionLib.LV
