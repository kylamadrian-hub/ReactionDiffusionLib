/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.BdryContact

/-!
# The local maximum principle on `F × (t₁, t₁ + ρ²]` for classical subsolutions (internal)

The analogue of `Ch01KS.classical_lmp` on a compact set `F ⊆ B̄_ρ(c)` in place of the ball, with
the lateral exclusion condition of `domain_abp` for the localized function
`v = cutoffV c ρ t₁ j u` and every admissible level `m` (an upper bound of `v` with
`η₀ u(x, t) ≤ m`). At a point `(x, t)` where the cutoff `(s ζ²)^{j+1}` is at least `η₀ > 0`:
`u(x, t) ≤ C (ρ^{−(n+2)/q} (∫_O (u⁺)^q)^{1/q} + ρ^{n/(n+1)} (∫_O (g⁺)^{n+1})^{1/(n+1)})`,
`q = (n + 1)/(j + 1)`, `O = interior F × (t₁, t₁ + ρ²]`, with `C` depending only on
`n, λ, Λ, R₀, j, L, η₀` (`ρ ≤ R₀`, `R' ≤ L ρ`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.bdry_classical_lmp`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Huska

open Filter Function InnerProductSpace Matrix Metric MeasureTheory Set Topology TauCeti TauCeti.PDE
  ReactionDiffusionLib.LamLou.Internal.Ch01KS
open scoped ENNReal Gradient RealInnerProductSpace

variable {n : ℕ}

/-- **The local maximum principle on `F × (t₁, t₁ + ρ²]` for classical subsolutions.** -/
theorem bdry_classical_lmp (hn : 0 < n) {lam Λ R₀ L η₀ : ℝ} (hlam : 0 < lam) (hR₀ : 0 < R₀)
    (hL : 0 < L) (hη₀ : 0 < η₀) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ρ R' t₁ : ℝ) (c : EuclideanSpace ℝ (Fin n))
      (F : Set (EuclideanSpace ℝ (Fin n))) (u g cc : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
      (a : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ)
      (b : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
      (x : EuclideanSpace ℝ (Fin n)) (t : ℝ),
      0 < ρ → ρ ≤ R₀ → ρ ≤ R' → R' ≤ L * ρ → IsCompact F → F ⊆ closedBall c ρ →
      ContDiff ℝ 2 (uncurry u) →
      (∀ z ∈ ball c ρ ×ˢ Ioc t₁ (t₁ + ρ ^ 2), ∀ ξ : EuclideanSpace ℝ (Fin n),
        lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, a z.1 z.2 i k * ξ i * ξ k) →
      (∀ z ∈ ball c ρ ×ˢ Ioc t₁ (t₁ + ρ ^ 2),
        (∀ i k, |a z.1 z.2 i k| ≤ Λ) ∧ ‖b z.1 z.2‖ ≤ Λ ∧ |cc z.1 z.2| ≤ Λ) →
      (∀ z ∈ interior F ×ˢ Ioc t₁ (t₁ + ρ ^ 2), deriv (u z.1) z.2 -
        ∑ i, ∑ k, a z.1 z.2 i k * fderiv ℝ (fderiv ℝ (fun x => u x z.2)) z.1
          (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) -
        ∑ i, b z.1 z.2 i * fderiv ℝ (fun x => u x z.2) z.1 (EuclideanSpace.single i 1) -
        cc z.1 z.2 * u z.1 z.2 ≤ g z.1 z.2) →
      x ∈ F → t ∈ Icc t₁ (t₁ + ρ ^ 2) →
      η₀ ≤ ((t - t₁) / ρ ^ 2 * (1 - ‖x - c‖ ^ 2 / ρ ^ 2) ^ 2) ^ (j + 1) →
      (∀ m : ℝ, η₀ * u x t ≤ m → (∀ z ∈ F ×ˢ Icc t₁ (t₁ + ρ ^ 2),
          cutoffV c ρ t₁ j u z.1 z.2 ≤ m) →
        ∀ y ∈ F, y ∉ interior F → ∀ τ ∈ Ioc t₁ (t₁ + ρ ^ 2),
        ∀ ξ : EuclideanSpace ℝ (Fin n), ‖ξ‖ < m / (8 * R') →
        m / 8 < cutoffV c ρ t₁ j u y τ →
        (∀ y' ∈ F, cutoffV c ρ t₁ j u y' τ ≤ cutoffV c ρ t₁ j u y τ + ⟪ξ, y' - y⟫) → False) →
      ENNReal.ofReal (u x t) ≤ ENNReal.ofReal C *
        (ENNReal.ofReal (ρ ^ (-((n : ℝ) + 2) / (((n : ℝ) + 1) / (j + 1)))) *
            (∫⁻ z in interior F ×ˢ Ioc t₁ (t₁ + ρ ^ 2),
              ENNReal.ofReal (max (u z.1 z.2) 0 ^ (((n : ℝ) + 1) / (j + 1)))) ^
              ((1 : ℝ) / (((n : ℝ) + 1) / (j + 1))) +
          ENNReal.ofReal (ρ ^ ((n : ℝ) / (n + 1))) *
            (∫⁻ z in interior F ×ˢ Ioc t₁ (t₁ + ρ ^ 2),
              ENNReal.ofReal (max (g z.1 z.2) 0 ^ (n + 1))) ^ ((1 : ℝ) / (n + 1))) := by
  set q : ℝ := ((n : ℝ) + 1) / (j + 1) with hq
  have hq0 : 0 < q := by positivity
  set Λ' : ℝ := max lam (∑ _i : Fin n, ∑ _j : Fin n, Λ) + |Λ| * R₀ + |Λ| * R₀ ^ 2 with hΛ'
  set A := bdryA n j Λ' with hA
  have hΛ'0 : 0 ≤ Λ' := by
    have := le_max_left lam (∑ _i : Fin n, ∑ _j : Fin n, Λ)
    have : 0 ≤ |Λ| := abs_nonneg _
    positivity
  have hA0 : 0 ≤ A := by simp only [hA, bdryA]; positivity
  set C₀ := domainAbpC n lam * L ^ n with hC₀
  have hC₀0 : 0 < C₀ := mul_pos (domainAbpC_pos hlam) (by positivity)
  set D₀ : ℝ := 2 * (2 ^ (n + 1) * C₀) with hD₀
  have hD₀0 : 0 < D₀ := by positivity
  set κ : ℝ := η₀⁻¹ with hκ
  have hκ0 : 0 < κ := by positivity
  set C : ℝ := κ * (D₀ ^ ((1 : ℝ) / (n + 1)) + (D₀ * A ^ (n + 1)) ^ ((1 : ℝ) / q)) + 1 with hC
  have hC1 : 0 < D₀ ^ ((1 : ℝ) / (n + 1)) := Real.rpow_pos_of_pos hD₀0 _
  have hC2 : 0 ≤ (D₀ * A ^ (n + 1)) ^ ((1 : ℝ) / q) := Real.rpow_nonneg (by positivity) _
  refine ⟨C, by positivity, ?_⟩
  intro ρ R' t₁ c F u g cc a b x t hρ hρR₀ hρR hRL hFc hF hu hell hbd hpde hxF ht hη hexcl
  rcases le_or_gt (u x t) 0 with hux | hux
  · rw [ENNReal.ofReal_eq_zero.mpr hux]; exact zero_le
  set v := cutoffV c ρ t₁ j u with hv
  set O := interior F ×ˢ Ioc t₁ (t₁ + ρ ^ 2) with hO
  set Cyl := F ×ˢ Icc t₁ (t₁ + ρ ^ 2) with hCyl
  have hCc : IsCompact Cyl := hFc.prod isCompact_Icc
  have hCne : Cyl.Nonempty := ⟨(x, t), hxF, ht⟩
  have hvc : ContinuousOn (uncurry v) Cyl := (contDiff_cutoffV j hu).continuous.continuousOn
  obtain ⟨zs, hzs, hmaxOn⟩ := hCc.exists_isMaxOn hCne hvc
  have hmax : ∀ z ∈ Cyl, v z.1 z.2 ≤ v zs.1 zs.2 := fun z hz => hmaxOn hz
  set M := v zs.1 zs.2 with hM
  have hvx : η₀ * u x t ≤ M := by
    have h1 := hmax (x, t) ⟨hxF, ht⟩
    simp only at h1
    rw [show v x t = _ from cutoffV_eq j u x t] at h1
    exact (mul_le_mul_of_nonneg_right hη hux.le).trans h1
  have hMpos : 0 < M := lt_of_lt_of_le (by positivity) hvx
  have huM : u x t ≤ κ * M := by
    rw [hκ, inv_mul_eq_div, le_div_iff₀ hη₀]
    linarith
  have hΛR : max lam (∑ _i : Fin n, ∑ _j : Fin n, Λ) + Λ * ρ + Λ * ρ ^ 2 ≤ Λ' := by
    have h1 : Λ * ρ ≤ |Λ| * R₀ :=
      (mul_le_mul_of_nonneg_right (le_abs_self Λ) hρ.le).trans
        (mul_le_mul_of_nonneg_left hρR₀ (abs_nonneg _))
    have h2 : Λ * ρ ^ 2 ≤ |Λ| * R₀ ^ 2 :=
      (mul_le_mul_of_nonneg_right (le_abs_self Λ) (by positivity)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ.le hρR₀ 2) (abs_nonneg _))
    simp only [hΛ']
    linarith
  have habp := domain_abp_step hn hlam hρ hρR j hFc hF hΛR hu hell hbd hpde hzs hmax hMpos
    (fun y hy hyi τ hτ ξ hξ hv8 hcon => hexcl M hvx hmax y hy hyi τ hτ ξ hξ hv8 hcon)
  set Ig := ∫⁻ z in O, ENNReal.ofReal (max (g z.1 z.2) 0 ^ (n + 1)) with hIg
  set Iu := ∫⁻ z in O, ENNReal.ofReal (max (u z.1 z.2) 0 ^ q) with hIu
  have hRa : 0 < ρ ^ (-((n : ℝ) + 2) / q) := Real.rpow_pos_of_pos hρ _
  have hRb : 0 < ρ ^ ((n : ℝ) / (n + 1)) := Real.rpow_pos_of_pos hρ _
  by_cases htop : Ig = ⊤ ∨ Iu = ⊤
  · have hCpos : ENNReal.ofReal C ≠ 0 := by
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
    rcases htop with h | h
    · rw [h, ENNReal.top_rpow_of_pos (by positivity),
        ENNReal.mul_top (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hRb), add_top,
        ENNReal.mul_top hCpos]
      exact le_top
    · rw [h, ENNReal.top_rpow_of_pos (by positivity),
        ENNReal.mul_top (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hRa), top_add,
        ENNReal.mul_top hCpos]
      exact le_top
  simp only [not_or] at htop
  obtain ⟨hIgt, hIut⟩ := htop
  set ig := Ig.toReal with hig
  set iu := Iu.toReal with hiu
  have hig0 : 0 ≤ ig := ENNReal.toReal_nonneg
  have hiu0 : 0 ≤ iu := ENNReal.toReal_nonneg
  have hIg' : Ig = ENNReal.ofReal ig := (ENNReal.ofReal_toReal hIgt).symm
  have hIu' : Iu = ENNReal.ofReal iu := (ENNReal.ofReal_toReal hIut).symm
  set E : ℝ := (A / ρ ^ 2) ^ (n + 1) with hE
  set P : ℝ := M ^ ((j : ℝ) / (j + 1) * (n + 1)) with hP
  have hK1 : (A / ρ ^ 2 * M ^ ((j : ℝ) / (j + 1))) ^ (n + 1) = E * P := by
    rw [mul_pow, hE, hP, ← Real.rpow_natCast (M ^ ((j : ℝ) / (j + 1))),
      ← Real.rpow_mul hMpos.le]
    push_cast; ring_nf
  have hE0 : 0 ≤ E := by positivity
  have hP0 : 0 ≤ P := Real.rpow_nonneg hMpos.le _
  set D : ℝ := C₀ * ρ ^ n * 2 ^ (n + 1) with hD
  have hD0 : 0 ≤ D := by positivity
  have hR'n : domainAbpC n lam * R' ^ n ≤ C₀ * ρ ^ n := by
    rw [hC₀, mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hρ.le.trans hρR) hRL n)
      (domainAbpC_pos hlam).le
  have hreal : M ^ (n + 1) ≤ D * (ig + E * P * iu) := by
    rw [hIg', hIu', hK1] at habp
    have h2 : (2 : ℝ≥0∞) ^ (n + 1) = ENNReal.ofReal (2 ^ (n + 1)) := by
      rw [ENNReal.ofReal_pow (by norm_num)]; simp
    have hcpos : 0 ≤ domainAbpC n lam * R' ^ n := by
      have := domainAbpC_pos (n := n) hlam
      have : 0 < R' := hρ.trans_le hρR
      positivity
    rw [h2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hig0 (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hcpos] at habp
    have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp habp
    calc M ^ (n + 1) ≤ domainAbpC n lam * R' ^ n * (2 ^ (n + 1) * (ig + E * P * iu)) := by
          simpa [mul_assoc] using this
      _ ≤ C₀ * ρ ^ n * (2 ^ (n + 1) * (ig + E * P * iu)) :=
          mul_le_mul_of_nonneg_right hR'n (by positivity)
      _ = D * (ig + E * P * iu) := by rw [hD]; ring
  have habs := le_add_rpow_of_pow_le hMpos.le hD0 hE0 hig0 hiu0 hreal
  have e1 : (2 * D * ig) ^ ((1 : ℝ) / (n + 1)) =
      D₀ ^ ((1 : ℝ) / (n + 1)) * ρ ^ ((n : ℝ) / (n + 1)) * ig ^ ((1 : ℝ) / (n + 1)) := by
    have : 2 * D * ig = D₀ * ρ ^ n * ig := by rw [hD, hD₀]; ring
    rw [this, Real.mul_rpow (by positivity) hig0, Real.mul_rpow hD₀0.le (by positivity),
      ← Real.rpow_natCast ρ n, ← Real.rpow_mul hρ.le]
    congr 3
    field_simp
  have e2 : (2 * D * E * iu) ^ ((1 : ℝ) / q) =
      (D₀ * A ^ (n + 1)) ^ ((1 : ℝ) / q) * ρ ^ (-((n : ℝ) + 2) / q) *
        iu ^ ((1 : ℝ) / q) := by
    have hRpow : ρ ^ n * (1 / (ρ ^ 2) ^ (n + 1)) = ρ ^ (-((n : ℝ) + 2)) := by
      have h1 : ρ ^ (-((n : ℝ) + 2)) = 1 / ρ ^ (n + 2) := by
        rw [Real.rpow_neg hρ.le, show ((n : ℝ) + 2) = ((n + 2 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast, one_div]
      rw [h1]
      field_simp
      ring
    have : 2 * D * E * iu = D₀ * A ^ (n + 1) * ρ ^ (-((n : ℝ) + 2)) * iu := by
      rw [← hRpow, hD, hD₀, hE, div_pow]
      ring
    rw [this, Real.mul_rpow (by positivity) hiu0,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hρ.le _), ← Real.rpow_mul hρ.le]
    congr 3
    ring
  rw [e1, e2, mul_assoc, mul_assoc] at habs
  have hfin : u x t ≤ C * (ρ ^ (-((n : ℝ) + 2) / q) * iu ^ ((1 : ℝ) / q) +
      ρ ^ ((n : ℝ) / (n + 1)) * ig ^ ((1 : ℝ) / (n + 1))) := by
    set X := ρ ^ (-((n : ℝ) + 2) / q) * iu ^ ((1 : ℝ) / q) with hXdef
    set Y := ρ ^ ((n : ℝ) / (n + 1)) * ig ^ ((1 : ℝ) / (n + 1)) with hYdef
    set d₀ := D₀ ^ ((1 : ℝ) / (n + 1))
    set d₁ := (D₀ * A ^ (n + 1)) ^ ((1 : ℝ) / q)
    have hX : 0 ≤ X := mul_nonneg hRa.le (Real.rpow_nonneg hiu0 _)
    have hY : 0 ≤ Y := mul_nonneg hRb.le (Real.rpow_nonneg hig0 _)
    have hk0 : 0 ≤ κ * d₀ := mul_nonneg hκ0.le hC1.le
    have hk1 : 0 ≤ κ * d₁ := mul_nonneg hκ0.le hC2
    have hCe : C = κ * d₀ + κ * d₁ + 1 := by rw [hC]; ring
    calc u x t ≤ κ * M := huM
      _ ≤ κ * (d₀ * Y + d₁ * X) := mul_le_mul_of_nonneg_left habs hκ0.le
      _ = (κ * d₀) * Y + (κ * d₁) * X := by ring
      _ ≤ C * Y + C * X := by
          rw [hCe]
          exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) hY)
            (mul_le_mul_of_nonneg_right (by linarith) hX)
      _ = C * (X + Y) := by ring
  rw [hIu', hIg', ENNReal.ofReal_rpow_of_nonneg hiu0 (by positivity),
    ENNReal.ofReal_rpow_of_nonneg hig0 (by positivity),
    ← ENNReal.ofReal_mul hRa.le, ← ENNReal.ofReal_mul hRb.le,
    ← ENNReal.ofReal_add (mul_nonneg hRa.le (Real.rpow_nonneg hiu0 _))
      (mul_nonneg hRb.le (Real.rpow_nonneg hig0 _)),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hfin

end ReactionDiffusionLib.LamLou.Internal.Ch01Huska

end
