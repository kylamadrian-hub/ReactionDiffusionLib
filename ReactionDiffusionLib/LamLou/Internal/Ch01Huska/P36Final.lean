/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.P36Sum

/-!
# The boundary weak Harnack inequality at one scale (internal)

`p36_final`: from the Whitney sum `total_bound` (for every `ε > 0`), letting `ε → 0` and taking
`q`-th roots, `r^{−(N+2)/q} ‖v‖_{L^q(Q_r(X₁))} ≤ K₀ (24 (h₀ + C)(CL + 1)/h₀)^{1/q} v(Y)` with
`K₀ = 1/(c₀ g^{219} g'^A)`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.p36_final`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Huska

open MeasureTheory Set Filter TauCeti TauCeti.PDE Metric ReactionDiffusionLib.ParabolicEmbedding
open ReactionDiffusionLib.LamLou.Internal.Ch01KS
open scoped ENNReal Topology RealInnerProductSpace

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- **The estimate at one scale.** -/
theorem p36_final {Ω : Set 𝔼} {κ lam Λ : ℝ} {ω : ℝ → ℝ} {r r₀ K L : ℝ} {X₀ : 𝔼 × ℝ}
    {a : 𝔼 × ℝ → Matrix (Fin n) (Fin n) ℝ} {b p : 𝔼 × ℝ → 𝔼} {c p0 v : 𝔼 × ℝ → ℝ}
    (hs : P36Scale Ω r₀ K L r X₀.1) (h : P36Hyp Ω κ lam Λ ω r X₀ a b p c p0 v)
    {g g' c₀ h₀ C q CL Ap : ℝ} {A : ℕ} (hg0 : 0 < g) (hg1 : g ≤ 1) (hg'0 : 0 < g')
    (hc₀ : 0 < c₀) (hh₀ : 1 ≤ h₀) (hC : 0 < C) (hq : 0 < q) (hCL : 0 ≤ CL)
    (hratio : (g⁻¹ ^ 32) ^ q ≤ 3 / 2) {Y : 𝔼 × ℝ}
    (hY : Y ∈ (Ω ∩ ball X₀.1 r) ×ˢ Ioo (X₀.2 - r ^ 2) X₀.2)
    (hlayer : ∀ δ : ℝ, 0 < δ →
      volume (bdryLayer Ω X₀.1 (2 * r) δ) ≤ ENNReal.ofReal (CL * (δ / r) * r ^ n))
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
    (hAp : 0 < Ap) (hAp1 : 1 ≤ Ap) (hAp2 : 44 * √(n : ℝ) ≤ Ap) (hAp3 : Ap ≤ 8 * 4 ^ A)
    (hAp4 : 64 * h₀ ≤ Ap ^ 2) :
    ENNReal.ofReal (r ^ (-((n : ℝ) + 2) / q)) *
        eLpNorm v (ENNReal.ofReal q)
          (volume.restrict ((Ω ∩ ball X₀.1 r) ×ˢ Ioo (X₀.2 - 3 * r ^ 2) (X₀.2 - 2 * r ^ 2))) ≤
      ENNReal.ofReal (1 / (c₀ * g ^ 219 * g' ^ A) *
        (4 * ((h₀ + C) / h₀) * (6 * (CL + 1))) ^ (1 / q) * v Y) := by
  have hr := hs.hr
  have hh₀0 : 0 < h₀ := by linarith
  set S := (Ω ∩ ball X₀.1 r) ×ˢ Ioo (X₀.2 - 3 * r ^ 2) (X₀.2 - 2 * r ^ 2) with hS
  have hY0 : 0 ≤ v Y := by
    refine h.hv0 Y ⟨⟨hY.1.1, ball_subset_ball (by linarith) hY.1.2⟩, ?_, hY.2.2⟩
    have e : (4 * r) ^ 2 = 16 * r ^ 2 := by ring
    have : 0 < r ^ 2 := by positivity
    rw [e]; linarith [hY.2.1]
  set den := c₀ * g ^ 219 * g' ^ A with hden
  have hden0 : 0 < den := by positivity
  set K₀ := 1 / den with hK₀
  have hK₀0 : 0 < K₀ := by positivity
  set B := 4 * ((h₀ + C) / h₀) * (6 * CL) with hB
  have hB0 : 0 ≤ B := by positivity
  set I := ∫⁻ z in S, ENNReal.ofReal (v z ^ q) with hI
  -- the bound for each `ε`
  have hε : ∀ ε : ℝ, 0 < ε → I ≤ ENNReal.ofReal (B * r ^ (n + 2) * (K₀ * (v Y + ε)) ^ q) := by
    intro ε hε
    have := total_bound hs h hg0 hg1 hg'0 hc₀ hh₀ hC hCL hratio hY0 hlayer htrans hce hAp hAp1
      hAp2 hAp3 hAp4 hε
    refine this.trans (le_of_eq ?_)
    congr 1
    rw [hB, hK₀, ← hden]
    have e : (v Y + ε) / den = 1 / den * (v Y + ε) := by ring
    rw [e]
    ring
  -- `ε → 0`
  have hcont : Continuous fun ε : ℝ =>
      ENNReal.ofReal (B * r ^ (n + 2) * (K₀ * (v Y + |ε|)) ^ q) := by
    refine ENNReal.continuous_ofReal.comp ?_
    refine continuous_const.mul ?_
    exact (Real.continuous_rpow_const hq.le).comp (continuous_const.mul
      (continuous_const.add continuous_abs))
  have hlim : I ≤ ENNReal.ofReal (B * r ^ (n + 2) * (K₀ * v Y) ^ q) := by
    have h1 := hcont.tendsto 0
    simp only [abs_zero, add_zero] at h1
    refine ge_of_tendsto (h1.mono_left (nhdsWithin_le_nhds (s := Ioi 0))) ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε'
    rw [abs_of_pos hε']
    exact hε ε hε'
  -- the `L^q` norm
  have hSm : MeasurableSet S := ((hs.hΩo.inter isOpen_ball).measurableSet).prod measurableSet_Ioo
  have hSD : S ⊆ closure ((Ω ∩ ball X₀.1 (4 * r)) ×ˢ Ioo (X₀.2 - (4 * r) ^ 2) X₀.2) := by
    intro z hz
    refine subset_closure ⟨⟨hz.1.1, ball_subset_ball (by linarith) hz.1.2⟩, ?_, ?_⟩
    · have e : (4 * r) ^ 2 = 16 * r ^ 2 := by ring
      have : 0 < r ^ 2 := by positivity
      rw [e]; linarith [hz.2.1]
    · have : 0 < r ^ 2 := by positivity
      linarith [hz.2.2]
  have hvm : AEStronglyMeasurable v (volume.restrict S) :=
    (h.hvc.mono hSD).aestronglyMeasurable hSm
  have hS0 : ∀ z ∈ S, 0 ≤ v z := fun z hz => h.v0_closure (hSD hz)
  have heL : eLpNorm v (ENNReal.ofReal q) (volume.restrict S) = I ^ ((1 : ℝ) / q) := by
    have h1 := lintegral_posPart_rpow_eq_eLpNorm (S := S) (h := v) hq hvm
    have h2 : eLpNorm (fun z => max (v z) 0) (ENNReal.ofReal q) (volume.restrict S) =
        eLpNorm v (ENNReal.ofReal q) (volume.restrict S) := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [ae_restrict_mem hSm] with z hz
      exact max_eq_left (hS0 z hz)
    have h3 : ∫⁻ z in S, ENNReal.ofReal (max (v z) 0 ^ q) = I := by
      rw [hI]
      refine setLIntegral_congr_fun hSm fun z hz => ?_
      rw [max_eq_left (hS0 z hz)]
    rw [← h2, ← h1, h3]
  rw [heL]
  set Z := B * r ^ (n + 2) * (K₀ * v Y) ^ q with hZ
  have hZ0 : 0 ≤ Z := by have := Real.rpow_nonneg (mul_nonneg hK₀0.le hY0) q; positivity
  have hq1 : (0 : ℝ) ≤ 1 / q := by positivity
  calc ENNReal.ofReal (r ^ (-((n : ℝ) + 2) / q)) * I ^ ((1 : ℝ) / q)
      ≤ ENNReal.ofReal (r ^ (-((n : ℝ) + 2) / q)) * ENNReal.ofReal Z ^ ((1 : ℝ) / q) := by
        gcongr
    _ = ENNReal.ofReal (r ^ (-((n : ℝ) + 2) / q) * Z ^ ((1 : ℝ) / q)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hZ0 hq1, ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have hrr : r ^ (-((n : ℝ) + 2) / q) * (r ^ (n + 2)) ^ ((1 : ℝ) / q) = 1 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, ← Real.rpow_add hr]
          push_cast
          have : -((n : ℝ) + 2) / q + ((n : ℝ) + 2) * (1 / q) = 0 := by ring
          rw [this, Real.rpow_zero]
        have hKv : ((K₀ * v Y) ^ q) ^ ((1 : ℝ) / q) = K₀ * v Y := by
          rw [← Real.rpow_mul (mul_nonneg hK₀0.le hY0), mul_one_div_cancel hq.ne',
            Real.rpow_one]
        have hZe : r ^ (-((n : ℝ) + 2) / q) * Z ^ ((1 : ℝ) / q) = B ^ ((1 : ℝ) / q) * K₀ * v Y := by
          rw [hZ, Real.mul_rpow (by positivity) (Real.rpow_nonneg (mul_nonneg hK₀0.le hY0) q),
            Real.mul_rpow hB0 (by positivity), hKv]
          calc r ^ (-((n : ℝ) + 2) / q) * (B ^ ((1 : ℝ) / q) * (r ^ (n + 2)) ^ ((1 : ℝ) / q) *
                (K₀ * v Y))
              = B ^ ((1 : ℝ) / q) * (r ^ (-((n : ℝ) + 2) / q) *
                  (r ^ (n + 2)) ^ ((1 : ℝ) / q)) * (K₀ * v Y) := by ring
            _ = B ^ ((1 : ℝ) / q) * K₀ * v Y := by rw [hrr]; ring
        rw [hZe]
        have hBle : B ^ ((1 : ℝ) / q) ≤ (4 * ((h₀ + C) / h₀) * (6 * (CL + 1))) ^ (1 / q) := by
          apply Real.rpow_le_rpow hB0 _ hq1
          rw [hB]
          have : 0 ≤ 4 * ((h₀ + C) / h₀) := by positivity
          nlinarith
        have : 0 ≤ K₀ * v Y := mul_nonneg hK₀0.le hY0
        calc B ^ ((1 : ℝ) / q) * K₀ * v Y = B ^ ((1 : ℝ) / q) * (K₀ * v Y) := by ring
          _ ≤ (4 * ((h₀ + C) / h₀) * (6 * (CL + 1))) ^ (1 / q) * (K₀ * v Y) := by gcongr
          _ = 1 / (c₀ * g ^ 219 * g' ^ A) * (4 * ((h₀ + C) / h₀) * (6 * (CL + 1))) ^ (1 / q) *
                v Y := by rw [hK₀, hden]; ring

end ReactionDiffusionLib.LamLou.Internal.Ch01Huska

end
