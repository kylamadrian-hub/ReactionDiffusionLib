/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.HeatKernelDuhamel.GaussianExpMoments
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Right-tail asymptotics for the linear equation `ψ_t − ψ_xx = (1−a)ψ`

For `ψ₀` bounded, nonnegative, measurable with tail `ψ₀(x) = x^q e^{−λx}` (`x ≥ x₀`), the
solution `ψ = e^{(1−a)t} G(t) ∗ ψ₀` of `ψ_t − ψ_xx = (1−a)ψ` satisfies
`ψ(t,x) ∼ (x − 2λt)^q e^{−λ(x − c_λ t)}`, `c_λ = λ + (1−a)/λ`, uniformly on `x ≥ (2λ+δ)t`
(`heatConv_rightTail_asymptotics`). This is the analytic core of Lemma B.1 of É. Bouin, K.-Y. Lam,
C.-H. Wu, *Logarithmic corrections and interacting fronts in shifting environments and competition
systems*, arXiv:2610.26702 (credited to these authors; it improves K.-Y. Lam, C.-H. Wu, Lemma 2.3,
arXiv:2509.11521); the lemma itself
is `linearHeat_rightTail_asymptotics` (module `LinearRightTailRepresentation`).

Proof: completing the square turns the normalised quantity into `ȳ^{−q} ∫ G(t, z − ȳ) ζ(z) dz`
with `ȳ = x − 2λt`, `ζ(z) = e^{λz} ψ₀(z)` (`linearHeat_eq_completeSquare`). We then bound
`|ȳ^{−q} ζ(z) − 1|` pointwise by `η` near `z = ȳ` and by an exponential weight `e^{c|z−ȳ|}` times a
factor `e^{−κρȳ}` far away (`ha_ptwise`), and integrate using the exact Gaussian moment
`∫ G(t,w) e^{cw} dw = e^{c²t}` (`integral_heatKernel_sub_mul_exp`, module `GaussianExpMoments`).
-/

public section

namespace ReactionDiffusionLib.LamWu

open Set Filter Topology MeasureTheory Heat

/-- In the tail, `ζ(z) = e^{λz} ψ₀(z) = z^q`. -/
private lemma ha_zeta_tail {q lam x₀ : ℝ} {ψ₀ : ℝ → ℝ}
    (htail : ∀ x, x₀ ≤ x → ψ₀ x = x ^ q * Real.exp (-(lam * x))) {z : ℝ} (hz : x₀ ≤ z) :
    Real.exp (lam * z) * ψ₀ z = z ^ q := by
  rw [htail z hz, Real.exp_neg, mul_left_comm, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]

/-- For `u ≥ 1/2`: `u^q ≤ 2^{|q|} e^{|q||u−1|}`. -/
private lemma ha_rpow_le {q u : ℝ} (hu : 1 / 2 ≤ u) :
    u ^ q ≤ 2 ^ |q| * Real.exp (|q| * |u - 1|) := by
  have hu0 : 0 < u := by linarith
  have h2p : 1 ≤ (2:ℝ) ^ |q| := Real.one_le_rpow (by norm_num) (abs_nonneg q)
  have he : 1 ≤ Real.exp (|q| * |u - 1|) := Real.one_le_exp (by positivity)
  rcases le_or_gt 0 q with hq | hq
  · have h1 : u ^ q ≤ Real.exp (|q| * |u - 1|) := by
      rw [Real.rpow_def_of_pos hu0]
      apply Real.exp_le_exp.2
      have hl := Real.log_le_sub_one_of_pos hu0
      have : q * (u - 1) ≤ |q| * |u - 1| := by rw [← abs_mul]; exact le_abs_self _
      nlinarith
    nlinarith
  · have h1 : u ^ q ≤ (1 / 2) ^ q := Real.rpow_le_rpow_of_nonpos (by norm_num) hu hq.le
    have h2 : ((1:ℝ) / 2) ^ q = 2 ^ |q| := by
      rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), abs_of_neg hq]
    nlinarith

/-- Pointwise bound on `b^{−q} ζ(z) − 1`. -/
private lemma ha_ptwise {q lam x₀ M η ρ κ b : ℝ} {ψ₀ : ℝ → ℝ} (hx₀ : 1 ≤ x₀) (hM : ∀ x, ψ₀ x ≤ M)
    (hnn : ∀ x, 0 ≤ ψ₀ x) (htail : ∀ x, x₀ ≤ x → ψ₀ x = x ^ q * Real.exp (-(lam * x)))
    (hlam : 0 < lam) (hη : 0 ≤ η) (hρ1 : ρ ≤ 1 / 2)
    (hρ : ∀ u, |u - 1| ≤ ρ → |u ^ q - 1| ≤ η) (hκ : 0 ≤ κ) (hb : 1 ≤ b) (hbx : x₀ ≤ b / 2)
    (z : ℝ) :
    |b ^ (-q) * (Real.exp (lam * z) * ψ₀ z) - 1| ≤
      η + (Real.exp (lam * x₀) * M + 2 ^ |q| + 3) * b ^ |q| * Real.exp (-(κ * ρ * b)) *
        Real.exp ((κ + |q| / b) * |z - b|) := by
  set K := Real.exp (lam * x₀) * M + 2 ^ |q| + 3 with hK
  have hb0 : 0 < b := by linarith
  have hM0 : 0 ≤ M := (hnn 0).trans (hM 0)
  have hbp : 1 ≤ b ^ |q| := Real.one_le_rpow hb (abs_nonneg q)
  have h2p : 1 ≤ (2:ℝ) ^ |q| := Real.one_le_rpow (by norm_num) (abs_nonneg q)
  have hA : 0 ≤ Real.exp (lam * x₀) * M := mul_nonneg (Real.exp_pos _).le hM0
  have hK1 : 0 ≤ K := by rw [hK]; linarith
  have hE : 0 ≤ K * b ^ |q| * Real.exp (-(κ * ρ * b)) * Real.exp ((κ + |q| / b) * |z - b|) := by
    have := Real.exp_pos (-(κ * ρ * b))
    have := Real.exp_pos ((κ + |q| / b) * |z - b|)
    positivity
  have hdiv : |z / b - 1| = |z - b| / b := by
    rw [show z / b - 1 = (z - b) / b by field_simp, abs_div, abs_of_pos hb0]
  rcases le_or_gt |z - b| (ρ * b) with hzb | hzb
  · have hz1 : b / 2 ≤ z := by
      have := (abs_le.1 hzb).1; nlinarith
    have hz0 : 0 ≤ z := by linarith
    rw [ha_zeta_tail htail (hbx.trans hz1), Real.rpow_neg hb0.le, inv_mul_eq_div,
      ← Real.div_rpow hz0 hb0.le]
    have : |z / b - 1| ≤ ρ := by rw [hdiv, div_le_iff₀ hb0]; exact hzb
    linarith [hρ _ this]
  · set e := Real.exp (|q| / b * |z - b|) with he
    have he1 : 1 ≤ e := Real.one_le_exp (by positivity)
    have hee : e ≤ Real.exp (-(κ * ρ * b)) * Real.exp ((κ + |q| / b) * |z - b|) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      have := mul_le_mul_of_nonneg_left hzb.le hκ
      nlinarith
    have hKe : 1 * (K * e) ≤ b ^ |q| * (K * e) :=
      mul_le_mul_of_nonneg_right hbp (by positivity)
    suffices hs : |b ^ (-q) * (Real.exp (lam * z) * ψ₀ z) - 1| ≤ K * b ^ |q| * e by
      have := mul_le_mul_of_nonneg_left hee (by positivity : 0 ≤ K * b ^ |q|)
      nlinarith
    rcases le_or_gt (b / 2) z with hz1 | hz1
    · have hz0 : 0 ≤ z := by linarith
      rw [ha_zeta_tail htail (hbx.trans hz1), Real.rpow_neg hb0.le, inv_mul_eq_div,
        ← Real.div_rpow hz0 hb0.le]
      have hu : 1 / 2 ≤ z / b := by rw [le_div_iff₀ hb0]; linarith
      have h1 := ha_rpow_le (q := q) hu
      rw [hdiv, show |q| * (|z - b| / b) = |q| / b * |z - b| by ring] at h1
      have h0 : 0 ≤ (z / b) ^ q := Real.rpow_nonneg (by positivity) _
      rw [abs_le]; constructor <;> nlinarith
    · have hζ0 : 0 ≤ Real.exp (lam * z) * ψ₀ z := mul_nonneg (Real.exp_pos _).le (hnn z)
      have hbq : 0 < b ^ q := Real.rpow_pos_of_pos hb0 q
      have hζ : Real.exp (lam * z) * ψ₀ z ≤ Real.exp (lam * x₀) * M + 1 + b ^ q := by
        rcases lt_or_ge z x₀ with hzx | hzx
        · have : Real.exp (lam * z) * ψ₀ z ≤ Real.exp (lam * x₀) * M :=
            mul_le_mul (Real.exp_le_exp.2 (by nlinarith)) (hM z) (hnn z) (Real.exp_pos _).le
          linarith
        · rw [ha_zeta_tail htail hzx]
          rcases le_or_gt 0 q with hq | hq
          · have := Real.rpow_le_rpow (by linarith) (by linarith : z ≤ b) hq
            linarith
          · have := Real.rpow_le_one_of_one_le_of_nonpos (hx₀.trans hzx) hq.le
            linarith
      have hbn : 0 < b ^ (-q) := Real.rpow_pos_of_pos hb0 _
      have hbnq : b ^ (-q) * b ^ q = 1 := by
        rw [Real.rpow_neg hb0.le, inv_mul_cancel₀ hbq.ne']
      have hbnp : b ^ (-q) ≤ b ^ |q| := Real.rpow_le_rpow_of_exponent_le hb (neg_le_abs q)
      have h3 : b ^ (-q) * (Real.exp (lam * z) * ψ₀ z) ≤
          b ^ (-q) * (Real.exp (lam * x₀) * M + 1) + 1 := by
        have := mul_le_mul_of_nonneg_left hζ hbn.le
        nlinarith
      have h4 : b ^ (-q) * (Real.exp (lam * x₀) * M + 1) ≤
          b ^ |q| * (Real.exp (lam * x₀) * M + 1) :=
        mul_le_mul_of_nonneg_right hbnp (by linarith)
      have h5 : 0 ≤ b ^ (-q) * (Real.exp (lam * z) * ψ₀ z) := mul_nonneg hbn.le hζ0
      have h6 : K * b ^ |q| * 1 ≤ K * b ^ |q| * e := mul_le_mul_of_nonneg_left he1 (by positivity)
      have h7 : (Real.exp (lam * x₀) * M + 1) * b ^ |q| ≤ K * b ^ |q| :=
        mul_le_mul_of_nonneg_right (by rw [hK]; linarith) (by positivity)
      rw [abs_le]; constructor <;> nlinarith


/-- Integral estimate for fixed `t` and `b = x − 2λt`. -/
private lemma ha_core {q lam x₀ M η ρ κ b t : ℝ} {ψ₀ : ℝ → ℝ} (hx₀ : 1 ≤ x₀) (hmeas : Measurable ψ₀)
    (hM : ∀ x, ψ₀ x ≤ M) (hnn : ∀ x, 0 ≤ ψ₀ x)
    (htail : ∀ x, x₀ ≤ x → ψ₀ x = x ^ q * Real.exp (-(lam * x)))
    (hlam : 0 < lam) (hη : 0 ≤ η) (hρ1 : ρ ≤ 1 / 2)
    (hρ : ∀ u, |u - 1| ≤ ρ → |u ^ q - 1| ≤ η) (hκ : 0 ≤ κ) (hb : 1 ≤ b) (hbx : x₀ ≤ b / 2)
    (ht : 0 < t) (hqb : |q| / b ≤ κ) (htb : 8 * κ * t ≤ ρ * b) :
    |b ^ (-q) * (∫ z, heatKernel t (z - b) * (Real.exp (lam * z) * ψ₀ z)) - 1| ≤
      η + 2 * (Real.exp (lam * x₀) * M + 2 ^ |q| + 3) *
        (b ^ |q| * Real.exp (-(κ * ρ / 2) * b)) := by
  set K := Real.exp (lam * x₀) * M + 2 ^ |q| + 3 with hK
  set c := κ + |q| / b with hc
  set D := K * b ^ |q| * Real.exp (-(κ * ρ * b)) with hD
  have hb0 : 0 < b := by linarith
  have hM0 : 0 ≤ M := (hnn 0).trans (hM 0)
  have h2p : 1 ≤ (2:ℝ) ^ |q| := Real.one_le_rpow (by norm_num) (abs_nonneg q)
  have hA : 0 ≤ Real.exp (lam * x₀) * M := mul_nonneg (Real.exp_pos _).le hM0
  have hK1 : 0 ≤ K := by rw [hK]; linarith
  have hc0 : 0 ≤ c := by positivity
  have hD0 : 0 ≤ D := by
    have := Real.exp_pos (-(κ * ρ * b))
    have : 0 ≤ b ^ |q| := Real.rpow_nonneg hb0.le _
    positivity
  have hGc : Continuous fun z => heatKernel t (z - b) :=
    (continuous_heatKernel t).comp (continuous_id.sub continuous_const)
  have hint : Integrable (fun z => heatKernel t (z - b) * (Real.exp (lam * z) * ψ₀ z)) := by
    refine ((integrable_heatKernel_sub_mul_exp ht b lam).const_mul
        (M * Real.exp (lam * b))).mono' ?_ ?_
    · exact hGc.aestronglyMeasurable.mul
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
          hmeas.aestronglyMeasurable)
    · refine Eventually.of_forall fun z => ?_
      have hG := heatKernel_nonneg t (z - b)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hG
        (mul_nonneg (Real.exp_pos _).le (hnn z)))]
      have hsplit : Real.exp (lam * z) = Real.exp (lam * b) * Real.exp (lam * (z - b)) := by
        rw [← Real.exp_add]; ring_nf
      rw [hsplit]
      have e1 := Real.exp_pos (lam * b)
      have e2 := Real.exp_pos (lam * (z - b))
      calc heatKernel t (z - b) * (Real.exp (lam * b) * Real.exp (lam * (z - b)) * ψ₀ z)
          ≤ heatKernel t (z - b) * (Real.exp (lam * b) * Real.exp (lam * (z - b)) * M) := by
            gcongr; exact hM z
        _ = M * Real.exp (lam * b) * (heatKernel t (z - b) * Real.exp (lam * (z - b))) := by ring
  have hkey : b ^ (-q) * (∫ z, heatKernel t (z - b) * (Real.exp (lam * z) * ψ₀ z)) - 1 =
      ∫ z, heatKernel t (z - b) * (b ^ (-q) * (Real.exp (lam * z) * ψ₀ z) - 1) := by
    have h1 := (integral_sub_right_eq_self (heatKernel t) b).trans (integral_heatKernel ht)
    calc b ^ (-q) * (∫ z, heatKernel t (z - b) * (Real.exp (lam * z) * ψ₀ z)) - 1
        = b ^ (-q) * (∫ z, heatKernel t (z - b) * (Real.exp (lam * z) * ψ₀ z)) -
            ∫ z, heatKernel t (z - b) := by rw [h1]
      _ = ∫ z, heatKernel t (z - b) * (b ^ (-q) * (Real.exp (lam * z) * ψ₀ z) - 1) := by
          rw [← integral_const_mul,
              ← integral_sub (hint.const_mul _) ((integrable_heatKernel ht).comp_sub_right b)]
          congr 1; funext z; ring
  have hint2 := integrable_heatKernel_sub_mul_exp_abs ht b c hc0
  rw [hkey]
  calc |∫ z, heatKernel t (z - b) * (b ^ (-q) * (Real.exp (lam * z) * ψ₀ z) - 1)|
      ≤ ∫ z, |heatKernel t (z - b) * (b ^ (-q) * (Real.exp (lam * z) * ψ₀ z) - 1)| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ z, (η * heatKernel t (z - b) + D * (heatKernel t (z - b) * Real.exp (c * |z - b|))) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun z => abs_nonneg _)
          ((((integrable_heatKernel ht).comp_sub_right b).const_mul η).add (hint2.const_mul D))
          (Eventually.of_forall fun z => ?_)
        have hp := ha_ptwise (κ := κ) hx₀ hM hnn htail hlam hη hρ1 hρ hκ hb hbx z
        have hG := heatKernel_nonneg t (z - b)
        simp only; rw [abs_mul, abs_of_nonneg hG]
        calc heatKernel t (z - b) * |b ^ (-q) * (Real.exp (lam * z) * ψ₀ z) - 1|
            ≤ heatKernel t (z - b) * (η + D * Real.exp (c * |z - b|)) :=
              mul_le_mul_of_nonneg_left hp hG
          _ = _ := by ring
    _ = η + D * ∫ z, heatKernel t (z - b) * Real.exp (c * |z - b|) := by
        rw [integral_add (((integrable_heatKernel ht).comp_sub_right b).const_mul η)
            (hint2.const_mul D),
          integral_const_mul, integral_const_mul,
              (integral_sub_right_eq_self (heatKernel t) b).trans (integral_heatKernel ht), mul_one]
    _ ≤ η + D * (2 * Real.exp (c ^ 2 * t)) := by
        gcongr; exact integral_heatKernel_sub_mul_exp_abs_le ht b c hc0
    _ ≤ η + 2 * K * (b ^ |q| * Real.exp (-(κ * ρ / 2) * b)) := by
        have hcle : c ≤ 2 * κ := by rw [hc]; linarith
        have hc2 : c ^ 2 * t ≤ κ * ρ / 2 * b := by
          have : c ^ 2 ≤ (2 * κ) ^ 2 := pow_le_pow_left₀ hc0 hcle 2
          have h8 := mul_le_mul_of_nonneg_left htb hκ
          nlinarith
        have hexp : Real.exp (-(κ * ρ * b)) * Real.exp (c ^ 2 * t) ≤
            Real.exp (-(κ * ρ / 2) * b) := by
          rw [← Real.exp_add]; apply Real.exp_le_exp.2; linarith
        have : 0 ≤ K * b ^ |q| := mul_nonneg hK1 (Real.rpow_nonneg hb0.le _)
        have := mul_le_mul_of_nonneg_left hexp this
        rw [hD]
        nlinarith

/-- Uniform estimate: for all large `b` and all `t > 0` with `δ t ≤ b`. -/
private lemma ha_uniform (q lam x₀ : ℝ) (ψ₀ : ℝ → ℝ) (hlam : 0 < lam) (hx₀ : 1 ≤ x₀)
    (hmeas : Measurable ψ₀) (hnn : ∀ x, 0 ≤ ψ₀ x) (hbdd : BddAbove (range ψ₀))
    (htail : ∀ x, x₀ ≤ x → ψ₀ x = x ^ q * Real.exp (-(lam * x)))
    (δ : ℝ) (hδ : 0 < δ) (ε : ℝ) (hε : 0 < ε) :
    ∃ B, ∀ b, B ≤ b → ∀ t, 0 < t → δ * t ≤ b →
      |b ^ (-q) * (∫ z, heatKernel t (z - b) * (Real.exp (lam * z) * ψ₀ z)) - 1| ≤ ε := by
  obtain ⟨M, hM⟩ := hbdd
  have hM' : ∀ x, ψ₀ x ≤ M := fun x => hM ⟨x, rfl⟩
  have hη : 0 < ε / 2 := by linarith
  have hcont := Real.continuousAt_rpow_const 1 q (Or.inl one_ne_zero)
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨ρ₀, hρ₀, hρ₀'⟩ := hcont (ε / 2) hη
  set ρ := min (ρ₀ / 2) (1 / 2) with hρdef
  have hρ0 : 0 < ρ := lt_min (by linarith) (by norm_num)
  have hρ1 : ρ ≤ 1 / 2 := min_le_right _ _
  have hρ : ∀ u, |u - 1| ≤ ρ → |u ^ q - 1| ≤ ε / 2 := by
    intro u hu
    have h1 : dist u 1 < ρ₀ := by
      rw [Real.dist_eq]; have := min_le_left (ρ₀ / 2) (1 / 2); linarith
    have := hρ₀' h1
    rw [Real.dist_eq, Real.one_rpow] at this
    exact this.le
  set κ := ρ * δ / 8 with hκdef
  have hκ : 0 < κ := by positivity
  set K := Real.exp (lam * x₀) * M + 2 ^ |q| + 3 with hK
  have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero |q| (κ * ρ / 2)
    (by positivity)).const_mul (2 * K)
  rw [mul_zero] at hlim
  obtain ⟨B, hB⟩ := eventually_atTop.1 (hlim.eventually (Iic_mem_nhds hη))
  refine ⟨max B (max 1 (max (2 * x₀) (|q| / κ))), fun b hb t ht htb => ?_⟩
  have hbB : B ≤ b := le_trans (le_max_left _ _) hb
  have hb1 : 1 ≤ b := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hb
  have hb2 : 2 * x₀ ≤ b :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hb
  have hb3 : |q| / κ ≤ b :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hb
  have hb0 : 0 < b := by linarith
  have hqb : |q| / b ≤ κ := by
    rw [div_le_iff₀ hb0]; rw [div_le_iff₀ hκ] at hb3; linarith
  have htb' : 8 * κ * t ≤ ρ * b := by
    rw [hκdef]
    have := mul_le_mul_of_nonneg_left htb hρ0.le
    nlinarith
  have hc := ha_core hx₀ hmeas hM' hnn htail hlam hη.le hρ1 hρ hκ.le hb1 (by linarith) ht hqb htb'
  have hBb := hB b hbB
  linarith

/-- Completing the square: the quantity of Lemma B.1 equals `ȳ^{−q} ∫ G(t, z − ȳ) ζ(z) dz`. -/
lemma linearHeat_eq_completeSquare (a q lam x t : ℝ) (ψ₀ : ℝ → ℝ) (hlam : 0 < lam) (ht : 0 < t) :
    (x - 2 * lam * t) ^ (-q) * Real.exp (lam * (x - (lam + (1 - a) / lam) * t)) *
        (Real.exp ((1 - a) * t) * ∫ z, Real.exp (-((x - z) ^ 2) / (4 * t)) /
          Real.sqrt (4 * Real.pi * t) * ψ₀ z) =
      (x - 2 * lam * t) ^ (-q) *
        ∫ z, heatKernel t (z - (x - 2 * lam * t)) * (Real.exp (lam * z) * ψ₀ z) := by
  have hA : ∀ A B C I : ℝ, A * B * (C * I) = A * (B * C * I) := fun _ _ _ _ => by ring
  rw [hA, ← integral_const_mul]
  refine congrArg (fun I => (x - 2 * lam * t) ^ (-q) * I) ?_
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  have h : Real.exp (lam * (x - (lam + (1 - a) / lam) * t)) * Real.exp ((1 - a) * t) *
      Real.exp (-((x - z) ^ 2) / (4 * t)) =
      Real.exp (-((z - (x - 2 * lam * t)) ^ 2) / (4 * t)) * Real.exp (lam * z) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp
    ring
  unfold heatKernel
  calc Real.exp (lam * (x - (lam + (1 - a) / lam) * t)) * Real.exp ((1 - a) * t) *
        (Real.exp (-((x - z) ^ 2) / (4 * t)) / Real.sqrt (4 * Real.pi * t) * ψ₀ z)
      = (Real.exp (lam * (x - (lam + (1 - a) / lam) * t)) * Real.exp ((1 - a) * t) *
          Real.exp (-((x - z) ^ 2) / (4 * t))) / Real.sqrt (4 * Real.pi * t) * ψ₀ z := by ring
    _ = _ := by rw [h]; ring

/-- **Lemma B.1 of Bouin–Lam–Wu (arXiv:2610.26702), core**: right-tail asymptotics of
`ψ = e^{(1−a)t} G(t) ∗ ψ₀`, the bounded solution of `ψ_t − ψ_xx = (1−a)ψ`, for data with tail
`x^q e^{−λx}`. Only the hypotheses used by the proof are listed;
`linearHeat_rightTail_asymptotics` is stated with the full list of the lemma. -/
theorem heatConv_rightTail_asymptotics (a q lam x₀ : ℝ) (ψ₀ : ℝ → ℝ)
    (hlam : 0 < lam) (hx₀ : 1 ≤ x₀) (hmeas : Measurable ψ₀)
    (hnn : ∀ x, 0 ≤ ψ₀ x) (hbdd : BddAbove (range ψ₀))
    (htail : ∀ x, x₀ ≤ x → ψ₀ x = x ^ q * Real.exp (-(lam * x))) :
    ∀ δ > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (2 * lam + δ) * t ≤ x →
      |(x - 2 * lam * t) ^ (-q) * Real.exp (lam * (x - (lam + (1 - a) / lam) * t)) *
          (Real.exp ((1 - a) * t) * ∫ z, Real.exp (-((x - z) ^ 2) / (4 * t)) /
            Real.sqrt (4 * Real.pi * t) * ψ₀ z) - 1| ≤ ε := by
  intro δ hδ ε hε
  obtain ⟨B, hB⟩ := ha_uniform q lam x₀ ψ₀ hlam hx₀ hmeas hnn hbdd htail δ hδ ε hε
  filter_upwards [eventually_ge_atTop (max (B / δ) 1)] with t ht x hx
  have ht0 : 0 < t := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) ht)
  have hBt : B ≤ δ * t := by
    have := le_trans (le_max_left _ _) ht
    rw [div_le_iff₀ hδ] at this; linarith
  have hb : δ * t ≤ x - 2 * lam * t := by nlinarith
  rw [linearHeat_eq_completeSquare a q lam x t ψ₀ hlam ht0]
  exact hB _ (le_trans hBt hb) t ht0 hb

end ReactionDiffusionLib.LamWu
