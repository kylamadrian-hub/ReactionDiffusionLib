/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.BepBarrier
public import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.LocalWMP

/-!
# Expansion of positivity at the boundary, comparison step (internal)

Let `v ≥ 0` be a strong supersolution (`−v` a strong subsolution with `f = 0`) on
`(Ω ∩ B(z, 2ρ)) × (t₀, T)`, `T = t₀ + 63ρ²/(64N_b)`, with `p · Dv + p⁰ v ≥ 0` on
`(∂Ω ∩ B(z, 2ρ)) × (t₀, T]`. If at the boundary points of `B̄(z, ρ)` the oblique vector points
away from `z` (`⟪x − z, p⟫ ≥ 0`) and `p⁰ ≤ μ ⟪e, p⟫` for a unit vector `e`, and `v ≥ k` on
`B(z, ρ/8)` at time `t₀`, then `v ≥ γ₀ η⁴ k` on `{‖x − z‖² ≤ ρ² (1 − η)}` during
`[t₀ + ρ² (63/64 − η/2)/N_b, T]` (`bep_core`).

Proof: the weighted barrier `Ψ = k 64^{−m} w φ` (`BepBarrier`) is a strong subsolution with
`B Ψ ≤ 0` on the boundary, vanishes outside `B(z, ρ)` for `t ∈ [t₀, T]` and is at most `k` at
time `t₀`; `local_wmp` applied to `Ψ − v` gives `Ψ ≤ v`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.bep_core`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Huska

open MeasureTheory Set Filter TauCeti TauCeti.PDE Metric ReactionDiffusionLib.ParabolicEmbedding
open ReactionDiffusionLib.LamLou.Internal.Ch01KS
open scoped ENNReal Topology RealInnerProductSpace

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

theorem continuousOn_bS (z : 𝔼) {ρ t₀ Nb : ℝ} (hρ : ρ ≠ 0) {S : Set (𝔼 × ℝ)}
    (hS : ∀ X ∈ S, 0 < bE ρ t₀ Nb (1 / 8) X.2) :
    ContinuousOn (fun X : 𝔼 × ℝ => bS z ρ t₀ Nb (1 / 8) X.1 X.2) S := by
  have hEc : Continuous fun X : 𝔼 × ℝ => bE ρ t₀ Nb (1 / 8) X.2 := by unfold bE; fun_prop
  unfold bS
  exact (by fun_prop : Continuous fun X : 𝔼 × ℝ => ‖X.1 - z‖ ^ 2).continuousOn.div
    (continuousOn_const.mul hEc.continuousOn) fun X hX => by
      have := hS X hX; positivity

theorem continuousOn_bepF (z e : 𝔼) {μ K ρ t₀ Nb : ℝ} (hρ : ρ ≠ 0) (m : ℕ)
    {S : Set (𝔼 × ℝ)} (hS : ∀ X ∈ S, 0 < bE ρ t₀ Nb (1 / 8) X.2) :
    ContinuousOn (bepF z e μ K ρ t₀ Nb m) S :=
  (continuous_bepW z e μ K ρ t₀).continuousOn.mul (continuousOn_barrier_family z hρ m hS).1

theorem continuousOn_bepD (z e : 𝔼) {μ K ρ t₀ Nb : ℝ} (hρ : ρ ≠ 0) (m : ℕ)
    {S : Set (𝔼 × ℝ)} (hS : ∀ X ∈ S, 0 < bE ρ t₀ Nb (1 / 8) X.2) :
    ContinuousOn (bepD z e μ K ρ t₀ Nb m) S := by
  have hEc : Continuous fun X : 𝔼 × ℝ => bE ρ t₀ Nb (1 / 8) X.2 := by unfold bE; fun_prop
  have hEi : ContinuousOn (fun X : 𝔼 × ℝ => (bE ρ t₀ Nb (1 / 8) X.2)⁻¹) S :=
    hEc.continuousOn.inv₀ fun X hX => (hS X hX).ne'
  have hP3 : ContinuousOn (fun X : 𝔼 × ℝ => pp 3 (1 - bS z ρ t₀ Nb (1 / 8) X.1 X.2)) S :=
    (continuous_pp 3).comp_continuousOn (continuousOn_const.sub (continuousOn_bS z hρ hS))
  have hw := (continuous_bepW z e μ K ρ t₀).continuousOn (s := S)
  have hi1 : Continuous fun X : 𝔼 × ℝ => innerSL ℝ (X.1 - z) :=
    (innerSL ℝ).continuous.comp (continuous_fst.sub continuous_const)
  unfold bepD
  refine ContinuousOn.sub ?_ ?_
  · exact (hw.mul ((((continuousOn_const.mul (hEi.pow _)).mul hP3).div_const _))).smul
      hi1.continuousOn
  · exact ((hw.mul continuousOn_const).mul (continuousOn_barrier_family z hρ m hS).1).smul
      continuousOn_const

/-- **Expansion of positivity at the boundary** (comparison step). -/
theorem bep_core (hN : 0 < n) {lam Λ μ : ℝ} (hlam : 0 < lam) (hΛ : 0 ≤ Λ) (hμ : 0 ≤ μ) :
    ∃ Nb : ℝ, 1 ≤ Nb ∧ ∃ γ₀ : ℝ, 0 < γ₀ ∧
      ∀ (Ω : Set 𝔼) (z e : 𝔼) (ρ t₀ k η : ℝ) (a : 𝔼 × ℝ → Matrix (Fin n) (Fin n) ℝ)
        (b p : 𝔼 × ℝ → 𝔼) (c p0 v : 𝔼 × ℝ → ℝ) (Dv : 𝔼 × ℝ → 𝔼 →L[ℝ] ℝ),
      IsSmoothBoundedDomain Ω → 0 < ρ → ρ ≤ 1 → ‖e‖ = 1 → 0 ≤ k → 0 < η → η ≤ 1 →
      CoeffBdOn ((Ω ∩ ball z (2 * ρ)) ×ˢ Ioo t₀ (t₀ + ρ ^ 2 * (63 / 64) / Nb)) lam Λ a b c →
      (∀ X ∈ (frontier Ω ∩ ball z (2 * ρ)) ×ˢ Ioc t₀ (t₀ + ρ ^ 2 * (63 / 64) / Nb),
        0 < inner ℝ (p X) (-inwardUnitNormal Ω X.1) ∧ 0 ≤ p0 X) →
      (∀ X ∈ (frontier Ω ∩ closedBall z ρ) ×ˢ Ioc t₀ (t₀ + ρ ^ 2 * (63 / 64) / Nb),
        0 ≤ ⟪X.1 - z, p X⟫ ∧ p0 X ≤ μ * ⟪e, p X⟫) →
      ContinuousOn v (closure (Ω ∩ ball z (2 * ρ)) ×ˢ Icc t₀ (t₀ + ρ ^ 2 * (63 / 64) / Nb)) →
      (∀ X ∈ closure (Ω ∩ ball z (2 * ρ)) ×ˢ Icc t₀ (t₀ + ρ ^ 2 * (63 / 64) / Nb), 0 ≤ v X) →
      (∀ Q' : Set (𝔼 × ℝ), IsOpen Q' → IsCompact (closure Q') →
        closure Q' ⊆ (Ω ∩ ball z (2 * ρ)) ×ˢ Ioo t₀ (t₀ + ρ ^ 2 * (63 / 64) / Nb) →
        LamLou.IsParabolicStrongSubsolution ((n : ℝ) + 1) Q' a b c (fun _ => 0)
          (fun X => -v X)) →
      ContinuousOn Dv (closure (Ω ∩ ball z (2 * ρ)) ×ˢ Ioc t₀ (t₀ + ρ ^ 2 * (63 / 64) / Nb)) →
      (∀ X ∈ (Ω ∩ ball z (2 * ρ)) ×ˢ Ioc t₀ (t₀ + ρ ^ 2 * (63 / 64) / Nb),
        HasFDerivAt (fun y => v (y, X.2)) (Dv X) X.1) →
      (∀ X ∈ (frontier Ω ∩ ball z (2 * ρ)) ×ˢ Ioc t₀ (t₀ + ρ ^ 2 * (63 / 64) / Nb),
        0 ≤ Dv X (p X) + p0 X * v X) →
      (∀ x ∈ closure (Ω ∩ ball z (2 * ρ)), ‖x - z‖ < ρ / 8 → k ≤ v (x, t₀)) →
      ∀ x ∈ closure (Ω ∩ ball z (2 * ρ)), ‖x - z‖ ^ 2 ≤ ρ ^ 2 * (1 - η) →
      ∀ t ∈ Icc (t₀ + ρ ^ 2 * (63 / 64 - η / 2) / Nb) (t₀ + ρ ^ 2 * (63 / 64) / Nb),
        γ₀ * η ^ 4 * k ≤ v (x, t) := by
  set ΛA := bepΛ n Λ μ with hΛA
  have hΛA0 : 0 ≤ ΛA := by rw [hΛA, bepΛ]; positivity
  set Nb : ℝ := 8 * (n * ΛA + 2 * ΛA * 1) + 1 with hNb
  have hNb1 : 1 ≤ Nb := by
    have : 0 ≤ 8 * (n * ΛA + 2 * ΛA * 1) := by positivity
    rw [hNb]; linarith
  have hNb0 : 0 < Nb := by linarith
  set σ : ℝ := min (1 / 2) (24 * lam / (4 * Nb + 8 * (n * ΛA + 2 * ΛA * 1))) with hσ
  have hσ0 : 0 < σ := lt_min (by norm_num) (by positivity)
  set m : ℕ := ⌈5 / σ⌉₊ with hm
  have hmσ : 5 ≤ (m : ℝ) * σ := by
    have := Nat.le_ceil (5 / σ)
    rw [div_le_iff₀ hσ0] at this
    exact this
  set K : ℝ := μ * Λ + Λ with hK
  have hK0 : 0 ≤ K := by positivity
  set γ₀ : ℝ := (1 / 64) ^ m * Real.exp (-K - 2 * μ) / 16 with hγ₀
  refine ⟨Nb, hNb1, γ₀, by positivity, ?_⟩
  intro Ω z e ρ t₀ k η a b p c p0 v Dv hΩ hρ hρ1 he hk hη hη1 hco hobl hgeo hvc hv0 hsub hDc
    hDd hBv hinit x hx hxz2 t ht
  set T : ℝ := t₀ + ρ ^ 2 * (63 / 64) / Nb with hT
  set G : Set 𝔼 := ball z (2 * ρ) with hG
  set U : Set 𝔼 := Ω ∩ G with hU
  have hρ0 : ρ ≠ 0 := hρ.ne'
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have hTt₀ : t₀ ≤ T := by
    have : 0 ≤ ρ ^ 2 * (63 / 64) / Nb := by positivity
    linarith
  -- `E` on `[t₀, T]`
  have hEform : ∀ s : ℝ, bE ρ t₀ Nb (1 / 8) s = Nb * (s - t₀) / ρ ^ 2 + 1 / 64 := by
    intro s; simp only [bE]; norm_num
  have hEpos : ∀ s, t₀ ≤ s → 1 / 64 ≤ bE ρ t₀ Nb (1 / 8) s := by
    intro s hs; rw [hEform]
    have : 0 ≤ Nb * (s - t₀) / ρ ^ 2 := by
      apply div_nonneg (mul_nonneg hNb0.le (by linarith)) hρ2.le
    linarith
  have hEle : ∀ s, s ≤ T → bE ρ t₀ Nb (1 / 8) s ≤ 1 := by
    intro s hs; rw [hEform]
    have h1 : Nb * (s - t₀) ≤ ρ ^ 2 * (63 / 64) := by
      have : s - t₀ ≤ ρ ^ 2 * (63 / 64) / Nb := by linarith
      rw [le_div_iff₀ hNb0] at this; linarith
    have : Nb * (s - t₀) / ρ ^ 2 ≤ 63 / 64 := by
      rw [div_le_iff₀ hρ2]; linarith
    linarith
  have hEp : ∀ X : 𝔼 × ℝ, t₀ ≤ X.2 → 0 < bE ρ t₀ Nb (1 / 8) X.2 := fun X hX =>
    lt_of_lt_of_le (by norm_num) (hEpos X.2 hX)
  -- outside `B(z, ρ)` the barrier vanishes
  have hbig : ∀ X : 𝔼 × ℝ, t₀ ≤ X.2 → X.2 ≤ T → ρ ≤ ‖X.1 - z‖ →
      1 ≤ bS z ρ t₀ Nb (1 / 8) X.1 X.2 := by
    intro X h1 h2 h3
    have hE1 := hEle X.2 h2
    have hE0 := hEp X h1
    simp only [bS]
    rw [le_div_iff₀ (mul_pos hρ2 hE0), one_mul]
    have : ρ ^ 2 ≤ ‖X.1 - z‖ ^ 2 := pow_le_pow_left₀ hρ.le h3 2
    have := mul_le_of_le_one_right hρ2.le hE1
    linarith
  set C : ℝ := k * (1 / 64) ^ m with hC
  have hC0 : 0 ≤ C := by positivity
  set u : 𝔼 × ℝ → ℝ := fun X => C * bepF z e μ K ρ t₀ Nb m X - v X with hu
  set Du : 𝔼 × ℝ → 𝔼 →L[ℝ] ℝ := fun X => C • bepD z e μ K ρ t₀ Nb m X - Dv X with hDu
  have hUclT : closure U ×ˢ Icc t₀ T ⊆ {X : 𝔼 × ℝ | t₀ ≤ X.2} := fun X hX => hX.2.1
  -- the comparison
  have hle := local_wmp hN hΩ isOpen_ball (τ := t₀) (T := T) hlam (u := u) (Du := Du)
    (p := p) (p0 := p0) hco
    (((continuousOn_bepF z e hρ0 m (fun X hX => hEp X (hUclT hX))).const_smul C).sub hvc)
    (by
      intro Q' hQ'o hQ'c hQ'sub
      obtain ⟨vt, vx, vxx, hWv, hv⟩ := hsub Q' hQ'o hQ'c hQ'sub
      have hQ'U : Q' ⊆ U ×ˢ Ioo t₀ T := subset_closure.trans hQ'sub
      have hWΨ := isW21pSobolev_bep (p := (n : ℝ) + 1) z e (μ := μ) (K := K) hρ0 m hQ'o hQ'c
        subset_closure (fun X hX => hEp X (hQ'sub hX).2.1.le)
      have hW := isW21pSobolev_add (isW21pSobolev_const_mul C hWΨ) hWv
      unfold LamLou.IsParabolicStrongSubsolution
      refine ⟨fun X => C * bepT z e μ K ρ t₀ Nb m X + vt X,
        fun i X => C * bepX z e μ K ρ t₀ Nb m i X + vx i X,
        fun i j X => C * bepXX z e μ K ρ t₀ Nb m i j X + vxx i j X, ?_, ?_⟩
      · have e1 : (fun X => ((u X : ℝ) : ℂ)) =
            fun X => ((C * bepF z e μ K ρ t₀ Nb m X + -v X : ℝ) : ℂ) := by
          funext X; simp only [hu]; ring_nf
        rw [e1]; exact hW
      · filter_upwards [hv, ae_restrict_mem hQ'o.measurableSet] with X hX hXQ
        have hXU := hQ'U hXQ
        have hbd := hco.hbd X hXU
        have hop := bep_op_nonpos (z := z) (e := e) (μ := μ) (K := K) (m := m) (X := X)
          (A := a X) (bv := b X) (cc := c X) hlam hρ hρ1 hΛ hμ le_rfl he
          (hEp X hXU.2.1.le) ((hEle X.2 hXU.2.2.le).trans (by norm_num)) (hco.hell X hXU)
          hbd.1 hbd.2.1 hbd.2.2 le_rfl hmσ
        have e1 : ∑ i, ∑ j, a X i j * (C * bepXX z e μ K ρ t₀ Nb m i j X + vxx i j X) =
            C * ∑ i, ∑ j, a X i j * bepXX z e μ K ρ t₀ Nb m i j X +
              ∑ i, ∑ j, a X i j * vxx i j X := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        have e2 : ∑ i, b X i * (C * bepX z e μ K ρ t₀ Nb m i X + vx i X) =
            C * ∑ i, b X i * bepX z e μ K ρ t₀ Nb m i X + ∑ i, b X i * vx i X := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        have hid : (C * bepT z e μ K ρ t₀ Nb m X + vt X) -
            ∑ i, ∑ j, a X i j * (C * bepXX z e μ K ρ t₀ Nb m i j X + vxx i j X) -
            ∑ i, b X i * (C * bepX z e μ K ρ t₀ Nb m i X + vx i X) - c X * u X =
            C * (bepT z e μ K ρ t₀ Nb m X - ∑ i, ∑ l, a X i l * bepXX z e μ K ρ t₀ Nb m i l X -
              ∑ i, b X i * bepX z e μ K ρ t₀ Nb m i X - c X * bepF z e μ K ρ t₀ Nb m X) +
            (vt X - ∑ i, ∑ j, a X i j * vxx i j X - ∑ i, b X i * vx i X - c X * -v X) := by
          rw [e1, e2]; simp only [hu]; ring
        rw [hid]
        have := mul_nonpos_of_nonneg_of_nonpos hC0 hop
        linarith)
    (((continuousOn_bepD z e hρ0 m (S := closure U ×ˢ Ioc t₀ T)
      (fun X hX => hEp X hX.2.1.le)).const_smul C).sub hDc)
    (by
      intro X hX
      exact ((hasFDerivAt_bepF z e hρ0 m (hEp X hX.2.1.le)).const_smul C).sub (hDd X hX))
    (by
      intro X hX
      have hXt := hX.2
      have hBv' := hBv X hX
      have hΨ : bepD z e μ K ρ t₀ Nb m X (p X) + p0 X * bepF z e μ K ρ t₀ Nb m X ≤ 0 := by
        by_cases hXρ : ‖X.1 - z‖ ≤ ρ
        · have hg := hgeo X ⟨⟨hX.1.1, by rw [mem_closedBall, dist_eq_norm]; exact hXρ⟩, hXt⟩
          exact bep_bdry_nonpos z e m (hEp X hXt.1.le) hg.1 hg.2
        · obtain ⟨h1, h2⟩ := bep_eq_zero_of_one_le z e μ K ρ t₀ Nb m
            (hbig X hXt.1.le hXt.2 (le_of_not_ge hXρ))
          simp [h1, h2]
      simp only [hDu, hu, sub_apply, smul_apply, smul_eq_mul]
      have h1 := mul_nonpos_of_nonneg_of_nonpos hC0 hΨ
      have h2 : C * (bepD z e μ K ρ t₀ Nb m X (p X) + p0 X * bepF z e μ K ρ t₀ Nb m X) -
          (Dv X (p X) + p0 X * v X) = C * bepD z e μ K ρ t₀ Nb m X (p X) - Dv X (p X) +
          p0 X * (C * bepF z e μ K ρ t₀ Nb m X - v X) := by ring
      linarith)
    hobl
    (by
      intro x' hx'
      simp only [hu]
      have hv0' := hv0 (x', t₀) ⟨hx', le_rfl, hTt₀⟩
      by_cases hxz : ‖x' - z‖ < ρ / 8
      · have hk' := hinit x' hx' hxz
        have hb : C * bepF z e μ K ρ t₀ Nb m (x', t₀) ≤ k := by
          have hEt : bE ρ t₀ Nb (1 / 8) t₀ = 1 / 64 := by rw [hEform]; simp
          have hw1 : bepW z e μ K ρ t₀ (x', t₀) ≤ 1 := by
            unfold bepW
            rw [Real.exp_le_one_iff]
            simp only [sub_self, mul_zero]
            have : -‖x' - z‖ ≤ ⟪e, x' - z⟫ := by
              have := abs_real_inner_le_norm e (x' - z)
              rw [he, one_mul] at this
              linarith [neg_abs_le ⟪e, x' - z⟫]
            have h2 : 0 ≤ ⟪e, x' - z⟫ + ρ := by linarith
            have := mul_nonneg hμ h2
            linarith
          have hpp : pp 4 (1 - bS z ρ t₀ Nb (1 / 8) x' t₀) ≤ 1 := by
            have hs0 : 0 ≤ bS z ρ t₀ Nb (1 / 8) x' t₀ := by
              simp only [bS, hEt]; positivity
            simp only [pp]
            exact pow_le_one₀ (le_max_right _ _) (max_le (by linarith) zero_le_one)
          have hw0 : 0 ≤ bepW z e μ K ρ t₀ (x', t₀) := (Real.exp_pos _).le
          have hpp0 : 0 ≤ pp 4 (1 - bS z ρ t₀ Nb (1 / 8) x' t₀) := by unfold pp; positivity
          simp only [hC, bepF, barrier, hEt]
          have e4 : (1 / 64 : ℝ) ^ m * ((1 / 64 : ℝ)⁻¹ ^ m) = 1 := by
            rw [← mul_pow]; norm_num
          calc k * (1 / 64) ^ m * (bepW z e μ K ρ t₀ (x', t₀) *
                ((1 / 64 : ℝ)⁻¹ ^ m * pp 4 (1 - bS z ρ t₀ Nb (1 / 8) x' t₀)))
              = k * (bepW z e μ K ρ t₀ (x', t₀) * pp 4 (1 - bS z ρ t₀ Nb (1 / 8) x' t₀)) *
                ((1 / 64 : ℝ) ^ m * ((1 / 64 : ℝ)⁻¹ ^ m)) := by ring
            _ ≤ k * (1 * 1) * 1 := by
                rw [e4]; gcongr
            _ = k := by ring
        linarith
      · push Not at hxz
        have hs : 1 ≤ bS z ρ t₀ Nb (1 / 8) x' t₀ := by
          have hEt : bE ρ t₀ Nb (1 / 8) t₀ = 1 / 64 := by rw [hEform]; simp
          simp only [bS, hEt]
          rw [le_div_iff₀ (by positivity), one_mul]
          have := pow_le_pow_left₀ (by positivity) hxz 2
          linarith [show (ρ / 8) ^ 2 = ρ ^ 2 * (1 / 64) by ring]
        obtain ⟨h1, -⟩ := bep_eq_zero_of_one_le z e μ K ρ t₀ Nb m (X := (x', t₀)) hs
        rw [h1, mul_zero, zero_sub]; linarith)
    (by
      intro x' hx' hxG t' ht'
      simp only [hu]
      have hxz : ρ ≤ ‖x' - z‖ := by
        simp only [mem_ball, dist_eq_norm, not_lt] at hxG; linarith
      obtain ⟨h1, -⟩ := bep_eq_zero_of_one_le z e μ K ρ t₀ Nb m
        (hbig (x', t') ht'.1 ht'.2 hxz)
      rw [h1, mul_zero, zero_sub]
      linarith [hv0 (x', t') ⟨hx', ht'⟩])
  have hη2 : 0 ≤ ρ ^ 2 * (63 / 64 - η / 2) / Nb := by
    apply div_nonneg (mul_nonneg hρ2.le (by linarith)) hNb0.le
  have htt₀ : t₀ ≤ t := by linarith [ht.1]
  have hfin := hle x hx t ⟨htt₀, ht.2⟩
  simp only [hu] at hfin
  set E := bE ρ t₀ Nb (1 / 8) t with hEdef
  have hE1 : E ≤ 1 := hEle t ht.2
  have hE0 : 0 < E := hEp (x, t) htt₀
  have hEη : 1 - η / 2 ≤ E := by
    rw [hEdef, hEform]
    have h1 : ρ ^ 2 * (63 / 64 - η / 2) ≤ Nb * (t - t₀) := by
      have : ρ ^ 2 * (63 / 64 - η / 2) / Nb ≤ t - t₀ := by linarith [ht.1]
      rwa [div_le_iff₀ hNb0, mul_comm (t - t₀)] at this
    have : 63 / 64 - η / 2 ≤ Nb * (t - t₀) / ρ ^ 2 := by
      rw [le_div_iff₀ hρ2]; linarith
    linarith
  have hbS : bS z ρ t₀ Nb (1 / 8) x t ≤ 1 - η / 2 := by
    simp only [bS, ← hEdef]
    rw [div_le_iff₀ (mul_pos hρ2 hE0)]
    have h1 : ρ ^ 2 * (1 - η) ≤ ρ ^ 2 * ((1 - η / 2) * (1 - η / 2)) := by
      apply mul_le_mul_of_nonneg_left _ hρ2.le
      linarith [sq_nonneg η, show (1 - η / 2) * (1 - η / 2) = 1 - η + η ^ 2 / 4 by ring]
    have h2 : ρ ^ 2 * ((1 - η / 2) * (1 - η / 2)) ≤ (1 - η / 2) * (ρ ^ 2 * E) := by
      have h0 : 0 ≤ 1 - η / 2 := by linarith
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hEη hρ2.le) h0
      linarith
    linarith
  have hpp : (η / 2) ^ 4 ≤ pp 4 (1 - bS z ρ t₀ Nb (1 / 8) x t) := by
    rw [pp_eq_pow (by linarith)]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 4
  have hEm : 1 ≤ E⁻¹ ^ m := one_le_pow₀ ((one_le_inv₀ hE0).mpr hE1)
  have hw : Real.exp (-K - 2 * μ) ≤ bepW z e μ K ρ t₀ (x, t) := by
    unfold bepW
    apply Real.exp_le_exp.mpr
    simp only
    have hρ21 : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ.le hρ1
    have h1 : t - t₀ ≤ 1 := by
      have : ρ ^ 2 * (63 / 64) / Nb ≤ 1 := by
        rw [div_le_iff₀ hNb0]; linarith
      linarith [ht.2]
    have h2 : ⟪e, x - z⟫ ≤ ρ := by
      have h3 := real_inner_le_norm e (x - z)
      rw [he, one_mul] at h3
      have h4 : ‖x - z‖ ^ 2 ≤ ρ ^ 2 :=
        hxz2.trans (mul_le_of_le_one_right hρ2.le (by linarith))
      have h5 : ‖x - z‖ ≤ ρ := (pow_le_pow_iff_left₀ (norm_nonneg _) hρ.le two_ne_zero).1 h4
      linarith
    have h6 : K * (t - t₀) ≤ K := mul_le_of_le_one_right hK0 h1
    have h7 : μ * (⟪e, x - z⟫ + ρ) ≤ μ * 2 := mul_le_mul_of_nonneg_left (by linarith) hμ
    linarith
  have hlow : γ₀ * η ^ 4 * k ≤ C * bepF z e μ K ρ t₀ Nb m (x, t) := by
    simp only [hC, bepF, barrier, ← hEdef, hγ₀]
    calc (1 / 64) ^ m * Real.exp (-K - 2 * μ) / 16 * η ^ 4 * k
        = k * (1 / 64) ^ m * (Real.exp (-K - 2 * μ) * (1 * (η / 2) ^ 4)) := by ring
      _ ≤ k * (1 / 64) ^ m * (bepW z e μ K ρ t₀ (x, t) *
            (E⁻¹ ^ m * pp 4 (1 - bS z ρ t₀ Nb (1 / 8) x t))) := by
          have : 0 ≤ bepW z e μ K ρ t₀ (x, t) := (Real.exp_pos _).le
          gcongr
  linarith

end ReactionDiffusionLib.LamLou.Internal.Ch01Huska

end
