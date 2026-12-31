/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.BepPoint
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySupersolution
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain

/-!
# The hypotheses of the boundary weak Harnack inequality (internal)

`P36Hyp` bundles the hypotheses of `huska_p36` (Húska 2006, Proposition 3.6) on
`D = (Ω ∩ B(x₀, 4r)) × (t₀ − 16 r², t₀)`. From them, one expansion step of `bep_core` on any
`(Ω ∩ B(z, 2ρ)) × (t, t + 63ρ²/(64N_b)]` with `B(z, 2ρ) ⊆ B(x₀, 4r)` inside the time interval
(`p36_step`); in the interior (`B̄(z, ρ) ∩ ∂Ω = ∅`) its geometric boundary condition is
vacuous. At a boundary point, `bep_point` with `P₀ = p(x', T)` (`p36_bdry`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.P36Hyp`
* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.p36_step`
* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.p36_bdry`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Huska

open MeasureTheory Set Filter TauCeti TauCeti.PDE Metric ReactionDiffusionLib.ParabolicEmbedding
open ReactionDiffusionLib.LamLou.Internal.Ch01KS
open scoped ENNReal Topology RealInnerProductSpace

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- The hypotheses of the boundary weak Harnack inequality at scale `r` and point `X₀`. -/
structure P36Hyp (Ω : Set 𝔼) (κ lam Λ : ℝ) (ω : ℝ → ℝ) (r : ℝ) (X₀ : 𝔼 × ℝ)
    (a : 𝔼 × ℝ → Matrix (Fin n) (Fin n) ℝ) (b p : 𝔼 × ℝ → 𝔼) (c p0 v : 𝔼 × ℝ → ℝ) : Prop where
  hΩ : IsSmoothConnectedDomain Ω
  hκ : 0 < κ
  hlam : 0 < lam
  hr : 0 < r
  hx₀ : X₀.1 ∈ frontier Ω
  hell : ∀ X ∈ (Ω ∩ ball X₀.1 (4 * r)) ×ˢ Ioo (X₀.2 - (4 * r) ^ 2) X₀.2,
    ∀ ξ : 𝔼, lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a X i j * ξ i * ξ j
  hbd : ∀ X ∈ (Ω ∩ ball X₀.1 (4 * r)) ×ˢ Ioo (X₀.2 - (4 * r) ^ 2) X₀.2,
    (∀ i j, |a X i j| ≤ Λ) ∧ ‖b X‖ ≤ Λ ∧ |c X| ≤ Λ
  ham : ∀ i j, AEStronglyMeasurable (fun X => a X i j)
    (volume.restrict ((Ω ∩ ball X₀.1 (4 * r)) ×ˢ Ioo (X₀.2 - (4 * r) ^ 2) X₀.2))
  hbm : ∀ i, AEStronglyMeasurable (fun X => b X i)
    (volume.restrict ((Ω ∩ ball X₀.1 (4 * r)) ×ˢ Ioo (X₀.2 - (4 * r) ^ 2) X₀.2))
  hobl : ∀ X ∈ (frontier Ω ∩ closedBall X₀.1 (4 * r)) ×ˢ Ioo (X₀.2 - (4 * r) ^ 2) X₀.2,
    κ * ‖p X‖ ≤ inner ℝ (p X) (-inwardUnitNormal Ω X.1) ∧ κ ≤ ‖p X‖ ∧
      0 ≤ p0 X ∧ p0 X ≤ Λ * inner ℝ (p X) (-inwardUnitNormal Ω X.1)
  hmod : ∀ X ∈ (frontier Ω ∩ closedBall X₀.1 (4 * r)) ×ˢ Ioo (X₀.2 - (4 * r) ^ 2) X₀.2,
    ∀ Y ∈ (frontier Ω ∩ closedBall X₀.1 (4 * r)) ×ˢ Ioo (X₀.2 - (4 * r) ^ 2) X₀.2,
    ‖p X - p Y‖ ≤ ω (dist X Y) ∧ |p0 X - p0 Y| ≤ ω (dist X Y)
  hvc : ContinuousOn v (closure ((Ω ∩ ball X₀.1 (4 * r)) ×ˢ Ioo (X₀.2 - (4 * r) ^ 2) X₀.2))
  hv0 : ∀ X ∈ (Ω ∩ ball X₀.1 (4 * r)) ×ˢ Ioo (X₀.2 - (4 * r) ^ 2) X₀.2, 0 ≤ v X
  hsub : ∀ Q' : Set (𝔼 × ℝ), IsOpen Q' → IsCompact (closure Q') →
    closure Q' ⊆ (Ω ∩ ball X₀.1 (4 * r)) ×ˢ Ioo (X₀.2 - (4 * r) ^ 2) X₀.2 →
    LamLou.IsParabolicStrongSubsolution ((n : ℝ) + 1) Q' a b c (fun _ => 0) (fun X => -v X)
  hB : LamLou.IsParabolicClassicalBoundarySupersolution (Ω ∩ ball X₀.1 (4 * r))
    (Ioo (X₀.2 - (4 * r) ^ 2) X₀.2) (Ioo (X₀.2 - (4 * r) ^ 2) X₀.2)
    ((frontier Ω ×ˢ univ).indicator p) ((frontier Ω ×ˢ univ).indicator p0) (fun _ => 0) v

theorem P36Hyp.coeff {Ω : Set 𝔼} {κ lam Λ : ℝ} {ω : ℝ → ℝ} {r : ℝ} {X₀ : 𝔼 × ℝ}
    {a : 𝔼 × ℝ → Matrix (Fin n) (Fin n) ℝ} {b p : 𝔼 × ℝ → 𝔼} {c p0 v : 𝔼 × ℝ → ℝ}
    (h : P36Hyp Ω κ lam Λ ω r X₀ a b p c p0 v) :
    CoeffBdOn ((Ω ∩ ball X₀.1 (4 * r)) ×ˢ Ioo (X₀.2 - (4 * r) ^ 2) X₀.2) lam Λ a b c :=
  ⟨h.hell, h.hbd, h.ham, h.hbm⟩

theorem P36Hyp.v0_closure {Ω : Set 𝔼} {κ lam Λ : ℝ} {ω : ℝ → ℝ} {r : ℝ} {X₀ : 𝔼 × ℝ}
    {a : 𝔼 × ℝ → Matrix (Fin n) (Fin n) ℝ} {b p : 𝔼 × ℝ → 𝔼} {c p0 v : 𝔼 × ℝ → ℝ}
    (h : P36Hyp Ω κ lam Λ ω r X₀ a b p c p0 v) {X : 𝔼 × ℝ}
    (hX : X ∈ closure ((Ω ∩ ball X₀.1 (4 * r)) ×ˢ Ioo (X₀.2 - (4 * r) ^ 2) X₀.2)) :
    0 ≤ v X :=
  nonneg_of_mem_closure h.hvc h.hv0 hX

/-- **One expansion step** from the hypotheses of the boundary weak Harnack inequality. -/
theorem p36_step (hN : 0 < n) {lam Λ : ℝ} (hlam : 0 < lam) (hΛ : 0 ≤ Λ) :
    ∃ Nb : ℝ, 1 ≤ Nb ∧ ∃ γ₀ : ℝ, 0 < γ₀ ∧
      ∀ (Ω : Set 𝔼) (κ : ℝ) (ω : ℝ → ℝ) (r : ℝ) (X₀ : 𝔼 × ℝ)
        (a : 𝔼 × ℝ → Matrix (Fin n) (Fin n) ℝ) (b p : 𝔼 × ℝ → 𝔼) (c p0 v : 𝔼 × ℝ → ℝ),
      P36Hyp Ω κ lam Λ ω r X₀ a b p c p0 v →
      ∀ (z e : 𝔼) (ρ t k η : ℝ), 0 < ρ → ρ ≤ 1 → ‖e‖ = 1 → 0 ≤ k → 0 < η → η ≤ 1 →
      ball z (2 * ρ) ⊆ ball X₀.1 (4 * r) → X₀.2 - (4 * r) ^ 2 < t →
      t + ρ ^ 2 * (63 / 64) / Nb < X₀.2 →
      (∀ X ∈ (frontier Ω ∩ closedBall z ρ) ×ˢ Ioc t (t + ρ ^ 2 * (63 / 64) / Nb),
        0 ≤ ⟪X.1 - z, p X⟫ ∧ p0 X ≤ 2 * Λ * ⟪e, p X⟫) →
      (∀ x ∈ closure (Ω ∩ ball z (2 * ρ)), ‖x - z‖ < ρ / 8 → k ≤ v (x, t)) →
      ∀ x ∈ closure (Ω ∩ ball z (2 * ρ)), ‖x - z‖ ^ 2 ≤ ρ ^ 2 * (1 - η) →
      ∀ s ∈ Icc (t + ρ ^ 2 * (63 / 64 - η / 2) / Nb) (t + ρ ^ 2 * (63 / 64) / Nb),
        γ₀ * η ^ 4 * k ≤ v (x, s) := by
  obtain ⟨Nb, hNb1, γ₀, hγ₀, hcore⟩ := bep_core hN hlam hΛ (by positivity : (0 : ℝ) ≤ 2 * Λ)
  refine ⟨Nb, hNb1, γ₀, hγ₀, ?_⟩
  intro Ω κ ω r X₀ a b p c p0 v h z e ρ t k η hρ hρ1 he hk hη hη1 hzB ht0 htT hgeo hinit
  set T := t + ρ ^ 2 * (63 / 64) / Nb with hT
  have hNb0 : 0 < Nb := by linarith
  have htT' : t ≤ T := by
    have : 0 ≤ ρ ^ 2 * (63 / 64) / Nb := by positivity
    linarith
  set D := (Ω ∩ ball X₀.1 (4 * r)) ×ˢ Ioo (X₀.2 - (4 * r) ^ 2) X₀.2 with hD
  set U := Ω ∩ ball z (2 * ρ) with hU
  have hUsub : U ⊆ Ω ∩ ball X₀.1 (4 * r) := inter_subset_inter_right _ hzB
  have hUD : U ×ˢ Ioo t T ⊆ D := prod_mono hUsub (Ioo_subset_Ioo ht0.le htT.le)
  have hclD : closure U ×ˢ Icc t T ⊆ closure D := by
    rw [hD, closure_prod_eq]
    exact prod_mono (closure_mono hUsub)
      ((Icc_subset_Icc ht0.le htT.le).trans (by
        rw [closure_Ioo (by have := h.hr; nlinarith)]))
  obtain ⟨-, Dv, hDc, hDd, hBi⟩ := h.hB
  have hclD' : closure U ×ˢ Ioc t T ⊆ closure (Ω ∩ ball X₀.1 (4 * r)) ×ˢ
      Ioo (X₀.2 - (4 * r) ^ 2) X₀.2 :=
    prod_mono (closure_mono hUsub) (fun s hs => ⟨ht0.trans hs.1, hs.2.trans_lt htT⟩)
  have hΩb : IsSmoothBoundedDomain Ω := (isSmoothConnectedDomain_iff.mp h.hΩ).1
  refine hcore Ω z e ρ t k η a b p c p0 v Dv hΩb hρ hρ1 he hk hη hη1 (h.coeff.mono hUD) ?_ ?_
    (h.hvc.mono hclD) (fun X hX => h.v0_closure (hclD hX))
    (fun Q' hQ'o hQ'c hQ'sub => h.hsub Q' hQ'o hQ'c (hQ'sub.trans hUD)) (hDc.mono hclD')
    (fun X hX => hDd X ⟨hUsub hX.1, ht0.trans hX.2.1, hX.2.2.trans_lt htT⟩) ?_ hinit
  · -- obliqueness on the local boundary piece
    intro X hX
    have hXf : X.1 ∈ frontier Ω := hX.1.1
    have hXB : X.1 ∈ closedBall X₀.1 (4 * r) :=
      ball_subset_closedBall (hzB hX.1.2)
    obtain ⟨h1, h2, h3, -⟩ := h.hobl X ⟨⟨hXf, hXB⟩, ht0.trans hX.2.1, hX.2.2.trans_lt htT⟩
    refine ⟨?_, h3⟩
    have : κ * κ ≤ κ * ‖p X‖ := mul_le_mul_of_nonneg_left h2 h.hκ.le
    linarith [mul_pos h.hκ h.hκ]
  · exact hgeo
  · -- the boundary inequality of `v` (indicator form)
    intro X hX
    have hXf : X.1 ∈ frontier Ω := hX.1.1
    have hXf' : X.1 ∈ frontier (Ω ∩ ball X₀.1 (4 * r)) :=
      frontier_inter_ball_subset hΩb.isOpen hXf (hzB hX.1.2)
    have hBX := hBi X ⟨hXf', ht0.trans hX.2.1, hX.2.2.trans_lt htT⟩
    have hmem : X ∈ frontier Ω ×ˢ (univ : Set ℝ) := ⟨hXf, trivial⟩
    simp only [indicator_of_mem hmem] at hBX
    exact hBX

/-- The conclusion of `p36_bdry` for given constants `N_b`, `γ₁`. -/
@[expose] def P36BdryProp (κ lam Λ Nb γ₁ : ℝ) : Prop :=
      ∀ (Ω : Set 𝔼) (ω : ℝ → ℝ) (r : ℝ) (X₀ : 𝔼 × ℝ)
        (a : 𝔼 × ℝ → Matrix (Fin n) (Fin n) ℝ) (b p : 𝔼 × ℝ → 𝔼) (c p0 v : 𝔼 × ℝ → ℝ),
      P36Hyp Ω κ lam Λ ω r X₀ a b p c p0 v →
      ∀ (r₀ K δω : ℝ),
      (∀ y ∈ frontier Ω, ‖inwardUnitNormal Ω y‖ = 1 ∧
        (∀ x ∈ ball y r₀, x ∈ closure Ω → -(K * ‖x - y‖ ^ 2) ≤ ⟪x - y, inwardUnitNormal Ω y⟫) ∧
        (∀ x ∈ ball y r₀, K * ‖x - y‖ ^ 2 < ⟪x - y, inwardUnitNormal Ω y⟫ → x ∈ Ω)) →
      (∀ d, 0 < d → d < δω → ω d < κ * min κ 1 / 32) →
      ∀ (x' : 𝔼) (s t k : ℝ), x' ∈ frontier Ω → 0 < s → s ≤ 1 / 2 → s * K ≤ 1 / 4 →
      3 * s ≤ r₀ → 0 ≤ k →
      ball (x' + s • inwardUnitNormal Ω x') (2 * bepRho κ s) ⊆ ball X₀.1 (4 * r) →
      closedBall x' (2 * (min κ 1 / 4) * s) ⊆ closedBall X₀.1 (4 * r) →
      X₀.2 - (4 * r) ^ 2 < t → t + bepRho κ s ^ 2 * (63 / 64) / Nb < X₀.2 →
      2 * (min κ 1 / 4) * s < δω → bepRho κ s ^ 2 * (63 / 64) / Nb < δω →
      (∀ x ∈ closure (Ω ∩ ball (x' + s • inwardUnitNormal Ω x') (2 * bepRho κ s)),
        ‖x - (x' + s • inwardUnitNormal Ω x')‖ < bepRho κ s / 8 → k ≤ v (x, t)) →
      ∀ x ∈ closure Ω, ‖x - x'‖ < min κ 1 / 4 * s / 4 →
      ∀ t' ∈ Icc (t + bepRho κ s ^ 2 * (63 / 64 - bepEta κ / 2) / Nb)
        (t + bepRho κ s ^ 2 * (63 / 64) / Nb), γ₁ * k ≤ v (x, t')

/-- **One boundary expansion step** from the hypotheses of the boundary weak Harnack
inequality: `bep_point` at `x' ∈ ∂Ω` with `P₀ = p(x', T)`, the closeness of `p` to `P₀` coming
from the modulus `ω`. -/
theorem p36_bdry (hN : 0 < n) {κ lam Λ : ℝ} (hκ : 0 < κ) (hlam : 0 < lam) (hΛ : 0 ≤ Λ) :
    ∃ Nb : ℝ, 1 ≤ Nb ∧ ∃ γ₁ : ℝ, 0 < γ₁ ∧ @P36BdryProp n κ lam Λ Nb γ₁ := by
  obtain ⟨Nb, hNb1, γ₁, hγ₁, hpt⟩ := bep_point hN hκ hlam hΛ
  refine ⟨Nb, hNb1, γ₁, hγ₁, ?_⟩
  unfold P36BdryProp
  intro Ω ω r X₀ a b p c p0 v h r₀ K δω htrap hωs x' s t k hx' hs hs1 hsK hsr₀ hk hzB hcapB
    ht0 htT hθδ hTδ hinit x hx hxx' t' ht'
  set ρ := bepRho κ s with hρ
  set z := x' + s • inwardUnitNormal Ω x' with hz
  set T := t + ρ ^ 2 * (63 / 64) / Nb with hT
  have hNb0 : 0 < Nb := by linarith
  have htT' : t < T := by
    have : 0 < ρ ^ 2 * (63 / 64) / Nb := by
      have : 0 < ρ := by rw [hρ, bepRho]; positivity
      positivity
    linarith
  set D := (Ω ∩ ball X₀.1 (4 * r)) ×ˢ Ioo (X₀.2 - (4 * r) ^ 2) X₀.2 with hD
  set U := Ω ∩ ball z (2 * ρ) with hU
  have hUsub : U ⊆ Ω ∩ ball X₀.1 (4 * r) := inter_subset_inter_right _ hzB
  have hUD : U ×ˢ Ioo t T ⊆ D := prod_mono hUsub (Ioo_subset_Ioo ht0.le htT.le)
  have hclD : closure U ×ˢ Icc t T ⊆ closure D := by
    rw [hD, closure_prod_eq]
    exact prod_mono (closure_mono hUsub)
      ((Icc_subset_Icc ht0.le htT.le).trans (by
        rw [closure_Ioo (by have := h.hr; nlinarith)]))
  obtain ⟨-, Dv, hDc, hDd, hBi⟩ := h.hB
  have hclD' : closure U ×ˢ Ioc t T ⊆ closure (Ω ∩ ball X₀.1 (4 * r)) ×ˢ
      Ioo (X₀.2 - (4 * r) ^ 2) X₀.2 :=
    prod_mono (closure_mono hUsub) (fun s hs => ⟨ht0.trans hs.1, hs.2.trans_lt htT⟩)
  have hΩb : IsSmoothBoundedDomain Ω := (isSmoothConnectedDomain_iff.mp h.hΩ).1
  obtain ⟨hν, hlow, hin⟩ := htrap x' hx'
  have hx'B : x' ∈ closedBall X₀.1 (4 * r) := hcapB (mem_closedBall_self (by
    have : 0 < min κ 1 := lt_min hκ one_pos
    positivity))
  have hTI : T ∈ Ioo (X₀.2 - (4 * r) ^ 2) X₀.2 := ⟨ht0.trans htT', htT⟩
  obtain ⟨hP0n, hP0, -, -⟩ := h.hobl (x', T) ⟨⟨hx', hx'B⟩, hTI⟩
  refine hpt Ω x' r₀ K s t k (p (x', T)) a b p c p0 v Dv hΩb hx' hν hlow hin hs hs1 hsK hsr₀
    hk (h.coeff.mono hUD) ?_ hP0 hP0n ?_ (h.hvc.mono hclD) (fun X hX => h.v0_closure (hclD hX))
    (fun Q' hQ'o hQ'c hQ'sub => h.hsub Q' hQ'o hQ'c (hQ'sub.trans hUD)) (hDc.mono hclD')
    (fun X hX => hDd X ⟨hUsub hX.1, ht0.trans hX.2.1, hX.2.2.trans_lt htT⟩) ?_ hinit x hx hxx'
    t' ht'
  · intro X hX
    exact h.hobl X ⟨⟨hX.1.1, ball_subset_closedBall (hzB hX.1.2)⟩, ht0.trans hX.2.1,
      hX.2.2.trans_lt htT⟩
  · -- closeness of `p` to `p(x', T)`
    intro X hX
    have hXI : X ∈ (frontier Ω ∩ closedBall X₀.1 (4 * r)) ×ˢ Ioo (X₀.2 - (4 * r) ^ 2) X₀.2 :=
      ⟨⟨hX.1.1, hcapB hX.1.2⟩, ht0.trans hX.2.1, hX.2.2.trans_lt htT⟩
    have hm := (h.hmod X hXI (x', T) ⟨⟨hx', hx'B⟩, hTI⟩).1
    rcases eq_or_ne X (x', T) with hXe | hXe
    · rw [hXe, sub_self, norm_zero]
      have : 0 < min κ 1 := lt_min hκ one_pos
      positivity
    · have hd0 : 0 < dist X (x', T) := dist_pos.2 hXe
      have hd1 : dist X (x', T) < δω := by
        rw [Prod.dist_eq]
        refine max_lt ?_ ?_
        · rw [dist_eq_norm]
          have := mem_closedBall.mp hX.1.2
          rw [dist_eq_norm] at this
          linarith
        · rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hX.2.2])]
          have := hX.2.1
          linarith
      exact hm.trans (hωs _ hd0 hd1).le
  · intro X hX
    have hXf : X.1 ∈ frontier Ω := hX.1.1
    have hXf' : X.1 ∈ frontier (Ω ∩ ball X₀.1 (4 * r)) :=
      frontier_inter_ball_subset hΩb.isOpen hXf (hzB hX.1.2)
    have hBX := hBi X ⟨hXf', ht0.trans hX.2.1, hX.2.2.trans_lt htT⟩
    have hmem : X ∈ frontier Ω ×ˢ (univ : Set ℝ) := ⟨hXf, trivial⟩
    simp only [indicator_of_mem hmem] at hBX
    exact hBX

end ReactionDiffusionLib.LamLou.Internal.Ch01Huska

end
