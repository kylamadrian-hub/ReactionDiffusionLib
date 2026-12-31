/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsObliquePrincipalEigenvalue
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueStrongSolution
public import Mathlib.Topology.EMetricSpace.Lipschitz
import ReactionDiffusionLib.LamLou.Internal.Ch05.Iteration
import ReactionDiffusionLib.LamLou.Internal.Ch03Sys.ScalarFamily
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Correspondence
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.MaxPrinciple
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Setting
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Shift
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.WeakDeriv
import ReactionDiffusionLib.LamLou.Internal.StrongMax.Lemma135
import ReactionDiffusionLib.LamLou.Internal.StrongMax.Lemma135Main
import ReactionDiffusionLib.LamLou.Internal.StrongMax.SmoothW2p

/-!
# The positive logistic equilibrium for a general oblique boundary operator (`p₀ ≥ 0`)

Lam–Lou, Proposition 5.2.1 ("if") and Remark 5.2.3: for `L = −aⁱʲDᵢⱼ − bⁱDᵢ − m`,
`B = pⁱDᵢ + p₀` with `p₀ ≥ 0` (not only `p₀ = 0`), heterogeneous `g > 0` and `μ_1 < 0`, the
problem `Lθ = −gθ²`, `Bθ = 0` has a strong solution `θ > 0` on `Ω̄`.

The proof of `Ch05.exists_strong_logistic_of_principalEigenvalue_neg` (`p₀ = 0`) is repeated; the
only change is the supersolution step `T(FM) ≤ M`: the constant `M` satisfies `BM = p₀M ≥ 0`
instead of `BM = 0`, so `M − T(FM)` is handled by a weak maximum principle for strong functions
with a boundary inequality (`nonneg_of_strong_super`, the proof of
`PrincipalEigen.nonneg_of_isObliqueStrongSolution` with `Bw ≥ 0`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch05Par.nonneg_of_strong_super`
* `Ch05Par.exists_strong_logistic_of_principalEigenvalue_neg_oblique`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch05Par

open MeasureTheory Set Filter Topology ReactionDiffusionLib.GilbargTrudinger
open ReactionDiffusionLib.LamLou.Internal.PrincipalEigen ReactionDiffusionLib.LamLou.StrongMax
open scoped NNReal ENNReal

variable {n : ℕ}

/-- **Weak maximum principle for strong supersolutions with a boundary inequality.** With
`c < 0` in `Ω`, a function `w ∈ C(Ω̄) ∩ W^{2,q}(Ω)` (all `q`), `Dw ∈ C(Ω̄)`, with `L w ≥ 0` a.e.
in `Ω` and `B w ≥ 0` on `∂Ω` is `≥ 0` on `Ω̄`. -/
theorem nonneg_of_strong_super {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c p0 : EuclideanSpace ℝ (Fin n) → ℝ} (hset : IsObliqueEllipticSetting Ω a b c p p0)
    (hc : ∀ x ∈ Ω, c x < 0) {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hwc : ContinuousOn w (closure Ω)) {Dw : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    {D2w : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hW : ∀ q : ℝ≥0∞, 1 < q → q < ⊤ → HasW2pWeakDerivs Ω q w Dw D2w)
    (hDc : ∀ i, ContinuousOn (Dw i) (closure Ω))
    (hL : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ -strongOp a b c w Dw D2w x)
    (hB : ∀ x ∈ frontier Ω, 0 ≤ ∑ i, p x i * Dw i x + p0 x * w x) :
    ∀ x ∈ closure Ω, 0 ≤ w x := by
  have hΩo := setting_isOpen hset
  have hΩb := setting_isBounded hset
  have hne : Ω.Nonempty := (setting_isConnected hset).nonempty
  have hWq := hW ((n + 2 : ℕ) : ℝ≥0∞) (by exact_mod_cast (by omega)) (ENNReal.natCast_lt_top _)
  obtain ⟨x₀, hx₀, hmin⟩ := (setting_isCompact_closure hset).exists_isMinOn hne.closure hwc
  by_contra hneg
  push Not at hneg
  obtain ⟨x₁, hx₁, hx₁neg⟩ := hneg
  set m := w x₀ with hm
  have hm0 : m < 0 := lt_of_le_of_lt (hmin hx₁) hx₁neg
  set z : EuclideanSpace ℝ (Fin n) → ℝ := fun x => w x - m with hz
  have hWz : HasW2pWeakDerivs Ω ((n + 2 : ℕ) : ℝ≥0∞) z Dw D2w := by
    have h := StrongMax.HasW2pWeakDerivs.add hWq
      (StrongMax.HasW2pWeakDerivs.const_mul (hasW2pWeakDerivs_one hΩb hWq.1) (-m))
    refine HasW2pWeakDerivs.congr_ae h (Eventually.of_forall fun x => ?_)
      (fun i => Eventually.of_forall fun x => ?_) (fun i j => Eventually.of_forall fun x => ?_)
    · simp [hz, sub_eq_add_neg]
    · simp
    · simp
  have hzc : ContinuousOn z (closure Ω) := hwc.sub continuousOn_const
  have hznn : ∀ x ∈ Ω, 0 ≤ z x := fun x hx => sub_nonneg.mpr (hmin (subset_closure hx))
  have hzop : ∀ x, strongOp a b c z Dw D2w x = strongOp a b c w Dw D2w x - c x * m := by
    intro x; simp only [strongOp, hz]; ring
  have hLz : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ -strongOp a b c z Dw D2w x := by
    filter_upwards [hL, ae_restrict_mem hΩo.measurableSet] with x hx hxΩ
    rw [hzop]
    nlinarith [mul_pos_of_neg_of_neg (hc x hxΩ) hm0]
  have hBz : ∀ x ∈ frontier Ω, 0 ≤ ∑ i, p x i * Dw i x + p0 x * z x := by
    intro x hx
    have h1 := hB x hx
    have h2 := hset.2.2.2.2.2.2 x hx
    simp only [hz, mul_sub]
    nlinarith
  have hinf := sInf_image_eq_zero hzc hznn hx₀ (by simp [hz, hm])
  have hz0 := lemma135_main hset.1 hset.2.1 hset.2.2.1 hset.2.2.2.1 hset.2.2.2.2.1
    hset.2.2.2.2.2.1 (lt_exponent n) hWz hzc hDc hznn hLz hBz hinf
  have hwm : ∀ x ∈ Ω, w x = m := fun x hx => by
    have := hz0 x (subset_closure hx); simp only [hz] at this; linarith
  have hop := strongOp_ae_eq_of_eqOn_const (a := a) (b := b) (c := c) hΩo hΩb hWq hwm
  refine false_of_ae_restrict_of_isOpen hΩo hne (hL.and hop) fun x hxΩ h => ?_
  obtain ⟨h1, h3⟩ := h
  rw [h3] at h1
  nlinarith [mul_pos_of_neg_of_neg (hc x hxΩ) hm0]

/-- **Lam–Lou, Proposition 5.2.1, "if"** (strong form; general oblique `B = pⁱDᵢ + p₀`,
`p₀ ≥ 0`, heterogeneous `g > 0`; `p`, `p₀` Lipschitz on `∂Ω`). If `μ_1 < 0`, then
`Lθ = −gθ²` in `Ω`, `Bθ = 0` on `∂Ω` has a strong solution `θ > 0` on `Ω̄`. -/
theorem exists_strong_logistic_of_principalEigenvalue_neg_oblique
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {m g p0 : EuclideanSpace ℝ (Fin n) → ℝ} (hset : IsObliqueEllipticSetting Ω a b m p p0)
    (hN : 0 < n) (hp : ∃ K : ℝ≥0, LipschitzOnWith K p (frontier Ω))
    (hp0 : ∃ K : ℝ≥0, LipschitzOnWith K p0 (frontier Ω))
    (hg : ContinuousOn g (closure Ω)) (hg_pos : ∀ x ∈ closure Ω, 0 < g x) {μ1 : ℝ}
    (hμ1 : IsObliquePrincipalEigenvalue Ω a b m p p0 μ1) (hneg : μ1 < 0) :
    ∃ θ : EuclideanSpace ℝ (Fin n) → ℝ,
      IsObliqueStrongSolution Ω a b m p p0 θ (fun x => -(g x * θ x ^ 2)) ∧
      ∀ x ∈ closure Ω, 0 < θ x := by
  have hΩo := setting_isOpen hset
  have hΩb := setting_isBounded hset
  have hcpt := setting_isCompact_closure hset
  have hne : (closure Ω).Nonempty := (setting_isConnected hset).nonempty.closure
  have : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hcpt
  -- bounds on `g`, `m`, `φ_1`
  obtain ⟨G, hG⟩ := hcpt.exists_bound_of_continuousOn hg
  obtain ⟨Bm, hBm⟩ := hcpt.exists_bound_of_continuousOn hset.2.2.2.1
  obtain ⟨x₁, hx₁, hmin⟩ := hcpt.exists_isMinOn hne hg
  have hγ : 0 < g x₁ := hg_pos x₁ hx₁
  obtain ⟨φ1, hφ1, hφ1pos, -⟩ := hμ1
  obtain ⟨P, hP⟩ := hcpt.exists_bound_of_continuousOn hφ1.1
  set M : ℝ := (|Bm| + 1) / g x₁ with hMdef
  have hM : 0 < M := by positivity
  have hmM : ∀ x ∈ closure Ω, m x ≤ g x * M := by
    intro x hx
    have h1 : m x ≤ |Bm| := (le_abs_self _).trans ((hBm x hx).trans (le_abs_self _))
    have h2 : g x₁ * M = |Bm| + 1 := by rw [hMdef]; field_simp
    have h3 : g x₁ * M ≤ g x * M := mul_le_mul_of_nonneg_right (hmin hx) hM.le
    linarith
  set G' : ℝ := max G 1 with hG'
  set P' : ℝ := max P 1 with hP'
  have hG'pos : 0 < G' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hP'pos : 0 < P' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hgG : ∀ x ∈ closure Ω, g x ≤ G' := fun x hx =>
    (le_abs_self _).trans ((hG x hx).trans (le_max_left _ _))
  have hφP : ∀ x ∈ closure Ω, φ1 x ≤ P' := fun x hx =>
    (le_abs_self _).trans ((hP x hx).trans (le_max_left _ _))
  set ε : ℝ := min (M / P') (-μ1 / (G' * P')) with hεdef
  have hε : 0 < ε := lt_min (div_pos hM hP'pos) (div_pos (neg_pos.2 hneg) (by positivity))
  have hεφM : ∀ x ∈ closure Ω, ε * φ1 x ≤ M := by
    intro x hx
    calc ε * φ1 x ≤ M / P' * P' :=
          mul_le_mul (min_le_left _ _) (hφP x hx) (hφ1pos x hx).le (div_pos hM hP'pos).le
      _ = M := by field_simp
  have hεφg : ∀ x ∈ closure Ω, g x * (ε * φ1 x) ≤ -μ1 := by
    intro x hx
    have h1 : ε * φ1 x ≤ -μ1 / (G' * P') * P' :=
      mul_le_mul (min_le_right _ _) (hφP x hx) (hφ1pos x hx).le
        (div_pos (neg_pos.2 hneg) (by positivity)).le
    have h2 : -μ1 / (G' * P') * P' = -μ1 / G' := by field_simp
    calc g x * (ε * φ1 x) ≤ G' * (-μ1 / G') :=
          mul_le_mul (hgG x hx) (h1.trans h2.le) (mul_pos hε (hφ1pos x hx)).le hG'pos.le
      _ = -μ1 := by field_simp
  -- the resolvent `T = (L + κ)⁻¹`
  obtain ⟨s₀, hs₀, T, sol, hsol, hT, hTc, hTpos, -⟩ :=
    Ch03Sys.setting_exists_resolvent_family hset hN hp hp0
  set κ : ℝ := max s₀ (2 * G' * M) with hκdef
  have hκ : s₀ ≤ κ := le_max_left _ _
  have hκ2 : 2 * G' * M ≤ κ := le_max_right _ _
  have hk : ∀ x ∈ Ω, m x - κ < 0 := fun x hx => by linarith [hs₀ x (subset_closure hx)]
  have hTpos' : ∀ f : C(closure Ω, ℝ), (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ T κ f x := by
    intro f hf x
    by_cases h0 : f = 0
    · subst h0
      simp
    · have h := hTpos κ hκ ⟨f, ⟨hf, h0⟩, rfl⟩
      exact interior_subset h x
  have hTmono : ∀ f h : C(closure Ω, ℝ), (∀ x, f x ≤ h x) → ∀ x, T κ f x ≤ T κ h x := by
    intro f h hfh x
    have h1 := hTpos' (h - f) (fun y => by simp [hfh y]) x
    rw [map_sub, ContinuousMap.sub_apply] at h1
    linarith
  -- the nonlinearity and the order interval `[εφ_1, M]`
  let gC : C(closure Ω, ℝ) := ⟨(closure Ω).domRestrict g, hg.domRestrict⟩
  let phiC : C(closure Ω, ℝ) := ⟨(closure Ω).domRestrict φ1, hφ1.1.domRestrict⟩
  let mC : C(closure Ω, ℝ) := ⟨(closure Ω).domRestrict m, hset.2.2.2.1.domRestrict⟩
  let F : C(closure Ω, ℝ) → C(closure Ω, ℝ) := fun u => κ • u - gC * u * u
  let ψ : C(closure Ω, ℝ) := ε • phiC
  let Φ : C(closure Ω, ℝ) := M • 1
  have hFapp : ∀ u x, F u x = κ * u x - g x * u x * u x := fun u x => rfl
  have hψapp : ∀ x : closure Ω, ψ x = ε * φ1 x := fun x => rfl
  have hΦapp : ∀ x : closure Ω, Φ x = M := fun x => by simp [Φ]
  have hFc : Continuous F :=
    (continuous_const_smul κ).sub ((continuous_const.mul continuous_id).mul continuous_id)
  have hψpos : ∀ x : closure Ω, 0 < ψ x := fun x => by
    rw [hψapp]; exact mul_pos hε (hφ1pos x x.2)
  have hmono : ∀ u v : C(closure Ω, ℝ), (∀ x, ψ x ≤ u x) → (∀ x, u x ≤ v x) →
      (∀ x, v x ≤ Φ x) → ∀ x, F u x ≤ F v x := by
    intro u v hu huv hv x
    have hu0 : 0 ≤ u x := (hψpos x).le.trans (hu x)
    have hvM : v x ≤ M := (hv x).trans (hΦapp x).le
    have hgx : 0 < g x := hg_pos x x.2
    have hsum : g x * (u x + v x) ≤ κ := by
      have : u x + v x ≤ 2 * M := by linarith [huv x]
      calc g x * (u x + v x) ≤ G' * (2 * M) :=
            mul_le_mul (hgG x x.2) this (by linarith [huv x]) hG'pos.le
        _ ≤ κ := by linarith
    rw [hFapp, hFapp]
    nlinarith [mul_nonneg (sub_nonneg.2 (huv x)) (sub_nonneg.2 hsum)]
  have hR : ∀ u : C(closure Ω, ℝ), (∀ x, ψ x ≤ u x) → (∀ x, u x ≤ Φ x) →
      ‖F u‖ ≤ κ * M + G' * M * M := by
    intro u hu hv
    have hκ0 : 0 ≤ κ := le_trans (by positivity) hκ2
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro x
    have hu0 : 0 ≤ u x := (hψpos x).le.trans (hu x)
    have huM : u x ≤ M := (hv x).trans (hΦapp x).le
    have hgx : 0 < g x := hg_pos x x.2
    have hgG' := hgG x x.2
    rw [Real.norm_eq_abs, hFapp, abs_le]
    have e1 : g x * u x * u x ≤ G' * M * M := by
      have := mul_le_mul hgG' huM hu0 hG'pos.le
      have := mul_le_mul this huM hu0 (by positivity)
      linarith
    have e2 : κ * u x ≤ κ * M := mul_le_mul_of_nonneg_left huM hκ0
    have e3 : 0 ≤ g x * u x * u x := by positivity
    have e4 : 0 ≤ κ * u x := by positivity
    constructor <;> nlinarith
  have hψΦ : ∀ x, ψ x ≤ Φ x := fun x => by rw [hψapp, hΦapp]; exact hεφM x x.2
  have hsub : ∀ x, ψ x ≤ T κ (F ψ) x := by
    intro x
    have hTψ := apply_eq_of_isObliqueStrongSolution hset hk (hsol κ hκ) (hT κ hκ)
      (IsObliqueStrongSolution.const_mul hφ1 ε) ((μ1 + κ) • ψ) (fun y hy => by
        change (μ1 + κ) * (ε * φ1 y) = ε * (μ1 * φ1 y) + κ * (ε * φ1 y)
        ring) x
    rw [hψapp, ← hTψ]
    refine hTmono _ _ (fun y => ?_) x
    change (μ1 + κ) * (ε * φ1 y) ≤ F ψ y
    rw [hFapp, hψapp]
    have h1 := hεφg y y.2
    have h2 : 0 < ε * φ1 y := mul_pos hε (hφ1pos y y.2)
    nlinarith
  have hsup : ∀ x, T κ (F Φ) x ≤ Φ x := by
    intro x
    rw [hT κ hκ, hΦapp]
    obtain ⟨-, Dw, D2w, hW, hDc, heq, hB⟩ := hsol κ hκ (F Φ)
    have hsetκ := setting_sub_const hset κ
    have hWv : ∀ q : ℝ≥0∞, 1 < q → q < ⊤ → HasW2pWeakDerivs Ω q
        (fun y => M - sol κ (F Φ) y) (fun i y => -Dw i y) (fun i j y => -D2w i j y) := by
      intro q hq hq'
      have h := StrongMax.HasW2pWeakDerivs.add
        (StrongMax.HasW2pWeakDerivs.const_mul (hW q hq hq') (-1))
        (StrongMax.HasW2pWeakDerivs.const_mul
          (StrongMax.hasW2pWeakDerivs_one hΩb (hW q hq hq').1) M)
      refine HasW2pWeakDerivs.congr_ae h (Eventually.of_forall fun y => ?_)
        (fun i => Eventually.of_forall fun y => ?_) (fun i j => Eventually.of_forall fun y => ?_)
      · simp only
        ring
      · simp only
        ring
      · simp only
        ring
    have hop : ∀ y, strongOp a b (fun z => m z - κ) (fun y => M - sol κ (F Φ) y)
        (fun i y => -Dw i y) (fun i j y => -D2w i j y) y =
        -strongOp a b (fun z => m z - κ) (sol κ (F Φ)) Dw D2w y + (m y - κ) * M := by
      intro y
      simp only [strongOp, mul_neg, Finset.sum_neg_distrib]
      ring
    have hv := nonneg_of_strong_super (w := fun y => M - sol κ (F Φ) y) hsetκ hk
      (continuousOn_const.sub (hsol κ hκ (F Φ)).1) hWv (fun i => (hDc i).neg) ?_ ?_ x x.2
    · have hv' : 0 ≤ M - sol κ (F Φ) x := hv
      linarith
    · filter_upwards [heq, ae_restrict_mem hΩo.measurableSet] with y hy hyΩ
      have hy' : strongOp a b (fun z => m z - κ) (sol κ (F Φ)) Dw D2w y =
          -extendClosure Ω (F Φ) y := by linarith
      rw [hop, hy', extendClosure_of_mem _ (subset_closure hyΩ), hFapp, hΦapp]
      have h1 := hmM y (subset_closure hyΩ)
      nlinarith
    · intro y hy
      have h1 := hB y hy
      have h2 := hset.2.2.2.2.2.2 y hy
      have e : ∑ i, p y i * -Dw i y + p0 y * (M - sol κ (F Φ) y) =
          p0 y * M - (∑ i, p y i * Dw i y + p0 y * sol κ (F Φ) y) := by
        simp only [mul_neg, Finset.sum_neg_distrib]
        ring
      rw [e, h1, sub_zero]
      exact mul_nonneg h2 hM.le
  obtain ⟨w, hψw, -, hfix⟩ := Ch05.exists_fixedPoint_of_monotone_iteration (hTc κ hκ) hTpos' hFc
    hmono hR hψΦ hsub hsup
  have hθw : ∀ x (hx : x ∈ closure Ω), sol κ (F w) x = w ⟨x, hx⟩ := by
    intro x hx
    rw [← hT κ hκ (F w) ⟨x, hx⟩, hfix]
  refine ⟨sol κ (F w), ?_, fun x hx => ?_⟩
  · have h := isObliqueStrongSolution_sol hset (hsol κ hκ) (F w)
    refine IsObliqueStrongSolution.congr_source hΩo h fun x hx => ?_
    rw [extendClosure_of_mem _ (subset_closure hx), hFapp, hθw x (subset_closure hx)]
    ring
  · rw [hθw x hx]
    exact (hψpos ⟨x, hx⟩).trans_le (hψw ⟨x, hx⟩)

end ReactionDiffusionLib.LamLou.Internal.Ch05Par

end
