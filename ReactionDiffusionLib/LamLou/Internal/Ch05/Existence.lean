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
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Setting
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Shift
import ReactionDiffusionLib.LamLou.Internal.StrongMax.Lemma135

/-!
# Existence of a positive logistic equilibrium when `μ_1 < 0` (Lam–Lou, Proposition 5.2.1)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
Proposition 5.2.1 (p. 101), "if" part, in outline: since `μ_1 < 0`, `εφ_1` is a
subequilibrium for small `ε > 0` and `M` a superequilibrium for large `M`, which yields an
equilibrium `θ` with `εφ_1 ≤ θ ≤ M`. Here for a general operator
`L = -aⁱʲDᵢⱼ - bⁱDᵢ - m` with oblique boundary
operator `B = pⁱDᵢ` (`p₀ = 0`, Remark 5.2.3; `p` Lipschitz on `∂Ω`) and a heterogeneous crowding
coefficient `g > 0` continuous on `Ω̄`.

Route: the resolvent `T = (L + κ)⁻¹` on `C(Ω̄)` (compact, strongly positive) for a shift
`κ ≥ 2 (max g) M` (`Ch03Sys.setting_exists_resolvent_family`), and the monotone iteration
`u_{j+1} = T(κ u_j - g u_j²)` from `u_0 = M` (`exists_fixedPoint_of_monotone_iteration`); the
sub- and superequilibrium inequalities are checked through `T`, using that `εφ_1` and the
constant `M` are strong solutions of linear problems. The fixed point is a strong solution of
`Lθ = -gθ²`, `Bθ = 0`, the form used in `Strong.lean`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch05.isObliqueStrongSolution_one`
* `ReactionDiffusionLib.LamLou.Internal.Ch05.exists_strong_logistic_of_principalEigenvalue_neg`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Proposition 5.2.1 and Remark 5.2.3, pp. 101–102; proof of Theorem 1.3.6, p. 16.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch05

open Set Filter Topology ReactionDiffusionLib.GilbargTrudinger
open ReactionDiffusionLib.LamLou.Internal.PrincipalEigen
open scoped NNReal

variable {n : ℕ}

/-- The constant `1` is a strong solution of `L 1 = -m`, `pⁱDᵢ 1 = 0`. -/
theorem isObliqueStrongSolution_one {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {m : EuclideanSpace ℝ (Fin n) → ℝ} (hΩb : Bornology.IsBounded Ω) :
    IsObliqueStrongSolution Ω a b m p 0 (fun _ => 1) (fun x => -m x) := by
  refine ⟨continuousOn_const, fun _ _ => 0, fun _ _ _ => 0,
    fun q hq _ => StrongMax.hasW2pWeakDerivs_one hΩb hq.le, fun _ => continuousOn_const,
    Eventually.of_forall fun x => ?_, fun x _ => ?_⟩
  · simp [strongOp]
  · simp

/-- **Lam–Lou, Proposition 5.2.1, "if"** (strong form; general oblique `B = pⁱDᵢ`, heterogeneous
`g > 0`). If `μ_1 < 0`, then `Lθ = -gθ²` in `Ω`, `Bθ = 0` on `∂Ω` has a strong solution `θ > 0`
on `Ω̄`. -/
theorem exists_strong_logistic_of_principalEigenvalue_neg {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {m g : EuclideanSpace ℝ (Fin n) → ℝ} (hset : IsObliqueEllipticSetting Ω a b m p 0)
    (hN : 0 < n) (hp : ∃ K : ℝ≥0, LipschitzOnWith K p (frontier Ω))
    (hg : ContinuousOn g (closure Ω)) (hg_pos : ∀ x ∈ closure Ω, 0 < g x) {μ1 : ℝ}
    (hμ1 : IsObliquePrincipalEigenvalue Ω a b m p 0 μ1) (hneg : μ1 < 0) :
    ∃ θ : EuclideanSpace ℝ (Fin n) → ℝ,
      IsObliqueStrongSolution Ω a b m p 0 θ (fun x => -(g x * θ x ^ 2)) ∧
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
  have hp0 : ∃ K : ℝ≥0, LipschitzOnWith K (0 : EuclideanSpace ℝ (Fin n) → ℝ) (frontier Ω) :=
    ⟨0, (LipschitzWith.const (0 : ℝ)).lipschitzOnWith⟩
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
    have hTM := apply_eq_of_isObliqueStrongSolution hset hk (hsol κ hκ) (hT κ hκ)
      (IsObliqueStrongSolution.const_mul
        (isObliqueStrongSolution_one (a := a) (b := b) (p := p) (m := m) hΩb) M)
      (M • (κ • 1 - mC)) (fun y hy => by
        change M * (κ * 1 - m y) = M * -m y + κ * (M * 1)
        ring) x
    rw [hΦapp]
    calc T κ (F Φ) x ≤ T κ (M • (κ • 1 - mC)) x := by
          refine hTmono _ _ (fun y => ?_) x
          change F Φ y ≤ M * (κ * 1 - m y)
          rw [hFapp, hΦapp]
          have := hmM y y.2
          nlinarith
      _ = M := by rw [hTM]; ring
  obtain ⟨w, hψw, -, hfix⟩ := exists_fixedPoint_of_monotone_iteration (hTc κ hκ) hTpos' hFc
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

end ReactionDiffusionLib.LamLou.Internal.Ch05

end
