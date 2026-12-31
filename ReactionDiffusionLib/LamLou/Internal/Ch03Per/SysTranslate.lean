/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch03Per.SysPeriod
public import ReactionDiffusionLib.LamLou.Internal.Ch03Per.HolderSrc
public import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.Translate
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Setting
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.Periodic

/-!
# From the hypotheses of Theorem 3.2.1 to the period map of the system (internal)

For each component `k`, the hypotheses of Lam–Lou, Theorem 3.2.1 contain those of the scalar
Theorem 2.1.1 for `L_k` with zero-order coefficient `0`, so `Ch02Eig.exists_evolSetting` gives
the hypotheses of the IVP theorem (B) (`EvolSetting`), with periodic boundary
coefficients `β_k, γ_k` extending `p_k, p⁰_k`. From these:

* `scalarSolvers`: the scalar solvers with Hölder bounds at `T` (`SysSolvers` for one
  component; `Ch02Evol.holder_at_T` for liftable initial values, `exists_isSrcSol_zero_holder`
  for zero-initial problems with sources);
* `EvolHyp.normalize`: the bounds of `EvolHyp` for zero-order coefficient `0` can be made common
  to all components;
* `exists_sysData`: one choice of `β_k, γ_k` and constants with `SysBase` (coefficients
  `symmT a_k`, `b_k`, boundary coefficients `ptOf β_k`, `p0Of γ_k`) and `SysSolvers` for the
  spaces `liftSet Ω β_k γ_k q T`, every `q > N + 2`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch03Per.scalarSolvers`
* `ReactionDiffusionLib.LamLou.Internal.Ch03Per.exists_sysData`
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Per

open MeasureTheory Set Filter Topology
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch02Eig
  ReactionDiffusionLib.LamLou.Internal.Ch01Huska
open scoped NNReal

variable {N K : ℕ}

/-- `CoeffBdOn` for a smaller ellipticity constant and a larger bound. -/
theorem CoeffBdOn.weaken {S : Set (EuclideanSpace ℝ (Fin N) × ℝ)} {lam Λ lam' Λ' : ℝ}
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (h : CoeffBdOn S lam Λ a b c) (hl : lam' ≤ lam)
    (hΛ : Λ ≤ Λ') : CoeffBdOn S lam' Λ' a b c := by
  refine ⟨fun X hX ξ => le_trans ?_ (h.hell X hX ξ), fun X hX => ?_, h.ham, h.hbm⟩
  · exact mul_le_mul_of_nonneg_right hl (sq_nonneg _)
  obtain ⟨h1, h2, h3⟩ := h.hbd X hX
  exact ⟨fun i j => (h1 i j).trans hΛ, h2.trans hΛ, h3.trans hΛ⟩

/-- **Normalisation of `EvolHyp`** for zero-order coefficient `0`. -/
theorem EvolHyp.normalize {Ω : Set (EuclideanSpace ℝ (Fin N))} {lam Λ k lam' Λ' : ℝ}
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (h : EvolHyp Ω lam Λ k a b p (fun _ => 0) p0) (hlam' : 0 < lam') (hl : lam' ≤ lam)
    (hΛ : Λ ≤ Λ') : EvolHyp Ω lam' Λ' 0 a b p (fun _ => 0) p0 :=
  ⟨h.hN, h.hΩ, hlam', CoeffBdOn.weaken h.hco hl hΛ, le_rfl, fun _ _ => le_rfl, h.hobl⟩

variable {Ω : Set (EuclideanSpace ℝ (Fin N))} {α : ℝ≥0} {κ K' δ θ : ℝ}
  {aK : ℝ × (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ}
  {bK : Fin N → ℝ × (Fin N → ℝ) → ℝ} {cK : ℝ × (Fin N → ℝ) → ℝ}
  {β : Fin N → ℝ × (Fin N → ℝ) → ℝ} {γ : ℝ × (Fin N → ℝ) → ℝ} {q T lam Λ k : ℝ}
  {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}

/-- **The scalar solvers of one component** (zero-order coefficient `0`). -/
theorem scalarSolvers {hN : 0 < N} [CompactSpace (closure Ω)]
    (S : EvolSetting hN Ω α κ K' δ θ aK bK cK β γ q T lam Λ k a b p (fun _ => 0) p0) :
    (∃ Kc : ℝ, ∀ (F : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (G : ℝ),
      ContinuousOn F (closure Ω ×ˢ Icc 0 T) → 0 ≤ G → (∀ X ∈ closure Ω ×ˢ Icc 0 T, |F X| ≤ G) →
      ∃ z, IsSrcSol Ω a b p (fun _ => 0) p0 0 T F z ∧ (∀ x ∈ closure Ω, z (x, 0) = 0) ∧
        ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
          |z (x, T) - z (y, T)| ≤ Kc * G * dist x y ^ (2 / 3 : ℝ)) ∧
    ∃ Kh : ℝ, ∀ y ∈ liftSet Ω β γ q T,
      ∃ h, IsSrcSol Ω a b p (fun _ => 0) p0 0 T (fun _ => 0) h ∧
        (∀ x : closure Ω, h (x, 0) = y x) ∧
        ∀ x ∈ closure Ω, ∀ x' ∈ closure Ω,
          |h (x, T) - h (x', T)| ≤ Kh * ‖y‖ * dist x x' ^ (2 / 3 : ℝ) := by
  refine ⟨exists_isSrcSol_zero_holder S, ?_⟩
  obtain ⟨Kc, hKc⟩ := holder_at_T S.ivp S.hΩ2 S.hΩ S.hΩb S.hq S.hT
  set R := Real.exp (k * T) with hR
  have hR0 : 0 < R := Real.exp_pos _
  refine ⟨Kc * R, fun y hy => ?_⟩
  obtain ⟨u, ut, ux, uxx, g, U, hu, hpde, hbc, hg4, hUc, hUae, hsol, h0, hIm, -⟩ :=
    S.lift_solution hy
  have hsup : ∀ X ∈ closure Ω ×ˢ Icc 0 T, |(U X).re| ≤ R * ‖y‖ := by
    intro X hX
    have h1 := hsol.abs_le S.evol (norm_nonneg _) (fun z hz => by
      rw [h0 ⟨z, hz⟩, ← Real.norm_eq_abs]
      exact y.norm_coe_le_norm ⟨z, hz⟩) X.1 hX.1 X.2 hX.2
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [hR, Real.exp_le_exp, sub_zero]
    exact mul_le_mul_of_nonneg_left hX.2.2 S.evol.hk
  have hnorm : ∀ X ∈ Ω ×ˢ Ioc 0 T, ‖U X‖ ≤ R * ‖y‖ := by
    intro X hX
    have hXc : X ∈ closure Ω ×ˢ Icc 0 T := ⟨subset_closure hX.1, Ioc_subset_Icc_self hX.2⟩
    have : U X = ((U X).re : ℂ) := Complex.ext rfl (by simp [hIm X hXc])
    rw [this, Complex.norm_real, Real.norm_eq_abs]
    exact hsup X hXc
  have hhol := hKc u ut ux uxx g U _ (by positivity) hu hpde hbc hg4 hUc hUae hnorm
  refine ⟨fun X => (U X).re, IsEvolSol.isSrcSol hsol, fun x => h0 x, fun x hx x' hx' => ?_⟩
  refine (hhol x hx x' hx').trans (le_of_eq ?_)
  ring

/-- **The data of the period map of the system** from the hypotheses of Theorem 3.2.1. -/
theorem exists_sysData (hN : 0 < N) [CompactSpace (closure Ω)] (hT : 0 < T)
    {a : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {p0 : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {C : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin K) (Fin K) ℝ}
    (hset : ∀ k, LamLou.IsParabolicObliqueSetting Ω T (a k) (b k) (fun _ => 0) (p k) (p0 k))
    (hC : ContinuousOn C (closure Ω ×ˢ Icc 0 T))
    (hper : ∀ x ∈ closure Ω, ∀ t : ℝ,
      (∀ k, a k (x, t + T) = a k (x, t) ∧ b k (x, t + T) = b k (x, t)) ∧
        C (x, t + T) = C (x, t))
    (hpper : ∀ k, ∀ x ∈ frontier Ω, ∀ t : ℝ,
      p k (x, t + T) = p k (x, t) ∧ p0 k (x, t + T) = p0 k (x, t))
    (hp : ∀ k, ∃ θ L : ℝ, 1 / 2 < θ ∧ θ ≤ 1 ∧ ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω, ∀ t s : ℝ,
      ‖p k (x, t) - p k (y, s)‖ ≤ L * (dist x y + |t - s| ^ θ) ∧
        |p0 k (x, t) - p0 k (y, s)| ≤ L * (dist x y + |t - s| ^ θ))
    (hcoop : ∀ k l, k ≠ l → ∀ X ∈ Ω ×ˢ Ioc 0 T, 0 ≤ C X k l) :
    ∃ (κ K' δ θ lamk Λk kk : Fin K → ℝ) (β : Fin K → Fin N → ℝ × (Fin N → ℝ) → ℝ)
      (γ : Fin K → ℝ × (Fin N → ℝ) → ℝ),
      (∀ k i (s : ℝ) (y : Fin N → ℝ), β k i (s + T, y) = β k i (s, y)) ∧
      (∀ k (s : ℝ) (y : Fin N → ℝ), γ k (s + T, y) = γ k (s, y)) ∧
      (∀ k, ∀ X ∈ frontier Ω ×ˢ (univ : Set ℝ), ptOf (β k) X = p k X ∧
        p0Of (γ k) X = p0 k X) ∧
      (∀ k (q T' : ℝ), (N : ℝ) + 2 < q → 0 < T' →
        EvolSetting hN Ω 1 (κ k) (K' k) (δ k) (θ k) (aKOf (a k)) (bKOf (b k))
          (cKOf (fun _ => 0)) (β k) (γ k) q T' (lamk k) (Λk k) (kk k) (symmT (a k)) (b k)
          (ptOf (β k)) (fun _ => 0) (p0Of (γ k))) ∧
      ∃ lam Λ M : ℝ, (∀ k, EvolHyp Ω lam Λ 0 (symmT (a k)) (b k) (ptOf (β k)) (fun _ => 0)
          (p0Of (γ k))) ∧ ContinuousOn C (closure Ω ×ˢ univ) ∧ 0 ≤ M ∧
        (∀ x ∈ closure Ω, ∀ t : ℝ, ∀ k l, |C (x, t) k l| ≤ M) ∧
        (∀ k l, k ≠ l → ∀ x ∈ Ω, ∀ t : ℝ, 0 ≤ C (x, t) k l) ∧
        ∀ q T' : ℝ, (N : ℝ) + 2 < q → 0 < T' → SysSolvers Ω T' (fun k => symmT (a k)) b
          (fun k => ptOf (β k)) (fun k => p0Of (γ k)) (fun k => liftSet Ω (β k) (γ k) q T') := by
  have hex := fun k => exists_evolSetting hN (hset k)
    (fun x hx t => ⟨((hper x hx t).1 k).1, ((hper x hx t).1 k).2, rfl⟩) (hpper k) (hp k)
  choose κ K' δ θ lamk Λk kk β γ hβper hγper heq hS using hex
  refine ⟨κ, K', δ, θ, lamk, Λk, kk, β, γ, hβper, hγper, heq, hS, ?_⟩
  have hq₀ : (N : ℝ) + 2 < (N : ℝ) + 3 := by linarith
  have hlamk : ∀ k, 0 < lamk k := fun k => (hS k _ T hq₀ hT).evol.hlam
  set lam : ℝ := 1 / (1 + ∑ k, 1 / lamk k) with hlam
  have hsum0 : 0 ≤ ∑ k, 1 / lamk k := Finset.sum_nonneg fun k _ => (one_div_pos.2 (hlamk k)).le
  have hlam0 : 0 < lam := one_div_pos.2 (by linarith)
  have hl : ∀ k, lam ≤ lamk k := by
    intro k
    have h1 : 1 / lamk k ≤ 1 + ∑ k, 1 / lamk k := by
      have := Finset.single_le_sum (f := fun k => 1 / lamk k)
        (fun k _ => (one_div_pos.2 (hlamk k)).le) (Finset.mem_univ k)
      linarith
    calc lam = 1 / (1 + ∑ k, 1 / lamk k) := rfl
      _ ≤ 1 / (1 / lamk k) := one_div_le_one_div_of_le (one_div_pos.2 (hlamk k)) h1
      _ = lamk k := one_div_one_div _
  set Λ : ℝ := ∑ k, |Λk k| with hΛ
  have hΛk : ∀ k, Λk k ≤ Λ := fun k => (le_abs_self _).trans
    (Finset.single_le_sum (f := fun k => |Λk k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k))
  have hcpt : IsCompact (closure Ω ×ˢ Icc (0 : ℝ) T) :=
    (isCompact_iff_compactSpace.2 ‹_›).prod isCompact_Icc
  obtain ⟨M, hM, hCb⟩ := exists_coupling_bound hcpt hC
  have hCper : ∀ x ∈ closure Ω, ∀ t, C (x, t + T) = C (x, t) := fun x hx t => (hper x hx t).2
  refine ⟨lam, Λ, M, fun k => EvolHyp.normalize (hS k _ T hq₀ hT).evol hlam0 (hl k) (hΛk k),
    continuousOn_univ_of_periodic isClosed_closure hT hC hCper, hM,
    forall_of_periodic_Icc (P := fun _ v => ∀ k l, |v k l| ≤ M) hT hCper
      fun x hx s hs => hCb (x, s) ⟨hx, hs⟩, fun k l hkl => ?_,
    fun q T' hq hT' => ⟨fun k => (scalarSolvers (hS k q T' hq hT')).1,
      fun k => (scalarSolvers (hS k q T' hq hT')).2⟩⟩
  exact forall_of_periodic_Ioc (S := Ω) (P := fun _ v => 0 ≤ v k l) hT
    (fun x hx t => hCper x (subset_closure hx) t) fun x hx s hs => hcoop k l hkl (x, s) ⟨hx, hs⟩

/-- `SysBase` on `[0, T']` from global (all times) data. -/
theorem sysBase_of_global {T' lam Λ M : ℝ}
    {a : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {p0 : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {C : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin K) (Fin K) ℝ}
    (hH : ∀ k, EvolHyp Ω lam Λ 0 (a k) (b k) (p k) (fun _ => 0) (p0 k)) (hT' : 0 < T')
    (hC : ContinuousOn C (closure Ω ×ˢ univ)) (hM : 0 ≤ M)
    (hCb : ∀ x ∈ closure Ω, ∀ t : ℝ, ∀ k l, |C (x, t) k l| ≤ M)
    (hcoop : ∀ k l, k ≠ l → ∀ x ∈ Ω, ∀ t : ℝ, 0 ≤ C (x, t) k l) :
    SysBase Ω lam Λ M T' a b p p0 C :=
  ⟨hH, hT', hC.mono (prod_mono subset_rfl (subset_univ _)), hM,
    fun X hX => hCb X.1 hX.1 X.2, fun k l hkl X hX => hcoop k l hkl X.1 hX.1 X.2⟩

/-- **The data of the system** (Theorem 3.2.1 setting, `N ≥ 1`): boundary coefficients,
scalar settings of the components, common bounds. -/
structure SysContext (hN : 0 < N) (Ω : Set (EuclideanSpace ℝ (Fin N))) [CompactSpace (closure Ω)]
    (T : ℝ) (a : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
    (b p : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
    (p0 : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (C : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin K) (Fin K) ℝ) where
  (κ K' δ θ lamk Λk kk : Fin K → ℝ)
  β : Fin K → Fin N → ℝ × (Fin N → ℝ) → ℝ
  γ : Fin K → ℝ × (Fin N → ℝ) → ℝ
  hβper : ∀ k i (s : ℝ) (y : Fin N → ℝ), β k i (s + T, y) = β k i (s, y)
  hγper : ∀ k (s : ℝ) (y : Fin N → ℝ), γ k (s + T, y) = γ k (s, y)
  heq : ∀ k, ∀ X ∈ frontier Ω ×ˢ (univ : Set ℝ), ptOf (β k) X = p k X ∧ p0Of (γ k) X = p0 k X
  hS : ∀ k (q T' : ℝ), (N : ℝ) + 2 < q → 0 < T' →
    EvolSetting hN Ω 1 (κ k) (K' k) (δ k) (θ k) (aKOf (a k)) (bKOf (b k))
      (cKOf (fun _ => 0)) (β k) (γ k) q T' (lamk k) (Λk k) (kk k) (symmT (a k)) (b k)
      (ptOf (β k)) (fun _ => 0) (p0Of (γ k))
  (lam Λ M : ℝ)
  hH : ∀ k, EvolHyp Ω lam Λ 0 (symmT (a k)) (b k) (ptOf (β k)) (fun _ => 0) (p0Of (γ k))
  hT : 0 < T
  hCc : ContinuousOn C (closure Ω ×ˢ univ)
  hM : 0 ≤ M
  hCb : ∀ x ∈ closure Ω, ∀ t : ℝ, ∀ k l, |C (x, t) k l| ≤ M
  hcoop : ∀ k l, k ≠ l → ∀ x ∈ Ω, ∀ t : ℝ, 0 ≤ C (x, t) k l
  hSv : ∀ q T' : ℝ, (N : ℝ) + 2 < q → 0 < T' → SysSolvers Ω T' (fun k => symmT (a k)) b
    (fun k => ptOf (β k)) (fun k => p0Of (γ k)) (fun k => liftSet Ω (β k) (γ k) q T')

/-- The context exists under the hypotheses of Theorem 3.2.1 (`N ≥ 1`). -/
theorem nonempty_sysContext (hN : 0 < N) [CompactSpace (closure Ω)] (hT : 0 < T)
    {a : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {p0 : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {C : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin K) (Fin K) ℝ}
    (hset : ∀ k, LamLou.IsParabolicObliqueSetting Ω T (a k) (b k) (fun _ => 0) (p k) (p0 k))
    (hC : ContinuousOn C (closure Ω ×ˢ Icc 0 T))
    (hper : ∀ x ∈ closure Ω, ∀ t : ℝ,
      (∀ k, a k (x, t + T) = a k (x, t) ∧ b k (x, t + T) = b k (x, t)) ∧
        C (x, t + T) = C (x, t))
    (hpper : ∀ k, ∀ x ∈ frontier Ω, ∀ t : ℝ,
      p k (x, t + T) = p k (x, t) ∧ p0 k (x, t + T) = p0 k (x, t))
    (hp : ∀ k, ∃ θ L : ℝ, 1 / 2 < θ ∧ θ ≤ 1 ∧ ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω, ∀ t s : ℝ,
      ‖p k (x, t) - p k (y, s)‖ ≤ L * (dist x y + |t - s| ^ θ) ∧
        |p0 k (x, t) - p0 k (y, s)| ≤ L * (dist x y + |t - s| ^ θ))
    (hcoop : ∀ k l, k ≠ l → ∀ X ∈ Ω ×ˢ Ioc 0 T, 0 ≤ C X k l) :
    Nonempty (SysContext hN Ω T a b p p0 C) := by
  obtain ⟨κ, K', δ, θ, lamk, Λk, kk, β, γ, hβper, hγper, heq, hS, lam, Λ, M, hH, hCc, hM, hCb,
    hco, hSv⟩ := exists_sysData hN hT hset hC hper hpper hp hcoop
  exact ⟨⟨κ, K', δ, θ, lamk, Λk, kk, β, γ, hβper, hγper, heq, hS, lam, Λ, M, hH, hT, hCc, hM,
    hCb, hco, hSv⟩⟩

namespace SysContext

variable {hN : 0 < N} [CompactSpace (closure Ω)]
  {a : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b p : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {p0 : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
  {C : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin K) (Fin K) ℝ}

/-- `SysBase` on `[0, T']`. -/
theorem base (X : SysContext hN Ω T a b p p0 C) {T' : ℝ} (hT' : 0 < T') :
    SysBase Ω X.lam X.Λ X.M T' (fun k => symmT (a k)) b (fun k => ptOf (X.β k))
      (fun k => p0Of (X.γ k)) C :=
  sysBase_of_global X.hH hT' X.hCc X.hM X.hCb X.hcoop

end SysContext

end ReactionDiffusionLib.LamLou.Internal.Ch03Per

end
