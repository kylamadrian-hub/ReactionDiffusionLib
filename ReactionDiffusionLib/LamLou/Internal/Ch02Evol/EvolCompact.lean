/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.LiftSol
public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.EvolOp
public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.HolderBall
import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.HolderAtT

/-!
# The compact evolution operator on the closure of the liftable initial values (internal)

`EvolSetting` bundles the hypotheses: the IVP hypotheses on Krylov-side coefficients
(`IVPHyp`), the domain regularity used by the embedding and the trace lemma, an exponent
`q > N + 2`, `T > 0`, agreement of the Krylov coefficients with the Lam–Lou ones, and the
maximum-principle hypotheses `EvolHyp`.

Under `EvolSetting`:
* `liftSet_le_initSet`: liftable initial values are initial values of class solutions;
* `liftOp`: `u₀ ↦ u(·, T)` on `liftSet` (linear), `‖u(·, T)‖ ≤ e^{kT} ‖u₀‖`;
* `periodOp = absExt (liftSet …) liftOp : liftSpace →L[ℝ] C(Ω̄)` on the closure
  `liftSpace = closure (liftSet …)` of the liftable initial values;
* `isCompactOperator_periodOp`: **`periodOp` is compact** (`liftOp` maps the unit ball into a
  Hölder ball, `holder_at_T`, which is compact by Arzelà–Ascoli);
* `periodOp_nonneg`: positivity; `norm_periodOp_le`: the sup bound.
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Evol

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique
open scoped ENNReal NNReal

variable {N : ℕ}

/-- **Hypotheses of the period map** (see the module docstring). -/
structure EvolSetting (hN : 0 < N) (Ω : Set (EuclideanSpace ℝ (Fin N))) (α : ℝ≥0)
    (κ K δ θ : ℝ) (aK : ℝ × (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (bK : Fin N → ℝ × (Fin N → ℝ) → ℝ) (cK : ℝ × (Fin N → ℝ) → ℝ)
    (β : Fin N → ℝ × (Fin N → ℝ) → ℝ) (γ : ℝ × (Fin N → ℝ) → ℝ) (q T lam Λ k : ℝ)
    (a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
    (b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
    (c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) : Prop where
  ivp : IVPHyp hN Ω κ K δ θ aK bK cK β γ
  hΩ2 : EllipticPDE.IsC2Domain hN Ω
  hΩα : IsC2AlphaDomain hN Ω α
  hΩ : IsOpen Ω
  hΩb : Bornology.IsBounded Ω
  hq : (N : ℝ) + 2 < q
  hT : 0 < T
  ha : ∀ X ∈ Ω ×ˢ Ioo 0 T, ∀ i j, aK (toTimeFirst X) i j = a X i j
  hb : ∀ X ∈ Ω ×ˢ Ioo 0 T, ∀ i, bK i (toTimeFirst X) = b X i
  hc : ∀ X ∈ Ω ×ˢ Ioo 0 T, cK (toTimeFirst X) = c X
  hβ : ∀ X ∈ closure Ω ×ˢ Icc 0 T, ∀ i, β i (toTimeFirst X) = p X i
  hγ : ∀ X ∈ closure Ω ×ˢ Icc 0 T, γ (toTimeFirst X) = p0 X
  hpc : ContinuousOn p (closure Ω ×ˢ Icc 0 T)
  hp0c : ContinuousOn p0 (closure Ω ×ˢ Icc 0 T)
  evol : EvolHyp Ω lam Λ k a b p c p0

variable {hN : 0 < N} {Ω : Set (EuclideanSpace ℝ (Fin N))} {α : ℝ≥0} {κ K δ θ : ℝ}
  {aK : ℝ × (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ} {bK : Fin N → ℝ × (Fin N → ℝ) → ℝ}
  {cK : ℝ × (Fin N → ℝ) → ℝ} {β : Fin N → ℝ × (Fin N → ℝ) → ℝ} {γ : ℝ × (Fin N → ℝ) → ℝ}
  {q T lam Λ k : ℝ} {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}

/-- The solution of `lift_solution`, for an `EvolSetting`. -/
theorem EvolSetting.lift_solution
    (S : EvolSetting hN Ω α κ K δ θ aK bK cK β γ q T lam Λ k a b p c p0)
    {u₀ : C(closure Ω, ℝ)} (hu₀ : u₀ ∈ liftSet Ω β γ q T) :
    ∃ (u ut : ℝ × (Fin N → ℝ) → ℂ) (ux : Fin N → ℝ × (Fin N → ℝ) → ℂ)
      (uxx : Fin N → Fin N → ℝ × (Fin N → ℝ) → ℂ) (g : ℝ × (Fin N → ℝ) → ℂ)
      (U : EuclideanSpace ℝ (Fin N) × ℝ → ℂ),
      IsW12pSobolev (ENNReal.ofReal q) (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T}) u ut ux uxx ∧
      (∀ᵐ z ∂(volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})),
        ut z = ∑ i, ∑ j, (aK z i j : ℂ) * uxx i j z + ∑ i, (bK i z : ℂ) * ux i z +
          (cK z : ℂ) * u z + 0) ∧
      IsW01pZero (ENNReal.ofReal q) (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})
        (fun z => ∑ i, (β i z : ℂ) * ux i z + (γ z : ℂ) * u z - g z) ∧
      (∀ z : ℝ × (Fin N → ℝ), T / 4 < z.1 → g z = 0) ∧
      ContinuousOn U (closure Ω ×ˢ Icc 0 T) ∧
      U =ᵐ[volume.restrict (Ω ×ˢ Ioc 0 T)] u ∘ toTimeFirst ∧
      IsEvolSol Ω a b p c p0 0 T (fun X => (U X).re) ∧
      (∀ x : closure Ω, (U (x, 0)).re = u₀ x) ∧
      (∀ X ∈ closure Ω ×ˢ Icc 0 T, (U X).im = 0) ∧
      ∃ Gc : EuclideanSpace ℝ (Fin N) × ℝ → ℂ, ContinuousOn Gc (closure Ω ×ˢ Icc 0 T) ∧
        (∀ X ∈ frontier Ω ×ˢ Ioc 0 T, Gc X = 0) ∧
        (fun z => ∑ i, (β i z : ℂ) * ux i z + (γ z : ℂ) * u z) ∘ toTimeFirst
          =ᵐ[volume.restrict (Ω ×ˢ Ioo 0 T)] Gc :=
  Ch02Evol.lift_solution S.ivp S.hΩ2 S.hΩα S.hΩ S.hΩb S.hq S.hT S.ha S.hb S.hc S.hβ S.hγ S.hpc
    S.hp0c S.evol hu₀

/-- Liftable initial values are initial values of class solutions. -/
theorem EvolSetting.liftSet_le_initSet
    (S : EvolSetting hN Ω α κ K δ θ aK bK cK β γ q T lam Λ k a b p c p0) :
    liftSet Ω β γ q T ≤ initSet Ω a b p c p0 0 T := fun u₀ hu₀ => by
  obtain ⟨_, _, _, _, _, U, -, -, -, -, -, -, hsol, h0, -, -⟩ := S.lift_solution hu₀
  exact ⟨_, hsol, h0⟩

/-- **The evolution operator on liftable initial values**, `u₀ ↦ u(·, T)`. -/
def liftOp (S : EvolSetting hN Ω α κ K δ θ aK bK cK β γ q T lam Λ k a b p c p0) :
    liftSet Ω β γ q T →ₗ[ℝ] C(closure Ω, ℝ) :=
  (evolLin S.evol S.hT.le).comp (Submodule.inclusion S.liftSet_le_initSet)

theorem liftOp_apply (S : EvolSetting hN Ω α κ K δ θ aK bK cK β γ q T lam Λ k a b p c p0)
    (u₀ : liftSet Ω β γ q T) {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu : IsEvolSol Ω a b p c p0 0 T u)
    (h0 : ∀ x : closure Ω, u (x, 0) = (u₀ : C(closure Ω, ℝ)) x) (x : closure Ω) :
    liftOp S u₀ x = u (x, T) :=
  evolLin_apply S.evol S.hT.le _ hu h0 x

variable [CompactSpace (closure Ω)]

theorem norm_liftOp_le (S : EvolSetting hN Ω α κ K δ θ aK bK cK β γ q T lam Λ k a b p c p0)
    (u₀ : liftSet Ω β γ q T) : ‖liftOp S u₀‖ ≤ Real.exp (k * (T - 0)) * ‖u₀‖ :=
  norm_evolLin_le S.evol S.hT.le _

/-- **The period map on `X = closure (liftSet …)`.** -/
def periodOp (S : EvolSetting hN Ω α κ K δ θ aK bK cK β γ q T lam Λ k a b p c p0) :
    absSpace (liftSet Ω β γ q T) →L[ℝ] C(closure Ω, ℝ) :=
  absExt _ (liftOp S)

theorem periodOp_coe (S : EvolSetting hN Ω α κ K δ θ aK bK cK β γ q T lam Λ k a b p c p0)
    (u₀ : liftSet Ω β γ q T) : periodOp S (absIncl _ u₀) = liftOp S u₀ :=
  absExt_coe (norm_liftOp_le S) u₀

theorem norm_periodOp_le (S : EvolSetting hN Ω α κ K δ θ aK bK cK β γ q T lam Λ k a b p c p0)
    (y : absSpace (liftSet Ω β γ q T)) :
    ‖periodOp S y‖ ≤ Real.exp (k * (T - 0)) * ‖y‖ :=
  norm_absExt_le (norm_liftOp_le S) y

/-- **Positivity of the period map.** -/
theorem periodOp_nonneg (S : EvolSetting hN Ω α κ K δ θ aK bK cK β γ q T lam Λ k a b p c p0)
    (y : absSpace (liftSet Ω β γ q T)) (hy : ∀ x, 0 ≤ (y : C(closure Ω, ℝ)) x)
    (x : closure Ω) : 0 ≤ periodOp S y x :=
  absExt_nonneg (Real.exp_pos _).le (norm_liftOp_le S)
    (fun v _ hε h z => evolLin_ge S.evol S.hT.le (Submodule.inclusion _ v) hε h z) y hy x

/-- **Compactness of the period map.** -/
theorem isCompactOperator_periodOp
    (S : EvolSetting hN Ω α κ K δ θ aK bK cK β γ q T lam Λ k a b p c p0) :
    IsCompactOperator (periodOp S) := by
  obtain ⟨Kc, hKc⟩ := holder_at_T S.ivp S.hΩ2 S.hΩ S.hΩb S.hq S.hT
  set R := Real.exp (k * T) with hR
  have hR0 : 0 < R := Real.exp_pos _
  refine isCompactOperator_absExt (Real.exp_pos _).le (norm_liftOp_le S)
    (isCompact_holderBall (R := R) (K := |Kc| * R) (by norm_num : (0 : ℝ) < 2 / 3))
    fun u₀ hu₀ => ?_
  obtain ⟨u, ut, ux, uxx, g, U, hu, hpde, hbc, hg4, hUc, hUae, hsol, h0, hIm, -⟩ :=
    S.lift_solution u₀.2
  have happ : ∀ x : closure Ω, liftOp S u₀ x = (U (x, T)).re :=
    liftOp_apply S u₀ hsol fun x => h0 x
  have hn : ‖(u₀ : C(closure Ω, ℝ))‖ ≤ 1 := hu₀
  -- the sup bound
  have hsup : ∀ X ∈ closure Ω ×ˢ Icc 0 T, |(U X).re| ≤ R * ‖(u₀ : C(closure Ω, ℝ))‖ := by
    intro X hX
    have h1 := hsol.abs_le S.evol (norm_nonneg _) (fun y hy => by
      rw [h0 ⟨y, hy⟩, ← Real.norm_eq_abs]
      exact (u₀ : C(closure Ω, ℝ)).norm_coe_le_norm ⟨y, hy⟩) X.1 hX.1 X.2 hX.2
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [hR, Real.exp_le_exp, sub_zero]
    exact mul_le_mul_of_nonneg_left hX.2.2 S.evol.hk
  have hnorm : ∀ X ∈ Ω ×ˢ Ioc 0 T, ‖U X‖ ≤ R * ‖(u₀ : C(closure Ω, ℝ))‖ := by
    intro X hX
    have hXc : X ∈ closure Ω ×ˢ Icc 0 T := ⟨subset_closure hX.1, Ioc_subset_Icc_self hX.2⟩
    have : U X = ((U X).re : ℂ) := Complex.ext rfl (by simp [hIm X hXc])
    rw [this, Complex.norm_real, Real.norm_eq_abs]
    exact hsup X hXc
  have hhol := hKc u ut ux uxx g U _ (by positivity) hu hpde hbc hg4 hUc hUae hnorm
  refine ⟨fun x => ?_, fun x y => ?_⟩
  · rw [happ]
    have h1 := hsup ((x : EuclideanSpace ℝ (Fin N)), T) ⟨x.2, S.hT.le, le_rfl⟩
    have h2 : R * ‖(u₀ : C(closure Ω, ℝ))‖ ≤ R * 1 := mul_le_mul_of_nonneg_left hn hR0.le
    linarith
  · rw [happ, happ]
    refine (hhol x x.2 y y.2).trans ?_
    have hd : 0 ≤ dist (x : EuclideanSpace ℝ (Fin N)) y ^ (2 / 3 : ℝ) :=
      Real.rpow_nonneg dist_nonneg _
    have h1 : Kc * (R * ‖(u₀ : C(closure Ω, ℝ))‖) ≤ |Kc| * R := by
      calc Kc * (R * ‖(u₀ : C(closure Ω, ℝ))‖) ≤ |Kc| * (R * ‖(u₀ : C(closure Ω, ℝ))‖) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ |Kc| * (R * 1) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hn hR0.le) (abs_nonneg _)
        _ = |Kc| * R := by ring
    exact mul_le_mul_of_nonneg_right h1 hd

end ReactionDiffusionLib.LamLou.Internal.Ch02Evol
