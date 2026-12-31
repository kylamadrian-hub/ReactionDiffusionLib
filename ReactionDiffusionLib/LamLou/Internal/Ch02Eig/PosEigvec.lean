/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.Translate
public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.Shift
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.PosHyp
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.KRApply
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.CrossQ
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.Smoothing
import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.StrongPosX
import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.Bump

/-!
# A positive principal eigenvector of the period map, liftable for every `q` (internal)

`exists_pos_periodic_eigvec`: under the hypotheses of Lam–Lou, Theorem 2.1.1 (`N ≥ 1`), with the
setting of `exists_evolSetting`, there are `r > 0` and `y ∈ C(Ω̄)`, `y > 0`, with
`y ∈ liftSet … q T` for every `q > N + 2`, such that every class solution with initial value `y`
has the value `r y` at time `T`.

Proof: Krein–Rutman (`exists_pos_eigen`) for the compact strongly positive period map on
`X_q = closure (liftSet … q T)`; the positive eigenvector `u_q` for `q ≥ q₀ = N + 3` is also a
positive eigenvector on `X_{q₀}` (`periodOp_coherent`), hence a multiple of `u_{q₀}`; so
`u_{q₀} ∈ X_q`, and `u_{q₀} = r⁻¹ Φ_T u_{q₀} ∈ liftSet … q T` by `periodOp_mem_liftSet`.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Eig

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE
  ReactionDiffusionLib.LamLou.Internal.Ch02Evol

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
  {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}

/-- **A positive eigenvector of the period map, liftable for every `q`.** -/
theorem exists_pos_periodic_eigvec (hN : 0 < N)
    (hset : IsParabolicObliqueSetting Ω T a b c p p0)
    (hper : ∀ x ∈ closure Ω, ∀ t : ℝ,
      a (x, t + T) = a (x, t) ∧ b (x, t + T) = b (x, t) ∧ c (x, t + T) = c (x, t))
    (hpper : ∀ x ∈ frontier Ω, ∀ t : ℝ, p (x, t + T) = p (x, t) ∧ p0 (x, t + T) = p0 (x, t))
    (hp : ∃ θ L : ℝ, 1 / 2 < θ ∧ θ ≤ 1 ∧ ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω, ∀ t s : ℝ,
      ‖p (x, t) - p (y, s)‖ ≤ L * (dist x y + |t - s| ^ θ) ∧
        |p0 (x, t) - p0 (y, s)| ≤ L * (dist x y + |t - s| ^ θ)) :
    ∃ (κ K δ θ lam Λ k : ℝ) (β : Fin N → ℝ × (Fin N → ℝ) → ℝ) (γ : ℝ × (Fin N → ℝ) → ℝ),
      (∀ i (s : ℝ) (y : Fin N → ℝ), β i (s + T, y) = β i (s, y)) ∧
      (∀ (s : ℝ) (y : Fin N → ℝ), γ (s + T, y) = γ (s, y)) ∧
      (∀ X ∈ frontier Ω ×ˢ (univ : Set ℝ), ptOf β X = p X ∧ p0Of γ X = p0 X) ∧
      (∀ q T' : ℝ, (N : ℝ) + 2 < q → 0 < T' →
        EvolSetting hN Ω 1 κ K δ θ (aKOf a) (bKOf b) (cKOf c) β γ q T' lam Λ k (symmT a) b
          (ptOf β) c (p0Of γ)) ∧
      ∃ (r : ℝ) (y : C(closure Ω, ℝ)), 0 < r ∧ (∀ x, 0 < y x) ∧
        (∀ q : ℝ, (N : ℝ) + 2 < q → y ∈ liftSet Ω β γ q T) ∧
        (∀ W : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
          IsEvolSol Ω (symmT a) b (ptOf β) c (p0Of γ) 0 T W →
          (∀ x : closure Ω, W (x, 0) = y x) → ∀ x : closure Ω, W (x, T) = r * y x) ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ (z : ℂ) (u₀ v₀ : C(closure Ω, ℝ)),
          u₀ ∈ liftSet Ω β γ ((N : ℝ) + 3) T → v₀ ∈ liftSet Ω β γ ((N : ℝ) + 3) T →
          (u₀ ≠ 0 ∨ v₀ ≠ 0) →
          (∀ W : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
            IsEvolSol Ω (symmT a) b (ptOf β) c (p0Of γ) 0 T W →
            (∀ x : closure Ω, W (x, 0) = u₀ x) →
              ∀ x : closure Ω, W (x, T) = z.re * u₀ x - z.im * v₀ x) →
          (∀ W : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
            IsEvolSol Ω (symmT a) b (ptOf β) c (p0Of γ) 0 T W →
            (∀ x : closure Ω, W (x, 0) = v₀ x) →
              ∀ x : closure Ω, W (x, T) = z.im * u₀ x + z.re * v₀ x) →
          z ≠ (r : ℂ) → ‖z‖ < r - ε := by
  obtain ⟨κ, K, δ, θ, lam, Λ, k, β, γ, hβper, hγper, heq, hS⟩ :=
    exists_evolSetting hN hset hper hpper hp
  refine ⟨κ, K, δ, θ, lam, Λ, k, β, γ, hβper, hγper, heq, hS, ?_⟩
  have hT : 0 < T := hset.1.2.1
  have hT2 : 0 < 2 * T := by linarith
  have : CompactSpace (closure Ω) :=
    isCompact_iff_compactSpace.mp (setting_isCompact_closure hset)
  have hΩs := hset.1.1
  obtain ⟨x₀, hx₀⟩ : (closure Ω).Nonempty :=
    (isSmoothConnectedDomain_iff.mp hΩs).2.nonempty.mono subset_closure
  obtain ⟨lam0, Λ', κ', ω, hlam0, hκ', hω, hell, hbd, ham, hbm, hcm, hobl, hmod⟩ :=
    exists_posHyp hN hset hper hpper hp heq
  have hq₀ : (N : ℝ) + 2 < (N : ℝ) + 3 := by linarith
  have hΩo : IsOpen Ω := (hS _ T hq₀ hT).hΩ
  have hΩb : Bornology.IsBounded Ω := (hS _ T hq₀ hT).hΩb
  -- a nonnegative nonzero liftable bump
  obtain ⟨ψ, hψ2, hψs, hψsupp, hψle, x₁, hx₁⟩ := exists_bump_le hΩo (1 : C(closure Ω, ℝ))
    (fun _ => zero_le_one) ⟨⟨x₀, hx₀⟩, one_ne_zero⟩
  -- Krein–Rutman for every `q`
  have hpos : ∀ (q : ℝ) (hq : (N : ℝ) + 2 < q) (y : absSpace (liftSet Ω β γ q T)),
      (∀ x, 0 ≤ (y : C(closure Ω, ℝ)) x) → (∃ x, (y : C(closure Ω, ℝ)) x ≠ 0) →
      ∀ x, 0 < (periodOpX (hS q T hq hT) (hS q (2 * T) hq hT2) hβper hγper y :
        C(closure Ω, ℝ)) x := fun q hq y hy hne x =>
    periodOp_pos (hS q T hq hT) hΩs hlam0 hκ' ω hω hell hbd ham hbm hcm hobl hmod y hy hne x
  have hne : ∀ (q : ℝ) (hq : (N : ℝ) + 2 < q), ∃ y : absSpace (liftSet Ω β γ q T),
      (∀ x, 0 ≤ (y : C(closure Ω, ℝ)) x) ∧ ∃ x, (y : C(closure Ω, ℝ)) x ≠ 0 := fun q hq =>
    ⟨absIncl _ ⟨_, mem_liftSet_of_compactSupport (hS q T hq hT) hψ2 hψs hψsupp⟩,
      fun x => (hψle x).1, x₁, hx₁.ne'⟩
  have hKR := fun (q : ℝ) (hq : (N : ℝ) + 2 < q) =>
    exists_pos_eigen _ (isCompactOperator_periodOpX (hS q T hq hT) (hS q (2 * T) hq hT2)
      hβper hγper) (hpos q hq) (hne q hq)
  obtain ⟨r, hr, ⟨u, hupos, hPu, huniq⟩, ε, hε, hgap⟩ := hKR _ hq₀
  set S0 := hS _ T hq₀ hT with hS0
  have hPu' : periodOp S0 u = r • (u : C(closure Ω, ℝ)) := by
    have := congrArg Subtype.val hPu
    rw [coe_periodOpX] at this
    exact this
  -- `u` is liftable for every `q ≥ N + 3`
  have hall : ∀ q, (N : ℝ) + 3 ≤ q → (u : C(closure Ω, ℝ)) ∈ liftSet Ω β γ q T := by
    intro q hqq
    have hq : (N : ℝ) + 2 < q := by linarith
    have hle := liftSet_mono_q (β := β) (γ := γ) (T := T) hΩo hΩb
      (by linarith : (1 : ℝ) ≤ (N : ℝ) + 3) hqq
    obtain ⟨r', -, ⟨u', hu'pos, hPu'', -⟩, -⟩ := hKR q hq
    set v : absSpace (liftSet Ω β γ ((N : ℝ) + 3) T) :=
      ⟨u', Submodule.topologicalClosure_mono hle u'.2⟩ with hv
    have hPv : periodOpX S0 (hS _ (2 * T) hq₀ hT2) hβper hγper v = r' • v := by
      apply Subtype.ext
      rw [coe_periodOpX, hv, ← periodOp_coherent (hS q T hq hT) S0 hle u']
      have := congrArg Subtype.val hPu''
      rw [coe_periodOpX] at this
      rw [this]
      rfl
    have hv0 : v ≠ 0 := by
      intro h0
      have h1 := congrArg (fun z : absSpace (liftSet Ω β γ ((N : ℝ) + 3) T) =>
        (z : C(closure Ω, ℝ)) ⟨x₀, hx₀⟩) h0
      simp only [hv, ZeroMemClass.coe_zero, ContinuousMap.zero_apply] at h1
      exact (hu'pos ⟨x₀, hx₀⟩).ne' h1
    obtain ⟨-, c, hc, hvc⟩ := huniq r' v (fun x => (hu'pos x).le) hv0 hPv
    have hu_eq : (u : C(closure Ω, ℝ)) = c⁻¹ • (u' : C(closure Ω, ℝ)) := by
      have h1 := congrArg Subtype.val hvc
      simp only [hv, SetLike.val_smul] at h1
      rw [h1, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    have humem : (u : C(closure Ω, ℝ)) ∈ absSpace (liftSet Ω β γ q T) := by
      rw [hu_eq]; exact Submodule.smul_mem _ _ u'.2
    have h1 := periodOp_mem_liftSet (hS q T hq hT) (hS q (2 * T) hq hT2) hβper hγper
      ⟨_, humem⟩
    rw [periodOp_coherent (hS q T hq hT) S0 hle ⟨_, humem⟩] at h1
    have e : (⟨(u : C(closure Ω, ℝ)), Submodule.topologicalClosure_mono hle humem⟩ :
        absSpace (liftSet Ω β γ ((N : ℝ) + 3) T)) = u := Subtype.ext rfl
    rw [e, hPu'] at h1
    have h2 := Submodule.smul_mem (liftSet Ω β γ q T) r⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ hr.ne', one_smul] at h2
  have hrel : ∀ (u₀ : C(closure Ω, ℝ)) (hu₀ : u₀ ∈ liftSet Ω β γ ((N : ℝ) + 3) T)
      (F : C(closure Ω, ℝ)), (∀ W : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
        IsEvolSol Ω (symmT a) b (ptOf β) c (p0Of γ) 0 T W →
        (∀ x : closure Ω, W (x, 0) = u₀ x) → ∀ x : closure Ω, W (x, T) = F x) →
      periodOp S0 (absIncl _ ⟨u₀, hu₀⟩) = F := by
    intro u₀ hu₀ F hF
    rw [periodOp_coe]
    obtain ⟨-, -, -, -, -, U, -, -, -, -, -, -, hsol, h0, -⟩ := S0.lift_solution hu₀
    ext x
    rw [liftOp_apply S0 ⟨u₀, hu₀⟩ hsol (fun x => h0 x) x]
    exact hF _ hsol (fun x => h0 x) x
  refine ⟨r, u, hr, hupos, fun q hq => ?_, fun W hW h0 x => ?_, ε, hε,
    fun z u₀ v₀ hu₀ hv₀ hne0 hWu hWv hzr => ?_⟩
  · rcases le_total q ((N : ℝ) + 3) with hqq | hqq
    · exact liftSet_mono_q hΩo hΩb (by linarith) hqq (hall _ le_rfl)
    · exact hall q hqq
  · have hy := hall _ le_rfl
    rw [← liftOp_apply S0 ⟨_, hy⟩ hW h0 x, ← periodOp_coe]
    have e : absIncl (liftSet Ω β γ ((N : ℝ) + 3) T) ⟨_, hy⟩ = u := Subtype.ext rfl
    rw [e, hPu']
    rfl
  · refine hgap z ⟨absIncl _ ⟨u₀, hu₀⟩, absIncl _ ⟨v₀, hv₀⟩, ?_, ?_, ?_⟩ hzr
    · rcases hne0 with h | h
      · exact Or.inl fun h' => h (congrArg Subtype.val h')
      · exact Or.inr fun h' => h (congrArg Subtype.val h')
    · apply Subtype.ext
      rw [coe_periodOpX, hrel u₀ hu₀ (z.re • u₀ - z.im • v₀) fun W hW h0 x => by
        rw [hWu W hW h0 x]; simp]
      simp
    · apply Subtype.ext
      rw [coe_periodOpX, hrel v₀ hv₀ (z.im • u₀ + z.re • v₀) fun W hW h0 x => by
        rw [hWv W hW h0 x]; simp]
      simp

end ReactionDiffusionLib.LamLou.Internal.Ch02Eig

end
