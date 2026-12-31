/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicObliqueSetting
public import ReactionDiffusionLib.LamLou.Ch03.IsPeriodicParabolicSystemPrincipalEigenvalue
public import ReactionDiffusionLib.LamLou.Internal.Ch03Per2.Transfer
public import ReactionDiffusionLib.LamLou.Internal.Ch03Per2.Irred
import ReactionDiffusionLib.LamLou.Internal.Ch03Per2.Principal
import ReactionDiffusionLib.LamLou.Internal.Ch03Per2.StrongPos22
import ReactionDiffusionLib.LamLou.Internal.Ch03Per2.ShiftHyp
import ReactionDiffusionLib.LamLou.Internal.Ch03Per2.Translate
import ReactionDiffusionLib.LamLou.Internal.Ch03Per.WeakPos
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.Coeff

/-!
# Lam–Lou, Remark 3.2.3 for `N ≥ 1` (internal)

* `startHyp_of_shift`: scalar solutions of the components started at a time `s ∈ (0, T)` from a
  bump, positive at `T`: the context of the time-translated system (`shift_hyp`,
  `nonempty_sysContext`), its scalar solvers and `scalarPos`, translated back
  (`IsSrcSol.translate`);
* `spread`: `(Pl v)_k > 0` on `Ω̄` once `v ≥ 0` and `v_k ≢ 0`;
* `strongPos_of_irred`: if the relation "`c_{kl} > 0` somewhere in `Ω_T`" is irreducible, then
  `Pl^{K+1}` is strongly positive (`iterate_univ`, `transfer`);
* `exists_irred_principal_of_pos`: Remark 3.2.3 for `N ≥ 1` (irreducibility of the matrix of
  suprema, `isIrred_of_pow_pos`), via `SysContext.principal_of_strongPos` with `n = K + 1`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch03Per2.exists_irred_principal_of_pos`
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Per2

open MeasureTheory Set Filter Topology TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch02Eig
  ReactionDiffusionLib.LamLou.Internal.Ch03Per

variable {N K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
  {a : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b p : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {p0 : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
  {C : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin K) (Fin K) ℝ}

/-- **Scalar solutions started at a positive time**, from the translated system. -/
theorem startHyp_of_shift {hN : 0 < N} [CompactSpace (closure Ω)]
    (X : SysContext hN Ω T a b p p0 C)
    (hset : ∀ k, LamLou.IsParabolicObliqueSetting Ω T (a k) (b k) (fun _ => 0) (p k) (p0 k))
    (hC : ContinuousOn C (closure Ω ×ˢ Set.Icc 0 T))
    (hper : ∀ x ∈ closure Ω, ∀ t : ℝ,
      (∀ k, a k (x, t + T) = a k (x, t) ∧ b k (x, t + T) = b k (x, t)) ∧
        C (x, t + T) = C (x, t))
    (hpper : ∀ k, ∀ x ∈ frontier Ω, ∀ t : ℝ,
      p k (x, t + T) = p k (x, t) ∧ p0 k (x, t + T) = p0 k (x, t))
    (hp : ∀ k, ∃ θ L : ℝ, 1 / 2 < θ ∧ θ ≤ 1 ∧ ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω, ∀ t s : ℝ,
      ‖p k (x, t) - p k (y, s)‖ ≤ L * (dist x y + |t - s| ^ θ) ∧
        |p0 k (x, t) - p0 k (y, s)| ≤ L * (dist x y + |t - s| ^ θ))
    (hcoop : ∀ k l, k ≠ l → ∀ X ∈ Ω ×ˢ Set.Ioc 0 T, 0 ≤ C X k l) :
    SysContext.StartHyp X := by
  intro s hs hsT k ψ hψ2 hψs hψsupp hψnn hψne
  have hT := X.hT
  set h : EuclideanSpace ℝ (Fin N) × ℝ := ((0 : EuclideanSpace ℝ (Fin N)), s) with hh
  set h' : EuclideanSpace ℝ (Fin N) × ℝ := ((0 : EuclideanSpace ℝ (Fin N)), -s) with hh'
  have hYY : ∀ Y : EuclideanSpace ℝ (Fin N) × ℝ, Y + h' + h = Y := fun Y => by
    ext <;> simp [hh, hh']
  obtain ⟨hset', hC', hper', hpper', hp', hcoop'⟩ :=
    shift_hyp s hT hset hC hper hpper hp hcoop
  obtain ⟨Xs⟩ := nonempty_sysContext (a := fun k X => a k (X + h)) (b := fun k X => b k (X + h))
    (p := fun k X => p k (X + h)) (p0 := fun k X => p0 k (X + h)) (C := fun X => C (X + h))
    hN hT hset' hC' hper' hpper' hp' hcoop'
  have hψL : (⟨fun x : closure Ω => ψ x, hψ2.continuous.comp continuous_subtype_val⟩ :
      C(closure Ω, ℝ)) ∈ Xs.Linf k := Xs.mem_Linf.2 fun q hq =>
    mem_liftSet_of_compactSupport (Xs.hS k q T hq hT) hψ2 hψs hψsupp
  obtain ⟨Kh, hKh⟩ := Xs.svInf.hL k
  obtain ⟨g', hg', hg'0, -⟩ := hKh _ hψL
  have hg'0' : ∀ x ∈ closure Ω, g' (x, 0) = ψ x := fun x hx => hg'0 ⟨x, hx⟩
  -- positivity of `g'`
  have hscs := scalarPos Xs hset' hper' hpper' hp'
  obtain ⟨x₂, hx₂Ω, hx₂⟩ := hψne
  have hg'pos := hscs k g' hg'.isEvolSol (fun x hx => by rw [hg'0' x hx]; exact hψnn x)
    ⟨x₂, subset_closure hx₂Ω, by rw [hg'0' x₂ (subset_closure hx₂Ω)]; exact hx₂⟩
  have hg'nn := hg'.isEvolSol.nonneg (Xs.hH k) (fun x hx => by rw [hg'0' x hx]; exact hψnn x)
  -- translation back to `[s, s + T]`
  have htr := IsSrcSol.translate (-s) (a := fun Y => symmT (fun X => a k (X + h)) Y)
    (a' := symmT (a k)) (b := fun Y => b k (Y + h)) (b' := b k) (c := fun _ => 0)
    (c' := fun _ => 0) (p := ptOf (Xs.β k)) (p' := ptOf (X.β k)) (p0 := p0Of (Xs.γ k))
    (p0' := p0Of (X.γ k)) (fun Y _ => ⟨by
      ext i j; simp only [symmT_apply, ← hh', hYY], by simp only [← hh', hYY], by simp⟩)
    (fun Y hY => by
      obtain ⟨e1, e2⟩ := X.heq k Y hY
      obtain ⟨e3, e4⟩ := Xs.heq k (Y + h') ⟨by simpa [hh'] using hY.1, mem_univ _⟩
      rw [← hh', e1, e2, e3, e4]
      simp [hYY]) hg'
  have e0 : (0 : ℝ) - -s = s := by ring
  have eT : T - -s = T + s := by ring
  rw [e0, eT] at htr
  have hev : ∀ (x : EuclideanSpace ℝ (Fin N)) (t : ℝ), ((x, t) : EuclideanSpace ℝ (Fin N) × ℝ) +
      ((0 : EuclideanSpace ℝ (Fin N)), -s) = (x, t - s) := fun x t => by
    ext <;> simp [sub_eq_add_neg]
  refine ⟨fun Y => g' (Y + ((0 : EuclideanSpace ℝ (Fin N)), -s)),
    htr.mono_right (by linarith), fun x hx => ?_, fun x hx => ?_, fun Y hY => ?_⟩
  · dsimp only; rw [hev, sub_self]; exact hg'0' x hx
  · dsimp only; rw [hev]; exact hg'pos x hx (T - s) ⟨by linarith, by linarith⟩
  · obtain ⟨y, t⟩ := Y
    dsimp only; rw [hev]
    exact hg'nn y hY.1 (t - s) ⟨by linarith [hY.2.1], by linarith [hY.2.2]⟩

namespace SysContext

variable {hN : 0 < N} [CompactSpace (closure Ω)]

/-- **Spreading within a component**: `v ≥ 0`, `v_k ≢ 0` give `(Pl v)_k > 0` on `Ω̄`. -/
theorem spread (X : SysContext hN Ω T a b p p0 C)
    (hsc : ∀ k (h : EuclideanSpace ℝ (Fin N) × ℝ → ℝ),
      IsEvolSol Ω (symmT (a k)) (b k) (ptOf (X.β k)) (fun _ => 0) (p0Of (X.γ k)) 0 T h →
      (∀ x ∈ closure Ω, 0 ≤ h (x, 0)) → (∃ x ∈ closure Ω, h (x, 0) ≠ 0) →
      ∀ x ∈ closure Ω, ∀ t ∈ Ioc 0 T, 0 < h (x, t))
    (v : liftSys X.Linf) (hv : ∀ z, 0 ≤ (v : C(closure Ω × Fin K, ℝ)) z) {k : Fin K}
    {x₁ : closure Ω} (hx₁ : (v : C(closure Ω × Fin K, ℝ)) (x₁, k) ≠ 0) (x : closure Ω) :
    0 < ((Pl X v : liftSys X.Linf) : C(closure Ω × Fin K, ℝ)) (x, k) := by
  have hT := X.hT
  set H := X.base hT with hH
  rw [coe_Pl]
  obtain ⟨u, hu, hu0⟩ := liftSys_le H X.svInf v.2
  rw [sysPer_apply H X.svInf v hu hu0]
  have hu0' : ∀ l, ∀ y ∈ closure Ω, 0 ≤ u l (y, 0) := fun l y hy => by
    rw [hu0 (⟨y, hy⟩, l)]; exact hv _
  obtain ⟨Kh, hKh⟩ := X.svInf.hL k
  obtain ⟨hk, hhk, hhk0, -⟩ := hKh (sliceL k (v : C(closure Ω × Fin K, ℝ)))
    (mem_liftSys.1 v.2 k)
  have hhk0' : ∀ y ∈ closure Ω, hk (y, 0) = u k (y, 0) := fun y hy => by
    rw [hhk0 ⟨y, hy⟩, sliceL_apply, hu0 (⟨y, hy⟩, k)]
  have hhknn : ∀ Y ∈ closure Ω ×ˢ Icc 0 T, 0 ≤ hk Y := fun Y hY =>
    hhk.isEvolSol.nonneg (X.hH k) (fun y hy => by rw [hhk0' y hy]; exact hu0' k y hy)
      Y.1 hY.1 Y.2 hY.2
  have hlow := hu.exp_mul_le H hu0' k hhk (fun y hy => (hhk0' y hy).le) hhknn
  have hpos := hsc k hk hhk.isEvolSol (fun y hy => by rw [hhk0' y hy]; exact hu0' k y hy)
    ⟨x₁, x₁.2, by rw [hhk0 x₁]; exact hx₁⟩
  exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) (hpos x x.2 T ⟨hT, le_rfl⟩))
    (hlow x x.2 T ⟨hT.le, le_rfl⟩)

/-- **Strong positivity of `Pl^{K+1}` under irreducibility.** -/
theorem strongPos_of_irred (X : SysContext hN Ω T a b p p0 C) (hstart : StartHyp X)
    (hsc : ∀ k (h : EuclideanSpace ℝ (Fin N) × ℝ → ℝ),
      IsEvolSol Ω (symmT (a k)) (b k) (ptOf (X.β k)) (fun _ => 0) (p0Of (X.γ k)) 0 T h →
      (∀ x ∈ closure Ω, 0 ≤ h (x, 0)) → (∃ x ∈ closure Ω, h (x, 0) ≠ 0) →
      ∀ x ∈ closure Ω, ∀ t ∈ Ioc 0 T, 0 < h (x, t))
    (hR : IsIrred fun k l => ∃ Y ∈ Ω ×ˢ Ioc 0 T, 0 < C Y k l) : StrongPos X (K + 1) := by
  intro v hv hv0 z
  obtain ⟨⟨x₁, l⟩, hx₁⟩ : ∃ z, (v : C(closure Ω × Fin K, ℝ)) z ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hv0 (ContinuousMap.ext hcon)
  set nn : liftSys X.Linf → Prop := fun w => ∀ z, 0 ≤ (w : C(closure Ω × Fin K, ℝ)) z with hnn
  set Pos : liftSys X.Linf → Set (Fin K) :=
    fun w => {k | ∀ x, 0 < (w : C(closure Ω × Fin K, ℝ)) (x, k)} with hPos
  have hmono : ∀ w, nn w → Pos w ⊆ Pos (Pl X w) := fun w hw k hk x =>
    spread X hsc w hw (hk x₁).ne' x
  have hU := iterate_univ (Pl X) nn Pos _ hR (fun w hw z => Pl_nonneg X w hw z) hmono
    (fun w hw k l hl ⟨Y, hY, hCY⟩ => by
      by_cases hkl : k = l
      · subst hkl; exact hmono w hw hl
      · exact fun x => transfer X hstart hsc w hw hkl hl hY hCY x)
    (v := Pl X v) (fun z => Pl_nonneg X v hv z) ⟨l, fun x => spread X hsc v hv hx₁ x⟩
  have hz : z.2 ∈ Pos ((Pl X)^[K] (Pl X v)) := by rw [hU]; exact mem_univ _
  have e : (Pl X ^ (K + 1)) v = (Pl X)^[K] (Pl X v) := by
    rw [pow_apply_eq_iterate, Function.iterate_succ_apply]
  rw [e]
  exact hz z.1

end SysContext

/-- **Lam–Lou, Remark 3.2.3, for `N ≥ 1`.** -/
theorem exists_irred_principal_of_pos (hN : 0 < N) (hK : 1 ≤ K)
    (hset : ∀ k, LamLou.IsParabolicObliqueSetting Ω T (a k) (b k) (fun _ => 0) (p k) (p0 k))
    (hC : ContinuousOn C (closure Ω ×ˢ Set.Icc 0 T))
    (hper : ∀ x ∈ closure Ω, ∀ t : ℝ,
      (∀ k, a k (x, t + T) = a k (x, t) ∧ b k (x, t + T) = b k (x, t)) ∧
        C (x, t + T) = C (x, t))
    (hpper : ∀ k, ∀ x ∈ frontier Ω, ∀ t : ℝ,
      p k (x, t + T) = p k (x, t) ∧ p0 k (x, t + T) = p0 k (x, t))
    (hp : ∀ k, ∃ θ L : ℝ, 1 / 2 < θ ∧ θ ≤ 1 ∧ ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω, ∀ t s : ℝ,
      ‖p k (x, t) - p k (y, s)‖ ≤ L * (dist x y + |t - s| ^ θ) ∧
        |p0 k (x, t) - p0 k (y, s)| ≤ L * (dist x y + |t - s| ^ θ))
    (hcoop : ∀ k l, k ≠ l → ∀ X ∈ Ω ×ˢ Set.Ioc 0 T, 0 ≤ C X k l)
    (hirr : ∃ M : Matrix (Fin K) (Fin K) ℝ,
      (∀ k l, IsLUB ((fun X => C X k l) '' (Ω ×ˢ Set.Ioc 0 T)) (M k l)) ∧
      ∃ m : ℕ, 1 ≤ m ∧ ∃ α : ℝ, 0 < α ∧
        ∀ k l, 0 < ((α • (1 : Matrix (Fin K) (Fin K) ℝ) + M) ^ m) k l) :
    ∃ lam1 : ℝ, LamLou.IsPeriodicParabolicSystemPrincipalEigenvalue Ω T a b C p p0 lam1 := by
  obtain ⟨lam1, ⟨φ, hφne, hφnn, hφ⟩, -⟩ :=
    exists_weak_principal_of_pos hN hK hset hC hper hpper hp hcoop
  set k₀ : Fin K := ⟨0, hK⟩
  have hT : 0 < T := (hset k₀).1.2.1
  have : CompactSpace (closure Ω) :=
    isCompact_iff_compactSpace.mp (setting_isCompact_closure (hset k₀))
  obtain ⟨x₀, hx₀⟩ : Ω.Nonempty := (isSmoothConnectedDomain_iff.mp (hset k₀).1.1).2.nonempty
  obtain ⟨M, hM, m, -, α, -, hpos⟩ := hirr
  have hMnn : ∀ k l, k ≠ l → 0 ≤ M k l := fun k l hkl =>
    (hcoop k l hkl (x₀, T) ⟨hx₀, hT, le_rfl⟩).trans ((hM k l).1 ⟨(x₀, T), ⟨hx₀, hT, le_rfl⟩, rfl⟩)
  have hR0 := isIrred_of_pow_pos hMnn hpos
  have hR : IsIrred fun k l => ∃ Y ∈ Ω ×ˢ Ioc 0 T, 0 < C Y k l := fun Z hZ hZu => by
    obtain ⟨k, hk, l, hl, hkl⟩ := hR0 Z hZ hZu
    exact ⟨k, hk, l, hl, exists_pos_of_isLUB_pos (hM k l) hkl⟩
  obtain ⟨X⟩ := nonempty_sysContext hN hT hset hC hper hpper hp hcoop
  have hsc := scalarPos X hset hper hpper hp
  have hstart := startHyp_of_shift X hset hC hper hpper hp hcoop
  exact ⟨lam1, SysContext.principal_of_strongPos X (by omega)
    (SysContext.strongPos_of_irred X hstart hsc hR) hsc hφne hφnn hφ⟩

end ReactionDiffusionLib.LamLou.Internal.Ch03Per2

end
