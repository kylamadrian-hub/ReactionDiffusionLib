/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch03Per.SysPosEig
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.Items
import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.Bump

/-!
# The period map of the system as an endomorphism (internal)

In the context `SysContext` (`N ≥ 1`):

* `SysContext.Pl`: the period map on liftable tuples `liftSys (Linf X)` as an endomorphism, and
  `SysContext.Pc`, its continuous extension to the closure (`sysPeriodX`); `Pc_pow_absIncl`;
* `SysContext.StrongPos X n`: strong positivity of `Pl^n` on liftable tuples;
* `Pl_nonneg`, `eigvec_pos` (a nonnegative nonzero eigenvector is positive under
  `StrongPos`), `rate_le` (comparison of the eigenvalues of a nonnegative and a positive
  eigenvector), `exists_bump_minorant` (liftable minorants of the nonnegative nonzero elements of
  the closure).

## Main definitions

* `ReactionDiffusionLib.LamLou.Internal.Ch03Per2.SysContext.Pl`
* `ReactionDiffusionLib.LamLou.Internal.Ch03Per2.SysContext.Pc`
* `ReactionDiffusionLib.LamLou.Internal.Ch03Per2.SysContext.StrongPos`
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Per2

open MeasureTheory Set Filter Topology
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch02Eig
  ReactionDiffusionLib.LamLou.Internal.Ch03Per

namespace SysContext

variable {N K : ℕ} {hN : 0 < N} {Ω : Set (EuclideanSpace ℝ (Fin N))} [CompactSpace (closure Ω)]
  {T : ℝ} {a : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b p : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {p0 : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
  {C : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin K) (Fin K) ℝ}

/-- The period map of the system on liftable tuples, as an endomorphism. -/
def Pl (X : SysContext hN Ω T a b p p0 C) : liftSys X.Linf →ₗ[ℝ] liftSys X.Linf :=
  (sysPer (X.base X.hT) X.svInf).codRestrict _ X.sysPerInf_mem

theorem coe_Pl (X : SysContext hN Ω T a b p p0 C) (v : liftSys X.Linf) :
    (((Pl X) v : liftSys X.Linf) : C(closure Ω × Fin K, ℝ)) = sysPer (X.base X.hT) X.svInf v :=
  rfl

/-- The period map of the system on the closure of the liftable tuples. -/
def Pc (X : SysContext hN Ω T a b p p0 C) :
    absSpace (liftSys X.Linf) →L[ℝ] absSpace (liftSys X.Linf) :=
  sysPeriodX (X.base X.hT) X.svInf X.sysPerInf_mem

theorem Pc_absIncl (X : SysContext hN Ω T a b p p0 C) (v : liftSys X.Linf) :
    (Pc X) (absIncl _ v) = absIncl _ ((Pl X) v) := by
  apply Subtype.ext
  rw [Pc, coe_sysPeriodX, sysPeriod_coe]
  rfl

theorem Pc_pow_absIncl (X : SysContext hN Ω T a b p p0 C) (n : ℕ) (v : liftSys X.Linf) :
    ((Pc X) ^ n) (absIncl _ v) = absIncl _ (((Pl X) ^ n) v) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, Pc_absIncl, ih, pow_succ, mul_apply_eq_comp]

theorem isCompactOperator_Pc (X : SysContext hN Ω T a b p p0 C) : IsCompactOperator (Pc X) :=
  isCompactOperator_sysPeriodX _ _ _

theorem Pc_nonneg (X : SysContext hN Ω T a b p p0 C) (y : absSpace (liftSys X.Linf))
    (hy : ∀ z, 0 ≤ (y : C(closure Ω × Fin K, ℝ)) z) (z : closure Ω × Fin K) :
    0 ≤ (((Pc X) y : absSpace (liftSys X.Linf)) : C(closure Ω × Fin K, ℝ)) z :=
  sysPeriod_nonneg _ _ y hy z

/-- **Strong positivity of `Pl^n`** on liftable tuples. -/
def StrongPos (X : SysContext hN Ω T a b p p0 C) (n : ℕ) : Prop :=
  ∀ v : liftSys X.Linf, (∀ z, 0 ≤ (v : C(closure Ω × Fin K, ℝ)) z) →
    (v : C(closure Ω × Fin K, ℝ)) ≠ 0 → ∀ z, 0 < (((Pl X) ^ n) v : C(closure Ω × Fin K, ℝ)) z

theorem Pl_nonneg (X : SysContext hN Ω T a b p p0 C) (v : liftSys X.Linf)
    (hv : ∀ z, 0 ≤ (v : C(closure Ω × Fin K, ℝ)) z) (z : closure Ω × Fin K) :
    0 ≤ (((Pl X) v : liftSys X.Linf) : C(closure Ω × Fin K, ℝ)) z :=
  sysLin_nonneg (X.base X.hT) _ hv z

theorem Pl_pow_eigen (X : SysContext hN Ω T a b p p0 C) {v : liftSys X.Linf} {ρ : ℝ}
    (hv : (Pl X) v = ρ • v) (n : ℕ) : ((Pl X) ^ n) v = ρ ^ n • v := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hv, smul_smul, ← pow_succ]

/-- **A nonnegative nonzero eigenvector is positive** under `StrongPos`. -/
theorem eigvec_pos (X : SysContext hN Ω T a b p p0 C) {n : ℕ} (hstr : (StrongPos X) n)
    {v : liftSys X.Linf} {ρ : ℝ} (hρ : 0 < ρ) (hv : ∀ z, 0 ≤ (v : C(closure Ω × Fin K, ℝ)) z)
    (hv0 : (v : C(closure Ω × Fin K, ℝ)) ≠ 0)
    (hPv : ((Pl X) v : C(closure Ω × Fin K, ℝ)) = ρ • (v : C(closure Ω × Fin K, ℝ))) :
    ∀ z, 0 < (v : C(closure Ω × Fin K, ℝ)) z := by
  have hv' : (Pl X) v = ρ • v := Subtype.ext hPv
  intro z
  have h := hstr v hv hv0 z
  rw [(Pl_pow_eigen X) hv' n] at h
  simp only [SetLike.val_smul, ContinuousMap.smul_apply, smul_eq_mul] at h
  exact pos_of_mul_pos_right h (by positivity)

/-- **Comparison of eigenvalues**: `Pl v₁ = r₁ v₁` with `v₁ ≥ 0`, `v₁ ≢ 0` and `Pl v₂ = r₂ v₂`
with `v₂ > 0` give `r₁ ≤ r₂`. -/
theorem rate_le (X : SysContext hN Ω T a b p p0 C) {v₁ v₂ : liftSys X.Linf} {r₁ r₂ : ℝ}
    (_hv₁ : ∀ z, 0 ≤ (v₁ : C(closure Ω × Fin K, ℝ)) z)
    (hne : ∃ z, 0 < (v₁ : C(closure Ω × Fin K, ℝ)) z)
    (hv₂ : ∀ z, 0 < (v₂ : C(closure Ω × Fin K, ℝ)) z)
    (hP₁ : ((Pl X) v₁ : C(closure Ω × Fin K, ℝ)) = r₁ • (v₁ : C(closure Ω × Fin K, ℝ)))
    (hP₂ : ((Pl X) v₂ : C(closure Ω × Fin K, ℝ)) = r₂ • (v₂ : C(closure Ω × Fin K, ℝ))) :
    r₁ ≤ r₂ := by
  obtain ⟨z₁, hz₁⟩ := hne
  obtain ⟨z₀, -, hmax⟩ := exists_ratio_max isCompact_univ ⟨z₁, mem_univ _⟩
    (v₁ : C(closure Ω × Fin K, ℝ)).continuous.continuousOn
    (v₂ : C(closure Ω × Fin K, ℝ)).continuous.continuousOn fun z _ => hv₂ z
  set κ := (v₁ : C(closure Ω × Fin K, ℝ)) z₀ / (v₂ : C(closure Ω × Fin K, ℝ)) z₀ with hκ
  have hg₀ := hv₂ z₀
  have hκpos : 0 < κ := by
    have := hmax z₁ (mem_univ _)
    by_contra hle
    push Not at hle
    nlinarith [hv₂ z₁]
  have hnn := (Pl_nonneg X) (κ • v₂ - v₁) (fun z => by
    have := hmax z (mem_univ _)
    simp only [Submodule.coe_sub, Submodule.coe_smul, ContinuousMap.sub_apply,
      ContinuousMap.smul_apply, smul_eq_mul]
    linarith) z₀
  rw [map_sub, map_smul, Submodule.coe_sub, Submodule.coe_smul, hP₁, hP₂] at hnn
  simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul] at hnn
  have he : (v₁ : C(closure Ω × Fin K, ℝ)) z₀ = κ * (v₂ : C(closure Ω × Fin K, ℝ)) z₀ := by
    rw [hκ, div_mul_cancel₀ _ hg₀.ne']
  rw [he] at hnn
  have hkw : 0 < κ * (v₂ : C(closure Ω × Fin K, ℝ)) z₀ := mul_pos hκpos hg₀
  nlinarith

/-- **Liftable minorants**: a nonnegative nonzero element of the closure of the liftable
tuples lies above a nonnegative nonzero liftable tuple (a bump in one component). -/
theorem exists_bump_minorant (X : SysContext hN Ω T a b p p0 C)
    (y : absSpace (liftSys X.Linf)) (hy : ∀ z, 0 ≤ (y : C(closure Ω × Fin K, ℝ)) z)
    (hne : ∃ z, (y : C(closure Ω × Fin K, ℝ)) z ≠ 0) :
    ∃ v : liftSys X.Linf, (∀ z, 0 ≤ (v : C(closure Ω × Fin K, ℝ)) z ∧
        (v : C(closure Ω × Fin K, ℝ)) z ≤ (y : C(closure Ω × Fin K, ℝ)) z) ∧
      ∃ z, (v : C(closure Ω × Fin K, ℝ)) z ≠ 0 := by
  obtain ⟨⟨x₁, k⟩, hx₁⟩ := hne
  have hΩo : IsOpen Ω := (X.hH k).hΩ.isOpen
  obtain ⟨ψ, hψ2, hψs, hψsupp, hψle, x₂, hx₂⟩ := exists_bump_le hΩo
    (sliceL k (y : C(closure Ω × Fin K, ℝ))) (fun x => hy (x, k)) ⟨x₁, hx₁⟩
  set ψc : C(closure Ω, ℝ) := ⟨fun x : closure Ω => ψ x,
    hψ2.continuous.comp continuous_subtype_val⟩ with hψc
  have hψL : ψc ∈ X.Linf k := X.mem_Linf.2 fun q hq =>
    mem_liftSet_of_compactSupport (X.hS k q T hq X.hT) hψ2 hψs hψsupp
  set v₀ : C(closure Ω × Fin K, ℝ) := ⟨fun z => if z.2 = k then ψ z.1 else 0,
    continuous_prod_of_discrete_right.2 fun l => by
      by_cases hl : l = k
      · simp only [hl, ite_true]; exact ψc.continuous
      · simp only [hl, ite_false]; exact continuous_const⟩ with hv₀
  have hsl : ∀ l, sliceL l v₀ = if l = k then ψc else 0 := fun l => by
    ext x
    by_cases hl : l = k <;> simp [hv₀, hl, hψc]
  have hv₀L : v₀ ∈ liftSys X.Linf := mem_liftSys.2 fun l => by
    rw [hsl]; split_ifs with hl
    · subst hl; exact hψL
    · exact zero_mem _
  refine ⟨⟨v₀, hv₀L⟩, fun z => ?_, (x₂, k), by simpa [hv₀] using hx₂.ne'⟩
  obtain ⟨x, l⟩ := z
  by_cases hl : l = k
  · subst hl
    simpa [hv₀] using hψle x
  · simpa [hv₀, hl] using hy (x, l)

end SysContext

end ReactionDiffusionLib.LamLou.Internal.Ch03Per2

end
