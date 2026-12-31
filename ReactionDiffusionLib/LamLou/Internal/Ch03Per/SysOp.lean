/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch03Per.SysMax

/-!
# The evolution operator of the cooperative system on `C(Ω̄ × Fin K)` (internal)

A `K`-tuple of initial values is an element of `C(Ω̄ × Fin K, ℝ)` (`Fin K` discrete).
`sysInitSet` is the submodule of initial values of solutions of the cooperative system on
`[0, T]` (`IsSysSol`), and `sysLin : sysInitSet →ₗ[ℝ] C(Ω̄ × Fin K, ℝ)` maps `y` to the
time-`T` value `(x, k) ↦ u_k(x, T)` of any solution with initial value `y` (`sysLin_apply`,
uniqueness `IsSysSol.eqOn`), with `‖sysLin y‖ ≤ e^{K M T} ‖y‖` and the lower bound
`y ≥ −ε ⇒ sysLin y ≥ −e^{K M T} ε` (`IsSysSol.le_exp`). The hypotheses are bundled in
`SysBase` (`|c_{kℓ}| ≤ M` on `Ω̄ × [0, T]`, cooperativity on `Ω × (0, T)`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch03Per.SysBase`
* `ReactionDiffusionLib.LamLou.Internal.Ch03Per.sysInitSet`
* `ReactionDiffusionLib.LamLou.Internal.Ch03Per.sysLin`
* `ReactionDiffusionLib.LamLou.Internal.Ch03Per.sysLin_apply`
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Per

open MeasureTheory Set Filter Topology
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol

variable {N K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
  {a : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b p : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {p0 : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
  {C : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin K) (Fin K) ℝ} {s t T lam Λ M : ℝ}

/-- The standing hypotheses of the cooperative system on `[0, T]`. -/
structure SysBase (Ω : Set (EuclideanSpace ℝ (Fin N))) (lam Λ M T : ℝ)
    (a : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
    (b p : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
    (p0 : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (C : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin K) (Fin K) ℝ) : Prop where
  hH : ∀ k, EvolHyp Ω lam Λ 0 (a k) (b k) (p k) (fun _ => 0) (p0 k)
  hT : 0 < T
  hC : ContinuousOn C (closure Ω ×ˢ Icc 0 T)
  hM : 0 ≤ M
  hCb : ∀ X ∈ closure Ω ×ˢ Icc 0 T, ∀ k l, |C X k l| ≤ M
  hcoop : ∀ k l, k ≠ l → ∀ X ∈ Ω ×ˢ Ioo 0 T, 0 ≤ C X k l

/-- A bound for a coupling matrix continuous on a compact set. -/
theorem exists_coupling_bound {S : Set (EuclideanSpace ℝ (Fin N) × ℝ)} (hS : IsCompact S)
    (hC : ContinuousOn C S) : ∃ M, 0 ≤ M ∧ ∀ X ∈ S, ∀ k l, |C X k l| ≤ M := by
  have hCe : ∀ k l, ContinuousOn (fun X => C X k l) S := fun k l =>
    (continuous_apply l).comp_continuousOn ((continuous_apply k).comp_continuousOn hC)
  choose Mkl hMkl using fun k l => hS.exists_bound_of_continuousOn (hCe k l)
  refine ⟨∑ k, ∑ l, |Mkl k l|, by positivity, fun X hX k l => ?_⟩
  have h0 := hMkl k l X hX
  rw [Real.norm_eq_abs] at h0
  have h1 : |C X k l| ≤ |Mkl k l| := h0.trans (le_abs_self _)
  have h2 : |Mkl k l| ≤ ∑ l', |Mkl k l'| :=
    Finset.single_le_sum (f := fun l' => |Mkl k l'|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ l)
  have h3 : ∑ l', |Mkl k l'| ≤ ∑ k', ∑ l', |Mkl k' l'| :=
    Finset.single_le_sum (f := fun k' => ∑ l', |Mkl k' l'|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ k)
  linarith

namespace IsSysSol

/-- The zero tuple solves the system. -/
theorem zero : IsSysSol Ω a b p p0 C s t (fun _ _ => 0) := fun k =>
  (IsSrcSol.zero (Ω := Ω) (a := a k) (b := b k) (p := p k) (c := fun _ => 0) (p0 := p0 k)
    (s := s) (t := t)).congr_src fun X _ => by simp

/-- The sum of two solutions. -/
theorem add {u v : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu : IsSysSol Ω a b p p0 C s t u) (hv : IsSysSol Ω a b p p0 C s t v) :
    IsSysSol Ω a b p p0 C s t (fun k X => u k X + v k X) := fun k =>
  ((hu k).add (hv k)).congr_src fun X _ => by simp [mul_add, Finset.sum_add_distrib]

/-- A scalar multiple of a solution. -/
theorem smul {u : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (μ : ℝ)
    (hu : IsSysSol Ω a b p p0 C s t u) :
    IsSysSol Ω a b p p0 C s t (fun k X => μ * u k X) := fun k =>
  ((hu k).smul μ).congr_src fun X _ => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring

/-- The negative of a solution. -/
theorem neg {u : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu : IsSysSol Ω a b p p0 C s t u) :
    IsSysSol Ω a b p p0 C s t (fun k X => -u k X) := by
  simpa using hu.smul (-1)

end IsSysSol

/-- The slice `x ↦ u_k(x, t)` of a tuple continuous on `Ω̄ × [s, t]`, as an element of
`C(Ω̄ × Fin K, ℝ)`. -/
def sysSlice (hst : s ≤ t) {u : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu : ∀ k, ContinuousOn (u k) (closure Ω ×ˢ Icc s t)) : C(closure Ω × Fin K, ℝ) :=
  ⟨fun z => u z.2 (z.1, t), continuous_prod_of_discrete_right.2 fun k =>
    (hu k).comp_continuous (continuous_subtype_val.prodMk continuous_const)
      fun x => ⟨x.2, hst, le_rfl⟩⟩

@[simp] theorem sysSlice_apply (hst : s ≤ t) {u : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu : ∀ k, ContinuousOn (u k) (closure Ω ×ˢ Icc s t)) (z : closure Ω × Fin K) :
    sysSlice hst hu z = u z.2 (z.1, t) := rfl

/-- **Initial values of solutions of the system on `[0, T]`.** -/
def sysInitSet (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (a : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
    (b p : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
    (p0 : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (C : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin K) (Fin K) ℝ) (T : ℝ) :
    Submodule ℝ C(closure Ω × Fin K, ℝ) where
  carrier := {y | ∃ u, IsSysSol Ω a b p p0 C 0 T u ∧ ∀ z : closure Ω × Fin K,
    u z.2 (z.1, 0) = y z}
  zero_mem' := ⟨fun _ _ => 0, IsSysSol.zero, fun z => by simp⟩
  add_mem' := by
    rintro f g ⟨u, hu, hu0⟩ ⟨v, hv, hv0⟩
    exact ⟨_, hu.add hv, fun z => by simp [hu0 z, hv0 z]⟩
  smul_mem' := by
    rintro μ f ⟨u, hu, hu0⟩
    exact ⟨_, hu.smul μ, fun z => by simp [hu0 z]⟩

theorem mem_sysInitSet {y : C(closure Ω × Fin K, ℝ)} :
    y ∈ sysInitSet Ω a b p p0 C T ↔
      ∃ u, IsSysSol Ω a b p p0 C 0 T u ∧ ∀ z : closure Ω × Fin K, u z.2 (z.1, 0) = y z :=
  Iff.rfl

/-- The time-`T` value of the chosen solution with initial value `y`. -/
def sysVal (hT : 0 ≤ T) (y : sysInitSet Ω a b p p0 C T) : C(closure Ω × Fin K, ℝ) :=
  sysSlice hT fun k => (y.2.choose_spec.1 k).cont

/-- `sysVal` is the time-`T` value of *any* solution with initial value `y`. -/
theorem sysVal_apply (H : SysBase Ω lam Λ M T a b p p0 C) (y : sysInitSet Ω a b p p0 C T)
    {u : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hu : IsSysSol Ω a b p p0 C 0 T u)
    (h0 : ∀ z : closure Ω × Fin K, u z.2 (z.1, 0) = (y : C(closure Ω × Fin K, ℝ)) z)
    (z : closure Ω × Fin K) : sysVal H.hT.le y z = u z.2 (z.1, T) := by
  have hc := y.2.choose_spec
  refine IsSysSol.eqOn H.hH hc.1 hu H.hM (fun X hX k l => H.hCb X
    ⟨subset_closure hX.1, Ioo_subset_Icc_self hX.2⟩ k l) H.hcoop (fun k x hx => ?_) z.2 z.1
    z.1.2 T ⟨H.hT.le, le_rfl⟩
  rw [hc.2 (⟨x, hx⟩, k), h0 (⟨x, hx⟩, k)]

/-- **The evolution operator of the system**, `y ↦ u(·, T)`. -/
def sysLin (H : SysBase Ω lam Λ M T a b p p0 C) :
    sysInitSet Ω a b p p0 C T →ₗ[ℝ] C(closure Ω × Fin K, ℝ) where
  toFun := sysVal H.hT.le
  map_add' f g := by
    obtain ⟨u, hu, hu0⟩ := f.2
    obtain ⟨v, hv, hv0⟩ := g.2
    ext z
    rw [sysVal_apply H (f + g) (hu.add hv) (fun z => by simp [hu0 z, hv0 z]),
      ContinuousMap.add_apply, sysVal_apply H f hu hu0, sysVal_apply H g hv hv0]
  map_smul' μ f := by
    obtain ⟨u, hu, hu0⟩ := f.2
    ext z
    rw [sysVal_apply H (μ • f) (hu.smul μ) (fun z => by simp [hu0 z]),
      RingHom.id_apply, ContinuousMap.smul_apply, sysVal_apply H f hu hu0, smul_eq_mul]

theorem sysLin_apply (H : SysBase Ω lam Λ M T a b p p0 C) (y : sysInitSet Ω a b p p0 C T)
    {u : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hu : IsSysSol Ω a b p p0 C 0 T u)
    (h0 : ∀ z : closure Ω × Fin K, u z.2 (z.1, 0) = (y : C(closure Ω × Fin K, ℝ)) z)
    (z : closure Ω × Fin K) : sysLin H y z = u z.2 (z.1, T) :=
  sysVal_apply H y hu h0 z

theorem SysBase.hCb' (H : SysBase Ω lam Λ M T a b p p0 C) :
    ∀ X ∈ Ω ×ˢ Ioo 0 T, ∀ k l, |C X k l| ≤ M := fun X hX =>
  H.hCb X ⟨subset_closure hX.1, Ioo_subset_Icc_self hX.2⟩

/-- **Lower bound**: `y ≥ −ε` (`ε ≥ 0`) ⇒ `sysLin y ≥ −e^{K M T} ε`. -/
theorem sysLin_ge (H : SysBase Ω lam Λ M T a b p p0 C) (y : sysInitSet Ω a b p p0 C T)
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ z, -ε ≤ (y : C(closure Ω × Fin K, ℝ)) z)
    (z : closure Ω × Fin K) : -(Real.exp (K * M * T) * ε) ≤ sysLin H y z := by
  obtain ⟨u, hu, hu0⟩ := y.2
  rw [sysLin_apply H y hu hu0]
  have h1 := hu.neg.le_exp H.hH H.hM hε H.hCb' H.hcoop
    (fun k x hx => by linarith [h (⟨x, hx⟩, k), hu0 (⟨x, hx⟩, k)]) z.2 z.1 z.1.2 T
    ⟨H.hT.le, le_rfl⟩
  simp only [sub_zero] at h1
  linarith

/-- **Positivity of the system operator.** -/
theorem sysLin_nonneg (H : SysBase Ω lam Λ M T a b p p0 C) (y : sysInitSet Ω a b p p0 C T)
    (h : ∀ z, 0 ≤ (y : C(closure Ω × Fin K, ℝ)) z) (z : closure Ω × Fin K) :
    0 ≤ sysLin H y z := by
  simpa using sysLin_ge H y le_rfl (fun z => by simpa using h z) z

variable [CompactSpace (closure Ω)]

/-- **Norm bound** `‖sysLin y‖ ≤ e^{K M T} ‖y‖`. -/
theorem norm_sysLin_le (H : SysBase Ω lam Λ M T a b p p0 C) (y : sysInitSet Ω a b p p0 C T) :
    ‖sysLin H y‖ ≤ Real.exp (K * M * T) * ‖y‖ := by
  obtain ⟨u, hu, hu0⟩ := y.2
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun z => ?_
  rw [sysLin_apply H y hu hu0, Real.norm_eq_abs]
  have h1 := hu.abs_le_exp H.hH H.hM (norm_nonneg y) H.hCb' H.hcoop (fun k x hx => by
    rw [hu0 (⟨x, hx⟩, k), ← Real.norm_eq_abs]
    exact (y : C(closure Ω × Fin K, ℝ)).norm_coe_le_norm _) z.2 z.1 z.1.2 T ⟨H.hT.le, le_rfl⟩
  simp only [sub_zero] at h1
  rw [mul_comm (Real.exp _)]
  exact h1

end ReactionDiffusionLib.LamLou.Internal.Ch03Per

end
