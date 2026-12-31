/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch03Per.SysOp
public import ReactionDiffusionLib.LamLou.Internal.Ch03Per.SysHolder
public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.ExtendDense

/-!
# The period map of the cooperative system: compactness and positivity (internal)

Let `L k ⊆ C(Ω̄)` be spaces of initial values for which the scalar homogeneous problems (operator
`∂_t + L_k`, zero-order coefficient `0`) have solutions with a Hölder bound at time `T`, and let
the scalar zero-initial problems with continuous sources have solutions with a Hölder bound at
time `T` (`SysSolvers`; both are supplied by the IVP theorem, `Ch02Evol.holder_at_T` and
`exists_isSrcSol_zero_holder`). Then every tuple of initial values in
`liftSys L = {y : y(·, k) ∈ L k for all k}` is the initial value of a solution of the
cooperative system (`liftSys_le`, Picard iteration `exists_sysSol`), and the period map
`sysPeriod : closure (liftSys L) →L[ℝ] C(Ω̄ × Fin K)` (continuous extension of `y ↦ u(·, T)`)
is compact (`isCompactOperator_sysPeriod`) and positive (`sysPeriod_nonneg`).

Compactness: `u_k = h_k + z_k`, with `h_k` the scalar homogeneous solution from `y_k` and `z_k`
the zero-initial scalar solution with source `∑_ℓ c_{kℓ} u_ℓ` (uniqueness, `IsSrcSol.eqOn`); both
have Hölder bounds at `T` in terms of `‖y‖`, so the image of the unit ball lies in a
componentwise Hölder ball (`isCompact_sysHolderBall`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch03Per.liftSys`
* `ReactionDiffusionLib.LamLou.Internal.Ch03Per.SysSolvers`
* `ReactionDiffusionLib.LamLou.Internal.Ch03Per.sysPeriod`
* `ReactionDiffusionLib.LamLou.Internal.Ch03Per.isCompactOperator_sysPeriod`
* `ReactionDiffusionLib.LamLou.Internal.Ch03Per.sysPeriod_nonneg`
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
  {C : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin K) (Fin K) ℝ} {T lam Λ M : ℝ}

/-- The `k`-th component of a tuple `y ∈ C(Ω̄ × Fin K)`. -/
def sliceL (k : Fin K) : C(closure Ω × Fin K, ℝ) →ₗ[ℝ] C(closure Ω, ℝ) where
  toFun f := f.comp ⟨fun x => (x, k), continuous_id.prodMk continuous_const⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem sliceL_apply (k : Fin K) (f : C(closure Ω × Fin K, ℝ)) (x : closure Ω) :
    sliceL k f x = f (x, k) := rfl

/-- Tuples whose components lie in `L k`. -/
def liftSys (L : Fin K → Submodule ℝ C(closure Ω, ℝ)) : Submodule ℝ C(closure Ω × Fin K, ℝ) :=
  ⨅ k, (L k).comap (sliceL k)

theorem mem_liftSys {L : Fin K → Submodule ℝ C(closure Ω, ℝ)} {y : C(closure Ω × Fin K, ℝ)} :
    y ∈ liftSys L ↔ ∀ k, sliceL k y ∈ L k := by
  simp [liftSys, Submodule.mem_iInf, Submodule.mem_comap]

variable [CompactSpace (closure Ω)]

/-- **Scalar solvers with Hölder bounds at `T`** for the components of the system. -/
structure SysSolvers (Ω : Set (EuclideanSpace ℝ (Fin N))) [CompactSpace (closure Ω)] (T : ℝ)
    (a : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
    (b p : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
    (p0 : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (L : Fin K → Submodule ℝ C(closure Ω, ℝ)) : Prop where
  hZ : ∀ k, ∃ Kc : ℝ, ∀ (F : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (G : ℝ),
    ContinuousOn F (closure Ω ×ˢ Icc 0 T) → 0 ≤ G → (∀ X ∈ closure Ω ×ˢ Icc 0 T, |F X| ≤ G) →
    ∃ z, IsSrcSol Ω (a k) (b k) (p k) (fun _ => 0) (p0 k) 0 T F z ∧
      (∀ x ∈ closure Ω, z (x, 0) = 0) ∧
      ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |z (x, T) - z (y, T)| ≤ Kc * G * dist x y ^ (2 / 3 : ℝ)
  hL : ∀ k, ∃ Kh : ℝ, ∀ y ∈ L k,
    ∃ h, IsSrcSol Ω (a k) (b k) (p k) (fun _ => 0) (p0 k) 0 T (fun _ => 0) h ∧
      (∀ x : closure Ω, h (x, 0) = y x) ∧
      ∀ x ∈ closure Ω, ∀ x' ∈ closure Ω, |h (x, T) - h (x', T)| ≤ Kh * ‖y‖ * dist x x' ^ (2 / 3 : ℝ)

/-- A function continuous on `Ω̄ × [0, T]` is bounded there (`Ω̄` compact). -/
theorem exists_abs_bound {F : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hF : ContinuousOn F (closure Ω ×ˢ Icc 0 T)) :
    ∃ G, 0 ≤ G ∧ ∀ X ∈ closure Ω ×ˢ Icc 0 T, |F X| ≤ G := by
  have hc : IsCompact (closure Ω ×ˢ Icc (0 : ℝ) T) :=
    (isCompact_iff_compactSpace.2 ‹_›).prod isCompact_Icc
  obtain ⟨G, hG⟩ := hc.exists_bound_of_continuousOn hF
  exact ⟨|G|, abs_nonneg _, fun X hX => by
    have := hG X hX; rw [Real.norm_eq_abs] at this; exact this.trans (le_abs_self _)⟩

/-- **Liftable tuples are initial values of solutions of the system.** -/
theorem liftSys_le (H : SysBase Ω lam Λ M T a b p p0 C) {L : Fin K → Submodule ℝ C(closure Ω, ℝ)}
    (Sv : SysSolvers Ω T a b p p0 L) : liftSys L ≤ sysInitSet Ω a b p p0 C T := by
  intro y hy
  rw [mem_liftSys] at hy
  choose Kh hKh using Sv.hL
  choose h hh h0 _hhol using fun k => hKh k _ (hy k)
  obtain ⟨u, hu, hu0⟩ := exists_sysSol H.hT.le H.hH H.hC (fun k F hF => by
    obtain ⟨G, hG0, hG⟩ := exists_abs_bound hF
    obtain ⟨Kc, hKc⟩ := Sv.hZ k
    obtain ⟨z, hz, hz0, -⟩ := hKc F G hF hG0 hG
    exact ⟨z, hz, hz0⟩) hh
  exact ⟨u, hu, fun z => by rw [hu0 z.2 z.1 z.1.2]; exact h0 z.2 z.1⟩

/-- The system operator on liftable tuples. -/
def sysPer (H : SysBase Ω lam Λ M T a b p p0 C) {L : Fin K → Submodule ℝ C(closure Ω, ℝ)}
    (Sv : SysSolvers Ω T a b p p0 L) : liftSys L →ₗ[ℝ] C(closure Ω × Fin K, ℝ) :=
  (sysLin H).comp (Submodule.inclusion (liftSys_le H Sv))

theorem sysPer_apply (H : SysBase Ω lam Λ M T a b p p0 C)
    {L : Fin K → Submodule ℝ C(closure Ω, ℝ)} (Sv : SysSolvers Ω T a b p p0 L)
    (y : liftSys L) {u : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu : IsSysSol Ω a b p p0 C 0 T u)
    (h0 : ∀ z : closure Ω × Fin K, u z.2 (z.1, 0) = (y : C(closure Ω × Fin K, ℝ)) z)
    (z : closure Ω × Fin K) : sysPer H Sv y z = u z.2 (z.1, T) :=
  sysLin_apply H _ hu h0 z

theorem norm_sysPer_le (H : SysBase Ω lam Λ M T a b p p0 C)
    {L : Fin K → Submodule ℝ C(closure Ω, ℝ)} (Sv : SysSolvers Ω T a b p p0 L) (y : liftSys L) :
    ‖sysPer H Sv y‖ ≤ Real.exp (K * M * T) * ‖y‖ :=
  norm_sysLin_le H _

/-- **The period map of the system** on `X = closure (liftSys L)`. -/
def sysPeriod (H : SysBase Ω lam Λ M T a b p p0 C) {L : Fin K → Submodule ℝ C(closure Ω, ℝ)}
    (Sv : SysSolvers Ω T a b p p0 L) : absSpace (liftSys L) →L[ℝ] C(closure Ω × Fin K, ℝ) :=
  absExt _ (sysPer H Sv)

theorem sysPeriod_coe (H : SysBase Ω lam Λ M T a b p p0 C)
    {L : Fin K → Submodule ℝ C(closure Ω, ℝ)} (Sv : SysSolvers Ω T a b p p0 L) (y : liftSys L) :
    sysPeriod H Sv (absIncl _ y) = sysPer H Sv y :=
  absExt_coe (norm_sysPer_le H Sv) y

theorem norm_sysPeriod_le (H : SysBase Ω lam Λ M T a b p p0 C)
    {L : Fin K → Submodule ℝ C(closure Ω, ℝ)} (Sv : SysSolvers Ω T a b p p0 L)
    (y : absSpace (liftSys L)) : ‖sysPeriod H Sv y‖ ≤ Real.exp (K * M * T) * ‖y‖ :=
  norm_absExt_le (norm_sysPer_le H Sv) y

/-- **Positivity of the period map of the system.** -/
theorem sysPeriod_nonneg (H : SysBase Ω lam Λ M T a b p p0 C)
    {L : Fin K → Submodule ℝ C(closure Ω, ℝ)} (Sv : SysSolvers Ω T a b p p0 L)
    (y : absSpace (liftSys L)) (hy : ∀ z, 0 ≤ (y : C(closure Ω × Fin K, ℝ)) z)
    (z : closure Ω × Fin K) : 0 ≤ sysPeriod H Sv y z :=
  absExt_nonneg (Real.exp_pos _).le (norm_sysPer_le H Sv)
    (fun v _ hε h z => sysLin_ge H (Submodule.inclusion _ v) hε h z) y hy z

/-- **Compactness of the period map of the system.** See the module docstring. -/
theorem isCompactOperator_sysPeriod (H : SysBase Ω lam Λ M T a b p p0 C)
    {L : Fin K → Submodule ℝ C(closure Ω, ℝ)} (Sv : SysSolvers Ω T a b p p0 L) :
    IsCompactOperator (sysPeriod H Sv) := by
  choose Kh hKh using Sv.hL
  choose Kc hKc using Sv.hZ
  set R := Real.exp (K * M * T) with hR
  have hR0 : 0 < R := Real.exp_pos _
  set G := K * M * R with hGdef
  have hG0 : 0 ≤ G := by have := H.hM; positivity
  set Kb := ∑ k, (|Kh k| + |Kc k| * G) with hKb
  refine isCompactOperator_absExt hR0.le (norm_sysPer_le H Sv)
    (isCompact_sysHolderBall (R := R) (K := Kb) (by norm_num : (0 : ℝ) < 2 / 3))
    fun y hy1 => ?_
  have hy1' : ‖(y : C(closure Ω × Fin K, ℝ))‖ ≤ 1 := hy1
  obtain ⟨u, hu, hu0⟩ := liftSys_le H Sv y.2
  have happ := sysPer_apply H Sv y hu hu0
  -- sup bound
  have hsup : ∀ k, ∀ X ∈ closure Ω ×ˢ Icc 0 T, |u k X| ≤ R := by
    intro k X hX
    have h1 := hu.abs_le_exp H.hH H.hM (norm_nonneg _) H.hCb' H.hcoop (fun l x hx => by
      rw [hu0 (⟨x, hx⟩, l), ← Real.norm_eq_abs]
      exact (y : C(closure Ω × Fin K, ℝ)).norm_coe_le_norm _) k X.1 hX.1 X.2 hX.2
    refine h1.trans ?_
    calc ‖(y : C(closure Ω × Fin K, ℝ))‖ * Real.exp (K * M * (X.2 - 0)) ≤ 1 * R := by
          refine mul_le_mul hy1' (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le zero_le_one
          have : (0 : ℝ) ≤ K * M := by have := H.hM; positivity
          nlinarith [hX.2.2, hX.2.1]
      _ = R := one_mul R
  refine ⟨fun z => ?_, fun k x x' => ?_⟩
  · rw [happ]
    exact hsup z.2 _ ⟨z.1.2, H.hT.le, le_rfl⟩
  -- Hölder bound of each component
  rw [happ (x, k), happ (x', k)]
  have hyk : sliceL k (y : C(closure Ω × Fin K, ℝ)) ∈ L k := mem_liftSys.1 y.2 k
  obtain ⟨h, hh, hh0, hhol⟩ := hKh k _ hyk
  have hF : ContinuousOn (fun X => ∑ l, C X k l * u l X) (closure Ω ×ˢ Icc 0 T) :=
    continuousOn_finsetSum _ fun l _ =>
      ((continuous_apply l).comp_continuousOn ((continuous_apply k).comp_continuousOn H.hC)).mul
        (hu l).cont
  have hFb : ∀ X ∈ closure Ω ×ˢ Icc 0 T, |∑ l, C X k l * u l X| ≤ G := fun X hX =>
    abs_coupling_le H.hM (H.hCb X hX) (v := fun l => u l X) (fun l => hsup l X hX) k
  obtain ⟨z, hz, hz0, hzhol⟩ := hKc k _ G hF hG0 hFb
  have hsum : IsSrcSol Ω (a k) (b k) (p k) (fun _ => 0) (p0 k) 0 T
      (fun X => ∑ l, C X k l * u l X) (fun X => h X + z X) :=
    (hh.add hz).congr_src fun X _ => zero_add _
  have heq := IsSrcSol.eqOn (H.hH k) (hu k) hsum (fun x hx => by
    rw [hz0 x hx, add_zero, hh0 ⟨x, hx⟩]
    exact hu0 (⟨x, hx⟩, k))
  rw [heq x x.2 T ⟨H.hT.le, le_rfl⟩, heq x' x'.2 T ⟨H.hT.le, le_rfl⟩]
  have hd : 0 ≤ dist (x : EuclideanSpace ℝ (Fin N)) x' ^ (2 / 3 : ℝ) :=
    Real.rpow_nonneg dist_nonneg _
  have hdist : dist x x' = dist (x : EuclideanSpace ℝ (Fin N)) x' := rfl
  have hnk : ‖sliceL k (y : C(closure Ω × Fin K, ℝ))‖ ≤ 1 := by
    refine ((ContinuousMap.norm_le _ zero_le_one).2 fun w => ?_)
    rw [sliceL_apply]
    exact ((y : C(closure Ω × Fin K, ℝ)).norm_coe_le_norm _).trans hy1'
  have h1 := hhol x x.2 x' x'.2
  have h2 := hzhol x x.2 x' x'.2
  have hle1 : Kh k * ‖sliceL k (y : C(closure Ω × Fin K, ℝ))‖ ≤ |Kh k| :=
    calc Kh k * ‖sliceL k (y : C(closure Ω × Fin K, ℝ))‖ ≤
        |Kh k| * ‖sliceL k (y : C(closure Ω × Fin K, ℝ))‖ :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
      _ ≤ |Kh k| * 1 := mul_le_mul_of_nonneg_left hnk (abs_nonneg _)
      _ = |Kh k| := mul_one _
  have hle2 : Kc k * G ≤ |Kc k| * G := mul_le_mul_of_nonneg_right (le_abs_self _) hG0
  have hKbk : |Kh k| + |Kc k| * G ≤ Kb :=
    Finset.single_le_sum (f := fun k => |Kh k| + |Kc k| * G)
      (fun _ _ => by positivity) (Finset.mem_univ k)
  calc |h (↑x, T) + z (↑x, T) - (h (↑x', T) + z (↑x', T))|
      ≤ |h (↑x, T) - h (↑x', T)| + |z (↑x, T) - z (↑x', T)| := by
        rw [show h (↑x, T) + z (↑x, T) - (h (↑x', T) + z (↑x', T)) =
          (h (↑x, T) - h (↑x', T)) + (z (↑x, T) - z (↑x', T)) by ring]
        exact abs_add_le _ _
    _ ≤ |Kh k| * dist (x : EuclideanSpace ℝ (Fin N)) x' ^ (2 / 3 : ℝ) +
        |Kc k| * G * dist (x : EuclideanSpace ℝ (Fin N)) x' ^ (2 / 3 : ℝ) := by
        gcongr
        · exact h1.trans (mul_le_mul_of_nonneg_right hle1 hd)
        · exact h2.trans (mul_le_mul_of_nonneg_right hle2 hd)
    _ = (|Kh k| + |Kc k| * G) * dist (x : EuclideanSpace ℝ (Fin N)) x' ^ (2 / 3 : ℝ) := by
        ring
    _ ≤ Kb * dist x x' ^ (2 / 3 : ℝ) := by
        rw [hdist]; exact mul_le_mul_of_nonneg_right hKbk hd

end ReactionDiffusionLib.LamLou.Internal.Ch03Per

end
