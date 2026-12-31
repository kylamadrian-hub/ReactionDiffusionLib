/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicObliqueSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenBoundarySubsolution
import ReactionDiffusionLib.LamLou.Internal.Ch01Hopf.StrongMaxZero
import ReactionDiffusionLib.LamLou.Internal.Ch03Max.WeakMax

/-!
# Weak maximum principle for cooperative parabolic systems: the theorem (internal)

Lam–Lou, Theorem 3.1.4 (p. 60). The first-time argument described in `WeakMax.lean`.

## Main statements

* `weak_max_of_bdd`: Theorem 3.1.4 with coefficients bounded in `Ω_T` (no continuity).
* `weak_max`: Theorem 3.1.4 as stated (coefficients continuous on `Ω̄_T`).

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §3.1,
  pp. 60–61; Theorem 1.1.9, p. 8.
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Max

open Set Filter Topology ReactionDiffusionLib.LamLou TauCeti.PDE

variable {N K : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

variable {Ω : Set E} {T : ℝ} {a : Fin K → E × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b p : Fin K → E × ℝ → E} {p0 : Fin K → E × ℝ → ℝ} {C : E × ℝ → Matrix (Fin K) (Fin K) ℝ}
  {u : Fin K → E × ℝ → ℝ}

/-- A function continuous on `Ω̄ × [0, T]` and `≤ 0` on `Ω × {0}` is `≤ 0` on `Ω̄ × {0}`. -/
theorem nonpos_closure_bottom (hT : 0 ≤ T) {w : E × ℝ → ℝ}
    (hw : ContinuousOn w (closure Ω ×ˢ Icc 0 T)) (h0 : ∀ x ∈ Ω, w (x, 0) ≤ 0) :
    ∀ x ∈ closure Ω, w (x, 0) ≤ 0 := by
  intro x hx
  have hmem : (x, (0 : ℝ)) ∈ closure (Ω ×ˢ ({0} : Set ℝ)) := by
    rw [closure_prod_eq, closure_singleton]
    exact ⟨hx, rfl⟩
  have hsub : Ω ×ˢ ({0} : Set ℝ) ⊆ closure Ω ×ˢ Icc 0 T :=
    prod_mono subset_closure (by simpa using hT)
  refine ContinuousWithinAt.closure_le hmem ((hw _ ⟨hx, le_rfl, hT⟩).mono hsub)
    continuousWithinAt_const fun Y hY => ?_
  obtain ⟨hY1, hY2⟩ := hY
  rw [mem_singleton_iff] at hY2
  have hY' : Y = (Y.1, 0) := Prod.ext rfl hY2
  rw [hY']
  exact h0 Y.1 hY1

/-- The `ε`-version of `weak_max_of_bdd`: `u_k ≤ ε e^{Mt}` with `M = KΛ + 1`. -/
theorem weak_max_eps {Λ : ℝ}
    (hset : ∀ k, IsParabolicObliqueSetting Ω T (a k) (b k) (fun _ => 0) (p k) (p0 k))
    (hCb : ∀ k l, ∀ X ∈ Ω ×ˢ Ioc 0 T, |C X k l| ≤ Λ)
    (hcoop : ∀ k l, k ≠ l → ∀ X ∈ Ω ×ˢ Ioc 0 T, 0 ≤ C X k l)
    (hu_cont : ∀ k, ContinuousOn (u k) (closure Ω ×ˢ Icc 0 T))
    (h0 : ∀ k, ∀ x ∈ Ω, u k (x, 0) ≤ 0)
    (hu : ∀ k, IsParabolicGenSubsolution (Ω ×ˢ Ioc 0 T) (a k) (b k) (fun _ => 0)
      (fun X _ _ => ∑ l, C X k l * u l X) (u k))
    (hB : ∀ k, IsParabolicGenBoundarySubsolution (frontier Ω ×ˢ Ioc 0 T)
      (closure Ω ×ˢ Icc 0 T) (p k) (p0 k) (fun _ => 0) (u k))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ k, ∀ X ∈ Ω ×ˢ Ioc 0 T, u k X - ε * Real.exp ((K * Λ + 1) * X.2) ≤ 0 := by
  set M : ℝ := K * Λ + 1 with hMdef
  have hM : (K : ℝ) * Λ < M := lt_add_one _
  set v : Fin K → E × ℝ → ℝ := fun k X => u k X - ε * Real.exp (M * X.2) with hvdef
  by_contra hne
  push Not at hne
  obtain ⟨k1, X1, hX1, hvX1⟩ := hne
  obtain ⟨⟨hΩsc, hT, -⟩, -⟩ := hset k1
  rw [isSmoothConnectedDomain_def] at hΩsc
  obtain ⟨hΩs, hΩc⟩ := hΩsc
  obtain ⟨-, hΩb, -⟩ := isSmoothBoundedDomain_iff.1 hΩs
  set Kc := closure Ω ×ˢ Icc 0 T with hKc
  have hKcc : IsCompact Kc :=
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩb.closure).prod isCompact_Icc
  have hvcont : ∀ k, ContinuousOn (v k) Kc := fun k =>
    (hu_cont k).sub (continuousOn_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).continuousOn)
  -- the first time at which some `v_k` reaches `0`
  set Z := ⋃ k, Kc ∩ v k ⁻¹' Ici 0 with hZ
  have hZc : IsCompact Z := hKcc.of_isClosed_subset
    (isClosed_iUnion_of_finite fun k =>
      (hvcont k).preimage_isClosed_of_isClosed hKcc.isClosed isClosed_Ici)
    (iUnion_subset fun k => inter_subset_left)
  have hX1K : X1 ∈ Kc := ⟨subset_closure hX1.1, hX1.2.1.le, hX1.2.2⟩
  have hX1Z : X1 ∈ Z := mem_iUnion.2 ⟨k1, hX1K, hvX1.le⟩
  obtain ⟨Xm, hXmZ, hmin⟩ := hZc.exists_isMinOn ⟨X1, hX1Z⟩ continuous_snd.continuousOn
  obtain ⟨km, hXmK, hvXm⟩ := mem_iUnion.1 hXmZ
  set t0 := Xm.2 with ht0
  have hbefore : ∀ k, ∀ Y ∈ Kc, Y.2 < t0 → v k Y < 0 := by
    intro k Y hY hYt
    by_contra h
    push Not at h
    exact absurd (hmin (mem_iUnion.2 ⟨k, hY, h⟩)) (not_le.2 hYt)
  have hinit : ∀ k, ∀ x ∈ closure Ω, v k (x, 0) < 0 := by
    intro k x hx
    have h := nonpos_closure_bottom hT.le (hu_cont k) (h0 k) x hx
    simp only [hvdef, mul_zero, Real.exp_zero, mul_one]
    linarith
  have ht0pos : 0 < t0 := by
    refine lt_of_le_of_ne hXmK.2.1 fun h => ?_
    have h' := hinit km Xm.1 hXmK.1
    have hXm : Xm = (Xm.1, 0) := Prod.ext rfl h.symm
    rw [← hXm] at h'
    exact absurd (mem_Ici.1 hvXm) (not_le.2 h')
  have ht0T : t0 ≤ T := hXmK.2.2
  have hKt : closure Ω ×ˢ Icc 0 t0 ⊆ Kc := prod_mono subset_rfl (Icc_subset_Icc_right ht0T)
  have hle : ∀ k, ∀ Y ∈ closure Ω ×ˢ Icc 0 t0, v k Y ≤ 0 := by
    intro k Y hY
    have hcl : closure (closure Ω ×ˢ Ico 0 t0) = closure Ω ×ˢ Icc 0 t0 := by
      rw [closure_prod_eq, closure_closure, closure_Ico ht0pos.ne]
    have hsub : closure Ω ×ˢ Ico 0 t0 ⊆ Kc :=
      (prod_mono subset_rfl Ico_subset_Icc_self).trans hKt
    refine ContinuousWithinAt.closure_le (hcl ▸ hY) ((hvcont k Y (hKt hY)).mono hsub)
      continuousWithinAt_const fun Z hZ => (hbefore k Z (hsub hZ) hZ.2.2).le
  have hvXm0 : v km Xm = 0 := le_antisymm (hle km Xm ⟨hXmK.1, hXmK.2.1, le_rfl⟩) hvXm
  -- the scalar problem for `v_{k_m}` on `(0, t₀]`
  have hS : Ω ×ˢ Ioc 0 t0 ⊆ Ω ×ˢ Ioc 0 T := prod_mono subset_rfl (Ioc_subset_Ioc_right ht0T)
  have hset' := setting_restrict (c' := fun _ => -Λ) (hset km) ht0pos ht0T continuousOn_const
  have hsub' := genSub_sub_expBarrier hS km hε hM (fun l X hX => hCb km l X (hS hX))
    (fun l hl X hX => hcoop km l (Ne.symm hl) X (hS hX))
    (fun l X hX => hle l X ⟨subset_closure hX.1, hX.2.1.le, hX.2.2⟩) (hu km)
  have hB' := genBdySub_sub_expBarrier (Γ' := frontier Ω ×ˢ Ioc 0 t0)
    (R' := closure Ω ×ˢ Icc 0 t0) (prod_mono subset_rfl (Ioc_subset_Ioc_right ht0T)) hKt
    (M := M) hε (fun X hX => (hset km).2.2 X ⟨hX.1, hX.2.1.le, hX.2.2.trans ht0T⟩) (hB km)
  have hzero := Ch01Hopf.eq_zero_of_isParabolicObliqueSetting hset' ((hvcont km).mono hKt)
    hsub' hB' (fun x hx => (hinit km x (subset_closure hx)).le)
    (X₀ := Xm) ⟨hXmK.1, ht0pos, le_rfl⟩ hvXm0
  -- contradiction at `t = 0`
  obtain ⟨x, hx⟩ := hΩc.nonempty
  have hmem : (x, (0 : ℝ)) ∈ closure (closure Ω ×ˢ Ioc 0 t0) := by
    rw [closure_prod_eq, closure_closure, closure_Ioc ht0pos.ne]
    exact ⟨subset_closure hx, le_rfl, ht0pos.le⟩
  have hsub2 : closure Ω ×ˢ Ioc 0 t0 ⊆ Kc :=
    (prod_mono subset_rfl Ioc_subset_Icc_self).trans hKt
  have h := ContinuousWithinAt.closure_le (f := fun _ => (0 : ℝ)) hmem continuousWithinAt_const
    ((hvcont km _ ⟨subset_closure hx, le_rfl, hT.le⟩).mono hsub2)
    fun Y hY => (hzero Y hY).ge
  exact absurd h (not_le.2 (hinit km x (subset_closure hx)))

/-- **Lam–Lou, Theorem 3.1.4, with bounded coefficients** (internal). -/
theorem weak_max_of_bdd {Λ : ℝ}
    (hset : ∀ k, IsParabolicObliqueSetting Ω T (a k) (b k) (fun _ => 0) (p k) (p0 k))
    (hCb : ∀ k l, ∀ X ∈ Ω ×ˢ Ioc 0 T, |C X k l| ≤ Λ)
    (hcoop : ∀ k l, k ≠ l → ∀ X ∈ Ω ×ˢ Ioc 0 T, 0 ≤ C X k l)
    (hu_cont : ∀ k, ContinuousOn (u k) (closure Ω ×ˢ Icc 0 T))
    (h0 : ∀ k, ∀ x ∈ Ω, u k (x, 0) ≤ 0)
    (hu : ∀ k, IsParabolicGenSubsolution (Ω ×ˢ Ioc 0 T) (a k) (b k) (fun _ => 0)
      (fun X _ _ => ∑ l, C X k l * u l X) (u k))
    (hB : ∀ k, IsParabolicGenBoundarySubsolution (frontier Ω ×ˢ Ioc 0 T)
      (closure Ω ×ˢ Icc 0 T) (p k) (p0 k) (fun _ => 0) (u k)) :
    ∀ k, ∀ X ∈ Ω ×ˢ Ioc 0 T, u k X ≤ 0 := by
  intro k X hX
  by_contra hpos
  push Not at hpos
  set e := Real.exp ((K * Λ + 1) * X.2) with he
  have hepos : 0 < e := Real.exp_pos _
  have h := weak_max_eps hset hCb hcoop hu_cont h0 hu hB
    (ε := u k X / (2 * e)) (by positivity) k X hX
  rw [← he, div_mul_eq_mul_div, mul_div_mul_right _ _ hepos.ne'] at h
  linarith

/-- **Lam–Lou, Theorem 3.1.4** (internal; coefficients continuous on `Ω̄_T`). -/
theorem weak_max
    (hset : ∀ k, IsParabolicObliqueSetting Ω T (a k) (b k) (fun _ => 0) (p k) (p0 k))
    (hC : ContinuousOn C (closure Ω ×ˢ Icc 0 T))
    (hcoop : ∀ k l, k ≠ l → ∀ X ∈ Ω ×ˢ Ioc 0 T, 0 ≤ C X k l)
    (hu_cont : ∀ k, ContinuousOn (u k) (closure Ω ×ˢ Icc 0 T))
    (h0 : ∀ k, ∀ x ∈ Ω, u k (x, 0) ≤ 0)
    (hu : ∀ k, IsParabolicGenSubsolution (Ω ×ˢ Ioc 0 T) (a k) (b k) (fun _ => 0)
      (fun X _ _ => ∑ l, C X k l * u l X) (u k))
    (hB : ∀ k, IsParabolicGenBoundarySubsolution (frontier Ω ×ˢ Ioc 0 T)
      (closure Ω ×ˢ Icc 0 T) (p k) (p0 k) (fun _ => 0) (u k)) :
    ∀ k, ∀ X ∈ Ω ×ˢ Ioc 0 T, u k X ≤ 0 := by
  intro k
  obtain ⟨⟨hΩsc, -⟩, -⟩ := hset k
  rw [isSmoothConnectedDomain_def] at hΩsc
  obtain ⟨-, hΩb, -⟩ := isSmoothBoundedDomain_iff.1 hΩsc.1
  have hKcc : IsCompact (closure Ω ×ˢ Icc 0 T) :=
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩb.closure).prod isCompact_Icc
  have hbd : ∀ i j : Fin K, ∃ B : ℝ, ∀ X ∈ closure Ω ×ˢ Icc 0 T, |C X i j| ≤ B := by
    intro i j
    obtain ⟨B, hB⟩ := hKcc.exists_bound_of_continuousOn
      ((continuous_id.matrix_elem i j).comp_continuousOn hC)
    exact ⟨B, fun X hX => by simpa using hB X hX⟩
  choose B hB' using hbd
  refine weak_max_of_bdd (Λ := ∑ i, ∑ j, |B i j|) hset (fun i j X hX => ?_) hcoop hu_cont h0 hu
    hB k
  have hXK : X ∈ closure Ω ×ˢ Icc 0 T := ⟨subset_closure hX.1, hX.2.1.le, hX.2.2⟩
  calc |C X i j| ≤ |B i j| := (hB' i j X hXK).trans (le_abs_self _)
    _ ≤ ∑ j', |B i j'| :=
        Finset.single_le_sum (f := fun j' => |B i j'|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ j)
    _ ≤ ∑ i', ∑ j', |B i' j'| :=
        Finset.single_le_sum (f := fun i' => ∑ j', |B i' j'|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)

end ReactionDiffusionLib.LamLou.Internal.Ch03Max
