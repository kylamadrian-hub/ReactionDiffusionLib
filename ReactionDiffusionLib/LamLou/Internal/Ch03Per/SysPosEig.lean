/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch03Per.SysSmooth
public import ReactionDiffusionLib.LamLou.Internal.Ch03Per.SysCompare
public import ReactionDiffusionLib.LamLou.Internal.Ch03Per.WeakKR
public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.StrongPosX

/-!
# A nonnegative eigenvector of the period map of the system (internal)

In the context `SysContext` of Theorem 3.2.1, assume the scalar period maps of the components
(zero-order coefficient `0`) are strongly positive (`Ch02Evol.periodOp_pos`, supplied by
`Ch02Eig.exists_posHyp`). Then:

* `e_k = Φ_k(T) ψ` (`ψ` a nonnegative bump, `Φ_k` the scalar period map) is a strictly positive
  element of `liftSys (Linf X)` (`exists_pos_elem`);
* `u_k(·, T) ≥ e^{−M T} Φ_k(T) e_k` for the solution `u` of the system from `e`
  (`IsSysSol.exp_mul_le`), so `P e ≥ δ e` with `δ > 0`;
* the weak Krein–Rutman theorem (`exists_nonneg_eigen`) gives `r > 0` and a nonnegative
  eigenvector `y ≠ 0` of the period map, which is liftable for every exponent
  (`sysPeriodInf_mem`), and every complex eigenvalue has modulus `≤ r`
  (`exists_sys_nonneg_eigvec`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch03Per.SysContext.exists_sys_nonneg_eigvec`
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Per

open MeasureTheory Set Filter Topology
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch02Eig

/-- A strictly positive continuous function on a compact space has a positive lower bound. -/
theorem exists_pos_lower {S : Type*} [TopologicalSpace S] [CompactSpace S] {f : C(S, ℝ)}
    (hf : ∀ s, 0 < f s) : ∃ m : ℝ, 0 < m ∧ ∀ s, m ≤ f s := by
  rcases isEmpty_or_nonempty S with hS | hS
  · exact ⟨1, one_pos, fun s => isEmptyElim s⟩
  · obtain ⟨s₀, -, hs₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty f.continuous.continuousOn
    exact ⟨f s₀, hf s₀, fun s => hs₀ (mem_univ s)⟩

namespace SysContext

variable {N K : ℕ} {hN : 0 < N} {Ω : Set (EuclideanSpace ℝ (Fin N))} [CompactSpace (closure Ω)]
  {T : ℝ} {a : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b p : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {p0 : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
  {C : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin K) (Fin K) ℝ}

/-- The time-`T` value of a homogeneous solution from `y ∈ Linf X k` is in `Linf X k`. -/
theorem liftOp_mem_Linf (X : SysContext hN Ω T a b p p0 C) (k : Fin K) {y : C(closure Ω, ℝ)}
    (hy : y ∈ X.Linf k) :
    liftOp (X.hS k _ T hq₀ X.hT) ⟨y, (X.mem_Linf.1 hy) _ hq₀⟩ ∈ X.Linf k := by
  have hT := X.hT
  have hT2 : 0 < 2 * T := by linarith
  obtain ⟨-, -, -, -, -, U, -, -, -, -, -, -, hsol, h0, -⟩ :=
    (X.hS k _ T hq₀ hT).lift_solution ((X.mem_Linf.1 hy) _ hq₀)
  refine X.mem_Linf.2 fun q hq => ?_
  have hyq := (X.mem_Linf.1 hy) q hq
  have e : liftOp (X.hS k _ T hq₀ hT) ⟨y, (X.mem_Linf.1 hy) _ hq₀⟩ =
      liftOp (X.hS k q T hq hT) ⟨y, hyq⟩ := by
    ext x
    rw [liftOp_apply (X.hS k _ T hq₀ hT) _ hsol (fun x => h0 x) x,
      liftOp_apply (X.hS k q T hq hT) _ hsol (fun x => h0 x) x]
  rw [e]
  exact liftOp_mem (X.hS k q T hq hT) (X.hS k q (2 * T) hq hT2) (X.hβper k) (X.hγper k) _

/-- **A strictly positive element of `liftSys (Linf X)`** with `P e ≥ δ e`. -/
theorem exists_pos_elem (X : SysContext hN Ω T a b p p0 C) (x₀ : closure Ω)
    (hpos : ∀ k (y : absSpace (liftSet Ω (X.β k) (X.γ k) ((N : ℝ) + 3) T)),
      (∀ x, 0 ≤ (y : C(closure Ω, ℝ)) x) → (∃ x, (y : C(closure Ω, ℝ)) x ≠ 0) →
      ∀ x, 0 < periodOp (X.hS k _ T hq₀ X.hT) y x) :
    ∃ e : liftSys X.Linf, (∀ z, 0 < (e : C(closure Ω × Fin K, ℝ)) z) ∧
      ∃ δ : ℝ, 0 < δ ∧
        ∀ z, δ * (e : C(closure Ω × Fin K, ℝ)) z ≤ sysPer (X.base X.hT) X.svInf e z := by
  have hT := X.hT
  rcases isEmpty_or_nonempty (Fin K) with hK | hK
  · exact ⟨0, fun z => isEmptyElim z.2, 1, one_pos, fun z => isEmptyElim z.2⟩
  obtain ⟨k₀⟩ := hK
  have hΩo : IsOpen Ω := (X.hH k₀).hΩ.isOpen
  obtain ⟨ψ, hψ2, hψs, hψsupp, hψle, x₁, hx₁⟩ := exists_bump_le hΩo (1 : C(closure Ω, ℝ))
    (fun _ => zero_le_one) ⟨x₀, one_ne_zero⟩
  set ψc : C(closure Ω, ℝ) := ⟨fun x : closure Ω => ψ x,
    hψ2.continuous.comp continuous_subtype_val⟩ with hψc
  have hψL : ∀ k, ψc ∈ X.Linf k := fun k => X.mem_Linf.2 fun q hq =>
    mem_liftSet_of_compactSupport (X.hS k q T hq hT) hψ2 hψs hψsupp
  -- the components of `e`
  set ek : Fin K → C(closure Ω, ℝ) := fun k =>
    liftOp (X.hS k _ T hq₀ hT) ⟨ψc, (X.mem_Linf.1 (hψL k)) _ hq₀⟩ with hek
  have hekL : ∀ k, ek k ∈ X.Linf k := fun k => X.liftOp_mem_Linf k (hψL k)
  have hekpos : ∀ k x, 0 < ek k x := by
    intro k x
    have := hpos k (absIncl _ ⟨ψc, (X.mem_Linf.1 (hψL k)) _ hq₀⟩) (fun x => (hψle x).1)
      ⟨x₁, hx₁.ne'⟩ x
    rwa [periodOp_coe] at this
  set e0 : C(closure Ω × Fin K, ℝ) := ⟨fun z => ek z.2 z.1,
    continuous_prod_of_discrete_right.2 fun k => (ek k).continuous⟩ with he0
  have hslice : ∀ k, sliceL k e0 = ek k := fun k => by ext x; rfl
  have he0L : e0 ∈ liftSys X.Linf := mem_liftSys.2 fun k => by rw [hslice]; exact hekL k
  refine ⟨⟨e0, he0L⟩, fun z => hekpos z.2 z.1, ?_⟩
  -- the lower bound `P e ≥ δ e`
  obtain ⟨u, hu, hu0⟩ := liftSys_le (X.base hT) X.svInf he0L
  have happ := sysPer_apply (X.base hT) X.svInf ⟨e0, he0L⟩ hu hu0
  choose Kh hKh using X.svInf.hL
  choose h hh hh0 _hhol using fun k => hKh k (ek k) (hekL k)
  have hhnn : ∀ k, ∀ Y ∈ closure Ω ×ˢ Icc 0 T, 0 ≤ h k Y := fun k Y hY =>
    (hh k).isEvolSol.nonneg (X.hH k) (fun x hx => by rw [hh0 k ⟨x, hx⟩]; exact (hekpos k _).le)
      Y.1 hY.1 Y.2 hY.2
  have hlow := fun k => hu.exp_mul_le (X.base hT) (fun l x hx => by
    rw [hu0 (⟨x, hx⟩, l)]; exact (hekpos l _).le) k (hh k)
    (fun x hx => by rw [hh0 k ⟨x, hx⟩, hu0 (⟨x, hx⟩, k)]; rfl) (hhnn k)
  -- `h_k(·, T)` is strictly positive
  have hhT : ∀ k (x : closure Ω), 0 < h k (x, T) := by
    intro k x
    have hm : ek k ∈ liftSet Ω (X.β k) (X.γ k) ((N : ℝ) + 3) T := (X.mem_Linf.1 (hekL k)) _ hq₀
    have h1 := hpos k (absIncl _ ⟨ek k, hm⟩) (fun x => (hekpos k x).le) ⟨x, (hekpos k x).ne'⟩ x
    rw [periodOp_coe, liftOp_apply (X.hS k _ T hq₀ hT) _ (hh k).isEvolSol (hh0 k) x] at h1
    exact h1
  set g : C(closure Ω × Fin K, ℝ) := ⟨fun z => h z.2 (z.1, T),
    continuous_prod_of_discrete_right.2 fun k =>
      (hh k).cont.comp_continuous (continuous_subtype_val.prodMk continuous_const)
        fun x => ⟨x.2, hT.le, le_rfl⟩⟩ with hg
  obtain ⟨m, hm0, hm⟩ := exists_pos_lower (f := g) fun z => hhT z.2 z.1
  have hnorm0 : 0 < ‖e0‖ := by
    have h1 := hekpos k₀ x₀
    have h2 : |e0 (x₀, k₀)| ≤ ‖e0‖ := by
      rw [← Real.norm_eq_abs]; exact e0.norm_coe_le_norm _
    have : e0 (x₀, k₀) = ek k₀ x₀ := rfl
    rw [this, abs_of_pos h1] at h2
    linarith
  set E := Real.exp (-X.M * T) with hE
  have hE0 : 0 < E := Real.exp_pos _
  refine ⟨E * m / ‖e0‖, by positivity, fun z => ?_⟩
  have hez : e0 z ≤ ‖e0‖ := (le_abs_self _).trans (by
    rw [← Real.norm_eq_abs]; exact e0.norm_coe_le_norm _)
  have hez0 : 0 ≤ e0 z := (hekpos z.2 z.1).le
  rw [happ]
  calc E * m / ‖e0‖ * e0 z ≤ E * m / ‖e0‖ * ‖e0‖ :=
        mul_le_mul_of_nonneg_left hez (by positivity)
    _ = E * m := by field_simp
    _ ≤ E * h z.2 (z.1, T) := mul_le_mul_of_nonneg_left (hm z) hE0.le
    _ ≤ u z.2 (z.1, T) := hlow z.2 z.1 z.1.2 T ⟨hT.le, le_rfl⟩

/-- **A nonnegative eigenvector of the period map of the system** (weak Krein–Rutman), liftable
for every exponent, and the bound `|z| ≤ r` for every complex eigenvalue on liftable tuples. -/
theorem exists_sys_nonneg_eigvec (X : SysContext hN Ω T a b p p0 C) (x₀ : closure Ω)
    (k₀ : Fin K) (hpos : ∀ k (y : absSpace (liftSet Ω (X.β k) (X.γ k) ((N : ℝ) + 3) T)),
      (∀ x, 0 ≤ (y : C(closure Ω, ℝ)) x) → (∃ x, (y : C(closure Ω, ℝ)) x ≠ 0) →
      ∀ x, 0 < periodOp (X.hS k _ T hq₀ X.hT) y x) :
    ∃ r : ℝ, 0 < r ∧
      (∃ y : liftSys X.Linf, (∀ z, 0 ≤ (y : C(closure Ω × Fin K, ℝ)) z) ∧
        (y : C(closure Ω × Fin K, ℝ)) ≠ 0 ∧
        sysPer (X.base X.hT) X.svInf y = r • (y : C(closure Ω × Fin K, ℝ))) ∧
      ∀ (z : ℂ) (u₀ v₀ : liftSys X.Linf),
        ((u₀ : C(closure Ω × Fin K, ℝ)) ≠ 0 ∨ (v₀ : C(closure Ω × Fin K, ℝ)) ≠ 0) →
        sysPer (X.base X.hT) X.svInf u₀ =
          z.re • (u₀ : C(closure Ω × Fin K, ℝ)) - z.im • (v₀ : C(closure Ω × Fin K, ℝ)) →
        sysPer (X.base X.hT) X.svInf v₀ =
          z.im • (u₀ : C(closure Ω × Fin K, ℝ)) + z.re • (v₀ : C(closure Ω × Fin K, ℝ)) →
        ‖z‖ ≤ r := by
  set H := X.base X.hT with hH
  set P := sysPeriodX H X.svInf X.sysPerInf_mem with hP
  have hPc : ∀ w : liftSys X.Linf, ((P (absIncl _ w) : absSpace (liftSys X.Linf)) :
      C(closure Ω × Fin K, ℝ)) = sysPer H X.svInf w := fun w => by
    rw [hP, coe_sysPeriodX, sysPeriod_coe]
  obtain ⟨e, hepos, δ, hδ, hδe⟩ := X.exists_pos_elem x₀ hpos
  obtain ⟨r, hr, ⟨u, hu, hu0, hPu⟩, hgap⟩ := exists_nonneg_eigen P
    (isCompactOperator_sysPeriodX H X.svInf X.sysPerInf_mem)
    (fun y hy z => sysPeriod_nonneg H X.svInf y hy z)
    ⟨absIncl _ e, fun z => hepos z⟩
    ⟨absIncl _ e, fun z => (hepos z).le, fun h0 => by
      have := congrArg (fun w : absSpace (liftSys X.Linf) =>
        (w : C(closure Ω × Fin K, ℝ)) (x₀, k₀)) h0
      simp only [coe_absIncl, ZeroMemClass.coe_zero, ContinuousMap.zero_apply] at this
      exact (hepos (x₀, k₀)).ne' this, δ, hδ, fun z => by rw [hPc]; exact hδe z⟩
  -- the eigenvector is liftable
  have hPu' : sysPeriod H X.svInf u = r • (u : C(closure Ω × Fin K, ℝ)) := by
    have := congrArg Subtype.val hPu
    rw [hP, coe_sysPeriodX] at this
    exact this
  have hmem := X.sysPeriodInf_mem u
  rw [hPu'] at hmem
  have hu' : (u : C(closure Ω × Fin K, ℝ)) ∈ liftSys X.Linf := by
    have := Submodule.smul_mem _ r⁻¹ hmem
    rwa [smul_smul, inv_mul_cancel₀ hr.ne', one_smul] at this
  have hUe : absIncl (liftSys X.Linf) ⟨u, hu'⟩ = u := Subtype.ext rfl
  refine ⟨r, hr, ⟨⟨u, hu'⟩, hu, fun h0 => hu0 (Subtype.ext h0), ?_⟩, ?_⟩
  · rw [← hPc, hUe, hPu]; rfl
  · intro z u₀ v₀ hne h1 h2
    refine hgap z ⟨absIncl _ u₀, absIncl _ v₀, ?_, Subtype.ext ?_, Subtype.ext ?_⟩
    · rcases hne with h | h
      · exact Or.inl fun h0 => h (congrArg Subtype.val h0)
      · exact Or.inr fun h0 => h (congrArg Subtype.val h0)
    · rw [hPc, h1]; rfl
    · rw [hPc, h2]; rfl

end SysContext

end ReactionDiffusionLib.LamLou.Internal.Ch03Per

end
