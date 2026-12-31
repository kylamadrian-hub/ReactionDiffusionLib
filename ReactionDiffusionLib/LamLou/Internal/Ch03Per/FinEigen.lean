/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch03Per.WeakKR
public import ReactionDiffusionLib.LamLou.Internal.Ch03Per.SysHolder
public import Mathlib.Analysis.Complex.Basic

/-!
# Krein–Rutman for positive linear maps of `ℝ^K` (internal)

`exists_fin_eigen`: a linear map `Φ` of `ℝ^K` (`K ≥ 1`) with `Φ y ≥ e^{−M T} y` for `y ≥ 0`
has a nonnegative eigenvector for some `r > 0`, and every complex eigenvalue (eigenpair of real
and imaginary parts) has modulus `≤ r`. Proof: `ℝ^K ≅ C(ℝ⁰̄ × Fin K)` (the closure of the point
domain of `ℝ⁰`), the weak Krein–Rutman theorem `exists_nonneg_eigen` (compactness from the
componentwise Hölder ball, trivially, as the first factor is a point). Used for the cooperative
system (3.9) when `N = 0`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch03Per.exists_fin_eigen`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Per

open Set Filter Topology
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch02Eig

/-- **Krein–Rutman for a positive linear map of `ℝ^K`** (`K ≥ 1`), with `Φ y ≥ δ y` for
`y ≥ 0`, `δ = e^{−M T}`: a nonnegative eigenvector for `r > 0` and `|z| ≤ r` for every complex
eigenvalue (via `exists_nonneg_eigen` on `C(ℝ⁰̄ × Fin K)`). -/
theorem exists_fin_eigen {K : ℕ} (k₀ : Fin K) {M T : ℝ} (Φ : (Fin K → ℝ) → Fin K → ℝ)
    (hlin : ∀ (c : ℝ) (y y' : Fin K → ℝ), Φ (c • y + y') = c • Φ y + Φ y')
    (hGT : ∀ y, (∀ k, 0 ≤ y k) → ∀ k, Real.exp (-M * T) * y k ≤ Φ y k) :
    ∃ r : ℝ, 0 < r ∧ (∃ y : Fin K → ℝ, (∀ k, 0 ≤ y k) ∧ (∃ k, y k ≠ 0) ∧ Φ y = r • y) ∧
      ∀ (z : ℂ) (y₁ y₂ : Fin K → ℝ), (y₁ ≠ 0 ∨ y₂ ≠ 0) → Φ y₁ = z.re • y₁ - z.im • y₂ →
        Φ y₂ = z.im • y₁ + z.re • y₂ → ‖z‖ ≤ r := by
  have h00 : ∀ x : EuclideanSpace ℝ (Fin 0), x = 0 := fun x => Subsingleton.elim x 0
  have h0G : Φ 0 = 0 := by
    funext k
    have h := congrFun (hlin 1 0 0) k
    simp only [one_smul, add_zero, Pi.add_apply, Pi.zero_apply] at h ⊢
    linarith
  -- the monodromy as an operator on `C(Ω̄ × Fin K)`
  have : CompactSpace (closure (univ : Set (EuclideanSpace ℝ (Fin 0)))) :=
    isCompact_iff_compactSpace.mp Set.subsingleton_of_subsingleton.isCompact
  set pt : closure (univ : Set (EuclideanSpace ℝ (Fin 0))) := ⟨0, subset_closure (mem_univ _)⟩
    with hpt
  have hpt' : ∀ x : closure (univ : Set (EuclideanSpace ℝ (Fin 0))), x = pt := fun x =>
    Subtype.ext (h00 _)
  set vec : C(closure (univ : Set (EuclideanSpace ℝ (Fin 0))) × Fin K, ℝ) → Fin K → ℝ :=
    fun f k => f (pt, k) with hvec
  set ofVec : (Fin K → ℝ) → C(closure (univ : Set (EuclideanSpace ℝ (Fin 0))) × Fin K, ℝ) :=
    fun v => ⟨fun z => v z.2,
      continuous_prod_of_discrete_right.2 fun k => continuous_const (y := v k)⟩
    with hofVec
  have hvo : ∀ f, ofVec (vec f) = f := fun f => by
    ext ⟨x, k⟩; simp only [hofVec, hvec, ContinuousMap.coe_mk]; rw [hpt' x]
  set E := (⊤ : Submodule ℝ C(closure (univ : Set (EuclideanSpace ℝ (Fin 0))) × Fin K, ℝ))
    with hE
  have hvecadd : ∀ f g, vec (f + g) = vec f + vec g := fun _ _ => rfl
  have hvecsmul : ∀ (c : ℝ) f, vec (c • f) = c • vec f := fun _ _ => rfl
  set L : E →ₗ[ℝ] C(closure (univ : Set (EuclideanSpace ℝ (Fin 0))) × Fin K, ℝ) :=
    { toFun := fun f => ofVec (Φ (vec f))
      map_add' := fun f g => by
        ext z
        have := hlin 1 (vec f) (vec g)
        simp only [one_smul] at this
        simp only [hofVec, Submodule.coe_add, hvecadd, this, ContinuousMap.coe_mk,
          ContinuousMap.add_apply, Pi.add_apply]
      map_smul' := fun c f => by
        ext z
        have := hlin c (vec f) 0
        simp only [add_zero, h0G] at this
        simp only [hofVec, Submodule.coe_smul, hvecsmul, this, ContinuousMap.coe_mk,
          ContinuousMap.smul_apply, Pi.smul_apply, RingHom.id_apply] } with hL
  have hLapp : ∀ f : E, ∀ z, L f z = Φ (vec f) z.2 := fun _ _ => rfl
  set one : Fin K → ℝ := fun _ => 1 with hone
  set c₁ : ℝ := ∑ k, Φ one k with hc₁
  have hG1 : ∀ k, 0 ≤ Φ one k := fun k =>
    le_trans (mul_nonneg (Real.exp_pos _).le zero_le_one) (hGT one (fun _ => zero_le_one) k)
  have hc₁0 : 0 ≤ c₁ := Finset.sum_nonneg fun k _ => hG1 k
  have hG1c : ∀ k, Φ one k ≤ c₁ := fun k =>
    Finset.single_le_sum (f := fun k => Φ one k) (fun k _ => hG1 k) (Finset.mem_univ k)
  -- `|Φ y| ≤ R Φ 1` from `|y| ≤ R`
  have hGbd : ∀ (y : Fin K → ℝ) (R : ℝ), 0 ≤ R → (∀ k, |y k| ≤ R) →
      ∀ k, |Φ y k| ≤ R * Φ one k := by
    intro y R hR hy k
    have hp := hGT (R • one + y) (fun l => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hone, mul_one]
      linarith [(abs_le.1 (hy l)).1]) k
    have hm := hGT (R • one + (-1 : ℝ) • y) (fun l => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hone, mul_one]
      linarith [(abs_le.1 (hy l)).2]) k
    have hneg : Φ ((-1 : ℝ) • y) = (-1 : ℝ) • Φ y := by
      have := hlin (-1) y 0
      simpa [h0G] using this
    rw [hlin, hneg] at hm
    rw [hlin] at hp
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hp hm
    have e1 : 0 ≤ Real.exp (-M * T) * (R * one k + y k) := mul_nonneg (Real.exp_pos _).le (by
      simp only [hone, mul_one]; linarith [(abs_le.1 (hy k)).1])
    have e2 : 0 ≤ Real.exp (-M * T) * (R * one k + -1 * y k) := mul_nonneg (Real.exp_pos _).le
      (by simp only [hone, mul_one]; linarith [(abs_le.1 (hy k)).2])
    rw [abs_le]
    constructor <;> linarith
  have hLbd : ∀ f : E, ‖L f‖ ≤ c₁ * ‖f‖ := by
    intro f
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun z => ?_
    rw [hLapp, Real.norm_eq_abs]
    have h1 := hGbd (vec f) ‖f‖ (norm_nonneg _) (fun k => by
      rw [← Real.norm_eq_abs]
      exact ((f : C(closure (univ : Set (EuclideanSpace ℝ (Fin 0))) × Fin K, ℝ))).norm_coe_le_norm
        _) z.2
    calc |Φ (vec f) z.2| ≤ ‖f‖ * Φ one z.2 := h1
      _ ≤ ‖f‖ * c₁ := mul_le_mul_of_nonneg_left (hG1c _) (norm_nonneg _)
      _ = c₁ * ‖f‖ := mul_comm _ _
  -- the operator on `X = absSpace E` and Krein–Rutman
  have hmapsX : ∀ f : E, L f ∈ absSpace E := fun f =>
    Submodule.le_topologicalClosure _ (Submodule.mem_top)
  set P := (absExt E L).codRestrict (absSpace E) (absExt_mem hc₁0 hLbd hmapsX) with hP
  have hPc : ∀ f : E, ((P (absIncl E f) : absSpace E) :
      C(closure (univ : Set (EuclideanSpace ℝ (Fin 0))) × Fin K, ℝ)) = L f := fun f => by
    simp only [hP, ContinuousLinearMap.coe_codRestrict_apply]
    exact absExt_coe hLbd f
  have hPcomp : IsCompactOperator P := by
    refine (isCompactOperator_absExt hc₁0 hLbd (isCompact_sysHolderBall (R := c₁) (K := 0)
      (α := 1) one_pos) fun f hf => ⟨fun z => ?_, fun i x x' => ?_⟩).codRestrict _
      (Submodule.isClosed_topologicalClosure _)
    · rw [← Real.norm_eq_abs]
      refine ((L f).norm_coe_le_norm z).trans ((hLbd f).trans ?_)
      calc c₁ * ‖f‖ ≤ c₁ * 1 := mul_le_mul_of_nonneg_left hf hc₁0
        _ = c₁ := mul_one _
    · rw [hpt' x, hpt' x']; simp
  have hPpos : ∀ y : absSpace E, (∀ z, 0 ≤ (y : C(closure (univ : Set (EuclideanSpace ℝ (Fin 0)))
      × Fin K, ℝ)) z) → ∀ z, 0 ≤ (P y : C(closure (univ : Set (EuclideanSpace ℝ (Fin 0)))
      × Fin K, ℝ)) z := by
    intro y hy z
    simp only [hP, ContinuousLinearMap.coe_codRestrict_apply]
    refine absExt_nonneg hc₁0 hLbd (fun f ε hε hf z => ?_) y hy z
    rw [hLapp]
    have h1 := hGbd (vec f + ε • one) 0 le_rfl
    have hp := hGT (vec f + ε • one) (fun k => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hone, mul_one, hvec]
      linarith [hf (pt, k)]) z.2
    have e : Φ (vec f + ε • one) = Φ (vec f) + ε • Φ one := by
      have := hlin 1 (vec f) (ε • one)
      rw [one_smul, one_smul] at this
      rw [this]
      have h2 := hlin ε one 0
      simp only [add_zero, h0G] at h2
      rw [h2]
    rw [e] at hp
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hp
    have e3 : 0 ≤ Real.exp (-M * T) * (vec f z.2 + ε * one z.2) := by
      refine mul_nonneg (Real.exp_pos _).le ?_
      simp only [hone, mul_one, hvec]
      linarith [hf (pt, z.2)]
    have := hG1c z.2
    nlinarith
  set e1 : E := ⟨ofVec one, Submodule.mem_top⟩ with he1
  obtain ⟨r, hr, ⟨u, hu, hu0, hPu⟩, hgap⟩ := exists_nonneg_eigen P hPcomp hPpos
    ⟨absIncl E e1, fun z => by simp [he1, hofVec, hone]⟩
    ⟨absIncl E e1, fun z => by simp [he1, hofVec, hone], fun h0 => by
      have := congrArg (fun w : absSpace E =>
        (w : C(closure (univ : Set (EuclideanSpace ℝ (Fin 0))) × Fin K, ℝ)) (pt, k₀)) h0
      simp [he1, hofVec, hone] at this, Real.exp (-M * T), Real.exp_pos _, fun z => by
      rw [hPc, hLapp, show vec (e1 : C(closure (univ : Set (EuclideanSpace ℝ (Fin 0))) × Fin K, ℝ))
        = one from rfl]
      have := hGT one (fun _ => zero_le_one) z.2
      simpa [he1, hofVec, hone] using this⟩
  -- the eigenvector
  set y : Fin K → ℝ := vec (u : C(closure (univ : Set (EuclideanSpace ℝ (Fin 0))) × Fin K, ℝ))
    with hy
  have hyGT : Φ y = r • y := by
    have h1 := congrArg Subtype.val hPu
    have hu' : absIncl E ⟨(u : C(closure (univ : Set (EuclideanSpace ℝ (Fin 0))) × Fin K, ℝ)),
        Submodule.mem_top⟩ = u := Subtype.ext rfl
    rw [← hu', hPc] at h1
    funext k
    have := congrArg (fun f : C(closure (univ : Set (EuclideanSpace ℝ (Fin 0))) × Fin K, ℝ) =>
      f (pt, k)) h1
    simpa [hLapp, hy, hvec] using this
  have hy0 : ∀ k, 0 ≤ y k := fun k => hu (pt, k)
  have hyne : ∃ k, y k ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hu0
    ext ⟨x, k⟩
    rw [hpt' x]
    exact hcon k
  refine ⟨r, hr, ⟨y, hy0, hyne, hyGT⟩, fun z y₁ y₂ hne h1 h2 => ?_⟩
  refine hgap z ⟨absIncl E ⟨ofVec y₁, Submodule.mem_top⟩, absIncl E ⟨ofVec y₂, Submodule.mem_top⟩,
    ?_, Subtype.ext ?_, Subtype.ext ?_⟩
  · rcases hne with h | h
    · refine Or.inl fun h0 => h (funext fun k => ?_)
      have := congrArg (fun w : absSpace E =>
        (w : C(closure (univ : Set (EuclideanSpace ℝ (Fin 0))) × Fin K, ℝ)) (pt, k)) h0
      simpa [hofVec] using this
    · refine Or.inr fun h0 => h (funext fun k => ?_)
      have := congrArg (fun w : absSpace E =>
        (w : C(closure (univ : Set (EuclideanSpace ℝ (Fin 0))) × Fin K, ℝ)) (pt, k)) h0
      simpa [hofVec] using this
  · rw [hPc]
    ext ⟨x, k⟩
    rw [hLapp, show vec (ofVec y₁) = y₁ from rfl, h1]
    simp [hofVec]
  · rw [hPc]
    ext ⟨x, k⟩
    rw [hLapp, show vec (ofVec y₂) = y₂ from rfl, h2]
    simp [hofVec]

end ReactionDiffusionLib.LamLou.Internal.Ch03Per

end
