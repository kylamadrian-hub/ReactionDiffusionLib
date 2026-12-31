/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch03Per.WeakKR
public import ReactionDiffusionLib.LamLou.Internal.Ch03Per.SysHolder
public import Mathlib.Analysis.Complex.Basic
import ReactionDiffusionLib.LamLou.Internal.Ch03Per2.KRPow

/-!
# Perron–Frobenius through a power for linear maps of `ℝ^K` (internal)

`exists_fin_gap`: a linear map `Φ` of `ℝ^K` with `Φ y ≥ e^{−M T} y` for `y ≥ 0`, some iterate
`Φ^[n]` (`n ≥ 1`) of which maps nonnegative nonzero vectors to positive ones, and a positive
eigenvector `w` for `ρ > 0`: every eigenvector for `ρ` is a multiple of `w`, and some `ε > 0` has
`|z| ≤ ρ − ε` for every complex eigenvalue `z ≠ ρ`. Proof: the operator on
`C(ℝ⁰̄ × Fin K) ≅ ℝ^K` of `Ch03Per.exists_fin_eigen` (same construction, adapted from
`Ch03Per/FinEigen.lean`) and `exists_gap_of_pow`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch03Per2.exists_fin_gap`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Per2

open Set Filter Topology
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch02Eig
  ReactionDiffusionLib.LamLou.Internal.Ch03Per

/-- **Perron–Frobenius through a power on `ℝ^K`.** See the module docstring. -/
theorem exists_fin_gap {K : ℕ} {M T : ℝ} (Φ : (Fin K → ℝ) → Fin K → ℝ)
    (hlin : ∀ (c : ℝ) (y y' : Fin K → ℝ), Φ (c • y + y') = c • Φ y + Φ y')
    (hGT : ∀ y, (∀ k, 0 ≤ y k) → ∀ k, Real.exp (-M * T) * y k ≤ Φ y k) {n : ℕ} (hn : 1 ≤ n)
    (hstr : ∀ y : Fin K → ℝ, (∀ k, 0 ≤ y k) → y ≠ 0 → ∀ k, 0 < (Φ^[n] y) k)
    {ρ : ℝ} (hρ : 0 < ρ) {w : Fin K → ℝ} (hw : ∀ k, 0 < w k) (hΦw : Φ w = ρ • w) :
    (∀ v, Φ v = ρ • v → ∃ κ : ℝ, v = κ • w) ∧
      ∃ ε > 0, ∀ (z : ℂ) (y₁ y₂ : Fin K → ℝ), (y₁ ≠ 0 ∨ y₂ ≠ 0) →
        Φ y₁ = z.re • y₁ - z.im • y₂ → Φ y₂ = z.im • y₁ + z.re • y₂ → z ≠ (ρ : ℂ) →
        ‖z‖ ≤ ρ - ε := by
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
  -- transport
  have hvecP : ∀ f : absSpace E, vec (P f : C(closure (univ : Set (EuclideanSpace ℝ (Fin 0)))
      × Fin K, ℝ)) = Φ (vec f) := fun f => by
    have e : f = absIncl E ⟨(f : C(closure (univ : Set (EuclideanSpace ℝ (Fin 0))) × Fin K, ℝ)),
      Submodule.mem_top⟩ := Subtype.ext rfl
    rw [e, hPc]
    rfl
  have hext : ∀ f g : absSpace E, vec (f : C(closure (univ : Set (EuclideanSpace ℝ (Fin 0)))
      × Fin K, ℝ)) = vec g → f = g := fun f g h => by
    apply Subtype.ext
    rw [← hvo f, ← hvo g, h]
  set ab : (Fin K → ℝ) → absSpace E := fun v => absIncl E ⟨ofVec v, Submodule.mem_top⟩ with hab
  have hvab : ∀ v, vec (ab v : C(closure (univ : Set (EuclideanSpace ℝ (Fin 0))) × Fin K, ℝ))
      = v := fun v => rfl
  have hPpow : ∀ (m : ℕ) (f : absSpace E), vec ((P ^ m) f : C(closure (univ : Set
      (EuclideanSpace ℝ (Fin 0))) × Fin K, ℝ)) = Φ^[m] (vec f) := by
    intro m
    induction m with
    | zero => intro f; rfl
    | succ m ih =>
      intro f
      rw [pow_succ', mul_apply_eq_comp, hvecP, ih, Function.iterate_succ_apply']
  have hstrC : ∀ y : absSpace E, (∀ s, 0 ≤ (y : C(closure (univ : Set (EuclideanSpace ℝ (Fin 0)))
      × Fin K, ℝ)) s) → (∃ s, (y : C(closure (univ : Set (EuclideanSpace ℝ (Fin 0)))
      × Fin K, ℝ)) s ≠ 0) → ∀ s, 0 < ((P ^ n) y : C(closure (univ : Set
      (EuclideanSpace ℝ (Fin 0))) × Fin K, ℝ)) s := by
    intro y hy hne s
    have h1 := hstr (vec y) (fun k => hy (pt, k)) (by
      obtain ⟨⟨x, k⟩, hs⟩ := hne
      intro h0
      apply hs
      rw [hpt' x]
      exact congrFun h0 k) s.2
    rw [← hPpow] at h1
    obtain ⟨x, k⟩ := s
    rw [hpt' x]
    exact h1
  have hPw : P (ab w) = ρ • ab w := hext _ _ (by rw [hvecP, hvab]; exact hΦw)
  obtain ⟨hgeo, ε, hε, hgap⟩ := exists_gap_of_pow P hPcomp hn hstrC hρ (w := ab w)
    (fun s => hw s.2) hPw
  refine ⟨fun v hv => ?_, ε, hε, fun z y₁ y₂ hne h1 h2 hz => ?_⟩
  · obtain ⟨κ, hκ⟩ := hgeo (ab v) (hext _ _ (by rw [hvecP, hvab]; exact hv))
    refine ⟨κ, ?_⟩
    have := congrArg (fun f : absSpace E => vec (f : C(closure (univ : Set
      (EuclideanSpace ℝ (Fin 0))) × Fin K, ℝ))) hκ
    simp only [Submodule.coe_smul] at this
    rw [hvab, hvecsmul, hvab] at this
    exact this
  · refine hgap z ⟨ab y₁, ab y₂, ?_, hext _ _ ?_, hext _ _ ?_⟩ hz
    · rcases hne with h | h
      · exact Or.inl fun h0 => h (by
          have := congrArg (fun f : absSpace E => vec (f : C(closure (univ : Set
            (EuclideanSpace ℝ (Fin 0))) × Fin K, ℝ))) h0
          simp only [ZeroMemClass.coe_zero] at this
          rw [hvab] at this
          rw [this]; funext k; simp [hvec])
      · exact Or.inr fun h0 => h (by
          have := congrArg (fun f : absSpace E => vec (f : C(closure (univ : Set
            (EuclideanSpace ℝ (Fin 0))) × Fin K, ℝ))) h0
          simp only [ZeroMemClass.coe_zero] at this
          rw [hvab] at this
          rw [this]; funext k; simp [hvec])
    · rw [hvecP, hvab, h1]; rfl
    · rw [hvecP, hvab, h2]; rfl

end ReactionDiffusionLib.LamLou.Internal.Ch03Per2

end
