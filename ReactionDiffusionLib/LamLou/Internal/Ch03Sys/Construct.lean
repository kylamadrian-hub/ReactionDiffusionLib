/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Internal.Ch03Sys.Resolvent
import Mathlib.Analysis.Normed.Operator.NormedSpace
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Correspondence
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Setting
import ReactionDiffusionLib.LamLou.Internal.Ch03Sys.Neumann
import ReactionDiffusionLib.LamLou.Internal.Ch03Sys.ScalarFamily
import ReactionDiffusionLib.LamLou.Internal.Ch03Sys.Spectral

/-!
# Construction of the coupled resolvent (Lam–Lou, §3.2, elliptic systems)

For the cooperative system (3.11) with time-independent coefficients in the setting of §1.1
for each component (`N ≥ 1`, `p_j`, `p_j^0` Lipschitz on `∂Ω`, as for Theorem 1.3.6), `C`
continuous on `Ω̄` and `c_{jl} ≥ 0` in `Ω` for `j ≠ l`, the family `SysResolvent` exists.

## Main statements

* `exists_sysResolvent`

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §3.2,
  pp. 62–64.
-/

public section

open Set Filter Topology

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Sys

open ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

/-- **Existence of the coupled resolvent family** (Lam–Lou, §3.2, cooperative elliptic systems):
`T k = ∑ₙ (D P)ⁿ D` on `C(Ω̄)^K` for `k ≥ k₀`. -/
theorem exists_sysResolvent {N K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    [CompactSpace (closure Ω)]
    {a : Fin K → EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {b p : Fin K → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p0 : Fin K → EuclideanSpace ℝ (Fin N) → ℝ}
    {C : EuclideanSpace ℝ (Fin N) → Matrix (Fin K) (Fin K) ℝ}
    (hset : ∀ j, IsObliqueEllipticSetting Ω (a j) (b j) (fun _ => 0) (p j) (p0 j))
    (hN : 0 < N) (hp : ∀ j, ∃ L : NNReal, LipschitzOnWith L (p j) (frontier Ω))
    (hp0 : ∀ j, ∃ L : NNReal, LipschitzOnWith L (p0 j) (frontier Ω))
    (hC : ContinuousOn C (closure Ω)) (hcoop : ∀ j l, j ≠ l → ∀ x ∈ Ω, 0 ≤ C x j l) :
    Nonempty (SysResolvent Ω a b C p p0) := by
  have hfam := fun j => setting_exists_resolvent_family (hset j) hN (hp j) (hp0 j)
  choose s₀ hs₀ R sol hsol hR hcpt hspos hdecay using hfam
  -- the coupling matrix `P = (c_{jl} + M δ_{jl})`
  have hCe : ∀ j l, ContinuousOn (fun x => C x j l) (closure Ω) := fun j l =>
    (continuous_apply l).comp_continuousOn ((continuous_apply j).comp_continuousOn hC)
  let Cc : Fin K → Fin K → C(closure Ω, ℝ) := fun j l => ⟨fun x => C x j l, (hCe j l).domRestrict⟩
  set M : ℝ := ∑ j, ‖Cc j j‖ with hM
  let Cp : Fin K → Fin K → C(closure Ω, ℝ) := fun j l =>
    Cc j l + ContinuousMap.const _ (if j = l then M else 0)
  have hCp : ∀ j l (x : closure Ω), Cp j l x = C x j l + if j = l then M else 0 := fun _ _ _ => rfl
  have hCpnn : ∀ j l x, 0 ≤ Cp j l x := by
    intro j l x
    rw [hCp]
    by_cases hjl : j = l
    · subst hjl
      rw [show (if j = j then M else 0) = M by simp]
      have h1 : |C x j j| ≤ ‖Cc j j‖ := (Real.norm_eq_abs _) ▸ (Cc j j).norm_coe_le_norm x
      have h2 : ‖Cc j j‖ ≤ M := Finset.single_le_sum (f := fun i => ‖Cc i i‖)
        (fun i _ => norm_nonneg _) (Finset.mem_univ j)
      linarith [neg_abs_le (C x j j)]
    · rw [show (if j = l then M else 0) = 0 by simp [hjl], add_zero]
      exact nonneg_on_closure (hCe j l) (hcoop j l hjl) x x.2
  set P := mulCLM Cp with hP
  -- thresholds
  set ε : ℝ := 1 / (2 * (‖P‖ + 1)) with hε
  have hεpos : 0 < ε := by positivity
  choose s₂ hs₂ hs₂' using fun j => hdecay j ε hεpos
  set s₃ : ℝ := ∑ j, |s₂ j| with hs₃
  have hs₃j : ∀ j, s₀ j ≤ s₃ := fun j => (hs₂ j).trans (le_sum_abs s₂ j)
  let D : ℝ → (Fin K → C(closure Ω, ℝ)) →L[ℝ] (Fin K → C(closure Ω, ℝ)) :=
    fun k => diagCLM fun j => R j (k + M)
  have hsk : ∀ k ≥ s₃ - M, ∀ j, s₀ j ≤ k + M := fun k hk j => by linarith [hs₃j j]
  have hDP : ∀ k ≥ s₃ - M, ‖D k * P‖ < 1 := by
    intro k hk
    have hD : ‖D k‖ ≤ ε := norm_diagCLM_le hεpos.le fun j =>
      hs₂' j _ (by linarith [le_sum_abs s₂ j])
    calc ‖D k * P‖ ≤ ‖D k‖ * ‖P‖ := (D k).opNorm_comp_le P
      _ ≤ ε * ‖P‖ := by gcongr
      _ < 1 := by
        rw [hε, div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
        linarith [norm_nonneg P]
  have hRpos : ∀ j, ∀ s ≥ s₀ j, ∀ f : C(closure Ω, ℝ), (∀ x, 0 ≤ f x) → f ≠ 0 →
      ∀ x, 0 < R j s f x := fun j s hs f hf h0 x =>
    pos_of_mem_interior_nonnegCone (hspos j s hs ⟨f, ⟨hf, h0⟩, rfl⟩) x
  have hRnn : ∀ j, ∀ s ≥ s₀ j, ∀ f : C(closure Ω, ℝ), (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ R j s f x := by
    intro j s hs f hf x
    by_cases h0 : f = 0
    · simp [h0]
    · exact (hRpos j s hs f hf h0 x).le
  have hDpos : ∀ k ≥ s₃ - M, ∀ f ∈ sysCone (closure Ω) K, D k f ∈ sysCone (closure Ω) K :=
    fun k hk f hf => diagCLM_mem (fun j => hRnn j _ (hsk k hk j)) hf
  have hPpos : ∀ f ∈ sysCone (closure Ω) K, P f ∈ sysCone (closure Ω) K :=
    fun f hf => mulCLM_mem hCpnn hf
  -- `c_j − s < 0` in `Ω` for the scalar problems
  have hneg : ∀ j, ∀ s ≥ s₀ j, ∀ x ∈ Ω, (fun _ => (0 : ℝ)) x - s < 0 := by
    intro j s hs x hx
    have := hs₀ j x (subset_closure hx)
    simp only at this ⊢
    linarith
  -- the coupling term, pointwise
  have hPw : ∀ (W : Fin K → C(closure Ω, ℝ)) j (x : closure Ω),
      P W j x = ∑ l, C x j l * W l x + M * W j x := by
    intro W j x
    rw [hP, mulCLM_apply_apply]
    simp only [hCp, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  refine ⟨⟨s₃ - M, fun k => neumannResolvent (D k) P, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro k hk
    exact isCompactOperator_neumannResolvent P
      (isCompactOperator_diagCLM fun j => hcpt j _ (hsk k hk j))
  · intro k hk f hf
    exact neumannResolvent_mem isCone_sysCone (hDP k hk) (hDpos k hk) hPpos hf
  · intro k hk w g hw F hF
    let W : Fin K → C(closure Ω, ℝ) := fun j => ⟨fun x => w j x, (hw j).1.domRestrict⟩
    have hWeq : W = neumannResolvent (D k) P F := by
      refine (eq_neumannResolvent_iff (hDP k hk) F W).2 ?_
      funext j
      ext x
      change w j x = R j (k + M) (F j + P W j) x
      refine (apply_eq_of_isObliqueStrongSolution (hset j) (hneg j _ (hsk k hk j))
        (hsol j _ (hsk k hk j)) (hR j _ (hsk k hk j)) (hw j) _ (fun y hy => ?_) x).symm
      rw [ContinuousMap.add_apply, hPw]
      rw [hF j y hy]
      change g j y + k * w j y + (∑ l, C y j l * w l y + M * w j y) = _
      ring
    intro j x
    rw [← hWeq]
    rfl
  · intro k hk F
    set φ := neumannResolvent (D k) P F with hφ
    have hφeq := neumannResolvent_apply_eq (hDP k hk) F
    have hx : ∀ l (y : closure Ω), sol l (k + M) (F l + P φ l) y = φ l y := fun l y => by
      rw [← hR l _ (hsk k hk l)]
      have e := congrArg (fun Φ : Fin K → C(closure Ω, ℝ) => Φ l y) hφeq
      exact e.symm
    refine ⟨fun j => sol j (k + M) (F j + P φ j), fun j x => hx j x, fun j => ?_⟩
    refine IsObliqueStrongSolution.congr_source (setting_isOpen (hset j))
      (isObliqueStrongSolution_sol (hset j) (hsol j _ (hsk k hk j)) (F j + P φ j))
      fun y hy => ?_
    have hy' := subset_closure hy
    have hxy : ∀ l, sol l (k + M) (F l + P φ l) y = φ l ⟨y, hy'⟩ := fun l => hx l ⟨y, hy'⟩
    change extendClosure Ω (F j + P φ j) y - (k + M) * sol j (k + M) (F j + P φ j) y =
      ∑ l, C y j l * sol l (k + M) (F l + P φ l) y +
        (extendClosure Ω (F j) y - k * sol j (k + M) (F j + P φ j) y)
    rw [extendClosure_of_mem _ hy', extendClosure_of_mem _ hy', ContinuousMap.add_apply, hPw]
    simp only [hxy]
    ring
  · intro hK k hk
    set j₀ : Fin K := ⟨0, hK⟩
    obtain ⟨y₀, hy₀⟩ := (setting_isConnected (hset j₀)).nonempty
    have hne : Nonempty (closure Ω) := ⟨⟨y₀, subset_closure hy₀⟩⟩
    set e := R j₀ (k + M) 1 with he
    have h10 : (1 : C(closure Ω, ℝ)) ≠ 0 := fun h =>
      one_ne_zero (congrArg (fun G : C(closure Ω, ℝ) => G ⟨y₀, subset_closure hy₀⟩) h)
    have hepos := hRpos j₀ _ (hsk k hk j₀) 1 (fun _ => zero_le_one) h10
    obtain ⟨x₀, -, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty e.continuous.continuousOn
    set x : Fin K → C(closure Ω, ℝ) := Pi.single j₀ 1 with hxdef
    have hxK : x ∈ sysCone (closure Ω) K := by
      intro j y
      by_cases hj : j = j₀
      · subst hj; simp [hxdef]
      · simp [hxdef, hj]
    have hx0 : x ≠ 0 := fun h => h10 (by simpa [hxdef] using congrFun h j₀)
    have hsub := neumannResolvent_sub_mem isCone_sysCone (hDP k hk) (hDpos k hk) hPpos hxK
    refine lt_of_lt_of_le (hepos x₀) (le_gelfandRadius_of_sub_mem isCone_sysCone
      (fun _ _ h1 h2 => norm_le_of_mem_sysCone h1 h2)
      (fun f hf => neumannResolvent_mem isCone_sysCone (hDP k hk) (hDpos k hk) hPpos hf)
      hxK hx0 (hepos x₀).le ?_)
    intro j y
    have h1 := hsub j y
    have h2 := neumannResolvent_mem isCone_sysCone (hDP k hk) (hDpos k hk) hPpos hxK j y
    simp only [Pi.sub_apply, ContinuousMap.sub_apply, Pi.smul_apply,
      ContinuousMap.smul_apply, smul_eq_mul] at h1 h2 ⊢
    by_cases hj : j = j₀
    · subst hj
      have hDx : D k x j₀ y = e y := by
        change R j₀ (k + M) (x j₀) y = _
        simp [hxdef, he]
      rw [hDx] at h1
      have hx1 : x j₀ y = 1 := by simp [hxdef]
      have hm : e x₀ ≤ e y := hmin (mem_univ y)
      rw [hx1, mul_one]
      linarith
    · simp only [hxdef, Pi.single_eq_of_ne hj, ContinuousMap.zero_apply, mul_zero, sub_zero]
      exact h2
  · intro hirr k hk
    refine neumannResolvent_image_subset_interior (fun j => hRpos j _ (hsk k hk j)) hCpnn
      (fun J hJ hcl => hirr J hJ fun j l hl hjl ⟨y, hy, hpos⟩ => hcl j l hl
        ⟨⟨y, subset_closure hy⟩, by
          rw [hCp, show (if j = l then M else 0) = 0 by simp [hjl], add_zero]
          exact hpos⟩) (hDP k hk)

end ReactionDiffusionLib.LamLou.Internal.Ch03Sys

end
