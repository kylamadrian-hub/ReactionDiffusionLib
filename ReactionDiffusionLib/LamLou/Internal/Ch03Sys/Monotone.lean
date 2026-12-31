/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Internal.Ch03Sys.Eigen
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Setting
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Shift
import ReactionDiffusionLib.LamLou.Internal.Ch03Sys.DimZero
import ReactionDiffusionLib.LamLou.Internal.Ch03Sys.Principal
import ReactionDiffusionLib.LamLou.Internal.Ch03Sys.Neumann

/-!
# Uniqueness and monotonicity of the principal eigenvalue of cooperative systems

Lam–Lou, §3.2: the principal eigenvalue `λ₁` of (3.11) in the sense of Theorem 3.2.4
(`IsSysWeakPrincipal`) is unique, it equals `r(T k)⁻¹ − k` for the coupled resolvent, and it is
nonincreasing in the coupling matrix: `C ≤ C'` entrywise gives `λ₁(C') ≤ λ₁(C)` (used in the
proof of Corollary 3.2.11, (3.18), where the book derives it from Lemmas 3.2.9–3.2.10).

Route: `C ≤ C'` gives `0 ≤ T_k ≤ T'_k` on the cone (a solution for `C'` is a supersolution for
`C`), and `0 ≤ A ≤ B` gives `r(A) ≤ r(B)` on `C(Ω̄)^K` (`‖A‖ = ‖A 𝟙‖` for positive `A`).

## Main statements

* `gelfandRadius_le_of_sub_mem_sys`, `isSysEigenvalue_of_real`, `IsSysWeakPrincipal.unique`
* `SysResolvent.gelfandRadius_eq`, `SysResolvent.sub_mem`
* `sys_exists_weakPrincipal`, `sys_weakPrincipal_anti`

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Theorem 3.2.4, Corollary 3.2.11, pp. 63–68.
-/

public section

open Set

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Sys

open ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

section Radius

variable {S : Type*} [TopologicalSpace S] [CompactSpace S] {K : ℕ}

/-- A positive operator on `C(S)^K` has `‖A‖ ≤ ‖A 𝟙‖`. -/
theorem norm_le_norm_apply_one_sys {A : (Fin K → C(S, ℝ)) →L[ℝ] (Fin K → C(S, ℝ))}
    (hA : ∀ f ∈ sysCone S K, A f ∈ sysCone S K) : ‖A‖ ≤ ‖A fun _ => 1‖ := by
  set e : Fin K → C(S, ℝ) := fun _ => 1 with he
  refine A.opNorm_le_bound (norm_nonneg _) fun f => ?_
  have hb : ∀ j x, |f j x| ≤ ‖f‖ := fun j x =>
    ((Real.norm_eq_abs _) ▸ (f j).norm_coe_le_norm x).trans (norm_le_pi_norm f j)
  have h1 := hA (‖f‖ • e - f) fun j x => by
    simp only [he, Pi.sub_apply, Pi.smul_apply, ContinuousMap.sub_apply,
      ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one]
    linarith [(abs_le.1 (hb j x)).2]
  have h2 := hA (‖f‖ • e + f) fun j x => by
    simp only [he, Pi.add_apply, Pi.smul_apply, ContinuousMap.add_apply,
      ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one]
    linarith [(abs_le.1 (hb j x)).1]
  rw [map_sub, map_smul] at h1
  rw [map_add, map_smul] at h2
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j =>
    (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
  have g1 := h1 j x
  have g2 := h2 j x
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, ContinuousMap.sub_apply,
    ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul] at g1 g2
  have h3 : A e j x ≤ ‖A e‖ := (le_abs_self _).trans
    (((Real.norm_eq_abs _) ▸ (A e j).norm_coe_le_norm x).trans (norm_le_pi_norm (A e) j))
  have h4 := mul_le_mul_of_nonneg_left h3 (norm_nonneg f)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- **Monotonicity of the spectral radius** on `C(S)^K`: `0 ≤ A ≤ B` on the cone gives
`r(A) ≤ r(B)`. -/
theorem gelfandRadius_le_of_sub_mem_sys {A B : (Fin K → C(S, ℝ)) →L[ℝ] (Fin K → C(S, ℝ))}
    (hA : ∀ f ∈ sysCone S K, A f ∈ sysCone S K)
    (hBA : ∀ f ∈ sysCone S K, B f - A f ∈ sysCone S K) : gelfandRadius A ≤ gelfandRadius B := by
  have hK := isCone_sysCone (S := S) (K := K)
  have hB : ∀ f ∈ sysCone S K, B f ∈ sysCone S K := fun f hf => by
    have := cone_add_mem hK (hBA f hf) (hA f hf)
    rwa [sub_add_cancel] at this
  have hpow : ∀ (T : (Fin K → C(S, ℝ)) →L[ℝ] (Fin K → C(S, ℝ))),
      (∀ f ∈ sysCone S K, T f ∈ sysCone S K) → ∀ n : ℕ, ∀ f ∈ sysCone S K,
        (T ^ n) f ∈ sysCone S K := by
    intro T hT n
    induction n with
    | zero => intro f hf; simpa using hf
    | succ n ih =>
      intro f hf
      rw [pow_succ', clm_mul_apply]
      exact hT _ (ih f hf)
  set e : Fin K → C(S, ℝ) := fun _ => 1 with he
  have heK : e ∈ sysCone S K := fun _ _ => zero_le_one
  have hind : ∀ n : ℕ, (B ^ n) e - (A ^ n) e ∈ sysCone S K := by
    intro n
    induction n with
    | zero => simpa using cone_zero_mem hK
    | succ n ih =>
      have : (B ^ (n + 1)) e - (A ^ (n + 1)) e =
          B ((B ^ n) e - (A ^ n) e) + (B ((A ^ n) e) - A ((A ^ n) e)) := by
        rw [pow_succ', pow_succ', clm_mul_apply, clm_mul_apply, map_sub]
        abel
      rw [this]
      exact cone_add_mem hK (hB _ ih) (hBA _ (hpow A hA n e heK))
  have he1 : ‖e‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ =>
    (ContinuousMap.norm_le _ zero_le_one).2 fun _ => by simp [he]
  refine gelfandRadius_le_of_norm_pow_le 1 fun n => ?_
  rw [one_mul]
  have h0 := norm_le_norm_apply_one_sys (hpow A hA n)
  rw [← he] at h0
  calc ‖A ^ n‖ ≤ ‖(A ^ n) e‖ := h0
    _ ≤ ‖(B ^ n) e‖ := norm_le_of_mem_sysCone (hpow A hA n e heK) (hind n)
    _ ≤ ‖B ^ n‖ * ‖e‖ := (B ^ n).le_opNorm e
    _ ≤ ‖B ^ n‖ * 1 := mul_le_mul_of_nonneg_left he1 (B ^ n).opNorm_nonneg
    _ = ‖B ^ n‖ := mul_one _

end Radius

variable {N K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
  {a : Fin K → EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
  {b p : Fin K → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
  {p0 : Fin K → EuclideanSpace ℝ (Fin N) → ℝ}
  {C C' : EuclideanSpace ℝ (Fin N) → Matrix (Fin K) (Fin K) ℝ}

/-- A real eigenfunction `φ ≢ 0` for `λ ∈ ℝ` makes `λ` an eigenvalue of (3.11). -/
theorem isSysEigenvalue_of_real (hΩ : IsOpen Ω) {lam : ℝ}
    {φ : Fin K → EuclideanSpace ℝ (Fin N) → ℝ} (hne : ∃ j, ∃ x ∈ Ω, φ j x ≠ 0)
    (hφ : ∀ j, IsObliqueStrongSolution Ω (a j) (b j) (fun _ => 0) (p j) (p0 j) (φ j)
      (fun x => ∑ l, C x j l * φ l x + lam * φ j x)) :
    IsSysEigenvalue Ω a b C p p0 lam := by
  obtain ⟨j, x, hx, hx0⟩ := hne
  refine ⟨φ, fun j x => 0 * φ j x, ⟨j, x, hx, Or.inl hx0⟩, fun j => ⟨?_, ?_⟩⟩
  · exact IsObliqueStrongSolution.congr_source hΩ (hφ j) fun y _ => by simp
  · exact IsObliqueStrongSolution.congr_source hΩ (IsObliqueStrongSolution.const_mul (hφ j) 0)
      fun y _ => by simp

/-- **Uniqueness of the principal eigenvalue in the sense of Theorem 3.2.4.** -/
theorem IsSysWeakPrincipal.unique (hΩ : IsOpen Ω) {l₁ l₂ : ℝ}
    (h₁ : IsSysWeakPrincipal Ω a b C p p0 l₁) (h₂ : IsSysWeakPrincipal Ω a b C p p0 l₂) :
    l₁ = l₂ := by
  obtain ⟨⟨φ₁, hne₁, -, hφ₁⟩, hb₁⟩ := h₁
  obtain ⟨⟨φ₂, hne₂, -, hφ₂⟩, hb₂⟩ := h₂
  have e₁ := hb₁ _ (isSysEigenvalue_of_real hΩ hne₂ hφ₂)
  have e₂ := hb₂ _ (isSysEigenvalue_of_real hΩ hne₁ hφ₁)
  simp only [Complex.ofReal_re] at e₁ e₂
  exact le_antisymm e₁ e₂

namespace SysResolvent

variable [CompactSpace (closure Ω)]

/-- The principal eigenvalue in the sense of Theorem 3.2.4 is `r(T k)⁻¹ − k`, `k ≥ k₀`. -/
theorem gelfandRadius_eq (R : SysResolvent Ω a b C p p0) (hΩ : IsOpen Ω) (hK : 0 < K)
    {lam : ℝ} (h : IsSysWeakPrincipal Ω a b C p p0 lam) :
    ∀ k ≥ R.k₀, 0 < lam + k ∧ gelfandRadius (R.T k) = (lam + k)⁻¹ := by
  obtain ⟨lam1, hr, h1, h2⟩ := R.exists_weak_principal hΩ hK
  have := IsSysWeakPrincipal.unique hΩ h ⟨h1, h2⟩
  rw [this]
  exact hr

/-- **Comparison of resolvents:** if `C ≤ C'` in `Ω`, then `T_k ≤ T'_k` on the cone. -/
theorem sub_mem (R : SysResolvent Ω a b C p p0) (R' : SysResolvent Ω a b C' p p0)
    (hΩ : IsOpen Ω) (hC : ContinuousOn C (closure Ω)) (hC' : ContinuousOn C' (closure Ω))
    (hCC' : ∀ j l, ∀ x ∈ Ω, C x j l ≤ C' x j l) {k : ℝ} (hk : k ≥ R.k₀) (hk' : k ≥ R'.k₀) :
    ∀ f ∈ sysCone (closure Ω) K, R'.T k f - R.T k f ∈ sysCone (closure Ω) K := by
  intro f hf
  set φ' := R'.T k f with hφ'
  have hφ'K := R'.pos k hk' f hf
  obtain ⟨w, hw, hs⟩ := R'.exists_sol k hk' f
  have hd : ∀ j l, ContinuousOn (fun x => C' x j l - C x j l) (closure Ω) := fun j l =>
    ((continuous_apply l).comp_continuousOn ((continuous_apply j).comp_continuousOn hC')).sub
      ((continuous_apply l).comp_continuousOn ((continuous_apply j).comp_continuousOn hC))
  let Dc : Fin K → Fin K → C(closure Ω, ℝ) := fun j l => ⟨_, (hd j l).domRestrict⟩
  have hDc : ∀ j l (x : closure Ω), 0 ≤ Dc j l x := fun j l x =>
    nonneg_on_closure (hd j l) (fun y hy => sub_nonneg.2 (hCC' j l y hy)) x x.2
  set H : Fin K → C(closure Ω, ℝ) := fun j => ∑ l, Dc j l * φ' l with hH
  have hHK : H ∈ sysCone (closure Ω) K := fun j x => by
    simp only [hH, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.mul_apply]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (hDc j l x) (hφ'K l x)
  have hw' : ∀ j, IsObliqueStrongSolution Ω (a j) (b j) (fun _ => 0) (p j) (p0 j) (w j)
      (fun x => ∑ l, C x j l * w l x + (∑ l, (C' x j l - C x j l) * w l x +
        (extendClosure Ω (f j) x - k * w j x))) := fun j =>
    IsObliqueStrongSolution.congr_source hΩ (hs j) fun x _ => by
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
  have heq : ∀ j (x : closure Ω), R.T k (f + H) j x = w j x := R.apply_eq k hk w _ hw' (f + H)
    fun j y hy => by
      have hy' := subset_closure hy
      simp only [Pi.add_apply, ContinuousMap.add_apply, hH, ContinuousMap.coe_sum,
        Finset.sum_apply, ContinuousMap.mul_apply, extendClosure_of_mem _ hy']
      have hwy : ∀ l, φ' l ⟨y, hy'⟩ = w l y := fun l => (hw l ⟨y, hy'⟩).symm
      simp only [hwy]
      change _ + ∑ l, (C' y j l - C y j l) * w l y = _
      ring
  have hsplit : φ' - R.T k f = R.T k H := by
    funext j
    ext x
    have := heq j x
    rw [map_add] at this
    simp only [Pi.add_apply, ContinuousMap.add_apply] at this
    simp only [Pi.sub_apply, ContinuousMap.sub_apply, hφ', ← hw j x]
    linarith
  rw [hsplit]
  exact R.pos k hk H hHK

end SysResolvent

/-- **Lam–Lou, Theorem 3.2.4, with uniqueness:** a principal eigenvalue in the sense
of Theorem 3.2.4 exists, and it is unique. -/
theorem sys_exists_weakPrincipal (hK : 1 ≤ K)
    (hset : ∀ j, IsObliqueEllipticSetting Ω (a j) (b j) (fun _ => 0) (p j) (p0 j))
    (hC : ContinuousOn C (closure Ω))
    (hp : ∀ j, ∃ L : NNReal, LipschitzOnWith L (p j) (frontier Ω))
    (hp0 : ∀ j, ∃ L : NNReal, LipschitzOnWith L (p0 j) (frontier Ω))
    (hcoop : ∀ j l, j ≠ l → ∀ x ∈ Ω, 0 ≤ C x j l) :
    ∃! lam1 : ℝ, IsSysWeakPrincipal Ω a b C p p0 lam1 := by
  obtain ⟨lam1, h⟩ := sys_exists_weak_principal hK hset hC hp hp0 hcoop
  exact ⟨lam1, h, fun l hl =>
    IsSysWeakPrincipal.unique (setting_isOpen (hset ⟨0, hK⟩)) hl h⟩

/-- **Monotonicity of the principal eigenvalue in the coupling** (Lam–Lou, (3.18) in the proof
of Corollary 3.2.11): if `C ≤ C'` entrywise in `Ω`, `C` cooperative, then
`λ₁(C') ≤ λ₁(C)`. -/
theorem sys_weakPrincipal_anti (hK : 1 ≤ K)
    (hset : ∀ j, IsObliqueEllipticSetting Ω (a j) (b j) (fun _ => 0) (p j) (p0 j))
    (hC : ContinuousOn C (closure Ω)) (hC' : ContinuousOn C' (closure Ω))
    (hp : ∀ j, ∃ L : NNReal, LipschitzOnWith L (p j) (frontier Ω))
    (hp0 : ∀ j, ∃ L : NNReal, LipschitzOnWith L (p0 j) (frontier Ω))
    (hcoop : ∀ j l, j ≠ l → ∀ x ∈ Ω, 0 ≤ C x j l) (hCC' : ∀ j l, ∀ x ∈ Ω, C x j l ≤ C' x j l)
    {lam lam' : ℝ} (h : IsSysWeakPrincipal Ω a b C p p0 lam)
    (h' : IsSysWeakPrincipal Ω a b C' p p0 lam') : lam' ≤ lam := by
  have hj₀ := hset ⟨0, hK⟩
  have hΩ := setting_isOpen hj₀
  have : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp (setting_isCompact_closure hj₀)
  obtain ⟨R⟩ := exists_sysResolvent_of_pos hK hset hp hp0 hC hcoop
  obtain ⟨R'⟩ := exists_sysResolvent_of_pos hK hset hp hp0 hC'
    fun j l hjl x hx => (hcoop j l hjl x hx).trans (hCC' j l x hx)
  set k := max R.k₀ R'.k₀
  have hk : k ≥ R.k₀ := le_max_left _ _
  have hk' : k ≥ R'.k₀ := le_max_right _ _
  obtain ⟨hp1, hr⟩ := R.gelfandRadius_eq hΩ hK h k hk
  obtain ⟨hp2, hr'⟩ := R'.gelfandRadius_eq hΩ hK h' k hk'
  have hle := gelfandRadius_le_of_sub_mem_sys (R.pos k hk) (R.sub_mem R' hΩ hC hC' hCC' hk hk')
  rw [hr, hr', inv_le_inv₀ hp1 hp2] at hle
  linarith

end ReactionDiffusionLib.LamLou.Internal.Ch03Sys

end
