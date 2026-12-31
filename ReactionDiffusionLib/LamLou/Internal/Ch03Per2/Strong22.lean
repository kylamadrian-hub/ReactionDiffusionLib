/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch03Per2.PerOp
import ReactionDiffusionLib.LamLou.Internal.Ch03Per2.SrcTimeMul

/-!
# Strong positivity of the period map under `inf c_{kℓ} > 0` (internal)

In the context `SysContext` (`N ≥ 1`), with class solutions of the scalar components strongly
positive, and `c_{kℓ} ≥ ε > 0` on `Ω × (0, T]` for `k ≠ ℓ`, the period map is strongly positive on
liftable tuples (`strongPos_of_inf`). For `v ≥ 0`, `v_ℓ ≢ 0`, and the solution `u` of the system
from `v`:

* `u_ℓ ≥ e^{−M t} h_ℓ > 0` on `Ω̄ × (0, T]` (`IsSysSol.exp_mul_le`, `h_ℓ` the scalar solution from
  `v_ℓ`), in particular `u_ℓ(·, T) > 0`;
* for `k ≠ ℓ`, `z = e^{M t} u_k` is a source solution with source
  `e^{M t} ((c_{kk} + M) u_k + ∑_{l ≠ k} c_{kl} u_l) ≥ ε h_ℓ ≥ ε m` on `Ω × (T/2, T)`; with a
  positive scalar solution `g ≤ Γ` of the `k`-th equation (from a bump) and `η = ε m / Γ`, the
  difference `z − η (t − T/2) g` has a nonnegative source and nonnegative value at `T/2`, so
  `u_k(·, T) ≥ e^{−M T} η (T/2) g(·, T) > 0` (`src_nonneg`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch03Per2.SysContext.strongPos_of_inf`
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Per2

open MeasureTheory Set Filter Topology
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch02Eig
  ReactionDiffusionLib.LamLou.Internal.Ch03Per
open scoped ContDiff

namespace SysContext

variable {N K : ℕ} {hN : 0 < N} {Ω : Set (EuclideanSpace ℝ (Fin N))} [CompactSpace (closure Ω)]
  {T : ℝ} {a : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b p : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {p0 : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
  {C : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin K) (Fin K) ℝ}

/-- `∑_l c_{kl} u_l + M u_k ≥ c_{kℓ} u_ℓ` (`ℓ ≠ k`) for `u ≥ 0`, `c_{kl} ≥ 0` (`l ≠ k`),
`|c_{kk}| ≤ M`. -/
theorem coupling_ge {A : Matrix (Fin K) (Fin K) ℝ} {v : Fin K → ℝ} {M : ℝ} {k l : Fin K}
    (hkl : k ≠ l) (hv : ∀ i, 0 ≤ v i) (hA : ∀ i, i ≠ k → 0 ≤ A k i) (hAk : |A k k| ≤ M) :
    A k l * v l ≤ ∑ i, A k i * v i + M * v k := by
  have e : ∑ i, A k i * v i + M * v k = ∑ i, (A k i * v i + if i = k then M * v k else 0) := by
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ k]
    simp only [Finset.mem_univ, ite_true]
  rw [e]
  have hnn : ∀ i ∈ Finset.univ, 0 ≤ A k i * v i + if i = k then M * v k else 0 := by
    intro i _
    by_cases hi : i = k
    · subst hi
      simp only [ite_true]
      have := neg_abs_le (A i i)
      nlinarith [hv i]
    · simp only [hi, ite_false, add_zero]
      exact mul_nonneg (hA i hi) (hv i)
  have h := Finset.single_le_sum hnn (Finset.mem_univ l)
  simp only [(Ne.symm hkl), ite_false, add_zero] at h
  exact h

/-- **Strong positivity of the period map under `inf c_{kℓ} > 0`.** See the module docstring. -/
theorem strongPos_of_inf (X : SysContext hN Ω T a b p p0 C)
    (hsc : ∀ k (h : EuclideanSpace ℝ (Fin N) × ℝ → ℝ),
      IsEvolSol Ω (symmT (a k)) (b k) (ptOf (X.β k)) (fun _ => 0) (p0Of (X.γ k)) 0 T h →
      (∀ x ∈ closure Ω, 0 ≤ h (x, 0)) → (∃ x ∈ closure Ω, h (x, 0) ≠ 0) →
      ∀ x ∈ closure Ω, ∀ t ∈ Ioc 0 T, 0 < h (x, t))
    (hinf : ∀ k l, k ≠ l → ∃ ε : ℝ, 0 < ε ∧ ∀ Y ∈ Ω ×ˢ Ioc 0 T, ε ≤ C Y k l) :
    (StrongPos X) 1 := by
  intro v hv hv0 ⟨x, k⟩
  have hT := X.hT
  set H := X.base hT with hH
  rw [pow_one, coe_Pl]
  obtain ⟨u, hu, hu0⟩ := liftSys_le H X.svInf v.2
  rw [sysPer_apply H X.svInf v hu hu0]
  have hu0' : ∀ l, ∀ y ∈ closure Ω, 0 ≤ u l (y, 0) := fun l y hy => by
    rw [hu0 (⟨y, hy⟩, l)]; exact hv _
  have hunn := hu.nonneg H.hH X.hM H.hCb' H.hcoop hu0'
  obtain ⟨⟨x₁, l⟩, hx₁⟩ : ∃ z, (v : C(closure Ω × Fin K, ℝ)) z ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hv0 (ContinuousMap.ext hcon)
  choose Kh hKh using X.svInf.hL
  -- the scalar solution from `v_l`
  obtain ⟨hl, hhl, hhl0, -⟩ := hKh l (sliceL l (v : C(closure Ω × Fin K, ℝ)))
    (mem_liftSys.1 v.2 l)
  have hhl0' : ∀ y ∈ closure Ω, hl (y, 0) = u l (y, 0) := fun y hy => by
    rw [hhl0 ⟨y, hy⟩, sliceL_apply, hu0 (⟨y, hy⟩, l)]
  have hhlnn : ∀ Y ∈ closure Ω ×ˢ Icc 0 T, 0 ≤ hl Y := fun Y hY =>
    hhl.isEvolSol.nonneg (X.hH l) (fun y hy => by rw [hhl0' y hy]; exact hu0' l y hy)
      Y.1 hY.1 Y.2 hY.2
  have hlow := hu.exp_mul_le H hu0' l hhl (fun y hy => (hhl0' y hy).le) hhlnn
  have hlpos := hsc l hl hhl.isEvolSol (fun y hy => by rw [hhl0' y hy]; exact hu0' l y hy)
    ⟨x₁, x₁.2, by rw [hhl0 x₁]; exact hx₁⟩
  -- positivity of `u_l` on `(0, T]`
  have hulpos : ∀ y ∈ closure Ω, ∀ t ∈ Ioc 0 T, 0 < u l (y, t) := fun y hy t ht =>
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) (hlpos y hy t ht))
      (hlow y hy t (Ioc_subset_Icc_self ht))
  by_cases hkl : k = l
  · subst hkl; exact hulpos x x.2 T ⟨hT, le_rfl⟩
  -- the transfer from `l` to `k`
  obtain ⟨ε, hε, hεC⟩ := hinf k l hkl
  have hK : IsCompact (closure Ω ×ˢ Icc (T / 2) T) :=
    (isCompact_iff_compactSpace.2 ‹_›).prod isCompact_Icc
  obtain ⟨Y₀, hY₀, hmin⟩ := hK.exists_isMinOn ⟨((x : EuclideanSpace ℝ (Fin N)), T),
    x.2, by linarith, le_rfl⟩ (hhl.cont.mono (prod_mono subset_rfl
      (Icc_subset_Icc_left (by linarith))))
  set m := hl Y₀ with hm
  have hm0 : 0 < m := hlpos Y₀.1 hY₀.1 Y₀.2 ⟨by linarith [hY₀.2.1], hY₀.2.2⟩
  -- a positive scalar solution of the `k`-th equation
  have hΩo : IsOpen Ω := (X.hH k).hΩ.isOpen
  obtain ⟨ψ, hψ2, hψs, hψsupp, hψle, x₂, hx₂⟩ := exists_bump_le hΩo (1 : C(closure Ω, ℝ))
    (fun _ => zero_le_one) ⟨x, one_ne_zero⟩
  set ψc : C(closure Ω, ℝ) := ⟨fun y : closure Ω => ψ y,
    hψ2.continuous.comp continuous_subtype_val⟩ with hψc
  have hψL : ψc ∈ X.Linf k := X.mem_Linf.2 fun q hq =>
    mem_liftSet_of_compactSupport (X.hS k q T hq hT) hψ2 hψs hψsupp
  obtain ⟨g, hg, hg0, -⟩ := hKh k ψc hψL
  have hgpos := hsc k g hg.isEvolSol (fun y hy => by rw [hg0 ⟨y, hy⟩]; exact (hψle _).1)
    ⟨x₂, x₂.2, by rw [hg0 x₂]; exact hx₂.ne'⟩
  obtain ⟨Γ, hΓ0, hΓ⟩ := exists_abs_bound hg.cont
  set Γ' := max Γ 1 with hΓ'
  have hΓ'0 : 0 < Γ' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set η := ε * m / Γ' with hη
  have hη0 : 0 < η := by positivity
  -- the comparison on `[T/2, T]`
  set M := X.M with hMdef
  have hz := (src_timeMul (hu k) (m := fun t => Real.exp (M * t))
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).mono_left
    (s' := T / 2) (by linarith)
  have hv' := src_timeMul (hg.mono_left (s' := T / 2) (by linarith))
    (m := fun t => η * (t - T / 2)) (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hD := hz.sub hv'
  have hder1 : ∀ t, deriv (fun t => Real.exp (M * t)) t = M * Real.exp (M * t) := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => M * t) M t := by
      simpa using (hasDerivAt_id t).const_mul M
    rw [h1.exp.deriv, mul_comm]
  have hder2 : ∀ t, deriv (fun t => η * (t - T / 2)) t = η := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => η * (t - T / 2)) (η * 1) t :=
      ((hasDerivAt_id t).sub_const (T / 2)).const_mul η
    rw [h1.deriv, mul_one]
  have hDnn := src_nonneg (X.hH k) hD (fun Y hY => ?_) (fun y hy => ?_) x x.2 T
    ⟨by linarith, le_rfl⟩
  · simp only at hDnn
    have hgT := hgpos x x.2 T ⟨hT, le_rfl⟩
    have h1 : 0 < η * (T - T / 2) * g ((x : EuclideanSpace ℝ (Fin N)), T) := by
      have : 0 < T - T / 2 := by linarith
      positivity
    have h2 : 0 < Real.exp (M * T) * u k ((x : EuclideanSpace ℝ (Fin N)), T) := by linarith
    exact pos_of_mul_pos_right h2 (Real.exp_pos _).le
  · -- the source of the difference is nonnegative
    obtain ⟨hYΩ, hYt⟩ := hY
    have hYc : Y ∈ closure Ω ×ˢ Icc 0 T :=
      ⟨subset_closure hYΩ, by linarith [hYt.1], hYt.2.le⟩
    simp only [hder1, hder2, mul_zero, zero_add]
    have hc := coupling_ge (A := C Y) (v := fun i => u i Y) (M := M) hkl
      (fun i => hunn i Y.1 hYc.1 Y.2 hYc.2)
      (fun i hi => X.hcoop k i (Ne.symm hi) Y.1 hYΩ Y.2) (X.hCb Y.1 hYc.1 Y.2 k k)
    have hCkl : ε ≤ C Y k l := hεC Y ⟨hYΩ, by linarith [hYt.1], hYt.2.le⟩
    have hlowY := hlow Y.1 hYc.1 Y.2 hYc.2
    have hmY : m ≤ hl Y := hmin ⟨hYc.1, hYt.1.le, hYt.2.le⟩
    have hgY : g Y ≤ Γ' := ((le_abs_self _).trans (hΓ Y hYc)).trans (le_max_left _ _)
    have hE : Real.exp (M * Y.2) * Real.exp (-M * Y.2) = 1 := by
      rw [← Real.exp_add]; simp
    have hEpos := Real.exp_pos (M * Y.2)
    have hulnn := hunn l Y.1 hYc.1 Y.2 hYc.2
    -- `e^{Mt} (∑ c u + M u_k) ≥ e^{Mt} c_{kl} u_l ≥ ε h_l ≥ ε m ≥ η g`
    have s1 : ε * Real.exp (-M * Y.2) * hl Y ≤ C Y k l * u l Y := by
      have := mul_le_mul hCkl hlowY (mul_nonneg (Real.exp_pos _).le (hhlnn Y hYc))
        (hε.le.trans hCkl)
      simpa only [Prod.mk.eta, mul_assoc] using this
    have s2 : η * g Y ≤ ε * m := by
      rw [hη]
      calc ε * m / Γ' * g Y ≤ ε * m / Γ' * Γ' :=
            mul_le_mul_of_nonneg_left hgY (by positivity)
        _ = ε * m := div_mul_cancel₀ _ hΓ'0.ne'
    have s3 : ε * m ≤ Real.exp (M * Y.2) * (C Y k l * u l Y) := by
      calc ε * m ≤ ε * hl Y := mul_le_mul_of_nonneg_left hmY hε.le
        _ = Real.exp (M * Y.2) * (ε * Real.exp (-M * Y.2) * hl Y) := by
            linear_combination (-(ε * hl Y)) * hE
        _ ≤ Real.exp (M * Y.2) * (C Y k l * u l Y) := mul_le_mul_of_nonneg_left s1 hEpos.le
    have s4 : Real.exp (M * Y.2) * (C Y k l * u l Y) ≤
        Real.exp (M * Y.2) * (∑ i, C Y k i * u i Y) + M * Real.exp (M * Y.2) * u k Y := by
      have := mul_le_mul_of_nonneg_left hc hEpos.le
      linarith
    linarith
  · -- the value at `T/2` is nonnegative
    simp only [sub_self, mul_zero, zero_mul, sub_zero]
    exact mul_nonneg (Real.exp_pos _).le (hunn k y hy (T / 2) ⟨by linarith, by linarith⟩)

end SysContext

end ReactionDiffusionLib.LamLou.Internal.Ch03Per2

end
