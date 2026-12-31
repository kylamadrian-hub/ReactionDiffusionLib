/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch03Per.SysPosEig
public import ReactionDiffusionLib.LamLou.Internal.Ch03Per.ShiftStrong
public import ReactionDiffusionLib.LamLou.Ch02.IsPeriodicParabolicStrongSolution
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.TimeMul
import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.StrongAux
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.Bridge
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.ResolventOp
import ReactionDiffusionLib.ParabolicEmbedding.Internal.Bounded.Cylinder

/-!
# The principal eigenfunction of the cooperative system (internal)

From the nonnegative eigenvector `y` of the period map (`exists_sys_nonneg_eigvec`,
`P y = r y`, `r > 0`): with `W` the solution of the system on `[0, 2T]` from `y`,
`λ₁ = −(log r)/T` and `φ_k(x, t) = e^{λ₁ t} W_k(x, t + T)`, every component is a strong
periodic solution of `(φ_k)_t + L_k φ_k = ∑_ℓ c_{kℓ} φ_ℓ + λ₁ φ_k` in the sense of §2.1
(`IsPeriodicParabolicStrongSolution`, every exponent: `W_k = h_k + z_k` with the Krylov
solutions of the homogeneous and the source problems, `strong_shift_of_krylov`),
`φ ≥ 0` and `φ ≢ 0` (`SysContext.exists_sys_eigenfunction`). The bound `|z| ≤ e^{−λ₁ T}` for
the complex eigenvalues of the period map on liftable tuples is carried along.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch03Per.SysContext.exists_sys_eigenfunction`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Per

open MeasureTheory Set Filter Topology ReactionDiffusionLib.ParabolicEmbedding
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch02Eig
open scoped ContDiff

namespace SysContext

variable {N K : ℕ} {hN : 0 < N} {Ω : Set (EuclideanSpace ℝ (Fin N))} [CompactSpace (closure Ω)]
  {T : ℝ} {a : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b p : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {p0 : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
  {C : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin K) (Fin K) ℝ}

/-- **The principal eigenfunction of the system.** See the module docstring. -/
theorem exists_sys_eigenfunction (X : SysContext hN Ω T a b p p0 C) (x₀ : closure Ω)
    (k₀ : Fin K)
    (hpos : ∀ k (y : absSpace (liftSet Ω (X.β k) (X.γ k) ((N : ℝ) + 3) T)),
      (∀ x, 0 ≤ (y : C(closure Ω, ℝ)) x) → (∃ x, (y : C(closure Ω, ℝ)) x ≠ 0) →
      ∀ x, 0 < periodOp (X.hS k _ T hq₀ X.hT) y x)
    (hper : ∀ x ∈ closure Ω, ∀ t : ℝ,
      (∀ k, a k (x, t + T) = a k (x, t) ∧ b k (x, t + T) = b k (x, t)) ∧
        C (x, t + T) = C (x, t))
    (hpper : ∀ k, ∀ x ∈ frontier Ω, ∀ t : ℝ,
      p k (x, t + T) = p k (x, t) ∧ p0 k (x, t + T) = p0 k (x, t)) :
    ∃ lam1 : ℝ,
      (∃ φ : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
        (∃ k, ∃ X ∈ Ω ×ˢ Ioc 0 T, φ k X ≠ 0) ∧
        (∀ k, ∀ X ∈ closure Ω ×ˢ Icc 0 T, 0 ≤ φ k X) ∧
        ∀ k, LamLou.IsPeriodicParabolicStrongSolution Ω T (a k) (b k) (fun _ => 0) (p k) (p0 k)
          (φ k) (fun X => ∑ l, C X k l * φ l X + lam1 * φ k X)) ∧
      ∀ (z : ℂ) (u₀ v₀ : liftSys X.Linf),
        ((u₀ : C(closure Ω × Fin K, ℝ)) ≠ 0 ∨ (v₀ : C(closure Ω × Fin K, ℝ)) ≠ 0) →
        sysPer (X.base X.hT) X.svInf u₀ =
          z.re • (u₀ : C(closure Ω × Fin K, ℝ)) - z.im • (v₀ : C(closure Ω × Fin K, ℝ)) →
        sysPer (X.base X.hT) X.svInf v₀ =
          z.im • (u₀ : C(closure Ω × Fin K, ℝ)) + z.re • (v₀ : C(closure Ω × Fin K, ℝ)) →
        ‖z‖ ≤ Real.exp (-lam1 * T) := by
  obtain ⟨r, hr, ⟨y, hy0, hyne, hPy⟩, hgap⟩ := X.exists_sys_nonneg_eigvec x₀ k₀ hpos
  have hT := X.hT
  have hT2 : 0 < 2 * T := by linarith
  set H₂ := X.base hT2 with hH₂
  set Sv₂ := X.hSv _ (2 * T) hq₀ hT2 with hSv₂
  have hΩo : IsOpen Ω := (X.hH k₀).hΩ.isOpen
  have hΩb : Bornology.IsBounded Ω := (X.hH k₀).hΩ.isBounded
  set h : EuclideanSpace ℝ (Fin N) × ℝ := ((0 : EuclideanSpace ℝ (Fin N)), T) with hh
  have hXh : ∀ x : EuclideanSpace ℝ (Fin N), ∀ t : ℝ, ((x, t) : EuclideanSpace ℝ (Fin N) × ℝ) +
      h = (x, t + T) := fun x t => by ext <;> simp [hh]
  -- the solution on `[0, 2T]`
  have hy2 : (y : C(closure Ω × Fin K, ℝ)) ∈
      liftSys (fun k => liftSet Ω (X.β k) (X.γ k) ((N : ℝ) + 3) (2 * T)) :=
    mem_liftSys.2 fun k => liftSet_mono hΩo hT (by linarith)
      ((X.mem_Linf.1 (mem_liftSys.1 y.2 k)) _ hq₀)
  obtain ⟨W, hW, hW0⟩ := liftSys_le H₂ Sv₂ hy2
  have hWT : ∀ k (x : closure Ω), W k ((x : EuclideanSpace ℝ (Fin N)), T) =
      r * (y : C(closure Ω × Fin K, ℝ)) (x, k) := by
    intro k x
    have h1 := sysPer_apply (X.base hT) X.svInf y (hW.mono_right (by linarith)) hW0 (x, k)
    rw [hPy] at h1
    simpa using h1.symm
  -- invariance of the coefficients
  have hco : ∀ k, ∀ Y ∈ Ω ×ˢ (univ : Set ℝ), symmT (a k) (Y + h) = symmT (a k) Y ∧
      b k (Y + h) = b k Y ∧ (fun _ : EuclideanSpace ℝ (Fin N) × ℝ => (0 : ℝ)) (Y + h) = 0 := by
    rintro k ⟨x, t⟩ ⟨hx, -⟩
    obtain ⟨h1, h2⟩ := (hper x (subset_closure hx) t).1 k
    rw [hXh]
    refine ⟨?_, h2, rfl⟩
    ext i j
    simp only [symmT_apply, h1]
  have hpb : ∀ k, ∀ Y ∈ frontier Ω ×ˢ (univ : Set ℝ),
      ptOf (X.β k) (Y + h) = ptOf (X.β k) Y ∧ p0Of (X.γ k) (Y + h) = p0Of (X.γ k) Y := by
    rintro k ⟨x, t⟩ ⟨hx, -⟩
    obtain ⟨h1, h2⟩ := X.heq k (x, t + T) ⟨hx, mem_univ _⟩
    obtain ⟨h3, h4⟩ := X.heq k (x, t) ⟨hx, mem_univ _⟩
    obtain ⟨h5, h6⟩ := hpper k x hx t
    rw [hXh, h1, h2, h3, h4, h5, h6]
    exact ⟨rfl, rfl⟩
  have hCper : ∀ Y ∈ closure Ω ×ˢ (univ : Set ℝ), C (Y + h) = C Y := by
    rintro ⟨x, t⟩ ⟨hx, -⟩
    rw [hXh]; exact (hper x hx t).2
  -- the shifted solution
  have hWsh : IsSysSol Ω (fun k => symmT (a k)) b (fun k => ptOf (X.β k))
      (fun k => p0Of (X.γ k)) C 0 T (fun k Y => W k (Y + h)) := by
    intro k
    have h1 := (hW k).mono_left (s' := T) hT.le
    rw [show 2 * T = T + T by ring] at h1
    refine (IsSrcSol.shift (hco k) (hpb k) h1).congr_src fun Y hY => ?_
    have e := hCper Y ⟨subset_closure hY.1, mem_univ _⟩
    simp only [hh] at e
    simp only [e, hh]
  have hcoc : ∀ k, ∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) T, W k ((x, t) + h) = r * W k (x, t) := by
    have hsm := (hW.mono_right (t' := T) (by linarith)).smul r
    refine hWsh.eqOn (X.base hT).hH hsm X.hM (X.base hT).hCb' (X.base hT).hcoop
      fun k x hx => ?_
    beta_reduce
    rw [hXh, zero_add, hWT k ⟨x, hx⟩, hW0 (⟨x, hx⟩, k)]
  -- the eigenvalue and the eigenfunction
  set lam1 : ℝ := -Real.log r / T with hlam1
  have hexpT : Real.exp (lam1 * T) = r⁻¹ := by
    rw [hlam1, div_mul_cancel₀ _ hT.ne', Real.exp_neg, Real.exp_log hr]
  set φ : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ :=
    fun k Y => Real.exp (lam1 * Y.2) * W k (Y + h) with hφ
  have hmapsC : ∀ Y ∈ closure Ω ×ˢ Icc (0 : ℝ) T, Y + h ∈ closure Ω ×ˢ Icc 0 (2 * T) :=
    fun Y hY => ⟨by simpa [hh] using hY.1, by simp only [hh, Prod.snd_add]; linarith [hY.2.1],
      by simp only [hh, Prod.snd_add]; linarith [hY.2.2]⟩
  have hmapsI : ∀ {A : Set (EuclideanSpace ℝ (Fin N))}, ∀ Y ∈ A ×ˢ Icc (0 : ℝ) T,
      Y + h ∈ A ×ˢ Ioc 0 (2 * T) := fun Y hY =>
    ⟨by simpa [hh] using hY.1, by simp only [hh, Prod.snd_add]; linarith [hY.2.1],
      by simp only [hh, Prod.snd_add]; linarith [hY.2.2]⟩
  have hexpc : Continuous fun Y : EuclideanSpace ℝ (Fin N) × ℝ => Real.exp (lam1 * Y.2) := by
    fun_prop
  have hWnn := hW.nonneg H₂.hH X.hM H₂.hCb' H₂.hcoop (fun l x hx => by
    rw [hW0 (⟨x, hx⟩, l)]; exact hy0 _)
  have hpX : ∀ k, ∀ Y ∈ frontier Ω ×ˢ (univ : Set ℝ),
      ptOf (X.β k) (Y + h) = p k Y ∧ p0Of (X.γ k) (Y + h) = p0 k Y :=
    fun k Y hY => by rw [(hpb k Y hY).1, (hpb k Y hY).2]; exact X.heq k Y hY
  refine ⟨lam1, ⟨φ, ?_, fun k Y hY => ?_, fun k => ?_⟩, fun z u₀ v₀ hne h1 h2 => ?_⟩
  · -- `φ ≢ 0`
    obtain ⟨⟨x₁, k⟩, hx₁⟩ : ∃ w, (y : C(closure Ω × Fin K, ℝ)) w ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hyne (ContinuousMap.ext hcon)
    have hfc := PrincipalEigen.continuousOn_extendClosure (sliceL k (y : C(closure Ω × Fin K, ℝ)))
    obtain ⟨x, hx, hfx⟩ := PrincipalEigen.exists_mem_ne_zero_of_continuousOn_closure hfc x₁.2
      (by rw [PrincipalEigen.extendClosure_of_mem _ x₁.2]; exact hx₁)
    rw [PrincipalEigen.extendClosure_of_mem _ (subset_closure hx)] at hfx
    refine ⟨k, (x, T), ⟨hx, hT, le_rfl⟩, ?_⟩
    simp only [hφ]
    rw [hexpT, hcoc k x (subset_closure hx) T ⟨hT.le, le_rfl⟩, hWT k ⟨x, subset_closure hx⟩]
    have : (y : C(closure Ω × Fin K, ℝ)) (⟨x, subset_closure hx⟩, k) ≠ 0 := hfx
    field_simp
    exact mul_ne_zero hr.ne' this
  · -- `φ ≥ 0`
    have h1 := hWnn k (Y + h).1 (hmapsC Y hY).1 (Y + h).2 (hmapsC Y hY).2
    exact mul_nonneg (Real.exp_pos _).le h1
  · -- the strong periodic solution
    have hφc : ContinuousOn (φ k) (closure Ω ×ˢ Icc 0 T) :=
      hexpc.continuousOn.mul ((hW k).cont.comp (continuous_id.add continuous_const).continuousOn
        hmapsC)
    obtain ⟨DW, hDc, hDd, hBc⟩ := (hW k).grad
    set Du : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
      fun Y => Real.exp (lam1 * Y.2) • DW (Y + h) with hDu
    have hDuc : ContinuousOn Du (closure Ω ×ˢ Icc 0 T) :=
      hexpc.continuousOn.smul (hDc.comp (continuous_id.add continuous_const).continuousOn
        fun Y hY => hmapsI (A := closure Ω) Y hY)
    have hDud : ∀ Y ∈ Ω ×ˢ Icc 0 T, HasFDerivAt (fun x => φ k (x, Y.2)) (Du Y) Y.1 := by
      intro Y hY
      have h1 := (hDd (Y + h) (hmapsI (A := Ω) Y hY)).const_mul (Real.exp (lam1 * Y.2))
      simpa [hφ, hh, hDu] using h1
    have hBCeq : ∀ Y ∈ frontier Ω ×ˢ Ioc 0 T, Du Y (p k Y) + p0 k Y * φ k Y = 0 := by
      intro Y hY
      have h1 := hBc (Y + h) ⟨by simpa [hh] using hY.1, by
        simp only [hh, Prod.snd_add]; linarith [hY.2.1], by
        simp only [hh, Prod.snd_add]; linarith [hY.2.2]⟩
      obtain ⟨hp1, hp2⟩ := hpX k Y ⟨hY.1, mem_univ _⟩
      beta_reduce at h1
      rw [hp1, hp2] at h1
      simp only [hDu, hφ, smul_apply, smul_eq_mul]
      linear_combination (Real.exp (lam1 * Y.2)) * h1
    refine ⟨fun q hq => ?_, ⟨hφc, Du, hDuc, hDud, fun Y hY => (hBCeq Y hY).le⟩,
      ⟨hφc, Du, hDuc, hDud, fun Y hY => (hBCeq Y hY).ge⟩, fun x hx => ?_⟩
    · -- `W^{2,1}_q` regularity
      set q' := max q ((N : ℝ) + 3) with hq'
      have hq'N : (N : ℝ) + 2 < q' := lt_of_lt_of_le hq₀ (le_max_right _ _)
      set S' := X.hS k q' (2 * T) hq'N hT2 with hS'
      have hyq' : sliceL k (y : C(closure Ω × Fin K, ℝ)) ∈ liftSet Ω (X.β k) (X.γ k) q' (2 * T) :=
        liftSet_mono hΩo hT (by linarith) ((X.mem_Linf.1 (mem_liftSys.1 y.2 k)) _ hq'N)
      obtain ⟨u', ut', ux', uxx', -, U', hu', hpde', -, -, -, hU'ae, hsol', h0', -, -⟩ :=
        S'.lift_solution hyq'
      have hF : ContinuousOn (fun Y => ∑ l, C Y k l * W l Y) (closure Ω ×ˢ Icc 0 (2 * T)) :=
        continuousOn_finsetSum _ fun l _ => ((continuous_apply l).comp_continuousOn
          ((continuous_apply k).comp_continuousOn H₂.hC)).mul (hW l).cont
      obtain ⟨uz, utz, uxz, uxxz, Uz, huz, hpdez, hUzc, hUzae, hsolz, hUz0, -, -⟩ :=
        EvolSetting.src_solution S' hF
      have hsum : IsSrcSol Ω (symmT (a k)) (b k) (ptOf (X.β k)) (fun _ => 0) (p0Of (X.γ k)) 0
          (2 * T) (fun Y => ∑ l, C Y k l * W l Y) (fun Y => (U' Y).re + (Uz Y).re) :=
        ((IsEvolSol.isSrcSol hsol').add hsolz).congr_src fun Y _ => zero_add _
      have hWeq := IsSrcSol.eqOn S'.evol (hW k) hsum (fun x hx => by
        rw [hW0 (⟨x, hx⟩, k), h0' ⟨x, hx⟩, hUz0 x hx]; simp)
      have hV1 : (fun Y => ((u' (toTimeFirst Y)).re : ℂ)) =ᵐ[volume.restrict (Ω ×ˢ Ioo 0 (2 * T))]
          fun Y => (((U' Y).re : ℝ) : ℂ) := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (prod_mono subset_rfl Ioo_subset_Ioc_self) hU'ae] with Y hY
        simp only [Function.comp_apply] at hY
        rw [hY]
      have hV2 : (fun Y => ((uz (toTimeFirst Y)).re : ℂ)) =ᵐ[volume.restrict (Ω ×ˢ Ioo 0 (2 * T))]
          fun Y => (((Uz Y).re : ℝ) : ℂ) := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (prod_mono subset_rfl Ioo_subset_Ioc_self) hUzae] with Y hY
        simp only [Function.comp_apply] at hY
        rw [hY]
      have hs1 := strong_shift_of_krylov hΩo hΩb (q := q') (by linarith) hT S'.ha S'.hb S'.hc
        (hco k) hu' (f := fun _ => 0) hpde' hV1
      have hs2 := strong_shift_of_krylov hΩo hΩb (q := q') (by linarith) hT S'.ha S'.hb S'.hc
        (hco k) huz hpdez hV2
      have hs := strongSol_add hs1 hs2
      have hmeas : MeasurableSet (Ω ×ˢ Ioc (0 : ℝ) T) := hΩo.measurableSet.prod measurableSet_Ioc
      have hs' := Ch02Evol.strongSol_congr_ae hs (v := fun Y => W k (Y + h))
        ((ae_restrict_mem hmeas).mono fun Y hY =>
          (hWeq (Y + h).1 (hmapsC Y ⟨subset_closure hY.1, hY.2.1.le, hY.2.2⟩).1 (Y + h).2
            (hmapsC Y ⟨subset_closure hY.1, hY.2.1.le, hY.2.2⟩).2).symm)
      have hm : ContDiff ℝ ∞ fun t : ℝ => Real.exp (lam1 * t) :=
        Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
      have h2 := strongSol_timeMul (Q := Ω ×ˢ Ioc 0 T) (t₁ := 0) (t₂ := T)
        (fun Y hY => ⟨mem_univ _, hY.2.1.le, hY.2.2⟩) hm hs'
      have hder : ∀ t : ℝ, deriv (fun t : ℝ => Real.exp (lam1 * t)) t =
          lam1 * Real.exp (lam1 * t) := fun t => by
        have h1 : HasDerivAt (fun t : ℝ => lam1 * t) lam1 t := by
          simpa using (hasDerivAt_id t).const_mul lam1
        rw [h1.exp.deriv, mul_comm]
      have h3 := strongSol_congr_rhs hmeas (g := fun Y => ∑ l, C Y k l * φ l Y + lam1 * φ k Y)
        (fun Y hY => by
          have hCY := hCper Y ⟨subset_closure hY.1, mem_univ _⟩
          simp only [hh] at hCY
          simp only [hφ, hder, srcOf_toTimeFirst_re, hCY, hh, Complex.zero_re, zero_add]
          rw [Finset.mul_sum]
          congr 1
          · exact Finset.sum_congr rfl fun l _ => by ring
          · ring) h2
      have h4 := strongSol_of_symmT (Bounded.restrict_interior_prod_Ioc hΩo T) h3
      refine Ch02Evol.strongSol_restrict subset_rfl ?_ (le_max_left _ _) h4
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_ne_top hΩb.measure_lt_top.ne (by
        rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    · -- periodicity
      have hxc := subset_closure hx
      simp only [hφ, mul_zero, Real.exp_zero, one_mul]
      rw [hexpT, hcoc k x hxc T ⟨hT.le, le_rfl⟩, hXh, zero_add, ← mul_assoc,
        inv_mul_cancel₀ hr.ne', one_mul]
  · -- the gap bound
    have := hgap z u₀ v₀ hne h1 h2
    have he : Real.exp (-lam1 * T) = r := by
      rw [neg_mul, Real.exp_neg, hexpT, inv_inv]
    rwa [he]

end SysContext

end ReactionDiffusionLib.LamLou.Internal.Ch03Per

end
