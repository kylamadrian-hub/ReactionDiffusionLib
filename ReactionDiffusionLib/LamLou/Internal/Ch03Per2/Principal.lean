/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch03Per2.PerOp
public import ReactionDiffusionLib.LamLou.Internal.Ch03Per2.EigenRel
public import ReactionDiffusionLib.LamLou.Ch03.IsPeriodicParabolicSystemPrincipalEigenvalue
import ReactionDiffusionLib.LamLou.Internal.Ch03Per2.KRPow
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.Items

/-!
# The principal eigenvalue from strong positivity of an iterate of the period map (internal)

In the context `SysContext` (`N ≥ 1`), assume that `Pl^n` is strongly positive on liftable tuples
(`StrongPos X n`, `n ≥ 1`), that class solutions of the scalar components are strongly positive,
and let `φ ≥ 0`, `φ ≢ 0` be an eigenfunction for `λ₁ ∈ ℝ` (Theorem 3.2.1). Then `λ₁` is the
principal eigenvalue in the sense of Theorem 3.2.2 (`principal_of_strongPos`):

* the initial value `w` of `φ` satisfies `Pl w = e^{−λ₁ T} w`, `w ≥ 0`, `w ≠ 0`, hence `w > 0`
  (`eigvec_pos`), and `φ > 0` on `Ω̄_T` (`IsSysSol.exp_mul_le` and scalar strong positivity);
* geometric simplicity and the uniform gap from `exists_gap_of_pow` for the extension `Pc` of
  `Pl` to the closure (strong positivity of `Pc^n` there by `strongPos_closure` and
  `exists_bump_minorant`); eigenvalues `μ` of (3.9) give the eigenvalues `e^{−μ T}` of `Pl`
  (`exists_eigenpair`), and `e^{−μ T} = e^{−λ₁ T}` means `μ ∈ λ₁ + (2π i / T) ℤ`;
* algebraic simplicity as in `Ch02Eig.alg_simple` (`W = e^{−λ₁ t} ψ − t e^{−λ₁ t} φ`, positivity
  `IsSysSol.nonneg`);
* item 4 from `rate_le` (in both directions).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch03Per2.SysContext.principal_of_strongPos`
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

/-- An eigenfunction with zero initial value vanishes on `Ω̄_T`. -/
theorem eigfun_eq_zero (X : SysContext hN Ω T a b p p0 C) {μ : ℝ}
    {φ : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hφ : IsRealEigfun Ω T a b p p0 C μ φ)
    (h0 : ∀ k, ∀ x ∈ closure Ω, φ k (x, 0) = 0) :
    ∀ k, ∀ Y ∈ closure Ω ×ˢ Icc 0 T, φ k Y = 0 := by
  have H := X.base X.hT
  have h := ((isSysSol_exp X) hφ).eqOn H.hH IsSysSol.zero X.hM H.hCb' H.hcoop
    fun k x hx => by simp [h0 k x hx]
  intro k Y hY
  have e := h k Y.1 hY.1 Y.2 hY.2
  simp only [zero_mul, add_zero, Prod.mk.eta] at e
  exact (mul_eq_zero.1 e).resolve_left (Real.exp_pos _).ne'

/-- The initial value of an eigenfunction `φ ≢ 0` (on `Ω_T`) is nonzero. -/
theorem init_ne_zero (X : SysContext hN Ω T a b p p0 C) {μ : ℝ}
    {φ : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hφ : IsRealEigfun Ω T a b p p0 C μ φ)
    (hne : ∃ k, ∃ Y ∈ Ω ×ˢ Ioc 0 T, φ k Y ≠ 0) {w : liftSys X.Linf}
    (hw : ∀ z : closure Ω × Fin K,
      (w : C(closure Ω × Fin K, ℝ)) z = φ z.2 ((z.1 : EuclideanSpace ℝ (Fin N)), 0)) :
    (w : C(closure Ω × Fin K, ℝ)) ≠ 0 := by
  intro h0
  obtain ⟨k, Y, hY, hYne⟩ := hne
  refine hYne ((eigfun_eq_zero X) hφ (fun k x hx => ?_) k Y
    ⟨subset_closure hY.1, hY.2.1.le, hY.2.2⟩)
  have := hw (⟨x, hx⟩, k)
  rw [h0] at this
  simpa using this.symm

/-- **The principal eigenvalue** under strong positivity of `Pl^n`. See the module docstring. -/
theorem principal_of_strongPos (X : SysContext hN Ω T a b p p0 C) {n : ℕ} (hn : 1 ≤ n)
    (hstr : (StrongPos X) n)
    (hsc : ∀ k (h : EuclideanSpace ℝ (Fin N) × ℝ → ℝ),
      IsEvolSol Ω (symmT (a k)) (b k) (ptOf (X.β k)) (fun _ => 0) (p0Of (X.γ k)) 0 T h →
      (∀ x ∈ closure Ω, 0 ≤ h (x, 0)) → (∃ x ∈ closure Ω, h (x, 0) ≠ 0) →
      ∀ x ∈ closure Ω, ∀ t ∈ Ioc 0 T, 0 < h (x, t))
    {lam1 : ℝ} {φ : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hφne : ∃ k, ∃ Y ∈ Ω ×ˢ Ioc 0 T, φ k Y ≠ 0)
    (hφnn : ∀ k, ∀ Y ∈ closure Ω ×ˢ Icc 0 T, 0 ≤ φ k Y)
    (hφ : IsRealEigfun Ω T a b p p0 C lam1 φ) :
    LamLou.IsPeriodicParabolicSystemPrincipalEigenvalue Ω T a b C p p0 lam1 := by
  have hT := X.hT
  set H := X.base hT with hH
  set ρ := Real.exp (-lam1 * T) with hρdef
  have hρ : 0 < ρ := Real.exp_pos _
  obtain ⟨w, hw0, hPw⟩ := (exists_init X) hφ
  have hwnn : ∀ z, 0 ≤ (w : C(closure Ω × Fin K, ℝ)) z := fun z => by
    rw [hw0]; exact hφnn _ _ ⟨z.1.2, le_rfl, hT.le⟩
  have hwne := (init_ne_zero X) hφ hφne hw0
  have hwpos := (eigvec_pos X) hstr hρ hwnn hwne hPw
  -- `φ > 0` on `Ω̄_T`
  have hu := (isSysSol_exp X) hφ
  have hφpos : ∀ k, ∀ Y ∈ closure Ω ×ˢ Icc 0 T, 0 < φ k Y := by
    intro k Y hY
    obtain ⟨x, t⟩ := Y
    obtain ⟨hx, ht⟩ := hY
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · subst h0
      have := hwpos (⟨x, hx⟩, k)
      rwa [hw0] at this
    choose Kh hKh using X.svInf.hL
    obtain ⟨h, hh, hh0, -⟩ := hKh k (sliceL k (w : C(closure Ω × Fin K, ℝ)))
      (mem_liftSys.1 w.2 k)
    have hh0' : ∀ x ∈ closure Ω, h (x, 0) = φ k (x, 0) := fun x hx => by
      rw [hh0 ⟨x, hx⟩, sliceL_apply, hw0]
    have h0nn : ∀ x ∈ closure Ω, 0 ≤ h (x, 0) := fun x hx => by
      rw [hh0' x hx]; exact hφnn k (x, 0) ⟨hx, le_rfl, hT.le⟩
    have hhnn : ∀ Y ∈ closure Ω ×ˢ Icc 0 T, 0 ≤ h Y := fun Y hY =>
      hh.isEvolSol.nonneg (X.hH k) h0nn Y.1 hY.1 Y.2 hY.2
    have hlow := hu.exp_mul_le H (fun l x hx => by
      simp only [mul_zero, Real.exp_zero, one_mul, zero_mul, add_zero]
      exact hφnn l _ ⟨hx, le_rfl, hT.le⟩) k hh (fun x hx => by simp [hh0' x hx]) hhnn x hx t ht
    have hpos := hsc k h hh.isEvolSol h0nn (by
        obtain ⟨x₀⟩ : Nonempty (closure Ω) := ⟨(⟨x, hx⟩ : closure Ω)⟩
        refine ⟨x₀, x₀.2, ?_⟩
        rw [hh0' _ x₀.2]
        have := hwpos (x₀, k)
        rw [hw0] at this
        exact this.ne') x hx t ⟨h0, ht.2⟩
    have h1 : 0 < Real.exp (-lam1 * t) * φ k (x, t) := by
      have := mul_pos (Real.exp_pos (-X.M * t)) hpos
      simp only [zero_mul, add_zero] at hlow
      linarith
    exact pos_of_mul_pos_right h1 (Real.exp_pos _).le
  -- the operator on the closure
  set P := (Pc X) with hPdef
  have hPw' : P (absIncl _ w) = ρ • absIncl _ w := by
    rw [hPdef, Pc_absIncl]
    exact Subtype.ext (by rw [coe_absIncl, coe_Pl, hPw]; rfl)
  have hstrC := strongPos_closure P (fun y hy z => (Pc_nonneg X) y hy z) n
    (fun y hy hne => (exists_bump_minorant X) y hy hne) (fun v hv hne z => by
      rw [hPdef, Pc_pow_absIncl, coe_absIncl]
      exact hstr v hv (fun h0 => by obtain ⟨z', hz'⟩ := hne; exact hz' (by rw [h0]; rfl)) z)
  obtain ⟨hgeo, ε, hε, hgap⟩ := exists_gap_of_pow P (isCompactOperator_Pc X) hn hstrC hρ
    (w := absIncl _ w) (fun z => hwpos z) hPw'
  refine ⟨φ, hφ, hφpos, fun ϕ hϕ => ?_, ?_, ?_, fun μ ϕ hϕ hϕnn hϕne => ?_⟩
  · -- geometric simplicity
    obtain ⟨w', hw'0, hPw'2⟩ := (exists_init X) hϕ
    obtain ⟨κ, hκ⟩ := hgeo (absIncl _ w') (by
      rw [hPdef, Pc_absIncl]
      exact Subtype.ext (by rw [coe_absIncl, coe_Pl, hPw'2]; rfl))
    have hκ' : ∀ z, (w' : C(closure Ω × Fin K, ℝ)) z = κ * (w : C(closure Ω × Fin K, ℝ)) z :=
      fun z => by
        have := congrArg (fun y : absSpace (liftSys X.Linf) => (y : C(closure Ω × Fin K, ℝ)) z) hκ
        simpa using this
    have hd := ((isSysSol_exp X) hφ).comb κ ((isSysSol_exp X) hϕ)
    have hz := hd.eqOn H.hH IsSysSol.zero X.hM H.hCb' H.hcoop fun k x hx => by
      have e := hκ' (⟨x, hx⟩, k)
      rw [hw'0, hw0] at e
      simp only [mul_zero, Real.exp_zero, one_mul, zero_mul, add_zero]
      simp only at e
      rw [e]; ring
    refine ⟨κ, fun k Y hY => ?_⟩
    have e := hz k Y.1 hY.1 Y.2 hY.2
    simp only [zero_mul, add_zero, Prod.mk.eta] at e
    have : Real.exp (-lam1 * Y.2) * (κ * φ k Y - ϕ k Y) = 0 := by linear_combination e
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (Real.exp_pos _).ne'
    · linarith
  · -- algebraic simplicity
    rintro ⟨ψ, hψ⟩
    set m₁ : ℝ → ℝ := fun t => Real.exp (-lam1 * t) with hm₁
    set m₂ : ℝ → ℝ := fun t => -t * Real.exp (-lam1 * t) with hm₂
    have hd₂ : ∀ t, HasDerivAt m₂ (-1 * Real.exp (-lam1 * t) +
        -t * (-lam1 * Real.exp (-lam1 * t))) t := fun t =>
      ((hasDerivAt_id t).neg).mul (hasDerivAt_exp_neg_mul lam1 t)
    have hm₂c : ContDiff ℝ ∞ m₂ := contDiff_id.neg.mul (contDiff_exp_neg_mul lam1)
    have hW : IsSysSol Ω (fun k => symmT (a k)) b (fun k => ptOf (X.β k))
        (fun k => p0Of (X.γ k)) C 0 T (fun k Y => m₁ Y.2 * ψ k Y + m₂ Y.2 * φ k Y) :=
      fun k => isSrcSol_timeComb (X.heq k) (hψ k) (hφ k) (contDiff_exp_neg_mul lam1) hm₂c
        fun Y _ => by
          rw [sum_comb, (hasDerivAt_exp_neg_mul lam1 Y.2).deriv, (hd₂ Y.2).deriv]
          simp only [hm₁, hm₂]
          ring
    have hψc : ∀ k, ContinuousOn (ψ k) (closure Ω ×ˢ Icc 0 T) := fun k => (hψ k).2.1.1
    set ψ₀ : C(closure Ω × Fin K, ℝ) := ⟨fun z => ψ z.2 ((z.1 : EuclideanSpace ℝ (Fin N)), 0),
      continuous_prod_of_discrete_right.2 fun k => (hψc k).comp_continuous
        (continuous_subtype_val.prodMk continuous_const) fun x => ⟨x.2, le_rfl, hT.le⟩⟩
      with hψ₀
    obtain ⟨z₀⟩ : Nonempty (closure Ω × Fin K) := by
      obtain ⟨k, Y, hY, -⟩ := hφne
      exact ⟨(⟨Y.1, subset_closure hY.1⟩, k)⟩
    obtain ⟨z₁, -, hmax⟩ := exists_ratio_max isCompact_univ ⟨z₀, mem_univ _⟩
      (f := fun z => -ψ₀ z) (g := fun z => (w : C(closure Ω × Fin K, ℝ)) z)
      (ψ₀.continuous.neg).continuousOn (w : C(closure Ω × Fin K, ℝ)).continuous.continuousOn
      fun z _ => hwpos z
    set s := -ψ₀ z₁ / (w : C(closure Ω × Fin K, ℝ)) z₁ with hs
    have he : ψ₀ z₁ + s * (w : C(closure Ω × Fin K, ℝ)) z₁ = 0 := by
      rw [hs, div_mul_cancel₀ _ (hwpos z₁).ne']; ring
    have hZ := hW.add (hu.smul s)
    have h0 := hZ.nonneg H.hH X.hM H.hCb' H.hcoop (fun l x hx => by
      have := hmax (⟨x, hx⟩, l) (mem_univ _)
      have e1 := hw0 (⟨x, hx⟩, l)
      simp only [hψ₀, ContinuousMap.coe_mk] at this
      simp only [hm₁, hm₂, mul_zero, Real.exp_zero, one_mul, neg_zero, zero_mul, add_zero]
      rw [← e1]
      linarith) z₁.2 z₁.1 z₁.1.2 T ⟨hT.le, le_rfl⟩
    simp only [hm₁, hm₂, zero_mul, add_zero] at h0
    have hperψ := periodic_closure hT.le (hψc z₁.2) (hψ z₁.2).2.2.2 z₁.1 z₁.1.2
    have hperφ := periodic_closure hT.le (hφ z₁.2).2.1.1 (hφ z₁.2).2.2.2 z₁.1 z₁.1.2
    rw [← hperψ, ← hperφ] at h0
    have e1 := hw0 z₁
    have e2 : ψ₀ z₁ = ψ z₁.2 ((z₁.1 : EuclideanSpace ℝ (Fin N)), 0) := rfl
    rw [e1, e2] at he
    have hwz := hwpos z₁
    rw [e1] at hwz
    have hep := Real.exp_pos (-lam1 * T)
    have : 0 < T * Real.exp (-lam1 * T) * φ z₁.2 ((z₁.1 : EuclideanSpace ℝ (Fin N)), 0) := by
      positivity
    nlinarith
  · -- the uniform gap
    set ε' := min ε (ρ / 2) with hε'
    have hε'0 : 0 < ε' := lt_min hε (by linarith)
    have hε'ρ : ε' < ρ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    refine ⟨-Real.log (ρ - ε') / T - lam1, ?_, fun μ hμ hne => ?_⟩
    · have h1 : Real.log (ρ - ε') < Real.log ρ := Real.log_lt_log (by linarith) (by linarith)
      rw [hρdef, Real.log_exp] at h1
      have : lam1 * T < -Real.log (ρ - ε') := by linarith
      have h2 : lam1 < -Real.log (ρ - ε') / T := by rw [lt_div_iff₀ hT]; linarith
      linarith
    obtain ⟨u₀, v₀, hne0, h1, h2⟩ := (exists_eigenpair X) μ hμ
    set z := Complex.exp (-(μ * T)) with hz
    have hzρ : z ≠ (ρ : ℂ) := by
      intro hzρ
      rw [hz, hρdef, Complex.ofReal_exp] at hzρ
      obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 hzρ
      apply hne (-m)
      have hT' : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT.ne'
      apply Complex.ext
      · have := congrArg Complex.re hm
        simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero, Complex.add_re, Complex.intCast_re, Complex.intCast_im,
          Complex.I_re, Complex.I_im, zero_mul, mul_one, Complex.ofReal_mul, Complex.ofReal_neg,
          Complex.mul_im, add_zero, neg_mul, Complex.re_ofNat, Complex.im_ofNat,
          sub_self] at this
        simp only
        have : μ.re * T = lam1 * T := by linarith
        exact mul_right_cancel₀ hT.ne' this
      · have := congrArg Complex.im hm
        simp only [Complex.neg_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, add_zero, Complex.add_im, Complex.intCast_re, Complex.intCast_im,
          Complex.I_re, Complex.I_im, zero_mul, mul_one, Complex.ofReal_mul, Complex.ofReal_neg,
          Complex.mul_re, sub_zero, zero_add, neg_mul, Complex.re_ofNat, Complex.im_ofNat,
          neg_zero] at this
        simp only [Int.cast_neg]
        field_simp
        linarith
    have hzle := hgap z ⟨absIncl _ u₀, absIncl _ v₀, ?_, ?_, ?_⟩ hzρ
    · have hzn : ‖z‖ = Real.exp (-(μ.re * T)) := by
        rw [hz, Complex.norm_exp]; simp
      rw [hzn] at hzle
      have hle : Real.exp (-(μ.re * T)) ≤ ρ - ε' := hzle.trans (by linarith [min_le_left ε (ρ / 2)])
      have h3 : -(μ.re * T) ≤ Real.log (ρ - ε') := by
        rw [← Real.exp_le_exp, Real.exp_log (by linarith)]; exact hle
      have h4 : -Real.log (ρ - ε') / T ≤ μ.re := by rw [div_le_iff₀ hT]; linarith
      linarith
    · rcases hne0 with h | h
      · exact Or.inl fun h' => h (congrArg Subtype.val h')
      · exact Or.inr fun h' => h (congrArg Subtype.val h')
    · rw [hPdef, Pc_absIncl]
      exact Subtype.ext (by rw [coe_absIncl, coe_Pl, h1]; rfl)
    · rw [hPdef, Pc_absIncl]
      exact Subtype.ext (by rw [coe_absIncl, coe_Pl, h2]; rfl)
  · -- item 4
    obtain ⟨w', hw'0, hPw'2⟩ := (exists_init X) hϕ
    have hw'nn : ∀ z, 0 ≤ (w' : C(closure Ω × Fin K, ℝ)) z := fun z => by
      rw [hw'0]; exact hϕnn _ _ ⟨z.1.2, le_rfl, hT.le⟩
    have hw'ne := (init_ne_zero X) hϕ hϕne hw'0
    have hw'pos := (eigvec_pos X) hstr (Real.exp_pos _) hw'nn hw'ne hPw'2
    obtain ⟨z₀⟩ : Nonempty (closure Ω × Fin K) := by
      obtain ⟨k, Y, hY, -⟩ := hφne
      exact ⟨(⟨Y.1, subset_closure hY.1⟩, k)⟩
    have r1 := (rate_le X) hw'nn ⟨z₀, hw'pos z₀⟩ hwpos hPw'2 hPw
    have r2 := (rate_le X) hwnn ⟨z₀, hwpos z₀⟩ hw'pos hPw hPw'2
    have h3 := Real.exp_injective (le_antisymm r1 r2)
    exact mul_right_cancel₀ hT.ne' (by linarith : μ * T = lam1 * T)

end SysContext

end ReactionDiffusionLib.LamLou.Internal.Ch03Per2

end
