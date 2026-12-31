/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch02.IsPeriodicParabolicStrongSolution
public import ReactionDiffusionLib.LamLou.Ch02.IsPeriodicParabolicEigenvalue
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicObliqueSetting
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.PosEigvec
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.Gap
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.PosHyp
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.EvolShift
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.TimeMul
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.SmoothAux
import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.StrongPos
import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.StrongAux
import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.KrylovToStrong
import ReactionDiffusionLib.ParabolicEmbedding.Internal.Bounded.Cylinder
import ReactionDiffusionLib.Krylov.Internal.Ch04b.Half
import ReactionDiffusionLib.Krylov.Internal.Ch02.Translation
import ReactionDiffusionLib.Krylov.Internal.Ch02.W12pUnique

/-!
# Existence of a positive periodic eigenpair (internal)

`exists_eigenpair`: under the hypotheses of Lam–Lou, Theorem 2.1.1, with `N ≥ 1`, there are
`λ₁ ∈ ℝ` and a periodic eigenfunction `φ₁ > 0` on `Ω̄_T` in the strong sense
(`IsPeriodicParabolicStrongSolution`), and `λ₁` has the uniform gap of item 2
(`gap_of_class_gap`).

With `y > 0`, `r > 0` from `exists_pos_periodic_eigvec` and the solution `W` on `[0, 2T]` with
initial value `y`: `W(·, t + T) = r W(·, t)` on `[0, T]` (time translation `IsEvolSol.shift`,
periodic coefficients, uniqueness), and `φ₁(x, t) = e^{λ₁ t} W(x, t + T)` with
`λ₁ = −(log r)/T` is periodic. Its `W^{2,1}_q` regularity for every `q` comes from the Krylov
solution for the exponent `max q (N + 3)` (`y` is liftable for every `q`), translated by `T`;
the classical boundary condition from the continuous gradient of `W` on `Ω̄ × (0, 2T]`.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Eig

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicEmbedding ReactionDiffusionLib.ParabolicOblique
  ReactionDiffusionLib.LamLou.Internal.Ch02Evol
open scoped ContDiff

attribute [local instance] ReactionDiffusionLib.Krylov.volume_isAddRightInvariant_prod

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
  {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}

/-- **Existence of a positive periodic eigenpair** (see the module docstring). -/
theorem exists_eigenpair (hN : 0 < N) (hset : IsParabolicObliqueSetting Ω T a b c p p0)
    (hper : ∀ x ∈ closure Ω, ∀ t : ℝ,
      a (x, t + T) = a (x, t) ∧ b (x, t + T) = b (x, t) ∧ c (x, t + T) = c (x, t))
    (hpper : ∀ x ∈ frontier Ω, ∀ t : ℝ, p (x, t + T) = p (x, t) ∧ p0 (x, t + T) = p0 (x, t))
    (hp : ∃ θ L : ℝ, 1 / 2 < θ ∧ θ ≤ 1 ∧ ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω, ∀ t s : ℝ,
      ‖p (x, t) - p (y, s)‖ ≤ L * (dist x y + |t - s| ^ θ) ∧
        |p0 (x, t) - p0 (y, s)| ≤ L * (dist x y + |t - s| ^ θ)) :
    ∃ (lam1 : ℝ) (φ1 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ),
      IsPeriodicParabolicStrongSolution Ω T a b c p p0 φ1 (fun X => lam1 * φ1 X) ∧
      (∀ X ∈ closure Ω ×ˢ Icc 0 T, 0 < φ1 X) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ μ : ℂ, IsPeriodicParabolicEigenvalue Ω T a b c p p0 μ →
        (∀ n : ℤ, μ ≠ ⟨lam1, 2 * Real.pi * n / T⟩) → lam1 + δ ≤ μ.re := by
  obtain ⟨κ, K, δ, θ, lam, Λ, k, β, γ, hβper, hγper, heq, hS, r, y, hr, hypos, hyq, hrel, ε,
    hε, hcg⟩ :=
    exists_pos_periodic_eigvec hN hset hper hpper hp
  have hT : 0 < T := hset.1.2.1
  have hT2 : 0 < 2 * T := by linarith
  have hq₀ : (N : ℝ) + 2 < (N : ℝ) + 3 := by linarith
  set S₀ := hS _ T hq₀ hT with hS₀
  have hΩo : IsOpen Ω := S₀.hΩ
  have hΩb : Bornology.IsBounded Ω := S₀.hΩb
  have hΩs := hset.1.1
  obtain ⟨lam0, Λ', κ', ωf, hlam0, hκ', hω, hell, hbd, ham, hbm, hcm, hobl, hmod⟩ :=
    exists_posHyp hN hset hper hpper hp heq
  set h : EuclideanSpace ℝ (Fin N) × ℝ := ((0 : EuclideanSpace ℝ (Fin N)), T) with hh
  set w : ℝ × (Fin N → ℝ) := ((T : ℝ), (0 : Fin N → ℝ)) with hw
  have hXh : ∀ x : EuclideanSpace ℝ (Fin N), ∀ t : ℝ, ((x, t) : EuclideanSpace ℝ (Fin N) × ℝ) +
      h = (x, t + T) := fun x t => by ext <;> simp [hh]
  -- invariance of the coefficients under `X ↦ X + (0, T)`
  have hco : ∀ X ∈ Ω ×ˢ (univ : Set ℝ),
      symmT a (X + h) = symmT a X ∧ b (X + h) = b X ∧ c (X + h) = c X := by
    rintro ⟨x, t⟩ ⟨hx, -⟩
    obtain ⟨h1, h2, h3⟩ := hper x (subset_closure hx) t
    rw [hXh]
    refine ⟨?_, h2, h3⟩
    ext i j
    simp only [symmT_apply, h1]
  have hpb : ∀ X ∈ frontier Ω ×ˢ (univ : Set ℝ),
      ptOf β (X + h) = ptOf β X ∧ p0Of γ (X + h) = p0Of γ X := by
    rintro ⟨x, t⟩ ⟨hx, -⟩
    obtain ⟨h1, h2⟩ := heq (x, t + T) ⟨hx, mem_univ _⟩
    obtain ⟨h3, h4⟩ := heq (x, t) ⟨hx, mem_univ _⟩
    obtain ⟨h5, h6⟩ := hpper x hx t
    rw [hXh, h1, h2, h3, h4, h5, h6]
    exact ⟨rfl, rfl⟩
  have hpX : ∀ X ∈ frontier Ω ×ˢ (univ : Set ℝ), ptOf β (X + h) = p X ∧ p0Of γ (X + h) = p0 X :=
    fun X hX => by rw [(hpb X hX).1, (hpb X hX).2]; exact heq X hX
  -- the solution on `[0, 2T]`
  set S₂ := hS _ (2 * T) hq₀ hT2 with hS₂
  have hy2 : y ∈ liftSet Ω β γ ((N : ℝ) + 3) (2 * T) :=
    liftSet_mono hΩo hT (by linarith) (hyq _ hq₀)
  obtain ⟨-, -, -, -, -, U, -, -, -, -, hUc, -, hsol, h0, -, -⟩ := S₂.lift_solution hy2
  set W : EuclideanSpace ℝ (Fin N) × ℝ → ℝ := fun X => (U X).re with hWdef
  have hW1 : IsEvolSol Ω (symmT a) b (ptOf β) c (p0Of γ) 0 T W := hsol.mono_right (by linarith)
  have hWsh : IsEvolSol Ω (symmT a) b (ptOf β) c (p0Of γ) 0 T (fun X => W (X + h)) := by
    have h1 : IsEvolSol Ω (symmT a) b (ptOf β) c (p0Of γ) T (T + T) W := by
      have := hsol.mono_left (s' := T) hT.le
      rwa [show 2 * T = T + T by ring] at this
    exact IsEvolSol.shift hco hpb h1
  have hWT : ∀ x : closure Ω, W ((x : EuclideanSpace ℝ (Fin N)), T) = r * y x :=
    hrel W hW1 fun x => h0 x
  have hcoc : ∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) T, W ((x, t) + h) = r * W (x, t) := by
    refine hWsh.eqOn S₀.evol (hW1.smul r) fun x hx => ?_
    beta_reduce
    rw [hXh, zero_add, hWT ⟨x, hx⟩]
    exact congrArg (r * ·) (h0 ⟨x, hx⟩).symm
  -- the eigenvalue and the eigenfunction
  set lam1 : ℝ := -Real.log r / T with hlam1
  have hexpT : Real.exp (lam1 * T) = r⁻¹ := by
    rw [hlam1, div_mul_cancel₀ _ hT.ne', Real.exp_neg, Real.exp_log hr]
  set φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ := fun X => Real.exp (lam1 * X.2) * W (X + h)
    with hφ
  -- the classical boundary condition
  have hmapsC : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) T, X + h ∈ closure Ω ×ˢ Icc 0 (2 * T) :=
    fun X hX => ⟨by simpa [hh] using hX.1, by simp only [hh, Prod.snd_add]; linarith [hX.2.1],
      by simp only [hh, Prod.snd_add]; linarith [hX.2.2]⟩
  have hmapsI : ∀ {A : Set (EuclideanSpace ℝ (Fin N))}, ∀ X ∈ A ×ˢ Icc (0 : ℝ) T,
      X + h ∈ A ×ˢ Ioc 0 (2 * T) := fun X hX =>
    ⟨by simpa [hh] using hX.1, by simp only [hh, Prod.snd_add]; linarith [hX.2.1],
      by simp only [hh, Prod.snd_add]; linarith [hX.2.2]⟩
  have hexpc : Continuous fun X : EuclideanSpace ℝ (Fin N) × ℝ => Real.exp (lam1 * X.2) := by
    fun_prop
  have hφc : ContinuousOn φ (closure Ω ×ˢ Icc 0 T) :=
    hexpc.continuousOn.mul ((Complex.continuous_re.comp_continuousOn hUc).comp
      (continuous_id.add continuous_const).continuousOn hmapsC)
  obtain ⟨DW, hDc, hDd, hBc⟩ := hsol.grad
  set Du : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
    fun X => Real.exp (lam1 * X.2) • DW (X + h) with hDu
  have hDuc : ContinuousOn Du (closure Ω ×ˢ Icc 0 T) :=
    hexpc.continuousOn.smul (hDc.comp (continuous_id.add continuous_const).continuousOn
      fun X hX => hmapsI (A := closure Ω) X hX)
  have hDud : ∀ X ∈ Ω ×ˢ Icc 0 T, HasFDerivAt (fun y => φ (y, X.2)) (Du X) X.1 := by
    intro X hX
    have h1 := (hDd (X + h) (hmapsI (A := Ω) X hX)).const_mul (Real.exp (lam1 * X.2))
    simpa [hφ, hh, hDu] using h1
  have hBCeq : ∀ X ∈ frontier Ω ×ˢ Ioc 0 T, Du X (p X) + p0 X * φ X = 0 := by
    intro X hX
    have h1 := hBc (X + h) ⟨by simpa [hh] using hX.1, by
      simp only [hh, Prod.snd_add]; linarith [hX.2.1], by
      simp only [hh, Prod.snd_add]; linarith [hX.2.2]⟩
    obtain ⟨hp1, hp2⟩ := hpX X ⟨hX.1, mem_univ _⟩
    rw [hp1, hp2] at h1
    simp only [hDu, hφ, smul_apply, smul_eq_mul]
    linear_combination (Real.exp (lam1 * X.2)) * h1
  have hW0 : ∀ x (hx : x ∈ closure Ω), W ((x, 0) + h) = r * y ⟨x, hx⟩ := fun x hx => by
    rw [hXh, zero_add]; exact hWT ⟨x, hx⟩
  have hgap := gap_of_class_gap hT heq S₀ hr hε hcg
  refine ⟨lam1, φ, ⟨fun q hq => ?_, ⟨hφc, Du, hDuc, hDud, fun X hX => (hBCeq X hX).le⟩,
    ⟨hφc, Du, hDuc, hDud, fun X hX => (hBCeq X hX).ge⟩, fun x hx => ?_⟩, fun X hX => ?_, hgap⟩
  · -- `W^{2,1}_q` regularity
    set q' := max q ((N : ℝ) + 3) with hq'
    have hq'N : (N : ℝ) + 2 < q' := lt_of_lt_of_le hq₀ (le_max_right _ _)
    set S' := hS q' (2 * T) hq'N hT2
    have hy' : y ∈ liftSet Ω β γ q' (2 * T) := liftSet_mono hΩo hT (by linarith) (hyq _ hq'N)
    obtain ⟨u', ut', ux', uxx', -, U', hu', hpde', -, -, -, hU'ae, hsol', h0', -, -⟩ :=
      S'.lift_solution hy'
    have hWW : ∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) (2 * T), (U' (x, t)).re = W (x, t) :=
      hsol'.eqOn S'.evol hsol fun x hx => by rw [h0' ⟨x, hx⟩]; exact (h0 ⟨x, hx⟩).symm
    set Qc := parabolicCyl Ω (0 : ℝ) ∩ {z : ℝ × (Fin N → ℝ) | z.1 < T}
    have hsub : Qc ⊆ (· + w) ⁻¹' (parabolicCyl Ω (0 : ℝ) ∩
        {z : ℝ × (Fin N → ℝ) | z.1 < 2 * T}) := fun z hz => by
      refine ⟨⟨?_, by simpa [hw] using hz.1.2⟩, ?_⟩
      · change ((0 : ℝ) : WithBot ℝ) < ((z.1 + T : ℝ) : WithBot ℝ)
        exact WithBot.coe_lt_coe.2 (by have := WithBot.coe_lt_coe.1 hz.1.1; linarith)
      · change z.1 + T < 2 * T
        have := hz.2; simp only [mem_ofPred_eq] at this; linarith
    have hsh := IsW12pSobolev.mono (IsW12pSobolev.comp_add hu' w) (Ω' := Qc) hsub
    have hQ2m := measurableSet_cyl hΩo (2 * T)
    have hpdesh : ∀ᵐ z ∂(volume.restrict Qc), ut' (z + w) =
        ∑ i, ∑ j, ((aKOf a (z + w) i j : ℝ) : ℂ) * uxx' i j (z + w) +
          ∑ i, ((bKOf b i (z + w) : ℝ) : ℂ) * ux' i (z + w) +
          ((cKOf c (z + w) : ℝ) : ℂ) * u' (z + w) + 0 := by
      have hmp := (measurePreserving_add_right (volume : Measure (ℝ × (Fin N → ℝ))) w
        ).restrict_preimage hQ2m
      exact ae_restrict_of_ae_restrict_of_subset hsub (hmp.quasiMeasurePreserving.ae hpde')
    have hmapsO : ∀ X ∈ Ω ×ˢ Ioo (0 : ℝ) T, X + h ∈ Ω ×ˢ Ioo 0 (2 * T) := fun X hX =>
      ⟨by simpa [hh] using hX.1, by simp only [hh, Prod.snd_add]; linarith [hX.2.1],
        by simp only [hh, Prod.snd_add]; linarith [hX.2.2]⟩
    have hK := isParabolicStrongSolution_of_krylov (F := fun _ => 0) hΩo hΩb
      (by linarith : (1 : ℝ) ≤ q')
      (aK := fun z => aKOf a (z + w)) (bK := fun i z => bKOf b i (z + w))
      (cK := fun z => cKOf c (z + w)) (a := symmT a) (b := b) (c := c)
      (fun X hX i j => by
        rw [← toTimeFirst_add_time, S'.ha (X + h) (hmapsO X hX) i j,
          (hco X ⟨hX.1, mem_univ _⟩).1])
      (fun X hX i => by
        rw [← toTimeFirst_add_time, S'.hb (X + h) (hmapsO X hX) i,
          (hco X ⟨hX.1, mem_univ _⟩).2.1])
      (fun X hX => by
        rw [← toTimeFirst_add_time, S'.hc (X + h) (hmapsO X hX),
          (hco X ⟨hX.1, mem_univ _⟩).2.2])
      hsh hpdesh
    have hint := Bounded.restrict_interior_prod_Ioc hΩo T
    rw [Bounded.interior_prod_Ioc hΩo] at hint
    have hae : (fun X => (u' (toTimeFirst X + w)).re) =ᵐ[volume.restrict (Ω ×ˢ Ioc 0 T)]
        fun X => W (X + h) := by
      rw [← hint]
      have := ae_shift hΩo (I := Ioc 0 (2 * T)) (fun t ht => ⟨by linarith [ht.1], ht.2.le⟩)
        hU'ae
      filter_upwards [this, ae_restrict_mem (hΩo.prod isOpen_Ioo).measurableSet] with X hX hXm
      simp only [Function.comp_apply] at hX
      rw [← toTimeFirst_add_time, ← hX]
      obtain ⟨x, t⟩ := X
      rw [hXh]
      exact hWW x (subset_closure hXm.1) (t + T) ⟨by linarith [hXm.2.1], by linarith [hXm.2.2]⟩
    have h1 := strongSol_congr_ae hK hae
    have e0 : (fun X : EuclideanSpace ℝ (Fin N) × ℝ =>
        ((fun _ : ℝ × (Fin N → ℝ) => (0 : ℂ)) (toTimeFirst X)).re) = fun _ => 0 := by
      funext X; simp
    rw [e0] at h1
    have hm : ContDiff ℝ ∞ fun t : ℝ => Real.exp (lam1 * t) :=
      Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
    have h2 := strongSol_timeMul (Q := Ω ×ˢ Ioc 0 T) (t₁ := 0) (t₂ := T)
      (fun X hX => ⟨mem_univ _, hX.2.1.le, hX.2.2⟩) hm h1
    have hder : ∀ t : ℝ, deriv (fun t : ℝ => Real.exp (lam1 * t)) t =
        lam1 * Real.exp (lam1 * t) := fun t => by
      have h1 : HasDerivAt (fun t : ℝ => lam1 * t) lam1 t := by
        simpa using (hasDerivAt_id t).const_mul lam1
      rw [h1.exp.deriv, mul_comm]
    have e1 : (fun X : EuclideanSpace ℝ (Fin N) × ℝ => Real.exp (lam1 * X.2) * 0 +
        deriv (fun t : ℝ => Real.exp (lam1 * t)) X.2 * W (X + h)) = fun X => lam1 * φ X := by
      funext X; rw [hder]; simp only [hφ]; ring
    rw [e1] at h2
    have h3 := strongSol_of_symmT (Bounded.restrict_interior_prod_Ioc hΩo T) h2
    refine strongSol_restrict subset_rfl ?_ (le_max_left _ _) h3
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top hΩb.measure_lt_top.ne (by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  · -- periodicity
    have hxc := subset_closure hx
    simp only [hφ, mul_zero, Real.exp_zero, one_mul]
    rw [hexpT, hcoc x hxc T ⟨hT.le, le_rfl⟩, hW0 x hxc, hWT ⟨x, hxc⟩, ← mul_assoc,
      inv_mul_cancel₀ hr.ne', one_mul]
  · -- positivity
    obtain ⟨x, t⟩ := X
    obtain ⟨hx, ht0, htT⟩ := hX
    refine mul_pos (Real.exp_pos _) ?_
    rcases eq_or_lt_of_le ht0 with h0' | h0'
    · rw [show t = 0 by simpa using h0'.symm, hW0 x hx]
      exact mul_pos hr (hypos _)
    · refine IsEvolSol.pos hΩs hT hlam0 hκ' ωf hω hell hbd ham hbm hcm hobl hmod hWsh
        (fun x' hx' => ?_) ⟨x, hx, ?_⟩ x hx t ⟨h0', htT⟩
      · beta_reduce
        rw [hW0 x' hx']
        exact (mul_pos hr (hypos _)).le
      · beta_reduce
        rw [hW0 x hx]
        exact (mul_pos hr (hypos _)).ne'

end ReactionDiffusionLib.LamLou.Internal.Ch02Eig

end
