/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch03Per.SysPicard
public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.WMPSystem
import ReactionDiffusionLib.LamLou.Internal.Ch01KS.ClassicalW21
import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.NoMax
import ReactionDiffusionLib.LamLou.Internal.Ch01KS.KSUnit

/-!
# Comparison for solutions of the cooperative system (internal)

For a solution `u` of the cooperative system (`IsSysSol`, coupling `c_{kℓ} ≥ 0` for `k ≠ ℓ` and
`|c_{kℓ}| ≤ M` on `Ω × (0, T)`), `u_k(·, 0) ≤ A` (`A ≥ 0`) for every `k` implies
`u_k ≤ A e^{ω t}` with `ω = K M` (`IsSysSol.le_exp`). Proof: `w_k = u_k − A e^{ω t}` is a strong
subsolution of the system with zero-order coefficients `c_{kk}` and coupling
`∑_{ℓ ≠ k} c_{kℓ} w_ℓ`, since `A e^{ω t} (∑_ℓ c_{kℓ} − ω) ≤ 0`, with
`B_k w_k = −p⁰_k A e^{ω t} ≤ 0`;
the weak maximum principle for cooperative systems (`wmp_system`) gives `w ≤ 0`.

Consequences: the sup bound `|u_k| ≤ A e^{ω t}` (`IsSysSol.abs_le_exp`), positivity
(`IsSysSol.nonneg`) and uniqueness (`IsSysSol.eqOn`). Solutions are a linear space
(`IsSysSol.comb`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch03Per.IsSysSol.le_exp`
* `ReactionDiffusionLib.LamLou.Internal.Ch03Per.IsSysSol.abs_le_exp`
* `ReactionDiffusionLib.LamLou.Internal.Ch03Per.IsSysSol.eqOn`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Per

open MeasureTheory Set Filter Topology TauCeti.PDE ReactionDiffusionLib.ParabolicEmbedding
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch01Huska
open scoped RealInnerProductSpace

variable {N K : ℕ}

/-- `X ↦ A e^{ω X.2}` is in `W^{2,1}_p` of a bounded open set, with derivatives `A ω e^{ω t}`,
`0`, `0`. -/
theorem isW21pSobolev_time_exp {p : ℝ} {Q : Set (EuclideanSpace ℝ (Fin N) × ℝ)}
    (hQ : IsOpen Q) (hQb : Bornology.IsBounded Q) (A ω : ℝ) :
    IsW21pSobolev p Q (fun X => ((A * Real.exp (ω * X.2) : ℝ) : ℂ))
      (fun X => ((A * ω * Real.exp (ω * X.2) : ℝ) : ℂ))
      (fun _ _ => ((0 : ℝ) : ℂ)) (fun _ _ _ => ((0 : ℝ) : ℂ)) := by
  refine Ch01KS.isW21pSobolev_of_classical (Fx := fun _ _ => 0) (Fxx := fun _ _ _ => 0) hQ
    hQb.isCompact_closure subset_closure (by fun_prop) (by fun_prop)
    (fun _ => continuousOn_const) (fun _ _ => continuousOn_const) (fun X _ => ?_)
    (fun X _ i => ?_) (fun X _ i l => ?_)
  · unfold HasLineDerivAt
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one]
    have h := ((((hasDerivAt_id (0 : ℝ)).const_add X.2).const_mul ω).exp).const_mul A
    convert h using 1
    · funext s; simp only [id]
    · simp only [id, add_zero, mul_one]; ring
  · unfold HasLineDerivAt
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, add_zero]
    exact hasDerivAt_const _ _
  · unfold HasLineDerivAt
    exact hasDerivAt_const _ _

/-- `CoeffBdOn` with another zero-order coefficient bounded by `Λ' ≥ Λ`. -/
theorem CoeffBdOn.with_c {S : Set (EuclideanSpace ℝ (Fin N) × ℝ)} {lam Λ Λ' : ℝ}
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c c' : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (h : CoeffBdOn S lam Λ a b c) (hΛ : Λ ≤ Λ')
    (hc' : ∀ X ∈ S, |c' X| ≤ Λ') : CoeffBdOn S lam Λ' a b c' := by
  refine ⟨h.hell, fun X hX => ?_, h.ham, h.hbm⟩
  obtain ⟨h1, h2, -⟩ := h.hbd X hX
  exact ⟨fun i j => (h1 i j).trans hΛ, h2.trans hΛ, hc' X hX⟩

variable {Ω : Set (EuclideanSpace ℝ (Fin N))}
  {a : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b p : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {p0 : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
  {C : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin K) (Fin K) ℝ} {s t lam Λ : ℝ}

namespace IsSysSol

/-- `μ u − v` of two solutions of the system is a solution. -/
theorem comb {u v : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (μ : ℝ)
    (hu : IsSysSol Ω a b p p0 C s t u) (hv : IsSysSol Ω a b p p0 C s t v) :
    IsSysSol Ω a b p p0 C s t (fun k X => μ * u k X - v k X) := by
  intro k
  refine ((hu k).comb μ (hv k)).congr_src fun X _ => ?_
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  ring_nf

/-- **Exponential upper bound for the cooperative system.** See the module docstring. -/
theorem le_exp (hH : ∀ k, EvolHyp Ω lam Λ 0 (a k) (b k) (p k) (fun _ => 0) (p0 k))
    {u : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hu : IsSysSol Ω a b p p0 C s t u)
    {M A : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hCb : ∀ X ∈ Ω ×ˢ Ioo s t, ∀ k l, |C X k l| ≤ M)
    (hcoop : ∀ k l, k ≠ l → ∀ X ∈ Ω ×ˢ Ioo s t, 0 ≤ C X k l)
    (h0 : ∀ k, ∀ x ∈ closure Ω, u k (x, s) ≤ A) :
    ∀ k, ∀ x ∈ closure Ω, ∀ t' ∈ Icc s t, u k (x, t') ≤ A * Real.exp (K * M * (t' - s)) := by
  rcases isEmpty_or_nonempty (Fin K) with hK | hK'
  · exact fun k => isEmptyElim k
  obtain ⟨k₀⟩ := hK'
  set ω : ℝ := K * M with hω
  have hω0 : 0 ≤ ω := by positivity
  set A' : ℝ := A * Real.exp (-(ω * s)) with hA'
  have hA'0 : 0 ≤ A' := by positivity
  set w : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ :=
    fun k X => u k X - A' * Real.exp (ω * X.2) with hw
  choose Du hDc hDd hBc using fun k => (hu k).grad
  have hΩ := (hH k₀).hΩ
  have hsys : SysHyp Ω s t lam (|Λ| + M) a b p (fun k l X => C X k l) p0 w Du := by
    refine ⟨fun k => ?_, fun k l hkl X hX => ⟨hcoop k l hkl X hX, ?_⟩, fun k => ?_,
      fun k Q' h1 h2 h3 => ?_, hDc, fun k X hX => ?_, fun k X hX => ?_, fun k X hX => ?_⟩
    · exact CoeffBdOn.with_c ((hH k).hco.mono (prod_mono subset_rfl (subset_univ _)))
        ((le_abs_self Λ).trans (by linarith)) fun X hX => (hCb X hX k k).trans (by
          linarith [abs_nonneg Λ])
    · linarith [(le_abs_self _).trans (hCb X hX k l), abs_nonneg Λ]
    · exact (hu k).cont.sub (Continuous.continuousOn (by fun_prop))
    · obtain ⟨ut, ux, uxx, hW, heq⟩ := (hu k).strong Q' h1 h2 h3
      have hQb : Bornology.IsBounded Q' := h2.isBounded.subset subset_closure
      have hm := Ch01KS.isW21pSobolev_const_mul (-1)
        (isW21pSobolev_time_exp (p := (N : ℝ) + 1) h1 hQb A' ω)
      refine ⟨fun X => ut X + -1 * (A' * ω * Real.exp (ω * X.2)), fun i X => ux i X + -1 * 0,
        fun i j X => uxx i j X + -1 * 0, ?_, ?_⟩
      · have h := isW21pSobolev_add hW hm
        simpa only [neg_one_mul, ← sub_eq_add_neg] using h
      · filter_upwards [heq, ae_restrict_mem h1.measurableSet] with X hX hXQ
        have hX' : X ∈ Ω ×ˢ Ioo s t := h3 (subset_closure hXQ)
        have hsplit : ∑ l, C X k l * u l X =
            C X k k * u k X + ∑ l ∈ Finset.univ.erase k, C X k l * u l X :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ k)).symm
        have hsplit1 : ∑ l, C X k l =
            C X k k + ∑ l ∈ Finset.univ.erase k, C X k l :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ k)).symm
        have hrow : ∑ l, C X k l ≤ ω := by
          have := abs_coupling_le hM (hCb X hX') (v := fun _ => 1) (V := 1)
            (fun _ => by simp) k
          simp only [mul_one] at this
          exact (le_abs_self _).trans this
        have hcomp : ∑ l ∈ Finset.univ.erase k, C X k l * w l X =
            ∑ l ∈ Finset.univ.erase k, C X k l * u l X -
              A' * Real.exp (ω * X.2) * ∑ l ∈ Finset.univ.erase k, C X k l := by
          simp only [hw, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun l _ => ?_
          ring
        rw [hcomp]
        simp only [mul_zero, add_zero, zero_mul, sub_zero] at hX ⊢
        have he : 0 ≤ A' * Real.exp (ω * X.2) := by positivity
        have : A' * Real.exp (ω * X.2) * (∑ l, C X k l - ω) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos he (by linarith)
        rw [hsplit1] at this
        rw [hsplit] at hX
        simp only [hw]
        nlinarith
    · have := ((hDd k X hX).sub_const (A' * Real.exp (ω * X.2)))
      simpa [hw] using this
    · have h1 := hBc k X hX
      have hp0 := ((hH k).hobl X ⟨hX.1, mem_univ _⟩).2
      simp only [hw]
      have : (Du k X) (p k X) + p0 k X * (u k X - A' * Real.exp (ω * X.2)) =
          ((Du k X) (p k X) + p0 k X * u k X) - p0 k X * (A' * Real.exp (ω * X.2)) := by ring
      rw [this, h1, zero_sub, neg_nonpos]
      positivity
    · exact (hH k).hobl X ⟨hX.1, mem_univ _⟩
  have hwle := wmp_system (hH k₀).hN hΩ (hH k₀).hlam (by positivity) hsys (fun k x hx => by
    have h1 := h0 k x hx
    have he : A' * Real.exp (ω * s) = A := by
      rw [hA', mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    simp only [hw]
    linarith)
  intro k x hx t' ht'
  have h1 := hwle k x hx t' ht'
  have he : A' * Real.exp (ω * t') = A * Real.exp (ω * (t' - s)) := by
    rw [hA', mul_assoc, ← Real.exp_add]; congr 2; ring
  simp only [hw, sub_nonpos] at h1
  rw [← he]
  exact h1

/-- **Sup bound for the cooperative system**: `|u_k(·, s)| ≤ A` for every `k` ⇒
`|u_k| ≤ A e^{K M (t' − s)}`. -/
theorem abs_le_exp (hH : ∀ k, EvolHyp Ω lam Λ 0 (a k) (b k) (p k) (fun _ => 0) (p0 k))
    {u : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hu : IsSysSol Ω a b p p0 C s t u)
    {M A : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hCb : ∀ X ∈ Ω ×ˢ Ioo s t, ∀ k l, |C X k l| ≤ M)
    (hcoop : ∀ k l, k ≠ l → ∀ X ∈ Ω ×ˢ Ioo s t, 0 ≤ C X k l)
    (h0 : ∀ k, ∀ x ∈ closure Ω, |u k (x, s)| ≤ A) :
    ∀ k, ∀ x ∈ closure Ω, ∀ t' ∈ Icc s t, |u k (x, t')| ≤ A * Real.exp (K * M * (t' - s)) := by
  intro k x hx t' ht'
  have hneg : IsSysSol Ω a b p p0 C s t (fun k X => -1 * u k X - 0) := by
    have := hu.comb (-1) (v := fun _ _ => 0) (fun l => by
      simpa using (IsSrcSol.zero (Ω := Ω) (a := a l) (b := b l) (p := p l)
        (c := fun _ => 0) (p0 := p0 l) (s := s) (t := t)))
    exact this
  have h1 := hu.le_exp hH hM hA hCb hcoop (fun l y hy => (abs_le.1 (h0 l y hy)).2) k x hx t' ht'
  have h2 := hneg.le_exp hH hM hA hCb hcoop (fun l y hy => by
    have := (abs_le.1 (h0 l y hy)).1; simp only [sub_zero]; linarith) k x hx t' ht'
  simp only [sub_zero] at h2
  exact abs_le.2 ⟨by linarith, h1⟩

/-- **Positivity for the cooperative system**: `u_k(·, s) ≥ 0` for every `k` ⇒ `u ≥ 0`. -/
theorem nonneg (hH : ∀ k, EvolHyp Ω lam Λ 0 (a k) (b k) (p k) (fun _ => 0) (p0 k))
    {u : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hu : IsSysSol Ω a b p p0 C s t u)
    {M : ℝ} (hM : 0 ≤ M) (hCb : ∀ X ∈ Ω ×ˢ Ioo s t, ∀ k l, |C X k l| ≤ M)
    (hcoop : ∀ k l, k ≠ l → ∀ X ∈ Ω ×ˢ Ioo s t, 0 ≤ C X k l)
    (h0 : ∀ k, ∀ x ∈ closure Ω, 0 ≤ u k (x, s)) :
    ∀ k, ∀ x ∈ closure Ω, ∀ t' ∈ Icc s t, 0 ≤ u k (x, t') := by
  intro k x hx t' ht'
  have hneg : IsSysSol Ω a b p p0 C s t (fun k X => -1 * u k X - 0) :=
    hu.comb (-1) (v := fun _ _ => 0) (fun l => by
      simpa using (IsSrcSol.zero (Ω := Ω) (a := a l) (b := b l) (p := p l)
        (c := fun _ => 0) (p0 := p0 l) (s := s) (t := t)))
  have h2 := hneg.le_exp hH hM le_rfl hCb hcoop (fun l y hy => by
    have := h0 l y hy; simp only [sub_zero]; linarith) k x hx t' ht'
  simp only [sub_zero, zero_mul] at h2
  linarith

/-- **Uniqueness for the cooperative system.** -/
theorem eqOn (hH : ∀ k, EvolHyp Ω lam Λ 0 (a k) (b k) (p k) (fun _ => 0) (p0 k))
    {u v : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hu : IsSysSol Ω a b p p0 C s t u)
    (hv : IsSysSol Ω a b p p0 C s t v)
    {M : ℝ} (hM : 0 ≤ M) (hCb : ∀ X ∈ Ω ×ˢ Ioo s t, ∀ k l, |C X k l| ≤ M)
    (hcoop : ∀ k l, k ≠ l → ∀ X ∈ Ω ×ˢ Ioo s t, 0 ≤ C X k l)
    (h0 : ∀ k, ∀ x ∈ closure Ω, u k (x, s) = v k (x, s)) :
    ∀ k, ∀ x ∈ closure Ω, ∀ t' ∈ Icc s t, u k (x, t') = v k (x, t') := by
  intro k x hx t' ht'
  have h := (hu.comb 1 hv).abs_le_exp hH hM le_rfl hCb hcoop (fun l y hy => by
    simp [h0 l y hy]) k x hx t' ht'
  simp only [zero_mul, one_mul] at h
  linarith [abs_nonneg (u k (x, t') - v k (x, t')), abs_le.1 h]

end IsSysSol

end ReactionDiffusionLib.LamLou.Internal.Ch03Per

end
