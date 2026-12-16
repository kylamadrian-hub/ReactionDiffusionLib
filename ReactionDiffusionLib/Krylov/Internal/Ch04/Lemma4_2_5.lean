/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch04.RealPart
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Krylov, Lemma 4.2.5 (p. 102)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Chapter 4, §2, p. 102:

"**5. Lemma.** Let `m ∈ {0, 1, 2, ...}` and let `u ∈ C_0^∞(ℝ^{d+1})` be such that `Lu + u_t`
vanishes in `Q_2`. Then
`max_{Q_1} (|D^m u_xx|² + |D^m u_t|²) ≤ N ∫_{Q_2} |u_xx|² dxdt`, (9)
where `N = N(d, m, κ)`."

Here `L = a^{ij}(t) D_{ij}` with `a` as on p. 93 (`IsCh4Coeff`), `Q_r = (0, r²) × B_r`
(`cylQ`), functions are complex valued and "vanishes in `Q_2`" means almost everywhere in `Q_2`
(Preface, p. xv). `|D^m v|` is the Euclidean norm of the array `(D^β v)_{|β| = m}` of all
`x`-derivatives of order `m` (ordered multi-indices `β : Fin m → Fin d`; Preface, p. xiv:
"any fixed norm"), and `|u_xx|` is `hessNorm`. "max over `Q_1`" is encoded as a bound at every
point of `Q_1`.

**Route.** Krylov derives (9) from Theorem 2.4.9 and Lemma 4.2.2. Here it is proved directly for
`a = a(t)`: the `x`-derivatives of the real and imaginary parts of `u_{x^i x^j}` are `L`-caloric;
interior energy estimates (`higher_interior`), a Sobolev bound with one time derivative
(`cyl_embedding`) and the equation give `|D^β g|² ≤ N ∫_{Q_2} g²` on `Q_1` for every `L`-caloric
`g` (`cal_sup_dxs`); this is applied to `g = Re u_{x^i x^j}, Im u_{x^i x^j}`, and
`|u_t| ≤ κ⁻¹ Σ |u_{x^k x^l}|` handles `D^m u_t`. The compact support of `u` is not used
(`lemma_4_2_5_loc` holds for `u ∈ C^∞_loc`).
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Set Filter Topology
open scoped ContDiff

variable {d : ℕ}

/-- `|D^m u_xx|²(z) = Σ_{|β| = m} Σ_{i,j} |D^β u_{x^i x^j}(z)|²` (Krylov, Lemma 4.2.5). -/
noncomputable def normSqDmUxxF (m : ℕ) (u : ℝ × (Fin d → ℝ) → ℂ) (z : ℝ × (Fin d → ℝ)) : ℝ :=
  ∑ β : Fin m → Fin d, ∑ i, ∑ j, ‖dxs β (dXXcF u i j) z‖ ^ 2

/-- `|D^m u_t|²(z) = Σ_{|β| = m} |D^β u_t(z)|²` (Krylov, Lemma 4.2.5). -/
noncomputable def normSqDmUtF (m : ℕ) (u : ℝ × (Fin d → ℝ) → ℂ) (z : ℝ × (Fin d → ℝ)) : ℝ :=
  ∑ β : Fin m → Fin d, ‖dxs β (dTcF u) z‖ ^ 2

theorem cylQ_two : cylQ d 2 = cyl d 4 2 := by
  rw [cylQ_eq_cyl]; norm_num

theorem cylQ_one : cylQ d 1 = cyl d 1 1 := by
  rw [cylQ_eq_cyl, one_pow]

theorem hessNorm_sq {X : Type*} (v : Fin d → Fin d → X → ℂ) (z : X) :
    hessNorm v z ^ 2 = ∑ i, ∑ j, ‖v i j z‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem norm_sq_eq_re_im (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

theorem sq_double_sum_abs_le (A : Fin d → Fin d → ℝ) :
    (∑ k, ∑ l, |A k l|) ^ 2 ≤ (d : ℝ) ^ 2 * ∑ k, ∑ l, A k l ^ 2 := by
  have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun k => ∑ l, |A k l|)
  have h2 : ∀ k, (∑ l, |A k l|) ^ 2 ≤ d * ∑ l, A k l ^ 2 := fun k => by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun l => |A k l|)
    simpa [sq_abs] using this
  simp only [Finset.card_univ, Fintype.card_fin] at h1
  calc _ ≤ (d : ℝ) * ∑ k, (∑ l, |A k l|) ^ 2 := h1
    _ ≤ d * ∑ k, (d * ∑ l, A k l ^ 2) := by gcongr with k; exact h2 k
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- `Re`/`Im` of `D^β u_{x^i x^j}` and of `D^β u_t`. -/
theorem dxs_dXXc_clm (L : ℂ →L[ℝ] ℝ) {u : ℝ × (Fin d → ℝ) → ℂ} (hu : ContDiff ℝ ∞ u)
    {m : ℕ} (β : Fin m → Fin d) (i j : Fin d) (z : ℝ × (Fin d → ℝ)) :
    L (dxs β (dXXcF u i j) z) = dxs β (dd (dirX j) (dd (dirX i) fun z => L (u z))) z := by
  have hd := fun {f : ℝ × (Fin d → ℝ) → ℂ} (hf : ContDiff ℝ ∞ f) => differentiable_of_smooth hf
  rw [dd_clm_comp L (hd hu), dd_clm_comp L (hd (contDiff_dd hu _)),
    dxs_clm_comp L (contDiff_dd (contDiff_dd hu _) _)]
  rfl

theorem dxs_dTc_clm (L : ℂ →L[ℝ] ℝ) {u : ℝ × (Fin d → ℝ) → ℂ} (hu : ContDiff ℝ ∞ u)
    {m : ℕ} (β : Fin m → Fin d) (z : ℝ × (Fin d → ℝ)) :
    L (dxs β (dTcF u) z) = dd dirT (dxs β fun z => L (u z)) z := by
  rw [dd_dxs_comm (f := fun z => L (u z)) (L.contDiff.comp hu),
    dd_clm_comp L (differentiable_of_smooth hu),
    dxs_clm_comp L (contDiff_dd hu _)]
  rfl

/-- The bound of `|D^β u_t|²` for a real `L`-caloric `g` by the second derivatives. -/
theorem sq_dT_dxs_le {κ : ℝ} (hκ : 0 < κ) {a : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (ha : IsCh4Coeff κ a) {S R : ℝ} {g : ℝ × (Fin d → ℝ) → ℝ} (hg : IsCal a S R g) {m : ℕ}
    (β : Fin m → Fin d) {z : ℝ × (Fin d → ℝ)} (hz : z ∈ cyl d S R) :
    dd dirT (dxs β g) z ^ 2 ≤
      κ⁻¹ ^ 2 * d ^ 2 * ∑ k, ∑ l, dxs β (dd (dirX l) (dd (dirX k) g)) z ^ 2 := by
  have h := abs_dT_le_of_isCal hκ ha (hg.dxs β) z hz
  have hc : ∀ k l, dd (dirX l) (dd (dirX k) (dxs β g)) = dxs β (dd (dirX l) (dd (dirX k) g)) :=
    fun k l => by
      rw [dd_dxs_comm hg.1 _ β, dd_dxs_comm (contDiff_dd hg.1 _) _ β]
  simp only [hc] at h
  calc dd dirT (dxs β g) z ^ 2 = |dd dirT (dxs β g) z| ^ 2 := (sq_abs _).symm
    _ ≤ (κ⁻¹ * ∑ k, ∑ l, |dxs β (dd (dirX l) (dd (dirX k) g)) z|) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = κ⁻¹ ^ 2 * (∑ k, ∑ l, |dxs β (dd (dirX l) (dd (dirX k) g)) z|) ^ 2 := by ring
    _ ≤ κ⁻¹ ^ 2 * (d ^ 2 * ∑ k, ∑ l, dxs β (dd (dirX l) (dd (dirX k) g)) z ^ 2) := by
        gcongr; exact sq_double_sum_abs_le _
    _ = _ := by ring

/-- **Krylov, Lemma 4.2.5 for `u ∈ C^∞_loc(ℝ^{d+1})`.** -/
theorem lemma_4_2_5_loc (m : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ N, 0 ≤ N ∧ ∀ a : ℝ → Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ a →
      ∀ u : ℝ × (Fin d → ℝ) → ℂ, ContDiff ℝ ∞ u →
        (∀ᵐ z ∂(volume.restrict (cylQ d 2)), modelOp a (dXXcF u) z + dTcF u z = 0) →
        ∀ z ∈ cylQ d 1, normSqDmUxxF m u z + normSqDmUtF m u z ≤
          N * ∫ z in cylQ d 2, hessNorm (dXXcF u) z ^ 2 := by
  obtain ⟨N0, hN0, hsup⟩ := cal_sup_dxs (d := d) hκ m
  set c : ℝ := 1 + κ⁻¹ ^ 2 * d ^ 2
  refine ⟨(d : ℝ) ^ m * c * N0, by positivity, fun a ha u hu h z hz => ?_⟩
  rw [cylQ_two] at h ⊢
  rw [cylQ_one] at hz
  have hzQ : z ∈ cyl d 4 2 := cyl_mono (by norm_num) (by norm_num) hz
  set ur : ℝ × (Fin d → ℝ) → ℝ := fun z => Complex.reCLM (u z)
  set ui : ℝ × (Fin d → ℝ) → ℝ := fun z => Complex.imCLM (u z)
  have hr : IsCal a 4 2 ur := isCal_re hu h
  have hi : IsCal a 4 2 ui := isCal_im hu h
  set X : (Fin m → Fin d) → ℝ := fun β =>
    ∑ i, ∑ j, dxs β (dd (dirX j) (dd (dirX i) ur)) z ^ 2
  set Y : (Fin m → Fin d) → ℝ := fun β =>
    ∑ i, ∑ j, dxs β (dd (dirX j) (dd (dirX i) ui)) z ^ 2
  set J := ∫ z in cyl d 4 2, hessNorm (dXXcF u) z ^ 2
  have hxx : normSqDmUxxF m u z = ∑ β, (X β + Y β) := by
    simp only [normSqDmUxxF, X, Y, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => ?_
    rw [norm_sq_eq_re_im, ← Complex.reCLM_apply, ← Complex.imCLM_apply,
      dxs_dXXc_clm _ hu, dxs_dXXc_clm _ hu]
  have htt : normSqDmUtF m u z ≤ ∑ β, κ⁻¹ ^ 2 * d ^ 2 * (X β + Y β) := by
    refine Finset.sum_le_sum fun β _ => ?_
    rw [norm_sq_eq_re_im, ← Complex.reCLM_apply, ← Complex.imCLM_apply,
      dxs_dTc_clm _ hu, dxs_dTc_clm _ hu, mul_add]
    exact add_le_add (sq_dT_dxs_le hκ ha hr β hzQ) (sq_dT_dxs_le hκ ha hi β hzQ)
  -- the integral of `|u_xx|²`
  have hcont : ∀ (g : ℝ × (Fin d → ℝ) → ℝ), ContDiff ℝ ∞ g → ∀ i j,
      IntegrableOn (fun z => dd (dirX j) (dd (dirX i) g) z ^ 2) (cyl d 4 2) := fun g hg i j =>
    integrableOn_cyl_of_continuous ((contDiff_dd (contDiff_dd hg _) _).continuous.pow 2) _ _
  have hJ : J = ∑ i, ∑ j, ((∫ z in cyl d 4 2, dd (dirX j) (dd (dirX i) ur) z ^ 2) +
      ∫ z in cyl d 4 2, dd (dirX j) (dd (dirX i) ui) z ^ 2) := by
    have hpt : ∀ z, hessNorm (dXXcF u) z ^ 2 = ∑ i, ∑ j,
        (dd (dirX j) (dd (dirX i) ur) z ^ 2 + dd (dirX j) (dd (dirX i) ui) z ^ 2) := by
      intro z
      rw [hessNorm_sq]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have e1 := dxs_dXXc_clm Complex.reCLM hu (Fin.elim0 : Fin 0 → Fin d) i j z
      have e2 := dxs_dXXc_clm Complex.imCLM hu (Fin.elim0 : Fin 0 → Fin d) i j z
      simp only [dxs_zero] at e1 e2
      rw [norm_sq_eq_re_im, ← Complex.reCLM_apply, ← Complex.imCLM_apply, e1, e2]
    have hcont2 : ∀ i j, IntegrableOn (fun z => dd (dirX j) (dd (dirX i) ur) z ^ 2 +
        dd (dirX j) (dd (dirX i) ui) z ^ 2) (cyl d 4 2) := fun i j =>
      integrableOn_cyl_of_continuous
        (((contDiff_dd (contDiff_dd hr.1 _) _).continuous.pow 2).add
          ((contDiff_dd (contDiff_dd hi.1 _) _).continuous.pow 2)) _ _
    simp only [J, hpt]
    rw [integral_finsetSum (f := fun i z => ∑ j, (dd (dirX j) (dd (dirX i) ur) z ^ 2 +
      dd (dirX j) (dd (dirX i) ui) z ^ 2)) _ fun i _ => integrable_finsetSum _ fun j _ =>
      hcont2 i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum (f := fun j z => dd (dirX j) (dd (dirX i) ur) z ^ 2 +
      dd (dirX j) (dd (dirX i) ui) z ^ 2) _ fun j _ => hcont2 i j]
    exact Finset.sum_congr rfl fun j _ => integral_add (hcont ur hr.1 i j) (hcont ui hi.1 i j)
  have hXY : ∀ β, X β + Y β ≤ N0 * J := by
    intro β
    rw [hJ, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_add]
    exact add_le_add (hsup a ha _ ((hr.dd i).dd j) β z hz)
      (hsup a ha _ ((hi.dd i).dd j) β z hz)
  have hJ0 : 0 ≤ J := integral_nonneg fun _ => sq_nonneg _
  calc normSqDmUxxF m u z + normSqDmUtF m u z
      ≤ ∑ β, (X β + Y β) + ∑ β, κ⁻¹ ^ 2 * d ^ 2 * (X β + Y β) := by rw [hxx]; gcongr
    _ = ∑ β : Fin m → Fin d, c * (X β + Y β) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun β _ => ?_; ring
    _ ≤ ∑ _β : Fin m → Fin d, c * (N0 * J) := by
        gcongr with β; exact hXY β
    _ = (d : ℝ) ^ m * c * N0 * J := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast; ring

/-- **Krylov, Lemma 4.2.5 (p. 102).** Let `κ ∈ (0, 1)` and `m ∈ {0, 1, 2, ...}`. There is
`N = N(d, m, κ)` such that for every Chapter 4 coefficient `a` and every `u ∈ C_0^∞(ℝ^{d+1})`
with `Lu + u_t = 0` (a.e.) in `Q_2`,
`|D^m u_xx|² + |D^m u_t|² ≤ N ∫_{Q_2} |u_xx|²` at every point of `Q_1`. -/
theorem krylov_lemma_4_2_5_cylQ (d m : ℕ) {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) :
    ∃ N : ℝ, ∀ a : ℝ → Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ a →
      ∀ u : ℝ × (Fin d → ℝ) → ℂ, ContDiff ℝ ∞ u → HasCompactSupport u →
        (∀ᵐ z ∂(volume.restrict (cylQ d 2)), modelOp a (dXXcF u) z + dTcF u z = 0) →
        ∀ z ∈ cylQ d 1, normSqDmUxxF m u z + normSqDmUtF m u z ≤
          N * ∫ z in cylQ d 2, hessNorm (dXXcF u) z ^ 2 := by
  obtain ⟨N, -, hN⟩ := lemma_4_2_5_loc (d := d) m hκ.1
  exact ⟨N, fun a ha u hu _ h z hz => hN a ha u hu h z hz⟩

end ReactionDiffusionLib.Krylov

end
