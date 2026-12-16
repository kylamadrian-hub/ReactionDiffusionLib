/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch04.CylEmbedding

/-!
# Interior sup bounds of `x`-derivatives of `L`-caloric functions (real form)

Infrastructure for Krylov, GSM 96, Lemma 4.2.5 (p. 102), proved directly for `a = a(t)`.

* `cal_sup_sq`: if `g` is `L`-caloric in `(0, 2) × B_{3/2}`, then
  `g(z)² ≤ N ∫_{(0,2) × B_{3/2}} g²` for `z ∈ (0, 1) × B_1`, `N = N(d, κ)`.
* `cal_sup_dxs`: if `g` is `L`-caloric in `Q_2 = (0, 4) × B_2`, then for every `m` and
  `|β| = m`, `(D^β g(z))² ≤ N ∫_{Q_2} g²` on `Q_1`, `N = N(d, m, κ)`.

Proof: the Sobolev bound with one time derivative (`cyl_embedding`), the equation
`g_t = -a^{ij} g_{x^i x^j}` (the `x`-derivatives of `g` are `L`-caloric), the Cauchy–Schwarz
inequality and the interior `L_2` estimates `higher_interior`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Set Filter Topology
open scoped ContDiff

variable {d : ℕ}

theorem dxs_cons {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} (i : Fin d)
    (ι : Fin n → Fin d) (f : ℝ × (Fin d → ℝ) → F) :
    dxs (Fin.cons i ι : Fin (n + 1) → Fin d) f = dd (dirX i) (dxs ι f) := by
  rw [dxs_succ, Fin.cons_zero, Fin.tail_cons]

theorem volume_cyl_pos {S R : ℝ} (hS : 0 < S) (hR : 0 < R) : 0 < volume.real (cyl d S R) := by
  have hne : (cyl d S R).Nonempty := ⟨(S / 2, 0), ⟨by constructor <;> linarith, by
    simp [eBall, hR]⟩⟩
  exact ENNReal.toReal_pos ((isOpen_cyl S R).measure_pos volume hne).ne'
    (volume_cyl_lt_top S R).ne

/-- **Cauchy–Schwarz on a cylinder.** `(∫_Q |f|)² ≤ |Q| ∫_Q f²` for continuous `f`. -/
theorem sq_integral_abs_le {S R : ℝ} (hS : 0 < S) (hR : 0 < R) {f : ℝ × (Fin d → ℝ) → ℝ}
    (hf : Continuous f) :
    (∫ z in cyl d S R, |f z|) ^ 2 ≤ volume.real (cyl d S R) * ∫ z in cyl d S R, f z ^ 2 := by
  set V := volume.real (cyl d S R)
  have hV := volume_cyl_pos (d := d) hS hR
  set I := ∫ z in cyl d S R, |f z|
  have h1 : IntegrableOn (fun z => |f z|) (cyl d S R) := integrableOn_cyl_of_continuous hf.abs S R
  have h2 : IntegrableOn (fun z => f z ^ 2) (cyl d S R) :=
    integrableOn_cyl_of_continuous (hf.pow 2) S R
  have h0 : 0 ≤ ∫ z in cyl d S R, (V * |f z| - I) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hexp : ∫ z in cyl d S R, (V * |f z| - I) ^ 2 =
      V ^ 2 * (∫ z in cyl d S R, f z ^ 2) - V * I ^ 2 := by
    have : ∀ z, (V * |f z| - I) ^ 2 = V ^ 2 * f z ^ 2 + (-(2 * V * I) * |f z| + I ^ 2) := by
      intro z; rw [← sq_abs (f z)]; ring
    simp_rw [this]
    have hc : IntegrableOn (fun _ : ℝ × (Fin d → ℝ) => I ^ 2) (cyl d S R) :=
      integrableOn_const (volume_cyl_lt_top S R).ne
    rw [integral_add (f := fun z => V ^ 2 * f z ^ 2)
      (g := fun z => -(2 * V * I) * |f z| + I ^ 2) (h2.const_mul _)
      ((h1.const_mul _).add hc), integral_add (f := fun z => -(2 * V * I) * |f z|)
      (g := fun _ => I ^ 2) (h1.const_mul _) hc, integral_const_mul, integral_const_mul,
      setIntegral_const]
    simp only [smul_eq_mul, V, I]
    ring
  rw [hexp] at h0
  have : V * I ^ 2 ≤ V * (V * ∫ z in cyl d S R, f z ^ 2) := by nlinarith
  exact le_of_mul_le_mul_left this hV

theorem integral_abs_le_sqrt {S R : ℝ} (hS : 0 < S) (hR : 0 < R) {f : ℝ × (Fin d → ℝ) → ℝ}
    (hf : Continuous f) {N J : ℝ} (hN : 0 ≤ N)
    (hfJ : ∫ z in cyl d S R, f z ^ 2 ≤ N * J) :
    ∫ z in cyl d S R, |f z| ≤ Real.sqrt (volume.real (cyl d S R) * N) * Real.sqrt J := by
  rw [← Real.sqrt_mul (mul_nonneg (volume_cyl_pos hS hR).le hN)]
  refine Real.le_sqrt_of_sq_le ((sq_integral_abs_le hS hR hf).trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hfJ (volume_cyl_pos hS hR).le

/-- The equation bounds `D^ι g_t` by `D^ι g_{xx}` almost everywhere. -/
theorem ae_abs_dxs_dT_le {κ : ℝ} (hκ : 0 < κ) {a : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (ha : IsCh4Coeff κ a) {S R : ℝ} {g : ℝ × (Fin d → ℝ) → ℝ} (hg : IsCal a S R g) {n : ℕ}
    (ι : Fin n → Fin d) :
    ∀ᵐ z ∂(volume.restrict (cyl d S R)), |dxs ι (dd dirT g) z| ≤
      κ⁻¹ * ∑ k, ∑ l, |dxs (Fin.cons l (Fin.cons k ι) : Fin (n + 2) → Fin d) g z| := by
  filter_upwards [ae_restrict_of_ae (ae_slab_of_isCal (hg.dxs ι)),
    ae_restrict_mem (measurableSet_cyl S R)] with z hz hzc
  have he := hz (cyl_subset_slab S R hzc) hzc.2
  rw [← dd_dxs_comm hg.1 dirT ι]
  have : dd dirT (dxs ι g) z = -∑ k, ∑ l, a z.1 k l * dd (dirX l) (dd (dirX k) (dxs ι g)) z := by
    linarith
  rw [this, abs_neg, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [abs_mul, dxs_cons, dxs_cons]
  exact mul_le_mul_of_nonneg_right (ha.abs_entry_le hκ _ _ _) (abs_nonneg _)


/-- **Interior sup bound** (one cylinder). -/
theorem cal_sup_sq {κ : ℝ} (hκ : 0 < κ) :
    ∃ N, 0 ≤ N ∧ ∀ a : ℝ → Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ a →
      ∀ g : ℝ × (Fin d → ℝ) → ℝ, IsCal a 2 (3 / 2) g → ∀ z ∈ cyl d 1 1,
        g z ^ 2 ≤ N * ∫ z in cyl d 2 (3 / 2), g z ^ 2 := by
  obtain ⟨Ne, hNe, hemb⟩ := cyl_embedding (d := d) (show (1 : ℝ) < 3 / 2 by norm_num)
    (show (1 : ℝ) < 5 / 4 by norm_num)
  have hhi : ∀ l : ℕ, ∃ N, 0 ≤ N ∧ ∀ a : ℝ → Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ a →
      ∀ w : ℝ × (Fin d → ℝ) → ℝ, IsCal a 2 (3 / 2) w → ∀ ι : Fin l → Fin d,
        ∫ z in cyl d (3 / 2) (5 / 4), dxs ι w z ^ 2 ≤ N * ∫ z in cyl d 2 (3 / 2), w z ^ 2 :=
    fun l => higher_interior hκ l (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  choose Nf hNf0 hNf using hhi
  set V := volume.real (cyl d (3 / 2) (5 / 4))
  set c : ℕ → ℝ := fun l => Real.sqrt (V * Nf l) +
    κ⁻¹ * ∑ _k : Fin d, ∑ _l' : Fin d, Real.sqrt (V * Nf (l + 2)) with hc
  set K := Ne * ∑ l ∈ Finset.range (d + 1), ∑ _ι : Fin l → Fin d, c l
  have hc0 : ∀ l, 0 ≤ c l := fun l => by positivity
  refine ⟨K ^ 2, by positivity, fun a ha g hg z hz => ?_⟩
  set J := ∫ z in cyl d 2 (3 / 2), g z ^ 2
  have hJ : 0 ≤ J := integral_nonneg fun _ => sq_nonneg _
  have hK : 0 ≤ K := by positivity
  have hg' := hg.mono (show (3 : ℝ) / 2 ≤ 2 by norm_num) (show (5 : ℝ) / 4 ≤ 3 / 2 by norm_num)
  have hS : (0 : ℝ) < 3 / 2 := by norm_num
  have hR : (0 : ℝ) < 5 / 4 := by norm_num
  have hterm : ∀ (l : ℕ) (ι : Fin l → Fin d), ∫ z in cyl d (3 / 2) (5 / 4),
      (|dxs ι g z| + |dxs ι (dd dirT g) z|) ≤ c l * Real.sqrt J := by
    intro l ι
    have hcd : ∀ {n : ℕ} (β : Fin n → Fin d), Continuous (dxs β g) :=
      fun β => (contDiff_dxs hg.1 β).continuous
    have hct : Continuous (dxs ι (dd dirT g)) := (contDiff_dxs (contDiff_dd hg.1 _) ι).continuous
    have hcons : ∀ k l', Continuous fun z =>
        |dxs (Fin.cons l' (Fin.cons k ι) : Fin (l + 2) → Fin d) g z| := fun k l' => (hcd _).abs
    have hsum : Continuous fun z => κ⁻¹ * ∑ k, ∑ l',
        |dxs (Fin.cons l' (Fin.cons k ι) : Fin (l + 2) → Fin d) g z| :=
      continuous_const.mul (continuous_finsetSum _ fun k _ => continuous_finsetSum _
        fun l' _ => hcons k l')
    rw [integral_add (integrableOn_cyl_of_continuous (hcd ι).abs _ _)
      (integrableOn_cyl_of_continuous hct.abs _ _)]
    have h1 := integral_abs_le_sqrt hS hR (hcd ι) (hNf0 l) (hNf l a ha g hg ι)
    have h2 : ∫ z in cyl d (3 / 2) (5 / 4), |dxs ι (dd dirT g) z| ≤
        κ⁻¹ * ∑ _k : Fin d, ∑ _l' : Fin d, Real.sqrt (V * Nf (l + 2)) * Real.sqrt J := by
      refine (integral_mono_ae (integrableOn_cyl_of_continuous hct.abs _ _)
        (integrableOn_cyl_of_continuous hsum _ _) (ae_abs_dxs_dT_le hκ ha hg' ι)).trans ?_
      rw [integral_const_mul, integral_finsetSum _ fun k _ => integrable_finsetSum _
        fun l' _ => integrableOn_cyl_of_continuous (hcons k l') _ _]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
      rw [integral_finsetSum _ fun l' _ => integrableOn_cyl_of_continuous (hcons k l') _ _]
      exact Finset.sum_le_sum fun l' _ => integral_abs_le_sqrt hS hR (hcd _) (hNf0 (l + 2))
        (hNf (l + 2) a ha g hg _)
    have : c l * Real.sqrt J = Real.sqrt (V * Nf l) * Real.sqrt J +
        κ⁻¹ * ∑ _k : Fin d, ∑ _l' : Fin d, Real.sqrt (V * Nf (l + 2)) * Real.sqrt J := by
      simp only [hc, Finset.sum_mul, add_mul, mul_assoc]
    rw [this]
    exact add_le_add h1 h2
  have hgz : |g z| ≤ K * Real.sqrt J := by
    refine (hemb g hg.1 z hz).trans ?_
    simp only [K, mul_assoc, Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ =>
      Finset.sum_le_sum fun ι _ => hterm l ι) hNe
  calc g z ^ 2 = |g z| ^ 2 := (sq_abs _).symm
    _ ≤ (K * Real.sqrt J) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hgz 2
    _ = K ^ 2 * J := by rw [mul_pow, Real.sq_sqrt hJ]

/-- **Interior sup bounds of all `x`-derivatives**, `Q_1` inside `Q_2`. -/
theorem cal_sup_dxs {κ : ℝ} (hκ : 0 < κ) (m : ℕ) :
    ∃ N, 0 ≤ N ∧ ∀ a : ℝ → Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ a →
      ∀ g : ℝ × (Fin d → ℝ) → ℝ, IsCal a 4 2 g → ∀ β : Fin m → Fin d, ∀ z ∈ cyl d 1 1,
        dxs β g z ^ 2 ≤ N * ∫ z in cyl d 4 2, g z ^ 2 := by
  obtain ⟨N1, hN1, h1⟩ := cal_sup_sq (d := d) hκ
  obtain ⟨N2, hN2, h2⟩ := higher_interior (d := d) hκ m (T := 2) (S := 4) (r := 3 / 2) (R := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨N1 * N2, by positivity, fun a ha g hg β z hz => ?_⟩
  have hgβ := (hg.dxs β).mono (show (2 : ℝ) ≤ 4 by norm_num) (show (3 : ℝ) / 2 ≤ 2 by norm_num)
  calc dxs β g z ^ 2 ≤ N1 * ∫ z in cyl d 2 (3 / 2), dxs β g z ^ 2 := h1 a ha _ hgβ z hz
    _ ≤ N1 * (N2 * ∫ z in cyl d 4 2, g z ^ 2) := by gcongr; exact h2 a ha g hg β
    _ = N1 * N2 * ∫ z in cyl d 4 2, g z ^ 2 := by ring

end ReactionDiffusionLib.Krylov

end
