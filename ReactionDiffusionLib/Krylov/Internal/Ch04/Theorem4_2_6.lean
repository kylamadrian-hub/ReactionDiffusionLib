/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch04.Oscillation

/-!
# Krylov, Theorem 4.2.6 (p. 103)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Chapter 4, §2, p. 103:

"**6. Theorem.** Let `ν ≥ 2` and `r ∈ (0, ∞)` be some constants and let `u ∈ C^∞_loc(ℝ^{d+1})`
be such that `f := Lu + u_t` vanishes in `Q_{νr}`. Then there is a constant `N = N(d, κ)` such
that
`⨍_{Q_r} |u_xx(t, x) − (u_xx)_{Q_r}|² dxdt ≤ N ν^{-2} ⨍_{Q_{νr}} |u_xx|² dxdt`. (10)"

Here `(u_xx)_{Q_r}` is the matrix of the averages `⨍_{Q_r} u_{x^i x^j}` (p. 93), `|·|` is
`hessNorm`, and "vanishes in `Q_{νr}`" means almost everywhere (Preface, p. xv).

Proof as in Krylov: by scaling (`scaleCLM`) it suffices to take `r = 1`; the left-hand side is
bounded by the oscillation of `u_xx` on `Q_1` (`norm_sub_setAverage_le`), hence by
`max_{Q_1}(|u_xxx| + |u_txx|)` (`norm_sub_le_of_deriv_le`), and these are bounded through
`w(t, x) = u(tν²/4, xν/2)` and Lemma 4.2.5 (`lemma_4_2_5_loc`, `m = 1, 2`).
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Set Filter Topology
open scoped ContDiff

variable {d : ℕ}

theorem cylQ_mono {r R : ℝ} (hr : 0 ≤ r) (h : r ≤ R) : cylQ d r ⊆ cylQ d R :=
  cyl_mono (pow_le_pow_left₀ hr h 2) h

theorem scaleCLM_scaleCLM_inv {c : ℝ} (hc : c ≠ 0) (z : ℝ × (Fin d → ℝ)) :
    scaleCLM c (scaleCLM c⁻¹ z) = z := by
  simp only [scaleCLM_apply, smul_smul, mul_inv_cancel₀ hc, one_smul, inv_pow, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero 2 hc), one_mul]

theorem hessNorm_sq_smul {X : Type*} (r : ℝ) (v : Fin d → Fin d → X → ℂ) (z : X) :
    hessNorm (fun i j z => r • v i j z) z ^ 2 = r ^ 2 * hessNorm v z ^ 2 := by
  rw [hessNorm_sq, hessNorm_sq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

theorem setAverage_const_smul' {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] (s : Set (ℝ × (Fin d → ℝ))) (c : ℝ) (f : ℝ × (Fin d → ℝ) → G) :
    ⨍ z in s, c • f z = c • ⨍ z in s, f z := by
  rw [setAverage_eq, setAverage_eq, integral_smul, smul_comm]

theorem continuous_hessNorm {v : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hv : ∀ i j, Continuous (v i j)) : Continuous (hessNorm v) :=
  Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => continuous_finsetSum _
    fun j _ => (hv i j).norm.pow 2)

theorem continuous_dXXc {u : ℝ × (Fin d → ℝ) → ℂ} (hu : ContDiff ℝ ∞ u) (i j : Fin d) :
    Continuous (dXXcF u i j) := (contDiff_dd (contDiff_dd hu _) _).continuous

/-- The average of `|w_xx|²` over `Q_2` for `w = u ∘ S_c`, `c = ν / 2`. -/
theorem setAverage_hess_scale {u : ℝ × (Fin d → ℝ) → ℂ} (hu : ContDiff ℝ ∞ u) {c ρ : ℝ}
    (hc : 0 < c) :
    ⨍ z in cylQ d (ρ / c), hessNorm (dXXcF fun z => u (scaleCLM c z)) z ^ 2 =
      c ^ 4 * ⨍ y in cylQ d ρ, hessNorm (dXXcF u) y ^ 2 := by
  have h1 : ∀ z, hessNorm (dXXcF fun z => u (scaleCLM c z)) z ^ 2 =
      c ^ 4 * hessNorm (dXXcF u) (scaleCLM c z) ^ 2 := by
    intro z
    have : dXXcF (fun z => u (scaleCLM c z)) =
        fun i j z => (c ^ 2) • dXXcF u i j (scaleCLM c z) := by
      funext i j z; exact dXXc_comp_scale hu c i j z
    rw [this, hessNorm_sq_smul]
    change (c ^ 2) ^ 2 * hessNorm (dXXcF u) (scaleCLM c z) ^ 2 = _
    ring
  simp_rw [h1]
  set H : ℝ × (Fin d → ℝ) → ℝ := fun y => hessNorm (dXXcF u) y ^ 2
  have hH : Continuous H := (continuous_hessNorm (continuous_dXXc hu)).pow 2
  calc ⨍ z in cylQ d (ρ / c), c ^ 4 * H (scaleCLM c z)
      = ⨍ z in cylQ d (ρ / c), c ^ 4 • H (scaleCLM c z) := rfl
    _ = c ^ 4 • ⨍ z in cylQ d (ρ / c), H (scaleCLM c z) := setAverage_const_smul' _ _ _
    _ = c ^ 4 • ⨍ y in cylQ d ρ, H y := by rw [setAverage_comp_scale hc hH]
    _ = _ := rfl

/-- **The bounds of `u_xxx` and `u_txx` on `Q_1`** (Krylov, proof of Theorem 4.2.6, (11)). -/
theorem uxx_deriv_bounds {κ : ℝ} (hκ : 0 < κ) :
    ∃ N, 0 ≤ N ∧ ∀ a : ℝ → Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ a → ∀ ν : ℝ, 2 ≤ ν →
      ∀ u : ℝ × (Fin d → ℝ) → ℂ, ContDiff ℝ ∞ u →
        (∀ᵐ z ∂(volume.restrict (cylQ d ν)), modelOp a (dXXcF u) z + dTcF u z = 0) →
        ∀ z ∈ cylQ d 1, ∀ i j,
          (∀ k, ‖dd (dirX k) (dXXcF u i j) z‖ ^ 2 ≤
            N * ν⁻¹ ^ 2 * ⨍ y in cylQ d ν, hessNorm (dXXcF u) y ^ 2) ∧
          ‖dd dirT (dXXcF u i j) z‖ ^ 2 ≤
            N * ν⁻¹ ^ 2 * ⨍ y in cylQ d ν, hessNorm (dXXcF u) y ^ 2 := by
  obtain ⟨N1, hN1, h1⟩ := lemma_4_2_5_loc (d := d) 1 hκ
  obtain ⟨N2, hN2, h2⟩ := lemma_4_2_5_loc (d := d) 2 hκ
  set V2 := volume.real (cylQ d 2)
  have hV2 : 0 < V2 := volume_cyl_pos (d := d) (by norm_num) (by norm_num)
  refine ⟨4 * (N1 + N2) * V2, by positivity, fun a ha ν hν u hu h z hz i j => ?_⟩
  set c := ν / 2
  have hc0 : 0 < c := by simp only [c]; linarith
  have hc1 : 1 ≤ c := by simp only [c]; linarith
  have hν0 : 0 < ν := by linarith
  set w : ℝ × (Fin d → ℝ) → ℂ := fun z => u (scaleCLM c z)
  have hw : ContDiff ℝ ∞ w := hu.comp (scaleCLM c).contDiff
  have ha' := isCh4Coeff_scale hc0.ne' ha
  have hνc : ν / c = 2 := by simp only [c]; field_simp
  have heq := eq_scale hc0 hu h
  rw [hνc] at heq
  set zw := scaleCLM c⁻¹ z
  have hzS : scaleCLM c zw = z := scaleCLM_scaleCLM_inv hc0.ne' z
  have hzw : zw ∈ cylQ d 1 := by
    have : zw ∈ cylQ d (1 / c) := (mem_cylQ_scale hc0 zw).1 (hzS ▸ hz)
    exact cylQ_mono (by positivity) (by rw [div_le_one hc0]; exact hc1) this
  set A := ⨍ y in cylQ d ν, hessNorm (dXXcF u) y ^ 2
  have hA : 0 ≤ A := by
    change 0 ≤ ⨍ y in cylQ d ν, hessNorm (dXXcF u) y ^ 2
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 measureReal_nonneg) (integral_nonneg fun _ => sq_nonneg _)
  have hint : ∫ y in cylQ d 2, hessNorm (dXXcF w) y ^ 2 = V2 * (c ^ 4 * A) := by
    rw [← hνc, ← setAverage_hess_scale (ρ := ν) hu hc0, hνc, setAverage_eq, smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hV2.ne', one_mul]
  have B1 := h1 _ ha' w hw heq zw hzw
  have B2 := h2 _ ha' w hw heq zw hzw
  rw [hint] at B1 B2
  have hdiff := fun {f : ℝ × (Fin d → ℝ) → ℂ} (hf : ContDiff ℝ ∞ f) => differentiable_of_smooth hf
  have hdXXw : dXXcF w i j = fun z => (c ^ 2) • dXXcF u i j (scaleCLM c z) := by
    funext z; exact dXXc_comp_scale hu c i j z
  have hcomp : Differentiable ℝ fun z => dXXcF u i j (scaleCLM c z) :=
    (hdiff (contDiff_dd (contDiff_dd hu _) _)).comp (scaleCLM c).differentiable
  have hc' : c⁻¹ ^ 2 = 4 * ν⁻¹ ^ 2 := by simp only [c]; field_simp; norm_num
  constructor
  · intro k
    have hterm : ‖dd (dirX k) (dXXcF w i j) zw‖ ^ 2 ≤ normSqDmUxxF 1 w zw := by
      have e : dd (dirX k) (dXXcF w i j) zw = dxs ![k] (dXXcF w i j) zw := rfl
      rw [e]
      refine (Finset.single_le_sum (f := fun j' => ‖dxs ![k] (dXXcF w i j') zw‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans ?_
      refine (Finset.single_le_sum (f := fun i' => ∑ j', ‖dxs ![k] (dXXcF w i' j') zw‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans ?_
      exact Finset.single_le_sum (f := fun β : Fin 1 → Fin d =>
        ∑ i', ∑ j', ‖dxs β (dXXcF w i' j') zw‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.mem_univ _)
    have hval : dd (dirX k) (dXXcF w i j) zw = (c ^ 2 * c) • dd (dirX k) (dXXcF u i j) z := by
      rw [hdXXw, dd_const_smul_fun hcomp]
      change c ^ 2 • dd (dirX k) (fun z => dXXcF u i j (scaleCLM c z)) zw = _
      rw [dd_dirX_comp_scale (f := dXXcF u i j) (hdiff (contDiff_dd (contDiff_dd hu _) _))]
      change c ^ 2 • (c • dd (dirX k) (dXXcF u i j) (scaleCLM c zw)) = _
      rw [hzS, smul_smul]
    rw [hval, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at hterm
    have hU : 0 ≤ normSqDmUtF 1 w zw := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have key : (c ^ 2 * c) ^ 2 * ‖dd (dirX k) (dXXcF u i j) z‖ ^ 2 ≤ N1 * (V2 * (c ^ 4 * A)) := by
      linarith
    have hc6 : 0 < (c ^ 2 * c) ^ 2 := by positivity
    rw [← le_div_iff₀' hc6] at key
    refine key.trans ?_
    have : N1 * (V2 * (c ^ 4 * A)) / (c ^ 2 * c) ^ 2 = c⁻¹ ^ 2 * (N1 * V2 * A) := by
      field_simp
    rw [this, hc']
    calc 4 * ν⁻¹ ^ 2 * (N1 * V2 * A) ≤ 4 * ν⁻¹ ^ 2 * ((N1 + N2) * V2 * A) := by
          gcongr; linarith
      _ = _ := by ring
  · have hterm : ‖dd dirT (dXXcF w i j) zw‖ ^ 2 ≤ normSqDmUtF 2 w zw := by
      have e : dd dirT (dXXcF w i j) zw = dxs ![j, i] (dTcF w) zw := by
        change dd dirT (dd (dirX j) (dd (dirX i) w)) zw = dd (dirX j) (dd (dirX i) (dd dirT w)) zw
        rw [dd_comm (contDiff_dd hw _), dd_comm hw dirT (dirX i)]
      rw [e]
      exact Finset.single_le_sum (f := fun β : Fin 2 → Fin d => ‖dxs β (dTcF w) zw‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
    have hval : dd dirT (dXXcF w i j) zw = (c ^ 2 * c ^ 2) • dd dirT (dXXcF u i j) z := by
      rw [hdXXw, dd_const_smul_fun hcomp]
      change c ^ 2 • dd dirT (fun z => dXXcF u i j (scaleCLM c z)) zw = _
      rw [dd_dirT_comp_scale (f := dXXcF u i j) (hdiff (contDiff_dd (contDiff_dd hu _) _))]
      change c ^ 2 • (c ^ 2 • dd dirT (dXXcF u i j) (scaleCLM c zw)) = _
      rw [hzS, smul_smul]
    rw [hval, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at hterm
    have hU : 0 ≤ normSqDmUxxF 2 w zw :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        sq_nonneg _
    have key : (c ^ 2 * c ^ 2) ^ 2 * ‖dd dirT (dXXcF u i j) z‖ ^ 2 ≤
        N2 * (V2 * (c ^ 4 * A)) := by linarith
    have hc8 : 0 < (c ^ 2 * c ^ 2) ^ 2 := by positivity
    rw [← le_div_iff₀' hc8] at key
    refine key.trans ?_
    have hc4 : c⁻¹ ^ 4 ≤ c⁻¹ ^ 2 :=
      pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hc1) (by norm_num)
    have : N2 * (V2 * (c ^ 4 * A)) / (c ^ 2 * c ^ 2) ^ 2 = c⁻¹ ^ 4 * (N2 * V2 * A) := by
      field_simp
    rw [this]
    calc c⁻¹ ^ 4 * (N2 * V2 * A) ≤ c⁻¹ ^ 2 * (N2 * V2 * A) := by gcongr
      _ = 4 * ν⁻¹ ^ 2 * N2 * V2 * A := by rw [hc']; ring
      _ ≤ 4 * ν⁻¹ ^ 2 * (N1 + N2) * V2 * A := by gcongr; linarith
      _ = _ := by ring


/-- **Theorem 4.2.6 for `r = 1`.** -/
theorem thm_4_2_6_one {κ : ℝ} (hκ : 0 < κ) :
    ∃ N, 0 ≤ N ∧ ∀ a : ℝ → Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ a → ∀ ν : ℝ, 2 ≤ ν →
      ∀ u : ℝ × (Fin d → ℝ) → ℂ, ContDiff ℝ ∞ u →
        (∀ᵐ z ∂(volume.restrict (cylQ d ν)), modelOp a (dXXcF u) z + dTcF u z = 0) →
        ⨍ z in cylQ d 1,
            hessNorm (fun i j z => dXXcF u i j z - ⨍ w in cylQ d 1, dXXcF u i j w) z ^ 2
          ≤ N * ν⁻¹ ^ 2 * ⨍ y in cylQ d ν, hessNorm (dXXcF u) y ^ 2 := by
  obtain ⟨N0, hN0, hb⟩ := uxx_deriv_bounds (d := d) hκ
  refine ⟨(d : ℝ) ^ 2 * (2 * d + 1) ^ 2 * N0, by positivity,
    fun a ha ν hν u hu h => ?_⟩
  set A := ⨍ y in cylQ d ν, hessNorm (dXXcF u) y ^ 2
  have hA : 0 ≤ A := by
    change 0 ≤ ⨍ y in cylQ d ν, hessNorm (dXXcF u) y ^ 2
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 measureReal_nonneg) (integral_nonneg fun _ => sq_nonneg _)
  set M := Real.sqrt (N0 * ν⁻¹ ^ 2 * A)
  have hM2 : M ^ 2 = N0 * ν⁻¹ ^ 2 * A := Real.sq_sqrt (by positivity)
  have hosc : ∀ i j, ∀ z ∈ cylQ d 1,
      ‖dXXcF u i j z - ⨍ w in cylQ d 1, dXXcF u i j w‖ ≤ (2 * d + 1) * M := by
    intro i j
    refine norm_sub_setAverage_le (continuous_dXXc hu i j) ?_
    refine norm_sub_le_of_deriv_le (differentiable_of_smooth (contDiff_dd (contDiff_dd hu _) _))
      (fun z hz k => ?_) (fun z hz => ?_)
    · exact Real.le_sqrt_of_sq_le ((hb a ha ν hν u hu h z hz i j).1 k)
    · exact Real.le_sqrt_of_sq_le (hb a ha ν hν u hu h z hz i j).2
  have hcont : Continuous fun z => hessNorm (fun i j z => dXXcF u i j z -
      ⨍ w in cylQ d 1, dXXcF u i j w) z ^ 2 :=
    (continuous_hessNorm fun i j => (continuous_dXXc hu i j).sub continuous_const).pow 2
  refine setAverage_le_of_le one_pos hcont fun z hz => ?_
  rw [hessNorm_sq]
  calc ∑ i, ∑ j, ‖dXXcF u i j z - ⨍ w in cylQ d 1, dXXcF u i j w‖ ^ 2
      ≤ ∑ _i : Fin d, ∑ _j : Fin d, ((2 * d + 1) * M) ^ 2 := by
        gcongr with i _ j _
        exact hosc i j z hz
    _ = (d : ℝ) ^ 2 * (2 * d + 1) ^ 2 * N0 * ν⁻¹ ^ 2 * A := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
          hM2]
        ring

/-- **Krylov, Theorem 4.2.6 (p. 103).** Let `κ ∈ (0, 1)`. There is `N = N(d, κ)` such that for
every Chapter 4 coefficient `a`, all `ν ≥ 2`, `r > 0` and every `u ∈ C^∞_loc(ℝ^{d+1})` with
`Lu + u_t = 0` (a.e.) in `Q_{νr}`,
`⨍_{Q_r} |u_xx − (u_xx)_{Q_r}|² ≤ N ν^{-2} ⨍_{Q_{νr}} |u_xx|²`. -/
theorem krylov_thm_4_2_6_cylQ (d : ℕ) {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) :
    ∃ N : ℝ, ∀ a : ℝ → Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ a → ∀ ν r : ℝ, 2 ≤ ν → 0 < r →
      ∀ u : ℝ × (Fin d → ℝ) → ℂ, ContDiff ℝ ∞ u →
        (∀ᵐ z ∂(volume.restrict (cylQ d (ν * r))), modelOp a (dXXcF u) z + dTcF u z = 0) →
        ⨍ z in cylQ d r,
            hessNorm (fun i j z => dXXcF u i j z - ⨍ w in cylQ d r, dXXcF u i j w) z ^ 2
          ≤ N * ν ^ (-2 : ℤ) * ⨍ z in cylQ d (ν * r), hessNorm (dXXcF u) z ^ 2 := by
  obtain ⟨N, -, h1⟩ := thm_4_2_6_one (d := d) hκ.1
  refine ⟨N, fun a ha ν r hν hr u hu h => ?_⟩
  have hν0 : 0 < ν := by linarith
  set ur : ℝ × (Fin d → ℝ) → ℂ := fun z => u (scaleCLM r z)
  have hur : ContDiff ℝ ∞ ur := hu.comp (scaleCLM r).contDiff
  have hνr : ν * r / r = ν := by field_simp
  have heq := eq_scale (ρ := ν * r) hr hu h
  rw [hνr] at heq
  have key := h1 _ (isCh4Coeff_scale hr.ne' ha) ν hν ur hur heq
  set B : Fin d → Fin d → ℂ := fun i j => ⨍ w in cylQ d r, dXXcF u i j w
  have hdx : ∀ i j w, dXXcF ur i j w = (r ^ 2) • dXXcF u i j (scaleCLM r w) :=
    fun i j w => dXXc_comp_scale hu r i j w
  have havg : ∀ i j, ⨍ w in cylQ d 1, dXXcF ur i j w = (r ^ 2) • B i j := by
    intro i j
    simp_rw [hdx]
    rw [setAverage_const_smul']
    congr 1
    have := setAverage_comp_scale (ρ := r) hr (continuous_dXXc hu i j)
    rwa [div_self hr.ne'] at this
  set K : ℝ × (Fin d → ℝ) → ℝ := fun y => hessNorm (fun i j y => dXXcF u i j y - B i j) y ^ 2
  have hK : Continuous K :=
    (continuous_hessNorm fun i j => (continuous_dXXc hu i j).sub continuous_const).pow 2
  have hL : ⨍ z in cylQ d 1, hessNorm (fun i j z => dXXcF ur i j z -
      ⨍ w in cylQ d 1, dXXcF ur i j w) z ^ 2 = r ^ 4 * ⨍ y in cylQ d r, K y := by
    have hpt : ∀ z, hessNorm (fun i j z => dXXcF ur i j z - ⨍ w in cylQ d 1, dXXcF ur i j w) z ^ 2
        = r ^ 4 • K (scaleCLM r z) := by
      intro z
      have : (fun i j z => dXXcF ur i j z - ⨍ w in cylQ d 1, dXXcF ur i j w) =
          fun i j z => (r ^ 2) • (dXXcF u i j (scaleCLM r z) - B i j) := by
        funext i j z; rw [hdx, havg, smul_sub]
      rw [this, hessNorm_sq_smul, smul_eq_mul]
      change (r ^ 2) ^ 2 * K (scaleCLM r z) = _
      ring
    simp_rw [hpt]
    rw [setAverage_const_smul', smul_eq_mul]
    congr 1
    have := setAverage_comp_scale (ρ := r) hr hK
    rwa [div_self hr.ne'] at this
  have hR : ⨍ y in cylQ d ν, hessNorm (dXXcF ur) y ^ 2 =
      r ^ 4 * ⨍ y in cylQ d (ν * r), hessNorm (dXXcF u) y ^ 2 := by
    have := setAverage_hess_scale hu hr (ρ := ν * r)
    rwa [hνr] at this
  have hLu : ⨍ z in cylQ d r, hessNorm (fun i j z => dXXcF u i j z -
      ⨍ w in cylQ d r, dXXcF u i j w) z ^ 2 = ⨍ y in cylQ d r, K y := rfl
  rw [hL, hR] at key
  rw [hLu, zpow_neg, zpow_ofNat, ← inv_pow]
  have hr4 : 0 < r ^ 4 := by positivity
  nlinarith [key]

end ReactionDiffusionLib.Krylov

end
