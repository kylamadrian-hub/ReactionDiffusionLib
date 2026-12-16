/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.ConvComplex

/-!
# Full `W^{1,2}_p` density on the half-cylinder

Density step of the boundary-straightening argument. For a `C^{1,2}`-witness `v` on `Q = {x_k > 0}`
(`IsC12BarWitness`) with compact support, the Hestenes–Lions reflection `ṽ = hext k (−3) 4 V` (`V`
the continuous extension of `v` to `Q̄`) matches the value and `D_k` across `{x_k = 0}`; its first
derivatives are reflections with coefficients summing to `1` (continuous, Lipschitz along the axes),
its second derivatives are reflections of `D²v` (bounded, measurable). Mollifying `ṽ`
(`cconv`) gives `C^∞` functions with compact support approximating `v, v_t, D v, D² v` in
`L_p(Q)` (`exists_smooth_approx_W2`), and hence (`IsW12pSobolev.exists_smooth_w12`) every
`u ∈ W^{1,2}_p(Q)` is the limit in the `W^{1,2}_p(Q)` norm of `C_c^∞(ℝ^{d+1})` functions with
their classical derivatives (`D_t ψ = Dψ(z)(1, 0)`, `D_i ψ = Dψ(z)(0, e_i)`, `D_j D_i ψ`).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening

open MeasureTheory Filter Topology Set Function ContinuousLinearMap Metric
  ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal Convolution

variable {d : ℕ}

/-- A derivative of a function vanishing near the point is zero. -/
theorem hasDerivAt_eq_zero_of_eventually {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x)
    (h0 : f =ᶠ[𝓝 x] fun _ => 0) : f' = 0 :=
  hf.unique ((hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq h0)

/-- Time-line derivative in `h`-form. -/
theorem hasDerivAt_time_line {g : ℝ × (Fin d → ℝ) → ℂ} {g' : ℂ} {z : ℝ × (Fin d → ℝ)}
    (h : HasDerivAt (fun s : ℝ => g (s, z.2)) g' z.1) :
    HasDerivAt (fun h : ℝ => g (z + h • dirT)) g' 0 := by
  have h1 : HasDerivAt (fun h : ℝ => z.1 + h) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add z.1
  have h2 : HasDerivAt (fun s : ℝ => g (s, z.2)) g' (z.1 + 0) := by simpa using h
  have h3 := h2.scomp 0 h1
  simp only [one_smul] at h3
  convert h3 using 1
  funext h
  congr 1
  exact Prod.ext (by simp [dirT]) (by simp [dirT])

/-- Witness data on `Q` give derivatives of the extension in `h`-form. -/
theorem hasDerivAt_ext_of_eqOn {k : Fin d} {g G : ℝ × (Fin d → ℝ) → ℂ} {g' : ℂ}
    {w z : ℝ × (Fin d → ℝ)} (hGg : EqOn G g (halfCyl k)) (hz : z ∈ halfCyl k)
    (h : HasDerivAt (fun h : ℝ => g (z + h • w)) g' 0) :
    HasDerivAt (fun h : ℝ => G (z + h • w)) g' 0 := by
  have hc : Continuous fun h : ℝ => z + h • w := by fun_prop
  refine h.congr_of_eventuallyEq ?_
  have := (hc.tendsto 0).eventually ((isOpen_halfCyl k).mem_nhds
    (show z + (0 : ℝ) • w ∈ halfCyl k by rw [zero_smul, add_zero]; exact hz))
  filter_upwards [this] with h hh using hGg hh

/-- Coefficients of the reflected first derivatives. -/
noncomputable def cfA (k i : Fin d) : ℂ := if i = k then -(-3) else -3

noncomputable def cfB (k i : Fin d) : ℂ := if i = k then -4 / 2 else 4

/-- Coefficients of the reflected second derivatives. -/
noncomputable def cffA (k i j : Fin d) : ℂ := if j = k then -cfA k i else cfA k i

noncomputable def cffB (k i j : Fin d) : ℂ := if j = k then -cfB k i / 2 else cfB k i

theorem cfA_add_cfB (k i : Fin d) : cfA k i + cfB k i = 1 := by
  unfold cfA cfB; split_ifs <;> norm_num

/-- **Smooth approximation of a compactly supported `C^{1,2}`-witness on `Q`.** -/
theorem exists_smooth_approx_W2 {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {k : Fin d}
    {v vt : ℝ × (Fin d → ℝ) → ℂ} {vx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} (hv : IsC12BarWitness (halfCyl k) v vt vx vxx)
    {R : ℝ} (hR : ∀ z, R < |z.1| + ‖z.2‖ → v z = 0) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ ψ : ℝ × (Fin d → ℝ) → ℂ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧
      eLpNorm (ψ - v) p (volume.restrict (halfCyl k)) ≤ δ ∧
      eLpNorm ((fun z => fderiv ℝ ψ z dirT) - vt) p (volume.restrict (halfCyl k)) ≤ δ ∧
      (∀ i, eLpNorm ((fun z => fderiv ℝ ψ z (dirX i)) - vx i) p
        (volume.restrict (halfCyl k)) ≤ δ) ∧
      ∀ i j, eLpNorm ((fun z => fderiv ℝ (fun z => fderiv ℝ ψ z (dirX i)) z (dirX j)) -
        vxx i j) p (volume.restrict (halfCyl k)) ≤ δ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  obtain ⟨h1, h2, h3, ⟨⟨C0, hC0⟩, -, V, hVc, hVv⟩, ⟨⟨Ct, hCt⟩, -, VT, hVTc, hVTv⟩, h6, h7⟩ := hv
  choose hCx _ VX hVXc hVXv using h6
  choose Cx hCx using hCx
  choose hCxx _ VXX hVXXc hVXXv using h7
  choose Cxx hCxx using hCxx
  set Q := halfCyl k with hQdef
  have hQo : IsOpen Q := isOpen_halfCyl k
  -- bounds
  set Bt : ℝ := max Ct 0
  set Bx : ℝ := ∑ i, max (Cx i) 0
  set Bxx : ℝ := ∑ i, ∑ l, max (Cxx i l) 0
  have hBt0 : 0 ≤ Bt := le_max_right _ _
  have hBx0 : 0 ≤ Bx := Finset.sum_nonneg fun i _ => le_max_right _ _
  have hBxx0 : 0 ≤ Bxx := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => le_max_right _ _
  have hBt : ∀ z ∈ Q, ‖vt z‖ ≤ Bt := fun z hz => (hCt z hz).trans (le_max_left _ _)
  have hBx : ∀ i, ∀ z ∈ Q, ‖vx i z‖ ≤ Bx := fun i z hz => (hCx i z hz).trans
    ((le_max_left _ _).trans (Finset.single_le_sum (f := fun i => max (Cx i) 0)
      (fun i _ => le_max_right _ _) (Finset.mem_univ i)))
  have hBxx : ∀ i l, ∀ z ∈ Q, ‖vxx i l z‖ ≤ Bxx := fun i l z hz => (hCxx i l z hz).trans
    ((le_max_left _ _).trans ((Finset.single_le_sum (f := fun l => max (Cxx i l) 0)
      (fun l _ => le_max_right _ _) (Finset.mem_univ l)).trans
      (Finset.single_le_sum (f := fun i => ∑ l, max (Cxx i l) 0)
        (fun i _ => Finset.sum_nonneg fun l _ => le_max_right _ _) (Finset.mem_univ i))))
  -- derivatives in `h`-form
  have dT : ∀ z ∈ Q, HasDerivAt (fun h : ℝ => v (z + h • dirT)) (vt z) 0 :=
    fun z hz => hasDerivAt_time_line (h1 z hz)
  have dTV : ∀ z ∈ Q, HasDerivAt (fun h : ℝ => V (z + h • dirT)) (VT z) 0 := fun z hz => by
    rw [hVTv hz]; exact hasDerivAt_ext_of_eqOn hVv hz (dT z hz)
  have dXV : ∀ i, ∀ z ∈ Q, HasDerivAt (fun h : ℝ => V (z + h • dirX i)) (VX i z) 0 :=
    fun i z hz => by
      rw [hVXv i hz]; exact hasDerivAt_ext_of_eqOn hVv hz (hasDerivAt_line_of_coord i (h2 i z hz))
  have dXXV : ∀ i l, ∀ z ∈ Q, HasDerivAt (fun h : ℝ => VX i (z + h • dirX l)) (VXX i l z) 0 :=
    fun i l z hz => by
      rw [hVXXv i l hz]
      exact hasDerivAt_ext_of_eqOn (hVXv i) hz (hasDerivAt_line_of_coord l (h3 i l z hz))
  -- Lipschitz bounds on `Q̄`
  have LV : ∀ i z₀ (a b : ℝ), 0 ≤ (z₀ + a • dirX i).2 k → 0 ≤ (z₀ + b • dirX i).2 k →
      ‖V (z₀ + a • dirX i) - V (z₀ + b • dirX i)‖ ≤ Bx * |a - b| :=
    fun i z₀ a b ha hb => lip_closure hVc hVv h2 hBx z₀ i ha hb
  have LVX : ∀ i l z₀ (a b : ℝ), 0 ≤ (z₀ + a • dirX l).2 k → 0 ≤ (z₀ + b • dirX l).2 k →
      ‖VX i (z₀ + a • dirX l) - VX i (z₀ + b • dirX l)‖ ≤ Bxx * |a - b| :=
    fun i l z₀ a b ha hb => lip_closure (hVXc i) (hVXv i) (h3 i) (hBxx i) z₀ l ha hb
  have LVt : ∀ z₀ (a b : ℝ), 0 ≤ z₀.2 k → ‖V (z₀ + a • dirT) - V (z₀ + b • dirT)‖ ≤
      Bt * |a - b| := fun z₀ a b hz₀ => lip_closure_flat (dirT_snd k) hVc hVv dT hBt z₀ hz₀ a b
  have flat : ∀ {i : Fin d}, i ≠ k → ∀ (z₀ : ℝ × (Fin d → ℝ)) (s : ℝ),
      (z₀ + s • dirX i).2 k = z₀.2 k := fun {i} hik z₀ s => by
    rw [add_smul_dirX_snd]; simp [Ne.symm hik]
  -- the reflected functions
  set e0 := hext k (-3) 4 V
  set et := hext k (-3) 4 VT
  set ex : Fin d → ℝ × (Fin d → ℝ) → ℂ := fun i => hext k (cfA k i) (cfB k i) (VX i)
  set exx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ :=
    fun i l => hext k (cffA k i l) (cffB k i l) (VXX i l)
  have he0c : Continuous e0 := continuous_hext (by norm_num) hVc
  have hexc : ∀ i, Continuous (ex i) := fun i => continuous_hext (cfA_add_cfB k i) (hVXc i)
  have hm0 : Measurable e0 := measurable_hext _ _ hVc
  have hmt : Measurable et := measurable_hext _ _ hVTc
  have hmx : ∀ i, Measurable (ex i) := fun i => measurable_hext _ _ (hVXc i)
  have hmxx : ∀ i l, Measurable (exx i l) := fun i l => measurable_hext _ _ (hVXXc i l)
  have hae : ∀ᵐ z ∂(volume : Measure (ℝ × (Fin d → ℝ))), z.2 k ≠ 0 := by
    have := HalfSpaceNeumann.volume_coord_eq_zero k
    rw [ae_iff]
    simpa using this
  have De0t : ∀ᵐ z ∂(volume : Measure (ℝ × (Fin d → ℝ))),
      HasDerivAt (fun h : ℝ => e0 (z + h • dirT)) (et z) 0 := by
    filter_upwards [hae] with z hz
    exact hasDerivAt_hext_flat (dirT_snd k) dTV hz
  have De0x : ∀ i, ∀ᵐ z ∂(volume : Measure (ℝ × (Fin d → ℝ))),
      HasDerivAt (fun h : ℝ => e0 (z + h • dirX i)) (ex i z) 0 := by
    intro i
    filter_upwards [hae] with z hz
    by_cases hik : i = k
    · subst hik
      have := hasDerivAt_hext_normal (a := -3) (b := 4) (dXV i) hz
      simpa only [ex, cfA, cfB, ↓reduceIte] using this
    · have := hasDerivAt_hext_flat (a := -3) (b := 4) (dirX_snd_of_ne hik) (dXV i) hz
      simpa only [ex, cfA, cfB, hik, ↓reduceIte] using this
  have Dexx : ∀ i l, ∀ᵐ z ∂(volume : Measure (ℝ × (Fin d → ℝ))),
      HasDerivAt (fun h : ℝ => ex i (z + h • dirX l)) (exx i l z) 0 := by
    intro i l
    filter_upwards [hae] with z hz
    by_cases hlk : l = k
    · subst hlk
      have := hasDerivAt_hext_normal (a := cfA l i) (b := cfB l i) (dXXV i l) hz
      simpa only [exx, cffA, cffB, ↓reduceIte] using this
    · have := hasDerivAt_hext_flat (a := cfA k i) (b := cfB k i) (dirX_snd_of_ne hlk)
        (dXXV i l) hz
      simpa only [exx, cffA, cffB, hlk, ↓reduceIte] using this
  -- Lipschitz bounds of the reflections
  have Le0t : ∀ z (h h' : ℝ), ‖e0 (z + h • dirT) - e0 (z + h' • dirT)‖ ≤
      (1 + ‖(-3 : ℂ)‖ + ‖(4 : ℂ)‖) * Bt * |h - h'| := lip_hext_flat hBt0 (dirT_snd k) LVt
  have Le0x : ∀ i z (h h' : ℝ), ‖e0 (z + h • dirX i) - e0 (z + h' • dirX i)‖ ≤
      (1 + ‖(-3 : ℂ)‖ + ‖(4 : ℂ)‖) * Bx * |h - h'| := by
    intro i
    by_cases hik : i = k
    · subst hik
      exact lip_hext_normal (by norm_num) hBx0 (LV i)
    · exact lip_hext_flat hBx0 (dirX_snd_of_ne hik) fun z₀ s s' hz₀ =>
        LV i z₀ s s' (by rw [flat hik]; exact hz₀) (by rw [flat hik]; exact hz₀)
  have Lexx : ∀ i l z (h h' : ℝ), ‖ex i (z + h • dirX l) - ex i (z + h' • dirX l)‖ ≤
      (1 + ‖cfA k i‖ + ‖cfB k i‖) * Bxx * |h - h'| := by
    intro i l
    by_cases hlk : l = k
    · subst hlk
      exact lip_hext_normal (cfA_add_cfB l i) hBxx0 (LVX i l)
    · exact lip_hext_flat hBxx0 (dirX_snd_of_ne hlk) fun z₀ s s' hz₀ =>
        LVX i l z₀ s s' (by rw [flat hlk]; exact hz₀) (by rw [flat hlk]; exact hz₀)
  -- vanishing far away
  have hfar : ∀ z ∈ Q, R < ‖z‖ → v z = 0 := fun z _ hz => hR z (lt_sum_of_lt_norm hz)
  have hUo : IsOpen {z : ℝ × (Fin d → ℝ) | R < |z.1| + ‖z.2‖} :=
    isOpen_lt continuous_const (by fun_prop)
  have hvt0 : ∀ z ∈ Q, R < ‖z‖ → vt z = 0 := by
    intro z hz hzR
    refine hasDerivAt_eq_zero_of_eventually (h1 z hz) ?_
    have hc : Continuous fun s : ℝ => ((s, z.2) : ℝ × (Fin d → ℝ)) := by fun_prop
    filter_upwards [(hc.tendsto z.1).eventually (hUo.mem_nhds
      (show ((z.1, z.2) : ℝ × (Fin d → ℝ)) ∈ {z : ℝ × (Fin d → ℝ) | R < |z.1| + ‖z.2‖} from
        lt_sum_of_lt_norm hzR))] with s hs using hR _ hs
  have hvx0 : ∀ i, ∀ z ∈ Q, R < ‖z‖ → vx i z = 0 := fun i z hz hzR =>
    lineDeriv_eq_zero_of_far hR i (lt_sum_of_lt_norm hzR) (h2 i z hz)
  have hvxx0 : ∀ i l, ∀ z ∈ Q, R < ‖z‖ → vxx i l z = 0 := by
    intro i l z hz hzR
    refine hasDerivAt_eq_zero_of_eventually (h3 i l z hz) ?_
    have hc : Continuous fun s : ℝ => ((z.1, Function.update z.2 l s) : ℝ × (Fin d → ℝ)) := by
      fun_prop
    have hmem : ((z.1, Function.update z.2 l (z.2 l)) : ℝ × (Fin d → ℝ)) ∈
        Q ∩ {z : ℝ × (Fin d → ℝ) | R < ‖z‖} := by
      rw [Function.update_eq_self]; exact ⟨hz, hzR⟩
    filter_upwards [(hc.tendsto (z.2 l)).eventually ((hQo.inter (isOpen_lt continuous_const
      continuous_norm)).mem_nhds hmem)] with s hs using hvx0 i _ hs.1 hs.2
  have hV0 : ∀ z ∈ closure Q, R < ‖z‖ → V z = 0 := fun z hz hzR =>
    ext_eq_zero_of_far hVc hVv hfar (closure_lt_subset_le continuous_const
      ((continuous_apply k).comp continuous_snd) hz) hzR
  have hVT0 : ∀ z ∈ closure Q, R < ‖z‖ → VT z = 0 := fun z hz hzR =>
    ext_eq_zero_of_far hVTc hVTv hvt0 (closure_lt_subset_le continuous_const
      ((continuous_apply k).comp continuous_snd) hz) hzR
  have hVX0 : ∀ i, ∀ z ∈ closure Q, R < ‖z‖ → VX i z = 0 := fun i z hz hzR =>
    ext_eq_zero_of_far (hVXc i) (hVXv i) (hvx0 i) (closure_lt_subset_le continuous_const
      ((continuous_apply k).comp continuous_snd) hz) hzR
  have hVXX0 : ∀ i l, ∀ z ∈ closure Q, R < ‖z‖ → VXX i l z = 0 := fun i l z hz hzR =>
    ext_eq_zero_of_far (hVXXc i l) (hVXXv i l) (hvxx0 i l) (closure_lt_subset_le
      continuous_const ((continuous_apply k).comp continuous_snd) hz) hzR
  -- bounds on `Q̄`
  have nb : ∀ {F f : ℝ × (Fin d → ℝ) → ℂ} {C : ℝ}, ContinuousOn F (closure Q) → EqOn F f Q →
      (∀ z ∈ Q, ‖f z‖ ≤ C) → ∀ z ∈ closure Q, ‖F z‖ ≤ max C 0 := fun hF hFf hC z hz =>
    norm_le_on_closure hF (fun y hy => by rw [hFf hy]; exact (hC y hy).trans (le_max_left _ _)) hz
  -- convergence
  have T : ∀ {F : ℝ × (Fin d → ℝ) → ℂ} {a b : ℂ} {f : ℝ × (Fin d → ℝ) → ℂ} {C : ℝ},
      ContinuousOn F (closure Q) → EqOn F f Q → (∀ z ∈ Q, ‖f z‖ ≤ C) →
      (∀ z ∈ closure Q, R < ‖z‖ → F z = 0) →
      Tendsto (fun j => eLpNorm (cconv (hext k a b F) j - hext k a b F) p volume) atTop (𝓝 0) :=
    fun {F a b f C} hF hFf hC hF0 =>
      tendsto_cconv hp0 hp (measurable_hext a b hF) (B := (1 + ‖a‖ + ‖b‖) * max C 0)
        (R := 2 * |R|) (norm_hext_le (le_max_right _ _) (nb hF hFf hC))
        (fun z hz => hext_eq_zero_of_far hF0 hz)
  have T0 := T (a := -3) (b := 4) hVc hVv (fun z hz => hC0 z hz) hV0
  have Tt := T (a := -3) (b := 4) hVTc hVTv hCt hVT0
  have Tx := fun i => T (a := cfA k i) (b := cfB k i) (hVXc i) (hVXv i) (hBx i) (hVX0 i)
  have Txx := fun i l => T (a := cffA k i l) (b := cffB k i l) (hVXXc i l) (hVXXv i l)
    (hBxx i l) (hVXX0 i l)
  obtain ⟨j, hj0, hjt, hjx, hjxx⟩ := ((ENNReal.tendsto_nhds_zero.1 T0 δ hδ).and
    ((ENNReal.tendsto_nhds_zero.1 Tt δ hδ).and
      ((eventually_all.2 fun i => ENNReal.tendsto_nhds_zero.1 (Tx i) δ hδ).and
        (eventually_all.2 fun i => eventually_all.2 fun l =>
          ENNReal.tendsto_nhds_zero.1 (Txx i l) δ hδ)))).exists
  -- the approximant
  have hB1 : 0 ≤ (1 + ‖(-3 : ℂ)‖ + ‖(4 : ℂ)‖) * Bt := by positivity
  have hB2 : 0 ≤ (1 + ‖(-3 : ℂ)‖ + ‖(4 : ℂ)‖) * Bx := by positivity
  have hB3 : ∀ i, 0 ≤ (1 + ‖cfA k i‖ + ‖cfB k i‖) * Bxx := fun i => by positivity
  have hDt : (fun z => fderiv ℝ (cconv e0 j) z dirT) = cconv et j :=
    funext (fderiv_cconv he0c hmt dirT hB1 Le0t De0t j)
  have hDx : ∀ i, (fun z => fderiv ℝ (cconv e0 j) z (dirX i)) = cconv (ex i) j := fun i =>
    funext (fderiv_cconv he0c (hmx i) (dirX i) hB2 (Le0x i) (De0x i) j)
  have hDxx : ∀ i l, (fun z => fderiv ℝ (fun z => fderiv ℝ (cconv e0 j) z (dirX i)) z (dirX l)) =
      cconv (exx i l) j := fun i l => by
    rw [hDx i]
    exact funext (fderiv_cconv (hexc i) (hmxx i l) (dirX l) (hB3 i) (Lexx i l) (Dexx i l) j)
  have onQ : ∀ {F f : ℝ × (Fin d → ℝ) → ℂ} {a b : ℂ}, EqOn F f Q → ∀ (G : ℝ × (Fin d → ℝ) → ℂ),
      eLpNorm (G - f) p (volume.restrict Q) ≤ eLpNorm (G - hext k a b F) p volume := by
    intro F f a b hFf G
    refine le_trans (le_of_eq (eLpNorm_congr_ae ?_))
      (eLpNorm_mono_measure _ (Measure.restrict_le_self (s := Q)))
    filter_upwards [ae_restrict_mem hQo.measurableSet] with z hz
    have hz' : 0 ≤ z.2 k := le_of_lt hz
    simp only [Pi.sub_apply, hext, hz', ↓reduceIte, hFf hz]
  refine ⟨cconv e0 j, contDiff_cconv he0c j,
    HasCompactSupport.intro (isCompact_closedBall 0 (2 * |R| + 2)) fun z hz =>
      cconv_eq_zero_of_far (fun z hz => hext_eq_zero_of_far hV0 hz) j
        (by rw [mem_closedBall, dist_zero_right, not_le] at hz; exact hz),
    (onQ hVv _).trans hj0, ?_, fun i => ?_, fun i l => ?_⟩
  · rw [hDt]; exact (onQ hVTv _).trans hjt
  · rw [hDx i]; exact (onQ (hVXv i) _).trans (hjx i)
  · rw [hDxx i l]; exact (onQ (hVXXv i l) _).trans (hjxx i l)

/-- **Full `W^{1,2}_p` density on `Q = {x_k > 0}`.** Every `u ∈ W^{1,2}_p(Q)` (`1 ≤ p < ∞`) is
the limit of `C_c^∞(ℝ^{d+1})` functions `ψ_n` with `ψ_n → u`, `D_t ψ_n → u_t`, `D_i ψ_n → D_i u`,
`D_j D_i ψ_n → D_j D_i u` in `L_p(Q)`. -/
theorem IsW12pSobolev.exists_smooth_w12 {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {k : Fin d}
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p (halfCyl k) u ut ux uxx) :
    ∃ ψ : ℕ → ℝ × (Fin d → ℝ) → ℂ, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (ψ n) ∧ HasCompactSupport (ψ n)) ∧
      Tendsto (fun n => eLpNorm (ψ n - u) p (volume.restrict (halfCyl k))) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm ((fun z => fderiv ℝ (ψ n) z dirT) - ut) p
        (volume.restrict (halfCyl k))) atTop (𝓝 0) ∧
      (∀ i, Tendsto (fun n => eLpNorm ((fun z => fderiv ℝ (ψ n) z (dirX i)) - ux i) p
        (volume.restrict (halfCyl k))) atTop (𝓝 0)) ∧
      ∀ i j, Tendsto (fun n => eLpNorm ((fun z => fderiv ℝ (fun z => fderiv ℝ (ψ n) z (dirX i))
        z (dirX j)) - uxx i j) p (volume.restrict (halfCyl k))) atTop (𝓝 0) := by
  obtain ⟨v, vt, vx, vxx, hW, hR, -, hlim⟩ := hu.exists_C0_seq hp1 hp
  have hpos : ∀ n : ℕ, 0 < (n : ℝ≥0∞)⁻¹ := fun n => ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n)
  choose ψ hψs hψc e0 e1 e2 e3 using fun n =>
    exists_smooth_approx_W2 hp1 hp (hW n) (hR n).choose_spec (hpos n)
  have sq : ∀ {e : ℕ → ℝ≥0∞}, (∀ n, e n ≤ w12pNorm p (halfCyl k) (v n - u) (vt n - ut)
      (vx n - ux) (vxx n - uxx)) → Tendsto e atTop (𝓝 0) := fun he =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) he
  have comb : ∀ {A B : ℕ → ℝ × (Fin d → ℝ) → ℂ} {C : ℝ × (Fin d → ℝ) → ℂ},
      (∀ n, eLpNorm (A n - B n) p (volume.restrict (halfCyl k)) ≤ (n : ℝ≥0∞)⁻¹) →
      Tendsto (fun n => eLpNorm (B n - C) p (volume.restrict (halfCyl k))) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm (A n - C) p (volume.restrict (halfCyl k))) atTop (𝓝 0) :=
    fun {A B C} hAB hBC => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.tendsto_inv_nat_nhds_zero.add hBC) (fun n => bot_le) fun n => by
        calc eLpNorm (A n - C) p (volume.restrict (halfCyl k))
            = eLpNorm ((A n - B n) + (B n - C)) p (volume.restrict (halfCyl k)) := by
              rw [sub_add_sub_cancel]
          _ ≤ _ := eLpNorm_add_le hp1
          _ ≤ _ := add_le_add (hAB n) le_rfl
  refine ⟨ψ, fun n => ⟨hψs n, hψc n⟩, comb e0 (sq fun n => (le_w12pNorm (u := v n - u)
    (ut := vt n - ut) (ux := vx n - ux) (uxx := vxx n - uxx)).1),
    comb e1 (sq fun n => (le_w12pNorm (u := v n - u) (ut := vt n - ut) (ux := vx n - ux)
      (uxx := vxx n - uxx)).2.1),
    fun i => comb (fun n => e2 n i) (sq fun n => (le_w12pNorm (u := v n - u) (ut := vt n - ut)
      (ux := vx n - ux) (uxx := vxx n - uxx)).2.2.1 i),
    fun i j => comb (fun n => e3 n i j) (sq fun n => (le_w12pNorm (u := v n - u)
      (ut := vt n - ut) (ux := vx n - ux) (uxx := vxx n - uxx)).2.2.2 i j)⟩

end ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
