/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.Flatten.TransportAux

/-!
# Transport of a `C^{1,2}(Q̄)` witness through a `C^{1,1}` flattening chart

Flattening layer of the bounded-domain assembly. Let `Q ⊆ ℝ × ℝ^d` be
open, `Ψ : ℝ^d → ℝ^d` with derivative `DΨ` that is `K`-Lipschitz and bounded by `M`, and let
`Ψ` flatten `Q` on the ball `B = B_r(y₀)`: `(t, Ψ y) ∈ Q ↔ y_k > 0` for `y ∈ B`. Let `v` be a
`C^{1,2}(Q̄)` witness (`IsC12BarWitness Q`) vanishing on the image of the annulus
`ρ ≤ |y − y₀| < r` and for large `|t|`. Then the transported function
`cut k y₀ r (v ∘ Ψ)` lies in `W^{1,2}_p({y_k > 0})` with the chain-rule derivatives
`chainDT`, `chainDX`, `chainDXX` (cut in the same way): `isW12pSobolev_cut_witness`.

The transported function is only of class `C^{1,1}`: `D(v ∘ Ψ) = (Dv ∘ Ψ) DΨ` is Lipschitz but
its derivative exists only almost everywhere (Rademacher, `ae_hasDerivAt_dPhi`). This is
exactly the class of `isW12pSobolev_of_C11` (Hestenes reflection and mollification with a.e.
line derivatives). The first-order chain rule uses the Fréchet differentiability of `v` from
its continuous partial derivatives (`hasFDerivAt_of_partials`).

## References

- N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, AMS GSM 96,
  2008, Definition 2.2.1.
- D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, Lemma 7.5 and Section 7.6.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Flatten

open MeasureTheory Filter Topology Set Function Metric ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
open scoped ENNReal NNReal

variable {d : ℕ}

/-- **Witness transport.** A `C^{1,2}(Q̄)` witness `v`, vanishing on the image of the
annulus `ρ ≤ |y − y₀| < r` and for `|t| ≥ T₀`, transported through the chart `Ψ` and cut to
`ℝ × B_r(y₀)`, lies in `W^{1,2}_p({y_k > 0})` with the chain-rule derivatives. -/
theorem isW12pSobolev_cut_witness {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {k : Fin d}
    {Q : Set (ℝ × (Fin d → ℝ))} (hQ : IsOpen Q) {Ψ : (Fin d → ℝ) → Fin d → ℝ}
    {DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y)
    {K : ℝ≥0} (hDΨ : LipschitzWith K DΨ) {M : ℝ} (hM : ∀ y, ‖DΨ y‖ ≤ M)
    {y₀ : Fin d → ℝ} {r ρ T₀ : ℝ} (hρ : ρ < r)
    (hflat : ∀ t, ∀ y ∈ ball y₀ r, (t, Ψ y) ∈ Q ↔ 0 < y k)
    {v vt : ℝ × (Fin d → ℝ) → ℂ} {vx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} (hv : IsC12BarWitness Q v vt vx vxx)
    (hv0 : ∀ t, ∀ y ∈ ball y₀ r, 0 < y k → (ρ ≤ dist y y₀ ∨ T₀ ≤ |t|) →
      v (t, Ψ y) = 0 ∧ vt (t, Ψ y) = 0 ∧ (∀ i, vx i (t, Ψ y) = 0) ∧
        ∀ i j, vxx i j (t, Ψ y) = 0) :
    IsW12pSobolev p (halfCyl k) (cut k y₀ r fun z => v (spaceMap Ψ z))
      (cut k y₀ r (chainDT vt Ψ)) (fun i => cut k y₀ r (chainDX vx Ψ DΨ i))
      (fun i j => cut k y₀ r (chainDXX vx vxx Ψ DΨ i j)) := by
  obtain ⟨h1, h2, h3, ⟨⟨C0, hC0⟩, -, V, hVc, hVv⟩, ⟨⟨Ct, hCt⟩, -, VT, hVTc, hVTv⟩, h6, h7⟩ := hv
  choose hCx hvxc VX hVXc hVXv using h6
  choose Cx hCx using hCx
  choose hCxx hvxxc VXX hVXXc hVXXv using h7
  choose Cxx hCxx using hCxx
  have hΨc : Continuous Ψ := continuous_iff_continuousAt.2 fun y => (hΨ y).continuousAt
  have hDΨc : Continuous DΨ := hDΨ.continuous
  -- one bound `C` for the witness on `Q`
  set C : ℝ := max C0 0 + max Ct 0 + ∑ i, max (Cx i) 0 + ∑ i, ∑ l, max (Cxx i l) 0 with hCdef
  have hsx : ∀ i, max (Cx i) 0 ≤ ∑ i, max (Cx i) 0 := fun i =>
    Finset.single_le_sum (f := fun i => max (Cx i) 0) (fun i _ => le_max_right _ _)
      (Finset.mem_univ i)
  have hsxx : ∀ i l, max (Cxx i l) 0 ≤ ∑ i, ∑ l, max (Cxx i l) 0 := fun i l =>
    (Finset.single_le_sum (f := fun l => max (Cxx i l) 0) (fun l _ => le_max_right _ _)
      (Finset.mem_univ l)).trans (Finset.single_le_sum (f := fun i => ∑ l, max (Cxx i l) 0)
        (fun i _ => Finset.sum_nonneg fun l _ => le_max_right _ _) (Finset.mem_univ i))
  have hn0 : 0 ≤ max C0 0 := le_max_right _ _
  have hnt : 0 ≤ max Ct 0 := le_max_right _ _
  have hnx : 0 ≤ ∑ i, max (Cx i) 0 := Finset.sum_nonneg fun i _ => le_max_right _ _
  have hnxx : 0 ≤ ∑ i, ∑ l, max (Cxx i l) 0 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => le_max_right _ _
  have hC00 : 0 ≤ C := by positivity
  have hB0 : ∀ z ∈ Q, ‖v z‖ ≤ C := fun z hz => (hC0 z hz).trans (by
    have := le_max_left C0 0; linarith)
  have hBt : ∀ z ∈ Q, ‖vt z‖ ≤ C := fun z hz => (hCt z hz).trans (by
    have := le_max_left Ct 0; linarith)
  have hBx : ∀ i, ∀ z ∈ Q, ‖vx i z‖ ≤ C := fun i z hz => (hCx i z hz).trans (by
    have := le_max_left (Cx i) 0; have := hsx i; linarith)
  have hBxx : ∀ i l, ∀ z ∈ Q, ‖vxx i l z‖ ≤ C := fun i l z hz => (hCxx i l z hz).trans (by
    have := le_max_left (Cxx i l) 0; have := hsxx i l; linarith)
  -- constants of the chart
  set M' : ℝ := max M 0 with hM'
  have hM'0 : 0 ≤ M' := le_max_right _ _
  have hdP : ∀ i m y, |dPhi DΨ i m y| ≤ M' := fun i m y =>
    (abs_dPhi_le hM i m y).trans (le_max_left _ _)
  have hd2P : ∀ i j m y, |d2Phi DΨ i j m y| ≤ K := fun i j m y => abs_d2Phi_le hDΨ i j m y
  have hK0 : (0 : ℝ) ≤ K := K.2
  -- zeros of the extensions on the flat side
  set ρ' : ℝ := (ρ + r) / 2 with hρ'def
  have hρρ' : ρ < ρ' := by rw [hρ'def]; linarith
  have hρ'r : ρ' < r := by rw [hρ'def]; linarith
  have Z : ∀ {G g : ℝ × (Fin d → ℝ) → ℂ}, ContinuousOn G (closure Q) → EqOn G g Q →
      (∀ t, ∀ y ∈ ball y₀ r, 0 < y k → (ρ ≤ dist y y₀ ∨ T₀ ≤ |t|) → g (t, Ψ y) = 0) →
      ∀ z : ℝ × (Fin d → ℝ), z.2 ∈ ball y₀ r → 0 ≤ z.2 k → (ρ < dist z.2 y₀ ∨ T₀ ≤ |z.1|) →
        G (spaceMap Ψ z) = 0 := by
    intro G g hG hGg hg0 z hzB hzk hz
    refine ext_eq_zero_flat hΨc hflat hG hGg hzB hzk ?_
    have hd : ∀ᶠ s in 𝓝[>] (0 : ℝ), ρ < dist z.2 y₀ → ρ < dist (z + s • dirX k).2 y₀ := by
      have hc : Continuous fun s : ℝ => dist (z + s • dirX k).2 y₀ := by fun_prop
      by_cases hzd : ρ < dist z.2 y₀
      · have h' : ∀ᶠ s in 𝓝[>] (0 : ℝ), ρ < dist (z + s • dirX k).2 y₀ :=
          nhdsWithin_le_nhds ((hc.tendsto 0).eventually (isOpen_lt continuous_const
            continuous_id |>.mem_nhds (by simpa using hzd)))
        exact h'.mono fun s hs _ => hs
      · exact Eventually.of_forall fun s h => absurd h hzd
    filter_upwards [eventually_path_mem_ball hzB, self_mem_nhdsWithin, hd] with s hs hs0 hsd
    have hfst : (z + s • dirX k).1 = z.1 := by simp [dirX]
    have := hg0 (z + s • dirX k).1 _ hs (path_snd_pos hzk hs0) (by
      rcases hz with h | h
      · exact Or.inl (hsd h).le
      · exact Or.inr (by rw [hfst]; exact h))
    simpa [spaceMap] using this
  have Z0 := Z hVc hVv fun t y hy hyk h => (hv0 t y hy hyk h).1
  have Zt := Z hVTc hVTv fun t y hy hyk h => (hv0 t y hy hyk h).2.1
  have Zx := fun i => Z (hVXc i) (hVXv i) fun t y hy hyk h => (hv0 t y hy hyk h).2.2.1 i
  have Zxx := fun i j => Z (hVXXc i j) (hVXXv i j) fun t y hy hyk h =>
    (hv0 t y hy hyk h).2.2.2 i j
  -- the annulus zeros used for continuity
  have An : ∀ {G : ℝ × (Fin d → ℝ) → ℂ},
      (∀ z : ℝ × (Fin d → ℝ), z.2 ∈ ball y₀ r → 0 ≤ z.2 k → (ρ < dist z.2 y₀ ∨ T₀ ≤ |z.1|) →
        G (spaceMap Ψ z) = 0) →
      ∀ t, ∀ y ∈ ball y₀ r, ρ' ≤ dist y y₀ → 0 ≤ y k → G (t, Ψ y) = 0 :=
    fun {G} hG t y hy hyd hyk => hG (t, y) hy hyk (Or.inl (hρρ'.trans_le hyd))
  -- the transported functions (with the extensions)
  set w : ℝ × (Fin d → ℝ) → ℂ := cut k y₀ r fun z => V (spaceMap Ψ z) with hw
  set wt : ℝ × (Fin d → ℝ) → ℂ := cut k y₀ r fun z => VT (spaceMap Ψ z) with hwt
  set F : Fin d → ℝ × (Fin d → ℝ) → ℂ := fun l => cut k y₀ r fun z => VX l (spaceMap Ψ z)
    with hF
  set FF : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ :=
    fun l n => cut k y₀ r fun z => VXX l n (spaceMap Ψ z) with hFF
  set wx : Fin d → ℝ × (Fin d → ℝ) → ℂ := fun i z => ∑ l, F l z * dPhi DΨ i l z.2 with hwx
  set wxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ := fun i j z =>
    (∑ m, ∑ n, FF m n z * (dPhi DΨ i m z.2 * dPhi DΨ j n z.2 : ℝ)) +
      ∑ m, F m z * d2Phi DΨ i j m z.2 with hwxx
  -- bounds
  have cutB : ∀ {G : ℝ × (Fin d → ℝ) → ℂ}, ContinuousOn G (closure Q) →
      (∀ x ∈ Q, ‖G x‖ ≤ C) → ∀ z, ‖cut k y₀ r (fun z => G (spaceMap Ψ z)) z‖ ≤ C :=
    fun {G} hGc hG z => norm_cut_le hC00 (fun z hzB hzk => norm_le_on_closure_of hGc
      (fun _ _ => rfl) hG (spaceMap_mem_closure hΨc hflat hzB hzk)) z
  have hwB : ∀ z, ‖w z‖ ≤ C := cutB hVc fun x hx => by rw [hVv hx]; exact hB0 x hx
  have hwtB : ∀ z, ‖wt z‖ ≤ C := cutB hVTc fun x hx => by rw [hVTv hx]; exact hBt x hx
  have hFB : ∀ l z, ‖F l z‖ ≤ C := fun l => cutB (hVXc l) fun x hx => by
    rw [hVXv l hx]; exact hBx l x hx
  have hFFB : ∀ l n z, ‖FF l n z‖ ≤ C := fun l n => cutB (hVXXc l n) fun x hx => by
    rw [hVXXv l n hx]; exact hBxx l n x hx
  have hdPc : ∀ i m y, ‖((dPhi DΨ i m y : ℝ) : ℂ)‖ ≤ M' := fun i m y => by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hdP i m y
  set Bx : ℝ := d * (C * M') with hBxdef
  have hBx0 : 0 ≤ Bx := by positivity
  have sumB : ∀ (f : Fin d → ℂ) (c : Fin d → ℝ), (∀ n, ‖f n‖ ≤ C) → (∀ n, |c n| ≤ M') →
      ‖∑ n, f n * (c n : ℂ)‖ ≤ Bx := by
    intro f c hf hc
    refine (norm_sum_le _ _).trans ?_
    have : ∀ n ∈ Finset.univ, ‖f n * (c n : ℂ)‖ ≤ C * M' := fun n _ => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hf n) (hc n) (abs_nonneg _) hC00
    refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hwxB : ∀ i z, ‖wx i z‖ ≤ Bx := fun i z =>
    sumB _ _ (fun l => hFB l z) fun l => hdP i l z.2
  set Bxx : ℝ := d * (d * (C * (M' * M'))) + d * (C * K) with hBxxdef
  have hBxx0 : 0 ≤ Bxx := by positivity
  have hwxxB : ∀ i j z, ‖wxx i j z‖ ≤ Bxx := by
    intro i j z
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans ?_
      have : ∀ m ∈ Finset.univ, ‖∑ n, FF m n z * ((dPhi DΨ i m z.2 * dPhi DΨ j n z.2 : ℝ) : ℂ)‖
          ≤ d * (C * (M' * M')) := fun m _ => by
        refine (norm_sum_le _ _).trans ?_
        have : ∀ n ∈ Finset.univ,
            ‖FF m n z * ((dPhi DΨ i m z.2 * dPhi DΨ j n z.2 : ℝ) : ℂ)‖ ≤ C * (M' * M') :=
          fun n _ => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (hFFB m n z) (mul_le_mul (hdP i m z.2) (hdP j n z.2)
              (abs_nonneg _) hM'0) (by positivity) hC00
        refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    · refine (norm_sum_le _ _).trans ?_
      have : ∀ m ∈ Finset.univ, ‖F m z * ((d2Phi DΨ i j m z.2 : ℝ) : ℂ)‖ ≤ C * K :=
        fun m _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul (hFB m z) (hd2P i j m z.2) (abs_nonneg _) hC00
      refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  set BL : ℝ := d * (Bx * M' + C * K) with hBLdef
  have hBL0 : 0 ≤ BL := by positivity
  set B : ℝ := C + Bx + Bxx + BL with hBdef
  have hCB : C ≤ B := by rw [hBdef]; linarith
  have hBxB : Bx ≤ B := by rw [hBdef]; linarith
  have hBxxB : Bxx ≤ B := by rw [hBdef]; linarith
  have hBLB : BL ≤ B := by rw [hBdef]; linarith
  have hB00 : 0 ≤ B := hC00.trans hCB
  -- continuity and measurability
  have hwc : ContinuousOn w (closure (halfCyl k)) :=
    continuousOn_cut_comp hΨc hρ'r hflat hVc (An Z0)
  have hFc : ∀ l, ContinuousOn (F l) (closure (halfCyl k)) := fun l =>
    continuousOn_cut_comp hΨc hρ'r hflat (hVXc l) (An (Zx l))
  have hdPcont : ∀ i m, Continuous fun z : ℝ × (Fin d → ℝ) => ((dPhi DΨ i m z.2 : ℝ) : ℂ) :=
    fun i m => Complex.continuous_ofReal.comp (continuous_dPhi hDΨc i m)
  have hwxc : ∀ i, ContinuousOn (wx i) (closure (halfCyl k)) := fun i =>
    continuousOn_finsetSum _ fun l _ => (hFc l).mul (hdPcont i l).continuousOn
  have hwtm : Measurable wt := measurable_cut_comp hΨc hflat hVTc
  have hFm : ∀ l, Measurable (F l) := fun l => measurable_cut_comp hΨc hflat (hVXc l)
  have hFFm : ∀ l n, Measurable (FF l n) := fun l n => measurable_cut_comp hΨc hflat (hVXXc l n)
  have hwxxm : ∀ i j, Measurable (wxx i j) := fun i j => by
    refine (Finset.measurable_fun_sum _ fun m _ => Finset.measurable_fun_sum _ fun n _ =>
      (hFFm m n).mul ?_).add (Finset.measurable_fun_sum _ fun m _ => (hFm m).mul ?_)
    · exact (Complex.continuous_ofReal.comp ((continuous_dPhi hDΨc i m).mul
        (continuous_dPhi hDΨc j n))).measurable
    · exact Complex.measurable_ofReal.comp (measurable_d2Phi i j m)
  -- derivatives in the open half-space
  have hdw : ∀ z ∈ halfCyl k, ∀ i,
      HasDerivAt (fun s : ℝ => w (z.1, Function.update z.2 i s)) (wx i z) (z.2 i) := by
    intro z hz i
    have := hasDerivAt_cut_comp hQ hΨ hρ hflat h2 hvxc hVv hVXv
      (fun t y hy hyd hyk => (hv0 t y hy hyk (Or.inl hyd)).1) hz i
    rw [cut_chainDX_eq] at this
    exact this
  have hdF : ∀ l, ∀ z ∈ halfCyl k, ∀ j, HasDerivAt (fun s : ℝ => F l (z.1, Function.update z.2 j s))
      (∑ n, FF l n z * dPhi DΨ j n z.2) (z.2 j) := by
    intro l z hz j
    have := hasDerivAt_cut_comp hQ hΨ hρ hflat (h3 l) (fun n => hvxxc l n) (hVXv l)
      (fun n => hVXXv l n) (fun t y hy hyd hyk => (hv0 t y hy hyk (Or.inl hyd)).2.2.1 l) hz j
    rw [cut_chainDX_eq] at this
    exact this
  have hdwt : ∀ z ∈ halfCyl k, HasDerivAt (fun h : ℝ => w (z + h • dirT)) (wt z) 0 := by
    intro z hz
    refine (hasDerivAt_cut_comp_time hflat h1 hVv hz).congr_deriv ?_
    by_cases hzB : z.2 ∈ ball y₀ r
    · rw [hwt, cut_of_mem hzB (le_of_lt hz), cut_of_mem hzB (le_of_lt hz)]
      exact (hVTv ((hflat z.1 z.2 hzB).2 hz)).symm
    · rw [hwt, cut_of_not_mem hzB, cut_of_not_mem hzB]
  -- Lipschitz bounds
  have hLt : ∀ z₀ (a b : ℝ), 0 ≤ z₀.2 k →
      ‖w (z₀ + a • dirT) - w (z₀ + b • dirT)‖ ≤ B * |a - b| := fun z₀ a b hz₀ =>
    (lip_closure_flat (dirT_snd k) hwc (fun _ _ => rfl) hdwt (fun z _ => hwtB z) z₀ hz₀ a b).trans
      (mul_le_mul_of_nonneg_right hCB (abs_nonneg _))
  have hLx : ∀ i z₀ (a b : ℝ), 0 ≤ (z₀ + a • dirX i).2 k → 0 ≤ (z₀ + b • dirX i).2 k →
      ‖w (z₀ + a • dirX i) - w (z₀ + b • dirX i)‖ ≤ B * |a - b| := fun i z₀ a b ha hb =>
    (lip_closure hwc (fun _ _ => rfl) (fun i z hz => hdw z hz i) (fun i z _ => hwxB i z) z₀ i
      ha hb).trans (mul_le_mul_of_nonneg_right hBxB (abs_nonneg _))
  have hLxx : ∀ i l z₀ (a b : ℝ), 0 ≤ (z₀ + a • dirX l).2 k → 0 ≤ (z₀ + b • dirX l).2 k →
      ‖wx i (z₀ + a • dirX l) - wx i (z₀ + b • dirX l)‖ ≤ B * |a - b| := by
    intro i l z₀ a b ha hb
    have hFL : ∀ m, ‖F m (z₀ + a • dirX l) - F m (z₀ + b • dirX l)‖ ≤ Bx * |a - b| := fun m =>
      lip_closure (hFc m) (fun _ _ => rfl) (fun j z hz => hdF m z hz j)
        (fun j z _ => sumB _ _ (fun n => hFFB m n z) fun n => hdP j n z.2) z₀ l ha hb
    have hdist : ‖(z₀ + a • dirX l).2 - (z₀ + b • dirX l).2‖ ≤ |a - b| := by
      have e : (z₀ + a • dirX l).2 - (z₀ + b • dirX l).2 =
          (a - b) • (Pi.single l (1 : ℝ) : Fin d → ℝ) := by
        simp [dirX, sub_smul]
      rw [e, norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (norm_single_le l)
    have hcL : ∀ m, ‖((dPhi DΨ i m (z₀ + a • dirX l).2 : ℝ) : ℂ) -
        ((dPhi DΨ i m (z₀ + b • dirX l).2 : ℝ) : ℂ)‖ ≤ K * |a - b| := fun m => by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact (abs_dPhi_sub_le hDΨ i m _ _).trans (mul_le_mul_of_nonneg_left hdist hK0)
    have e : wx i (z₀ + a • dirX l) - wx i (z₀ + b • dirX l) =
        ∑ m, ((F m (z₀ + a • dirX l) - F m (z₀ + b • dirX l)) *
            ((dPhi DΨ i m (z₀ + a • dirX l).2 : ℝ) : ℂ) +
          F m (z₀ + b • dirX l) * (((dPhi DΨ i m (z₀ + a • dirX l).2 : ℝ) : ℂ) -
            ((dPhi DΨ i m (z₀ + b • dirX l).2 : ℝ) : ℂ))) := by
      simp only [hwx, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [e]
    refine (norm_sum_le _ _).trans ?_
    have : ∀ m ∈ Finset.univ, ‖(F m (z₀ + a • dirX l) - F m (z₀ + b • dirX l)) *
          ((dPhi DΨ i m (z₀ + a • dirX l).2 : ℝ) : ℂ) +
        F m (z₀ + b • dirX l) * (((dPhi DΨ i m (z₀ + a • dirX l).2 : ℝ) : ℂ) -
          ((dPhi DΨ i m (z₀ + b • dirX l).2 : ℝ) : ℂ))‖ ≤ (Bx * M' + C * K) * |a - b| := by
      intro m _
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      have e1 := mul_le_mul (hFL m) (hdPc i m (z₀ + a • dirX l).2) (norm_nonneg _)
        (by positivity)
      have e2 := mul_le_mul (hFB m (z₀ + b • dirX l)) (hcL m) (norm_nonneg _) hC00
      calc _ ≤ Bx * |a - b| * M' + C * (K * |a - b|) := add_le_add e1 e2
        _ = (Bx * M' + C * K) * |a - b| := by ring
    refine (Finset.sum_le_sum this).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hBLB (abs_nonneg _)
  -- a.e. line derivatives
  have hdt' : ∀ᵐ z ∂(volume : Measure (ℝ × (Fin d → ℝ))),
      0 < z.2 k → HasDerivAt (fun h : ℝ => w (z + h • dirT)) (wt z) 0 :=
    Eventually.of_forall fun z hz => hdwt z hz
  have hdx' : ∀ i, ∀ᵐ z ∂(volume : Measure (ℝ × (Fin d → ℝ))),
      0 < z.2 k → HasDerivAt (fun h : ℝ => w (z + h • dirX i)) (wx i z) 0 := fun i =>
    Eventually.of_forall fun z hz => hasDerivAt_line_of_coord i (hdw z hz i)
  have hdxx' : ∀ i l, ∀ᵐ z ∂(volume : Measure (ℝ × (Fin d → ℝ))),
      0 < z.2 k → HasDerivAt (fun h : ℝ => wx i (z + h • dirX l)) (wxx i l z) 0 := by
    intro i l
    filter_upwards [ae_all_iff.2 fun m => ae_hasDerivAt_dPhi hDΨ i l m] with z hzr hz
    have hFd : ∀ m, HasDerivAt (fun h : ℝ => F m (z + h • dirX l))
        (∑ n, FF m n z * dPhi DΨ l n z.2) 0 := fun m =>
      hasDerivAt_line_of_coord l (hdF m z hz l)
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun m _ => (hFd m).mul (hzr m)
    refine hsum.congr_deriv ?_
    simp only [zero_smul, add_zero, hwxx, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    push_cast
    ring
  -- vanishing far away
  set R : ℝ := ‖y₀‖ + |r| + |T₀| with hRdef
  have hfarz : ∀ z : ℝ × (Fin d → ℝ), R < ‖z‖ → z.2 ∈ ball y₀ r → T₀ ≤ |z.1| := by
    intro z hz hzB
    have h2 : ‖z.2‖ < ‖y₀‖ + |r| := by
      have := norm_le_norm_add_norm_sub' z.2 y₀
      rw [mem_ball, dist_eq_norm] at hzB
      have := le_abs_self r
      linarith
    rw [Prod.norm_def] at hz
    rcases le_total ‖z.1‖ ‖z.2‖ with h | h
    · rw [max_eq_right h] at hz
      have := abs_nonneg T₀
      linarith
    · rw [max_eq_left h, Real.norm_eq_abs] at hz
      have := le_abs_self T₀
      have := abs_nonneg r
      linarith [norm_nonneg y₀]
  have cutZ : ∀ {G : ℝ × (Fin d → ℝ) → ℂ},
      (∀ z : ℝ × (Fin d → ℝ), z.2 ∈ ball y₀ r → 0 ≤ z.2 k → (ρ < dist z.2 y₀ ∨ T₀ ≤ |z.1|) →
        G (spaceMap Ψ z) = 0) →
      ∀ z, 0 ≤ z.2 k → R < ‖z‖ → cut k y₀ r (fun z => G (spaceMap Ψ z)) z = 0 := by
    intro G hG z hzk hz
    by_cases hzB : z.2 ∈ ball y₀ r
    · rw [cut_of_mem hzB hzk]; exact hG z hzB hzk (Or.inr (hfarz z hz hzB))
    · exact cut_of_not_mem hzB
  have H := isW12pSobolev_of_C11 hp1 hp hB00 hwc hwxc hwtm hwxxm
    (fun z _ => (hwB z).trans hCB) (fun z _ => (hwtB z).trans hCB)
    (fun i z _ => (hwxB i z).trans hBxB) (fun i j z _ => (hwxxB i j z).trans hBxxB)
    (fun z hzk hz => cutZ Z0 z hzk hz) (fun z hzk hz => cutZ Zt z hzk hz)
    (fun i z hzk hz => by
      have hF0 : ∀ l, F l z = 0 := fun l => cutZ (Zx l) z hzk hz
      simp only [hwx, hF0, zero_mul, Finset.sum_const_zero])
    (fun i j z hzk hz => by
      have hF0 : ∀ l, F l z = 0 := fun l => cutZ (Zx l) z hzk hz
      have hFF0 : ∀ l n, FF l n z = 0 := fun l n => cutZ (Zxx l n) z hzk hz
      simp only [hwxx, hF0, hFF0, zero_mul, Finset.sum_const_zero, add_zero])
    hLt hLx hLxx hdt' hdx' hdxx'
  -- back to the original witness on the open half-space
  have hE : ∀ {G g : ℝ × (Fin d → ℝ) → ℂ}, EqOn G g Q → ∀ z ∈ halfCyl k,
      cut k y₀ r (fun z => G (spaceMap Ψ z)) z = cut k y₀ r (fun z => g (spaceMap Ψ z)) z := by
    intro G g hGg z hz
    by_cases hzB : z.2 ∈ ball y₀ r
    · rw [cut_of_mem hzB (le_of_lt hz), cut_of_mem hzB (le_of_lt hz)]
      exact hGg ((hflat z.1 z.2 hzB).2 hz)
    · rw [cut_of_not_mem hzB, cut_of_not_mem hzB]
  have hae := ae_restrict_mem (μ := volume) (isOpen_halfCyl k).measurableSet
  refine H.congr_ae ?_ ?_ (fun i => ?_) fun i j => ?_
  · filter_upwards [hae] with z hz using hE hVv z hz
  · filter_upwards [hae] with z hz using hE hVTv z hz
  · filter_upwards [hae] with z hz
    rw [cut_chainDX_eq]
    exact Finset.sum_congr rfl fun l _ => congrArg (· * _) (hE (hVXv l) z hz)
  · filter_upwards [hae] with z hz
    rw [cut_chainDXX_eq]
    simp only [hwxx]
    congr 1
    · exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ =>
        congrArg (· * _) (hE (hVXXv m n) z hz)
    · exact Finset.sum_congr rfl fun m _ => congrArg (· * _) (hE (hVXv m) z hz)

end ReactionDiffusionLib.ParabolicOblique.Flatten

end
