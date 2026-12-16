/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.Flatten.ChainRuleFlat

/-!
# Flattening a cut-off `W^{1,2}_p` function

Flattening layer of the bounded-domain assembly. For
`u ∈ W^{1,2}_p(Q)` and a smooth cut-off `φ` (`IsC2Bdd`) vanishing, with its derivatives, on the
image under the chart `Ψ` of the annulus `ρ ≤ |y − y₀| < r`, the product `u φ` transported by
`Ψ` and cut to `ℝ × B_r(y₀)` lies in `W^{1,2}_p({y_k > 0})`
(`IsW12pSobolev.comp_cut_mul`). The derivatives of `u φ` are given by the Leibniz rule
(Krylov's `IsC12BarWitness.mul_smooth`), then by the chain rule.

The defining sequence of `u φ` is `v_n φ`, where `v_n` are the witnesses of `u` vanishing for
large `|t| + |x|` (`IsW12pSobolev.exists_C0_seq`); these satisfy the hypotheses of
`IsW12pSobolev.comp_cut`.

## References

- N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, AMS GSM 96,
  2008, Definition 2.2.1 and Lemma 2.2.2 (products with smooth functions).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Flatten

open MeasureTheory Filter Topology Set Function Metric ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
open scoped ENNReal NNReal

variable {d : ℕ}

/-- `‖f c‖_p ≤ B ‖f‖_p` for a real multiplier `|c| ≤ B`; convergence version. -/
theorem tendsto_eLpNorm_mul_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} {f : ℕ → α → ℂ} (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hl : Tendsto (fun n => eLpNorm (f n) p μ) atTop (𝓝 0)) {c : α → ℝ} (hc : Measurable c)
    {B : ℝ≥0} (hcB : ∀ z, |c z| ≤ B) :
    Tendsto (fun n => eLpNorm (fun z => f n z * c z) p μ) atTop (𝓝 0) := by
  have hle : ∀ n, eLpNorm (fun z => f n z * c z) p μ ≤ B * eLpNorm (f n) p μ := fun n => by
    have hm : AEStronglyMeasurable (fun z => f n z * (c z : ℂ)) μ :=
      (hf n).mul (Complex.continuous_ofReal.comp_aestronglyMeasurable hc.aestronglyMeasurable)
    have h := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (c := B) (g := f n) hm
      (Eventually.of_forall fun z => by
        rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnNorm, coe_nnNorm, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (hcB z) (norm_nonneg _)) p
    simpa [ENNReal.smul_def] using h
  have h := ENNReal.Tendsto.const_mul hl (Or.inr (ENNReal.coe_ne_top (r := B)))
  rw [mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) hle

/-- A single `C^{1,2}(Q̄)` witness in `L_p(Q)` is in `W^{1,2}_p(Q)`. -/
theorem isW12pSobolev_of_witness {p : ℝ≥0∞} {Q : Set (ℝ × (Fin d → ℝ))}
    {v vt : ℝ × (Fin d → ℝ) → ℂ} {vx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} (hv : IsC12BarWitness Q v vt vx vxx)
    (hL : MemLp v p (volume.restrict Q) ∧ MemLp vt p (volume.restrict Q) ∧
      (∀ i, MemLp (vx i) p (volume.restrict Q)) ∧ ∀ i j, MemLp (vxx i j) p (volume.restrict Q)) :
    IsW12pSobolev p Q v vt vx vxx :=
  ⟨hL.1, hL.2.1, hL.2.2.1, hL.2.2.2, fun _ => v, fun _ => vt, fun _ => vx, fun _ => vxx,
    fun _ => hv, fun _ => hL, by simp, by simp, fun i => by simp, fun i j => by simp⟩

/-- Derivatives of a witness vanishing for large `|t| + |x|` vanish there too (in `Q`). -/
theorem witness_eq_zero_of_far {Q : Set (ℝ × (Fin d → ℝ))} (hQ : IsOpen Q)
    {v vt : ℝ × (Fin d → ℝ) → ℂ} {vx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} (hv : IsC12BarWitness Q v vt vx vxx) {R : ℝ}
    (hR : ∀ z : ℝ × (Fin d → ℝ), R < |z.1| + ‖z.2‖ → v z = 0) {z : ℝ × (Fin d → ℝ)}
    (hz : z ∈ Q) (hzR : R < |z.1| + ‖z.2‖) :
    v z = 0 ∧ vt z = 0 ∧ (∀ i, vx i z = 0) ∧ ∀ i j, vxx i j z = 0 := by
  obtain ⟨h1, h2, h3, -⟩ := hv
  have hUo : IsOpen {z : ℝ × (Fin d → ℝ) | R < |z.1| + ‖z.2‖} :=
    isOpen_lt continuous_const (by fun_prop)
  have hvx0 : ∀ i, ∀ z ∈ Q, R < |z.1| + ‖z.2‖ → vx i z = 0 := fun i z hz hzR =>
    lineDeriv_eq_zero_of_far hR i hzR (h2 i z hz)
  refine ⟨hR z hzR, ?_, fun i => hvx0 i z hz hzR, fun i j => ?_⟩
  · refine hasDerivAt_eq_zero_of_eventually (h1 z hz) ?_
    have hc : Continuous fun s : ℝ => ((s, z.2) : ℝ × (Fin d → ℝ)) := by fun_prop
    filter_upwards [(hc.tendsto z.1).eventually (hUo.mem_nhds
      (show ((z.1, z.2) : ℝ × (Fin d → ℝ)) ∈ {z : ℝ × (Fin d → ℝ) | R < |z.1| + ‖z.2‖} from
        hzR))] with s hs using hR _ hs
  · refine hasDerivAt_eq_zero_of_eventually (h3 i j z hz) ?_
    have hc : Continuous fun s : ℝ => ((z.1, Function.update z.2 j s) : ℝ × (Fin d → ℝ)) := by
      fun_prop
    have hmem : ((z.1, Function.update z.2 j (z.2 j)) : ℝ × (Fin d → ℝ)) ∈
        Q ∩ {z : ℝ × (Fin d → ℝ) | R < |z.1| + ‖z.2‖} := by
      rw [Function.update_eq_self]; exact ⟨hz, hzR⟩
    filter_upwards [(hc.tendsto (z.2 j)).eventually ((hQ.inter hUo).mem_nhds hmem)] with s hs
      using hvx0 i _ hs.1 hs.2

/-- **Flattening of a cut-off `W^{1,2}_p` function.** For `u ∈ W^{1,2}_p(Q)` and a smooth
cut-off `φ` vanishing, with its derivatives up to second order, at the images `(t, Ψ y)` of the
annulus `ρ ≤ |y − y₀| < r`, the transported product `cut k y₀ r ((u φ) ∘ Ψ)` lies in
`W^{1,2}_p({y_k > 0})` with the Leibniz and chain-rule derivatives. -/
theorem IsW12pSobolev.comp_cut_mul {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {k : Fin d}
    {Q : Set (ℝ × (Fin d → ℝ))} (hQ : IsOpen Q) {Ψ : (Fin d → ℝ) → Fin d → ℝ}
    {DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y)
    {K L : ℝ≥0} (hDΨ : LipschitzWith K DΨ) {M : ℝ} (hM : ∀ y, ‖DΨ y‖ ≤ M)
    (hanti : AntilipschitzWith L Ψ) {y₀ : Fin d → ℝ} {r ρ : ℝ} (hρ : ρ < r)
    (hflat : ∀ t, ∀ y ∈ ball y₀ r, (t, Ψ y) ∈ Q ↔ 0 < y k)
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} (hu : IsW12pSobolev p Q u ut ux uxx)
    {φ : ℝ × (Fin d → ℝ) → ℝ} (hφ : IsC2Bdd φ)
    (hφ0 : ∀ t, ∀ y ∈ ball y₀ r, ρ ≤ dist y y₀ → φ (t, Ψ y) = 0 ∧ dT φ (t, Ψ y) = 0 ∧
      (∀ i, dX φ i (t, Ψ y) = 0) ∧ ∀ i j, dXX φ i j (t, Ψ y) = 0) :
    IsW12pSobolev p (halfCyl k) (cut k y₀ r fun z => u (spaceMap Ψ z) * φ (spaceMap Ψ z))
      (cut k y₀ r (chainDT (fun z => ut z * φ z + u z * dT φ z) Ψ))
      (fun i => cut k y₀ r (chainDX (fun i z => ux i z * φ z + u z * dX φ i z) Ψ DΨ i))
      (fun i j => cut k y₀ r (chainDXX (fun i z => ux i z * φ z + u z * dX φ i z)
        (fun i j z => uxx i j z * φ z + ux i z * dX φ j z + (ux j z * dX φ i z +
          u z * dXX φ i j z)) Ψ DΨ i j)) := by
  obtain ⟨v, vt, vx, vxx, hW, hR, hL, hlim⟩ := hu.exists_C0_seq hp1 hp
  obtain ⟨hu1, hu2, hu3, hu4, -⟩ := hu
  -- bounds of the cut-off and its derivatives
  obtain ⟨hφc, ⟨B0, hB0⟩, ⟨Bt, hBt⟩, hBx, hBxx⟩ := hφ
  choose Bx hBx using hBx
  choose Bxx hBxx using hBxx
  have hφ' : IsC2Bdd φ := ⟨hφc, ⟨B0, hB0⟩, ⟨Bt, hBt⟩, fun i => ⟨Bx i, hBx i⟩,
    fun i j => ⟨Bxx i j, hBxx i j⟩⟩
  have mφ : Measurable φ := hφc.continuous.measurable
  have mt : Measurable (dT φ) := hφ'.continuous_dT.measurable
  have mx : ∀ i, Measurable (dX φ i) := fun i => (hφ'.differentiable_dX i).continuous.measurable
  have mxx : ∀ i j, Measurable (dXX φ i j) := fun i j => (hφ'.continuous_dXX i j).measurable
  have nb : ∀ {c : ℝ × (Fin d → ℝ) → ℝ} {C : ℝ}, (∀ z, |c z| ≤ C) →
      ∀ z, |c z| ≤ (C.toNNReal : ℝ) := fun hc z => (hc z).trans (Real.le_coe_toNNReal _)
  -- the witnesses of `u φ`
  set w : ℕ → ℝ × (Fin d → ℝ) → ℂ := fun n z => v n z * φ z with hw
  set wt : ℕ → ℝ × (Fin d → ℝ) → ℂ := fun n z => vt n z * φ z + v n z * dT φ z with hwt
  set wx : ℕ → Fin d → ℝ × (Fin d → ℝ) → ℂ := fun n i z => vx n i z * φ z + v n z * dX φ i z
    with hwx
  set wxx : ℕ → Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ := fun n i j z =>
    vxx n i j z * φ z + vx n i z * dX φ j z + (vx n j z * dX φ i z + v n z * dXX φ i j z)
    with hwxx
  have hWn : ∀ n, IsC12BarWitness Q (w n) (wt n) (wx n) (wxx n) := fun n => (hW n).mul_smooth hφ'
  have mL : ∀ {g : ℝ × (Fin d → ℝ) → ℂ} {c : ℝ × (Fin d → ℝ) → ℝ} {C : ℝ},
      MemLp g p (volume.restrict Q) → Measurable c → (∀ z, |c z| ≤ C) →
      MemLp (fun z => g z * c z) p (volume.restrict Q) := fun hg hc hC =>
    memLp_mul_ofReal hg hc.aestronglyMeasurable (Eventually.of_forall hC)
  have hwL : ∀ n, MemLp (w n) p (volume.restrict Q) ∧ MemLp (wt n) p (volume.restrict Q) ∧
      (∀ i, MemLp (wx n i) p (volume.restrict Q)) ∧
      ∀ i j, MemLp (wxx n i j) p (volume.restrict Q) := fun n =>
    ⟨mL (hL n).1 mφ hB0, (mL (hL n).2.1 mφ hB0).add (mL (hL n).1 mt hBt),
      fun i => (mL ((hL n).2.2.1 i) mφ hB0).add (mL (hL n).1 (mx i) (hBx i)),
      fun i j => ((mL ((hL n).2.2.2 i j) mφ hB0).add (mL ((hL n).2.2.1 i) (mx j) (hBx j))).add
        ((mL ((hL n).2.2.1 j) (mx i) (hBx i)).add (mL (hL n).1 (mxx i j) (hBxx i j)))⟩
  -- vanishing of the witnesses
  have hw0 : ∀ n, ∃ T₀ : ℝ, ∀ t, ∀ y ∈ ball y₀ r, 0 < y k → (ρ ≤ dist y y₀ ∨ T₀ ≤ |t|) →
      w n (t, Ψ y) = 0 ∧ wt n (t, Ψ y) = 0 ∧ (∀ i, wx n i (t, Ψ y) = 0) ∧
        ∀ i j, wxx n i j (t, Ψ y) = 0 := by
    intro n
    obtain ⟨Rn, hRn⟩ := hR n
    refine ⟨Rn + 1, fun t y hy hyk h => ?_⟩
    rcases h with h | h
    · obtain ⟨e0, et, ex, exx⟩ := hφ0 t y hy h
      simp [hw, hwt, hwx, hwxx, e0, et, ex, exx]
    · have hzQ : ((t, Ψ y) : ℝ × (Fin d → ℝ)) ∈ Q := (hflat t y hy).2 hyk
      have hzR : Rn < |(t, Ψ y).1| + ‖(t, Ψ y).2‖ := by
        have := norm_nonneg (Ψ y)
        simp only
        linarith
      obtain ⟨e0, et, ex, exx⟩ := witness_eq_zero_of_far hQ (hW n) hRn hzQ hzR
      simp [hw, hwt, hwx, hwxx, e0, et, ex, exx]
  -- convergence
  have sq : ∀ {e : ℕ → ℝ≥0∞}, (∀ n, e n ≤ w12pNorm p Q (v n - u) (vt n - ut) (vx n - ux)
      (vxx n - uxx)) → Tendsto e atTop (𝓝 0) := fun he =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) he
  have l1 := sq fun n => (le_w12pNorm (u := v n - u) (ut := vt n - ut) (ux := vx n - ux)
    (uxx := vxx n - uxx)).1
  have l2 := sq fun n => (le_w12pNorm (u := v n - u) (ut := vt n - ut) (ux := vx n - ux)
    (uxx := vxx n - uxx)).2.1
  have l3 := fun i => sq fun n => (le_w12pNorm (u := v n - u) (ut := vt n - ut)
    (ux := vx n - ux) (uxx := vxx n - uxx)).2.2.1 i
  have l4 := fun i j => sq fun n => (le_w12pNorm (u := v n - u) (ut := vt n - ut)
    (ux := vx n - ux) (uxx := vxx n - uxx)).2.2.2 i j
  have m1 : ∀ n, AEStronglyMeasurable (v n - u) (volume.restrict Q) := fun n =>
    ((hL n).1.sub hu1).aestronglyMeasurable
  have m2 : ∀ n, AEStronglyMeasurable (vt n - ut) (volume.restrict Q) := fun n =>
    ((hL n).2.1.sub hu2).aestronglyMeasurable
  have m3 : ∀ i n, AEStronglyMeasurable (vx n i - ux i) (volume.restrict Q) := fun i n =>
    (((hL n).2.2.1 i).sub (hu3 i)).aestronglyMeasurable
  have m4 : ∀ i j n, AEStronglyMeasurable (vxx n i j - uxx i j) (volume.restrict Q) :=
    fun i j n => (((hL n).2.2.2 i j).sub (hu4 i j)).aestronglyMeasurable
  have tm := fun {f : ℕ → ℝ × (Fin d → ℝ) → ℂ} (hf : ∀ n, AEStronglyMeasurable (f n)
      (volume.restrict Q)) (hl : Tendsto (fun n => eLpNorm (f n) p (volume.restrict Q)) atTop
        (𝓝 0)) {c : ℝ × (Fin d → ℝ) → ℝ} (hc : Measurable c) {C : ℝ} (hC : ∀ z, |c z| ≤ C) =>
    tendsto_eLpNorm_mul_ofReal hf hl hc (nb hC)
  have add2 : ∀ {a b : ℕ → ℝ × (Fin d → ℝ) → ℂ},
      Tendsto (fun n => eLpNorm (a n) p (volume.restrict Q)) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm (b n) p (volume.restrict Q)) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm (a n + b n) p (volume.restrict Q)) atTop (𝓝 0) := by
    intro a b ha hb
    have h := ha.add hb
    rw [add_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun n => eLpNorm_add_le hp1
  have T1 : Tendsto (fun n => eLpNorm (w n - fun z => u z * φ z) p (volume.restrict Q)) atTop
      (𝓝 0) := by
    refine (tm m1 l1 mφ hB0).congr fun n => ?_
    congr 1; funext z; simp only [hw, Pi.sub_apply]; ring
  have T2 : Tendsto (fun n => eLpNorm (wt n - fun z => ut z * φ z + u z * dT φ z) p
      (volume.restrict Q)) atTop (𝓝 0) := by
    refine (add2 (tm m2 l2 mφ hB0) (tm m1 l1 mt hBt)).congr fun n => ?_
    congr 1; funext z; simp only [hwt, Pi.sub_apply, Pi.add_apply]; ring
  have T3 : ∀ i, Tendsto (fun n => eLpNorm (wx n i - fun z => ux i z * φ z + u z * dX φ i z) p
      (volume.restrict Q)) atTop (𝓝 0) := fun i => by
    refine (add2 (tm (m3 i) (l3 i) mφ hB0) (tm m1 l1 (mx i) (hBx i))).congr fun n => ?_
    congr 1; funext z; simp only [hwx, Pi.sub_apply, Pi.add_apply]; ring
  have T4 : ∀ i j, Tendsto (fun n => eLpNorm (wxx n i j - fun z => uxx i j z * φ z +
      ux i z * dX φ j z + (ux j z * dX φ i z + u z * dXX φ i j z)) p (volume.restrict Q))
      atTop (𝓝 0) := fun i j => by
    refine (add2 (add2 (tm (m4 i j) (l4 i j) mφ hB0) (tm (m3 i) (l3 i) (mx j) (hBx j)))
      (add2 (tm (m3 j) (l3 j) (mx i) (hBx i)) (tm m1 l1 (mxx i j) (hBxx i j)))).congr
      fun n => ?_
    congr 1; funext z; simp only [hwxx, Pi.sub_apply, Pi.add_apply]; ring
  have hlim' : Tendsto (fun n => w12pNorm p Q (w n - fun z => u z * φ z)
      (wt n - fun z => ut z * φ z + u z * dT φ z)
      (wx n - fun i z => ux i z * φ z + u z * dX φ i z)
      (wxx n - fun i j z => uxx i j z * φ z + ux i z * dX φ j z +
        (ux j z * dX φ i z + u z * dXX φ i j z))) atTop (𝓝 0) := by
    have h3 := tendsto_finsetSum Finset.univ fun i _ => T3 i
    have h4 := tendsto_finsetSum Finset.univ fun i _ =>
      tendsto_finsetSum Finset.univ fun j _ => T4 i j
    simp only [Finset.sum_const_zero] at h3 h4
    have h := ((T1.add T2).add h3).add h4
    simp only [add_zero] at h
    refine h.congr fun n => ?_
    simp only [w12pNorm, Pi.sub_apply]
  -- the product is in `W^{1,2}_p(Q)`
  have hprod : IsW12pSobolev p Q (fun z => u z * φ z) (fun z => ut z * φ z + u z * dT φ z)
      (fun i z => ux i z * φ z + u z * dX φ i z)
      (fun i j z => uxx i j z * φ z + ux i z * dX φ j z +
        (ux j z * dX φ i z + u z * dXX φ i j z)) :=
    IsW12pSobolev.of_tendsto_p hp1 hp (fun n => isW12pSobolev_of_witness (hWn n) (hwL n))
      (mL hu1 mφ hB0) ((mL hu2 mφ hB0).add (mL hu1 mt hBt))
      (fun i => (mL (hu3 i) mφ hB0).add (mL hu1 (mx i) (hBx i)))
      (fun i j => ((mL (hu4 i j) mφ hB0).add (mL (hu3 i) (mx j) (hBx j))).add
        ((mL (hu3 j) (mx i) (hBx i)).add (mL hu1 (mxx i j) (hBxx i j)))) hlim'
  exact IsW12pSobolev.comp_cut hp1 hp hQ hΨ hDΨ hM hanti hρ hflat hprod hWn hw0 hwL hlim'

end ReactionDiffusionLib.ParabolicOblique.Flatten

end
