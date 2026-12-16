/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.FunctionSpaces
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.FiniteTime
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.InteriorEstimate
public import ReactionDiffusionLib.ParabolicOblique.Internal.Flatten.Blend
public import ReactionDiffusionLib.ParabolicOblique.Internal.Flatten.W01FlatT
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceLift.Cutoff
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceLift.Multipliers
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceNeumann.Neumann
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.OddExt
public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.ExtMul
public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.LipschitzApprox
public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.StraightenInverse

/-!
# Multipliers and the transport of the lift

Bounded Lipschitz multipliers on `W̊^{0,1}_p`, the multiplier of the flat lift, the flat
boundary expression of a product, and the transport back from flat coordinates.

Sections, in dependency order (each keeps its own docstring, `open`s and
`variable`s):

* Bounded Lipschitz multipliers on `W̊^{0,1}_p`
* The multiplier `M = χ(x_k) E_ψ m(t, |x_k|, x′)` of the flat lift
* Vanishing Lipschitz multipliers on `Q = {t > T, x_k > 0}`, every `T`
* The flat boundary expression of a product `M w`
* The localised reciprocal of an oblique coefficient
* Transport from flat coordinates back to the original domain

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001.
-/

/-!
## Bounded Lipschitz multipliers on `W̊^{0,1}_p`

For any set `Q ⊆ ℝ^{d+1}` and `1 ≤ p < ∞`: if `h ∈ W̊^{0,1}_p(Q)` and `m` is continuous,
bounded and Lipschitz in `x` uniformly in `t`, then `m h ∈ W̊^{0,1}_p(Q)`
(`IsW01pZero.lipschitz_mul`). No vanishing of `m` on the boundary is needed: the approximants
`m_j φ_n` (with `m_j` the mollifications of `m` and `φ_n` the defining sequence of `h`) have
support in `Q` because the `φ_n` do (`isW01pZeroWith_ofReal_mul_of_approxQ`; same diagonal
argument as `isW01pZeroWith_ofReal_mul_of_tsupport`, where the supports of the `m_j` lie in `Q`).
The spatial derivatives are `D_i m · h + m · D_i h`, `D_i m` the a.e. slice derivative.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §8.5 (the spaces `W̊^{0,1}_p` of boundary data and multiplication by smooth functions).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set
open ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening (lipApprox sliceDeriv
    memLp_ofReal_mul
  fderiv_ofReal_mul_apply tendsto_eLpNorm_mul_of_tendsto_zero_ae eLpNorm_ofReal_mul_le
  contDiff_lipApprox abs_lipApprox_le abs_fderiv_lipApprox_le tendsto_lipApprox
  ae_tendsto_fderiv_lipApprox)
open scoped ENNReal

variable {d : ℕ}

/-- **Bounded factors with an approximating family on `W̊^{0,1}_p(Q)`.** For `h` with smooth
approximants `φ_n` whose supports lie in `Q` (the defining sequence of `W̊^{0,1}_p(Q)`) and a real
factor `m` given with smooth `m_j`, `|m_j| ≤ K`, `|D_i m_j| ≤ L'`, `m_j → m`, `D_i m_j → M_i` a.e.
on `Q`: `m h ∈ W̊^{0,1}_p(Q)` with derivatives `M_i h + m h_i` (approximants `m_j φ_n`). -/
theorem isW01pZeroWith_ofReal_mul_of_approxQ {Q : Set (ℝ × (Fin d → ℝ))} {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {h : ℝ × (Fin d → ℝ) → ℂ} {hx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hh : MemLp h p (volume.restrict Q)) (hhx : ∀ i, MemLp (hx i) p (volume.restrict Q))
    {φ : ℕ → ℝ × (Fin d → ℝ) → ℂ} (hφs : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n))
    (hφc : ∀ n, HasCompactSupport (φ n)) (hφQ : ∀ n, tsupport (φ n) ⊆ Q)
    (hφh : Tendsto (fun n => eLpNorm (φ n - h) p (volume.restrict Q)) atTop (𝓝 0))
    (hφhx : ∀ i, Tendsto (fun n => eLpNorm (fun z => fderiv ℝ (φ n) z (0, Pi.single i 1) -
      hx i z) p (volume.restrict Q)) atTop (𝓝 0))
    {m : ℝ × (Fin d → ℝ) → ℝ} {Mx : Fin d → ℝ × (Fin d → ℝ) → ℝ} {K L' : ℝ}
    {mj : ℕ → ℝ × (Fin d → ℝ) → ℝ} (hmjs : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (mj j))
    (hmjK : ∀ j z, |mj j z| ≤ K)
    (hmjL : ∀ j z i, |fderiv ℝ (mj j) z (0, Pi.single i 1)| ≤ L')
    (hmj : ∀ᵐ z ∂(volume.restrict Q), Tendsto (fun j => mj j z) atTop (𝓝 (m z)))
    (hMj : ∀ i, ∀ᵐ z ∂(volume.restrict Q),
      Tendsto (fun j => fderiv ℝ (mj j) z (0, Pi.single i 1)) atTop (𝓝 (Mx i z))) :
    IsW01pZeroWith p Q (fun z => (m z : ℂ) * h z)
      (fun i z => (Mx i z : ℂ) * h z + (m z : ℂ) * hx i z) := by
  set μ := volume.restrict Q with hμ
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hK : 0 ≤ K := (abs_nonneg _).trans (hmjK 0 0)
  set L₂ := max L' 0 with hL₂
  have hL₂0 : 0 ≤ L₂ := le_max_right _ _
  have hmjL₂ : ∀ j z i, |fderiv ℝ (mj j) z (0, Pi.single i 1)| ≤ L₂ := fun j z i =>
    (hmjL j z i).trans (le_max_left _ _)
  have hmjc : ∀ j, Continuous (mj j) := fun j => (hmjs j).continuous
  have hDmjc : ∀ j i, Continuous fun z => fderiv ℝ (mj j) z (0, Pi.single i 1) := fun j i =>
    ((hmjs j).continuous_fderiv (by simp)).clm_apply continuous_const
  have hmm : AEStronglyMeasurable m μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun j => (hmjc j).aestronglyMeasurable) hmj
  have hMm : ∀ i, AEStronglyMeasurable (Mx i) μ := fun i =>
    aestronglyMeasurable_of_tendsto_ae atTop (fun j => (hDmjc j i).aestronglyMeasurable) (hMj i)
  have hmK : ∀ᵐ z ∂μ, |m z| ≤ K := by
    filter_upwards [hmj] with z hz
    exact le_of_tendsto' ((continuous_abs.tendsto _).comp hz) fun j => hmjK j z
  have hML : ∀ i, ∀ᵐ z ∂μ, |Mx i z| ≤ L₂ := fun i => by
    filter_upwards [hMj i] with z hz
    exact le_of_tendsto' ((continuous_abs.tendsto _).comp hz) fun j => hmjL₂ j z i
  have hF : MemLp (fun z => (m z : ℂ) * h z) p μ := memLp_ofReal_mul hmm hmK hh
  have hFx : ∀ i, MemLp (fun z => (Mx i z : ℂ) * h z + (m z : ℂ) * hx i z) p μ := fun i =>
    (memLp_ofReal_mul (hMm i) (hML i) hh).add (memLp_ofReal_mul hmm hmK (hhx i))
  have hdiff : ∀ j n z i, fderiv ℝ (fun z => (mj j z : ℂ) * φ n z) z (0, Pi.single i 1) =
      (mj j z : ℂ) * fderiv ℝ (φ n) z (0, Pi.single i 1) +
        φ n z * (fderiv ℝ (mj j) z (0, Pi.single i 1) : ℂ) := fun j n z i =>
    fderiv_ofReal_mul_apply ((hmjs j).differentiable (by simp))
      ((hφs n).differentiable (by simp)) z _
  have hA := tendsto_eLpNorm_mul_of_tendsto_zero_ae hp0 hp hh (B := K + K)
    (c := fun j z => mj j z - m z) (fun j => (hmjc j).aestronglyMeasurable.sub hmm)
    (fun j => by
      filter_upwards [hmK] with z hz
      exact (abs_sub _ _).trans (add_le_add (hmjK j z) hz))
    (by filter_upwards [hmj] with z hz; simpa using hz.sub_const (m z))
  have hB := fun i => tendsto_eLpNorm_mul_of_tendsto_zero_ae hp0 hp hh (B := L₂ + L₂)
    (c := fun j z => fderiv ℝ (mj j) z (0, Pi.single i 1) - Mx i z)
    (fun j => (hDmjc j i).aestronglyMeasurable.sub (hMm i))
    (fun j => by
      filter_upwards [hML i] with z hz
      exact (abs_sub _ _).trans (add_le_add (hmjL₂ j z i) hz))
    (by filter_upwards [hMj i] with z hz; simpa using hz.sub_const (Mx i z))
  have hC := fun i => tendsto_eLpNorm_mul_of_tendsto_zero_ae hp0 hp (hhx i) (B := K + K)
    (c := fun j z => mj j z - m z) (fun j => (hmjc j).aestronglyMeasurable.sub hmm)
    (fun j => by
      filter_upwards [hmK] with z hz
      exact (abs_sub _ _).trans (add_le_add (hmjK j z) hz))
    (by filter_upwards [hmj] with z hz; simpa using hz.sub_const (m z))
  have hφh' : ∀ B : ℝ, Tendsto (fun n => ENNReal.ofReal B * eLpNorm (φ n - h) p μ) atTop
      (𝓝 0) := fun B => by
    have h := ENNReal.Tendsto.const_mul hφh (Or.inr (ENNReal.ofReal_ne_top (r := B)))
    rw [mul_zero] at h
    exact h
  have hφhx' : ∀ i, Tendsto (fun n => ENNReal.ofReal K * eLpNorm (fun z =>
      fderiv ℝ (φ n) z (0, Pi.single i 1) - hx i z) p μ) atTop (𝓝 0) := fun i => by
    have h := ENNReal.Tendsto.const_mul (hφhx i) (Or.inr (ENNReal.ofReal_ne_top (r := K)))
    rw [mul_zero] at h
    exact h
  have happrox : ∀ q : ℝ≥0∞, 0 < q → ∃ ψ : ℝ × (Fin d → ℝ) → ℂ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧
      HasCompactSupport ψ ∧ tsupport ψ ⊆ Q ∧
      eLpNorm (ψ - fun z => (m z : ℂ) * h z) p μ ≤ 4 * q ∧
      ∀ i, eLpNorm (fun z => fderiv ℝ ψ z (0, Pi.single i 1) -
        ((Mx i z : ℂ) * h z + (m z : ℂ) * hx i z)) p μ ≤ 4 * q := by
    intro q hq
    obtain ⟨j, hjA, hjB, hjC⟩ := ((ENNReal.tendsto_nhds_zero.1 hA q hq).and
      ((eventually_all.2 fun i => ENNReal.tendsto_nhds_zero.1 (hB i) q hq).and
        (eventually_all.2 fun i => ENNReal.tendsto_nhds_zero.1 (hC i) q hq))).exists
    obtain ⟨n, hn1, hn2, hn3⟩ := ((ENNReal.tendsto_nhds_zero.1 (hφh' K) q hq).and
      ((ENNReal.tendsto_nhds_zero.1 (hφh' L₂) q hq).and
        (eventually_all.2 fun i => ENNReal.tendsto_nhds_zero.1 (hφhx' i) q hq))).exists
    have hmjC : Continuous fun z => (mj j z : ℂ) := Complex.continuous_ofReal.comp (hmjc j)
    have hφn : Continuous (φ n) := (hφs n).continuous
    have hdφ : ∀ i, Continuous fun z => fderiv ℝ (φ n) z (0, Pi.single i 1) := fun i =>
      ((hφs n).continuous_fderiv (by simp)).clm_apply continuous_const
    have hts : tsupport (fun z => (mj j z : ℂ) * φ n z) ⊆ Q :=
      (tsupport_mul_subset_right (f := fun z => (mj j z : ℂ))).trans (hφQ n)
    refine ⟨fun z => (mj j z : ℂ) * φ n z,
      (Complex.ofRealCLM.contDiff.comp (hmjs j)).mul (hφs n), (hφc n).mul_left, hts, ?_,
      fun i => ?_⟩
    · have hsplit : (fun z => (mj j z : ℂ) * φ n z) - (fun z => (m z : ℂ) * h z) =
          (fun z => (mj j z : ℂ) * (φ n z - h z)) +
            fun z => ((mj j z - m z : ℝ) : ℂ) * h z := by
        funext z; simp only [Pi.sub_apply, Pi.add_apply]; push_cast; ring
      rw [hsplit]
      refine (eLpNorm_add_le hp1).trans ?_
      have h1 : eLpNorm (fun z => (mj j z : ℂ) * (φ n z - h z)) p μ ≤ q :=
        (eLpNorm_ofReal_mul_le (f := φ n - h) hK
          (hmjC.aestronglyMeasurable.mul (hφn.aestronglyMeasurable.sub hh.aestronglyMeasurable))
          (ae_of_all _ fun z => hmjK j z)).trans hn1
      calc _ ≤ q + q := add_le_add h1 hjA
        _ ≤ 4 * q := by
            rw [← two_mul]
            exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
    · have hsplit : (fun z => fderiv ℝ (fun z => (mj j z : ℂ) * φ n z) z (0, Pi.single i 1) -
          ((Mx i z : ℂ) * h z + (m z : ℂ) * hx i z)) =
          (fun z => (mj j z : ℂ) * (fderiv ℝ (φ n) z (0, Pi.single i 1) - hx i z)) +
            (fun z => ((mj j z - m z : ℝ) : ℂ) * hx i z) +
            (fun z => (fderiv ℝ (mj j) z (0, Pi.single i 1) : ℂ) * (φ n z - h z)) +
            fun z => ((fderiv ℝ (mj j) z (0, Pi.single i 1) - Mx i z : ℝ) : ℂ) * h z := by
        funext z; simp only [Pi.add_apply, hdiff]; push_cast; ring
      rw [hsplit]
      have e1 : eLpNorm (fun z => (mj j z : ℂ) *
          (fderiv ℝ (φ n) z (0, Pi.single i 1) - hx i z)) p μ ≤ q :=
        (eLpNorm_ofReal_mul_le
          (f := fun z => fderiv ℝ (φ n) z (0, Pi.single i 1) - hx i z) hK
          (hmjC.aestronglyMeasurable.mul
            ((hdφ i).aestronglyMeasurable.sub (hhx i).aestronglyMeasurable))
          (ae_of_all _ fun z => hmjK j z)).trans (hn3 i)
      have e3 : eLpNorm (fun z => (fderiv ℝ (mj j) z (0, Pi.single i 1) : ℂ) *
          (φ n z - h z)) p μ ≤ q :=
        (eLpNorm_ofReal_mul_le (f := φ n - h) hL₂0
          ((Complex.continuous_ofReal.comp (hDmjc j i)).aestronglyMeasurable.mul
            (hφn.aestronglyMeasurable.sub hh.aestronglyMeasurable))
          (ae_of_all _ fun z => hmjL₂ j z i)).trans hn2
      calc _ ≤ eLpNorm ((fun z => (mj j z : ℂ) * (fderiv ℝ (φ n) z (0, Pi.single i 1) -
              hx i z)) + (fun z => ((mj j z - m z : ℝ) : ℂ) * hx i z) +
              fun z => (fderiv ℝ (mj j) z (0, Pi.single i 1) : ℂ) * (φ n z - h z)) p μ +
            eLpNorm (fun z => ((fderiv ℝ (mj j) z (0, Pi.single i 1) - Mx i z : ℝ) : ℂ) *
              h z) p μ := eLpNorm_add_le hp1
        _ ≤ q + q + q + q := by
            gcongr
            · refine (eLpNorm_add_le hp1).trans (add_le_add ?_ e3)
              exact (eLpNorm_add_le hp1).trans (add_le_add e1 (hjC i))
            · exact hjB i
        _ = 4 * q := by ring
  refine isW01pZeroWith_of_approx hF hFx fun ε hε => ?_
  by_cases hεt : ε = ∞
  · obtain ⟨ψ, h1, h2, h3, -, -⟩ := happrox 1 one_pos
    exact ⟨ψ, h1, h2, h3, hεt ▸ le_top, fun i => hεt ▸ le_top⟩
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := happrox (ε / 4) (ENNReal.div_pos hε.ne' (by simp))
  have e : 4 * (ε / 4) = ε := ENNReal.mul_div_cancel (by simp) (by simp)
  exact ⟨ψ, h1, h2, h3, e ▸ h4, fun i => e ▸ h5 i⟩

/-- **Bounded Lipschitz-in-`x` multipliers on `W̊^{0,1}_p(Q)`** (any `Q`, `1 ≤ p < ∞`): for `m`
continuous, `|m| ≤ K`, `L`-Lipschitz in `x` uniformly in `t`, and `h ∈ W̊^{0,1}_p(Q)`, the
product `m h` is in `W̊^{0,1}_p(Q)`. -/
theorem _root_.ReactionDiffusionLib.ParabolicOblique.IsW01pZero.lipschitz_mul
    {Q : Set (ℝ × (Fin d → ℝ))} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {h : ℝ × (Fin d → ℝ) → ℂ} (H : IsW01pZero p Q h) {m : ℝ × (Fin d → ℝ) → ℝ}
    (hm : Continuous m) {K L : ℝ} (hK : ∀ z, |m z| ≤ K) (hL0 : 0 ≤ L)
    (hL : ∀ t (x y : Fin d → ℝ), |m (t, x) - m (t, y)| ≤ L * ‖x - y‖) :
    IsW01pZero p Q fun z => (m z : ℂ) * h z := by
  obtain ⟨hh, hx, φ, hhx, hφ, hc, hcx⟩ := H
  exact (isW01pZeroWith_ofReal_mul_of_approxQ hp1 hp hh hhx (fun n => (hφ n).1)
    (fun n => (hφ n).2.1) (fun n => (hφ n).2.2) hc hcx (mj := lipApprox m)
    (Mx := sliceDeriv m) (K := K) (L' := L) (contDiff_lipApprox hm) (abs_lipApprox_le hK)
    (fun j z i => abs_fderiv_lipApprox_le hm hL0 hL j z i)
    (ae_restrict_of_ae (Eventually.of_forall (tendsto_lipApprox hm)))
    (fun i => ae_restrict_of_ae (ae_tendsto_fderiv_lipApprox hm hL0 hL i))).isW01pZero

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The multiplier `M = χ(x_k) E_ψ m(t, |x_k|, x′)` of the flat lift

For a boundary coefficient `m(t, x′) ∈ M_θ(K, L, H)`, `θ ≥ ½`, on `ℝ × ℝ^n`, a `C²` kernel `ψ`
with `∫ ψ = 1`, and the cut-off `χ = HalfSpaceLift.liftCut` (`χ = 1` near `0`, `χ = 0` for
`|s| ≥ 1`), the multiplier

* `flatMult ψ m k (t, x) = χ(x_k) E_ψ m(t, |x_k|, x′)`

on `ℝ × ℝ^{n+1}` is continuous, bounded and Lipschitz in `x` uniformly in `t`
(`isLipMult_flatMult`), equals `m(t, x′)` on `{x_k = 0}` (`flatMult_of_coord_eq_zero`), and the
weighted derivatives

* `flatMultW ψ m k i = χ′(x_k) δ_{ik} x_k E_ψ m + χ(x_k) (D_i(x_k E_ψ m) − δ_{ik} E_ψ m)`

(`= x_k D_i M` for `x_k ≠ 0`) and `x_k M` are continuous, bounded, Lipschitz in `x` and vanish
on `{x_k = 0}` (`isLipMult_flatMultW`, `flatMultW_of_coord_eq_zero`,
`isLipMult_coord_mul_flatMult`). No `1 / x_k` appears: the weighted derivative is built from
the `C¹` function `x_k E_ψ m` of `BoundaryStraightening.extProd`.

`IsLipMult f K L` packages the hypotheses on a multiplier in `W̊^{0,1}_p`: continuous, `|f| ≤ K`,
`L`-Lipschitz in `x` uniformly in `t`.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008, Chapter 2 (multipliers in `W^{1,2}_p`).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Metric
    ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
open ReactionDiffusionLib.ParabolicOblique.HalfSpaceLift

/-- A real multiplier on `ℝ × ℝ^d`: continuous, `|f| ≤ K`, `L`-Lipschitz in `x` uniformly in
`t`. -/
structure IsLipMult {d : ℕ} (f : ℝ × (Fin d → ℝ) → ℝ) (K L : ℝ) : Prop where
  continuous : Continuous f
  abs_le : ∀ z, |f z| ≤ K
  lip : ∀ t (x y : Fin d → ℝ), |f (t, x) - f (t, y)| ≤ L * ‖x - y‖

namespace IsLipMult

variable {d : ℕ} {f g : ℝ × (Fin d → ℝ) → ℝ} {K L K' L' : ℝ}

theorem nonneg_K (hf : IsLipMult f K L) : 0 ≤ K := (abs_nonneg _).trans (hf.abs_le (0, 0))

theorem const (c : ℝ) : IsLipMult (d := d) (fun _ => c) |c| 0 :=
  ⟨continuous_const, fun _ => le_rfl, fun _ _ _ => by simp⟩

theorem add (hf : IsLipMult f K L) (hg : IsLipMult g K' L') :
    IsLipMult (fun z => f z + g z) (K + K') (L + L') := by
  refine ⟨hf.continuous.add hg.continuous, fun z => (abs_add_le _ _).trans
    (add_le_add (hf.abs_le z) (hg.abs_le z)), fun t x y => ?_⟩
  calc |f (t, x) + g (t, x) - (f (t, y) + g (t, y))|
      = |(f (t, x) - f (t, y)) + (g (t, x) - g (t, y))| := by ring_nf
    _ ≤ L * ‖x - y‖ + L' * ‖x - y‖ := (abs_add_le _ _).trans (add_le_add (hf.lip t x y)
        (hg.lip t x y))
    _ = (L + L') * ‖x - y‖ := by ring

theorem neg (hf : IsLipMult f K L) : IsLipMult (fun z => -f z) K L := by
  refine ⟨hf.continuous.neg, fun z => by rw [abs_neg]; exact hf.abs_le z, fun t x y => ?_⟩
  rw [show -f (t, x) - -f (t, y) = -(f (t, x) - f (t, y)) by ring, abs_neg]
  exact hf.lip t x y

theorem sub (hf : IsLipMult f K L) (hg : IsLipMult g K' L') :
    IsLipMult (fun z => f z - g z) (K + K') (L + L') := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem mul (hf : IsLipMult f K L) (hg : IsLipMult g K' L') :
    IsLipMult (fun z => f z * g z) (K * K') (K * L' + K' * L) := by
  have hK := hf.nonneg_K
  have hK' := hg.nonneg_K
  refine ⟨hf.continuous.mul hg.continuous, fun z => by
    rw [abs_mul]; exact mul_le_mul (hf.abs_le z) (hg.abs_le z) (abs_nonneg _) hK,
    fun t x y => ?_⟩
  have e : f (t, x) * g (t, x) - f (t, y) * g (t, y) =
      f (t, x) * (g (t, x) - g (t, y)) + g (t, y) * (f (t, x) - f (t, y)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have e1 := mul_le_mul (hf.abs_le (t, x)) (hg.lip t x y) (abs_nonneg _) hK
  have e2 := mul_le_mul (hg.abs_le (t, y)) (hf.lip t x y) (abs_nonneg _) hK'
  nlinarith

theorem sum {ι : Type*} (s : Finset ι) {F : ι → ℝ × (Fin d → ℝ) → ℝ} {KF LF : ι → ℝ}
    (hF : ∀ i ∈ s, IsLipMult (F i) (KF i) (LF i)) :
    IsLipMult (fun z => ∑ i ∈ s, F i z) (∑ i ∈ s, KF i) (∑ i ∈ s, LF i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (d := d) 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

/-- A multiplier depending on `x` only through a `C¹` function of one coordinate. -/
theorem of_coord {f f' : ℝ → ℝ} (hf : ∀ s, HasDerivAt f (f' s) s) {B B' : ℝ}
    (hB : ∀ s, |f s| ≤ B) (hB' : ∀ s, |f' s| ≤ B') (k : Fin d) :
    IsLipMult (fun z : ℝ × (Fin d → ℝ) => f (z.2 k)) B B' := by
  refine ⟨(continuous_iff_continuousAt.2 fun s => (hf s).continuousAt).comp
    ((continuous_apply k).comp continuous_snd), fun z => hB _, fun t x y => ?_⟩
  have h := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := f') (C := B') (fun s _ => (hf s).hasDerivWithinAt)
    (fun s _ => by rw [Real.norm_eq_abs]; exact hB' s) (mem_univ (y k)) (mem_univ (x k))
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ ((abs_nonneg _).trans (hB' 0)))
  rw [← Real.norm_eq_abs, ← Pi.sub_apply]
  exact norm_le_pi_norm (x - y) k

end IsLipMult

variable {n : ℕ} {θ K L H : ℝ} {m ψ : ℝ × (Fin n → ℝ) → ℝ}

/-- `E(t, x) = E_ψ m(t, |x_k|, x′)`, `x′ = (x_{k.succAbove j})_j`. -/
noncomputable def flatMoll (ψ m : ℝ × (Fin n → ℝ) → ℝ) (k : Fin (n + 1))
    (z : ℝ × (Fin (n + 1) → ℝ)) : ℝ :=
  scaleMollify ψ m z.1 |z.2 k| (fun j => z.2 (k.succAbove j))

/-- The multiplier `M = χ(x_k) E_ψ m(t, |x_k|, x′)`. -/
noncomputable def flatMult (ψ m : ℝ × (Fin n → ℝ) → ℝ) (k : Fin (n + 1))
    (z : ℝ × (Fin (n + 1) → ℝ)) : ℝ :=
  liftCut (z.2 k) * flatMoll ψ m k z

/-- The weighted derivative `x_k D_i M`, written without `1 / x_k`. -/
noncomputable def flatMultW (ψ m : ℝ × (Fin n → ℝ) → ℝ) (k i : Fin (n + 1))
    (z : ℝ × (Fin (n + 1) → ℝ)) : ℝ :=
  liftCut1 (z.2 k) * (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) k * extProd ψ m (splitMap k z) +
    liftCut (z.2 k) * (extMulCoef ψ m k i z -
      (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) k * flatMoll ψ m k z)

theorem extProd_splitMap (k : Fin (n + 1)) (z : ℝ × (Fin (n + 1) → ℝ)) :
    extProd ψ m (splitMap k z) = z.2 k * flatMoll ψ m k z := rfl

/-- `x_k M = χ(x_k) · (x_k E_ψ m)`. -/
theorem coord_mul_flatMult (k : Fin (n + 1)) (z : ℝ × (Fin (n + 1) → ℝ)) :
    z.2 k * flatMult ψ m k z = liftCut (z.2 k) * extProd ψ m (splitMap k z) := by
  rw [extProd_splitMap, flatMult]; ring

theorem flatMoll_of_coord_eq_zero (hψ1 : ∫ q, ψ q = 1) (k : Fin (n + 1))
    {z : ℝ × (Fin (n + 1) → ℝ)} (hz : z.2 k = 0) :
    flatMoll ψ m k z = m (z.1, fun j => z.2 (k.succAbove j)) := by
  simp [flatMoll, hz, scaleMollify_zero_scale, hψ1]

/-- On the boundary, `M = m`. -/
theorem flatMult_of_coord_eq_zero (hψ1 : ∫ q, ψ q = 1) (k : Fin (n + 1))
    {z : ℝ × (Fin (n + 1) → ℝ)} (hz : z.2 k = 0) :
    flatMult ψ m k z = m (z.1, fun j => z.2 (k.succAbove j)) := by
  rw [flatMult, flatMoll_of_coord_eq_zero hψ1 k hz, hz, liftCut_zero, one_mul]

/-- On the boundary, `D_i(x_k E_ψ m) = δ_{ik} m`. -/
theorem extMulCoef_of_coord_eq_zero (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hψ1 : ∫ q, ψ q = 1) (k i : Fin (n + 1)) {z : ℝ × (Fin (n + 1) → ℝ)} (hz : z.2 k = 0) :
    extMulCoef ψ m k i z =
      (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) k * m (z.1, fun j => z.2 (k.succAbove j)) := by
  simp [extMulCoef, extProdCr, extProdCy, splitMap_apply, hz, scaleMollify_zero_scale, hψ1,
    integral_scaleKernel hψ hψc, mul_comm]

/-- The weighted derivative vanishes on the boundary. -/
theorem flatMultW_of_coord_eq_zero (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hψ1 : ∫ q, ψ q = 1) (k i : Fin (n + 1)) {z : ℝ × (Fin (n + 1) → ℝ)} (hz : z.2 k = 0) :
    flatMultW ψ m k i z = 0 := by
  rw [flatMultW, extMulCoef_of_coord_eq_zero hψ hψc hψ1 k i hz,
    flatMoll_of_coord_eq_zero hψ1 k hz, extProd_splitMap, hz]
  ring

/-- `x_k E_ψ m` along `e_i`: the derivative is `D_i(x_k E_ψ m)` (`extMulCoef`). -/
theorem hasDerivAt_extProd_splitMap_line (hm : IsBoundaryCoeff θ K L H m) (hθ : 0 < θ)
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (hψ1 : ∫ q, ψ q = 1) (k i : Fin (n + 1))
    (z : ℝ × (Fin (n + 1) → ℝ)) :
    HasDerivAt (fun s => extProd ψ m (splitMap k (z.1, Function.update z.2 i s)))
      (extMulCoef ψ m k i z) (z.2 i) := by
  have hF := (hasFDerivAt_extProd hm hθ hψ hψc hψ1 (splitMap k z)).comp z
    (splitMap k).hasFDerivAt
  have hl : HasDerivAt (fun s : ℝ => ((z.1, Function.update z.2 i s) : ℝ × (Fin (n + 1) → ℝ)))
      ((0 : ℝ), (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ)) (z.2 i) :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_update z.2 i (z.2 i))
  have h := hF.comp_hasDerivAt_of_eq (z.2 i) hl (by simp)
  refine h.congr_deriv ?_
  simp [extProdDeriv, extMulCoef, splitMap_apply]

/-- **`D_i M = (x_k D_i M) / x_k`** off the boundary, along every line. -/
theorem hasDerivAt_flatMult_line (hm : IsBoundaryCoeff θ K L H m) (hθ : 0 < θ)
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (hψ1 : ∫ q, ψ q = 1) (k i : Fin (n + 1))
    {z : ℝ × (Fin (n + 1) → ℝ)} (hz : z.2 k ≠ 0) :
    HasDerivAt (fun s => flatMult ψ m k (z.1, Function.update z.2 i s))
      (flatMultW ψ m k i z / z.2 k) (z.2 i) := by
  set e : ℝ := (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) k
  have hc := hasDerivAt_coord_line k i z.2 (z.2 i)
  have hcut := (hasDerivAt_liftCut (z.2 k)).comp_of_eq (z.2 i) hc (by simp)
  have hf := hcut.mul (hasDerivAt_extProd_splitMap_line hm hθ hψ hψc hψ1 k i z)
  have hd := hf.div hc (by simpa using hz)
  have hev : (fun s => flatMult ψ m k (z.1, Function.update z.2 i s)) =ᶠ[𝓝 (z.2 i)]
      fun s => (liftCut ∘ fun s => Function.update z.2 i s k) s *
        extProd ψ m (splitMap k (z.1, Function.update z.2 i s)) / Function.update z.2 i s k := by
    filter_upwards [hc.continuousAt.eventually_ne (by simpa using hz)] with s hs
    rw [extProd_splitMap, flatMult, Function.comp_apply]
    field_simp
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  simp only [Function.update_eq_self, extProd_splitMap, flatMultW, kr, Pi.mul_apply,
    Function.comp_apply, Prod.mk.eta]
  change _ = (liftCut1 (z.2 k) * e * (z.2 k * flatMoll ψ m k z) +
    liftCut (z.2 k) * (extMulCoef ψ m k i z - e * flatMoll ψ m k z)) / z.2 k
  field_simp
  ring

section Bounds

variable (hm : IsBoundaryCoeff θ K L H m) (hθ : 1 / 2 ≤ θ) (hH : 0 ≤ H) (hL : 0 ≤ L)
  (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ)
include hm hθ hH hL hψ hψc

omit hH hL in
theorem continuous_flatMoll (k : Fin (n + 1)) : Continuous (flatMoll ψ m k) := by
  have h := (continuous_scaleMollify hm (by linarith) hψ.continuous hψc).comp
    (by fun_prop : Continuous fun z : ℝ × (Fin (n + 1) → ℝ) =>
      (z.1, |z.2 k|, fun j => z.2 (k.succAbove j)))
  exact h

/-- `E` is bounded, and Lipschitz in `x` on the slab `{|x_k| ≤ 1}`. -/
theorem exists_flatMoll_bound_lip (k : Fin (n + 1)) :
    ∃ B A : ℝ, 0 ≤ B ∧ 0 ≤ A ∧ (∀ z, |flatMoll ψ m k z| ≤ B) ∧
      ∀ t (x x' : Fin (n + 1) → ℝ), |x k| ≤ 1 → |x' k| ≤ 1 →
        |flatMoll ψ m k (t, x) - flatMoll ψ m k (t, x')| ≤ A * dist x x' := by
  have hK : 0 ≤ K := hm.nonneg_K
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  set C₁ := H * (∫ q : ℝ × (Fin n → ℝ), |q.1| ^ θ * |scaleKernel ψ q|) +
    L * ∫ q : ℝ × (Fin n → ℝ), ‖q.2‖ * |scaleKernel ψ q|
  set C₂ := L * ∫ q : ℝ × (Fin n → ℝ), |ψ q|
  have hC₁ : 0 ≤ C₁ := add_nonneg (mul_nonneg hH (integral_nonneg fun _ =>
    mul_nonneg (by positivity) (abs_nonneg _))) (mul_nonneg hL (integral_nonneg fun _ =>
      mul_nonneg (norm_nonneg _) (abs_nonneg _)))
  have hC₂ : 0 ≤ C₂ := mul_nonneg hL (integral_nonneg fun _ => abs_nonneg _)
  refine ⟨K * ∫ q : ℝ × (Fin n → ℝ), |ψ q|, C₁ + C₂,
    mul_nonneg hK (integral_nonneg fun _ => abs_nonneg _), add_nonneg hC₁ hC₂,
    fun z => abs_scaleMollify_le hm hψ.continuous hψc _ _ _, fun t x x' hx hx' => ?_⟩
  have h := abs_scaleMollify_sub_le_lip hm hθ hH hψ1 hψc (abs_nonneg (x k)) hx
    (abs_nonneg (x' k)) hx' t (fun j => x (k.succAbove j)) (fun j => x' (k.succAbove j))
  obtain ⟨h1, h2⟩ := abs_sub_split_le k x x'
  have h3 : |(|x k| - |x' k|)| ≤ dist x x' := (abs_abs_sub_abs_le_abs_sub _ _).trans h1
  refine h.trans ?_
  calc C₁ * |(|x k| - |x' k|)| + C₂ * ‖(fun j => x (k.succAbove j)) -
        fun j => x' (k.succAbove j)‖
      ≤ C₁ * dist x x' + C₂ * dist x x' :=
        add_le_add (mul_le_mul_of_nonneg_left h3 hC₁) (mul_le_mul_of_nonneg_left h2 hC₂)
    _ = (C₁ + C₂) * dist x x' := by ring

omit hm hθ hH hL hψ hψc in
/-- `χ(x_k) b` with `b` bounded and Lipschitz on the slab is a Lipschitz multiplier, for any
`C¹` cut-off `χ` vanishing for `|s| ≥ 1`. -/
theorem isLipMult_cut_mul {c c' : ℝ → ℝ} (hc : ∀ s, HasDerivAt c (c' s) s)
    {Bc Bc' : ℝ} (hBc : ∀ s, |c s| ≤ Bc) (hBc' : ∀ s, |c' s| ≤ Bc')
    (hc0 : ∀ s, 1 < |s| → c s = 0) {b : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hb : Continuous b)
    (k : Fin (n + 1)) {Bb Lb : ℝ} (hBb : 0 ≤ Bb) (hLb : 0 ≤ Lb)
    (hbB : ∀ t (x : Fin (n + 1) → ℝ), |x k| ≤ 1 → |b (t, x)| ≤ Bb)
    (hbL : ∀ t (x x' : Fin (n + 1) → ℝ), |x k| ≤ 1 → |x' k| ≤ 1 →
      |b (t, x) - b (t, x')| ≤ Lb * dist x x') :
    ∃ K' L', IsLipMult (fun z => c (z.2 k) * b z) K' L' := by
  have hcm := IsLipMult.of_coord hc hBc hBc' k (d := n + 1)
  have hBc0 : 0 ≤ Bc := hcm.nonneg_K
  have hBc'0 : 0 ≤ Bc' := (abs_nonneg _).trans (hBc' 0)
  refine ⟨Bc * Bb, Bc' * Bb + Bc * Lb, ⟨hcm.continuous.mul hb, fun z => ?_, fun t x y => ?_⟩⟩
  · by_cases hz : |z.2 k| ≤ 1
    · rw [abs_mul]; exact mul_le_mul (hBc _) (hbB z.1 z.2 hz) (abs_nonneg _) hBc0
    · rw [hc0 _ (not_le.1 hz), zero_mul, abs_zero]; exact mul_nonneg hBc0 hBb
  · have h := lip_mul_of_vanish (X := Fin (n + 1) → ℝ) (a := fun x => c (x k))
      (b := fun x => b (t, x)) (S := {x | |x k| ≤ 1}) hBc0 hBb hBc'0 hLb
      (fun x hx => hc0 _ (not_le.1 hx)) (fun x => hBc _)
      (fun x y => by rw [dist_eq_norm]; exact hcm.lip t x y)
      (fun x hx => hbB t x hx) (fun x hx y hy => hbL t x y hx hy) x y
    rwa [dist_eq_norm] at h

omit hm hθ hH hL hψ hψc in
theorem liftCut_eq_zero_of_one_lt {s : ℝ} (hs : 1 < |s|) : liftCut s = 0 :=
  liftCut_of_one_le_abs hs.le

/-- **`M` is a Lipschitz multiplier.** -/
theorem isLipMult_flatMult (k : Fin (n + 1)) : ∃ K' L', IsLipMult (flatMult ψ m k) K' L' := by
  obtain ⟨B, -, hB⟩ := exists_liftCut_bound
  obtain ⟨Bb, Lb, hBb, hLb, hbB, hbL⟩ := exists_flatMoll_bound_lip hm hθ hH hL hψ hψc k
  exact isLipMult_cut_mul hasDerivAt_liftCut
    (fun s => by rw [abs_of_nonneg (liftCut_nonneg s)]; exact liftCut_le_one s)
    (fun s => (hB s).1) (fun s hs => liftCut_eq_zero_of_one_lt hs)
    (continuous_flatMoll hm hθ hψ hψc k) k hBb hLb (fun t x _ => hbB (t, x)) hbL

omit hH hL in
theorem continuous_extProd_splitMap (k : Fin (n + 1)) :
    Continuous fun z : ℝ × (Fin (n + 1) → ℝ) => extProd ψ m (splitMap k z) := by
  simp only [extProd_splitMap]
  exact ((continuous_apply k).comp continuous_snd).mul (continuous_flatMoll hm hθ hψ hψc k)

/-- **`x_k M` is a Lipschitz multiplier.** -/
theorem isLipMult_coord_mul_flatMult (k : Fin (n + 1)) :
    ∃ K' L', IsLipMult (fun z => z.2 k * flatMult ψ m k z) K' L' := by
  obtain ⟨B, -, hB⟩ := exists_liftCut_bound
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  obtain ⟨Bb, Lb, hBb, hLb, hbB, hbL⟩ := extProd_split_bound_lip hm hθ hH hL hψ1 hψc k
  simp only [coord_mul_flatMult]
  exact isLipMult_cut_mul hasDerivAt_liftCut
    (fun s => by rw [abs_of_nonneg (liftCut_nonneg s)]; exact liftCut_le_one s)
    (fun s => (hB s).1) (fun s hs => liftCut_eq_zero_of_one_lt hs)
    (continuous_extProd_splitMap hm hθ hψ hψc k) k hBb hLb hbB hbL

/-- **The weighted derivative `x_k D_i M` is a Lipschitz multiplier.** -/
theorem isLipMult_flatMultW (k i : Fin (n + 1)) :
    ∃ K' L', IsLipMult (flatMultW ψ m k i) K' L' := by
  have hθ0 : 0 < θ := by linarith
  obtain ⟨B, -, hB⟩ := exists_liftCut_bound
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  set e : ℝ := (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) k
  have he : |e| ≤ 1 := by
    simp only [e, Pi.single_apply]
    split_ifs <;> simp
  -- first term: `χ'(x_k) · (e · x_k E)`
  obtain ⟨Bb, Lb, hBb, hLb, hbB, hbL⟩ := extProd_split_bound_lip hm hθ hH hL hψ1 hψc k
  have hc1 : ∀ s, 1 < |s| → liftCut1 s = 0 := fun s hs => liftCut1_of_one_lt_abs hs
  obtain ⟨K₁, L₁, h₁⟩ := isLipMult_cut_mul hasDerivAt_liftCut1
    (fun s => (hB s).1) (fun s => (hB s).2) hc1
    (b := fun z => e * extProd ψ m (splitMap k z))
    (continuous_const.mul (continuous_extProd_splitMap hm hθ hψ hψc k)) k
    (mul_nonneg zero_le_one hBb) (mul_nonneg zero_le_one hLb)
    (fun t x hx => by
      rw [abs_mul]; exact mul_le_mul he (hbB t x hx) (abs_nonneg _) zero_le_one)
    (fun t x x' hx hx' => by
      rw [← mul_sub, abs_mul, mul_assoc]
      exact mul_le_mul he (hbL t x x' hx hx') (abs_nonneg _) zero_le_one)
  -- second term: `χ(x_k) · (D_i(x_k E) − e E)`
  obtain ⟨BC, AC, hBC, hAC, hCB, hCL⟩ := extMulCoef_bound_lip hm hθ hH hL hψ hψc k i
  obtain ⟨BE, AE, hBE, hAE, hEB, hEL⟩ := exists_flatMoll_bound_lip hm hθ hH hL hψ hψc k
  have hcC : Continuous (extMulCoef ψ m k i) := by
    unfold extMulCoef
    exact ((continuous_extProdCr hm hθ0 hψ1 hψc).comp (splitMap k).continuous).mul
      continuous_const |>.add (((continuous_extProdCy hm hθ0 hL hψ1 hψc).comp
        (splitMap k).continuous).clm_apply continuous_const)
  obtain ⟨K₂, L₂, h₂⟩ := isLipMult_cut_mul hasDerivAt_liftCut
    (fun s => by rw [abs_of_nonneg (liftCut_nonneg s)]; exact liftCut_le_one s)
    (fun s => (hB s).1) (fun s hs => liftCut_eq_zero_of_one_lt hs)
    (b := fun z => extMulCoef ψ m k i z - e * flatMoll ψ m k z)
    (hcC.sub (continuous_const.mul (continuous_flatMoll hm hθ hψ hψc k))) k
    (add_nonneg hBC hBE) (add_nonneg hAC hAE)
    (fun t x hx => by
      refine (abs_sub _ _).trans (add_le_add (hCB t x hx) ?_)
      rw [abs_mul]
      exact (mul_le_mul he (hEB _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
    (fun t x x' hx hx' => by
      have e1 := hCL t x x' hx hx'
      have e2 : |e * flatMoll ψ m k (t, x) - e * flatMoll ψ m k (t, x')| ≤ AE * dist x x' := by
        rw [← mul_sub, abs_mul]
        exact (mul_le_mul he (hEL t x x' hx hx') (abs_nonneg _) zero_le_one).trans_eq
          (one_mul _)
      calc |extMulCoef ψ m k i (t, x) - e * flatMoll ψ m k (t, x) -
            (extMulCoef ψ m k i (t, x') - e * flatMoll ψ m k (t, x'))|
          = |(extMulCoef ψ m k i (t, x) - extMulCoef ψ m k i (t, x')) -
            (e * flatMoll ψ m k (t, x) - e * flatMoll ψ m k (t, x'))| := by ring_nf
        _ ≤ AC * dist x x' + AE * dist x x' := (abs_sub _ _).trans (add_le_add e1 e2)
        _ = (AC + AE) * dist x x' := by ring)
  refine ⟨K₁ + K₂, L₁ + L₂, ?_⟩
  have h := h₁.add h₂
  have hfun : (fun z => liftCut1 (z.2 k) * (e * extProd ψ m (splitMap k z)) +
      liftCut (z.2 k) * (extMulCoef ψ m k i z - e * flatMoll ψ m k z)) =
      flatMultW ψ m k i := by
    funext z; simp only [flatMultW, e]; ring
  rwa [hfun] at h

end Bounds

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## Vanishing Lipschitz multipliers on `Q = {t > T, x_k > 0}`, every `T`

On `Q = {t > T, x_k > 0}`, `T ∈ ℝ ∪ {−∞}`, `1 ≤ p < ∞`, for a multiplier `m` that is
continuous, bounded, Lipschitz in `x` uniformly in `t` (`IsLipMult`) and zero on `{x_k = 0}`:

* `isW01pZero_isLipMult_mul`: `m h ∈ W̊^{0,1}_p(Q)` if `h, D h ∈ L_p(Q)` are limits of `C^∞_c`
  functions with their spatial derivatives (both cases of `T`);
* `isW01pZero_isLipMult_mul_classG`: the same for `h = g ∈ G(Q)`;
* `isW01pZero_mul_of_factor`: if `U = x_k H` a.e. on `Q` with `H` as above and `x_k c = m` on
  `Q`, then `c U ∈ W̊^{0,1}_p(Q)` (a coefficient `c` that may blow up like `1 / x_k`).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008 (the spaces `W̊`, Chapter 2).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
open ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann ReactionDiffusionLib.Krylov
open ReactionDiffusionLib.ParabolicOblique.HalfSpaceLift
open scoped ENNReal

variable {d : ℕ}

/-- **Vanishing Lipschitz multipliers, any `T`.** -/
theorem isW01pZero_isLipMult_mul (k : Fin d) (T : WithBot ℝ) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp : p ≠ ∞) {h : ℝ × (Fin d → ℝ) → ℂ} {hx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hh : MemLp h p (volume.restrict (neumannCyl k T)))
    (hhx : ∀ i, MemLp (hx i) p (volume.restrict (neumannCyl k T)))
    {φ : ℕ → ℝ × (Fin d → ℝ) → ℂ} (hφs : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n))
    (hφc : ∀ n, HasCompactSupport (φ n))
    (hφh : Tendsto (fun n => eLpNorm (φ n - h) p (volume.restrict (neumannCyl k T))) atTop
      (𝓝 0))
    (hφhx : ∀ i, Tendsto (fun n => eLpNorm (fun z => fderiv ℝ (φ n) z (0, Pi.single i 1) -
      hx i z) p (volume.restrict (neumannCyl k T))) atTop (𝓝 0))
    {m : ℝ × (Fin d → ℝ) → ℝ} {K L : ℝ} (hm : IsLipMult m K L)
    (hzero : ∀ t (x : Fin d → ℝ), x k = 0 → m (t, x) = 0) :
    IsW01pZero p (neumannCyl k T) fun z => (m z : ℂ) * h z := by
  have hL : ∀ t (x y : Fin d → ℝ), |m (t, x) - m (t, y)| ≤ max L 0 * ‖x - y‖ := fun t x y =>
    (hm.lip t x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  induction T using WithBot.recBotCoe with
  | bot =>
    simp only [HalfSpaceOblique.neumannCyl_bot] at *
    exact isW01pZero_lipschitz_mul k hp1 hp hh hhx hφs hφc hφh hφhx hm.continuous hm.abs_le
      (le_max_right _ _) hL hzero
  | coe T =>
    exact isW01pZero_lipschitz_mul_neumannCyl k T hp1 hp hh hhx hφs hφc hφh hφhx hm.continuous
      hm.abs_le (le_max_right _ _) hL hzero

/-- **Vanishing Lipschitz multipliers of class-`G` data.** -/
theorem isW01pZero_isLipMult_mul_classG (k : Fin d) (T : WithBot ℝ) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp : p ≠ ∞) {g gt : ℝ × (Fin d → ℝ) → ℂ} {gx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hG : IsLiftClassG p (neumannCyl k T) g gt gx) {m : ℝ × (Fin d → ℝ) → ℝ} {K L : ℝ}
    (hm : IsLipMult m K L) (hzero : ∀ t (x : Fin d → ℝ), x k = 0 → m (t, x) = 0) :
    IsW01pZero p (neumannCyl k T) fun z => (m z : ℂ) * g z := by
  obtain ⟨gs, hgs, h0, -, hX⟩ := IsLiftClassG.exists_smooth_compact hp1 hp hG
  exact isW01pZero_isLipMult_mul k T hp1 hp hG.1 hG.2.2.1 (fun n => (hgs n).1)
    (fun n => (hgs n).2) h0 (fun i => hX i) hm hzero

/-- **A coefficient of order `1 / x_k` times a factored function.** If `U = x_k H` a.e. on `Q`,
`H` is as in `isW01pZero_isLipMult_mul`, and `x_k c = m` on `Q` with `m` a Lipschitz multiplier
vanishing on `{x_k = 0}`, then `c U ∈ W̊^{0,1}_p(Q)`. -/
theorem isW01pZero_mul_of_factor (k : Fin d) (T : WithBot ℝ) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp : p ≠ ∞) {U H : ℝ × (Fin d → ℝ) → ℂ} {Hx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hH : MemLp H p (volume.restrict (neumannCyl k T)))
    (hHx : ∀ i, MemLp (Hx i) p (volume.restrict (neumannCyl k T)))
    (hU : U =ᵐ[volume.restrict (neumannCyl k T)] fun z => (z.2 k : ℂ) * H z)
    {φ : ℕ → ℝ × (Fin d → ℝ) → ℂ} (hφs : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n))
    (hφc : ∀ n, HasCompactSupport (φ n))
    (hφh : Tendsto (fun n => eLpNorm (φ n - H) p (volume.restrict (neumannCyl k T))) atTop
      (𝓝 0))
    (hφhx : ∀ i, Tendsto (fun n => eLpNorm (fun z => fderiv ℝ (φ n) z (0, Pi.single i 1) -
      Hx i z) p (volume.restrict (neumannCyl k T))) atTop (𝓝 0))
    {m c : ℝ × (Fin d → ℝ) → ℝ} {K L : ℝ} (hm : IsLipMult m K L)
    (hzero : ∀ t (x : Fin d → ℝ), x k = 0 → m (t, x) = 0)
    (hc : ∀ z ∈ neumannCyl k T, z.2 k * c z = m z) :
    IsW01pZero p (neumannCyl k T) fun z => (c z : ℂ) * U z := by
  refine (isW01pZero_isLipMult_mul k T hp1 hp hH hHx hφs hφc hφh hφhx hm hzero).congr_ae ?_
  filter_upwards [hU, ae_restrict_mem (measurableSet_neumannCyl k T)] with z hz hzQ
  rw [hz, ← hc z hzQ]
  push_cast
  ring

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The flat boundary expression of a product `M w`

Let `w` be a lift with `D_k w − G ∈ W̊^{0,1}_p(Q)` and `D_j w ∈ W̊^{0,1}_p(Q)` for `j ≠ k`, and
`v = M w` for a real multiplier `M` with spatial derivatives `M_i` (so `D_i v = M_i w + M D_i w`).
For coefficients `F_i`, `γ'`:
`Σ_i F_i D_i v + γ' v − G = F_k M (D_k w − G) + Σ_{j ≠ k} F_j M D_j w + R`,
`R = (F_k M − 1) G + (Σ_i F_i M_i + γ' M) w`.
`isW01pZero_flatBoundary_of_decomp`: if the products `F_i M` agree a.e. on `Q` with continuous
bounded multipliers that are Lipschitz in `x` (uniformly in `t`), and `R ∈ W̊^{0,1}_p(Q)`, then
`Σ_i F_i D_i v + γ' v − G ∈ W̊^{0,1}_p(Q)` (the first two terms by `IsW01pZero.lipschitz_mul`).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §8.5 and Lemma 9.3.1 (the spaces `W̊^{0,1}_p` of boundary data; the lift of boundary data).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set
open scoped ENNReal

variable {d : ℕ}

/-- Finite sums of `W̊^{0,1}_p(Q)` functions. -/
theorem isW01pZero_finset_sum {ι : Type*} {p : ℝ≥0∞} {Q : Set (ℝ × (Fin d → ℝ))}
    (s : Finset ι) {f : ι → ℝ × (Fin d → ℝ) → ℂ} (hf : ∀ i ∈ s, IsW01pZero p Q (f i)) :
    IsW01pZero p Q fun z => ∑ i ∈ s, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    convert isW01pZero_zero p Q using 1
    funext z
    simp
  | insert a s ha ih =>
    have h := (hf a (Finset.mem_insert_self a s)).add'
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    convert h using 1
    funext z
    simp [Finset.sum_insert ha]

/-- **The flat boundary expression of `v = M w`.** -/
theorem isW01pZero_flatBoundary_of_decomp {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {Q : Set (ℝ × (Fin d → ℝ))} {k : Fin d} {F : Fin d → ℝ × (Fin d → ℝ) → ℝ}
    {γ' M : ℝ × (Fin d → ℝ) → ℝ} {Mx : Fin d → ℝ × (Fin d → ℝ) → ℝ}
    {w G : ℝ × (Fin d → ℝ) → ℂ} {wx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hwk : IsW01pZero p Q fun z => wx k z - G z)
    (hwj : ∀ j, j ≠ k → IsW01pZero p Q (wx j))
    {a : Fin d → ℝ × (Fin d → ℝ) → ℝ} (ha : ∀ i, Continuous (a i)) {Ka La : ℝ}
    (haK : ∀ i z, |a i z| ≤ Ka) (haL0 : 0 ≤ La)
    (haL : ∀ i t (x y : Fin d → ℝ), |a i (t, x) - a i (t, y)| ≤ La * ‖x - y‖)
    (haF : ∀ i, ∀ᵐ z ∂(volume.restrict Q), a i z = F i z * M z)
    (hR : IsW01pZero p Q fun z => ((F k z * M z - 1 : ℝ) : ℂ) * G z +
      ((∑ i, F i z * Mx i z + γ' z * M z : ℝ) : ℂ) * w z) :
    IsW01pZero p Q fun z => ∑ i, (F i z : ℂ) * ((Mx i z : ℂ) * w z + (M z : ℂ) * wx i z) +
      (γ' z : ℂ) * ((M z : ℂ) * w z) - G z := by
  classical
  set wx' : Fin d → ℝ × (Fin d → ℝ) → ℂ := fun i => if i = k then 0 else wx i with hwx'
  have hw' : ∀ i, IsW01pZero p Q (wx' i) := fun i => by
    by_cases hi : i = k
    · simpa [hwx', hi] using isW01pZero_zero p Q
    · simpa [hwx', hi] using hwj i hi
  have h1 := hwk.lipschitz_mul hp1 hp (ha k) (haK k) haL0 (haL k)
  have h4 := isW01pZero_finset_sum (p := p) (Q := Q) Finset.univ
    (f := fun i z => (a i z : ℂ) * wx' i z) fun i _ =>
      (hw' i).lipschitz_mul hp1 hp (ha i) (haK i) haL0 (haL i)
  refine ((h1.add' h4).add' hR).congr_ae ?_
  filter_upwards [ae_all_iff.2 haF] with z hz
  simp only [Pi.add_apply, hz]
  have hs : ∀ f : Fin d → ℂ, ∑ i, f i = f k + ∑ i ∈ Finset.univ.erase k, f i := fun f =>
    (Finset.add_sum_erase _ _ (Finset.mem_univ k)).symm
  have he : ∑ i ∈ Finset.univ.erase k, ((F i z * M z : ℝ) : ℂ) * wx' i z =
      ∑ i ∈ Finset.univ.erase k, ((F i z * M z : ℝ) : ℂ) * wx i z :=
    Finset.sum_congr rfl fun i hi => by simp [hwx', Finset.ne_of_mem_erase hi]
  rw [hs (fun i => ((F i z * M z : ℝ) : ℂ) * wx' i z), he]
  rw [hs (fun i => (F i z : ℂ) * ((Mx i z : ℂ) * w z + (M z : ℂ) * wx i z))]
  simp only [hwx', ↓reduceIte, Pi.zero_apply, mul_zero]
  have e2 : ∑ i ∈ Finset.univ.erase k, (F i z : ℂ) * ((Mx i z : ℂ) * w z + (M z : ℂ) * wx i z) =
      ∑ i ∈ Finset.univ.erase k, ((F i z * M z : ℝ) : ℂ) * wx i z +
        (∑ i ∈ Finset.univ.erase k, (F i z : ℂ) * (Mx i z : ℂ)) * w z := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring
  have e3 : ((∑ i, F i z * Mx i z + γ' z * M z : ℝ) : ℂ) =
      (F k z : ℂ) * (Mx k z : ℂ) + ∑ i ∈ Finset.univ.erase k, (F i z : ℂ) * (Mx i z : ℂ) +
        (γ' z : ℂ) * (M z : ℂ) := by
    push_cast
    rw [hs (fun i => (F i z : ℂ) * (Mx i z : ℂ))]
  rw [e2, e3]
  push_cast
  ring

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The localised reciprocal of an oblique coefficient

For a coefficient `F(t, y′)` with `|F| ≥ c > 0`, Lipschitz in `y′` and `θ`-Hölder in
`t` on a set `S`, and a cut-off `0 ≤ χ ≤ 1`, Lipschitz, vanishing off `S`, the blend
`χ / F` (`Flatten.blend χ F⁻¹ 0`) is a boundary coefficient on `ℝ × E`
(`isBoundaryCoeff_blend_inv`), and `F · (χ / F) = 1` where `χ = 1` (`mul_blend_inv_eq_one`).
In the flat lift it is the boundary value of the multiplier `M`, so that the boundary term
`F_0 M − 1` vanishes on the support of the data.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
    ReactionDiffusionLib.ParabolicOblique.Flatten
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E]

/-- **`χ / F` is a boundary coefficient.** -/
theorem isBoundaryCoeff_blend_inv {χ : E → ℝ} (hχ0 : ∀ y, 0 ≤ χ y) (hχ1 : ∀ y, χ y ≤ 1)
    {Lχ : ℝ≥0} (hχL : LipschitzWith Lχ χ) {S : Set E} (hχS : ∀ y ∉ S, χ y = 0)
    {F : ℝ × E → ℝ} {c θ L H : ℝ} (hc : 0 < c) (hL0 : 0 ≤ L) (hH0 : 0 ≤ H)
    (hFc : ∀ t, ∀ y ∈ S, c ≤ |F (t, y)|)
    (hFL : ∀ t, ∀ y ∈ S, ∀ y' ∈ S, |F (t, y) - F (t, y')| ≤ L * ‖y - y'‖)
    (hFH : ∀ t t', ∀ y ∈ S, |F (t, y) - F (t', y)| ≤ H * |t - t'| ^ θ) :
    IsBoundaryCoeff θ (c⁻¹ + |(0 : ℝ)|) (L / c ^ 2 + (c⁻¹ + |(0 : ℝ)|) * Lχ) (H / c ^ 2)
      (blend χ (fun q => (F q)⁻¹) 0) := by
  have hc2 : 0 < c ^ 2 := by positivity
  have hF0 : ∀ t, ∀ y ∈ S, F (t, y) ≠ 0 := fun t y hy h => by
    have := hFc t y hy; rw [h, abs_zero] at this; linarith
  -- `|1/a − 1/b| = |a − b| / |a b| ≤ |a − b| / c²`
  have hinv : ∀ a b : ℝ, c ≤ |a| → c ≤ |b| → |a⁻¹ - b⁻¹| ≤ |a - b| / c ^ 2 := fun a b ha hb => by
    have ha0 : a ≠ 0 := fun h => by rw [h, abs_zero] at ha; linarith
    have hb0 : b ≠ 0 := fun h => by rw [h, abs_zero] at hb; linarith
    rw [inv_sub_inv ha0 hb0, abs_div, abs_mul, abs_sub_comm b a]
    refine div_le_div_of_nonneg_left (abs_nonneg _) hc2 ?_
    rw [sq]
    exact mul_le_mul ha hb hc.le (abs_nonneg _)
  refine isBoundaryCoeff_blend hχ0 hχ1 hχL hχS (inv_nonneg.2 hc.le)
    (div_nonneg hL0 hc2.le) (div_nonneg hH0 hc2.le) (fun t y hy => ?_)
    (fun t y hy y' hy' => ?_) (fun t t' y hy => ?_)
  · rw [abs_inv]
    exact inv_anti₀ hc (hFc t y hy)
  · refine (hinv _ _ (hFc t y hy) (hFc t y' hy')).trans ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hFL t y hy y' hy') hc2.le
  · refine (hinv _ _ (hFc t y hy) (hFc t' y hy)).trans ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hFH t t' y hy) hc2.le

omit [NormedAddCommGroup E] in
/-- Where `χ = 1`: `F · (χ / F) = 1`. -/
theorem mul_blend_inv_eq_one {χ : E → ℝ} {F : ℝ × E → ℝ} {q : ℝ × E} (hχ : χ q.2 = 1)
    (hF : F q ≠ 0) : F q * blend χ (fun q => (F q)⁻¹) 0 q = 1 := by
  rw [blend_eq_of_mem hχ]
  exact mul_inv_cancel₀ hF

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## Transport from flat coordinates back to the original domain

Let `Φ` be a global `C^{1,1}` antilipschitz map (in the application: the inverse chart
`curved → flat` of a flattening chart pair) and `U ⊆ ℝ^d` an open set over which `Φ` maps the
target cylinder `N` into the source cylinder `Q` (`(t, x) ∈ N ↔ (t, Φ x) ∈ Q` for `x ∈ U`).
For functions whose transported version vanishes for `x` outside a compact `S ⊆ U`:
* `IsW01pZero.comp_flatU`: `h ∈ W̊^{0,1}_p(Q)` implies `h ∘ Φ ∈ W̊^{0,1}_p(N)` (change of
  variables, then a smooth spatial cut-off equal to `1` near `S` with support in `U`);
* `isW12pSobolev_reverse_flat`: for `v ∈ W^{1,2}_p({t > T, x_k > 0})` and a `C²` cut-off `φ`
  with bounded derivatives vanishing for `x ∉ S`, the product `(v ∘ Φ) φ`, extended by zero
  outside `ℝ × U`, lies in `W^{1,2}_p(N)` with the chain-rule and Leibniz derivatives.
Auxiliary: `exists_cutoff_nhds_compact` (a smooth cut-off with compact support in `U`, equal to
`1` on a neighbourhood of `S`), `isW12pSobolev_zext_mul_bdd` (zero extension with a bounded
cut-off that need not have compact support in time).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  Definition 2.2.1 and §2.4 (multiplication by smooth functions, change of variables).
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, Section 6.2 (boundary flattening).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Function Metric ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal NNReal

variable {d : ℕ}

/-- A smooth cut-off with compact support in the open set `U`, equal to `1` on an open
neighbourhood `V` of the compact set `S ⊆ U`. -/
theorem exists_cutoff_nhds_compact {U S : Set (Fin d → ℝ)} (hU : IsOpen U) (hS : IsCompact S)
    (hSU : S ⊆ U) :
    ∃ ζ : (Fin d → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) ζ ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ U ∧
      (∀ y, ζ y ∈ Icc (0 : ℝ) 1) ∧ ∃ V : Set (Fin d → ℝ), IsOpen V ∧ S ⊆ V ∧ ∀ y ∈ V, ζ y = 1 := by
  obtain ⟨V₁, hV₁o, hSV₁, hV₁U, hV₁c⟩ := exists_open_between_and_isCompact_closure hS hU hSU
  obtain ⟨V₂, hV₂o, hV₁V₂, hV₂U, hV₂c⟩ :=
    exists_open_between_and_isCompact_closure hV₁c hU hV₁U
  obtain ⟨f, hf, hfr, hfsupp, hf1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hV₂o isClosed_closure hV₁V₂
  have hts : tsupport f = closure V₂ := by rw [tsupport, hfsupp]
  refine ⟨f, hf, ?_, hts ▸ hV₂U, fun y => hfr (mem_range_self y), V₁, hV₁o, hSV₁,
    fun y hy => (hf1 y).1 (subset_closure hy)⟩
  rw [HasCompactSupport, hts]
  exact hV₂c

/-- **`W̊` through a chart over an open set.** If `h ∈ W̊(Q)`, the global `C^{1,1}`
antilipschitz map `Ψ` satisfies `(t, Ψ y) ∈ Q ↔ (t, y) ∈ N` for `y ∈ U` (open), and
`h(t, Ψ y) = 0` for `y` outside a compact `S ⊆ U`, then `h ∘ Ψ ∈ W̊(N)`. -/
theorem IsW01pZero.comp_flatU {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {N Q : Set (ℝ × (Fin d → ℝ))} (hQ : IsOpen Q) {h : ℝ × (Fin d → ℝ) → ℂ}
    (hh : IsW01pZero p Q h) {Ψ : (Fin d → ℝ) → Fin d → ℝ}
    {DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {K L : ℝ≥0} {M : ℝ}
    (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y) (hDΨ : LipschitzWith K DΨ) (hM : ∀ y, ‖DΨ y‖ ≤ M)
    (hanti : AntilipschitzWith L Ψ) {U S : Set (Fin d → ℝ)} (hU : IsOpen U) (hS : IsCompact S)
    (hSU : S ⊆ U) (hflat : ∀ t, ∀ y ∈ U, (t, Ψ y) ∈ Q ↔ (t, y) ∈ N)
    (hsupp : ∀ t y, y ∉ S → h (t, Ψ y) = 0) :
    IsW01pZero p N fun z => h (spaceMap Ψ z) := by
  have hg := ChangeOfVariables.IsW01pZero.comp_spaceMap hp1 hp hQ hh hΨ hDΨ hM hanti
  obtain ⟨ζ, hζs, hζc, hζU, -, V, -, hSV, hζ1⟩ := exists_cutoff_nhds_compact hU hS hSU
  have hQQ : spaceMap Ψ ⁻¹' Q ∩ {z | z.2 ∈ tsupport ζ} = N ∩ {z | z.2 ∈ tsupport ζ} := by
    ext z
    simp only [mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(hflat z.1 z.2 (hζU h2)).1 h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(hflat z.1 z.2 (hζU h2)).2 h1, h2⟩
  have H := Flatten.IsW01pZero.mul_spatial_transfer hp1 hg hζs hζc hQQ
  have e : (fun z => (ζ z.2 : ℂ) * h (spaceMap Ψ z)) = fun z => h (spaceMap Ψ z) := by
    funext z
    by_cases hz : z.2 ∈ S
    · rw [hζ1 _ (hSV hz)]; simp
    · have := hsupp z.1 z.2 hz
      simp only [spaceMap, this, mul_zero]
  rw [e] at H
  exact H

/-- A bounded multiplier preserves `L_p` convergence. -/
theorem tendsto_eLpNorm_mul_ofReal_of_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} {f : ℕ → α → ℂ} {g : α → ℂ} (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hg : AEStronglyMeasurable g μ)
    (h : Tendsto (fun n => eLpNorm (f n - g) p μ) atTop (𝓝 0)) {ψ : α → ℝ}
    (hψ : AEStronglyMeasurable ψ μ) {B : ℝ} (hB : 0 ≤ B) (hψB : ∀ z, |ψ z| ≤ B) :
    Tendsto (fun n => eLpNorm ((fun z => f n z * ψ z) - fun z => g z * ψ z) p μ) atTop
      (𝓝 0) := by
  have hle : ∀ n, eLpNorm ((fun z => f n z * ψ z) - fun z => g z * ψ z) p μ ≤
      ENNReal.ofReal B * eLpNorm (f n - g) p μ := by
    intro n
    have e : ((fun z => f n z * ψ z) - fun z => g z * ψ z) =
        fun z => (ψ z : ℂ) * (f n - g) z := by
      funext z; simp only [Pi.sub_apply]; ring
    rw [e]
    exact BoundaryStraightening.eLpNorm_ofReal_mul_le hB
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable hψ).mul ((hf n).sub hg))
      (Eventually.of_forall hψB)
  have hlim : Tendsto (fun n => ENNReal.ofReal B * eLpNorm (f n - g) p μ) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul h (Or.inr ENNReal.ofReal_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le) hle

/-- A bounded multiplier preserves `L_p`. -/
theorem memLp_mul_ofReal_of_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} {g : α → ℂ} (hg : MemLp g p μ) {ψ : α → ℝ} (hψ : AEStronglyMeasurable ψ μ)
    {B : ℝ} (hψB : ∀ z, |ψ z| ≤ B) : MemLp (fun z => g z * ψ z) p μ := by
  have e : (fun z => g z * ψ z) = fun z => (ψ z : ℂ) * g z := by funext z; ring
  rw [e]
  exact BoundaryStraightening.memLp_ofReal_mul hψ (Eventually.of_forall hψB) hg

/-- **Zero extension with a bounded cut-off.** As `isW12pSobolev_zext_mul`, for a `C²` cut-off
`φ` with bounded derivatives whose spatial support lies in the compact `K ⊆ U`; no compact
support in time is needed. -/
theorem isW12pSobolev_zext_mul_bdd {p : ℝ≥0∞} {H : Set (ℝ × (Fin d → ℝ))}
    {U K : Set (Fin d → ℝ)} (hH : IsOpen H) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p (H ∩ spCyl U) u ut ux uxx) {φ : ℝ × (Fin d → ℝ) → ℝ}
    (hφ : IsC2Bdd φ) (hφK : ∀ z, z.2 ∉ K → φ z = 0) :
    IsW12pSobolev p H (Assembly.zext U fun z => u z * φ z)
      (Assembly.zext U fun z => ut z * φ z + u z * dT φ z)
      (fun i => Assembly.zext U fun z => ux i z * φ z + u z * dX φ i z)
      (fun i j => Assembly.zext U fun z => uxx i j z * φ z + ux i z * dX φ j z +
        (ux j z * dX φ i z + u z * dXX φ i j z)) := by
  have hUm : MeasurableSet U := hU.measurableSet
  set μ := volume.restrict (H ∩ spCyl U) with hμ
  -- the cut-off and its derivatives are continuous and bounded
  have hc0 : Continuous φ := hφ.1.continuous
  have hct : Continuous (dT φ) := hφ.continuous_dT
  have hcx : ∀ i, Continuous (dX φ i) := fun i => (hφ.differentiable_dX i).continuous
  have hcxx := hφ.continuous_dXX
  have hφ' : IsC2Bdd φ := hφ
  obtain ⟨-, hb0, hbt, hbx, hbxx⟩ := hφ
  have Bd : ∀ {ψ : ℝ × (Fin d → ℝ) → ℝ}, (∃ C, ∀ z, |ψ z| ≤ C) →
      ∃ C, 0 ≤ C ∧ ∀ z, |ψ z| ≤ C := fun ⟨C, hC⟩ =>
    ⟨C, (abs_nonneg _).trans (hC 0), hC⟩
  have M : ∀ {g : ℝ × (Fin d → ℝ) → ℂ}, MemLp g p μ → ∀ {ψ : ℝ × (Fin d → ℝ) → ℝ},
      Continuous ψ → (∃ C, ∀ z, |ψ z| ≤ C) → MemLp (fun z => g z * ψ z) p μ :=
    fun hg _ hψ ⟨_, hC⟩ => memLp_mul_ofReal_of_bdd hg hψ.aestronglyMeasurable hC
  have T : ∀ {f : ℕ → ℝ × (Fin d → ℝ) → ℂ} {g : ℝ × (Fin d → ℝ) → ℂ},
      (∀ n, MemLp (f n) p μ) → MemLp g p μ →
      Tendsto (fun n => eLpNorm (f n - g) p μ) atTop (𝓝 0) →
      ∀ {ψ : ℝ × (Fin d → ℝ) → ℝ}, Continuous ψ → (∃ C, ∀ z, |ψ z| ≤ C) →
        Tendsto (fun n => eLpNorm ((fun z => f n z * ψ z) - fun z => g z * ψ z) p μ) atTop
          (𝓝 0) := fun hf hg h _ hψ hb => by
    obtain ⟨C, hC0, hC⟩ := Bd hb
    exact tendsto_eLpNorm_mul_ofReal_of_bdd (fun n => (hf n).aestronglyMeasurable)
      hg.aestronglyMeasurable h hψ.aestronglyMeasurable hC0 hC
  obtain ⟨hu1, hu2, hu3, hu4, v, vt, vx, vxx, hv, hvL, c1, c2, c3, c4⟩ := hu
  have hZ : ∀ {f : ℕ → ℝ × (Fin d → ℝ) → ℂ} {g : ℝ × (Fin d → ℝ) → ℂ},
      Tendsto (fun n => eLpNorm (f n - g) p μ) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm (Assembly.zext U (f n) - Assembly.zext U g) p
        (volume.restrict H)) atTop (𝓝 0) := fun h => by
    simpa only [zext_sub, eLpNorm_zext hUm] using h
  have Z : ∀ {g : ℝ × (Fin d → ℝ) → ℂ}, MemLp g p μ →
      MemLp (Assembly.zext U g) p (volume.restrict H) := fun h => (memLp_zext_iff hUm _ _).2 h
  refine ⟨Z (M hu1 hc0 hb0), Z ((M hu2 hc0 hb0).add (M hu1 hct hbt)),
    fun i => Z ((M (hu3 i) hc0 hb0).add (M hu1 (hcx i) (hbx i))),
    fun i j => Z (((M (hu4 i j) hc0 hb0).add (M (hu3 i) (hcx j) (hbx j))).add
      ((M (hu3 j) (hcx i) (hbx i)).add (M hu1 (hcxx i j) (hbxx i j)))),
    fun n => Assembly.zext U (fun z => v n z * φ z),
    fun n => Assembly.zext U (fun z => vt n z * φ z + v n z * dT φ z),
    fun n i => Assembly.zext U (fun z => vx n i z * φ z + v n z * dX φ i z),
    fun n i j => Assembly.zext U (fun z => vxx n i j z * φ z + vx n i z * dX φ j z +
      (vx n j z * dX φ i z + v n z * dXX φ i j z)),
    fun n => IsC12BarWitness.zext hH hU hK hKU ((hv n).mul_smooth hφ') (fun z hz => ?_),
    fun n => ?_, hZ (T (fun n => (hvL n).1) hu1 c1 hc0 hb0), hZ ?_, fun i => hZ ?_,
    fun i j => hZ ?_⟩
  · obtain ⟨e1, e2, e3⟩ := derivs_eq_zero_of_notMem hK hφK hz
    simp [hφK z hz, e1, e2, e3]
  · obtain ⟨l1', l2', l3', l4'⟩ := hvL n
    exact ⟨Z (M l1' hc0 hb0), Z ((M l2' hc0 hb0).add (M l1' hct hbt)),
      fun i => Z ((M (l3' i) hc0 hb0).add (M l1' (hcx i) (hbx i))),
      fun i j => Z (((M (l4' i j) hc0 hb0).add (M (l3' i) (hcx j) (hbx j))).add
        ((M (l3' j) (hcx i) (hbx i)).add (M l1' (hcxx i j) (hbxx i j))))⟩
  · exact tendsto_eLpNorm_add_sub_add (T (fun n => (hvL n).2.1) hu2 c2 hc0 hb0)
      (T (fun n => (hvL n).1) hu1 c1 hct hbt)
  · exact tendsto_eLpNorm_add_sub_add (T (fun n => (hvL n).2.2.1 i) (hu3 i) (c3 i) hc0 hb0)
      (T (fun n => (hvL n).1) hu1 c1 (hcx i) (hbx i))
  · exact tendsto_eLpNorm_add_sub_add (tendsto_eLpNorm_add_sub_add
      (T (fun n => (hvL n).2.2.2 i j) (hu4 i j) (c4 i j) hc0 hb0)
      (T (fun n => (hvL n).2.2.1 i) (hu3 i) (c3 i) (hcx j) (hbx j)))
      (tendsto_eLpNorm_add_sub_add (T (fun n => (hvL n).2.2.1 j) (hu3 j) (c3 j) (hcx i) (hbx i))
        (T (fun n => (hvL n).1) hu1 c1 (hcxx i j) (hbxx i j)))

/-- **`W^{1,2}_p` back from the half-space.** For `v ∈ W^{1,2}_p({t > T, x_k > 0})`, a global
`C^{1,1}` antilipschitz `Φ` mapping `N ∩ (ℝ × U)` into the half-space cylinder, and a `C²`
cut-off `φ` with bounded derivatives vanishing for `x ∉ S` (`S ⊆ U` compact), the function
`(v ∘ Φ) φ`, extended by zero outside `ℝ × U`, lies in `W^{1,2}_p(N)`. -/
theorem isW12pSobolev_reverse_flat {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {k : Fin d}
    {T : WithBot ℝ} {v vt : ℝ × (Fin d → ℝ) → ℂ} {vx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hv : IsW12pSobolev p (neumannCyl k T) v vt vx vxx) {Φ : (Fin d → ℝ) → Fin d → ℝ}
    {DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {K L : ℝ≥0} {M : ℝ}
    (hΦ : ∀ x, HasFDerivAt Φ (DΦ x) x) (hDΦ : LipschitzWith K DΦ) (hM : ∀ x, ‖DΦ x‖ ≤ M)
    (hanti : AntilipschitzWith L Φ) {N : Set (ℝ × (Fin d → ℝ))} (hN : IsOpen N)
    {U S : Set (Fin d → ℝ)} (hU : IsOpen U) (hS : IsCompact S) (hSU : S ⊆ U)
    (hflat : ∀ t, ∀ x ∈ U, (t, x) ∈ N → (t, Φ x) ∈ neumannCyl k T)
    {φ : ℝ × (Fin d → ℝ) → ℝ} (hφ : IsC2Bdd φ) (hφS : ∀ z, z.2 ∉ S → φ z = 0) :
    IsW12pSobolev p N (Assembly.zext U fun z => v (spaceMap Φ z) * φ z)
      (Assembly.zext U fun z => chainDT vt Φ z * φ z + v (spaceMap Φ z) * dT φ z)
      (fun i => Assembly.zext U fun z => chainDX vx Φ DΦ i z * φ z +
        v (spaceMap Φ z) * dX φ i z)
      (fun i j => Assembly.zext U fun z => chainDXX vx vxx Φ DΦ i j z * φ z +
        chainDX vx Φ DΦ i z * dX φ j z + (chainDX vx Φ DΦ j z * dX φ i z +
          v (spaceMap Φ z) * dXX φ i j z)) := by
  have h1 := ChangeOfVariables.IsW12pSobolev.comp_spaceMap hp1 hp
    (measurableSet_neumannCyl k T) hv (hasSmoothW12pApprox_neumannCyl_all hp1 hp T hv) hΦ hDΦ
    hM hanti
  have h2 := isW12pSobolev_mono h1 (Ω' := N ∩ spCyl U) fun z hz => hflat z.1 z.2 hz.2 hz.1
  exact isW12pSobolev_zext_mul_bdd hN hU hS hSU h2 hφ hφS

end ReactionDiffusionLib.ParabolicOblique.Assembly

end
