/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import ReactionDiffusionLib.Krylov.Internal.Ch02.Translation
public import ReactionDiffusionLib.Krylov.Internal.Ch04d.Prod
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.FunctionSpaces
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.BoundaryCoeffRegularity
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Solvability
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.FiniteTime
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.InteriorEstimate
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Regulariser.LatticePartition
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceNeumann.Neumann
public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.DensityW1
public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.LipschitzApprox

/-!
# Interior pieces of the regulariser

Products with cut-off Lipschitz factors in `W̊^{0,1}_p`, the boundary condition of an interior
piece, and the interior pieces of the lattice regulariser.

Sections, in dependency order (each keeps its own docstring, `open`s and
`variable`s):

* Products with cut-off Lipschitz factors lie in `W̊^{0,1}_p`
* The boundary condition of an interior piece
* The boundary condition of an interior piece
* Interior pieces of the regulariser
* The interior pieces of the lattice regulariser

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008.
-/

/-!
## Products with cut-off Lipschitz factors lie in `W̊^{0,1}_p`

Let `Q ⊆ ℝ^{d+1}` be any set, `h ∈ L_p(Q)` with smooth compactly supported approximants `φ_n`
(`φ_n → h`, `D_iφ_n → h_i` in `L_p(Q)`), and let `m` be a real factor given with smooth `m_j`,
`|m_j| ≤ K`, `|D_i m_j| ≤ L'`, `m_j → m`, `D_i m_j → M_i` a.e., whose supports lie in `Q`.
Then `m h ∈ W̊^{0,1}_p(Q)`, with spatial derivatives `M_i h + m h_i`
(`isW01pZeroWith_ofReal_mul_of_tsupport`; the approximants are `m_j φ_n`).

For a factor `m` that is continuous, bounded, Lipschitz in `x`, and equal to `χ(x) m` for a
smooth spatial cut-off `χ` whose support `{z : z.2 ∈ supp χ}` lies in `Q`, the family is
`m_j = χ · (ρ_j ⋆ m)` (`isW01pZero_cutoff_lipschitz_mul`). This is the boundary condition of an
interior piece: for `ζ` with compact spatial support inside the domain, `B(ζw)` is a sum of such
products (next section).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §8.4 (partitions of unity and the regularizer; elliptic case).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set
open ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening (lipApprox sliceDeriv
    memLp_ofReal_mul
  fderiv_ofReal_mul_apply tendsto_eLpNorm_mul_of_tendsto_zero_ae eLpNorm_ofReal_mul_le)
open scoped ENNReal

variable {d : ℕ}

/-- **Products with smooth factors supported in `Q`.** See the section docstring. -/
theorem isW01pZeroWith_ofReal_mul_of_tsupport {Q : Set (ℝ × (Fin d → ℝ))} {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {h : ℝ × (Fin d → ℝ) → ℂ} {hx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hh : MemLp h p (volume.restrict Q)) (hhx : ∀ i, MemLp (hx i) p (volume.restrict Q))
    {φ : ℕ → ℝ × (Fin d → ℝ) → ℂ} (hφs : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n))
    (hφc : ∀ n, HasCompactSupport (φ n))
    (hφh : Tendsto (fun n => eLpNorm (φ n - h) p (volume.restrict Q)) atTop (𝓝 0))
    (hφhx : ∀ i, Tendsto (fun n => eLpNorm (fun z => fderiv ℝ (φ n) z (0, Pi.single i 1) -
      hx i z) p (volume.restrict Q)) atTop (𝓝 0))
    {m : ℝ × (Fin d → ℝ) → ℝ} {Mx : Fin d → ℝ × (Fin d → ℝ) → ℝ} {K L' : ℝ}
    {mj : ℕ → ℝ × (Fin d → ℝ) → ℝ} (hmjs : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (mj j))
    (hmjK : ∀ j z, |mj j z| ≤ K)
    (hmjL : ∀ j z i, |fderiv ℝ (mj j) z (0, Pi.single i 1)| ≤ L')
    (hmj : ∀ᵐ z ∂(volume.restrict Q), Tendsto (fun j => mj j z) atTop (𝓝 (m z)))
    (hMj : ∀ i, ∀ᵐ z ∂(volume.restrict Q),
      Tendsto (fun j => fderiv ℝ (mj j) z (0, Pi.single i 1)) atTop (𝓝 (Mx i z)))
    (hsupp : ∀ j, tsupport (mj j) ⊆ Q) :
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
    have hts : tsupport (fun z => (mj j z : ℂ) * φ n z) ⊆ Q := by
      refine (tsupport_mul_subset_left (f := fun z => (mj j z : ℂ))).trans ?_
      refine (closure_mono fun z hz => ?_).trans (hsupp j)
      simpa [Function.mem_support] using hz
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

/-- The spatial derivative of `z ↦ χ(z.2) m(z)`. -/
theorem fderiv_cut_mul_apply {χ : (Fin d → ℝ) → ℝ} {m : ℝ × (Fin d → ℝ) → ℝ}
    (hχ : Differentiable ℝ χ) (hm : Differentiable ℝ m) (z : ℝ × (Fin d → ℝ)) (i : Fin d) :
    fderiv ℝ (fun z : ℝ × (Fin d → ℝ) => χ z.2 * m z) z (0, Pi.single i 1) =
      χ z.2 * fderiv ℝ m z (0, Pi.single i 1) + m z * fderiv ℝ χ z.2 (Pi.single i 1) := by
  have h1 : HasFDerivAt (fun z : ℝ × (Fin d → ℝ) => χ z.2)
      ((fderiv ℝ χ z.2).comp (ContinuousLinearMap.snd ℝ ℝ (Fin d → ℝ))) z :=
    (hχ z.2).hasFDerivAt.comp z (hasFDerivAt_snd)
  rw [show (fun z : ℝ × (Fin d → ℝ) => χ z.2 * m z) = (fun z => χ z.2) * m from rfl,
    (h1.mul (hm z).hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd', smul_eq_mul]

/-- **Cut-off Lipschitz factors.** `m` continuous, `|m| ≤ K`, `L`-Lipschitz in `x`, and
`m = χ(x) m` for a smooth `χ` (`|χ| ≤ 1`, `|D_iχ| ≤ C`) whose spatial
support lies in `Q`: then `m h ∈ W̊^{0,1}_p(Q)` for every `h` with smooth compactly supported
approximants in `L_p(Q)`. -/
theorem isW01pZero_cutoff_lipschitz_mul {Q : Set (ℝ × (Fin d → ℝ))} {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {h : ℝ × (Fin d → ℝ) → ℂ} {hx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hh : MemLp h p (volume.restrict Q)) (hhx : ∀ i, MemLp (hx i) p (volume.restrict Q))
    {φ : ℕ → ℝ × (Fin d → ℝ) → ℂ} (hφs : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n))
    (hφc : ∀ n, HasCompactSupport (φ n))
    (hφh : Tendsto (fun n => eLpNorm (φ n - h) p (volume.restrict Q)) atTop (𝓝 0))
    (hφhx : ∀ i, Tendsto (fun n => eLpNorm (fun z => fderiv ℝ (φ n) z (0, Pi.single i 1) -
      hx i z) p (volume.restrict Q)) atTop (𝓝 0))
    {m : ℝ × (Fin d → ℝ) → ℝ} (hm : Continuous m) {K L : ℝ} (hK : ∀ z, |m z| ≤ K)
    (hL0 : 0 ≤ L) (hL : ∀ t (x y : Fin d → ℝ), |m (t, x) - m (t, y)| ≤ L * ‖x - y‖)
    {χ : (Fin d → ℝ) → ℝ} (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ1 : ∀ x, |χ x| ≤ 1) {C : ℝ}
    (hχd : ∀ x i, |fderiv ℝ χ x (Pi.single i 1)| ≤ C) (hχm : ∀ z, χ z.2 * m z = m z)
    (hχQ : ∀ z : ℝ × (Fin d → ℝ), z.2 ∈ tsupport χ → z ∈ Q) :
    IsW01pZero p Q fun z => (m z : ℂ) * h z := by
  have hχd' : Differentiable ℝ χ := hχs.differentiable (by simp)
  have hmjd : ∀ j, Differentiable ℝ (lipApprox m j) := fun j =>
    (BoundaryStraightening.contDiff_lipApprox hm j).differentiable (by simp)
  set mj : ℕ → ℝ × (Fin d → ℝ) → ℝ := fun j z => χ z.2 * lipApprox m j z with hmj
  have hmjs : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (mj j) := fun j =>
    (hχs.comp contDiff_snd).mul (BoundaryStraightening.contDiff_lipApprox hm j)
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have hmjK : ∀ j z, |mj j z| ≤ K := fun j z => by
    rw [hmj, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hχ1 _)).trans
        (BoundaryStraightening.abs_lipApprox_le hK j z)
  have hmjL : ∀ j z i, |fderiv ℝ (mj j) z (0, Pi.single i 1)| ≤ L + K * C := fun j z i => by
    rw [hmj, fderiv_cut_mul_apply hχd' (hmjd j) z i]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hχ1 _)).trans
        (BoundaryStraightening.abs_fderiv_lipApprox_le hm hL0 hL j z i)
    · rw [abs_mul]
      exact mul_le_mul (BoundaryStraightening.abs_lipApprox_le hK j z) (hχd _ _) (abs_nonneg _) hK0
  have hlim : ∀ z, Tendsto (fun j => mj j z) atTop (𝓝 (m z)) := fun z => by
    have := (BoundaryStraightening.tendsto_lipApprox hm z).const_mul (χ z.2)
    rwa [hχm z] at this
  have hMlim : ∀ i, ∀ᵐ z ∂(volume : Measure (ℝ × (Fin d → ℝ))),
      Tendsto (fun j => fderiv ℝ (mj j) z (0, Pi.single i 1)) atTop
        (𝓝 (χ z.2 * sliceDeriv m i z + m z * fderiv ℝ χ z.2 (Pi.single i 1))) := fun i => by
    filter_upwards [BoundaryStraightening.ae_tendsto_fderiv_lipApprox hm hL0 hL i] with z hz
    simp only [hmj, fderiv_cut_mul_apply hχd' (hmjd _) z i]
    exact (hz.const_mul _).add ((BoundaryStraightening.tendsto_lipApprox hm z).mul_const _)
  have hsupp : ∀ j, tsupport (mj j) ⊆ Q := fun j => by
    refine fun z hz => hχQ z ?_
    have h1 : tsupport (mj j) ⊆ (fun z : ℝ × (Fin d → ℝ) => z.2) ⁻¹' tsupport χ := by
      refine closure_minimal (fun z hz => subset_closure ?_)
        ((isClosed_tsupport χ).preimage continuous_snd)
      intro h0
      exact hz (by simp [hmj, h0])
    exact h1 hz
  exact (isW01pZeroWith_ofReal_mul_of_tsupport hp1 hp hh hhx hφs hφc hφh hφhx hmjs hmjK hmjL
    (ae_restrict_of_ae (Eventually.of_forall hlim)) (fun i => ae_restrict_of_ae (hMlim i))
    hsupp).isW01pZero

end ReactionDiffusionLib.ParabolicOblique.Assembly
end

/-!
## The boundary condition of an interior piece

Let `U ∈ W^{1,2}_p(ℝ^{d+1})` and let `Q` lie in a half-space `{x_k > −R}`. Then `U` and every
`D_jU` have smooth compactly supported approximants (with spatial derivatives) in `L_p(Q)`
(`exists_smooth_seq_of_shift`: translate, use first-order density on `{x_k > 0}`, translate
back). If the coefficients `β^i`, `γ` of `Bu = β^iD_iu + γu` agree, where `U` or `DU` is
non-zero in `Q`, with factors `m^i`, `m^0` that are continuous, bounded, Lipschitz in `x`, and
cut off by a smooth spatial `χ` whose support `{z : z.2 ∈ supp χ}` lies in `Q`, then
`BU ∈ W̊^{0,1}_p(Q)` (`isW01pZero_obliqueOpB_of_cutoff`). For an interior piece `U = ζw` take
`Q = ℝ × Ω` and `m = χβ`, `χ ≡ 1` on the spatial support of `ζ`, `supp χ ⊂ Ω`; for
`Q_T = (T, ∞) × Ω` restrict in time (`IsW01pZero.restrict_time`).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §8.4 (partitions of unity and the regularizer; elliptic case).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open scoped ENNReal

variable {d : ℕ}

/-- **Approximants after a shift.** If smooth compactly supported `φ_n` approximate the
translates `g(· − v)`, `g_i(· − v)` on `{x_k > 0}`, with `v = (0, R e_k)`, then `φ_n(· + v)`
approximate `g`, `g_i` on every `Q ⊆ {x_k > −R}`. -/
theorem exists_smooth_seq_of_shift {p : ℝ≥0∞} (k : Fin d) (R : ℝ)
    {Q : Set (ℝ × (Fin d → ℝ))} (hQ : ∀ z ∈ Q, -R < z.2 k)
    {g : ℝ × (Fin d → ℝ) → ℂ} {gx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (H : ∃ φ : ℕ → ℝ × (Fin d → ℝ) → ℂ, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n) ∧
      HasCompactSupport (φ n)) ∧
      Tendsto (fun n => eLpNorm (φ n - fun y => g (y + -((0 : ℝ), Pi.single k R))) p
        (volume.restrict (BoundaryStraightening.halfCyl k))) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun n => eLpNorm (fun y => fderiv ℝ (φ n) y (0, Pi.single i 1) -
        gx i (y + -((0 : ℝ), Pi.single k R))) p (volume.restrict (BoundaryStraightening.halfCyl k)))
        atTop (𝓝 0)) :
    ∃ φ : ℕ → ℝ × (Fin d → ℝ) → ℂ, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n) ∧
      HasCompactSupport (φ n)) ∧
      Tendsto (fun n => eLpNorm (φ n - g) p (volume.restrict Q)) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun n => eLpNorm (fun z => fderiv ℝ (φ n) z (0, Pi.single i 1) - gx i z)
        p (volume.restrict Q)) atTop (𝓝 0) := by
  obtain ⟨φ, hφ, h1, h2⟩ := H
  set v : ℝ × (Fin d → ℝ) := ((0 : ℝ), Pi.single k R) with hv
  have hS : Q ⊆ (· + v) ⁻¹' BoundaryStraightening.halfCyl k := fun z hz => by
    change 0 < (z + v).2 k
    simp only [hv, Prod.snd_add, Pi.add_apply, Pi.single_eq_same]
    linarith [hQ z hz]
  have hle : volume.restrict Q ≤ volume.restrict ((· + v) ⁻¹' BoundaryStraightening.halfCyl k) :=
    Measure.restrict_mono hS le_rfl
  have hc : ∀ y : ℝ × (Fin d → ℝ), y + v + -v = y := fun y => add_neg_cancel_right y v
  refine ⟨fun n z => φ n (z + v), fun n => ⟨(hφ n).1.comp (contDiff_id.add contDiff_const),
    (hφ n).2.comp_homeomorph (Homeomorph.addRight v)⟩, ?_, fun i => ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => bot_le)
      fun n => (eLpNorm_mono_measure _ hle).trans (le_of_eq ?_)
    rw [← eLpNorm_comp_add (BoundaryStraightening.halfCyl k) _ v p]
    congr 1; funext z; simp [hc]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h2 i) (fun _ => bot_le)
      fun n => (eLpNorm_mono_measure _ hle).trans (le_of_eq ?_)
    rw [← eLpNorm_comp_add (BoundaryStraightening.halfCyl k) _ v p]
    congr 1; funext z; simp [fderiv_comp_add_right, hc]

/-- First-order density of `U` and `D_jU` on `Q ⊆ {x_k > −R}` for `U ∈ W^{1,2}_p(ℝ^{d+1})`. -/
theorem IsW12pSobolev.exists_smooth_seq_shift {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    (k : Fin d) (R : ℝ) {Q : Set (ℝ × (Fin d → ℝ))} (hQ : ∀ z ∈ Q, -R < z.2 k)
    {U Ut : ℝ × (Fin d → ℝ) → ℂ} {Ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {Uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hU : IsW12pSobolev p (halfSpace d ⊥) U Ut Ux Uxx) :
    (∃ φ : ℕ → ℝ × (Fin d → ℝ) → ℂ, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n) ∧
      HasCompactSupport (φ n)) ∧
      Tendsto (fun n => eLpNorm (φ n - U) p (volume.restrict Q)) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun n => eLpNorm (fun z => fderiv ℝ (φ n) z (0, Pi.single i 1) - Ux i z)
        p (volume.restrict Q)) atTop (𝓝 0)) ∧
    ∀ j, ∃ φ : ℕ → ℝ × (Fin d → ℝ) → ℂ, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n) ∧
      HasCompactSupport (φ n)) ∧
      Tendsto (fun n => eLpNorm (φ n - Ux j) p (volume.restrict Q)) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun n => eLpNorm (fun z => fderiv ℝ (φ n) z (0, Pi.single i 1) -
        Uxx j i z) p (volume.restrict Q)) atTop (𝓝 0) := by
  set v : ℝ × (Fin d → ℝ) := ((0 : ℝ), Pi.single k R)
  have hT := hU.comp_add (-v)
  have hsub : BoundaryStraightening.halfCyl k ⊆ (· + -v) ⁻¹' halfSpace d ⊥ := fun z _ => by
    change (⊥ : WithBot ℝ) < ((z + -v).1 : WithBot ℝ)
    exact WithBot.bot_lt_coe _
  have hH := HalfSpaceNeumann.isW12pSobolev_mono hT hsub
  exact ⟨exists_smooth_seq_of_shift k R hQ (BoundaryStraightening.IsW12pSobolev.exists_smooth_seq
      hp1 hp hH),
    fun j => exists_smooth_seq_of_shift k R hQ
      (BoundaryStraightening.IsW12pSobolev.exists_smooth_seq_dx hp1 hp hH j)⟩

/-- **`BU ∈ W̊^{0,1}_p(Q)` for cut-off Lipschitz coefficients.** See the section docstring. -/
theorem isW01pZero_obliqueOpB_of_cutoff {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) (k : Fin d)
    (R : ℝ) {Q : Set (ℝ × (Fin d → ℝ))} (hQm : MeasurableSet Q) (hQ : ∀ z ∈ Q, -R < z.2 k)
    {U Ut : ℝ × (Fin d → ℝ) → ℂ} {Ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {Uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hU : IsW12pSobolev p (halfSpace d ⊥) U Ut Ux Uxx)
    (β : Fin d → ℝ × (Fin d → ℝ) → ℝ) (γ : ℝ × (Fin d → ℝ) → ℝ)
    {mβ : Fin d → ℝ × (Fin d → ℝ) → ℝ} {mγ : ℝ × (Fin d → ℝ) → ℝ}
    (hmβc : ∀ i, Continuous (mβ i)) (hmγc : Continuous mγ) {K L : ℝ}
    (hmβK : ∀ i z, |mβ i z| ≤ K) (hmγK : ∀ z, |mγ z| ≤ K) (hL0 : 0 ≤ L)
    (hmβL : ∀ i t (x y : Fin d → ℝ), |mβ i (t, x) - mβ i (t, y)| ≤ L * ‖x - y‖)
    (hmγL : ∀ t (x y : Fin d → ℝ), |mγ (t, x) - mγ (t, y)| ≤ L * ‖x - y‖)
    {χ : (Fin d → ℝ) → ℝ} (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ1 : ∀ x, |χ x| ≤ 1) {C : ℝ}
    (hχd : ∀ x i, |fderiv ℝ χ x (Pi.single i 1)| ≤ C)
    (hχβ : ∀ i z, χ z.2 * mβ i z = mβ i z) (hχγ : ∀ z, χ z.2 * mγ z = mγ z)
    (hχQ : ∀ z : ℝ × (Fin d → ℝ), z.2 ∈ tsupport χ → z ∈ Q)
    (hagree : ∀ z ∈ Q, obliqueOpB β γ U Ux z =
      ∑ i, (mβ i z : ℂ) * Ux i z + (mγ z : ℂ) * U z) :
    IsW01pZero p Q (obliqueOpB β γ U Ux) := by
  have hQsub : Q ⊆ halfSpace d ⊥ := fun z _ => WithBot.bot_lt_coe z.1
  have hUQ := HalfSpaceNeumann.isW12pSobolev_mono hU hQsub
  obtain ⟨⟨φ0, hφ0, h0a, h0b⟩, hdx⟩ := IsW12pSobolev.exists_smooth_seq_shift hp1 hp k R hQ hU
  have hterm : ∀ i, IsW01pZero p Q fun z => (mβ i z : ℂ) * Ux i z := fun i => by
    obtain ⟨φ, hφ, ha, hb⟩ := hdx i
    exact isW01pZero_cutoff_lipschitz_mul hp1 hp (hUQ.2.2.1 i) (fun l => hUQ.2.2.2.1 i l)
      (fun n => (hφ n).1) (fun n => (hφ n).2) ha hb (hmβc i) (hmβK i) hL0 (hmβL i) hχs hχ1
      hχd (hχβ i) hχQ
  have h0 : IsW01pZero p Q fun z => (mγ z : ℂ) * U z :=
    isW01pZero_cutoff_lipschitz_mul hp1 hp hUQ.1 hUQ.2.2.1 (fun n => (hφ0 n).1)
      (fun n => (hφ0 n).2) h0a h0b hmγc hmγK hL0 hmγL hχs hχ1 hχd hχγ hχQ
  have hsum : ∀ s : Finset (Fin d),
      IsW01pZero p Q fun z => ∑ i ∈ s, (mβ i z : ℂ) * Ux i z := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact isW01pZero_zero p Q
    | insert j s hj ih =>
      have e : (fun z => ∑ i ∈ insert j s, (mβ i z : ℂ) * Ux i z) =
          (fun z => (mβ j z : ℂ) * Ux j z) + fun z => ∑ i ∈ s, (mβ i z : ℂ) * Ux i z := by
        funext z; simp [Finset.sum_insert hj]
      rw [e]; exact (hterm j).add' ih
  have htot := (hsum Finset.univ).add' h0
  refine htot.congr_ae ?_
  filter_upwards [ae_restrict_mem hQm] with z hz
  exact (hagree z hz).symm

end ReactionDiffusionLib.ParabolicOblique.Assembly
end

/-!
## The boundary condition of an interior piece

Let `Ω ⊆ ℝ^d` be open and let `β^i`, `γ` satisfy the hypotheses of `parabolic_obliqueRobin_W12p`
on `ℝ × Ω̄` (Lipschitz in `x`, Hölder of order `θ > 0` in `t`, bounded by `K`). If
`U ∈ W^{1,2}_p(ℝ^{d+1})` and `U`, `DU` vanish outside `ℝ × K_c` for a compact `K_c ⊂ Ω`, then
`BU = β^iD_iU + γU ∈ W̊^{0,1}_p((T, ∞) × Ω)` for every `T ∈ [−∞, ∞)`
(`isW01pZero_obliqueOpB_of_compact_support`).

Proof: choose smooth cut-offs `χ₁ ≡ 1` on `K_c` and `χ ≡ 1` on `supp χ₁`, both with compact
support in `Ω` (`exists_smooth_cutoff`). The factors `m^i = χ₁β^i`, `m^0 = χ₁γ` are continuous,
bounded and globally Lipschitz in `x` (`cutCoeff_props`), satisfy `χm = m`, and agree with `β`,
`γ` wherever `U` or `DU` is non-zero. Hence `isW01pZero_obliqueOpB_of_cutoff` applies on
`ℝ × Ω ∩ {x_k > −R}` (`R` large); `BU` vanishes off this set, so the statement extends to
`ℝ × Ω` (`IsW01pZero.of_subset_of_eq_zero`) and restricts to `t > T`
(`IsW01pZero.restrict_time`).

For a cut-off `ζ ∈ C²` with compact support and spatial support in `K_c`, this gives the
hypothesis `hB` of `interior_piece` with the model on the whole space (`T = ⊥`) and
`Q = (T, ∞) × Ω` (`hB_interior_of_compact_support`).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §8.4 (partitions of unity and the regularizer; elliptic case).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {d : ℕ}

/-! ### Enlarging the domain of `W̊^{0,1}_p` -/

/-- A function vanishing on `Q \ Q'` has the same `L_p` norm on `Q` and on `Q'`. -/
theorem eLpNorm_restrict_eq_of_eq_zero {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}
    {Q Q' : Set (ℝ × (Fin d → ℝ))} (hQ : MeasurableSet Q) (hQ' : MeasurableSet Q')
    (hsub : Q' ⊆ Q) {f : ℝ × (Fin d → ℝ) → E} (hf : ∀ z ∈ Q, z ∉ Q' → f z = 0) :
    eLpNorm f p (volume.restrict Q) = eLpNorm f p (volume.restrict Q') := by
  have he : f =ᵐ[volume.restrict Q] Q'.indicator f := by
    filter_upwards [ae_restrict_mem hQ] with z hz
    by_cases hz' : z ∈ Q'
    · rw [indicator_of_mem hz']
    · rw [indicator_of_notMem hz', hf z hz hz']
  rw [eLpNorm_congr_ae he, eLpNorm_indicator_eq_eLpNorm_restrict hQ'.nullMeasurableSet,
    Measure.restrict_restrict hQ', inter_eq_left.2 hsub]

/-- **Enlarging the domain.** If `h ∈ W̊^{0,1}_p(Q')`, `Q' ⊆ Q` and `h = 0` on `Q \ Q'`, then
`h ∈ W̊^{0,1}_p(Q)` (the approximants have support in `Q'`; the derivative is extended by `0`). -/
theorem _root_.ReactionDiffusionLib.ParabolicOblique.IsW01pZero.of_subset_of_eq_zero
    {p : ℝ≥0∞} {Q Q' : Set (ℝ × (Fin d → ℝ))} (hQ : MeasurableSet Q)
    (hQ' : MeasurableSet Q') (hsub : Q' ⊆ Q) {h : ℝ × (Fin d → ℝ) → ℂ} (H : IsW01pZero p Q' h)
    (h0 : ∀ z ∈ Q, z ∉ Q' → h z = 0) : IsW01pZero p Q h := by
  obtain ⟨hh, hx, φ, hxL, hφ, hc, hcx⟩ := H
  have E : ∀ f : ℝ × (Fin d → ℝ) → ℂ, (∀ z ∈ Q, z ∉ Q' → f z = 0) →
      eLpNorm f p (volume.restrict Q) = eLpNorm f p (volume.restrict Q') :=
    fun f hf => eLpNorm_restrict_eq_of_eq_zero hQ hQ' hsub hf
  have hφ0 : ∀ n z, z ∉ Q' → φ n z = 0 := fun n z hz =>
    image_eq_zero_of_notMem_tsupport fun h => hz ((hφ n).2.2 h)
  have hφd : ∀ n (i : Fin d) z, z ∉ Q' → fderiv ℝ (φ n) z (0, Pi.single i 1) = 0 :=
    fun n i z hz => by rw [fderiv_of_notMem_tsupport ℝ fun h => hz ((hφ n).2.2 h)]; rfl
  have hEq : ∀ (f g : ℝ × (Fin d → ℝ) → ℂ), (∀ z ∈ Q', f z = g z) →
      eLpNorm f p (volume.restrict Q') = eLpNorm g p (volume.restrict Q') := by
    intro f g hfg
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem hQ'] with z hz using hfg z hz
  refine ⟨?_, fun i => Q'.indicator (hx i), φ, fun i => ?_,
    fun n => ⟨(hφ n).1, (hφ n).2.1, (hφ n).2.2.trans hsub⟩, ?_, fun i => ?_⟩
  · rw [MemLp, E h h0]
    exact hh
  · rw [MemLp, E _ fun z _ hz => indicator_of_notMem hz _,
      hEq _ _ fun z hz => indicator_of_mem hz _]
    exact hxL i
  · refine hc.congr fun n => (E _ fun z hzQ hz => ?_).symm
    simp [hφ0 n z hz, h0 z hzQ hz]
  · refine (hcx i).congr fun n => ?_
    rw [E _ fun z _ hz => by simp [hφd n i z hz, indicator_of_notMem hz]]
    exact hEq _ _ fun z hz => by simp [indicator_of_mem hz]

/-! ### Smooth spatial cut-offs -/

/-- **Smooth cut-off.** For a compact `K_c` inside an open `U ⊆ ℝ^d` there is a smooth
`χ : ℝ^d → [0, 1]`, `χ ≡ 1` on `K_c`, with compact support inside `U`. -/
theorem exists_smooth_cutoff {Kc U : Set (Fin d → ℝ)} (hKc : IsCompact Kc) (hU : IsOpen U)
    (hKU : Kc ⊆ U) :
    ∃ χ : (Fin d → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x ∈ Kc, χ x = 1) ∧ IsCompact (tsupport χ) ∧ tsupport χ ⊆ U := by
  obtain ⟨V, hVo, hKV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure hKc hU hKU
  obtain ⟨χ, hχs, hχr, hχsupp, hχ1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hVo hKc.isClosed hKV
  have ht : tsupport χ = closure V := by rw [tsupport, hχsupp]
  exact ⟨χ, hχs, fun x => hχr (mem_range_self x), fun x hx => (hχ1 x).1 hx, ht ▸ hVc,
    ht ▸ hVU⟩

/-- A smooth function with compact support has a bounded derivative. -/
theorem exists_bound_fderiv_of_compact {χ : (Fin d → ℝ) → ℝ} (hs : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hc : IsCompact (tsupport χ)) : ∃ C, 0 ≤ C ∧ ∀ x, ‖fderiv ℝ χ x‖ ≤ C := by
  have hcs : HasCompactSupport (fderiv ℝ χ) := HasCompactSupport.fderiv (𝕜 := ℝ) hc
  obtain ⟨C, hC⟩ :=
    (hs.continuous_fderiv (by simp)).norm.bddAbove_range_of_hasCompactSupport hcs.norm
  exact ⟨max C 0, le_max_right _ _, fun x => (hC (mem_range_self x)).trans (le_max_left _ _)⟩

theorem abs_fderiv_single_le {χ : (Fin d → ℝ) → ℝ} {C : ℝ} (hC : ∀ x, ‖fderiv ℝ χ x‖ ≤ C)
    (x : Fin d → ℝ) (i : Fin d) : |fderiv ℝ χ x (Pi.single i 1)| ≤ C := by
  rw [← Real.norm_eq_abs]
  refine ((fderiv ℝ χ x).le_opNorm _).trans ?_
  rw [Pi.norm_single, norm_one, mul_one]
  exact hC x

theorem abs_sub_le_of_fderiv {χ : (Fin d → ℝ) → ℝ} (hs : ContDiff ℝ (⊤ : ℕ∞) χ) {C : ℝ}
    (hC : ∀ x, ‖fderiv ℝ χ x‖ ≤ C) (x y : Fin d → ℝ) : |χ x - χ y| ≤ C * ‖x - y‖ := by
  rw [← Real.norm_eq_abs]
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (hs.differentiable (by simp)).differentiableAt) (fun z _ => hC z)
    (mem_univ y) (mem_univ x)

/-! ### The cut-off coefficients -/

/-- **A cut-off product is globally Lipschitz.** If `f` is bounded by `K` and `L`-Lipschitz in
`x` on `ℝ × S`, and `χ₁` (with `|χ₁| ≤ 1`, `C`-Lipschitz) vanishes off `S`, then `χ₁ f` is
`(L + KC)`-Lipschitz in `x` on all of `ℝ × ℝ^d`. -/
theorem abs_cut_mul_sub_le {S : Set (Fin d → ℝ)} {f : ℝ × (Fin d → ℝ) → ℝ}
    {χ₁ : (Fin d → ℝ) → ℝ} {K L C : ℝ} (hL0 : 0 ≤ L) (hK0 : 0 ≤ K) (hC0 : 0 ≤ C)
    (hK : ∀ t, ∀ x ∈ S, |f (t, x)| ≤ K)
    (hL : ∀ t, ∀ x ∈ S, ∀ y ∈ S, |f (t, x) - f (t, y)| ≤ L * ‖x - y‖)
    (hχ1 : ∀ x, |χ₁ x| ≤ 1) (hχL : ∀ x y, |χ₁ x - χ₁ y| ≤ C * ‖x - y‖)
    (hχS : ∀ x, x ∉ S → χ₁ x = 0) (t : ℝ) (x y : Fin d → ℝ) :
    |χ₁ x * f (t, x) - χ₁ y * f (t, y)| ≤ (L + K * C) * ‖x - y‖ := by
  have hn := norm_nonneg (x - y)
  have hxy : ‖x - y‖ = ‖y - x‖ := norm_sub_rev x y
  have one : ∀ u v, u ∈ S → v ∉ S → |χ₁ u * f (t, u) - χ₁ v * f (t, v)| ≤ K * C * ‖u - v‖ := by
    intro u v hu hv
    rw [hχS v hv, zero_mul, sub_zero, abs_mul]
    have h1 := hχL u v
    rw [hχS v hv, sub_zero] at h1
    have h2 := hK t u hu
    calc |χ₁ u| * |f (t, u)| ≤ (C * ‖u - v‖) * K :=
          mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
      _ = K * C * ‖u - v‖ := by ring
  have hKC : 0 ≤ L * ‖x - y‖ := mul_nonneg hL0 hn
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
  · have e : χ₁ x * f (t, x) - χ₁ y * f (t, y) =
        χ₁ x * (f (t, x) - f (t, y)) + f (t, y) * (χ₁ x - χ₁ y) := by ring
    rw [e]
    have h1 : |χ₁ x * (f (t, x) - f (t, y))| ≤ L * ‖x - y‖ := by
      rw [abs_mul]
      calc |χ₁ x| * |f (t, x) - f (t, y)| ≤ 1 * (L * ‖x - y‖) :=
            mul_le_mul (hχ1 x) (hL t x hx y hy) (abs_nonneg _) zero_le_one
        _ = L * ‖x - y‖ := one_mul _
    have h2 : |f (t, y) * (χ₁ x - χ₁ y)| ≤ K * (C * ‖x - y‖) := by
      rw [abs_mul]
      exact mul_le_mul (hK t y hy) (hχL x y) (abs_nonneg _) ((abs_nonneg _).trans (hK t y hy))
    calc _ ≤ |χ₁ x * (f (t, x) - f (t, y))| + |f (t, y) * (χ₁ x - χ₁ y)| := abs_add_le _ _
      _ ≤ L * ‖x - y‖ + K * (C * ‖x - y‖) := add_le_add h1 h2
      _ = (L + K * C) * ‖x - y‖ := by ring
  · linarith [one x y hx hy]
  · have h := one y x hy hx
    rw [← hxy] at h
    rw [abs_sub_comm]; linarith
  · rw [hχS x hx, hχS y hy]; simp only [zero_mul, sub_zero, abs_zero]
    exact mul_nonneg (add_nonneg hL0 (mul_nonneg hK0 hC0)) hn

/-- A real function Hölder of positive order is continuous. -/
theorem continuous_of_abs_sub_le_rpow {g : ℝ → ℝ} {H θ : ℝ} (hθ : 0 < θ)
    (hg : ∀ t s, |g t - g s| ≤ H * |t - s| ^ θ) : Continuous g := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hc : Continuous fun s : ℝ => H * |s - t| ^ θ :=
    continuous_const.mul (((continuous_id.sub continuous_const).abs).rpow_const
      fun _ => Or.inr hθ.le)
  have h0 := hc.tendsto t
  simp only [sub_self, abs_zero, Real.zero_rpow hθ.ne', mul_zero] at h0
  exact squeeze_zero (fun _ => dist_nonneg) (fun s => by rw [Real.dist_eq]; exact hg s t) h0

/-- **The cut-off coefficient `χ₁ f`.** For `f` with the hypotheses of
`parabolic_obliqueRobin_W12p` on `β^i` (Lipschitz in `x` and Hölder in `t` on `ℝ × Ω̄`, bounded
by `K` on the closure of `ℝ × Ω`) and a smooth `χ₁ ∈ [0, 1]` with support in `Ω` and
`‖Dχ₁‖ ≤ C`, the product `χ₁(x) f(t, x)` is continuous, bounded by `K` and
`(L_f E + K C)`-Lipschitz in `x` on all of `ℝ × ℝ^d` (`E` compares the Euclidean and the sup
norm). -/
theorem cutCoeff_props {Ω : Set (EuclideanSpace ℝ (Fin d))} {f : ℝ × (Fin d → ℝ) → ℝ}
    {K θ Lf Hf E : ℝ} (hK : 0 ≤ K) (hθ : 0 < θ) (hLf : 0 ≤ Lf) (hE : 0 ≤ E)
    (hEd : ∀ x y : Fin d → ℝ,
      dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 y) ≤ E * ‖x - y‖)
    (hlip : ∀ t : ℝ, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |f (t, WithLp.ofLp x) - f (t, WithLp.ofLp y)| ≤ Lf * dist x y)
    (hhol : ∀ t s : ℝ, ∀ x ∈ closure Ω,
      |f (t, WithLp.ofLp x) - f (s, WithLp.ofLp x)| ≤ Hf * |t - s| ^ θ)
    (hbdd : ∀ z ∈ closure (parabolicCyl Ω ⊥), |f z| ≤ K)
    {χ₁ : (Fin d → ℝ) → ℝ} (hχs : ContDiff ℝ (⊤ : ℕ∞) χ₁) (hχ01 : ∀ x, 0 ≤ χ₁ x ∧ χ₁ x ≤ 1)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, ‖fderiv ℝ χ₁ x‖ ≤ C)
    (hχΩ : ∀ x ∈ tsupport χ₁, WithLp.toLp 2 x ∈ Ω) :
    Continuous (fun z : ℝ × (Fin d → ℝ) => χ₁ z.2 * f z) ∧
      (∀ z : ℝ × (Fin d → ℝ), |χ₁ z.2 * f z| ≤ K) ∧
      ∀ t (x y : Fin d → ℝ),
        |χ₁ x * f (t, x) - χ₁ y * f (t, y)| ≤ (Lf * E + K * C) * ‖x - y‖ := by
  set S : Set (Fin d → ℝ) := {x | WithLp.toLp 2 x ∈ closure Ω}
  have hχ1 : ∀ x, |χ₁ x| ≤ 1 := fun x => abs_le.2 ⟨by linarith [(hχ01 x).1], (hχ01 x).2⟩
  have hχS : ∀ x, x ∉ S → χ₁ x = 0 := fun x hx => by
    by_contra h
    exact hx (subset_closure (hχΩ x (subset_tsupport _ h)))
  have hKS : ∀ t, ∀ x ∈ S, |f (t, x)| ≤ K := fun t x hx =>
    hbdd _ (mem_closure_parabolicCyl_bot hx)
  have hLS : ∀ t, ∀ x ∈ S, ∀ y ∈ S, |f (t, x) - f (t, y)| ≤ Lf * E * ‖x - y‖ := by
    intro t x hx y hy
    have h := hlip t _ hx _ hy
    calc _ ≤ Lf * dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 y) := h
      _ ≤ Lf * (E * ‖x - y‖) := mul_le_mul_of_nonneg_left (hEd x y) hLf
      _ = Lf * E * ‖x - y‖ := by ring
  have hlipc := abs_cut_mul_sub_le (mul_nonneg hLf hE) hK hC0 hKS hLS hχ1
    (abs_sub_le_of_fderiv hχs hC) hχS
  refine ⟨?_, fun z => ?_, hlipc⟩
  · refine continuous_prod_of_continuous_lipschitzWith' _ (Lf * E + K * C).toNNReal
      (fun t => ?_) (fun x => ?_)
    · refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
      exact hlipc t x y
    · by_cases hx : x ∈ S
      · have hc := continuous_of_abs_sub_le_rpow (g := fun t => f (t, x)) hθ fun t s => by
          have h := hhol t s _ hx
          simpa only [WithLp.ofLp_toLp] using h
        exact (continuous_const (y := χ₁ x)).mul hc
      · simp only [hχS x hx, zero_mul]
        exact continuous_const
  · obtain ⟨t, x⟩ := z
    by_cases hx : x ∈ S
    · rw [abs_mul]
      calc |χ₁ x| * |f (t, x)| ≤ 1 * K :=
            mul_le_mul (hχ1 x) (hKS t x hx) (abs_nonneg _) zero_le_one
        _ = K := one_mul K
    · simp only [hχS x hx, zero_mul, abs_zero]
      exact hK

/-! ### The boundary condition of a piece with compact spatial support in `Ω` -/

/-- **`BU ∈ W̊^{0,1}_p((T, ∞) × Ω)` for `U` with compact spatial support in `Ω`.** `β`, `γ`
satisfy the hypotheses of `parabolic_obliqueRobin_W12p` (Lipschitz in `x`, Hölder of order
`θ > 0` in `t`, bounded); `U ∈ W^{1,2}_p(ℝ^{d+1})` and `U`, `DU` vanish where `x ∉ K_c`,
`K_c ⊂ Ω` compact. -/
theorem isW01pZero_obliqueOpB_of_compact_support (hd : 0 < d) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp : p ≠ ∞) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) {K θ : ℝ} (hK : 0 ≤ K)
    (hθ : 0 < θ) (β : Fin d → ℝ × (Fin d → ℝ) → ℝ) (γ : ℝ × (Fin d → ℝ) → ℝ)
    (hβ_lipx : ∀ i, ∃ L : ℝ≥0, ∀ t : ℝ, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |β i (t, WithLp.ofLp x) - β i (t, WithLp.ofLp y)| ≤ L * dist x y)
    (hβ_holt : ∀ i, ∃ L : ℝ≥0, ∀ t s : ℝ, ∀ x ∈ closure Ω,
      |β i (t, WithLp.ofLp x) - β i (s, WithLp.ofLp x)| ≤ L * |t - s| ^ θ)
    (hβ_bdd : ∀ i, ∀ z ∈ closure (parabolicCyl Ω ⊥), |β i z| ≤ K)
    (hγ_lipx : ∃ L : ℝ≥0, ∀ t : ℝ, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |γ (t, WithLp.ofLp x) - γ (t, WithLp.ofLp y)| ≤ L * dist x y)
    (hγ_holt : ∃ L : ℝ≥0, ∀ t s : ℝ, ∀ x ∈ closure Ω,
      |γ (t, WithLp.ofLp x) - γ (s, WithLp.ofLp x)| ≤ L * |t - s| ^ θ)
    (hγ_bdd : ∀ z ∈ closure (parabolicCyl Ω ⊥), |γ z| ≤ K)
    {Kc : Set (Fin d → ℝ)} (hKc : IsCompact Kc) (hKcΩ : ∀ x ∈ Kc, WithLp.toLp 2 x ∈ Ω)
    {U Ut : ℝ × (Fin d → ℝ) → ℂ} {Ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {Uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hU : IsW12pSobolev p (halfSpace d ⊥) U Ut Ux Uxx)
    (hUK : ∀ z : ℝ × (Fin d → ℝ), z.2 ∉ Kc → U z = 0 ∧ ∀ i, Ux i z = 0) (T : WithBot ℝ) :
    IsW01pZero p (parabolicCyl Ω T) (obliqueOpB β γ U Ux) := by
  set k : Fin d := ⟨0, hd⟩
  set O : Set (Fin d → ℝ) := {x | WithLp.toLp 2 x ∈ Ω}
  have hO : IsOpen O := hΩ.preimage (PiLp.continuous_toLp 2 _)
  obtain ⟨χ₁, hχ₁s, hχ₁01, hχ₁K, hχ₁c, hχ₁O⟩ := exists_smooth_cutoff hKc hO hKcΩ
  obtain ⟨χ, hχs, hχ01, hχ1, hχc, hχO⟩ := exists_smooth_cutoff hχ₁c hO hχ₁O
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_bound_fderiv_of_compact hχ₁s hχ₁c
  obtain ⟨C, hC0, hC⟩ := exists_bound_fderiv_of_compact hχs hχc
  obtain ⟨E, hE⟩ : ∃ E : ℝ≥0,
      LipschitzWith E (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
    ⟨_, PiLp.lipschitzWith_toLp 2 _⟩
  have hEd : ∀ x y : Fin d → ℝ, dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))
      (WithLp.toLp 2 y) ≤ (E : ℝ) * ‖x - y‖ := fun x y => by
    rw [← dist_eq_norm]; exact hE.dist_le_mul x y
  choose Lβ hLβ using hβ_lipx
  choose Hβ hHβ using hβ_holt
  obtain ⟨Lγ, hLγ⟩ := hγ_lipx
  obtain ⟨Hγ, hHγ⟩ := hγ_holt
  set Lf : ℝ := ∑ i, (Lβ i : ℝ) + Lγ
  have hLf : 0 ≤ Lf := by positivity
  have hmono : ∀ {L' : ℝ≥0}, (L' : ℝ) ≤ Lf → ∀ {g : ℝ × (Fin d → ℝ) → ℝ},
      (∀ t : ℝ, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
        |g (t, WithLp.ofLp x) - g (t, WithLp.ofLp y)| ≤ L' * dist x y) →
      ∀ t : ℝ, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
        |g (t, WithLp.ofLp x) - g (t, WithLp.ofLp y)| ≤ Lf * dist x y :=
    fun hL' _ hg t x hx y hy =>
      (hg t x hx y hy).trans (mul_le_mul_of_nonneg_right hL' dist_nonneg)
  have hβle : ∀ i, (Lβ i : ℝ) ≤ Lf := fun i =>
    le_add_of_le_of_nonneg (Finset.single_le_sum (fun j _ => (Lβ j).coe_nonneg)
      (Finset.mem_univ i)) Lγ.coe_nonneg
  have hγle : (Lγ : ℝ) ≤ Lf :=
    le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => (Lβ j).coe_nonneg)
  have Pβ := fun i => cutCoeff_props hK hθ hLf E.coe_nonneg hEd (hmono (hβle i) (hLβ i))
    (hHβ i) (hβ_bdd i) hχ₁s hχ₁01 hC₁0 hC₁ hχ₁O
  have Pγ := cutCoeff_props hK hθ hLf E.coe_nonneg hEd (hmono hγle hLγ) hHγ hγ_bdd hχ₁s
    hχ₁01 hC₁0 hC₁ hχ₁O
  obtain ⟨B, hB⟩ := hχc.isBounded.exists_norm_le
  have hRk : ∀ x ∈ tsupport χ, -(B + 1) < x k := fun x hx => by
    have h1 := hB x hx
    have h2 : |x k| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x k
    have := neg_abs_le (x k)
    linarith
  set Q' := parabolicCyl Ω ⊥ ∩ {z : ℝ × (Fin d → ℝ) | -(B + 1) < z.2 k}
  have hQm : MeasurableSet (parabolicCyl Ω ⊥) := (isOpen_parabolicCyl hΩ ⊥).measurableSet
  have hQ'm : MeasurableSet Q' :=
    hQm.inter (measurableSet_lt measurable_const ((measurable_pi_apply k).comp measurable_snd))
  have hKcχ₁ : Kc ⊆ tsupport χ₁ := fun x hx =>
    subset_tsupport _ (by rw [Function.mem_support, hχ₁K x hx]; exact one_ne_zero)
  have hχ₁χ : tsupport χ₁ ⊆ tsupport χ := fun x hx =>
    subset_tsupport _ (by rw [Function.mem_support, hχ1 x hx]; exact one_ne_zero)
  have hcut : ∀ x, χ x * χ₁ x = χ₁ x := fun x => by
    by_cases h : χ₁ x = 0
    · rw [h, mul_zero]
    · rw [hχ1 x (subset_tsupport _ h), one_mul]
  have H' : IsW01pZero p Q' (obliqueOpB β γ U Ux) := by
    refine isW01pZero_obliqueOpB_of_cutoff hp1 hp k (B + 1) hQ'm (fun z hz => hz.2) hU β γ
      (mβ := fun i z => χ₁ z.2 * β i z) (mγ := fun z => χ₁ z.2 * γ z)
      (fun i => (Pβ i).1) Pγ.1 (fun i z => (Pβ i).2.1 z) Pγ.2.1
      (add_nonneg (mul_nonneg hLf E.coe_nonneg) (mul_nonneg hK hC₁0)) (fun i => (Pβ i).2.2)
      Pγ.2.2 hχs (fun x => abs_le.2 ⟨by linarith [(hχ01 x).1], (hχ01 x).2⟩)
      (fun x i => abs_fderiv_single_le hC x i) (fun i z => by rw [← mul_assoc, hcut])
      (fun z => by rw [← mul_assoc, hcut])
      (fun z hz => ⟨⟨WithBot.bot_lt_coe _, hχO hz⟩, hRk _ hz⟩) (fun z _ => ?_)
    by_cases hz : z.2 ∈ Kc
    · simp [obliqueOpB, hχ₁K _ hz]
    · obtain ⟨h0, h1⟩ := hUK z hz
      simp [obliqueOpB, h0, h1]
  have H : IsW01pZero p (parabolicCyl Ω ⊥) (obliqueOpB β γ U Ux) := by
    refine H'.of_subset_of_eq_zero hQm hQ'm inter_subset_left fun z hz hz' => ?_
    have hzK : z.2 ∉ Kc := fun h => hz' ⟨hz, hRk _ (hχ₁χ (hKcχ₁ h))⟩
    obtain ⟨h0, h1⟩ := hUK z hzK
    simp [obliqueOpB, h0, h1]
  induction T using WithBot.recBotCoe with
  | bot => exact H
  | coe t =>
    have e : parabolicCyl Ω (t : WithBot ℝ) = parabolicCyl Ω ⊥ ∩ {z | t < z.1} := by
      ext z
      simp only [parabolicCyl, halfSpace, mem_inter_iff, mem_ofPred_eq, WithBot.coe_lt_coe,
        WithBot.bot_lt_coe, true_and]
      tauto
    rw [e]
    exact H.restrict_time hp1 hp t

/-- **The hypothesis `hB` of `interior_piece` for a cut-off with compact spatial support in
`Ω`.** With the model on the whole space (`T = ⊥`) and `Q = (T₀, ∞) × Ω`: for every
`w ∈ W^{1,2}_p(ℝ^{d+1})`, `B(ζw) ∈ W̊^{0,1}_p(Q)`. -/
theorem hB_interior_of_compact_support (hd : 0 < d) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) {K θ : ℝ} (hK : 0 ≤ K)
    (hθ : 0 < θ) (β : Fin d → ℝ × (Fin d → ℝ) → ℝ) (γ : ℝ × (Fin d → ℝ) → ℝ)
    (hβ_lipx : ∀ i, ∃ L : ℝ≥0, ∀ t : ℝ, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |β i (t, WithLp.ofLp x) - β i (t, WithLp.ofLp y)| ≤ L * dist x y)
    (hβ_holt : ∀ i, ∃ L : ℝ≥0, ∀ t s : ℝ, ∀ x ∈ closure Ω,
      |β i (t, WithLp.ofLp x) - β i (s, WithLp.ofLp x)| ≤ L * |t - s| ^ θ)
    (hβ_bdd : ∀ i, ∀ z ∈ closure (parabolicCyl Ω ⊥), |β i z| ≤ K)
    (hγ_lipx : ∃ L : ℝ≥0, ∀ t : ℝ, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |γ (t, WithLp.ofLp x) - γ (t, WithLp.ofLp y)| ≤ L * dist x y)
    (hγ_holt : ∃ L : ℝ≥0, ∀ t s : ℝ, ∀ x ∈ closure Ω,
      |γ (t, WithLp.ofLp x) - γ (s, WithLp.ofLp x)| ≤ L * |t - s| ^ θ)
    (hγ_bdd : ∀ z ∈ closure (parabolicCyl Ω ⊥), |γ z| ≤ K)
    {Kc : Set (Fin d → ℝ)} (hKc : IsCompact Kc) (hKcΩ : ∀ x ∈ Kc, WithLp.toLp 2 x ∈ Ω)
    {ζ : ℝ × (Fin d → ℝ) → ℝ} (hζ : IsC2Bdd ζ) {R : ℝ} (l0 : Ch04d.IsLoc R ζ)
    (l1 : Ch04d.IsLoc R (dT ζ)) (l2 : ∀ i, Ch04d.IsLoc R (dX ζ i))
    (l3 : ∀ i j, Ch04d.IsLoc R (dXX ζ i j))
    (hζK : ∀ z : ℝ × (Fin d → ℝ), z.2 ∉ Kc → ζ z = 0 ∧ ∀ i, dX ζ i z = 0) (T : WithBot ℝ) :
    ∀ w wt wx wxx, IsW12pSobolev p (halfSpace d ⊥) w wt wx wxx →
      IsW01pZero p (parabolicCyl Ω T) (obliqueOpB β γ (fun z => w z * ζ z)
        (fun i z => wx i z * ζ z + w z * dX ζ i z)) := by
  intro w wt wx wxx hw
  refine isW01pZero_obliqueOpB_of_compact_support hd hp1 hp hΩ hK hθ β γ hβ_lipx hβ_holt
    hβ_bdd hγ_lipx hγ_holt hγ_bdd hKc hKcΩ
    (Ch04d.isW12pSobolev_mul_loc hp1 le_rfl hp hw hζ l0 l1 l2 l3) (fun z hz => ?_) T
  obtain ⟨h0, h1⟩ := hζK z hz
  exact ⟨by simp [h0], fun i => by simp [h0, h1 i]⟩

end ReactionDiffusionLib.ParabolicOblique.Assembly
end

/-!
## Interior pieces of the regulariser

*Model.* For a constant matrix `A` in Krylov's class (`IsCh4Coeff κ`), `λ > 0` and
`H ∈ L_p(ℝ^{d+1}_T)` there is `w ∈ W^{1,2}_p(ℝ^{d+1}_T)` with `w_t + A^{ij}D_{ij}w − λw = H` and
`‖w_t‖ + ‖D²w‖ + √λ‖Dw‖ + λ‖w‖ ≤ N‖H‖`, `N = N(d, κ, p)` (`exists_interior_model`; Krylov,
Theorem 4.3.8 (i), and the interpolation `√λ‖Dw‖ ≤ 2d(‖D²w‖ + λ‖w‖)`).

*Piece.* Let `Q ⊆ ℝ^{d+1}_T`, `h ∈ L_p(Q)`, `φ` a weight with `|φ| ≤ 1`, `|φ| ≤ |χ|`, and `ζ` a
`C²` cut-off with compact support, `ζφ = φ`. Solve the model with `H = 1_Q φ h` and put
`U = ζw`. Then `U ∈ W^{1,2}_p(Q)`, and the error `LU − φh` vanishes where `ζ` and its derivatives
vanish and satisfies `‖LU − φh‖ ≤ N(d²ε + C₁λ^{-1/2} + C₀λ^{-1})‖χh‖` (`interior_piece`), where
`ε` bounds `|ζ(a − A)|`. The boundary condition `BU ∈ W̊^{0,1}_p(Q)` is an explicit hypothesis
(`hB`): for interior pieces `ζ` vanishes near the lateral boundary. This is the hypothesis
`hpiece` of `approxSolver_of_pieces` for one interior index.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  Theorem 4.3.8 and §8.4 (partitions of unity and the regularizer; elliptic case).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {d : ℕ}

/-- **The interior model with the four-term norm.** -/
theorem exists_interior_model (d : ℕ) {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p < ∞) :
    ∃ N : ℝ≥0, ∀ A : Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ (fun _ => A) →
      ∀ lam : ℝ, 0 < lam → ∀ (T : WithBot ℝ) (H : ℝ × (Fin d → ℝ) → ℂ),
        MemLp H p (volume.restrict (halfSpace d T)) →
        ∃ w wt wx wxx, IsW12pSobolev p (halfSpace d T) w wt wx wxx ∧
          (∀ᵐ z ∂(volume.restrict (halfSpace d T)),
            wt z + ∑ i, ∑ j, (A i j : ℂ) * wxx i j z - (lam : ℂ) * w z = H z) ∧
          wNormH p (halfSpace d T) lam w wt wx wxx ≤
            (N : ℝ≥0∞) * eLpNorm H p (volume.restrict (halfSpace d T)) := by
  obtain ⟨N, hN⟩ := (krylov_thm_4_3_8 d hκ hp hp').1
  refine ⟨(1 + 2 * (d : ℝ≥0)) * N, fun A hA lam hlam T H hH => ?_⟩
  obtain ⟨hex, hest⟩ := hN (fun _ => A) hA lam hlam T
  obtain ⟨w, wt, wx, wxx, hw, heq, -⟩ := hex H hH
  have heq' : ∀ᵐ z ∂(volume.restrict (halfSpace d T)),
      wt z + ∑ i, ∑ j, (A i j : ℂ) * wxx i j z - (lam : ℂ) * w z = H z :=
    heq.mono fun z hz => by rw [← hz]; simp only [modelOp]; ring
  refine ⟨w, wt, wx, wxx, hw, heq', ?_⟩
  set μ := volume.restrict (halfSpace d T)
  have hX := hest w wt wx wxx hw
  rw [eLpNorm_congr_ae heq] at hX
  have hG := sqrt_mul_eLpNorm_gradNorm_le_of_invariant hp hp'.ne
    (isOpen_halfSpace d T).measurableSet (fun i z hz r _ => halfSpace_add_mem T i hz r) hw hlam
  set a := eLpNorm wt p μ
  set b := eLpNorm (hessNorm wxx) p μ
  set c := ENNReal.ofReal (Real.sqrt lam) * eLpNorm (gradNorm wx) p μ
  set e := ENNReal.ofReal lam * eLpNorm w p μ
  have hc : c ≤ 2 * (d : ℝ≥0∞) * (a + b + e) :=
    hG.trans (mul_le_mul_of_nonneg_left (by rw [add_assoc]; exact le_add_self) zero_le)
  calc wNormH p (halfSpace d T) lam w wt wx wxx = (a + b + e) + c := by
        simp only [wNormH, a, b, c, e, μ]; ring
    _ ≤ (a + b + e) + 2 * (d : ℝ≥0∞) * (a + b + e) := add_le_add le_rfl hc
    _ = (1 + 2 * (d : ℝ≥0∞)) * (a + b + e) := by ring
    _ ≤ (1 + 2 * (d : ℝ≥0∞)) * ((N : ℝ≥0∞) * eLpNorm H p μ) :=
        mul_le_mul_of_nonneg_left hX zero_le
    _ = _ := by push_cast; ring

/-- The four-term norm is monotone in the domain. -/
theorem wNormH_mono {p : ℝ≥0∞} {Ω Ω' : Set (ℝ × (Fin d → ℝ))} (hs : Ω' ⊆ Ω) (lam : ℝ)
    (u ut : ℝ × (Fin d → ℝ) → ℂ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) :
    wNormH p Ω' lam u ut ux uxx ≤ wNormH p Ω lam u ut ux uxx := by
  have hle : volume.restrict Ω' ≤ volume.restrict Ω := Measure.restrict_mono hs le_rfl
  simp only [wNormH]
  gcongr

/-- Measurability of `Lu` from measurable coefficients and components. -/
theorem aestronglyMeasurable_obliqueOpL {μ : Measure (ℝ × (Fin d → ℝ))}
    {a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : Fin d → ℝ × (Fin d → ℝ) → ℝ}
    {c : ℝ × (Fin d → ℝ) → ℝ} (ha : ∀ i j, AEStronglyMeasurable (fun z => a z i j) μ)
    (hb : ∀ i, AEStronglyMeasurable (b i) μ) (hc : AEStronglyMeasurable c μ) (lam : ℝ)
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} (hu : AEStronglyMeasurable u μ)
    (hut : AEStronglyMeasurable ut μ) (hux : ∀ i, AEStronglyMeasurable (ux i) μ)
    (huxx : ∀ i j, AEStronglyMeasurable (uxx i j) μ) :
    AEStronglyMeasurable (obliqueOpL a b c lam u ut ux uxx) μ := by
  have hR : ∀ {m : ℝ × (Fin d → ℝ) → ℝ}, AEStronglyMeasurable m μ →
      AEStronglyMeasurable (fun z => (m z : ℂ)) μ := fun hm =>
    Complex.continuous_ofReal.comp_aestronglyMeasurable hm
  exact ((((hut.add (Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
    Finset.aestronglyMeasurable_fun_sum _ fun j _ => (hR (ha i j)).mul (huxx i j))).add
    (Finset.aestronglyMeasurable_fun_sum _ fun i _ => (hR (hb i)).mul (hux i))).add
    ((hR hc).mul hu)).sub (aestronglyMeasurable_const.mul hu))

/-- **An interior piece of the regulariser.** See the section docstring. The model is the
hypothesis `hmodel` (supplied by `exists_interior_model`). -/
theorem interior_piece {p : ℝ≥0∞} (hp : 1 < p) (hp' : p < ∞) {T : WithBot ℝ}
    {Q : Set (ℝ × (Fin d → ℝ))} (hQ : MeasurableSet Q) (hQT : Q ⊆ halfSpace d T)
    (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (c : ℝ × (Fin d → ℝ) → ℝ) (β : Fin d → ℝ × (Fin d → ℝ) → ℝ) (γ : ℝ × (Fin d → ℝ) → ℝ)
    {lam : ℝ} (hlam : 0 < lam) (A : Matrix (Fin d) (Fin d) ℝ) {N : ℝ≥0}
    (hmodel : ∀ H : ℝ × (Fin d → ℝ) → ℂ, MemLp H p (volume.restrict (halfSpace d T)) →
      ∃ w wt wx wxx, IsW12pSobolev p (halfSpace d T) w wt wx wxx ∧
        (∀ᵐ z ∂(volume.restrict (halfSpace d T)),
          wt z + ∑ i, ∑ j, (A i j : ℂ) * wxx i j z - (lam : ℂ) * w z = H z) ∧
        wNormH p (halfSpace d T) lam w wt wx wxx ≤
          (N : ℝ≥0∞) * eLpNorm H p (volume.restrict (halfSpace d T)))
    {ζ : ℝ × (Fin d → ℝ) → ℝ} (hζ : IsC2Bdd ζ) {R : ℝ} (l0 : Ch04d.IsLoc R ζ)
    (l1 : Ch04d.IsLoc R (dT ζ)) (l2 : ∀ i, Ch04d.IsLoc R (dX ζ i))
    (l3 : ∀ i j, Ch04d.IsLoc R (dXX ζ i j)) {ε Ka K Λ : ℝ} (hε : 0 ≤ ε) (hKa : 0 ≤ Ka)
    (hK : 0 ≤ K) (hΛ : 0 ≤ Λ) (hζ1 : ∀ z, |ζ z| ≤ 1) (hζt : ∀ z, |dT ζ z| ≤ Λ)
    (hζx : ∀ i z, |dX ζ i z| ≤ Λ) (hζxx : ∀ i j z, |dXX ζ i j z| ≤ Λ)
    (hosc : ∀ᵐ z ∂(volume.restrict Q), ∀ i j, |ζ z * (a z i j - A i j)| ≤ ε)
    (ham : ∀ i j, AEStronglyMeasurable (fun z => a z i j) (volume.restrict Q))
    (hbm : ∀ i, AEStronglyMeasurable (b i) (volume.restrict Q))
    (hcm : AEStronglyMeasurable c (volume.restrict Q))
    (ha : ∀ᵐ z ∂(volume.restrict Q), ∀ i j, |a z i j| ≤ Ka)
    (hb : ∀ᵐ z ∂(volume.restrict Q), ∀ i, |b i z| ≤ K)
    (hc : ∀ᵐ z ∂(volume.restrict Q), |c z| ≤ K)
    (hB : ∀ w wt wx wxx, IsW12pSobolev p (halfSpace d T) w wt wx wxx →
      IsW01pZero p Q (obliqueOpB β γ (fun z => w z * ζ z)
        (fun i z => wx i z * ζ z + w z * dX ζ i z)))
    {φ χ : ℝ × (Fin d → ℝ) → ℝ} (hφm : AEStronglyMeasurable φ (volume.restrict Q))
    (hζφ : ∀ z, ζ z * φ z = φ z) (hφ1 : ∀ z, |φ z| ≤ 1) (hφχ : ∀ z, |φ z| ≤ |χ z|)
    {S : Set (ℝ × (Fin d → ℝ))}
    (hS : ∀ z ∉ S, ζ z = 0 ∧ dT ζ z = 0 ∧ (∀ i, dX ζ i z = 0) ∧ ∀ i j, dXX ζ i j z = 0)
    {h : ℝ × (Fin d → ℝ) → ℂ} (hh : MemLp h p (volume.restrict Q)) :
    ∃ u ut ux uxx,
      IsW12pSobolev p Q u ut ux uxx ∧ IsW01pZero p Q (obliqueOpB β γ u ux) ∧
      MemLp (fun z => obliqueOpL a b c lam u ut ux uxx z - (φ z : ℂ) * h z) p
        (volume.restrict Q) ∧
      (∀ᵐ z ∂(volume.restrict Q), z ∉ S →
        obliqueOpL a b c lam u ut ux uxx z - (φ z : ℂ) * h z = 0) ∧
      eLpNorm (fun z => obliqueOpL a b c lam u ut ux uxx z - (φ z : ℂ) * h z) p
          (volume.restrict Q) ≤
        (N : ℝ≥0∞) * ENNReal.ofReal ((d : ℝ) ^ 2 * ε +
          ((d : ℝ) * K + 2 * (d : ℝ) ^ 2 * Ka * Λ) * (Real.sqrt lam)⁻¹ +
          (K + Λ + (d : ℝ) ^ 2 * Ka * Λ + (d : ℝ) * K * Λ) * lam⁻¹) *
          eLpNorm (fun z => χ z • h z) p (volume.restrict Q) := by
  set μQ := volume.restrict Q
  set μT := volume.restrict (halfSpace d T)
  have hres : μT.restrict Q = μQ := by
    rw [Measure.restrict_restrict hQ, inter_eq_left.2 hQT]
  set F : ℝ × (Fin d → ℝ) → ℂ := fun z => (φ z : ℂ) * h z with hF
  have hFm : AEStronglyMeasurable F μQ :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hφm).mul hh.aestronglyMeasurable
  have hFn : ∀ z, ‖F z‖ ≤ ‖h z‖ := fun z => by
    rw [hF, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hφ1 z)
  have hFLp : MemLp F p μQ := hh.of_le hFm (Eventually.of_forall hFn)
  have hHLp : MemLp (Q.indicator F) p μT := by
    rw [memLp_indicator_iff_restrict hQ.nullMeasurableSet, hres]; exact hFLp
  have hHn : eLpNorm (Q.indicator F) p μT = eLpNorm F p μQ := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hQ.nullMeasurableSet, hres]
  obtain ⟨w, wt, wx, wxx, hw, heq, hwN⟩ := hmodel _ hHLp
  have heqQ : ∀ᵐ z ∂μQ, wt z + ∑ i, ∑ j, (A i j : ℂ) * wxx i j z - (lam : ℂ) * w z = F z := by
    have h1 : ∀ᵐ z ∂μQ,
        wt z + ∑ i, ∑ j, (A i j : ℂ) * wxx i j z - (lam : ℂ) * w z = Q.indicator F z :=
      ae_restrict_of_ae_restrict_of_subset hQT heq
    filter_upwards [h1, ae_restrict_mem hQ] with z hz hzQ
    rw [hz, indicator_of_mem hzQ]
  have hHF : ∀ z, (ζ z : ℂ) * F z = F z := fun z => by
    simp only [hF, ← mul_assoc, ← Complex.ofReal_mul, hζφ z]
  have hU := Ch04d.isW12pSobolev_mul_loc hp.le le_rfl hp'.ne hw hζ l0 l1 l2 l3
  have hUQ := HalfSpaceNeumann.isW12pSobolev_mono hU hQT
  have hwQm : AEStronglyMeasurable w μQ :=
    (HalfSpaceNeumann.isW12pSobolev_mono hw hQT).1.aestronglyMeasurable
  have hEm : AEStronglyMeasurable (fun z => obliqueOpL a b c lam (fun z => w z * ζ z)
      (fun z => wt z * ζ z + w z * dT ζ z) (fun i z => wx i z * ζ z + w z * dX ζ i z)
      (fun i j z => wxx i j z * ζ z + wx i z * dX ζ j z + (wx j z * dX ζ i z +
        w z * dXX ζ i j z)) z - F z) μQ :=
    (aestronglyMeasurable_obliqueOpL ham hbm hcm lam hUQ.1.aestronglyMeasurable
      hUQ.2.1.aestronglyMeasurable (fun i => (hUQ.2.2.1 i).aestronglyMeasurable)
      fun i j => (hUQ.2.2.2.1 i j).aestronglyMeasurable).sub hFm
  have hE := eLpNorm_obliqueOpL_cut_sub_le (Ω := Q) hp.le a b c hlam A hwQm hε hKa hK hΛ hEm
    heqQ hHF hosc ha hb hc hζ1 hζt hζx hζxx
  have hwQ : wNormH p Q lam w wt wx wxx ≤ (N : ℝ≥0∞) * eLpNorm F p μQ :=
    (wNormH_mono hQT lam w wt wx wxx).trans (hHn ▸ hwN)
  have hFχ : eLpNorm F p μQ ≤ eLpNorm (fun z => χ z • h z) p μQ := by
    refine eLpNorm_mono_ae hFm (Eventually.of_forall fun z => ?_)
    rw [hF, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hφχ z) (norm_nonneg _)
  set δ₀ := ENNReal.ofReal ((d : ℝ) ^ 2 * ε +
    ((d : ℝ) * K + 2 * (d : ℝ) ^ 2 * Ka * Λ) * (Real.sqrt lam)⁻¹ +
    (K + Λ + (d : ℝ) ^ 2 * Ka * Λ + (d : ℝ) * K * Λ) * lam⁻¹)
  have hE' : eLpNorm (fun z => obliqueOpL a b c lam (fun z => w z * ζ z)
      (fun z => wt z * ζ z + w z * dT ζ z) (fun i z => wx i z * ζ z + w z * dX ζ i z)
      (fun i j z => wxx i j z * ζ z + wx i z * dX ζ j z + (wx j z * dX ζ i z +
        w z * dXX ζ i j z)) z - F z) p μQ ≤ δ₀ * ((N : ℝ≥0∞) * eLpNorm F p μQ) :=
    hE.trans (mul_le_mul_of_nonneg_left hwQ zero_le)
  have hlt := lt_of_le_of_lt hE' (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top ENNReal.coe_lt_top hFLp.eLpNorm_lt_top))
  refine ⟨_, _, _, _, hUQ, hB w wt wx wxx hw, hlt, ?_, ?_⟩
  · refine Eventually.of_forall fun z hz => ?_
    obtain ⟨h0, h1, h2, h3⟩ := hS z hz
    exact obliqueOpL_cut_sub_eq_zero a b c lam w wt F wx wxx ζ (dT ζ) (dX ζ) (dXX ζ) z
      (hHF z) h0 h1 h2 h3
  · calc _ ≤ δ₀ * ((N : ℝ≥0∞) * eLpNorm F p μQ) := hE'
      _ ≤ δ₀ * ((N : ℝ≥0∞) * eLpNorm (fun z => χ z • h z) p μQ) := by gcongr
      _ = _ := by ring

end ReactionDiffusionLib.ParabolicOblique.Assembly
end

/-!
## The interior pieces of the lattice regulariser

Let `Q = (T, ∞) × Ω` with `Ω` open, `r > 0`, and let `q ∈ ℤ × ℤ^d` be an *interior* lattice index:
the spatial part of the enlarged box `latEnl r q`, the closed box `latSpBox r q`, lies in `Ω`.
Freeze the leading coefficients at a matrix `A` (in Krylov's class) with
`|a(z) − A| ≤ ε` on `Q ∩ latEnl r q`, and let `ζ_q = boxCut r q` be the smooth cut-off of the
lattice box. Then for every `h ∈ L_p(Q)` there is a piece `U ∈ W^{1,2}_p(Q)` with
`BU ∈ W̊^{0,1}_p(Q)` whose error `LU − φ_q h` (`φ_q = latInd r q`) vanishes outside
`latEnl r q` and satisfies
`‖LU − φ_q h‖_p ≤ N (d²ε + (dK + 2d²K_aΛ)λ^{−1/2} + (K + Λ + d²K_aΛ + dKΛ)λ^{−1}) ‖φ_q h‖_p`,
`Λ = latLam d r` (`interior_lattice_piece`). This is the hypothesis `hpiece` of
`approxSolver_of_pieces'` for the interior indices, with `χ_q = φ_q` and `S_q = latEnl r q`.

The model is solved on the whole space (`T = ⊥` in `interior_piece`); the boundary condition
`hB` holds because `ζ_q` has compact spatial support in `Ω` (`hB_interior_of_compact_support`).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  Theorem 4.3.8 and §8.4 (partitions of unity and the regularizer; elliptic case).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The spatial part of the enlarged box `latEnl r q`. -/
def latSpBox (r : ℝ) (q : ℤ × (Fin d → ℤ)) : Set (Fin d → ℝ) :=
  {x | ∀ i, (q.2 i : ℝ) - 1 ≤ x i / r ∧ x i / r ≤ q.2 i + 2}

theorem latSpBox_eq_Icc {r : ℝ} (hr : 0 < r) (q : ℤ × (Fin d → ℤ)) :
    latSpBox r q = Icc (fun i => ((q.2 i : ℝ) - 1) * r) (fun i => ((q.2 i : ℝ) + 2) * r) := by
  ext x
  simp only [latSpBox, mem_ofPred_eq, mem_Icc, Pi.le_def, le_div_iff₀ hr, div_le_iff₀ hr]
  exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩, fun h i => ⟨h.1 i, h.2 i⟩⟩

theorem isCompact_latSpBox {r : ℝ} (hr : 0 < r) (q : ℤ × (Fin d → ℤ)) :
    IsCompact (latSpBox r q) := by
  rw [latSpBox_eq_Icc hr]
  exact isCompact_Icc

theorem mem_latSpBox_of_mem_latEnl {r : ℝ} {q : ℤ × (Fin d → ℤ)} {z : ℝ × (Fin d → ℝ)}
    (hz : z ∈ latEnl r q) : z.2 ∈ latSpBox r q := fun i => hz.2.2 i

/-- **The interior lattice piece** (the hypothesis `hpiece` of `approxSolver_of_pieces'` for an
interior index `q`). -/
theorem interior_lattice_piece (hd : 0 < d) {p : ℝ≥0∞} (hp : 1 < p) (hp' : p < ∞)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) {K θ : ℝ} (hK : 0 ≤ K) (hθ : 0 < θ)
    (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (c : ℝ × (Fin d → ℝ) → ℝ) (β : Fin d → ℝ × (Fin d → ℝ) → ℝ) (γ : ℝ × (Fin d → ℝ) → ℝ)
    (hβ_lipx : ∀ i, ∃ L : ℝ≥0, ∀ t : ℝ, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |β i (t, WithLp.ofLp x) - β i (t, WithLp.ofLp y)| ≤ L * dist x y)
    (hβ_holt : ∀ i, ∃ L : ℝ≥0, ∀ t s : ℝ, ∀ x ∈ closure Ω,
      |β i (t, WithLp.ofLp x) - β i (s, WithLp.ofLp x)| ≤ L * |t - s| ^ θ)
    (hβ_bdd : ∀ i, ∀ z ∈ closure (parabolicCyl Ω ⊥), |β i z| ≤ K)
    (hγ_lipx : ∃ L : ℝ≥0, ∀ t : ℝ, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |γ (t, WithLp.ofLp x) - γ (t, WithLp.ofLp y)| ≤ L * dist x y)
    (hγ_holt : ∃ L : ℝ≥0, ∀ t s : ℝ, ∀ x ∈ closure Ω,
      |γ (t, WithLp.ofLp x) - γ (s, WithLp.ofLp x)| ≤ L * |t - s| ^ θ)
    (hγ_bdd : ∀ z ∈ closure (parabolicCyl Ω ⊥), |γ z| ≤ K)
    {lam : ℝ} (hlam : 0 < lam) (A : Matrix (Fin d) (Fin d) ℝ) {N : ℝ≥0}
    (hmodel : ∀ H : ℝ × (Fin d → ℝ) → ℂ, MemLp H p (volume.restrict (halfSpace d ⊥)) →
      ∃ w wt wx wxx, IsW12pSobolev p (halfSpace d ⊥) w wt wx wxx ∧
        (∀ᵐ z ∂(volume.restrict (halfSpace d ⊥)),
          wt z + ∑ i, ∑ j, (A i j : ℂ) * wxx i j z - (lam : ℂ) * w z = H z) ∧
        wNormH p (halfSpace d ⊥) lam w wt wx wxx ≤
          (N : ℝ≥0∞) * eLpNorm H p (volume.restrict (halfSpace d ⊥)))
    (T : WithBot ℝ) {r : ℝ} (hr : 0 < r) (q : ℤ × (Fin d → ℤ))
    (hint : ∀ x ∈ latSpBox r q, WithLp.toLp 2 x ∈ Ω) {ε Ka Kb : ℝ} (hε : 0 ≤ ε)
    (hKa : 0 ≤ Ka) (hKb : 0 ≤ Kb)
    (hosc : ∀ z ∈ parabolicCyl Ω T, z ∈ latEnl r q → ∀ i j, |a z i j - A i j| ≤ ε)
    (ham : ∀ i j, AEStronglyMeasurable (fun z => a z i j) (volume.restrict (parabolicCyl Ω T)))
    (hbm : ∀ i, AEStronglyMeasurable (b i) (volume.restrict (parabolicCyl Ω T)))
    (hcm : AEStronglyMeasurable c (volume.restrict (parabolicCyl Ω T)))
    (ha : ∀ᵐ z ∂(volume.restrict (parabolicCyl Ω T)), ∀ i j, |a z i j| ≤ Ka)
    (hb : ∀ᵐ z ∂(volume.restrict (parabolicCyl Ω T)), ∀ i, |b i z| ≤ Kb)
    (hc : ∀ᵐ z ∂(volume.restrict (parabolicCyl Ω T)), |c z| ≤ Kb)
    {h : ℝ × (Fin d → ℝ) → ℂ} (hh : MemLp h p (volume.restrict (parabolicCyl Ω T))) :
    ∃ u ut ux uxx,
      IsW12pSobolev p (parabolicCyl Ω T) u ut ux uxx ∧
      IsW01pZero p (parabolicCyl Ω T) (obliqueOpB β γ u ux) ∧
      MemLp (fun z => obliqueOpL a b c lam u ut ux uxx z - (latInd r q z : ℂ) * h z) p
        (volume.restrict (parabolicCyl Ω T)) ∧
      (∀ᵐ z ∂(volume.restrict (parabolicCyl Ω T)), z ∉ latEnl r q →
        obliqueOpL a b c lam u ut ux uxx z - (latInd r q z : ℂ) * h z = 0) ∧
      eLpNorm (fun z => obliqueOpL a b c lam u ut ux uxx z - (latInd r q z : ℂ) * h z) p
          (volume.restrict (parabolicCyl Ω T)) ≤
        (N : ℝ≥0∞) * ENNReal.ofReal ((d : ℝ) ^ 2 * ε +
          ((d : ℝ) * Kb + 2 * (d : ℝ) ^ 2 * Ka * latLam d r) * (Real.sqrt lam)⁻¹ +
          (Kb + latLam d r + (d : ℝ) ^ 2 * Ka * latLam d r + (d : ℝ) * Kb * latLam d r) *
            lam⁻¹) *
          eLpNorm (fun z => latInd r q z • h z) p (volume.restrict (parabolicCyl Ω T)) := by
  have hQm : MeasurableSet (parabolicCyl Ω T) := (isOpen_parabolicCyl hΩ T).measurableSet
  obtain ⟨l0, l1, l2, l3⟩ := isLoc_boxCut hr q
  have hζK : ∀ z : ℝ × (Fin d → ℝ), z.2 ∉ latSpBox r q →
      boxCut r q z = 0 ∧ ∀ i, dX (boxCut r q) i z = 0 := fun z hz => by
    have hzE : z ∉ latEnl r q := fun h => hz (mem_latSpBox_of_mem_latEnl h)
    exact ⟨(boxCut_derivs_eq_zero r q hzE).1, (boxCut_derivs_eq_zero r q hzE).2.2.1⟩
  have hB := hB_interior_of_compact_support hd hp.le hp'.ne hΩ hK hθ β γ hβ_lipx hβ_holt
    hβ_bdd hγ_lipx hγ_holt hγ_bdd (isCompact_latSpBox hr q) hint (isC2Bdd_boxCut hr q) l0 l1
    l2 l3 hζK T
  have hosc' : ∀ᵐ z ∂(volume.restrict (parabolicCyl Ω T)),
      ∀ i j, |boxCut r q z * (a z i j - A i j)| ≤ ε := by
    refine ae_restrict_of_forall_mem hQm fun z hz i j => ?_
    by_cases hzE : z ∈ latEnl r q
    · rw [abs_mul]
      calc |boxCut r q z| * |a z i j - A i j| ≤ 1 * ε :=
            mul_le_mul (abs_boxCut_le_one r q z) (hosc z hz hzE i j) (abs_nonneg _)
              zero_le_one
        _ = ε := one_mul ε
    · rw [(boxCut_derivs_eq_zero r q hzE).1, zero_mul, abs_zero]
      exact hε
  exact interior_piece hp hp' (T := ⊥) hQm (fun z _ => WithBot.bot_lt_coe z.1) a b c β γ hlam
    A hmodel (isC2Bdd_boxCut hr q) l0 l1 l2 l3 hε hKa hKb (latLam_nonneg hr)
    (abs_boxCut_le_one r q) (abs_dT_boxCut_le hr q) (abs_dX_boxCut_le hr q)
    (abs_dXX_boxCut_le hr q) hosc' ham hbm hcm ha hb hc hB
    (measurable_latInd r q).aestronglyMeasurable (boxCut_mul_latInd r q)
    (abs_latInd_le_one r q) (fun z => le_rfl) (fun z hz => boxCut_derivs_eq_zero r q hz) hh

end ReactionDiffusionLib.ParabolicOblique.Assembly
end
