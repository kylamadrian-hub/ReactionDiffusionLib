/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Analysis.EllipticPDE.C11BoundaryGeometry
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.BoundaryCoeffRegularity
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Solvability

/-!
# Assembly of the bounded-domain oblique/Robin theorem

The bounded-domain oblique/Robin theorem from three inputs: the a-priori estimate, the
regulariser and the lift of the boundary data.

Sections, in dependency order (each keeps its own docstring, `open`s and
`variable`s):

* Assembly of the bounded-domain oblique/Robin theorem from three inputs

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001.
-/

/-!
## Assembly of the bounded-domain oblique/Robin theorem from three inputs

The target `ReactionDiffusionLib.ParabolicOblique.parabolic_obliqueRobin_W12p` asks for some
`λ₀ > 0` and `N` such that for every `T ∈ [−∞, ∞)` and `λ ≥ λ₀` (i) the problem
`Lu = f` in `Q_T = (T, ∞) × Ω`, `Bu − g ∈ W̊^{0,1}_p(Q_T)` has a unique solution
`u ∈ W^{1,2}_p(Q_T)` and (ii) the a-priori estimate holds. Since `λ₀` is existential, no
reduction to small `λ` is needed: `λ₀` may be enlarged at will.

This section reduces the target to three inputs, stated as propositions on `Q = Q_T`:
* `ObliqueEstimate`: the inequality of part (ii) at one `(Q, λ, N)`;
* `ObliqueRegulariser`: an approximate solver for `g = 0`
  (`∀ h ∈ L_p(Q), ∃ u ∈ W^{1,2}_p(Q)` with `Bu ∈ W̊^{0,1}_p(Q)` and `‖Lu − h‖ ≤ ½‖h‖`);
* `ObliqueLift`: for every `g ∈ G(Q)` some `w ∈ W^{1,2}_p(Q)` with `Bw − g ∈ W̊^{0,1}_p(Q)`
  (no bound on `w` is needed for existence).

Existence for `g = 0` is the iteration `exists_solution_of_regulariser`, whose two operator
inputs are discharged from the hypotheses of the target theorem (`eLpNorm_obliqueOpL_le_of_frozen`,
`hBclosed_of_frozen`). The inhomogeneous boundary datum is removed by the lift: with
`Bw − g ∈ W̊`, solve `Lv = f − Lw`, `Bv ∈ W̊`, and put `u = v + w`. Uniqueness is
`ae_eq_of_estimate`.

### Main statements

* `exists_solution_of_lift`: existence with boundary datum `g` on any `Q`, from the estimate,
  the regulariser, the lift and the two operator inputs.
* `exists_solution_of_frozen`: the same on `Q_T` with the operator inputs discharged from the
  hypotheses of the target theorem.
* `parabolic_obliqueRobin_W12p_of_inputs`: the type of the target theorem with the three inputs
  as additional explicit hypotheses.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  Theorem 4.3.8 and §8.5 (existence from the a-priori estimate and an approximate solver).
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  (6.76) (uniform obliqueness).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov TauCeti.PDE
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The inequality of part (ii) of the target theorem on a set `Q`, for one `λ` and `N`. -/
def ObliqueEstimate (p : ℝ≥0∞) (Q : Set (ℝ × (Fin d → ℝ)))
    (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (c : ℝ × (Fin d → ℝ) → ℝ) (β : Fin d → ℝ × (Fin d → ℝ) → ℝ) (γ : ℝ × (Fin d → ℝ) → ℝ)
    (lam : ℝ) (N : ℝ≥0) : Prop :=
  ∀ u ut ux uxx, IsW12pSobolev p Q u ut ux uxx →
    ∀ g gt gx, IsLiftClassG p Q g gt gx →
      IsW01pZero p Q (fun z => ∑ i, (β i z : ℂ) * ux i z + (γ z : ℂ) * u z - g z) →
      eLpNorm ut p (volume.restrict Q) +
          eLpNorm (hessNorm uxx) p (volume.restrict Q) +
          ENNReal.ofReal (Real.sqrt lam) * eLpNorm (gradNorm ux) p (volume.restrict Q) +
          ENNReal.ofReal lam * eLpNorm u p (volume.restrict Q) ≤
        (N : ℝ≥0∞) *
          (eLpNorm (fun z => ut z + ∑ i, ∑ j, (a z i j : ℂ) * uxx i j z +
              ∑ i, (b i z : ℂ) * ux i z + (c z : ℂ) * u z - (lam : ℂ) * u z) p
              (volume.restrict Q) +
            eLpNorm (gradNorm gx) p (volume.restrict Q) +
            ENNReal.ofReal (Real.sqrt lam) * eLpNorm g p (volume.restrict Q) +
            ENNReal.ofReal (Real.sqrt lam)⁻¹ * eLpNorm gt p (volume.restrict Q))

/-- An approximate solver for the homogeneous boundary condition on `Q` (the hypothesis `hreg`
of `exists_solution_of_regulariser`). -/
def ObliqueRegulariser (p : ℝ≥0∞) (Q : Set (ℝ × (Fin d → ℝ)))
    (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (c : ℝ × (Fin d → ℝ) → ℝ) (β : Fin d → ℝ × (Fin d → ℝ) → ℝ) (γ : ℝ × (Fin d → ℝ) → ℝ)
    (lam : ℝ) : Prop :=
  ∀ h, MemLp h p (volume.restrict Q) → ∃ u ut ux uxx,
    IsW12pSobolev p Q u ut ux uxx ∧ IsW01pZero p Q (obliqueOpB β γ u ux) ∧
    MemLp (obliqueOpL a b c lam u ut ux uxx - h) p (volume.restrict Q) ∧
    eLpNorm (obliqueOpL a b c lam u ut ux uxx - h) p (volume.restrict Q) ≤
      2⁻¹ * eLpNorm h p (volume.restrict Q)

/-- A lift of the boundary data: for every `g ∈ G(Q)` some `w ∈ W^{1,2}_p(Q)` has
`Bw − g ∈ W̊^{0,1}_p(Q)`. -/
def ObliqueLift (p : ℝ≥0∞) (Q : Set (ℝ × (Fin d → ℝ))) (β : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (γ : ℝ × (Fin d → ℝ) → ℝ) : Prop :=
  ∀ g gt gx, IsLiftClassG p Q g gt gx → ∃ w wt wx wxx,
    IsW12pSobolev p Q w wt wx wxx ∧ IsW01pZero p Q (fun z => obliqueOpB β γ w wx z - g z)

/-- The estimate at `g = 0`, in the form `hest` of `exists_solution_of_regulariser`. -/
theorem wNormH_le_of_obliqueEstimate {p : ℝ≥0∞} {Q : Set (ℝ × (Fin d → ℝ))}
    {a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : Fin d → ℝ × (Fin d → ℝ) → ℝ}
    {c : ℝ × (Fin d → ℝ) → ℝ} {β : Fin d → ℝ × (Fin d → ℝ) → ℝ} {γ : ℝ × (Fin d → ℝ) → ℝ}
    {lam : ℝ} {N : ℝ≥0} (hE : ObliqueEstimate p Q a b c β γ lam N) :
    ∀ u ut ux uxx, IsW12pSobolev p Q u ut ux uxx → IsW01pZero p Q (obliqueOpB β γ u ux) →
      wNormH p Q lam u ut ux uxx ≤ (N : ℝ≥0∞) * eLpNorm (obliqueOpL a b c lam u ut ux uxx) p
        (volume.restrict Q) := by
  intro u ut ux uxx hu hB
  have hB0 : IsW01pZero p Q (fun z => ∑ i, (β i z : ℂ) * ux i z + (γ z : ℂ) * u z -
      (0 : ℝ × (Fin d → ℝ) → ℂ) z) := by
    simp only [Pi.zero_apply, sub_zero]
    exact hB
  have h := hE u ut ux uxx hu 0 0 0 (isLiftClassG_zero p Q) hB0
  have h0 : gradNorm (0 : Fin d → ℝ × (Fin d → ℝ) → ℂ) = 0 := gradNorm_zero_fun
  simp only [h0, eLpNorm_zero, mul_zero, add_zero] at h
  exact h

/-- `w12pNorm` is finite on `W^{1,2}_p(Q)`. -/
theorem w12pNorm_ne_top_of_isW12pSobolev {p : ℝ≥0∞} {Q : Set (ℝ × (Fin d → ℝ))}
    {w wt : ℝ × (Fin d → ℝ) → ℂ} {wx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {wxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} (hw : IsW12pSobolev p Q w wt wx wxx) :
    w12pNorm p Q w wt wx wxx ≠ ∞ := by
  obtain ⟨h1, h2, h3, h4, -⟩ := hw
  unfold w12pNorm
  refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
    ⟨h1.eLpNorm_lt_top.ne, h2.eLpNorm_lt_top.ne⟩, ?_⟩, ?_⟩
  · exact ENNReal.sum_ne_top.2 fun i _ => (h3 i).eLpNorm_lt_top.ne
  · exact ENNReal.sum_ne_top.2 fun i _ => ENNReal.sum_ne_top.2 fun j _ =>
      (h4 i j).eLpNorm_lt_top.ne

/-- **Existence with inhomogeneous boundary data, abstract form.** On any `Q`, for `λ ≥ 1`:
from the estimate at `g = 0` (`hest`), the regulariser (`hreg`), continuity of `L`
(`hLcont`), closedness of the boundary condition (`hBclosed`) and a lift `w` of `g`
(`Bw − g ∈ W̊`), there is `u ∈ W^{1,2}_p(Q)` with `Lu = f` a.e. and `Bu − g ∈ W̊`. Proof:
`u = v + w` with `Lv = f − Lw`, `Bv ∈ W̊`. -/
theorem exists_solution_of_lift {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {Q : Set (ℝ × (Fin d → ℝ))}
    (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (c : ℝ × (Fin d → ℝ) → ℝ) (β : Fin d → ℝ × (Fin d → ℝ) → ℝ) (γ : ℝ × (Fin d → ℝ) → ℝ)
    {lam : ℝ} (hlam : 1 ≤ lam) {N : ℝ≥0}
    (hest : ∀ u ut ux uxx, IsW12pSobolev p Q u ut ux uxx → IsW01pZero p Q (obliqueOpB β γ u ux) →
      wNormH p Q lam u ut ux uxx ≤ (N : ℝ≥0∞) * eLpNorm (obliqueOpL a b c lam u ut ux uxx) p
        (volume.restrict Q))
    (hreg : ObliqueRegulariser p Q a b c β γ lam)
    {CL : ℝ≥0∞} (hCL : CL ≠ ∞)
    (hLcont : ∀ w wt wx wxx, IsW12pSobolev p Q w wt wx wxx →
      eLpNorm (obliqueOpL a b c lam w wt wx wxx) p (volume.restrict Q) ≤
        CL * w12pNorm p Q w wt wx wxx)
    (hBclosed : ∀ (un utn : ℕ → ℝ × (Fin d → ℝ) → ℂ) (uxn : ℕ → Fin d → ℝ × (Fin d → ℝ) → ℂ)
      (uxxn : ℕ → Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) (u ut : ℝ × (Fin d → ℝ) → ℂ)
      (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ) (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ),
      (∀ n, IsW12pSobolev p Q (un n) (utn n) (uxn n) (uxxn n)) →
      IsW12pSobolev p Q u ut ux uxx →
      Tendsto (fun n => w12pNorm p Q (un n - u) (utn n - ut) (uxn n - ux) (uxxn n - uxx))
        atTop (𝓝 0) →
      (∀ n, IsW01pZero p Q (obliqueOpB β γ (un n) (uxn n))) → IsW01pZero p Q (obliqueOpB β γ u ux))
    {f : ℝ × (Fin d → ℝ) → ℂ} (hf : MemLp f p (volume.restrict Q))
    {w wt : ℝ × (Fin d → ℝ) → ℂ} {wx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {wxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} (hw : IsW12pSobolev p Q w wt wx wxx)
    {g : ℝ × (Fin d → ℝ) → ℂ} (hwg : IsW01pZero p Q (fun z => obliqueOpB β γ w wx z - g z)) :
    ∃ u ut ux uxx, IsW12pSobolev p Q u ut ux uxx ∧
      (∀ᵐ z ∂(volume.restrict Q), obliqueOpL a b c lam u ut ux uxx z = f z) ∧
      IsW01pZero p Q (fun z => obliqueOpB β γ u ux z - g z) := by
  set μ := volume.restrict Q
  have hLw_ne : eLpNorm (obliqueOpL a b c lam w wt wx wxx) p μ ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hCL (w12pNorm_ne_top_of_isW12pSobolev hw))
      (hLcont w wt wx wxx hw)
  have hLw : MemLp (obliqueOpL a b c lam w wt wx wxx) p μ :=
    hLw_ne.lt_top
  obtain ⟨v, vt, vx, vxx, hv, hLv, hBv⟩ := exists_solution_of_regulariser hp1 hp a b c β γ hlam
    hest hreg hCL hLcont hBclosed (hf.sub hLw)
  refine ⟨v + w, vt + wt, vx + wx, vxx + wxx, hv.add hw, ?_, ?_⟩
  · rw [obliqueOpL_add]
    filter_upwards [hLv] with z hz
    simp only [Pi.add_apply, hz, Pi.sub_apply, sub_add_cancel]
  · have h := hBv.add' hwg
    have e : obliqueOpB β γ v vx + (fun z => obliqueOpB β γ w wx z - g z) =
        fun z => obliqueOpB β γ (v + w) (vx + wx) z - g z := by
      funext z
      rw [obliqueOpB_add]
      simp only [Pi.add_apply]
      ring
    rwa [e] at h

/-- **Existence on `Q_T` from the hypotheses of the target theorem**, given the estimate (at this
`λ`), the regulariser and the lift on `Q_T`: for `λ ≥ 1`, every `f ∈ L_p(Q_T)` and `g ∈ G(Q_T)`
there is `u ∈ W^{1,2}_p(Q_T)` with `Lu = f` a.e. and `Bu − g ∈ W̊^{0,1}_p(Q_T)`, in the form of part
(i) of the target theorem. Continuity of `L` and closedness of the boundary condition come from
the hypotheses on `a, b, c` and `β, γ`. -/
theorem exists_solution_of_frozen {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {κ K θ : ℝ} (hκ : 0 < κ) (hK : 0 ≤ K) (hθ : 0 < θ)
    {a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : Fin d → ℝ × (Fin d → ℝ) → ℝ}
    {c : ℝ × (Fin d → ℝ) → ℝ} {β : Fin d → ℝ × (Fin d → ℝ) → ℝ} {γ : ℝ × (Fin d → ℝ) → ℝ}
    (ha_symm : ∀ z ∈ parabolicCyl Ω ⊥, ∀ i j, a z i j = a z j i)
    (ha_ell : ∀ z ∈ parabolicCyl Ω ⊥, ∀ ξ : Fin d → ℝ,
      κ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a z i j * ξ i * ξ j ∧
        ∑ i, ∑ j, a z i j * ξ i * ξ j ≤ κ⁻¹ * ∑ i, ξ i ^ 2)
    (ha_uc : ∀ i j, UniformContinuousOn (fun z => a z i j) (parabolicCyl Ω ⊥))
    (hb_meas : ∀ i, AEMeasurable (b i) (volume.restrict (parabolicCyl Ω ⊥)))
    (hb_bdd : ∀ i, ∀ z ∈ parabolicCyl Ω ⊥, |b i z| ≤ K)
    (hc_meas : AEMeasurable c (volume.restrict (parabolicCyl Ω ⊥)))
    (hc_bdd : ∀ z ∈ parabolicCyl Ω ⊥, |c z| ≤ K)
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
    (T : WithBot ℝ) {lam : ℝ} (hlam : 1 ≤ lam) {N : ℝ≥0}
    (hE : ObliqueEstimate p (parabolicCyl Ω T) a b c β γ lam N)
    (hreg : ObliqueRegulariser p (parabolicCyl Ω T) a b c β γ lam)
    (hlift : ObliqueLift p (parabolicCyl Ω T) β γ)
    {f : ℝ × (Fin d → ℝ) → ℂ} (hf : MemLp f p (volume.restrict (parabolicCyl Ω T)))
    {g gt : ℝ × (Fin d → ℝ) → ℂ} {gx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hg : IsLiftClassG p (parabolicCyl Ω T) g gt gx) :
    ∃ u ut ux uxx, IsW12pSobolev p (parabolicCyl Ω T) u ut ux uxx ∧
      (∀ᵐ z ∂(volume.restrict (parabolicCyl Ω T)),
        ut z + ∑ i, ∑ j, (a z i j : ℂ) * uxx i j z + ∑ i, (b i z : ℂ) * ux i z +
          (c z : ℂ) * u z - (lam : ℂ) * u z = f z) ∧
      IsW01pZero p (parabolicCyl Ω T)
        (fun z => ∑ i, (β i z : ℂ) * ux i z + (γ z : ℂ) * u z - g z) := by
  obtain ⟨w, wt, wx, wxx, hw, hwg⟩ := hlift g gt gx hg
  exact exists_solution_of_lift hp1 hp a b c β γ hlam (wNormH_le_of_obliqueEstimate hE) hreg
    ENNReal.ofReal_ne_top
    (fun _ _ _ _ hw' => eLpNorm_obliqueOpL_le_of_frozen hp1 hΩ hκ hK ha_symm ha_ell ha_uc
      hb_meas hb_bdd hc_meas hc_bdd (parabolicCyl_subset_bot T) lam hw')
    (hBclosed_of_frozen hp1 hΩ hK hθ hβ_lipx hβ_holt hβ_bdd hγ_lipx hγ_holt hγ_bdd T) hf hw hwg

/-- **The target theorem from three inputs.** The type is that of
`ReactionDiffusionLib.ParabolicOblique.parabolic_obliqueRobin_W12p` (binders and conclusion
verbatim), with three additional explicit hypotheses after `hobl`:
* `hest`: the a-priori estimate (ii) with some `λ₁ > 0`, `N` for all `T` and `λ ≥ λ₁`;
* `hreg`: for some `λ_E`, an approximate solver for `g = 0` on every `Q_T`, `λ ≥ λ_E`;
* `hlift`: a lift of every `g ∈ G(Q_T)` (`Bw − g ∈ W̊^{0,1}_p(Q_T)`), for every `T`.
Then `λ₀ := max λ₁ (max λ_E 1)` and the same `N` work. No reduction to small `λ` is needed,
since `λ₀` is existential in the target. -/
theorem parabolic_obliqueRobin_W12p_of_inputs (d : ℕ) (hd : 0 < d) {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p < ∞)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsC11Domain hd Ω)
    {κ K δ θ : ℝ} (hκ : 0 < κ ∧ κ < 1) (hK : 0 ≤ K) (_hδ : 0 < δ) (hθ : 1 / 2 < θ ∧ θ ≤ 1)
    (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (c : ℝ × (Fin d → ℝ) → ℝ) (β : Fin d → ℝ × (Fin d → ℝ) → ℝ) (γ : ℝ × (Fin d → ℝ) → ℝ)
    (ha_symm : ∀ z ∈ parabolicCyl Ω ⊥, ∀ i j, a z i j = a z j i)
    (ha_ell : ∀ z ∈ parabolicCyl Ω ⊥, ∀ ξ : Fin d → ℝ,
      κ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a z i j * ξ i * ξ j ∧
        ∑ i, ∑ j, a z i j * ξ i * ξ j ≤ κ⁻¹ * ∑ i, ξ i ^ 2)
    (ha_uc : ∀ i j, UniformContinuousOn (fun z => a z i j) (parabolicCyl Ω ⊥))
    (hb_meas : ∀ i, AEMeasurable (b i) (volume.restrict (parabolicCyl Ω ⊥)))
    (hb_bdd : ∀ i, ∀ z ∈ parabolicCyl Ω ⊥, |b i z| ≤ K)
    (hc_meas : AEMeasurable c (volume.restrict (parabolicCyl Ω ⊥)))
    (hc_bdd : ∀ z ∈ parabolicCyl Ω ⊥, |c z| ≤ K)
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
    (_hobl : ∀ t : ℝ, ∀ x ∈ frontier Ω,
      δ ≤ |∑ i, β i (t, WithLp.ofLp x) * c1OutwardNormal hd Ω x i|)
    (hest : ∃ lam1 : ℝ, 0 < lam1 ∧ ∃ N : ℝ≥0, ∀ T : WithBot ℝ, ∀ lam : ℝ, lam1 ≤ lam →
      ObliqueEstimate p (parabolicCyl Ω T) a b c β γ lam N)
    (hreg : ∃ lamE : ℝ, ∀ T : WithBot ℝ, ∀ lam : ℝ, lamE ≤ lam →
      ObliqueRegulariser p (parabolicCyl Ω T) a b c β γ lam)
    (hlift : ∀ T : WithBot ℝ, ObliqueLift p (parabolicCyl Ω T) β γ) :
    ∃ lam0 : ℝ, 0 < lam0 ∧ ∃ N : ℝ≥0, ∀ T : WithBot ℝ, ∀ lam : ℝ, lam0 ≤ lam →
      (∀ f : ℝ × (Fin d → ℝ) → ℂ, MemLp f p (volume.restrict (parabolicCyl Ω T)) →
        ∀ g gt gx, IsLiftClassG p (parabolicCyl Ω T) g gt gx →
          ∃ u ut ux uxx, IsW12pSobolev p (parabolicCyl Ω T) u ut ux uxx ∧
            (∀ᵐ z ∂(volume.restrict (parabolicCyl Ω T)),
              ut z + ∑ i, ∑ j, (a z i j : ℂ) * uxx i j z + ∑ i, (b i z : ℂ) * ux i z +
                (c z : ℂ) * u z - (lam : ℂ) * u z = f z) ∧
            IsW01pZero p (parabolicCyl Ω T)
              (fun z => ∑ i, (β i z : ℂ) * ux i z + (γ z : ℂ) * u z - g z) ∧
            ∀ u' ut' ux' uxx', IsW12pSobolev p (parabolicCyl Ω T) u' ut' ux' uxx' →
              (∀ᵐ z ∂(volume.restrict (parabolicCyl Ω T)),
                ut' z + ∑ i, ∑ j, (a z i j : ℂ) * uxx' i j z + ∑ i, (b i z : ℂ) * ux' i z +
                  (c z : ℂ) * u' z - (lam : ℂ) * u' z = f z) →
              IsW01pZero p (parabolicCyl Ω T)
                (fun z => ∑ i, (β i z : ℂ) * ux' i z + (γ z : ℂ) * u' z - g z) →
              u' =ᵐ[volume.restrict (parabolicCyl Ω T)] u) ∧
      ∀ u ut ux uxx, IsW12pSobolev p (parabolicCyl Ω T) u ut ux uxx →
        ∀ g gt gx, IsLiftClassG p (parabolicCyl Ω T) g gt gx →
          IsW01pZero p (parabolicCyl Ω T)
            (fun z => ∑ i, (β i z : ℂ) * ux i z + (γ z : ℂ) * u z - g z) →
          eLpNorm ut p (volume.restrict (parabolicCyl Ω T)) +
              eLpNorm (hessNorm uxx) p (volume.restrict (parabolicCyl Ω T)) +
              ENNReal.ofReal (Real.sqrt lam) *
                eLpNorm (gradNorm ux) p (volume.restrict (parabolicCyl Ω T)) +
              ENNReal.ofReal lam * eLpNorm u p (volume.restrict (parabolicCyl Ω T)) ≤
            (N : ℝ≥0∞) *
              (eLpNorm (fun z => ut z + ∑ i, ∑ j, (a z i j : ℂ) * uxx i j z +
                  ∑ i, (b i z : ℂ) * ux i z + (c z : ℂ) * u z - (lam : ℂ) * u z) p
                  (volume.restrict (parabolicCyl Ω T)) +
                eLpNorm (gradNorm gx) p (volume.restrict (parabolicCyl Ω T)) +
                ENNReal.ofReal (Real.sqrt lam) *
                  eLpNorm g p (volume.restrict (parabolicCyl Ω T)) +
                ENNReal.ofReal (Real.sqrt lam)⁻¹ *
                  eLpNorm gt p (volume.restrict (parabolicCyl Ω T))) := by
  obtain ⟨lam1, hlam1, N, hE⟩ := hest
  obtain ⟨lamE, hR⟩ := hreg
  have hp1 : 1 ≤ p := hp.le
  refine ⟨max lam1 (max lamE 1), hlam1.trans_le (le_max_left _ _), N,
    fun T lam hl => ⟨fun f hf g gt gx hg => ?_, hE T lam ((le_max_left _ _).trans hl)⟩⟩
  have hl1 : lam1 ≤ lam := (le_max_left _ _).trans hl
  have hlE : lamE ≤ lam := ((le_max_left _ _).trans (le_max_right _ _)).trans hl
  have hlam : 1 ≤ lam := ((le_max_right _ _).trans (le_max_right _ _)).trans hl
  obtain ⟨u, ut, ux, uxx, hu, hLu, hBu⟩ := exists_solution_of_frozen hp1 hp'.ne hΩ.isOpen hκ.1 hK
    (by linarith [hθ.1]) ha_symm ha_ell ha_uc hb_meas hb_bdd hc_meas hc_bdd hβ_lipx hβ_holt
    hβ_bdd hγ_lipx hγ_holt hγ_bdd T hlam (hE T lam hl1) (hR T lam hlE) (hlift T) hf hg
  exact ⟨u, ut, ux, uxx, hu, hLu, hBu, fun u' ut' ux' uxx' hu' hLu' hBu' =>
    ae_eq_of_estimate hp1 a b c β γ (zero_lt_one.trans_le hlam) (hE T lam hl1) hu hLu hBu hu'
      hLu' hBu'⟩

end ReactionDiffusionLib.ParabolicOblique.Assembly

end
