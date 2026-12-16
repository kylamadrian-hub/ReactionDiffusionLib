/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.FlatBoundaryCoeff
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Lift.Multipliers
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.DataClassG
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.BoundaryCoeffRegularity
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Lift.InteriorAndGlue
public import ReactionDiffusionLib.ParabolicOblique.Internal.Flatten.Oblique
public import ReactionDiffusionLib.ParabolicOblique.Internal.Flatten.Package
public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.ScaleMollifierC1

/-!
# The chart lift from a flat lift

The chart lift from a lift in flat coordinates, the flat lift `v = ζ M w`, and the lift on
`Q_T`.

Sections, in dependency order (each keeps its own docstring, `open`s and
`variable`s):

* The chart lift from a lift in flat coordinates
* The flat lift `v = ζ M w` from the multiplied half-space lift
* The flat lift on a chart, and the lift on `Q_T`

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001.
-/

/-!
## The chart lift from a lift in flat coordinates

Let `(Ψ, Φ)` be a flattening chart pair of `Ω` over the open set `W` (`Ψ`: flat → curved,
`Φ`: curved → flat, `Ψ ∘ Φ = id` on `W`, `Ψ` flattens `Ω` on `B_r(y₀)`). In flat coordinates the
boundary operator `Bu = β^m D_m u + γ u` becomes `Σ_i F_i D_i v + (γ ∘ Ψ) v` with
`F_i(t, y) = Σ_m β^m(t, Ψ y) (DΨ(y)⁻¹)_{m i}` (`flatCoeff`).

`FlatChartLift p hd T β γ Ψ DΨ W` is the lift problem in flat coordinates on
`{t > T, y_0 > 0}`: for every `G` in the class `G` vanishing for `Ψ y` outside a compact subset
of `W`, some `v ∈ W^{1,2}_p`, vanishing with its gradient for `Ψ y` outside a compact subset of
`W`, has `Σ_i F_i D_i v + (γ ∘ Ψ) v − G ∈ W̊^{0,1}_p`.

`chartLift_of_flatChartLift`: a flat lift gives the chart lift `ChartLift p Ω T β γ W` in the
original coordinates. Proof: `η g ∈ G(Q_T)` (`isLiftClassG_ofReal_mul`), flattened by
`IsLiftClassG.comp_flat_parabolicCyl`; the flat lift `v` is transported back as
`u = (v ∘ Φ) ζ` with a spatial cut-off `ζ = 1` near the support (`isW12pSobolev_reverse_flat`);
on the support `Bu − η g = h ∘ Φ` for the flat boundary expression `h`, since
`(DΨ(Φ x))⁻¹ = DΦ(x)` (`Flatten.invCoeff_eq_of_comp`), and `h ∘ Φ ∈ W̊` by
`IsW01pZero.comp_flatU`. `chartLift_of_isFlatChartPair` packages this for `IsFlatChartPair`.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  Lemma 9.3.1 and §8.5 (lift of the boundary data; flattening of the boundary).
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

/-- **The lift problem in flat coordinates** for the chart `Ψ` over `W`. -/
def FlatChartLift (p : ℝ≥0∞) (hd : 0 < d) (T : WithBot ℝ) (β : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (γ : ℝ × (Fin d → ℝ) → ℝ) (Ψ : (Fin d → ℝ) → Fin d → ℝ)
    (DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (W : Set (EuclideanSpace ℝ (Fin d))) :
    Prop :=
  ∀ Kc : Set (Fin d → ℝ), IsCompact Kc → (∀ x ∈ Kc, WithLp.toLp 2 x ∈ W) →
    ∀ G Gt : ℝ × (Fin d → ℝ) → ℂ, ∀ Gx : Fin d → ℝ × (Fin d → ℝ) → ℂ,
      IsLiftClassG p (neumannCyl ⟨0, hd⟩ T) G Gt Gx → (∀ t y, Ψ y ∉ Kc → G (t, y) = 0) →
      ∃ S : Set (Fin d → ℝ), IsCompact S ∧ (∀ x ∈ S, WithLp.toLp 2 x ∈ W) ∧
        ∃ (v vt : ℝ × (Fin d → ℝ) → ℂ) (vx : Fin d → ℝ × (Fin d → ℝ) → ℂ)
          (vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ),
          IsW12pSobolev p (neumannCyl ⟨0, hd⟩ T) v vt vx vxx ∧
          (∀ t y, Ψ y ∉ S → v (t, y) = 0 ∧ ∀ i, vx i (t, y) = 0) ∧
          IsW01pZero p (neumannCyl ⟨0, hd⟩ T) fun z =>
            ∑ i, (flatCoeff β Ψ DΨ i z : ℂ) * vx i z + (γ (spaceMap Ψ z) : ℂ) * v z - G z

/-- A `C²` function of `x` with compact support is an `IsC2Bdd` cut-off in `(t, x)`. -/
theorem isC2Bdd_snd {η : (Fin d → ℝ) → ℝ} (hη : ContDiff ℝ 2 η) (hc : HasCompactSupport η) :
    IsC2Bdd fun z : ℝ × (Fin d → ℝ) => η z.2 := by
  set e := EuclideanSpace.equiv (Fin d) ℝ with he
  have h := Flatten.isC2Bdd_comp_toLp (η := fun x => η (e x)) (hη.comp e.contDiff)
    (hc.comp_homeomorph e.toHomeomorph)
  exact h

/-- The derivatives of a function of `x` vanish where `x` is off its support. -/
theorem derivs_snd_eq_zero {η : (Fin d → ℝ) → ℝ} (hc : HasCompactSupport η)
    {z : ℝ × (Fin d → ℝ)} (hz : z.2 ∉ tsupport η) :
    η z.2 = 0 ∧ dT (fun z : ℝ × (Fin d → ℝ) => η z.2) z = 0 ∧
      ∀ i, dX (fun z : ℝ × (Fin d → ℝ) => η z.2) i z = 0 :=
  ⟨image_eq_zero_of_notMem_tsupport hz, (derivs_eq_zero_of_notMem hc
    (fun _ hw => image_eq_zero_of_notMem_tsupport hw) hz).1,
    (derivs_eq_zero_of_notMem hc (fun _ hw => image_eq_zero_of_notMem_tsupport hw) hz).2.1⟩

/-- **The chart lift from a flat lift.** -/
theorem chartLift_of_flatChartLift {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) (hd : 0 < d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) (T : WithBot ℝ)
    {β : Fin d → ℝ × (Fin d → ℝ) → ℝ} {γ : ℝ × (Fin d → ℝ) → ℝ}
    {W : Set (EuclideanSpace ℝ (Fin d))} (hWo : IsOpen W) {Ψ : (Fin d → ℝ) → Fin d → ℝ}
    {DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {KΨ LΨ : ℝ≥0} {MΨ : ℝ}
    {Φ : (Fin d → ℝ) → Fin d → ℝ} {DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    {KΦ LΦ : ℝ≥0} {MΦ : ℝ} {y₀ : Fin d → ℝ} {r : ℝ} (hr : 0 < r)
    (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y) (hDΨ : LipschitzWith KΨ DΨ) (hMΨ : ∀ y, ‖DΨ y‖ ≤ MΨ)
    (hantiΨ : AntilipschitzWith LΨ Ψ) (hΦ : ∀ x, HasFDerivAt Φ (DΦ x) x)
    (hDΦ : LipschitzWith KΦ DΦ) (hMΦ : ∀ x, ‖DΦ x‖ ≤ MΦ) (hantiΦ : AntilipschitzWith LΦ Φ)
    (hflat : ∀ y ∈ ball y₀ r, WithLp.toLp 2 (Ψ y) ∈ Ω ↔ 0 < y ⟨0, hd⟩)
    (hΦΨ : ∀ y ∈ ball y₀ r, Φ (Ψ y) = y)
    (hWsub : ∀ y, WithLp.toLp 2 (Ψ y) ∈ W → y ∈ ball y₀ (r / 4))
    (hΨΦ : ∀ x ∈ W, Ψ (Φ (WithLp.ofLp x)) = WithLp.ofLp x)
    (hfl : FlatChartLift p hd T β γ Ψ DΨ W) :
    ChartLift p Ω T β γ W := by
  intro η hη hηc hηW g gt gx hg
  set k : Fin d := ⟨0, hd⟩ with hk
  set U : Set (Fin d → ℝ) := {x | WithLp.toLp 2 x ∈ W} with hUdef
  have hU : IsOpen U := hWo.preimage (PiLp.continuous_toLp 2 _)
  -- the chart identities over `W`
  have hr4 : ball y₀ (r / 4) ⊆ ball y₀ r := ball_subset_ball (by linarith)
  have hinU : ∀ x ∈ U, Φ x ∈ ball y₀ (r / 4) ∧ Ψ (Φ x) = x := fun x hx => by
    have e : Ψ (Φ x) = x := hΨΦ (WithLp.toLp 2 x) hx
    exact ⟨hWsub (Φ x) (by rw [e]; exact hx), e⟩
  have hback : ∀ (A : Set (Fin d → ℝ)), (∀ a ∈ A, WithLp.toLp 2 a ∈ W) →
      ∀ x, Ψ (Φ x) ∈ A → x ∈ A := fun A hA x hx => by
    have h1 := hWsub (Φ x) (hA _ hx)
    have h2 : Φ (Ψ (Φ x)) = Φ x := hΦΨ (Φ x) (hr4 h1)
    rwa [← hantiΦ.injective h2]
  have hflat2 : ∀ t, ∀ x ∈ U, (t, Φ x) ∈ neumannCyl k T ↔ (t, x) ∈ parabolicCyl Ω T := by
    intro t x hx
    obtain ⟨h1, h2⟩ := hinU x hx
    have h3 := hflat (Φ x) (hr4 h1)
    rw [h2] at h3
    simp only [neumannCyl, parabolicCyl, mem_inter_iff, mem_ofPred_eq, h3]
    exact Iff.rfl
  -- step 1: `η g ∈ G(Q_T)` and its flattening
  set f : ℝ × (Fin d → ℝ) → ℝ := fun z => η z.2 with hfdef
  have hfC := isC2Bdd_snd hη hηc
  obtain ⟨hf2, ⟨C0, h0⟩, ⟨Ct, ht⟩, hfx, -⟩ := hfC
  choose Cx hCx using hfx
  set B : ℝ := |C0| + |Ct| + ∑ i, |Cx i| with hB
  have hs : ∀ i, |Cx i| ≤ ∑ i, |Cx i| := fun i =>
    Finset.single_le_sum (f := fun i => |Cx i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
  have hs0 : 0 ≤ ∑ i, |Cx i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hB0 : ∀ z, |f z| ≤ B := fun z => by
    have := h0 z; have := le_abs_self C0; have := abs_nonneg Ct; linarith
  have hBT : ∀ z, |dT f z| ≤ B := fun z => by
    have := ht z; have := le_abs_self Ct; have := abs_nonneg C0; linarith
  have hBX : ∀ i z, |dX f i z| ≤ B := fun i z => by
    have := hCx i z; have := le_abs_self (Cx i); have := hs i; have := abs_nonneg C0
    have := abs_nonneg Ct; linarith
  have hηg := isLiftClassG_ofReal_mul hp1 hp hg (hf2.of_le (by norm_num)) hB0 hBT hBX
  have hηWsub : ∀ a ∈ tsupport η, WithLp.toLp 2 a ∈ W := hηW
  have hG := Flatten.IsLiftClassG.comp_flat_parabolicCyl hp1 hp (k := k) hΩ hηg hΨ hDΨ hMΨ
    hantiΨ hr hflat fun t y hy => by
      have hyη : Ψ y ∉ tsupport η := fun h => by
        have := hWsub y (hηWsub _ h)
        rw [mem_ball] at this
        linarith
      obtain ⟨e0, e1, e2⟩ := derivs_snd_eq_zero hηc (z := (t, Ψ y)) hyη
      refine ⟨by simp [e0], by simp [e0, e1], fun i => by simp [e0, e2 i]⟩
  -- step 2: the flat lift
  obtain ⟨S, hSc, hSW, v, vt, vx, vxx, hv, hvS, hB'⟩ := hfl (tsupport η) hηc hηWsub _ _ _ hG
    fun t y hy => by
      have := (derivs_snd_eq_zero hηc (z := (t, Ψ y)) hy).1
      simp [spaceMap, this]
  -- step 3: the cut-off and the transported lift
  have hS₁c : IsCompact (S ∪ tsupport η) := hSc.union hηc
  have hS₁U : S ∪ tsupport η ⊆ U := union_subset (fun x hx => hSW x hx) fun x hx => hηWsub x hx
  obtain ⟨ζ, hζs, hζc, hζU, -, V, hVo, hS₁V, hζ1⟩ := exists_cutoff_nhds_compact hU hS₁c hS₁U
  set φ : ℝ × (Fin d → ℝ) → ℝ := fun z => ζ z.2 with hφdef
  have hφ : IsC2Bdd φ := isC2Bdd_snd (hζs.of_le (by simp)) hζc
  have hφS : ∀ z : ℝ × (Fin d → ℝ), z.2 ∉ tsupport ζ → φ z = 0 := fun z hz =>
    show ζ z.2 = 0 from image_eq_zero_of_notMem_tsupport hz
  have hW12 := isW12pSobolev_reverse_flat hp1 hp hv hΦ hDΦ hMΦ hantiΦ
    (Flatten.isOpen_parabolicCyl_of hΩ T) hU hζc hζU (fun t x hx hz => (hflat2 t x hx).2 hz) hφ
    hφS
  refine ⟨_, _, _, _, hW12, ?_⟩
  -- step 4: the boundary condition
  set h : ℝ × (Fin d → ℝ) → ℂ := fun z =>
    ∑ i, (flatCoeff β Ψ DΨ i z : ℂ) * vx i z + (γ (spaceMap Ψ z) : ℂ) * v z -
      (f (spaceMap Ψ z) : ℂ) * g (spaceMap Ψ z) with hhdef
  -- off `S ∪ tsupport η` everything vanishes
  have hoff : ∀ t x, x ∉ S ∪ tsupport η →
      v (t, Φ x) = 0 ∧ (∀ i, vx i (t, Φ x) = 0) ∧ η (Ψ (Φ x)) = 0 ∧ η x = 0 := by
    intro t x hx
    have hxS : Ψ (Φ x) ∉ S := fun h1 => hx (Or.inl (hback S hSW x h1))
    have hxη : Ψ (Φ x) ∉ tsupport η := fun h1 => hx (Or.inr (hback _ hηWsub x h1))
    exact ⟨(hvS t _ hxS).1, (hvS t _ hxS).2, image_eq_zero_of_notMem_tsupport hxη,
      image_eq_zero_of_notMem_tsupport fun h1 => hx (Or.inr h1)⟩
  have hsupp2 : ∀ t x, x ∉ S ∪ tsupport η → h (t, Φ x) = 0 := by
    intro t x hx
    obtain ⟨e0, e1, e2, -⟩ := hoff t x hx
    simp [h, spaceMap, f, e0, e1, e2]
  have hW0 := IsW01pZero.comp_flatU hp1 hp (isOpen_neumannCyl k T) hB' hΦ hDΦ hMΦ hantiΦ hU
    hS₁c hS₁U (fun t x hx => hflat2 t x hx) hsupp2
  convert hW0 using 1
  funext z
  obtain ⟨t, x⟩ := z
  by_cases hxV : x ∈ V
  · -- near the support: `ζ = 1`, and the chain rule identity
    have hxU : x ∈ U := hζU (subset_tsupport _ (by rw [mem_support, hζ1 x hxV]; norm_num))
    obtain ⟨hΦx, hΨΦx⟩ := hinU x hxU
    have hev : φ =ᶠ[𝓝 (t, x)] fun _ => 1 := by
      filter_upwards [(hVo.preimage continuous_snd).mem_nhds (show (t, x).2 ∈ V from hxV)]
        with w hw using hζ1 w.2 hw
    have hdX : ∀ i, dX φ i (t, x) = 0 := fun i => by simp [dX, hev.fderiv_eq]
    have hφ1 : φ (t, x) = 1 := hζ1 x hxV
    have hcomp : (DΦ (Ψ (Φ x))).comp (DΨ (Φ x)) = ContinuousLinearMap.id ℝ (Fin d → ℝ) :=
      Flatten.comp_eq_id_of_eventually hΨ hΦ (by
        filter_upwards [isOpen_ball.mem_nhds (hr4 hΦx)] with w hw using hΦΨ w hw)
    have hinv := Flatten.invCoeff_eq_of_comp hcomp
    rw [hΨΦx] at hinv
    simp only [obliqueOpB, zext_of_mem (U := U) (show (t, x).2 ∈ U from hxU), hφ1, hdX,
      Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, add_zero, h, spaceMap, hΨΦx,
      flatCoeff, hinv, Matrix.of_apply, f, chainDX, dPhi]
    congr 1
    congr 1
    simp only [Finset.mul_sum, Finset.sum_mul, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
    ring
  · -- away from the support both sides vanish
    have hx : x ∉ S ∪ tsupport η := fun h1 => hxV (hS₁V h1)
    obtain ⟨e0, e1, e2, e3⟩ := hoff t x hx
    have hr : h (t, Φ x) = 0 := hsupp2 t x hx
    have hw0 : ∀ i, zext U (fun z => chainDX vx Φ DΦ i z * φ z +
        v (spaceMap Φ z) * dX φ i z) (t, x) = 0 := fun i => by
      by_cases hxU : x ∈ U
      · rw [zext_of_mem (U := U) (show (t, x).2 ∈ U from hxU)]
        simp [chainDX, spaceMap, e0, e1]
      · exact zext_of_notMem (U := U) (show (t, x).2 ∉ U from hxU)
    have hw1 : zext U (fun z => v (spaceMap Φ z) * φ z) (t, x) = 0 := by
      by_cases hxU : x ∈ U
      · rw [zext_of_mem (U := U) (show (t, x).2 ∈ U from hxU)]
        simp [spaceMap, e0]
      · exact zext_of_notMem (U := U) (show (t, x).2 ∉ U from hxU)
    simp only [spaceMap] at hr hw0 hw1 ⊢
    rw [hr]
    simp [obliqueOpB, hw0, hw1, e3]

/-- The flat lift for every chart of every flattening chart pair of `Ω` (the chart data of
`IsFlatChartPair`, without the transport clauses). -/
def FlatChartLiftAll (p : ℝ≥0∞) (hd : 0 < d) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (T : WithBot ℝ) (β : Fin d → ℝ × (Fin d → ℝ) → ℝ) (γ : ℝ × (Fin d → ℝ) → ℝ) : Prop :=
  ∀ (W : Set (EuclideanSpace ℝ (Fin d))) (Ψ : (Fin d → ℝ) → Fin d → ℝ)
    (DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (KΨ LΨ : ℝ≥0) (MΨ : ℝ)
    (Φ : (Fin d → ℝ) → Fin d → ℝ) (DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (KΦ LΦ : ℝ≥0) (MΦ : ℝ) (y₀ : Fin d → ℝ) (r : ℝ),
    IsOpen W → Bornology.IsBounded W → 0 < r → (∀ y, HasFDerivAt Ψ (DΨ y) y) →
    LipschitzWith KΨ DΨ → (∀ y, ‖DΨ y‖ ≤ MΨ) → AntilipschitzWith LΨ Ψ →
    (∀ x, HasFDerivAt Φ (DΦ x) x) → LipschitzWith KΦ DΦ → (∀ x, ‖DΦ x‖ ≤ MΦ) →
    AntilipschitzWith LΦ Φ → (∀ y ∈ ball y₀ r, WithLp.toLp 2 (Ψ y) ∈ Ω ↔ 0 < y ⟨0, hd⟩) →
    (∀ y ∈ ball y₀ r, Φ (Ψ y) = y) → (∀ y, WithLp.toLp 2 (Ψ y) ∈ W → y ∈ ball y₀ (r / 4)) →
    (∀ x ∈ W, Ψ (Φ (WithLp.ofLp x)) = WithLp.ofLp x) → FlatChartLift p hd T β γ Ψ DΨ W

/-- **The chart lift on a flattening chart pair** from the flat lift. -/
theorem chartLift_of_isFlatChartPair {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) (hd : 0 < d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) (T : WithBot ℝ)
    {β : Fin d → ℝ × (Fin d → ℝ) → ℝ} {γ : ℝ × (Fin d → ℝ) → ℝ}
    {W : Set (EuclideanSpace ℝ (Fin d))} (hWb : Bornology.IsBounded W)
    (hW : Flatten.IsFlatChartPair p hd Ω W) (hfl : FlatChartLiftAll p hd Ω T β γ) :
    ChartLift p Ω T β γ W := by
  obtain ⟨Ψ, DΨ, KΨ, LΨ, MΨ, Φ, DΦ, KΦ, LΦ, MΦ, y₀, r, hr, hΨ, hDΨ, hM, hanti, hΦ, hDΦ, hMΦ,
    hantiΦ, hflat, hΦΨ, hWo, hWsub, hΨΦ, -, -⟩ := hW
  exact chartLift_of_flatChartLift hp1 hp hd hΩ T hWo hr hΨ hDΨ hM hanti hΦ hDΦ hMΦ hantiΦ hflat
    hΦΨ hWsub hΨΦ (hfl W Ψ DΨ KΨ LΨ MΨ Φ DΦ KΦ LΦ MΦ y₀ r hWo hWb hr hΨ hDΨ hM hanti hΦ hDΦ hMΦ
      hantiΦ hflat hΦΨ hWsub hΨΦ)

/-- **The lift on `Q_T` from the flat lift**, for a `C^{1,1}` domain: `FlatChartLiftAll`
implies `ObliqueLift p (parabolicCyl Ω T) β γ`. -/
theorem obliqueLift_of_flatChartLiftAll {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) (hd : 0 < d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsC11Domain hd Ω) (T : WithBot ℝ)
    {β : Fin d → ℝ × (Fin d → ℝ) → ℝ} {γ : ℝ × (Fin d → ℝ) → ℝ}
    (hfl : FlatChartLiftAll p hd Ω T β γ) : ObliqueLift p (parabolicCyl Ω T) β γ :=
  obliqueLift_of_chartLift hp1 hp hd hΩ T fun _ _ hWb hW =>
    chartLift_of_isFlatChartPair hp1 hp hd hΩ.isOpen T hWb hW hfl

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The flat lift `v = ζ M w` from the multiplied half-space lift

On `Q = {t > T, x_k > 0}` let `w` be a half-space lift of `G ∈ G(Q)` (`D_k w − G ∈ W̊^{0,1}_p(Q)`)
with `w = x_k H`, and let `M` be a multiplier with `F_k M = 1` on the boundary (where the
cut-off `ζ` does not vanish). If `M w ∈ W^{1,2}_p(Q)` with the Leibniz derivatives
`D_i(M w) = D_i M · w + M D_i w` (the interface `FlatMulLift`), then `v = ζ M w` satisfies
`Σ_i F_i D_i v + γ v − G ∈ W̊^{0,1}_p(Q)` (`flatLift_core`). The terms are
* `F_k M (D_k w − G)` and `F_j M D_j w` (`j ≠ k`): bounded Lipschitz multipliers;
* `ζ (F_k M − 1) G`: a multiplier vanishing on `{x_k = 0}`, applied to class-`G` data;
* `(Σ_i F_i D_i M + γ M) w = (Σ_i F_i x_k D_i M + γ x_k M) H`: a multiplier vanishing on
  `{x_k = 0}` times the factor `H`;
* the cut-off commutator `(Σ_i F_i D_i ζ) M w`, since `w ∈ W̊^{0,1}_p(Q)`.
The coefficients enter through global Lipschitz replacements `F`, `γ`, which need to agree with
the true ones (`F'`, `γ''`) only on `Q ∩ (ℝ × supp ζ)`.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008, Lemma 9.3.1 (the lift) and §8.5 (the spaces `W̊`).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal

variable {d : ℕ}

/-- **The multiplied half-space lift** (interface): for every `G ∈ G(Q)`, `Q = {t > T, x_k > 0}`,
a function `w` with `D_k w − G`, `w`, `D_j w` (`j ≠ k`) in `W̊^{0,1}_p(Q)`, `w = x_k H` with `H`
an `L_p(Q)`-limit of `C^∞_c` functions together with their spatial derivatives, and
`M w ∈ W^{1,2}_p(Q)` with the derivatives `D_i(M w) = Mx_i w + M D_i w`. -/
def FlatMulLift (p : ℝ≥0∞) (k : Fin d) (T : WithBot ℝ) (M : ℝ × (Fin d → ℝ) → ℝ)
    (Mx : Fin d → ℝ × (Fin d → ℝ) → ℝ) : Prop :=
  ∀ (g gt : ℝ × (Fin d → ℝ) → ℂ) (gx : Fin d → ℝ × (Fin d → ℝ) → ℂ),
    IsLiftClassG p (neumannCyl k T) g gt gx →
    ∃ (U : ℝ × (Fin d → ℝ) → ℂ) (Ux : Fin d → ℝ × (Fin d → ℝ) → ℂ),
      IsW01pZero p (neumannCyl k T) (fun z => Ux k z - g z) ∧
      IsW01pZero p (neumannCyl k T) U ∧
      (∀ j, j ≠ k → IsW01pZero p (neumannCyl k T) (Ux j)) ∧
      (∃ (H : ℝ × (Fin d → ℝ) → ℂ) (Hx : Fin d → ℝ × (Fin d → ℝ) → ℂ),
        MemLp H p (volume.restrict (neumannCyl k T)) ∧
        (∀ i, MemLp (Hx i) p (volume.restrict (neumannCyl k T))) ∧
        (U =ᵐ[volume.restrict (neumannCyl k T)] fun z => (z.2 k : ℂ) * H z) ∧
        ∃ φ : ℕ → ℝ × (Fin d → ℝ) → ℂ, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n)) ∧
          (∀ n, HasCompactSupport (φ n)) ∧
          Tendsto (fun n => eLpNorm (φ n - H) p (volume.restrict (neumannCyl k T))) atTop
            (𝓝 0) ∧
          ∀ i, Tendsto (fun n => eLpNorm (fun z => fderiv ℝ (φ n) z (0, Pi.single i 1) -
            Hx i z) p (volume.restrict (neumannCyl k T))) atTop (𝓝 0)) ∧
      ∃ (Vt : ℝ × (Fin d → ℝ) → ℂ) (Vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ),
        IsW12pSobolev p (neumannCyl k T) (fun z => (M z : ℂ) * U z) Vt
          (fun i z => (Mx i z : ℂ) * U z + (M z : ℂ) * Ux i z) Vxx

/-- The Lipschitz constant of a multiplier can be taken nonnegative. -/
theorem IsLipMult.abs_L {f : ℝ × (Fin d → ℝ) → ℝ} {K L : ℝ} (hf : IsLipMult f K L) :
    IsLipMult f K |L| :=
  ⟨hf.continuous, hf.abs_le, fun t x y => (hf.lip t x y).trans
    (mul_le_mul_of_nonneg_right (le_abs_self L) (norm_nonneg _))⟩

/-- A `C¹` function of `x` with compact support is a Lipschitz multiplier. -/
theorem isLipMult_snd {η : (Fin d → ℝ) → ℝ} (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport η) :
    ∃ K L, IsLipMult (fun z : ℝ × (Fin d → ℝ) => η z.2) K L := by
  obtain ⟨C, hC⟩ := hη.continuous.bounded_above_of_compact_support hc
  obtain ⟨L, hL⟩ := hη.lipschitzWith_of_hasCompactSupport hc (by norm_num)
  refine ⟨C, L, hη.continuous.comp continuous_snd, fun z => ?_, fun t x y => ?_⟩
  · simpa [Real.norm_eq_abs] using hC z.2
  · have h := hL.dist_le_mul x y
    rwa [Real.dist_eq, dist_eq_norm] at h

/-- `D_i (η ∘ snd) = (D η) e_i ∘ snd`. -/
theorem dX_snd_eq {η : (Fin d → ℝ) → ℝ} (hη : Differentiable ℝ η) (i : Fin d)
    (z : ℝ × (Fin d → ℝ)) :
    dX (fun z : ℝ × (Fin d → ℝ) => η z.2) i z = fderiv ℝ η z.2 (Pi.single i 1) := by
  have h : HasFDerivAt (fun z : ℝ × (Fin d → ℝ) => η z.2)
      ((fderiv ℝ η z.2).comp (ContinuousLinearMap.snd ℝ ℝ (Fin d → ℝ))) z :=
    (hη z.2).hasFDerivAt.comp z hasFDerivAt_snd
  simp [dX, dirX, h.fderiv]

/-- The spatial derivatives of a smooth compactly supported function of `x` are Lipschitz
multipliers. -/
theorem isLipMult_dX_snd {η : (Fin d → ℝ) → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hc : HasCompactSupport η) (i : Fin d) :
    ∃ K L, IsLipMult (dX (fun z : ℝ × (Fin d → ℝ) => η z.2) i) K L := by
  have h1 : ContDiff ℝ 1 fun x => fderiv ℝ η x (Pi.single i 1) :=
    (hη.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).clm_apply contDiff_const
  have h2 : HasCompactSupport fun x => fderiv ℝ η x (Pi.single i 1) :=
    (hc.fderiv ℝ).comp_left (g := fun L : (Fin d → ℝ) →L[ℝ] ℝ => L (Pi.single i 1)) (by simp)
  obtain ⟨K, L, h⟩ := isLipMult_snd h1 h2
  refine ⟨K, L, ?_⟩
  have e : dX (fun z : ℝ × (Fin d → ℝ) => η z.2) i =
      fun z => fderiv ℝ η z.2 (Pi.single i 1) :=
    funext (dX_snd_eq (hη.differentiable (by simp)) i)
  rw [e]
  exact h

/-- Uniform constants for a finite family of Lipschitz multipliers. -/
theorem exists_isLipMult_uniform {F : Fin d → ℝ × (Fin d → ℝ) → ℝ}
    (hF : ∀ i, ∃ K L, IsLipMult (F i) K L) :
    ∃ K L, 0 ≤ L ∧ ∀ i, IsLipMult (F i) K L := by
  choose K L h using hF
  refine ⟨∑ i, K i, ∑ i, |L i|, Finset.sum_nonneg fun i _ => abs_nonneg _, fun i =>
    ⟨(h i).continuous, fun z => ((h i).abs_le z).trans ?_, fun t x y => ((h i).lip t x y).trans
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) (norm_nonneg _))⟩⟩
  · exact Finset.single_le_sum (f := K) (fun j _ => (h j).nonneg_K) (Finset.mem_univ i)
  · exact Finset.single_le_sum (f := fun j => |L j|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ i)

/-- **The flat lift from the multiplied half-space lift.** -/
theorem flatLift_core {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) (k : Fin d) (T : WithBot ℝ)
    {G Gt : ℝ × (Fin d → ℝ) → ℂ} {Gx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hG : IsLiftClassG p (neumannCyl k T) G Gt Gx)
    {F : Fin d → ℝ × (Fin d → ℝ) → ℝ} (hF : ∀ i, ∃ K L, IsLipMult (F i) K L)
    {γ' : ℝ × (Fin d → ℝ) → ℝ} (hγ : ∃ K L, IsLipMult γ' K L)
    {M : ℝ × (Fin d → ℝ) → ℝ} (hM : ∃ K L, IsLipMult M K L)
    {Mx MW : Fin d → ℝ × (Fin d → ℝ) → ℝ} (hMW : ∀ i, ∃ K L, IsLipMult (MW i) K L)
    (hMW0 : ∀ i t (x : Fin d → ℝ), x k = 0 → MW i (t, x) = 0)
    (hMx : ∀ i, ∀ z ∈ neumannCyl k T, z.2 k * Mx i z = MW i z)
    (hXM : ∃ K L, IsLipMult (fun z => z.2 k * M z) K L)
    {ζ : (Fin d → ℝ) → ℝ} (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ)
    (hbd : ∀ t (x : Fin d → ℝ), x k = 0 → ζ x ≠ 0 → F k (t, x) * M (t, x) = 1)
    (hGζ : ∀ z ∈ neumannCyl k T, G z ≠ 0 → ζ z.2 = 1)
    (hmul : FlatMulLift p k T M Mx)
    {F' : Fin d → ℝ × (Fin d → ℝ) → ℝ} {γ'' : ℝ × (Fin d → ℝ) → ℝ}
    (hFF : ∀ i, ∀ z ∈ neumannCyl k T, z.2 ∈ tsupport ζ → F' i z = F i z)
    (hγγ : ∀ z ∈ neumannCyl k T, z.2 ∈ tsupport ζ → γ'' z = γ' z) :
    ∃ (v vt : ℝ × (Fin d → ℝ) → ℂ) (vx : Fin d → ℝ × (Fin d → ℝ) → ℂ)
      (vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ),
      IsW12pSobolev p (neumannCyl k T) v vt vx vxx ∧
      (∀ t y, y ∉ tsupport ζ → v (t, y) = 0 ∧ ∀ i, vx i (t, y) = 0) ∧
      IsW01pZero p (neumannCyl k T) fun z =>
        ∑ i, (F' i z : ℂ) * vx i z + (γ'' z : ℂ) * v z - G z := by
  set Q := neumannCyl k T with hQ
  obtain ⟨U, Ux, hUk, hU0, hUj, ⟨H, Hx, hH, hHx, hUH, φ, hφs, hφc, hφH, hφHx⟩, Vt, Vxx, hV⟩ :=
    hmul G Gt Gx hG
  obtain ⟨KF, LF, hLF0, hF⟩ := exists_isLipMult_uniform hF
  obtain ⟨Kγ, Lγ, hγ⟩ := hγ
  obtain ⟨KM, LM, hM⟩ := hM
  obtain ⟨KW, LW, -, hMW⟩ := exists_isLipMult_uniform hMW
  obtain ⟨KX, LX, hXM⟩ := hXM
  obtain ⟨Kζ, Lζ, hζL⟩ := isLipMult_snd (hζ.of_le (by exact_mod_cast le_top)) hζc
  -- term (2): `ζ (F_k M − 1) G`
  have h2 := isW01pZero_isLipMult_mul_classG k T hp1 hp hG
    (hζL.mul (((hF k).mul hM).sub (IsLipMult.const 1))) (fun t x hx => by
      by_cases h : ζ x = 0
      · simp [h]
      · simp [hbd t x hx h])
  -- term (3): `(Σ_i F_i Mx_i + γ M) U`
  have hm3 := (IsLipMult.sum Finset.univ fun i _ => (hF i).mul (hMW i)).add (hγ.mul hXM)
  have h3 := isW01pZero_mul_of_factor k T hp1 hp hH hHx hUH hφs hφc hφH hφHx hm3
    (fun t x hx => by simp [hMW0 _ t x hx, hx])
    (c := fun z => ∑ i, F i z * Mx i z + γ' z * M z) fun z hz => by
      simp only [mul_add, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by rw [← hMx i z hz]; ring
      · ring
  have hR : IsW01pZero p Q fun z => ((F k z * M z - 1 : ℝ) : ℂ) * G z +
      ((∑ i, F i z * Mx i z + γ' z * M z : ℝ) : ℂ) * U z := by
    refine (h2.add' h3).congr_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_neumannCyl k T)] with z hz
    simp only [Pi.add_apply]
    by_cases hG0 : G z = 0
    · simp [hG0]
    · rw [hGζ z hz hG0, one_mul]
  obtain ⟨Ka, La, hLa0, ha⟩ := exists_isLipMult_uniform (F := fun i z => F i z * M z)
    fun i => ⟨_, _, (hF i).mul hM⟩
  have hE := isW01pZero_flatBoundary_of_decomp hp1 hp hUk hUj (a := fun i z => F i z * M z)
    (fun i => (ha i).continuous) (fun i => (ha i).abs_le) hLa0 (fun i => (ha i).lip)
    (fun i => Eventually.of_forall fun _ => rfl) hR
  -- the cut-off `ζ`
  have hC2 := isC2Bdd_snd (hζ.of_le (WithTop.coe_le_coe.2 le_top)) hζc
  have hUu : spCyl (univ : Set (Fin d → ℝ)) = univ := eq_univ_of_forall fun _ => mem_univ _
  have hV' : IsW12pSobolev p (Q ∩ spCyl univ) (fun z => (M z : ℂ) * U z) Vt
      (fun i z => (Mx i z : ℂ) * U z + (M z : ℂ) * Ux i z) Vxx := by
    rw [hUu, inter_univ]; exact hV
  have hW := isW12pSobolev_zext_mul_bdd (isOpen_neumannCyl k T) isOpen_univ hζc.isCompact
    (subset_univ _) hV' hC2 (fun z hz => image_eq_zero_of_notMem_tsupport hz)
  have hz : ∀ f : ℝ × (Fin d → ℝ) → ℂ, zext univ f = f := fun f =>
    funext fun z => zext_of_mem (mem_univ z.2)
  simp only [hz] at hW
  refine ⟨_, _, _, _, hW, fun t y hy => ?_, ?_⟩
  · obtain ⟨e0, -, e1⟩ := derivs_snd_eq_zero hζc (z := (t, y)) hy
    exact ⟨by simp [e0], fun i => by simp [e0, e1 i]⟩
  have hζL' := hζL.abs_L
  have hA := hE.lipschitz_mul hp1 hp hζL'.continuous hζL'.abs_le (abs_nonneg _) hζL'.lip
  choose KD LD hD using isLipMult_dX_snd hζ hζc
  have hm' := ((IsLipMult.sum Finset.univ fun i _ => (hF i).mul (hD i)).mul hM).abs_L
  have hB := hU0.lipschitz_mul hp1 hp hm'.continuous hm'.abs_le (abs_nonneg _) hm'.lip
  refine (hA.add' hB).congr_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_neumannCyl k T)] with z hzQ
  simp only [Pi.add_apply]
  by_cases hs : z.2 ∈ tsupport ζ
  · have hG' : (ζ z.2 : ℂ) * G z = G z := by
      by_cases hG0 : G z = 0
      · simp [hG0]
      · simp [hGζ z hzQ hG0]
    have hF' : ∀ i, F' i z = F i z := fun i => hFF i z hzQ hs
    simp only [hF', hγγ z hzQ hs]
    have e1 : ∑ i, (F i z : ℂ) * (((Mx i z : ℂ) * U z + (M z : ℂ) * Ux i z) * (ζ z.2 : ℂ) +
        (M z : ℂ) * U z * (dX (fun z : ℝ × (Fin d → ℝ) => ζ z.2) i z : ℂ)) =
        (ζ z.2 : ℂ) * ∑ i, (F i z : ℂ) * ((Mx i z : ℂ) * U z + (M z : ℂ) * Ux i z) +
          (M z : ℂ) * U z *
            ∑ i, (F i z : ℂ) * (dX (fun z : ℝ × (Fin d → ℝ) => ζ z.2) i z : ℂ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    push_cast
    linear_combination -e1 - hG'
  · obtain ⟨e0, -, e1⟩ := derivs_snd_eq_zero hζc hs
    have hG0 : G z = 0 := by
      by_contra hG0
      exact hs (subset_tsupport _ (by simp [Function.mem_support, hGζ z hzQ hG0]))
    simp [e0, e1, hG0]

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The flat lift on a chart, and the lift on `Q_T`

For a flattening chart pair `(Ψ, Φ)` of `Ω` over `W` (`Ψ` flattens `Ω` on `B_r(y₀)` to
`{y_0 > 0}`) and coefficients `β`, `γ` that are bounded, Lipschitz in `x` and `θ`-Hölder in `t`
on `ℝ × Ω̄`, with `β` oblique (`δ ≤ |β · ν|` on `∂Ω`), the flat lift problem `FlatChartLift` is
solved (`flatChartLift_of_chart`) from the multiplied half-space lift `FlatMulLift` for the
multipliers `M = flatMult ψ m 0` (interface `FlatMulLiftAll`). The construction:
* `A = Ψ⁻¹(K_c) ∩ {y_0 ≥ 0}` (compact), `U₁ = Ψ⁻¹(W) ∩ {y : (max y_0 0, y′) ∈ B_r(y₀)}` (open),
  a cut-off `ζ` with `ζ = 1` near `A` and `supp ζ ⊆ U₁`;
* the flattened coefficients `F_i`, `γ ∘ Ψ`, composed with `y ↦ (max y_0 0, y′)` and blended
  with a cut-off `ζ₁ = 1` on `supp ζ`: global bounded coefficients, Lipschitz in `y`, Hölder
  in `t`, equal to `F_i`, `γ ∘ Ψ` on `{y_0 > 0} ∩ supp ζ`;
* the boundary coefficient `m(t, y′) = χ(y′) / F_0(t, 0, y′)`, with `|F_0| ≥ c` on the flat
  boundary over `W` by obliqueness (`IsFlatChartPair.oblique`) and `χ = 1` on the trace of
  `supp ζ`;
* then `flatLift_core`.
`flatChartLiftAll_of_frozen` collects this for every chart under the hypotheses of the target
theorem, and `obliqueLift_of_flatMulLiftAll` gives the lift `ObliqueLift p (parabolicCyl Ω T) β γ`
for every `T`.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008, Lemma 9.3.1 (the lift).
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, Section 6.2 (boundary flattening).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Metric ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
      ReactionDiffusionLib.ParabolicOblique.Flatten
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
open scoped ENNReal NNReal

/-- **The multiplied half-space lift for every boundary multiplier** (interface): for every
boundary coefficient `m ∈ M_θ(K, L, H)` on `ℝ × ℝ^n` with `θ > ½` and every smooth compactly
supported probability kernel `ψ`, `FlatMulLift` holds for `M = flatMult ψ m 0` and
`Mx_i = (x_0 D_i M) / x_0` on `{t > T, x_0 > 0}`. -/
def FlatMulLiftAll (p : ℝ≥0∞) (T : WithBot ℝ) : Prop :=
  ∀ (n : ℕ) (θ K L H : ℝ) (ψ m : ℝ × (Fin n → ℝ) → ℝ), IsBoundaryCoeff θ K L H m →
    1 / 2 < θ → 0 ≤ L → 0 ≤ H → ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    (∀ q, 0 ≤ ψ q) → ∫ q, ψ q = 1 →
    FlatMulLift p (⟨0, n.succ_pos⟩ : Fin (n + 1)) T (flatMult ψ m ⟨0, n.succ_pos⟩)
      (fun i z => flatMultW ψ m ⟨0, n.succ_pos⟩ i z / z.2 ⟨0, n.succ_pos⟩)

/-- A boundary coefficient is a Lipschitz multiplier. -/
theorem isLipMult_of_isBoundaryCoeff {d : ℕ} {θ K L H : ℝ} {m : ℝ × (Fin d → ℝ) → ℝ}
    (hm : IsBoundaryCoeff θ K L H m) (hθ : 0 < θ) : IsLipMult m K L :=
  ⟨hm.continuous hθ, hm.abs_le, hm.lip⟩

variable {n : ℕ}

theorem norm_cons_zero_sub_le (a b : Fin n → ℝ) :
    ‖(Fin.cons (0 : ℝ) a : Fin (n + 1) → ℝ) - Fin.cons 0 b‖ ≤ ‖a - b‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
  refine Fin.cases ?_ (fun j => ?_) j
  · simp
  · simpa using norm_le_pi_norm (a - b) j

theorem cons_zero_tail {y : Fin (n + 1) → ℝ} (hy : y ⟨0, n.succ_pos⟩ = 0) :
    (Fin.cons (0 : ℝ) (Fin.tail y) : Fin (n + 1) → ℝ) = y := by
  conv_rhs => rw [← Fin.cons_self_tail y]
  congr 1
  exact hy.symm

theorem lipschitzWith_posProj : LipschitzWith 1 (posProj (n := n)) :=
  LipschitzWith.of_dist_le_mul fun a b => by
    simpa [dist_eq_norm] using norm_posProj_sub_le a b

/-- **The flat lift on a chart**, uniform constants. -/
theorem flatChartLift_of_chart {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) (T : WithBot ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩo : IsOpen Ω)
    {W : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hWo : IsOpen W)
    {Ψ Φ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {DΨ DΦ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)}
    {KΨ LΨ KΦ : ℝ≥0} {MΨ : ℝ} (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y) (hDΨ : LipschitzWith KΨ DΨ)
    (hM : ∀ y, ‖DΨ y‖ ≤ MΨ) (hanti : AntilipschitzWith LΨ Ψ)
    (hΦ : ∀ x, HasFDerivAt Φ (DΦ x) x) (hDΦ : LipschitzWith KΦ DΦ) {y₀ : Fin (n + 1) → ℝ}
    {r : ℝ} (hr : 0 < r)
    (hflat : ∀ y ∈ ball y₀ r, WithLp.toLp 2 (Ψ y) ∈ Ω ↔ 0 < y ⟨0, n.succ_pos⟩)
    (hΦΨ : ∀ y ∈ ball y₀ r, Φ (Ψ y) = y)
    (hWsub : ∀ y, WithLp.toLp 2 (Ψ y) ∈ W → y ∈ ball y₀ (r / 4))
    (hΨΦ : ∀ x ∈ W, Ψ (Φ (WithLp.ofLp x)) = WithLp.ofLp x)
    {β : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ} {γ : ℝ × (Fin (n + 1) → ℝ) → ℝ}
    {θ K Lc H δ : ℝ} (hθ : 1 / 2 < θ) (hK : 0 ≤ K) (hL0 : 0 ≤ Lc) (hH : 0 ≤ H)
    (hβK : ∀ k t, ∀ x ∈ closure Ω, |β k (t, WithLp.ofLp x)| ≤ K)
    (hβL : ∀ k t, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |β k (t, WithLp.ofLp x) - β k (t, WithLp.ofLp y)| ≤ Lc * dist x y)
    (hβH : ∀ k t s, ∀ x ∈ closure Ω,
      |β k (t, WithLp.ofLp x) - β k (s, WithLp.ofLp x)| ≤ H * |t - s| ^ θ)
    (hγK : ∀ t, ∀ x ∈ closure Ω, |γ (t, WithLp.ofLp x)| ≤ K)
    (hγL : ∀ t, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |γ (t, WithLp.ofLp x) - γ (t, WithLp.ofLp y)| ≤ Lc * dist x y)
    (hγH : ∀ t s, ∀ x ∈ closure Ω,
      |γ (t, WithLp.ofLp x) - γ (s, WithLp.ofLp x)| ≤ H * |t - s| ^ θ) (hδ : 0 < δ)
    (hobl : ∀ t : ℝ, ∀ x ∈ frontier Ω,
      δ ≤ |∑ i, β i (t, WithLp.ofLp x) * TauCeti.PDE.c1OutwardNormal n.succ_pos Ω x i|)
    (hmul : FlatMulLiftAll p T) :
    FlatChartLift p n.succ_pos T β γ Ψ DΨ W := by
  intro Kc hKc hKcW G Gt Gx hG hG0
  set k0 : Fin (n + 1) := ⟨0, n.succ_pos⟩ with hk0
  have hθ0 : 0 < θ := by linarith
  have hΨc : Continuous Ψ := continuous_iff_continuousAt.2 fun y => (hΨ y).continuousAt
  -- the compact set `A` and the open set `U₁`
  set A : Set (Fin (n + 1) → ℝ) := {y | Ψ y ∈ Kc} ∩ {y | 0 ≤ y k0} with hA
  have hAc : IsCompact A := by
    refine Metric.isCompact_of_isClosed_isBounded ((hKc.isClosed.preimage hΨc).inter
      (isClosed_le continuous_const (continuous_apply k0))) ?_
    exact isBounded_ball.subset fun y hy => hWsub y (hKcW _ hy.1)
  set U₁ : Set (Fin (n + 1) → ℝ) :=
    {y | WithLp.toLp 2 (Ψ y) ∈ W} ∩ {y | posProj y ∈ ball y₀ r} with hU₁
  have hU₁o : IsOpen U₁ := (hWo.preimage ((PiLp.continuous_toLp 2 _).comp hΨc)).inter
    (isOpen_ball.preimage lipschitzWith_posProj.continuous)
  have hAU : A ⊆ U₁ := fun y hy => ⟨hKcW _ hy.1, by
    simp only [mem_ofPred_eq]
    rw [posProj_of_nonneg hy.2]
    exact ball_subset_ball (by linarith) (hWsub y (hKcW _ hy.1))⟩
  obtain ⟨ζ, hζ, hζc, hζU, -, V, -, hAV, hζV⟩ := exists_cutoff_nhds_compact hU₁o hAc hAU
  obtain ⟨ζ₁, hζ₁, hζ₁c, hζ₁U, hζ₁01, V₁, -, hsV₁, hζ₁V⟩ :=
    exists_cutoff_nhds_compact hU₁o hζc.isCompact hζU
  have hζ₁1 : ∀ y ∈ tsupport ζ, ζ₁ y = 1 := fun y hy => hζ₁V y (hsV₁ hy)
  have hζ₁0 : ∀ y ∉ U₁, ζ₁ y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun h => hy (hζ₁U h)
  obtain ⟨Lζ₁, hLζ₁⟩ := hζ₁.lipschitzWith_of_hasCompactSupport hζ₁c (by simp)
  -- the global coefficients
  have hFB := fun i => flatCoeff_bounds hΩo hΨ hM hanti hΦ hDΦ hflat hΦΨ hβK hL0 hβL hβH i
  have hGB := flatVal_bounds hΩo hΨ hM hflat hγK hL0 hγL hγH
  have hM0 : 0 ≤ MΨ := (norm_nonneg _).trans (hM 0)
  set KF : ℝ := (n + 1) * (K * LΨ)
  set LF : ℝ := (n + 1) * (Lc * eucC (n + 1) * MΨ * LΨ + K * (KΦ * MΨ))
  set HF : ℝ := (n + 1) * (H * LΨ)
  set LG : ℝ := Lc * eucC (n + 1) * MΨ
  have hKF : 0 ≤ KF := by positivity
  have hLF : 0 ≤ LF := by positivity
  have hHF : 0 ≤ HF := by positivity
  have hLG : 0 ≤ LG := by positivity
  set Fh : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ := fun i =>
    blend ζ₁ (fun q => flatCoeff β Ψ DΨ i (q.1, posProj q.2)) 0 with hFh_def
  have hFh : ∀ i, IsBoundaryCoeff θ (KF + |(0 : ℝ)|) (LF + (KF + |(0 : ℝ)|) * Lζ₁) HF (Fh i) :=
    fun i => isBoundaryCoeff_blend (fun y => (hζ₁01 y).1) (fun y => (hζ₁01 y).2) hLζ₁ hζ₁0
      hKF hLF hHF (fun t y hy => (hFB i).1 t _ hy.2 (posProj_zero_nonneg y))
      (fun t y hy y' hy' => ((hFB i).2.1 t _ hy.2 (posProj_zero_nonneg y) _ hy'.2
        (posProj_zero_nonneg y')).trans
          (mul_le_mul_of_nonneg_left (norm_posProj_sub_le y y') hLF))
      (fun t t' y hy => (hFB i).2.2 t t' _ hy.2 (posProj_zero_nonneg y))
  set γh : ℝ × (Fin (n + 1) → ℝ) → ℝ :=
    blend ζ₁ (fun q => γ (spaceMap Ψ (q.1, posProj q.2))) 0 with hγh_def
  have hγh : IsBoundaryCoeff θ (K + |(0 : ℝ)|) (LG + (K + |(0 : ℝ)|) * Lζ₁) H γh :=
    isBoundaryCoeff_blend (fun y => (hζ₁01 y).1) (fun y => (hζ₁01 y).2) hLζ₁ hζ₁0
      hK hLG hH (fun t y hy => hGB.1 t _ hy.2 (posProj_zero_nonneg y))
      (fun t y hy y' hy' => (hGB.2.1 t _ hy.2 (posProj_zero_nonneg y) _ hy'.2
        (posProj_zero_nonneg y')).trans
          (mul_le_mul_of_nonneg_left (norm_posProj_sub_le y y') hLG))
      (fun t t' y hy => hGB.2.2 t t' _ hy.2 (posProj_zero_nonneg y))
  -- the tangential cut-off `χ`
  set S' : Set (Fin n → ℝ) := {x' | (Fin.cons (0 : ℝ) x' : Fin (n + 1) → ℝ) ∈ U₁} with hS'
  have hS'o : IsOpen S' := hU₁o.preimage (continuous_const.finCons continuous_id)
  set B' : Set (Fin n → ℝ) := Fin.tail '' (tsupport ζ ∩ {y | y k0 = 0}) with hB'
  have hB'c : IsCompact B' :=
    (hζc.isCompact.inter_right (isClosed_eq (continuous_apply k0) continuous_const)).image
      (continuous_pi fun j => continuous_apply _)
  have hB'S' : B' ⊆ S' := by
    rintro _ ⟨y, ⟨hy, hy0⟩, rfl⟩
    change (Fin.cons (0 : ℝ) (Fin.tail y) : Fin (n + 1) → ℝ) ∈ U₁
    rw [cons_zero_tail hy0]
    exact hζU hy
  obtain ⟨χ, hχ, hχc, hχS, hχ01, V', -, hBV', hχV'⟩ := exists_cutoff_nhds_compact hS'o hB'c hB'S'
  obtain ⟨Lχ, hLχ⟩ := hχ.lipschitzWith_of_hasCompactSupport hχc (by simp)
  have hχ0 : ∀ y ∉ S', χ y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun h => hy (hχS h)
  -- the boundary value of `F_0` and its lower bound
  set Fb : ℝ × (Fin n → ℝ) → ℝ := fun q => flatCoeff β Ψ DΨ k0 (q.1, Fin.cons 0 q.2) with hFb
  have hball : ∀ x' ∈ S', (Fin.cons (0 : ℝ) x' : Fin (n + 1) → ℝ) ∈ ball y₀ r := fun x' hx' => by
    have h := hx'.2
    simp only [mem_ofPred_eq] at h
    rwa [posProj_of_nonneg (by simp)] at h
  set Ce : ℝ := ‖(euc (n + 1)).symm.toContinuousLinearMap‖ * MΨ
  set c : ℝ := δ / max Ce 1 with hc_def
  have hCe1 : 0 < max Ce 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hc : 0 < c := div_pos hδ hCe1
  have hFbc : ∀ t, ∀ x' ∈ S', c ≤ |Fb (t, x')| := fun t x' hx' => by
    have h := IsFlatChartPair.oblique n.succ_pos hΩo hΨ hDΨ hM hΦ hDΦ hflat hΦΨ hWo hWsub hΨΦ
      hobl t hx'.1 (by simp)
    rw [hc_def, div_le_iff₀ hCe1]
    refine h.trans ?_
    rw [mul_comm (|Fb (t, x')|)]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
  have hFbL : ∀ t, ∀ x' ∈ S', ∀ x'' ∈ S', |Fb (t, x') - Fb (t, x'')| ≤ LF * ‖x' - x''‖ :=
    fun t x' hx' x'' hx'' => ((hFB k0).2.1 t _ (hball x' hx') (by simp) _
      (hball x'' hx'') (by simp)).trans
        (mul_le_mul_of_nonneg_left (norm_cons_zero_sub_le x' x'') hLF)
  have hFbH : ∀ t t', ∀ x' ∈ S', |Fb (t, x') - Fb (t', x')| ≤ HF * |t - t'| ^ θ :=
    fun t t' x' hx' => (hFB k0).2.2 t t' _ (hball x' hx') (by simp)
  -- the boundary coefficient `m = χ / F_0` and the kernel
  set m : ℝ × (Fin n → ℝ) → ℝ := blend χ (fun q => (Fb q)⁻¹) 0 with hm_def
  have hm := isBoundaryCoeff_blend_inv (fun y => (hχ01 y).1) (fun y => (hχ01 y).2) hLχ hχ0
    hc hLF hHF hFbc hFbL hFbH
  have hL' : 0 ≤ LF / c ^ 2 + (c⁻¹ + |(0 : ℝ)|) * Lχ := by positivity
  have hH' : 0 ≤ HF / c ^ 2 := by positivity
  obtain ⟨ψ, hψ, hψc, hψ0, hψ1⟩ := exists_probabilityKernel (E := Fin n → ℝ)
  have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (WithTop.coe_le_coe.2 le_top)
  have hML := hmul n θ _ _ _ ψ m hm hθ hL' hH' hψ hψc hψ0 hψ1
  -- the multiplier identities
  have hbd : ∀ t (x : Fin (n + 1) → ℝ), x k0 = 0 → ζ x ≠ 0 →
      Fh k0 (t, x) * flatMult ψ m k0 (t, x) = 1 := fun t x hx hζx => by
    have hxs : x ∈ tsupport ζ := subset_tsupport _ hζx
    rw [flatMult_of_coord_eq_zero hψ1 k0 (z := (t, x)) hx]
    have e2 : (fun j => x (k0.succAbove j)) = Fin.tail x := by
      funext j; simp [Fin.tail, k0]
    have hxB : Fin.tail x ∈ B' := ⟨x, ⟨hxs, hx⟩, rfl⟩
    have e1 : Fh k0 (t, x) = Fb (t, Fin.tail x) := by
      simp only [hFh_def, blend_eq_of_mem (show ζ₁ (t, x).2 = 1 from hζ₁1 x hxs), hFb,
        cons_zero_tail hx, posProj_of_nonneg hx.ge]
    have hne : Fb (t, Fin.tail x) ≠ 0 := fun h0 => by
      have := hFbc t _ (hB'S' hxB); rw [h0, abs_zero] at this; linarith
    simp only [e2, e1]
    exact mul_blend_inv_eq_one (q := (t, Fin.tail x)) (hχV' _ (hBV' hxB)) hne
  have hGζ : ∀ z ∈ neumannCyl k0 T, G z ≠ 0 → ζ z.2 = 1 := fun z hz hGz => by
    refine hζV _ (hAV ⟨?_, (show 0 < z.2 k0 from hz.2).le⟩)
    by_contra h
    exact hGz (by simpa using hG0 z.1 z.2 h)
  obtain ⟨v, vt, vx, vxx, hv, hvs, hvB⟩ := flatLift_core hp1 hp k0 T hG
    (F := Fh) (fun i => ⟨_, _, isLipMult_of_isBoundaryCoeff (hFh i) hθ0⟩)
    (γ' := γh) ⟨_, _, isLipMult_of_isBoundaryCoeff hγh hθ0⟩
    (isLipMult_flatMult hm hθ.le hH' hL' hψ2 hψc k0)
    (MW := flatMultW ψ m k0) (fun i => isLipMult_flatMultW hm hθ.le hH' hL' hψ2 hψc k0 i)
    (fun i t x hx => flatMultW_of_coord_eq_zero (hψ.of_le (WithTop.coe_le_coe.2 le_top)) hψc
      hψ1 k0 i (z := (t, x)) hx)
    (fun i z hz => mul_div_cancel₀ _ (show 0 < z.2 k0 from hz.2).ne')
    (isLipMult_coord_mul_flatMult hm hθ.le hH' hL' hψ2 hψc k0)
    hζ hζc hbd hGζ hML (F' := fun i => flatCoeff β Ψ DΨ i) (γ'' := fun z => γ (spaceMap Ψ z))
    (fun i z hz hs => by
      simp only [hFh_def, blend_eq_of_mem (show ζ₁ z.2 = 1 from hζ₁1 _ hs),
        posProj_of_nonneg (show 0 < z.2 k0 from hz.2).le])
    (fun z hz hs => by
      simp only [hγh_def, blend_eq_of_mem (show ζ₁ z.2 = 1 from hζ₁1 _ hs),
        posProj_of_nonneg (show 0 < z.2 k0 from hz.2).le])
  refine ⟨Ψ '' tsupport ζ, hζc.isCompact.image hΨc, ?_, v, vt, vx, vxx, hv,
    fun t y hy => hvs t y fun h => hy ⟨y, h, rfl⟩, hvB⟩
  rintro _ ⟨y, hy, rfl⟩
  exact (hζU hy).1

/-- **The flat lift on every chart** under the coefficient hypotheses of the target theorem
(`β`, `γ` bounded, Lipschitz in `x`, `θ`-Hölder in `t` on `ℝ × Ω̄`, `θ > ½`; `β` oblique),
given the multiplied half-space lift. -/
theorem flatChartLiftAll_of_frozen {d : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) (hd : 0 < d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩo : IsOpen Ω) (T : WithBot ℝ) {K δ θ : ℝ}
    (hK : 0 ≤ K) (hδ : 0 < δ) (hθ : 1 / 2 < θ)
    {β : Fin d → ℝ × (Fin d → ℝ) → ℝ} {γ : ℝ × (Fin d → ℝ) → ℝ}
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
    (hobl : ∀ t : ℝ, ∀ x ∈ frontier Ω,
      δ ≤ |∑ i, β i (t, WithLp.ofLp x) * TauCeti.PDE.c1OutwardNormal hd Ω x i|)
    (hmul : FlatMulLiftAll p T) : FlatChartLiftAll p hd Ω T β γ := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  choose Lb hLb using hβ_lipx
  choose Hb hHb using hβ_holt
  obtain ⟨Lg, hLg⟩ := hγ_lipx
  obtain ⟨Hg, hHg⟩ := hγ_holt
  set Lc : ℝ := ∑ i, (Lb i : ℝ) + Lg
  set H : ℝ := ∑ i, (Hb i : ℝ) + Hg
  have hs0 : ∀ (f : Fin (n + 1) → ℝ≥0), 0 ≤ ∑ i, (f i : ℝ) := fun f =>
    Finset.sum_nonneg fun i _ => (f i).2
  have hs1 : ∀ (f : Fin (n + 1) → ℝ≥0) (i : Fin (n + 1)), (f i : ℝ) ≤ ∑ i, (f i : ℝ) :=
    fun f i => Finset.single_le_sum (f := fun i => (f i : ℝ)) (fun j _ => (f j).2)
      (Finset.mem_univ i)
  have hLc0 : 0 ≤ Lc := add_nonneg (hs0 Lb) Lg.2
  have hH0 : 0 ≤ H := add_nonneg (hs0 Hb) Hg.2
  have hLbc : ∀ i, (Lb i : ℝ) ≤ Lc := fun i => le_add_of_le_of_nonneg (hs1 Lb i) Lg.2
  have hHbc : ∀ i, (Hb i : ℝ) ≤ H := fun i => le_add_of_le_of_nonneg (hs1 Hb i) Hg.2
  have hpow : ∀ t s : ℝ, 0 ≤ |t - s| ^ θ := fun t s => Real.rpow_nonneg (abs_nonneg _) _
  intro W Ψ DΨ KΨ LΨ MΨ Φ DΦ KΦ LΦ MΦ y₀ r hWo _ hr hΨ hDΨ hM hanti hΦ hDΦ _ _ hflat hΦΨ hWsub
    hΨΦ
  exact flatChartLift_of_chart hp1 hp T hΩo hWo hΨ hDΨ hM hanti hΦ hDΦ hr hflat hΦΨ hWsub hΨΦ
    hθ hK hLc0 hH0
    (fun k t x hx => hβ_bdd k _ (mem_closure_parabolicCyl_bot (by simpa using hx)))
    (fun k t x hx y hy => (hLb k t x hx y hy).trans
      (mul_le_mul_of_nonneg_right (hLbc k) dist_nonneg))
    (fun k t s x hx => (hHb k t s x hx).trans (mul_le_mul_of_nonneg_right (hHbc k) (hpow t s)))
    (fun t x hx => hγ_bdd _ (mem_closure_parabolicCyl_bot (by simpa using hx)))
    (fun t x hx y hy => (hLg t x hx y hy).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hs0 Lb)) dist_nonneg))
    (fun t s x hx => (hHg t s x hx).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hs0 Hb)) (hpow t s)))
    hδ hobl hmul

/-- **The lift on `Q_T` for every `T`** (the lift input of the target theorem) from the
multiplied half-space lift, under the coefficient hypotheses of the target theorem. -/
theorem obliqueLift_of_flatMulLiftAll {d : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    (hd : 0 < d) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsC11Domain hd Ω)
    {K δ θ : ℝ} (hK : 0 ≤ K) (hδ : 0 < δ) (hθ : 1 / 2 < θ)
    {β : Fin d → ℝ × (Fin d → ℝ) → ℝ} {γ : ℝ × (Fin d → ℝ) → ℝ}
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
    (hobl : ∀ t : ℝ, ∀ x ∈ frontier Ω,
      δ ≤ |∑ i, β i (t, WithLp.ofLp x) * TauCeti.PDE.c1OutwardNormal hd Ω x i|)
    (hmul : ∀ T : WithBot ℝ, FlatMulLiftAll p T) :
    ∀ T : WithBot ℝ, ObliqueLift p (parabolicCyl Ω T) β γ := fun T =>
  obliqueLift_of_flatChartLiftAll hp1 hp hd hΩ T
    (flatChartLiftAll_of_frozen hp1 hp hd hΩ.isOpen T hK hδ hθ hβ_lipx hβ_holt hβ_bdd hγ_lipx
      hγ_holt hγ_bdd hobl (hmul T))

end ReactionDiffusionLib.ParabolicOblique.Assembly

end
