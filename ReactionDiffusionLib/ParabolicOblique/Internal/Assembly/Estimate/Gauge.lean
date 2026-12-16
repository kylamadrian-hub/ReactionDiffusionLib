/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.TransportFreezing
public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.ExtExpMul
public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.LemmaCMult

/-!
# The exponential gauge

The boundary piece with the Robin gauge, multipliers with bounded derivatives, the frozen
operator applied to a product, and uniform bounds for the exponential gauge.

Sections, in dependency order (each keeps its own docstring, `open`s and
`variable`s):

* The boundary piece with the Robin gauge
* Multipliers with bounded derivatives
* Bounds for the gauge multiplier
* The frozen operator applied to a product
* The exponential gauge: multiplier estimates in the Leibniz form of `W^{1,2}_p`
* Uniform bounds for the exponential gauge

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008.
-/

/-!
## The boundary piece with the Robin gauge

Boundary piece of the bounded-domain assembly, Robin step. After straightening, the boundary
condition of `v = u ∘ Ψ̃` is of Robin type, `D_0 v + m v − g ∈ W̊`. The gauge
`V = η e^{φ} v` (`φ = x_0 E_ψ m`, `η ≡ 1` on the support of `v`) turns it into the Neumann
condition `D_0 V − ĝ ∈ W̊` with `ĝ = η e^{φ} g + (D_0 η) e^{φ} v` (`lemmaR_boundary_neumannCyl`),
and the model estimate in trace form applies to `V`. The multiplier facts enter here as
hypotheses with constants `C_f` (bounds of `η e^{φ}` and of its inverse on the support) and `δ`
(commutator size, of order `λ^{-1/2}`):

* `‖v‖_{W,λ} ≤ C_f ‖V‖_{W,λ}` (inverse gauge),
* `‖L_A V‖ ≤ C_f ‖L_A v‖ + δ ‖v‖_{W,λ}` (commutator of the operator with the gauge),
* `‖ĝ‖_{G,λ} ≤ C_f G + δ ‖v‖_{W,λ}` (the gauged data).

Then (`exists_boundary_piece_gauge_le`) for `L̃ v` with `|A − ã| ≤ ε`, `|b̃|, |c̃| ≤ K`,
`‖L̃ v‖ ≤ C_op Lu + E′` and `C_f N (C_f ε′ + 2δ) ≤ 1/2`:
`‖u‖_{W,λ} ≤ 2C (C_f N C_f (C_op Lu + E′ + G))`, with `r, τ, C, N` as in
`exists_boundary_piece_trace_le` (independent of the base point, of `T` and of `λ ≥ 1`).
The arithmetic core is `gauge_piece_le`.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (localisation, flattening, freezing and absorption; elliptic case).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Function ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal NNReal

/-- **The gauged boundary piece, abstract form.** -/
theorem gauge_piece_le {W Wv WV Lv LV Gh Lu Gg E' : ℝ≥0∞} {C Cf N Cop ε δ : ℝ≥0∞}
    (hback : W ≤ C * Wv) (hinv : Wv ≤ Cf * WV) (hmodel : WV ≤ N * (LV + Gh))
    (hLV : LV ≤ Cf * Lv + δ * Wv) (hGh : Gh ≤ Cf * Gg + δ * Wv)
    (hLv : Lv ≤ Cop * Lu + E' + ε * Wv) (hfin : Wv ≠ ∞)
    (hsmall : Cf * N * (Cf * ε + 2 * δ) ≤ 2⁻¹) :
    W ≤ 2 * C * (Cf * N * Cf * (Cop * Lu + E' + Gg)) := by
  have h : Wv ≤ Cf * N * Cf * (Cop * Lu + E' + Gg) + Cf * N * (Cf * ε + 2 * δ) * Wv := by
    calc Wv ≤ Cf * WV := hinv
      _ ≤ Cf * (N * (LV + Gh)) := by gcongr
      _ ≤ Cf * (N * (Cf * (Cop * Lu + E' + ε * Wv) + δ * Wv + (Cf * Gg + δ * Wv))) := by
          gcongr
          exact hLV.trans (by gcongr)
      _ = Cf * N * Cf * (Cop * Lu + E' + Gg) + Cf * N * (Cf * ε + 2 * δ) * Wv := by ring
  have h' := absorb_le hfin hsmall h
  calc W ≤ C * Wv := hback
    _ ≤ C * (2 * (Cf * N * Cf * (Cop * Lu + E' + Gg))) := by gcongr
    _ = 2 * C * (Cf * N * Cf * (Cop * Lu + E' + Gg)) := by ring

/-- **The boundary piece on `Q_T` with the Robin gauge** (every `T ∈ [−∞, ∞)`). Same `r, τ, C, N`
as `exists_boundary_piece_trace_le`; the gauged function `V` satisfies the Neumann condition
`W̊(D_0 V − ĝ)`, `ĝ ∈ G(Q_T)`, and the three multiplier bounds are hypotheses. -/
theorem exists_boundary_piece_gauge_le {n : ℕ} {ψ V1 : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {V' : Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {θ K L H : ℝ}
    (hV : IsBoundaryCoeff θ K L H V1) (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j))
    (hθ : 1 / 2 ≤ θ) (hH : 0 ≤ H) (hL : 0 ≤ L) (hψ : ContDiff ℝ 2 ψ)
    (hψc : HasCompactSupport ψ) (hψ0 : ∀ q, 0 ≤ ψ q) (hψ1 : ∫ q, ψ q = 1) {c : ℝ}
    (hc0 : 0 < c) (hc : ∀ q, c ≤ 1 + V1 q) {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) {p : ℝ≥0∞}
    (hp : 1 < p) (hp' : p < ∞) :
    ∃ r τ : ℝ, 0 < r ∧ r ≤ 1 / 3 ∧ 0 < τ ∧ ∃ C N : ℝ≥0,
      ∀ t₀ (y₀ : EuclideanSpace ℝ (Fin n)), ∀ (T : WithBot ℝ) (lam : ℝ), 1 ≤ lam →
      ∀ {u ut : ℝ × (Fin (n + 1) → ℝ) → ℂ} {ux : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
        {uxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ},
        IsW12pSobolev p (neumannCyl 0 T) u ut ux uxx →
      ∀ {v vt : ℝ × (Fin (n + 1) → ℝ) → ℂ} {vx : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
        {vxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ},
        v = (fun z => u (timeMap (straightenGlob ψ V1 V' r τ t₀ y₀) z)) →
        vt = chainDTT ut ux (straightenGlob ψ V1 V' r τ t₀ y₀)
          (straightenGlobT ψ V1 V' r τ t₀ y₀) →
        vx = chainDXT ux (straightenGlob ψ V1 V' r τ t₀ y₀)
          (straightenGlobD ψ V1 V' r τ t₀ y₀) →
        vxx = chainDXXT ux uxx (straightenGlob ψ V1 V' r τ t₀ y₀)
          (straightenGlobD ψ V1 V' r τ t₀ y₀) →
      ∀ (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ), IsCh4Coeff κ (fun _ => A) →
      ∀ (a : ℝ × (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
        (b : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ) (cc : ℝ × (Fin (n + 1) → ℝ) → ℝ)
        {ε Kb : ℝ}, 0 ≤ ε → 0 ≤ Kb →
        (∀ᵐ z ∂(volume.restrict (neumannCyl 0 T)), ∀ i j, |A i j - a z i j| ≤ ε) →
        (∀ᵐ z ∂(volume.restrict (neumannCyl 0 T)), ∀ i, |b i z| ≤ Kb) →
        (∀ᵐ z ∂(volume.restrict (neumannCyl 0 T)), |cc z| ≤ Kb) →
        AEStronglyMeasurable (fun z => vt z + ∑ i, ∑ j, (a z i j : ℂ) * vxx i j z +
          ∑ i, (b i z : ℂ) * vx i z + (cc z : ℂ) * v z - (lam : ℂ) * v z)
          (volume.restrict (neumannCyl 0 T)) →
      ∀ {V Vt : ℝ × (Fin (n + 1) → ℝ) → ℂ} {Vx : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
        {Vxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ},
        IsW12pSobolev p (neumannCyl 0 T) V Vt Vx Vxx →
      ∀ gh ght ghx, IsLiftClassG p (neumannCyl (0 : Fin (n + 1)) T) gh ght ghx →
        IsW01pZero p (neumannCyl (0 : Fin (n + 1)) T) (fun z => Vx 0 z - gh z) →
      ∀ {Lu Cop E' Gg Cf δ : ℝ≥0∞},
        wNormLam p (neumannCyl 0 T) lam v vt vx vxx ≤
          Cf * wNormLam p (neumannCyl 0 T) lam V Vt Vx Vxx →
        eLpNorm (fun z => Vt z + ∑ i, ∑ j, (A i j : ℂ) * Vxx i j z - (lam : ℂ) * V z) p
            (volume.restrict (neumannCyl 0 T)) ≤
          Cf * eLpNorm (fun z => vt z + ∑ i, ∑ j, (A i j : ℂ) * vxx i j z - (lam : ℂ) * v z) p
            (volume.restrict (neumannCyl 0 T)) +
            δ * wNormLam p (neumannCyl 0 T) lam v vt vx vxx →
        gNormH p (neumannCyl 0 T) lam gh ght ghx ≤
          Cf * Gg + δ * wNormLam p (neumannCyl 0 T) lam v vt vx vxx →
        eLpNorm (fun z => vt z + ∑ i, ∑ j, (a z i j : ℂ) * vxx i j z +
          ∑ i, (b i z : ℂ) * vx i z + (cc z : ℂ) * v z - (lam : ℂ) * v z) p
          (volume.restrict (neumannCyl 0 T)) ≤ Cop * Lu + E' →
        Cf * N * (Cf * ENNReal.ofReal (((n + 1 : ℕ) : ℝ) ^ 2 * ε +
          ((n + 1 : ℕ) : ℝ) * Kb * (Real.sqrt lam)⁻¹ + Kb * lam⁻¹) + 2 * δ) ≤ 2⁻¹ →
        wNormLam p (neumannCyl 0 T) lam u ut ux uxx ≤
          2 * C * (Cf * N * Cf * (Cop * Lu + E' + Gg)) := by
  obtain ⟨r, τ, hr0, hr3, hτ0, C, hC⟩ :=
    exists_straightenGlob_wNormLam_equiv_sob hV hV' hθ hH hL hψ hψc hψ0 hψ1 hc0 hc hp.le
      hp'.ne
  obtain ⟨N, hN⟩ := model_wNormLam_le (n := n) hκ hp hp'
  refine ⟨r, τ, hr0, hr3, hτ0, C, N, fun t₀ y₀ T lam hlam u ut ux uxx hu v vt vx vxx ev evt
    evx evxx A hA a b cc ε Kb hε hKb hosc hb hcc hLm V Vt Vx Vxx hVs gh ght ghx hg hB
    Lu Cop E' Gg Cf δ hinv hLV hGh hop hsmall => ?_⟩
  obtain ⟨hv, hback⟩ := hC t₀ y₀ T lam hlam hu
  rw [← ev, ← evt, ← evx, ← evxx] at hv hback
  have hlam0 : 0 < lam := zero_lt_one.trans_le hlam
  have hmodel := hN A hA lam hlam T V Vt Vx Vxx hVs gh ght ghx hg hB
  have hfreeze := eLpNorm_frozenOp_le_wNormH hp.le A a b cc hε hKb hosc hb hcc hlam0 hv hLm
  have hWH := wNormH_le_wNormLam (lam := lam) hp.le v vt
    (fun i => (hv.2.2.1 i).aestronglyMeasurable) (fun i j => (hv.2.2.2.1 i j).aestronglyMeasurable)
  refine gauge_piece_le hback hinv (by simpa using hmodel) hLV hGh ?_ (wNormLam_lt_top hv).ne
    hsmall
  refine hfreeze.trans ?_
  push_cast at hop ⊢
  gcongr

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## Multipliers with bounded derivatives

Boundary piece of the bounded-domain assembly, Robin step, multiplier bounds. For a real
multiplier `f` with `|f|, |∂_t f|, |D_i f|, |D_{ij} f| ≤ B` and `λ ≥ 1`, the product `v f` with
its Leibniz derivatives satisfies `‖v f‖_{W,λ} ≤ ((d + 1)² + 1) B ‖v‖_{W,λ}`
(`wNormLam_mul_le_const`). This is the inverse-gauge bound `‖v‖_{W,λ} ≤ C_f ‖V‖_{W,λ}` of
`exists_boundary_piece_gauge_le` when `v = e^{−φ} V` on the support of `v`.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (localisation, flattening, freezing and absorption; elliptic case).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory ReactionDiffusionLib.Krylov
    ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
open scoped ENNReal NNReal

variable {d : ℕ}

/-- **Multiplication by a function with bounded derivatives** (`λ ≥ 1`):
`‖v f‖_{W,λ} ≤ ((d + 1)² + 1) B ‖v‖_{W,λ}` for `|f|, |f_t|, |D_i f|, |D_{ij} f| ≤ B`. -/
theorem wNormLam_mul_le_const {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set (ℝ × (Fin d → ℝ))} {lam B : ℝ}
    (hlam : 1 ≤ lam) (hB : 0 ≤ B)
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {f ft : ℝ × (Fin d → ℝ) → ℝ} {fx : Fin d → ℝ × (Fin d → ℝ) → ℝ}
    {fxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℝ}
    (hf : Measurable f) (hft : Measurable ft) (hfx : ∀ i, Measurable (fx i))
    (hfxx : ∀ i j, Measurable (fxx i j))
    (bf : ∀ z, |f z| ≤ B) (bft : ∀ z, |ft z| ≤ B)
    (bfx : ∀ i z, |fx i z| ≤ B) (bfxx : ∀ i j z, |fxx i j z| ≤ B) :
    wNormLam p Ω lam (fun z => u z * (f z : ℂ))
        (fun z => ut z * (f z : ℂ) + u z * (ft z : ℂ))
        (fun i z => ux i z * (f z : ℂ) + u z * (fx i z : ℂ))
        (fun i j z => uxx i j z * (f z : ℂ) + ux i z * (fx j z : ℂ) +
          ux j z * (fx i z : ℂ) + u z * (fxx i j z : ℂ)) ≤
      ENNReal.ofReal (((d + 1) ^ 2 + 1) * B) * wNormLam p Ω lam u ut ux uxx := by
  have hs1 : 1 ≤ Real.sqrt lam := Real.one_le_sqrt.2 hlam
  have hs0 : 0 < Real.sqrt lam := zero_lt_one.trans_le hs1
  have hBs : B ≤ B * Real.sqrt lam := le_mul_of_one_le_right hB hs1
  have h := wNormLam_mul_le hp (Ω := Ω) hlam (M := B * Real.sqrt lam) (mul_nonneg hB hs0.le)
    (u := u) (ut := ut) (ux := ux) (uxx := uxx) hf hft hfx hfxx
    (fun z => by rw [mul_div_cancel_right₀ _ hs0.ne']; exact bf z)
    (fun z => (bft z).trans hBs) (fun i z => (bfx i z).trans hBs)
    (fun i j z => (bfxx i j z).trans (hBs.trans (le_mul_of_one_le_right
      (mul_nonneg hB hs0.le) hs1)))
  have e : ((d + 1 : ℝ) ^ 2 + 1) * (B * Real.sqrt lam) / Real.sqrt lam =
      ((d + 1) ^ 2 + 1) * B := by
    field_simp
  rw [e] at h
  exact h

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## Bounds for the gauge multiplier

Boundary piece of the bounded-domain assembly, Robin step, multiplier bounds. For a boundary
coefficient `m ∈ M_θ(K, L, H)` with `θ > ½` and a `C²` cut-off `η` with compact support
vanishing for `|x_k| ≥ 1`, the gauge multiplier `f = η e^{x_k E_ψ m}` (`extExpMul ψ m η k`)
satisfies

`|f|, |∂_t f|, |D_i f|, |D_j D_i f| ≤ B`

for one constant `B`, where `D_j D_i f` is the slice derivative `sliceDeriv (D_i f) j` carried
by the product `u f ∈ W^{1,2}_p` (`isW12pSobolev_mul_extExpMul`); all four are measurable
(`exists_bounds_extExpMul`). Applied with `m` and `−m`, this gives the multiplier bounds of
`wNormLam_mul_le_const` and `eLpNorm_frozenOp_mul_le` for the gauge `η e^{φ}` and its inverse
`η′ e^{−φ}`.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (localisation, flattening, freezing and absorption; elliptic case).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory ReactionDiffusionLib.Krylov
    ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
open scoped ENNReal NNReal

variable {n : ℕ} {θ K L H : ℝ} {m ψ : ℝ × (Fin n → ℝ) → ℝ}

/-- A continuous function with compact support is bounded by a nonnegative constant. -/
theorem exists_abs_le_of_continuous {d : ℕ} {g : ℝ × (Fin d → ℝ) → ℝ} (hg : Continuous g)
    (hcs : HasCompactSupport g) : ∃ B : ℝ, 0 ≤ B ∧ ∀ z, |g z| ≤ B := by
  obtain ⟨B, hB⟩ := hg.bounded_above_of_compact_support hcs
  exact ⟨max B 0, le_max_right _ _, fun z => by
    rw [← Real.norm_eq_abs]; exact (hB z).trans (le_max_left _ _)⟩

/-- **Bounds for the gauge multiplier** `f = η e^{x_k E_ψ m}`: one constant bounds `|f|`,
`|∂_t f|`, `|D_i f|` and the slice derivatives `|D_j D_i f|`, all of which are measurable. -/
theorem exists_bounds_extExpMul (hm : IsBoundaryCoeff θ K L H m) (hθ : 1 / 2 < θ)
    (hH : 0 ≤ H) (hL : 0 ≤ L) (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ)
    (hψ1 : ∫ q, ψ q = 1) {η : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hη : ContDiff ℝ 2 η) {R : ℝ}
    (hηR : ∀ z, R < ‖z‖ → η z = 0) (k : Fin (n + 1)) (hηk : ∀ z, 1 ≤ |z.2 k| → η z = 0) :
    ∃ B : ℝ, 0 ≤ B ∧
      Measurable (extExpMul ψ m η k) ∧ Measurable (dT (extExpMul ψ m η k)) ∧
      (∀ i, Measurable (dX (extExpMul ψ m η k) i)) ∧
      (∀ i j, Measurable (sliceDeriv (dX (extExpMul ψ m η k) i) j)) ∧
      (∀ z, |extExpMul ψ m η k z| ≤ B) ∧ (∀ z, |dT (extExpMul ψ m η k) z| ≤ B) ∧
      (∀ i z, |dX (extExpMul ψ m η k) i z| ≤ B) ∧
      ∀ i j z, |sliceDeriv (dX (extExpMul ψ m η k) i) j z| ≤ B := by
  have hψ1' : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  set f := extExpMul ψ m η k with hf_def
  have hf : ContDiff ℝ 1 f :=
    (hη.of_le (by norm_num)).mul (Real.contDiff_exp.comp
      ((contDiff_extProd hm hθ hH hL hψ1' hψc hψ1).comp (splitMap k).contDiff))
  have hfR : ∀ z, R < ‖z‖ → f z = 0 := fun z hz => by simp [hf_def, extExpMul, hηR z hz]
  have hcs : HasCompactSupport f := hasCompactSupport_of_far hfR
  have hDf : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hT : Continuous (dT f) := hDf.clm_apply continuous_const
  have hX : ∀ i, Continuous (dX f i) := fun i => hDf.clm_apply continuous_const
  obtain ⟨B₀, hB₀, hf0⟩ := exists_abs_le_of_continuous hf.continuous hcs
  have hcsD : ∀ v : ℝ × (Fin (n + 1) → ℝ), HasCompactSupport fun z => fderiv ℝ f z v :=
    fun v => (hcs.fderiv (𝕜 := ℝ)).comp_left
      (g := fun A : (ℝ × (Fin (n + 1) → ℝ)) →L[ℝ] ℝ => A v) (by simp)
  obtain ⟨BT, hBT, hfT⟩ := exists_abs_le_of_continuous hT (hcsD dirT)
  choose BX hBX hfX using fun i => exists_abs_le_of_continuous (hX i) (hcsD (dirX i))
  obtain ⟨Lf, hLf, hlip⟩ := exists_lip_dX_extExpMul hm hθ hH hL hψ hψc hψ1 hη hηR k hηk
  set B := B₀ + BT + ∑ i, BX i + Lf
  have hsX : 0 ≤ ∑ i, BX i := Finset.sum_nonneg fun i _ => hBX i
  have hXle : ∀ i, BX i ≤ ∑ i, BX i := fun i =>
    Finset.single_le_sum (fun i _ => hBX i) (Finset.mem_univ i)
  refine ⟨B, by positivity, hf.continuous.measurable, hT.measurable,
    fun i => (hX i).measurable, fun i j => ?_, fun z => (hf0 z).trans (by linarith),
    fun z => (hfT z).trans (by linarith), fun i z => (hfX i z).trans (by linarith [hXle i]),
    fun i j z => (abs_sliceDeriv_le hLf (hlip i) j z).trans (by linarith)⟩
  exact measurable_fderiv_apply_const_with_param ℝ (f := fun t x => dX f i (t, x)) (hX i)
    (Pi.single j 1)

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The frozen operator applied to a product

Boundary piece of the bounded-domain assembly, Robin step, operator commutator. For a constant
matrix `A` with `|A_ij| ≤ K_A`, `L₀w = w_t + Σ_ij A_ij D_ij w − λ w`, and `V = v f` with its
Leibniz derivatives,

`L₀V = f L₀v + v (f_t + Σ_ij A_ij D_ij f) + Σ_ij A_ij (D_i v D_j f + D_j v D_i f)`.

Hence, for `|f| ≤ B₀`, `|f_t|, |D_i f|, |D_ij f| ≤ B₁` and `λ ≥ 1`,

`‖L₀V‖_p ≤ B₀ ‖L₀v‖_p + (B₁ (1 + d² K_A) + 2 d K_A B₁) λ^{−1/2} ‖v‖_{W,λ}`

(`eLpNorm_frozenOp_mul_le`): the lower-order terms are absorbed by `λ ‖v‖` and
`√λ Σ_i ‖D_i v‖`. This is the operator hypothesis of `exists_boundary_piece_gauge_le`. Only
`sup |f|` enters the leading constant; the derivative bounds enter with the factor `λ^{−1/2}`.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (localisation, flattening, freezing and absorption; elliptic case).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory ReactionDiffusionLib.Krylov
    ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
open scoped ENNReal NNReal

variable {d : ℕ}

/-- `|f_t + Σ_ij A_ij D_ij f| ≤ B₁ + d² K_A B₁`. -/
theorem abs_add_sum_sum_le {A : Matrix (Fin d) (Fin d) ℝ} {KA B₁ : ℝ}
    (hA : ∀ i j, |A i j| ≤ KA) {a : ℝ} {b : Fin d → Fin d → ℝ}
    (ha : |a| ≤ B₁) (hb : ∀ i j, |b i j| ≤ B₁) :
    |a + ∑ i, ∑ j, A i j * b i j| ≤ B₁ + d * d * KA * B₁ := by
  refine (abs_add_le _ _).trans (add_le_add ha ?_)
  calc |∑ i, ∑ j, A i j * b i j| ≤ ∑ i : Fin d, ∑ j : Fin d, KA * B₁ := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul]
        exact mul_le_mul (hA i j) (hb i j) (abs_nonneg _) ((abs_nonneg _).trans (hA i j))
    _ = d * d * KA * B₁ := by simp; ring

/-- **The frozen operator applied to `v f`.** For a constant matrix `A` (`|A_ij| ≤ K_A`),
`|f| ≤ B₀`, `|f_t|, |D_i f|, |D_ij f| ≤ B₁` (all measurable) and `λ ≥ 1`:
`‖L₀(v f)‖_p ≤ B₀ ‖L₀v‖_p + (B₁ (1 + d² K_A) + 2 d K_A B₁) λ^{−1/2} ‖v‖_{W,λ}`, where
`L₀w = w_t + Σ_ij A_ij D_ij w − λ w` and `v f` carries its Leibniz derivatives. -/
theorem eLpNorm_frozenOp_mul_le {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set (ℝ × (Fin d → ℝ))}
    {lam KA B₀ B₁ : ℝ} (hlam : 1 ≤ lam) (hKA : 0 ≤ KA) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁)
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i j, |A i j| ≤ KA)
    {v vt : ℝ × (Fin d → ℝ) → ℂ} {vx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {f ft : ℝ × (Fin d → ℝ) → ℝ} {fx : Fin d → ℝ × (Fin d → ℝ) → ℝ}
    {fxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℝ}
    (hf : Measurable f) (hft : Measurable ft) (hfx : ∀ i, Measurable (fx i))
    (hfxx : ∀ i j, Measurable (fxx i j))
    (bf : ∀ z, |f z| ≤ B₀) (bft : ∀ z, |ft z| ≤ B₁)
    (bfx : ∀ i z, |fx i z| ≤ B₁) (bfxx : ∀ i j z, |fxx i j z| ≤ B₁) :
    eLpNorm (fun z => (vt z * (f z : ℂ) + v z * (ft z : ℂ)) +
        ∑ i, ∑ j, (A i j : ℂ) * (vxx i j z * (f z : ℂ) + vx i z * (fx j z : ℂ) +
          vx j z * (fx i z : ℂ) + v z * (fxx i j z : ℂ)) - (lam : ℂ) * (v z * (f z : ℂ))) p
        (volume.restrict Ω) ≤
      ENNReal.ofReal B₀ * eLpNorm (fun z => vt z + ∑ i, ∑ j, (A i j : ℂ) * vxx i j z -
          (lam : ℂ) * v z) p (volume.restrict Ω) +
        ENNReal.ofReal ((B₁ + d * d * KA * B₁ + 2 * d * KA * B₁) * (Real.sqrt lam)⁻¹) *
          wNormLam p Ω lam v vt vx vxx := by
  set μ := volume.restrict Ω
  set Lv : ℝ × (Fin d → ℝ) → ℂ := fun z => vt z + ∑ i, ∑ j, (A i j : ℂ) * vxx i j z -
    (lam : ℂ) * v z
  set g1 : ℝ × (Fin d → ℝ) → ℝ := fun z => ft z + ∑ i, ∑ j, A i j * fxx i j z
  set X : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ := fun i j z =>
    vx i z * ((A i j * fx j z : ℝ) : ℂ) + vx j z * ((A i j * fx i z : ℝ) : ℂ)
  have hpt : (fun z => (vt z * (f z : ℂ) + v z * (ft z : ℂ)) +
        ∑ i, ∑ j, (A i j : ℂ) * (vxx i j z * (f z : ℂ) + vx i z * (fx j z : ℂ) +
          vx j z * (fx i z : ℂ) + v z * (fxx i j z : ℂ)) - (lam : ℂ) * (v z * (f z : ℂ))) =
      (fun z => Lv z * (f z : ℂ)) + (fun z => v z * (g1 z : ℂ)) + ∑ i, ∑ j, X i j := by
    funext z
    have hS : ∑ i, ∑ j, (A i j : ℂ) * (vxx i j z * (f z : ℂ) + vx i z * (fx j z : ℂ) +
          vx j z * (fx i z : ℂ) + v z * (fxx i j z : ℂ)) =
        (∑ i, ∑ j, (A i j : ℂ) * vxx i j z) * (f z : ℂ) +
          v z * ∑ i, ∑ j, ((A i j * fxx i j z : ℝ) : ℂ) + ∑ i, ∑ j, X i j z := by
      simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, X]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      push_cast
      ring
    simp only [Pi.add_apply, Finset.sum_apply, Lv, g1, hS]
    push_cast
    ring
  have hX : ∀ i j, eLpNorm (X i j) p μ ≤ ENNReal.ofReal (KA * B₁) * eLpNorm (vx i) p μ +
      ENNReal.ofReal (KA * B₁) * eLpNorm (vx j) p μ := fun i j =>
    eLpNorm_mul_add_mul_le hp (by positivity) (by positivity)
      (measurable_const.mul (hfx j)) (measurable_const.mul (hfx i))
      (fun z => by
        rw [abs_mul]
        exact mul_le_mul (hA i j) (bfx j z) (abs_nonneg _) hKA)
      (fun z => by
        rw [abs_mul]
        exact mul_le_mul (hA i j) (bfx i z) (abs_nonneg _) hKA)
  set S := ∑ i, eLpNorm (vx i) p μ
  have hXs : eLpNorm (∑ i, ∑ j, X i j) p μ ≤ ENNReal.ofReal (2 * d * KA * B₁) * S := by
    refine (eLpNorm_sum_le hp).trans ?_
    refine (Finset.sum_le_sum fun i _ => (eLpNorm_sum_le hp).trans
      (Finset.sum_le_sum fun j _ => hX i j)).trans (le_of_eq ?_)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, S]
    have e : ENNReal.ofReal (2 * d * KA * B₁) = 2 * d * ENNReal.ofReal (KA * B₁) := by
      rw [show (2 * d * KA * B₁ : ℝ) = ((2 * d : ℕ) : ℝ) * (KA * B₁) by push_cast; ring,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
      push_cast
      ring
    rw [e]
    ring
  have hg1 : ∀ z, |g1 z| ≤ B₁ + d * d * KA * B₁ := fun z =>
    abs_add_sum_sum_le hA (bft z) (fun i j => bfxx i j z)
  have hg1m : Measurable g1 :=
    hft.add (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      measurable_const.mul (hfxx i j))
  have h1 := eLpNorm_mul_ofReal_le (μ := μ) (p := p) (g := Lv) hB₀ hf bf
  have h2 := eLpNorm_mul_ofReal_le (μ := μ) (p := p) (g := v) (by positivity) hg1m hg1
  -- absorption into `‖v‖_{W,λ}`
  have hsq1 : 1 ≤ Real.sqrt lam := Real.one_le_sqrt.2 hlam
  have hsq0 : 0 < Real.sqrt lam := zero_lt_one.trans_le hsq1
  have hW1 : ENNReal.ofReal lam * eLpNorm v p μ ≤ wNormLam p Ω lam v vt vx vxx := by
    unfold wNormLam; exact le_add_self
  have hW2 : ENNReal.ofReal (Real.sqrt lam) * S ≤ wNormLam p Ω lam v vt vx vxx := by
    unfold wNormLam; exact le_add_right le_add_self
  set c₁ := B₁ + d * d * KA * B₁
  set c₂ := 2 * d * KA * B₁
  have hc₁ : 0 ≤ c₁ := by positivity
  have hc₂ : 0 ≤ c₂ := by positivity
  have hv1 : ENNReal.ofReal c₁ * eLpNorm v p μ ≤
      ENNReal.ofReal (c₁ * (Real.sqrt lam)⁻¹) * wNormLam p Ω lam v vt vx vxx := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hW1 zero_le)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    gcongr
    have hl : (Real.sqrt lam)⁻¹ * lam = Real.sqrt lam := by
      rw [← Real.sq_sqrt (zero_le_one.trans hlam)]; field_simp
      rw [Real.sq_sqrt (zero_le_one.trans hlam), Real.sq_sqrt (zero_le_one.trans hlam)]
    rw [mul_assoc, hl]
    exact le_mul_of_one_le_right hc₁ hsq1
  have hv2 : ENNReal.ofReal c₂ * S ≤
      ENNReal.ofReal (c₂ * (Real.sqrt lam)⁻¹) * wNormLam p Ω lam v vt vx vxx := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hW2 zero_le)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_assoc,
      inv_mul_cancel₀ hsq0.ne', mul_one]
  rw [hpt]
  refine (eLpNorm_add_le hp).trans ?_
  refine (add_le_add ((eLpNorm_add_le hp).trans (add_le_add h1 h2)) hXs).trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl ((add_le_add hv1 hv2).trans (le_of_eq ?_))
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 2
  ring

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The exponential gauge: multiplier estimates in the Leibniz form of `W^{1,2}_p`

Boundary piece of the bounded-domain assembly, Robin step. For the gauge multiplier
`f = η e^{x_k E_ψ m}` (`extExpMul ψ m η k`, `θ > ½`, `η ∈ C²` with compact support vanishing
for `|x_k| ≥ 1`) there is one constant `B` such that, for every `λ ≥ 1`, every constant matrix `A`
with `|A_ij| ≤ K_A` and every `v` (with the Leibniz derivatives of `v f` exactly as produced by
`isW12pSobolev_mul_extExpMul`),

* `‖v f‖_{W,λ} ≤ ((d + 1)² + 1) B ‖v‖_{W,λ}`, and
* `‖L₀(v f)‖_p ≤ B ‖L₀v‖_p + (B + d² K_A B + 2 d K_A B) λ^{−1/2} ‖v‖_{W,λ}`,
  `L₀w = w_t + Σ_ij A_ij D_ij w − λ w`

(`exists_extExpMul_gauge_bounds`). Applied to `m` these are the operator hypothesis of
`exists_boundary_piece_gauge_le`; applied to `−m` (inverse gauge) the first one gives its
inverse-gauge hypothesis once `v = e^{−φ} η′ V` is identified with its derivatives.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (localisation, flattening, freezing and absorption; elliptic case).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory ReactionDiffusionLib.Krylov
    ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
open scoped ENNReal NNReal

variable {n : ℕ} {θ K L H : ℝ} {m ψ : ℝ × (Fin n → ℝ) → ℝ}

/-- **Multiplier estimates for the exponential gauge**, in the Leibniz form of
`isW12pSobolev_mul_extExpMul`; the constant `B` depends only on `ψ`, `m`, `η`, `k`. -/
theorem exists_extExpMul_gauge_bounds (hm : IsBoundaryCoeff θ K L H m) (hθ : 1 / 2 < θ)
    (hH : 0 ≤ H) (hL : 0 ≤ L) (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ)
    (hψ1 : ∫ q, ψ q = 1) {η : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hη : ContDiff ℝ 2 η) {R : ℝ}
    (hηR : ∀ z, R < ‖z‖ → η z = 0) (k : Fin (n + 1)) (hηk : ∀ z, 1 ≤ |z.2 k| → η z = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {p : ℝ≥0∞}, 1 ≤ p → ∀ (Ω : Set (ℝ × (Fin (n + 1) → ℝ))) {lam : ℝ},
      1 ≤ lam → ∀ {v vt : ℝ × (Fin (n + 1) → ℝ) → ℂ}
        {vx : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
        {vxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ},
      wNormLam p Ω lam (fun z => v z * extExpMul ψ m η k z)
          (fun z => vt z * extExpMul ψ m η k z + v z * dT (extExpMul ψ m η k) z)
          (fun i z => vx i z * extExpMul ψ m η k z + v z * dX (extExpMul ψ m η k) i z)
          (fun i j z => vxx i j z * extExpMul ψ m η k z +
            vx i z * dX (extExpMul ψ m η k) j z +
            (vx j z * dX (extExpMul ψ m η k) i z +
              v z * sliceDeriv (dX (extExpMul ψ m η k) i) j z)) ≤
        ENNReal.ofReal (((n + 1 + 1) ^ 2 + 1) * B) * wNormLam p Ω lam v vt vx vxx ∧
      ∀ {KA : ℝ}, 0 ≤ KA → ∀ (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ),
        (∀ i j, |A i j| ≤ KA) →
      eLpNorm (fun z => (vt z * extExpMul ψ m η k z + v z * dT (extExpMul ψ m η k) z) +
          ∑ i, ∑ j, (A i j : ℂ) * (vxx i j z * extExpMul ψ m η k z +
            vx i z * dX (extExpMul ψ m η k) j z +
            (vx j z * dX (extExpMul ψ m η k) i z +
              v z * sliceDeriv (dX (extExpMul ψ m η k) i) j z)) -
          (lam : ℂ) * (v z * extExpMul ψ m η k z)) p (volume.restrict Ω) ≤
        ENNReal.ofReal B * eLpNorm (fun z => vt z + ∑ i, ∑ j, (A i j : ℂ) * vxx i j z -
          (lam : ℂ) * v z) p (volume.restrict Ω) +
          ENNReal.ofReal ((B + (n + 1 : ℕ) * (n + 1 : ℕ) * KA * B + 2 * (n + 1 : ℕ) * KA * B) *
            (Real.sqrt lam)⁻¹) * wNormLam p Ω lam v vt vx vxx := by
  obtain ⟨B, hB, hm0, hmT, hmX, hmXX, b0, bT, bX, bXX⟩ :=
    exists_bounds_extExpMul hm hθ hH hL hψ hψc hψ1 hη hηR k hηk
  refine ⟨B, hB, fun {p} hp Ω lam hlam v vt vx vxx => ⟨?_, fun {KA} hKA A hA => ?_⟩⟩
  · have h := wNormLam_mul_le_const hp (Ω := Ω) hlam hB (u := v) (ut := vt) (ux := vx)
      (uxx := vxx) hm0 hmT hmX hmXX b0 bT bX bXX
    push_cast at h ⊢
    simp only [add_assoc] at h ⊢
    exact h
  · have h := eLpNorm_frozenOp_mul_le hp (Ω := Ω) hlam hKA hB hB A hA (v := v) (vt := vt)
      (vx := vx) (vxx := vxx) hm0 hmT hmX hmXX b0 bT bX bXX
    push_cast at h ⊢
    simp only [add_assoc] at h ⊢
    exact h

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## Uniform bounds for the exponential gauge

Boundary piece of the bounded-domain assembly, Robin step. For the gauge multiplier
`f = η e^{x_k E_ψ m}` (`extExpMul ψ m η k`) the bounds of `f`, `∂_t f`, `D_i f` and the
Lipschitz constant of `D_i f` in `x` are linear in the `C¹` bounds of `η` and the Lipschitz
constants of `η`, `D_i η`, with one constant `C` depending only on `θ, K, L, H, ψ, k` — not on
the boundary coefficient `m ∈ M_θ(K, L, H)` nor on the cut-off `η`
(`exists_extExpMul_bounds_unif`, `exists_bounds_extExpMul_unif`). In particular the bound is the
same for all translates of a fixed cut-off and for all boundary coefficients of the class.

The constants of `extProd_split_bound_lip` and `extMulCoef_bound_lip` are made uniform in `m`
(`extProd_split_bound_lip_unif`, `extMulCoef_bound_lip_unif`; same proofs).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Function ContinuousLinearMap Metric
  ReactionDiffusionLib.Krylov ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
open scoped ENNReal NNReal

variable {n : ℕ} {θ K L H : ℝ}

/-- `F ∘ split` is bounded and Lipschitz in `x` on the slab, uniformly in `m ∈ M_θ(K, L, H)`. -/
theorem extProd_split_bound_lip_unif (hθ : 1 / 2 ≤ θ) (hK : 0 ≤ K) (hH : 0 ≤ H) (hL : 0 ≤ L)
    {ψ : ℝ × (Fin n → ℝ) → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (k : Fin (n + 1)) :
    ∃ B A : ℝ, 0 ≤ B ∧ 0 ≤ A ∧ ∀ {m : ℝ × (Fin n → ℝ) → ℝ}, IsBoundaryCoeff θ K L H m →
      (∀ t (x : Fin (n + 1) → ℝ), |x k| ≤ 1 → |extProd ψ m (splitMap k (t, x))| ≤ B) ∧
      ∀ t (x x' : Fin (n + 1) → ℝ), |x k| ≤ 1 → |x' k| ≤ 1 →
        |extProd ψ m (splitMap k (t, x)) - extProd ψ m (splitMap k (t, x'))| ≤
          A * dist x x' := by
  set KΨ := K * ∫ q : ℝ × (Fin n → ℝ), |ψ q|
  have hKΨ : 0 ≤ KΨ := mul_nonneg hK (integral_nonneg fun _ => abs_nonneg _)
  set CR := scaleLipConst ψ θ L H
  have hCR := scaleLipConst_nonneg ψ (θ := θ) hH hL
  set CY := L * ∫ q : ℝ × (Fin n → ℝ), |ψ q|
  have hCY := yLipConst_nonneg ψ hL
  refine ⟨KΨ, KΨ + CR + CY, hKΨ, by positivity, fun {m} hm => ⟨fun t x hx => ?_,
    fun t x x' hx hx' => ?_⟩⟩
  · rw [splitMap_apply, extProd, abs_mul]
    dsimp only
    exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans
      (abs_scaleMollify_le hm hψ.continuous hψc _ _ _) |>.trans' (le_refl _)
  · rw [splitMap_apply, splitMap_apply, extProd, extProd]
    dsimp only
    obtain ⟨h1, h2⟩ := abs_sub_split_le k x x'
    have hE := abs_scaleMollify_le hm hψ.continuous hψc t |x k| (fun j => x (k.succAbove j))
    have hlip := abs_scaleMollify_sub_le_lip hm hθ hH hψ hψc (abs_nonneg (x k)) hx
      (abs_nonneg (x' k)) hx' t (fun j => x (k.succAbove j)) (fun j => x' (k.succAbove j))
    have habs : abs (|x k| - |x' k|) ≤ |x k - x' k| := abs_abs_sub_abs_le_abs_sub _ _
    have hd := dist_nonneg (x := x) (y := x')
    set e := scaleMollify ψ m t |x k| fun j => x (k.succAbove j)
    set e' := scaleMollify ψ m t |x' k| fun j => x' (k.succAbove j)
    have heq : x k * e - x' k * e' = (x k - x' k) * e + x' k * (e - e') := by ring
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have t1 : |x k - x' k| * |e| ≤ dist x x' * KΨ := mul_le_mul h1 hE (abs_nonneg _) hd
    have t2 : |x' k| * |e - e'| ≤ 1 * (CR * dist x x' + CY * dist x x') := by
      refine mul_le_mul hx' (hlip.trans ?_) (abs_nonneg _) zero_le_one
      exact add_le_add (mul_le_mul_of_nonneg_left (habs.trans h1) hCR)
        (mul_le_mul_of_nonneg_left h2 hCY)
    nlinarith

/-- The coefficient of `D_i (F ∘ split)` is bounded and Lipschitz in `x` on the slab, uniformly
in `m ∈ M_θ(K, L, H)`. -/
theorem extMulCoef_bound_lip_unif (hθ : 1 / 2 ≤ θ) (hK : 0 ≤ K) (hH : 0 ≤ H) (hL : 0 ≤ L)
    {ψ : ℝ × (Fin n → ℝ) → ℝ} (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ)
    (k i : Fin (n + 1)) :
    ∃ B A : ℝ, 0 ≤ B ∧ 0 ≤ A ∧ ∀ {m : ℝ × (Fin n → ℝ) → ℝ}, IsBoundaryCoeff θ K L H m →
      (∀ t (x : Fin (n + 1) → ℝ), |x k| ≤ 1 → |extMulCoef ψ m k i (t, x)| ≤ B) ∧
      ∀ t (x x' : Fin (n + 1) → ℝ), |x k| ≤ 1 → |x' k| ≤ 1 →
        |extMulCoef ψ m k i (t, x) - extMulCoef ψ m k i (t, x')| ≤ A * dist x x' := by
  have hθ0 : 0 < θ := by linarith
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  set e : ℝ := (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) k
  have he : |e| ≤ 1 := by
    simp only [e, Pi.single_apply]
    split_ifs <;> simp
  set e' : Fin n → ℝ := fun j => (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) (k.succAbove j)
  set χ := scaleKernel ψ
  have hχc := hasCompactSupport_scaleKernel hψ1 hψc
  set B1 := K * (∫ q : ℝ × (Fin n → ℝ), |ψ q|) + K * ∫ q : ℝ × (Fin n → ℝ), |χ q|
  set B2 := K * ∫ q : ℝ × (Fin n → ℝ), |spaceKernel ψ e' q|
  have hB1 : 0 ≤ B1 := add_nonneg (mul_nonneg hK (integral_nonneg fun _ => abs_nonneg _))
    (mul_nonneg hK (integral_nonneg fun _ => abs_nonneg _))
  have hB2 : 0 ≤ B2 := mul_nonneg hK (integral_nonneg fun _ => abs_nonneg _)
  set Ar := scaleLipConst ψ θ L H + scaleLipConst χ θ L H
  set Br := L * (∫ q : ℝ × (Fin n → ℝ), |ψ q|) + L * ∫ q : ℝ × (Fin n → ℝ), |χ q|
  set Ay := scaleLipConst (spaceKernel ψ e') θ L H
  set By := L * ∫ q : ℝ × (Fin n → ℝ), |spaceKernel ψ e' q|
  have hAr : 0 ≤ Ar := add_nonneg (scaleLipConst_nonneg _ hH hL) (scaleLipConst_nonneg _ hH hL)
  have hBr : 0 ≤ Br := add_nonneg (yLipConst_nonneg _ hL) (yLipConst_nonneg _ hL)
  have hAy : 0 ≤ Ay := scaleLipConst_nonneg _ hH hL
  have hBy : 0 ≤ By := yLipConst_nonneg _ hL
  have hsgn : ∀ r : ℝ, |r * |r|⁻¹| ≤ 1 := by
    intro r
    rcases eq_or_ne r 0 with h | h
    · simp [h]
    · rw [abs_mul, abs_inv, abs_abs, mul_inv_cancel₀ (abs_ne_zero.2 h)]
  refine ⟨B1 + B2, (Ar + Br) + (Ay + By), add_nonneg hB1 hB2, by positivity,
    fun {m} hm => ⟨fun t x hx => ?_, fun t x x' hx hx' => ?_⟩⟩
  · have hcy : ∀ v : ℝ × ℝ × (Fin n → ℝ), extProdCy ψ m v e' =
        v.2.1 * |v.2.1|⁻¹ * scaleMollify (spaceKernel ψ e') m v.1 |v.2.1| v.2.2 := by
      intro v
      simp only [extProdCy, smul_apply, smul_eq_mul]
      rw [scaleMollifySpaceDeriv_apply hm hθ0 hψ1 hψc]
      ring
    rw [extMulCoef, splitMap_apply]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) he).trans ?_
      simp only [extProdCr]
      exact (abs_add_le _ _).trans (add_le_add
        (abs_scaleMollify_le hm hψ.continuous hψc _ _ _)
        (abs_scaleMollify_le hm (continuous_scaleKernel hψ1) hχc _ _ _))
    · rw [hcy, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hsgn _)).trans
        (abs_scaleMollify_le hm ((hψ1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
          (hasCompactSupport_spaceKernel hψc e') _ _ _)
  · rw [extMulCoef, extMulCoef, splitMap_apply, splitMap_apply]
    dsimp only
    obtain ⟨h1, h2⟩ := abs_sub_split_le k x x'
    have hd := dist_nonneg (x := x) (y := x')
    have hr := abs_extProdCr_sub_le hm hθ hH hL hψ hψc t hx hx' (fun j => x (k.succAbove j))
      (fun j => x' (k.succAbove j))
    have hy := abs_extProdCy_apply_sub_le hm hθ hH hL hψ hψc t e' hx hx'
      (fun j => x (k.succAbove j)) (fun j => x' (k.succAbove j))
    set cr := extProdCr ψ m (t, x k, fun j => x (k.succAbove j))
    set cr' := extProdCr ψ m (t, x' k, fun j => x' (k.succAbove j))
    set cy := extProdCy ψ m (t, x k, fun j => x (k.succAbove j)) e'
    set cy' := extProdCy ψ m (t, x' k, fun j => x' (k.succAbove j)) e'
    have heq : cr * e + cy - (cr' * e + cy') = (cr - cr') * e + (cy - cy') := by ring
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have t1 : |cr - cr'| * |e| ≤ (Ar + Br) * dist x x' := by
      refine (mul_le_of_le_one_right (abs_nonneg _) he).trans (hr.trans ?_)
      nlinarith [mul_le_mul_of_nonneg_left h1 hAr, mul_le_mul_of_nonneg_left h2 hBr]
    have t2 : |cy - cy'| ≤ (Ay + By) * dist x x' := by
      refine hy.trans ?_
      nlinarith [mul_le_mul_of_nonneg_left h1 hAy, mul_le_mul_of_nonneg_left h2 hBy]
    nlinarith

/-- Leibniz rule for `∂_t` of the gauge `η e^{F ∘ split}`. -/
theorem dT_extExpMul {m ψ : ℝ × (Fin n → ℝ) → ℝ} (hm : IsBoundaryCoeff θ K L H m)
    (hθ : 0 < θ) (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (hψ1 : ∫ q, ψ q = 1)
    {η : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hη : Differentiable ℝ η) (k : Fin (n + 1))
    (z : ℝ × (Fin (n + 1) → ℝ)) :
    dT (extExpMul ψ m η k) z =
      dT η z * Real.exp (extProd ψ m (splitMap k z)) +
        η z * (Real.exp (extProd ψ m (splitMap k z)) * extProdCt ψ m (splitMap k z)) := by
  have hF := (hasFDerivAt_extProd hm hθ hψ hψc hψ1 (splitMap k z)).comp z
    (splitMap k).hasFDerivAt
  have hE := (Real.hasDerivAt_exp _).comp_hasFDerivAt z hF
  have hprod := (hη z).hasFDerivAt.mul hE
  rw [dT, show extExpMul ψ m η k = η * (Real.exp ∘ (extProd ψ m ∘ splitMap k)) from rfl,
    hprod.fderiv]
  have h0 : (fun _ : Fin n => (0 : ℝ)) = 0 := rfl
  simp [extProdDeriv, splitMap_apply, dT, dirT, h0]
  ring

theorem dT_eq_zero_of_open {d : ℕ} {g : ℝ × (Fin d → ℝ) → ℝ} {U : Set (ℝ × (Fin d → ℝ))}
    (hU : IsOpen U) (hg : ∀ z ∈ U, g z = 0) {z : ℝ × (Fin d → ℝ)} (hz : z ∈ U) :
    dT g z = 0 := by
  have : g =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [hU.mem_nhds hz] with y hy using hg y hy
  rw [dT, this.fderiv_eq]
  simp

/-- **Uniform bounds for the exponential gauge.** One constant `C` (depending on
`θ, K, L, H, ψ, k` only) such that for every `m ∈ M_θ(K, L, H)` and every `C¹` cut-off `η`
vanishing on `{|x_k| > 1}` (on `{|x_k| ≥ 1}` for the Lipschitz bound) with `|η| ≤ B₀`,
`|∂_t η| ≤ B_T`, `|D_i η| ≤ B₁`, `η` and `D_i η` `L₀`-, `L₁`-Lipschitz in `x`, the gauge
`f = η e^{x_k E_ψ m}` satisfies `|f| ≤ C B₀`,
`|∂_t f| ≤ C (B_T + B₀)`, `|D_i f| ≤ C (B₁ + B₀)` and `D_i f` is
`C (L₁ + B₁ + L₀ + B₀)`-Lipschitz in `x`. -/
theorem exists_extExpMul_bounds_unif (hθ : 1 / 2 < θ) (hK : 0 ≤ K) (hH : 0 ≤ H) (hL : 0 ≤ L)
    {ψ : ℝ × (Fin n → ℝ) → ℝ} (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ)
    (hψ1 : ∫ q, ψ q = 1) (k : Fin (n + 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {m : ℝ × (Fin n → ℝ) → ℝ}, IsBoundaryCoeff θ K L H m →
      ∀ {η : ℝ × (Fin (n + 1) → ℝ) → ℝ}, ContDiff ℝ 1 η → (∀ z, 1 < |z.2 k| → η z = 0) →
      ∀ {B₀ B_T B₁ L₀ L₁ : ℝ}, 0 ≤ L₀ → 0 ≤ L₁ → (∀ z, |η z| ≤ B₀) →
      (∀ z, |dT η z| ≤ B_T) → (∀ i z, |dX η i z| ≤ B₁) →
      (∀ z, |extExpMul ψ m η k z| ≤ C * B₀) ∧
      (∀ z, |dT (extExpMul ψ m η k) z| ≤ C * (B_T + B₀)) ∧
      (∀ i z, |dX (extExpMul ψ m η k) i z| ≤ C * (B₁ + B₀)) ∧
      ((∀ z, 1 ≤ |z.2 k| → η z = 0) →
      (∀ t (x y : Fin (n + 1) → ℝ), |η (t, x) - η (t, y)| ≤ L₀ * dist x y) →
      (∀ i t (x y : Fin (n + 1) → ℝ), |dX η i (t, x) - dX η i (t, y)| ≤ L₁ * dist x y) →
      ∀ i t (x y : Fin (n + 1) → ℝ),
        |dX (extExpMul ψ m η k) i (t, x) - dX (extExpMul ψ m η k) i (t, y)| ≤
          C * (L₁ + B₁ + L₀ + B₀) * dist x y) := by
  have hθ' : 1 / 2 ≤ θ := hθ.le
  have hθ0 : 0 < θ := by linarith
  have hψ1' : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  obtain ⟨BF, AF, hBF, hAF, hFu⟩ := extProd_split_bound_lip_unif hθ' hK hH hL hψ1' hψc k
  choose BC AC hBC hAC hCu using fun i => extMulCoef_bound_lip_unif hθ' hK hH hL hψ hψc k i
  set Mt := H * ∫ q : ℝ × (Fin n → ℝ), |q.1| ^ θ * |timeKernel ψ q|
  have hMt : 0 ≤ Mt := mul_nonneg hH (integral_nonneg fun q =>
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _))
  set eF : ℝ := Real.exp BF
  have heF : 0 ≤ eF := (Real.exp_pos _).le
  set S := ∑ i, BC i
  set SA := ∑ i, AC i
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => hBC i
  have hSA : 0 ≤ SA := Finset.sum_nonneg fun i _ => hAC i
  have hBCS : ∀ i, BC i ≤ S := fun i =>
    Finset.single_le_sum (fun i _ => hBC i) (Finset.mem_univ i)
  have hACS : ∀ i, AC i ≤ SA := fun i =>
    Finset.single_le_sum (fun i _ => hAC i) (Finset.mem_univ i)
  set C := eF * (1 + Mt + S + AF + AF * S + SA)
  have hC1 : eF ≤ C := le_mul_of_one_le_right heF (by nlinarith)
  have hC2 : eF * Mt ≤ C := mul_le_mul_of_nonneg_left (by nlinarith) heF
  have hC3 : ∀ i, eF * BC i ≤ C := fun i =>
    mul_le_mul_of_nonneg_left (by nlinarith [hBCS i]) heF
  have hC4 : eF * AF ≤ C := mul_le_mul_of_nonneg_left (by nlinarith) heF
  have hC5 : ∀ i, eF * AF * BC i + eF * AC i ≤ C := fun i => by
    have h1 : AF * BC i ≤ AF * S := mul_le_mul_of_nonneg_left (hBCS i) hAF
    have h2 := hACS i
    have : AF * BC i + AC i ≤ 1 + Mt + S + AF + AF * S + SA := by nlinarith
    calc eF * AF * BC i + eF * AC i = eF * (AF * BC i + AC i) := by ring
      _ ≤ C := mul_le_mul_of_nonneg_left this heF
  refine ⟨C, heF.trans hC1, fun {m} hm {η} hη hηk {B₀ B_T B₁ L₀ L₁} hL₀ hL₁ hηB hηT hηX =>
    ?_⟩
  obtain ⟨hFB, hFL⟩ := hFu hm
  have hCB : ∀ i t (x : Fin (n + 1) → ℝ), |x k| ≤ 1 → |extMulCoef ψ m k i (t, x)| ≤ BC i :=
    fun i => ((hCu i) hm).1
  have hCL := fun i => ((hCu i) hm).2
  have hηd : Differentiable ℝ η := hη.differentiable one_ne_zero
  have hB₀ : 0 ≤ B₀ := (abs_nonneg _).trans (hηB 0)
  have hBT : 0 ≤ B_T := (abs_nonneg _).trans (hηT 0)
  have hB₁ : 0 ≤ B₁ := (abs_nonneg _).trans (hηX 0 0)
  set slab : Set (Fin (n + 1) → ℝ) := {x | |x k| ≤ 1}
  have hopen : IsOpen {z : ℝ × (Fin (n + 1) → ℝ) | 1 < |z.2 k|} :=
    isOpen_lt continuous_const (continuous_abs.comp ((continuous_apply k).comp continuous_snd))
  have hη0 : ∀ z : ℝ × (Fin (n + 1) → ℝ), 1 < |z.2 k| → η z = 0 := hηk
  have hDηk : ∀ i (z : ℝ × (Fin (n + 1) → ℝ)), 1 < |z.2 k| → dX η i z = 0 := fun i z hz =>
    dX_eq_zero_of_open hopen (fun y hy => hη0 y hy) i hz
  have hTηk : ∀ z : ℝ × (Fin (n + 1) → ℝ), 1 < |z.2 k| → dT η z = 0 := fun z hz =>
    dT_eq_zero_of_open hopen (fun y hy => hη0 y hy) hz
  have hEz : ∀ z : ℝ × (Fin (n + 1) → ℝ), |z.2 k| ≤ 1 →
      |Real.exp (extProd ψ m (splitMap k z))| ≤ eF := by
    intro z hz
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 ((le_abs_self _).trans (hFB z.1 z.2 hz))
  have hE0 : ∀ z : ℝ × (Fin (n + 1) → ℝ), 0 ≤ |Real.exp (extProd ψ m (splitMap k z))| :=
    fun z => abs_nonneg _
  refine ⟨fun z => ?_, fun z => ?_, fun i z => ?_, fun hηk' hηL hDL i t x y => ?_⟩
  · rcases le_or_gt |z.2 k| 1 with hz | hz
    · rw [extExpMul, abs_mul]
      calc |η z| * |Real.exp (extProd ψ m (splitMap k z))| ≤ B₀ * eF :=
            mul_le_mul (hηB z) (hEz z hz) (hE0 z) hB₀
        _ ≤ C * B₀ := by nlinarith
    · rw [extExpMul, hη0 z hz]; simp only [zero_mul, abs_zero]; positivity
  · rw [dT_extExpMul hm hθ0 hψ1' hψc hψ1 hηd]
    rcases le_or_gt |z.2 k| 1 with hz | hz
    · have hct := abs_extProdCt_le hm hθ' hH hψ1' hψc (w := splitMap k z) (by
        rw [splitMap_apply]; exact hz)
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul]
      have e1 := mul_le_mul (hηT z) (hEz z hz) (hE0 z) hBT
      have e2 := mul_le_mul (hEz z hz) hct (abs_nonneg _) heF
      have e3 := mul_le_mul (hηB z) e2 (by positivity) hB₀
      nlinarith
    · rw [hη0 z hz, hTηk z hz]; simp only [zero_mul, add_zero, abs_zero]; positivity
  · rw [dX_extExpMul hm hθ0 hψ1' hψc hψ1 hηd]
    rcases le_or_gt |z.2 k| 1 with hz | hz
    · have hc := hCB i z.1 z.2 hz
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul]
      have e1 := mul_le_mul (hηX i z) (hEz z hz) (hE0 z) hB₁
      have e2 := mul_le_mul (hEz z hz) hc (abs_nonneg _) heF
      have e3 := mul_le_mul (hηB z) e2 (by positivity) hB₀
      have := hC3 i
      nlinarith
    · rw [hη0 z hz, hDηk i z hz]; simp only [zero_mul, add_zero, abs_zero]; positivity
  · have hEB : ∀ t, ∀ x ∈ slab, |Real.exp (extProd ψ m (splitMap k (t, x)))| ≤ eF :=
      fun t x hx => hEz (t, x) hx
    have hEL : ∀ t, ∀ x ∈ slab, ∀ y ∈ slab, |Real.exp (extProd ψ m (splitMap k (t, x))) -
        Real.exp (extProd ψ m (splitMap k (t, y)))| ≤ (eF * AF) * dist x y := by
      intro t x hx y hy
      refine (abs_exp_sub_exp_le ((le_abs_self _).trans (hFB t x hx))
        ((le_abs_self _).trans (hFB t y hy))).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hFL t x y hx hy) heF
    rw [dX_extExpMul hm hθ0 hψ1' hψc hψ1 hηd, dX_extExpMul hm hθ0 hψ1' hψc hψ1 hηd]
    have hprodEC := lip_mul_on (S := slab)
      (a := fun x => Real.exp (extProd ψ m (splitMap k (t, x))))
      (b := fun x => extMulCoef ψ m k i (t, x)) heF (hBC i) (hEB t) (hEL t)
      (fun x hx => hCB i t x hx) (fun x hx x' hx' => (hCL i) t x x' hx hx')
    have e1 := lip_mul_of_vanish (S := slab) (a := fun x => dX η i (t, x))
      (b := fun x => Real.exp (extProd ψ m (splitMap k (t, x)))) hB₁ heF hL₁
      (mul_nonneg heF hAF) (fun x hx => hDηk i (t, x) (by simpa [slab] using hx))
      (fun x => hηX i (t, x)) (fun x x' => hDL i t x x') (hEB t) (hEL t) x y
    have e2 := lip_mul_of_vanish (S := slab) (a := fun x => η (t, x))
      (b := fun x => Real.exp (extProd ψ m (splitMap k (t, x))) * extMulCoef ψ m k i (t, x))
      hB₀ (mul_nonneg heF (hBC i)) hL₀
      (add_nonneg (mul_nonneg (mul_nonneg heF hAF) (hBC i)) (mul_nonneg heF (hAC i)))
      (fun x hx => hηk' (t, x) (by simp only [slab, mem_ofPred_eq, not_le] at hx; exact hx.le))
      (fun x => hηB (t, x)) (fun x x' => hηL t x x') hprodEC.1 hprodEC.2 x y
    have hd := dist_nonneg (x := x) (y := y)
    have hci : (L₁ * eF + B₁ * (eF * AF)) + (L₀ * (eF * BC i) +
        B₀ * (eF * AF * BC i + eF * AC i)) ≤ C * (L₁ + B₁ + L₀ + B₀) := by
      have k1 := mul_le_mul_of_nonneg_left hC1 hL₁
      have k2 := mul_le_mul_of_nonneg_left hC4 hB₁
      have k3 := mul_le_mul_of_nonneg_left (hC3 i) hL₀
      have k4 := mul_le_mul_of_nonneg_left (hC5 i) hB₀
      nlinarith
    calc |dX η i (t, x) * Real.exp (extProd ψ m (splitMap k (t, x))) +
          η (t, x) * (Real.exp (extProd ψ m (splitMap k (t, x))) * extMulCoef ψ m k i (t, x)) -
          (dX η i (t, y) * Real.exp (extProd ψ m (splitMap k (t, y))) +
            η (t, y) * (Real.exp (extProd ψ m (splitMap k (t, y))) *
              extMulCoef ψ m k i (t, y)))|
        ≤ |dX η i (t, x) * Real.exp (extProd ψ m (splitMap k (t, x))) -
            dX η i (t, y) * Real.exp (extProd ψ m (splitMap k (t, y)))| +
          |η (t, x) * (Real.exp (extProd ψ m (splitMap k (t, x))) * extMulCoef ψ m k i (t, x)) -
            η (t, y) * (Real.exp (extProd ψ m (splitMap k (t, y))) *
              extMulCoef ψ m k i (t, y))| := by
          rw [add_sub_add_comm]; exact abs_add_le _ _
      _ ≤ ((L₁ * eF + B₁ * (eF * AF)) + (L₀ * (eF * BC i) +
            B₀ * (eF * AF * BC i + eF * AC i))) * dist x y := by nlinarith
      _ ≤ C * (L₁ + B₁ + L₀ + B₀) * dist x y := mul_le_mul_of_nonneg_right hci hd

/-- **One uniform bound for the gauge and its derivatives**, in the form of
`exists_bounds_extExpMul`: `|f|, |∂_t f|, |D_i f|, |D_j D_i f| ≤ C (B₀ + B_T + B₁ + L₀ + L₁)`
(all measurable), with `C` independent of `m ∈ M_θ(K, L, H)` and of the cut-off `η`. -/
theorem exists_bounds_extExpMul_unif (hθ : 1 / 2 < θ) (hK : 0 ≤ K) (hH : 0 ≤ H) (hL : 0 ≤ L)
    {ψ : ℝ × (Fin n → ℝ) → ℝ} (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ)
    (hψ1 : ∫ q, ψ q = 1) (k : Fin (n + 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {m : ℝ × (Fin n → ℝ) → ℝ}, IsBoundaryCoeff θ K L H m →
      ∀ {η : ℝ × (Fin (n + 1) → ℝ) → ℝ}, ContDiff ℝ 1 η → (∀ z, 1 ≤ |z.2 k| → η z = 0) →
      ∀ {B₀ B_T B₁ L₀ L₁ : ℝ}, 0 ≤ L₀ → 0 ≤ L₁ → (∀ z, |η z| ≤ B₀) →
      (∀ z, |dT η z| ≤ B_T) → (∀ i z, |dX η i z| ≤ B₁) →
      (∀ t (x y : Fin (n + 1) → ℝ), |η (t, x) - η (t, y)| ≤ L₀ * dist x y) →
      (∀ i t (x y : Fin (n + 1) → ℝ), |dX η i (t, x) - dX η i (t, y)| ≤ L₁ * dist x y) →
      0 ≤ C * (B₀ + B_T + B₁ + L₀ + L₁) ∧
      Measurable (extExpMul ψ m η k) ∧ Measurable (dT (extExpMul ψ m η k)) ∧
      (∀ i, Measurable (dX (extExpMul ψ m η k) i)) ∧
      (∀ i j, Measurable (sliceDeriv (dX (extExpMul ψ m η k) i) j)) ∧
      (∀ z, |extExpMul ψ m η k z| ≤ C * (B₀ + B_T + B₁ + L₀ + L₁)) ∧
      (∀ z, |dT (extExpMul ψ m η k) z| ≤ C * (B₀ + B_T + B₁ + L₀ + L₁)) ∧
      (∀ i z, |dX (extExpMul ψ m η k) i z| ≤ C * (B₀ + B_T + B₁ + L₀ + L₁)) ∧
      ∀ i j z, |sliceDeriv (dX (extExpMul ψ m η k) i) j z| ≤
        C * (B₀ + B_T + B₁ + L₀ + L₁) := by
  obtain ⟨C, hC, hCu⟩ := exists_extExpMul_bounds_unif hθ hK hH hL hψ hψc hψ1 k
  refine ⟨C, hC, fun {m} hm {η} hη hηk {B₀ B_T B₁ L₀ L₁} hL₀ hL₁ hηB hηT hηX hηL hDL => ?_⟩
  obtain ⟨b0, bT, bX, bL⟩ := hCu hm hη (fun z hz => hηk z hz.le) hL₀ hL₁ hηB hηT hηX
  replace bL := bL hηk hηL hDL
  have hB₀ : 0 ≤ B₀ := (abs_nonneg _).trans (hηB 0)
  have hBT : 0 ≤ B_T := (abs_nonneg _).trans (hηT 0)
  have hB₁ : 0 ≤ B₁ := (abs_nonneg _).trans (hηX 0 0)
  have hψ1' : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have hf : ContDiff ℝ 1 (extExpMul ψ m η k) :=
    hη.mul (Real.contDiff_exp.comp
      ((contDiff_extProd hm hθ hH hL hψ1' hψc hψ1).comp (splitMap k).contDiff))
  have hDf : Continuous (fderiv ℝ (extExpMul ψ m η k)) := hf.continuous_fderiv one_ne_zero
  have hX : ∀ i, Continuous (dX (extExpMul ψ m η k) i) := fun i =>
    hDf.clm_apply continuous_const
  have mono : ∀ {a : ℝ}, 0 ≤ a → a ≤ B₀ + B_T + B₁ + L₀ + L₁ →
      C * a ≤ C * (B₀ + B_T + B₁ + L₀ + L₁) := fun _ h => mul_le_mul_of_nonneg_left h hC
  refine ⟨by positivity, hf.continuous.measurable, (hDf.clm_apply continuous_const).measurable,
    fun i => (hX i).measurable, fun i j => ?_, fun z => (b0 z).trans (mono hB₀ (by linarith)),
    fun z => (bT z).trans (mono (by positivity) (by linarith)),
    fun i z => (bX i z).trans (mono (by positivity) (by linarith)), fun i j z => ?_⟩
  · exact measurable_fderiv_apply_const_with_param ℝ
      (f := fun t x => dX (extExpMul ψ m η k) i (t, x)) (hX i) (Pi.single j 1)
  · have hlip : ∀ t (x y : Fin (n + 1) → ℝ), |dX (extExpMul ψ m η k) i (t, x) -
        dX (extExpMul ψ m η k) i (t, y)| ≤ C * (L₁ + B₁ + L₀ + B₀) * ‖x - y‖ :=
      fun t x y => by rw [← dist_eq_norm]; exact bL i t x y
    refine (abs_sliceDeriv_le (by positivity) hlip j z).trans ?_
    exact mono (by positivity) (by linarith)

end ReactionDiffusionLib.ParabolicOblique.Assembly

end
