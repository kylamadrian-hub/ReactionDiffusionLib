/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.FunctionSpaces
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Regulariser.BackBoundary
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Regulariser.BackOperator
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Regulariser.ChartCover

/-!
# The back-transport of a boundary chart

The error identity of the back-transport, the flat datum and the back-transport data of one
boundary box, and the regulariser from per-box data.

Sections, in dependency order (each keeps its own docstring, `open`s and
`variable`s):

* The error identity of the back-transport
* The flat datum of a boundary box
* The back-transport of one boundary chart (`hback`)
* The regulariser from per-box back-transport data
* The back-transport data of one boundary box

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008.
-/

/-!
## The error identity of the back-transport

Operator half of `hback` (`locChartBody_of_backTransport`). A flat piece `U` on
`N = neumannCyl k T` is transported to `u = zext W ((w ∘ Φ) φ)`, `w = (U g) ∘ Φ′`, on
`Q = parabolicCyl Ω T`; the forward map is `F z = Φ′(Φ z)`, the back map `B` (with `B (F z) = z`
on `Q ∩ (ℝ × W)`), the flat box set `E` with `1_E = latInd ∘ B` on `N`, the support `S ⊇ E` of
the flat piece. With the flat datum `h′ = 1_E (1_Q h) ∘ B / g` (`backDatum`) and the
commutator remainder `R_c = 1_{ℝ×W} 1_{Φ⁻¹N} R ∘ F`, `R = L_F(U g) − g L_F U` (`gaugeComm`,
`backRc`):

* `back_identity_of_mem` / `back_identity_ae`: a.e. on `Q`,
  `L u − latInd · h = 1_N (L_F U − 1_E h′)(F z) g(F z) + R_c`;
* `backRc_eq_zero_of_notMem`: `R_c = 0` on `Q` off `latEnl r q`;
* `memLp_backRc_le`: `R_c ∈ L_p(Q)` and `‖R_c‖ ≤ ofReal(C_t λ^{−1/2}) ‖U‖_{W}` (four-term norm).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (flattening the boundary; equations after a change of variables).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The gauge commutator `R = L(U g) − g L U` (Leibniz derivatives of `U g`). -/
noncomputable def gaugeComm (aF : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (bF : Fin d → ℝ × (Fin d → ℝ) → ℝ) (cF : ℝ × (Fin d → ℝ) → ℝ) (lam : ℝ)
    (U Ut : ℝ × (Fin d → ℝ) → ℂ) (Ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (Uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) (g gt : ℝ × (Fin d → ℝ) → ℝ)
    (gx : Fin d → ℝ × (Fin d → ℝ) → ℝ) (gxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (y : ℝ × (Fin d → ℝ)) : ℂ :=
  obliqueOpL aF bF cF lam (fun z => U z * g z) (fun z => Ut z * g z + U z * gt z)
      (fun i z => Ux i z * g z + U z * gx i z)
      (fun i j z => Uxx i j z * g z + Ux i z * gx j z + (Ux j z * gx i z + U z * gxx i j z)) y -
    (g y : ℂ) * obliqueOpL aF bF cF lam U Ut Ux Uxx y

/-- The flat datum `h′ = 1_E (1_Q h) ∘ B / g`. -/
noncomputable def backDatum (Q E : Set (ℝ × (Fin d → ℝ))) (B : ℝ × (Fin d → ℝ) → ℝ × (Fin d → ℝ))
    (h : ℝ × (Fin d → ℝ) → ℂ) (g : ℝ × (Fin d → ℝ) → ℝ) : ℝ × (Fin d → ℝ) → ℂ :=
  E.indicator fun y => Q.indicator h (B y) / (g y : ℂ)

/-- The commutator remainder `R_c = 1_{ℝ×W} 1_{Φ⁻¹N} R ∘ Φ′ ∘ Φ`. -/
noncomputable def backRc (W : Set (Fin d → ℝ)) (N : Set (ℝ × (Fin d → ℝ)))
    (Φ : (Fin d → ℝ) → Fin d → ℝ) (Φ' : ℝ → (Fin d → ℝ) → Fin d → ℝ)
    (R : ℝ × (Fin d → ℝ) → ℂ) : ℝ × (Fin d → ℝ) → ℂ :=
  (spCyl W).indicator ((spaceMap Φ ⁻¹' N).indicator fun z => R (timeMap Φ' (spaceMap Φ z)))

/-- The back-transported function `w = (U g) ∘ Φ′`. -/
noncomputable abbrev revW (U : ℝ × (Fin d → ℝ) → ℂ) (g : ℝ × (Fin d → ℝ) → ℝ)
    (Φ' : ℝ → (Fin d → ℝ) → Fin d → ℝ) : ℝ × (Fin d → ℝ) → ℂ :=
  fun z => U (timeMap Φ' z) * g (timeMap Φ' z)

/-- `∂_t w`. -/
noncomputable abbrev revWt (U Ut : ℝ × (Fin d → ℝ) → ℂ) (Ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (g gt : ℝ × (Fin d → ℝ) → ℝ) (gx : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (Φ' Φt' : ℝ → (Fin d → ℝ) → Fin d → ℝ) : ℝ × (Fin d → ℝ) → ℂ :=
  chainDTT (fun z => Ut z * g z + U z * gt z) (fun i z => Ux i z * g z + U z * gx i z) Φ' Φt'

/-- `D w`. -/
noncomputable abbrev revWx (U : ℝ × (Fin d → ℝ) → ℂ) (Ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (g : ℝ × (Fin d → ℝ) → ℝ) (gx : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (Φ' : ℝ → (Fin d → ℝ) → Fin d → ℝ)
    (DΦ' : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) :
    Fin d → ℝ × (Fin d → ℝ) → ℂ :=
  chainDXT (fun i z => Ux i z * g z + U z * gx i z) Φ' DΦ'

/-- `D² w`. -/
noncomputable abbrev revWxx (U : ℝ × (Fin d → ℝ) → ℂ) (Ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (Uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) (g : ℝ × (Fin d → ℝ) → ℝ)
    (gx : Fin d → ℝ × (Fin d → ℝ) → ℝ) (gxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (Φ' : ℝ → (Fin d → ℝ) → Fin d → ℝ)
    (DΦ' : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) :
    Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ :=
  chainDXXT (fun i z => Ux i z * g z + U z * gx i z)
    (fun i j z => Uxx i j z * g z + Ux i z * gx j z + (Ux j z * gx i z + U z * gxx i j z)) Φ' DΦ'

/-- `u = zext W ((w ∘ Φ) φ)` (the function of `isW12pSobolev_reverse_flat`). -/
noncomputable abbrev revU (W : Set (Fin d → ℝ)) (Φ : (Fin d → ℝ) → Fin d → ℝ)
    (φ : ℝ × (Fin d → ℝ) → ℝ) (w : ℝ × (Fin d → ℝ) → ℂ) : ℝ × (Fin d → ℝ) → ℂ :=
  zext W fun z => w (spaceMap Φ z) * φ z

/-- `∂_t u`. -/
noncomputable abbrev revUt (W : Set (Fin d → ℝ)) (Φ : (Fin d → ℝ) → Fin d → ℝ)
    (φ : ℝ × (Fin d → ℝ) → ℝ) (w wt : ℝ × (Fin d → ℝ) → ℂ) : ℝ × (Fin d → ℝ) → ℂ :=
  zext W fun z => chainDT wt Φ z * φ z + w (spaceMap Φ z) * dT φ z

/-- `D u`. -/
noncomputable abbrev revUx (W : Set (Fin d → ℝ)) (Φ : (Fin d → ℝ) → Fin d → ℝ)
    (DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (φ : ℝ × (Fin d → ℝ) → ℝ)
    (w : ℝ × (Fin d → ℝ) → ℂ) (wx : Fin d → ℝ × (Fin d → ℝ) → ℂ) :
    Fin d → ℝ × (Fin d → ℝ) → ℂ :=
  fun i => zext W fun z => chainDX wx Φ DΦ i z * φ z + w (spaceMap Φ z) * dX φ i z

/-- `D² u`. -/
noncomputable abbrev revUxx (W : Set (Fin d → ℝ)) (Φ : (Fin d → ℝ) → Fin d → ℝ)
    (DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (φ : ℝ × (Fin d → ℝ) → ℝ)
    (w : ℝ × (Fin d → ℝ) → ℂ) (wx : Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (wxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ :=
  fun i j => zext W fun z => chainDXX wx wxx Φ DΦ i j z * φ z +
    chainDX wx Φ DΦ i z * dX φ j z + (chainDX wx Φ DΦ j z * dX φ i z +
      w (spaceMap Φ z) * dXX φ i j z)

variable {Φ' Φt' : ℝ → (Fin d → ℝ) → Fin d → ℝ}
  {DΦ' : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {K L : ℝ≥0} {M H : ℝ}

theorem gaugeComm_eq_zero_of {aF : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {bF : Fin d → ℝ × (Fin d → ℝ) → ℝ} {cF : ℝ × (Fin d → ℝ) → ℝ} {lam : ℝ}
    {U Ut : ℝ × (Fin d → ℝ) → ℂ} {Ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {Uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} {g gt : ℝ × (Fin d → ℝ) → ℝ}
    {gx : Fin d → ℝ × (Fin d → ℝ) → ℝ} {gxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℝ}
    {y : ℝ × (Fin d → ℝ)} (h0 : U y = 0) (ht : Ut y = 0) (hx : ∀ i, Ux i y = 0)
    (hxx : ∀ i j, Uxx i j y = 0) :
    gaugeComm aF bF cF lam U Ut Ux Uxx g gt gx gxx y = 0 := by
  rw [gaugeComm, obliqueOpL_eq_zero_of _ _ _ _ h0 ht hx hxx,
    obliqueOpL_eq_zero_of _ _ _ _ (by simp [h0]) (by simp [h0, ht])
      (fun i => by simp [h0, hx]) (fun i j => by simp [h0, hx, hxx])]
  simp

/-- **The error identity at a point of `Q`.** -/
theorem back_identity_of_mem (hfam : IsC11Family Φ' DΦ' Φt' K L M H) {k : Fin d}
    (hsign : ∀ t x, 0 < Φ' t x k ↔ 0 < x k) (T : WithBot ℝ)
    {G : ℝ × (Fin d → ℝ) → ℝ × (Fin d → ℝ)} (hG : ∀ z, G (timeMap Φ' z) = z)
    (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (c : ℝ × (Fin d → ℝ) → ℝ) (lam : ℝ) {Ψ Φ : (Fin d → ℝ) → Fin d → ℝ}
    {DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {W : Set (Fin d → ℝ)}
    {φ : ℝ × (Fin d → ℝ) → ℝ} {U Ut : ℝ × (Fin d → ℝ) → ℂ}
    {Ux : Fin d → ℝ × (Fin d → ℝ) → ℂ} {Uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {g gt : ℝ × (Fin d → ℝ) → ℝ} {gx : Fin d → ℝ × (Fin d → ℝ) → ℝ}
    {gxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℝ} {Q E S : Set (ℝ × (Fin d → ℝ))}
    {B : ℝ × (Fin d → ℝ) → ℝ × (Fin d → ℝ)} {r : ℝ} {q : ℤ × (Fin d → ℤ)}
    (h : ℝ × (Fin d → ℝ) → ℂ)
    (hΨΦ : ∀ x ∈ W, Ψ (Φ x) = x)
    (hflat : ∀ z ∈ Q, z.2 ∈ W → spaceMap Φ z ∈ neumannCyl k T)
    (hBF : ∀ z ∈ Q, z.2 ∈ W → B (timeMap Φ' (spaceMap Φ z)) = z)
    (hE : ∀ y ∈ neumannCyl k T, E.indicator (1 : ℝ × (Fin d → ℝ) → ℝ) y = latInd r q (B y))
    (hES : E ⊆ S)
    (hcase : ∀ z ∈ Q, z.2 ∈ W → (φ =ᶠ[𝓝 z] fun _ => 1) ∨ timeMap Φ' (spaceMap Φ z) ∉ S)
    (hout : ∀ z ∈ Q, z.2 ∉ W → latInd r q z = 0 ∧ timeMap Φ' (spaceMap Φ z) ∉ S)
    (hg0 : ∀ y ∈ E, g y ≠ 0)
    (hUS : ∀ y ∉ S, U y = 0 ∧ Ut y = 0 ∧ (∀ i, Ux i y = 0) ∧ ∀ i j, Uxx i j y = 0)
    {z : ℝ × (Fin d → ℝ)} (hzQ : z ∈ Q) :
    obliqueOpL a b c lam (revU W Φ φ (revW U g Φ'))
        (revUt W Φ φ (revW U g Φ') (revWt U Ut Ux g gt gx Φ' Φt'))
        (revUx W Φ DΦ φ (revW U g Φ') (revWx U Ux g gx Φ' DΦ'))
        (revUxx W Φ DΦ φ (revW U g Φ') (revWx U Ux g gx Φ' DΦ')
          (revWxx U Ux Uxx g gx gxx Φ' DΦ')) z - (latInd r q z : ℂ) * h z =
      (neumannCyl k T).indicator (fun y =>
          obliqueOpL (pushA (spA a Ψ DΦ) DΦ' G) (pushB (spA a Ψ DΦ) (spB a b Ψ DΦ) Φt' DΦ' G)
              (fun y => c (spaceMap Ψ (G y))) lam U Ut Ux Uxx y -
            ((E.indicator (1 : ℝ × (Fin d → ℝ) → ℝ) y : ℝ) : ℂ) * backDatum Q E B h g y)
          (timeMap Φ' (spaceMap Φ z)) * (g (timeMap Φ' (spaceMap Φ z)) : ℂ) +
        backRc W (neumannCyl k T) Φ Φ'
          (gaugeComm (pushA (spA a Ψ DΦ) DΦ' G) (pushB (spA a Ψ DΦ) (spB a b Ψ DΦ) Φt' DΦ' G)
            (fun y => c (spaceMap Ψ (G y))) lam U Ut Ux Uxx g gt gx gxx) z := by
  set N := neumannCyl k T
  set Fz := timeMap Φ' (spaceMap Φ z) with hFz
  set LF := obliqueOpL (pushA (spA a Ψ DΦ) DΦ' G) (pushB (spA a Ψ DΦ) (spB a b Ψ DΦ) Φt' DΦ' G)
    (fun y => c (spaceMap Ψ (G y))) lam
  have hmemN : ∀ {z : ℝ × (Fin d → ℝ)}, spaceMap Φ z ∈ N → timeMap Φ' (spaceMap Φ z) ∈ N := by
    intro z hz
    have : spaceMap Φ z ∈ timeMap Φ' ⁻¹' N := by rwa [preimage_timeMap_neumannCyl hsign T]
    exact this
  by_cases hzW : z.2 ∈ W
  · have hspN : spaceMap Φ z ∈ N := hflat z hzQ hzW
    have hFN : Fz ∈ N := hmemN hspN
    have hcase' := (hcase z hzQ hzW).imp_right (hUS _)
    have key : obliqueOpL a b c lam (revU W Φ φ (revW U g Φ'))
        (revUt W Φ φ (revW U g Φ') (revWt U Ut Ux g gt gx Φ' Φt'))
        (revUx W Φ DΦ φ (revW U g Φ') (revWx U Ux g gx Φ' DΦ'))
        (revUxx W Φ DΦ φ (revW U g Φ') (revWx U Ux g gx Φ' DΦ')
          (revWxx U Ux Uxx g gx gxx Φ' DΦ')) z =
        (g Fz : ℂ) * LF U Ut Ux Uxx Fz +
          gaugeComm (pushA (spA a Ψ DΦ) DΦ' G) (pushB (spA a Ψ DΦ) (spB a b Ψ DΦ) Φt' DΦ' G)
            (fun y => c (spaceMap Ψ (G y))) lam U Ut Ux Uxx g gt gx gxx Fz :=
      back_operator_full hfam hG a b c lam Ψ Φ DΦ W φ U Ut Ux Uxx g gt gx gxx hzW
        (hΨΦ _ hzW) hcase'
    have hRc : backRc W N Φ Φ' (gaugeComm (pushA (spA a Ψ DΦ) DΦ' G)
        (pushB (spA a Ψ DΦ) (spB a b Ψ DΦ) Φt' DΦ' G) (fun y => c (spaceMap Ψ (G y))) lam
        U Ut Ux Uxx g gt gx gxx) z = gaugeComm (pushA (spA a Ψ DΦ) DΦ' G)
        (pushB (spA a Ψ DΦ) (spB a b Ψ DΦ) Φt' DΦ' G) (fun y => c (spaceMap Ψ (G y))) lam
        U Ut Ux Uxx g gt gx gxx Fz := by
      rw [backRc, indicator_of_mem (show z ∈ spCyl W from hzW),
        indicator_of_mem (show z ∈ spaceMap Φ ⁻¹' N from hspN)]
    rw [key, hRc, indicator_of_mem hFN]
    have hl : E.indicator (1 : ℝ × (Fin d → ℝ) → ℝ) Fz = latInd r q z := by
      rw [hE _ hFN, hBF z hzQ hzW]
    by_cases hFE : Fz ∈ E
    · have h1 : E.indicator (1 : ℝ × (Fin d → ℝ) → ℝ) Fz = 1 := by
        rw [indicator_of_mem hFE]; rfl
      have hD : backDatum Q E B h g Fz = h z / (g Fz : ℂ) := by
        simp only [backDatum, indicator_of_mem hFE]
        rw [hFz, hBF z hzQ hzW, indicator_of_mem hzQ]
      have hgz : (g Fz : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hg0 _ hFE)
      rw [hD, ← hl, h1]
      simp only [Complex.ofReal_one, one_mul]
      field_simp
      ring
    · have h0 : E.indicator (1 : ℝ × (Fin d → ℝ) → ℝ) Fz = 0 := indicator_of_notMem hFE _
      rw [← hl, h0]
      simp only [Complex.ofReal_zero, zero_mul, sub_zero]
      ring
  · obtain ⟨hl0, hFS⟩ := hout z hzQ hzW
    have hL : obliqueOpL a b c lam (revU W Φ φ (revW U g Φ'))
        (revUt W Φ φ (revW U g Φ') (revWt U Ut Ux g gt gx Φ' Φt'))
        (revUx W Φ DΦ φ (revW U g Φ') (revWx U Ux g gx Φ' DΦ'))
        (revUxx W Φ DΦ φ (revW U g Φ') (revWx U Ux g gx Φ' DΦ')
          (revWxx U Ux Uxx g gx gxx Φ' DΦ')) z = 0 :=
      obliqueOpL_zext_of_notMem a b c lam _ _ _ _ hzW
    rw [hL, hl0, backRc, indicator_of_notMem (show z ∉ spCyl W from hzW)]
    by_cases hFN : Fz ∈ N
    · rw [indicator_of_mem hFN]
      obtain ⟨h0, ht, hx, hxx⟩ := hUS _ hFS
      have hFE : Fz ∉ E := fun hm => hFS (hES hm)
      have hLF : LF U Ut Ux Uxx Fz = 0 := obliqueOpL_eq_zero_of _ _ _ _ h0 ht hx hxx
      rw [hLF, indicator_of_notMem hFE]
      simp
    · rw [indicator_of_notMem hFN]
      simp

theorem obliqueOpL_congr_coeff {a a' : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b b' : Fin d → ℝ × (Fin d → ℝ) → ℝ} {c c' : ℝ × (Fin d → ℝ) → ℝ} (lam : ℝ)
    (u ut : ℝ × (Fin d → ℝ) → ℂ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) {z : ℝ × (Fin d → ℝ)} (ha : a z = a' z)
    (hb : ∀ i, b i z = b' i z) (hc : c z = c' z) :
    obliqueOpL a b c lam u ut ux uxx z = obliqueOpL a' b' c' lam u ut ux uxx z := by
  simp only [obliqueOpL, ha, hb, hc]

/-- **The error identity, a.e. on `Q`.** The original coefficients `a, b, c` may be replaced
by measurable versions `a', b', c'` that agree with them a.e. on `Q`; the flat operator is
built from `a', b', c'`. -/
theorem back_identity_ae (hfam : IsC11Family Φ' DΦ' Φt' K L M H) {k : Fin d}
    (hsign : ∀ t x, 0 < Φ' t x k ↔ 0 < x k) (T : WithBot ℝ)
    {G : ℝ × (Fin d → ℝ) → ℝ × (Fin d → ℝ)} (hG : ∀ z, G (timeMap Φ' z) = z)
    {a a' : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b b' : Fin d → ℝ × (Fin d → ℝ) → ℝ}
    {c c' : ℝ × (Fin d → ℝ) → ℝ} (lam : ℝ) {Ψ Φ : (Fin d → ℝ) → Fin d → ℝ}
    {DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {W : Set (Fin d → ℝ)}
    {φ : ℝ × (Fin d → ℝ) → ℝ} {U Ut : ℝ × (Fin d → ℝ) → ℂ}
    {Ux : Fin d → ℝ × (Fin d → ℝ) → ℂ} {Uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {g gt : ℝ × (Fin d → ℝ) → ℝ} {gx : Fin d → ℝ × (Fin d → ℝ) → ℝ}
    {gxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℝ} {Q E S : Set (ℝ × (Fin d → ℝ))}
    (hQm : MeasurableSet Q) {B : ℝ × (Fin d → ℝ) → ℝ × (Fin d → ℝ)} {r : ℝ}
    {q : ℤ × (Fin d → ℤ)} (h : ℝ × (Fin d → ℝ) → ℂ)
    (hcoef : ∀ᵐ z ∂(volume.restrict Q), a z = a' z ∧ (∀ i, b i z = b' i z) ∧ c z = c' z)
    (hΨΦ : ∀ x ∈ W, Ψ (Φ x) = x)
    (hflat : ∀ z ∈ Q, z.2 ∈ W → spaceMap Φ z ∈ neumannCyl k T)
    (hBF : ∀ z ∈ Q, z.2 ∈ W → B (timeMap Φ' (spaceMap Φ z)) = z)
    (hE : ∀ y ∈ neumannCyl k T, E.indicator (1 : ℝ × (Fin d → ℝ) → ℝ) y = latInd r q (B y))
    (hES : E ⊆ S)
    (hcase : ∀ z ∈ Q, z.2 ∈ W → (φ =ᶠ[𝓝 z] fun _ => 1) ∨ timeMap Φ' (spaceMap Φ z) ∉ S)
    (hout : ∀ z ∈ Q, z.2 ∉ W → latInd r q z = 0 ∧ timeMap Φ' (spaceMap Φ z) ∉ S)
    (hg0 : ∀ y ∈ E, g y ≠ 0)
    (hUS : ∀ y ∉ S, U y = 0 ∧ Ut y = 0 ∧ (∀ i, Ux i y = 0) ∧ ∀ i j, Uxx i j y = 0) :
    ∀ᵐ z ∂(volume.restrict Q),
      obliqueOpL a b c lam (revU W Φ φ (revW U g Φ'))
          (revUt W Φ φ (revW U g Φ') (revWt U Ut Ux g gt gx Φ' Φt'))
          (revUx W Φ DΦ φ (revW U g Φ') (revWx U Ux g gx Φ' DΦ'))
          (revUxx W Φ DΦ φ (revW U g Φ') (revWx U Ux g gx Φ' DΦ')
            (revWxx U Ux Uxx g gx gxx Φ' DΦ')) z - (latInd r q z : ℂ) * h z =
        (neumannCyl k T).indicator (fun y =>
            obliqueOpL (pushA (spA a' Ψ DΦ) DΦ' G)
                (pushB (spA a' Ψ DΦ) (spB a' b' Ψ DΦ) Φt' DΦ' G)
                (fun y => c' (spaceMap Ψ (G y))) lam U Ut Ux Uxx y -
              ((E.indicator (1 : ℝ × (Fin d → ℝ) → ℝ) y : ℝ) : ℂ) * backDatum Q E B h g y)
            (timeMap Φ' (spaceMap Φ z)) * (g (timeMap Φ' (spaceMap Φ z)) : ℂ) +
          backRc W (neumannCyl k T) Φ Φ'
            (gaugeComm (pushA (spA a' Ψ DΦ) DΦ' G)
              (pushB (spA a' Ψ DΦ) (spB a' b' Ψ DΦ) Φt' DΦ' G)
              (fun y => c' (spaceMap Ψ (G y))) lam U Ut Ux Uxx g gt gx gxx) z := by
  filter_upwards [hcoef, ae_restrict_mem hQm] with z ⟨ha, hb, hc⟩ hzQ
  rw [obliqueOpL_congr_coeff lam _ _ _ _ ha hb hc]
  exact back_identity_of_mem hfam hsign T hG a' b' c' lam h hΨΦ hflat hBF hE hES hcase hout
    hg0 hUS hzQ

/-- **Support of the remainder.** If `R = 0` off `S` and `F z ∉ S` for `z ∈ Q` off
`latEnl r q` (`forward_notMem_symThick`), then `R_c = 0` on `Q` off `latEnl r q`. -/
theorem backRc_eq_zero_of_notMem {k : Fin d} (hsign : ∀ t x, 0 < Φ' t x k ↔ 0 < x k)
    (T : WithBot ℝ) {Φ : (Fin d → ℝ) → Fin d → ℝ} {W : Set (Fin d → ℝ)}
    {R : ℝ × (Fin d → ℝ) → ℂ} {S Q : Set (ℝ × (Fin d → ℝ))} (hR : ∀ y ∉ S, R y = 0)
    {r : ℝ} {q : ℤ × (Fin d → ℤ)}
    (hFS : ∀ z ∈ Q, z ∉ latEnl r q → timeMap Φ' (spaceMap Φ z) ∈ neumannCyl k T →
      timeMap Φ' (spaceMap Φ z) ∉ S) :
    ∀ z ∈ Q, z ∉ latEnl r q → backRc W (neumannCyl k T) Φ Φ' R z = 0 := by
  intro z hzQ hzE
  by_cases hzW : z ∈ spCyl W
  · rw [backRc, indicator_of_mem hzW]
    by_cases hN : z ∈ spaceMap Φ ⁻¹' neumannCyl k T
    · rw [indicator_of_mem hN]
      have hF : spaceMap Φ z ∈ timeMap Φ' ⁻¹' neumannCyl k T := by
        rw [preimage_timeMap_neumannCyl hsign T]; exact hN
      exact hR _ (hFS z hzQ hzE hF)
    · rw [indicator_of_notMem hN]
  · rw [backRc, indicator_of_notMem hzW]

/-- The gauge commutator is a.e. strongly measurable on `N` (measurable coefficients and
derivatives of the gauge). -/
theorem aestronglyMeasurable_gaugeComm {N : Set (ℝ × (Fin d → ℝ))}
    {aF : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {bF : Fin d → ℝ × (Fin d → ℝ) → ℝ}
    (cF : ℝ × (Fin d → ℝ) → ℝ) (lam : ℝ) (haF : ∀ i j, Measurable fun y => aF y i j)
    (hbF : ∀ i, Measurable (bF i)) {U Ut : ℝ × (Fin d → ℝ) → ℂ}
    {Ux : Fin d → ℝ × (Fin d → ℝ) → ℂ} {Uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hU : AEStronglyMeasurable U (volume.restrict N))
    (hUx : ∀ i, AEStronglyMeasurable (Ux i) (volume.restrict N))
    {g gt : ℝ × (Fin d → ℝ) → ℝ} {gx : Fin d → ℝ × (Fin d → ℝ) → ℝ}
    {gxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℝ}
    (hgt : Measurable gt) (hgx : ∀ i, Measurable (gx i)) (hgxx : ∀ i j, Measurable (gxx i j)) :
    AEStronglyMeasurable (gaugeComm aF bF cF lam U Ut Ux Uxx g gt gx gxx)
      (volume.restrict N) := by
  have hR' : gaugeComm aF bF cF lam U Ut Ux Uxx g gt gx gxx = fun y =>
      U y * ((gt y + ∑ i, ∑ j, aF y i j * gxx i j y + ∑ i, bF i y * gx i y : ℝ) : ℂ) +
        ∑ i, ∑ j, (Ux i y * ((aF y i j * gx j y : ℝ) : ℂ) +
          Ux j y * ((aF y i j * gx i y : ℝ) : ℂ)) := by
    funext y
    rw [← obliqueOpL_mul_sub_eq aF bF cF lam U Ut Ux Uxx g gt gx gxx y]
    simp only [gaugeComm, obliqueOpL]
    ring_nf
  rw [hR']
  have hc : ∀ {f : ℝ × (Fin d → ℝ) → ℝ}, Measurable f →
      AEStronglyMeasurable (fun y => ((f y : ℝ) : ℂ)) (volume.restrict N) :=
    fun hf => (Complex.measurable_ofReal.comp hf).aestronglyMeasurable
  refine (hU.mul (hc ?_)).add (Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
    Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
      ((hUx i).mul (hc ((haF i j).mul (hgx j)))).add ((hUx j).mul (hc ((haF i j).mul (hgx i)))))
  exact (hgt.add (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    (haF i j).mul (hgxx i j))).add (Finset.measurable_sum _ fun i _ => (hbF i).mul (hgx i))

theorem wNormLam_lt_top_of_sob {p : ℝ≥0∞} {Ω : Set (ℝ × (Fin d → ℝ))} {lam : ℝ}
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} (hu : IsW12pSobolev p Ω u ut ux uxx) :
    BoundaryStraightening.wNormLam p Ω lam u ut ux uxx < ∞ := by
  obtain ⟨h1, h2, h3, h4, -⟩ := hu
  unfold BoundaryStraightening.wNormLam
  refine ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨h2.eLpNorm_lt_top,
    ENNReal.sum_lt_top.2 fun i _ => ENNReal.sum_lt_top.2 fun j _ => (h4 i j).eLpNorm_lt_top⟩,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.sum_lt_top.2 fun i _ => (h3 i).eLpNorm_lt_top)⟩,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top h1.eLpNorm_lt_top⟩

/-- The constant of the commutator bound. -/
noncomputable def backCt (d : ℕ) (p : ℝ≥0∞) (L LΦ : ℝ≥0) (Ka Kb B₁ M H K : ℝ) : ℝ :=
  (((LΦ : ℝ≥0∞) ^ (d : ℝ)) ^ (1 / p).toReal).toReal *
    (((L : ℝ≥0∞) ^ (d : ℝ)) ^ (1 / p).toReal).toReal *
    (B₁ + d * d * ((d : ℝ) * d * (Ka * M ^ 2)) * B₁ +
      d * (H + (d : ℝ) * d * (Ka * K) + d * (Kb * M)) * B₁ +
      2 * d * ((d : ℝ) * d * (Ka * M ^ 2)) * B₁) * ((d : ℝ) + 1) ^ 2

theorem ofReal_backCt_mul {C1 C2 : ℝ≥0∞} (h1 : C1 ≠ ∞) (h2 : C2 ≠ ∞) (Cg x : ℝ)
    (Wn : ℝ≥0∞) :
    C1 * (C2 * (ENNReal.ofReal (Cg * x) * (((d : ℝ≥0∞) + 1) ^ 2 * Wn))) =
      ENNReal.ofReal (C1.toReal * C2.toReal * Cg * ((d : ℝ) + 1) ^ 2 * x) * Wn := by
  have e : C1.toReal * C2.toReal * Cg * ((d : ℝ) + 1) ^ 2 * x =
      C1.toReal * C2.toReal * ((d : ℝ) + 1) ^ 2 * (Cg * x) := by ring
  have hd : ENNReal.ofReal (((d : ℝ) + 1) ^ 2) = ((d : ℝ≥0∞) + 1) ^ 2 := by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add (by positivity) zero_le_one,
      ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  rw [e,
    ENNReal.ofReal_mul (p := C1.toReal * C2.toReal * ((d : ℝ) + 1) ^ 2) (by positivity),
    ENNReal.ofReal_mul (p := C1.toReal * C2.toReal) (by positivity),
    ENNReal.ofReal_mul (p := C1.toReal) (by positivity), ENNReal.ofReal_toReal h1,
    ENNReal.ofReal_toReal h2, hd]
  ring

/-- **The remainder is in `L_p(Q)` with the commutator bound.** -/
theorem memLp_backRc_le (hfam : IsC11Family Φ' DΦ' Φt' K L M H) {k : Fin d}
    (hsign : ∀ t x, 0 < Φ' t x k ↔ 0 < x k) {G : ℝ × (Fin d → ℝ) → ℝ × (Fin d → ℝ)}
    (hGm : Measurable G) (T : WithBot ℝ) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {a₁ : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b₁ : Fin d → ℝ × (Fin d → ℝ) → ℝ}
    (c₁ : ℝ × (Fin d → ℝ) → ℝ) {lam Ka Kb B₁ : ℝ} (hlam : 1 ≤ lam) (hKa : 0 ≤ Ka)
    (hKb : 0 ≤ Kb) (hB₁ : 0 ≤ B₁) (ham : ∀ i j, Measurable fun z => a₁ z i j)
    (hbm : ∀ i, Measurable (b₁ i)) (haK : ∀ z i j, |a₁ z i j| ≤ Ka) (hbK : ∀ z i, |b₁ i z| ≤ Kb)
    {U Ut : ℝ × (Fin d → ℝ) → ℂ} {Ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {Uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hU : IsW12pSobolev p (neumannCyl k T) U Ut Ux Uxx)
    {g gt : ℝ × (Fin d → ℝ) → ℝ} {gx : Fin d → ℝ × (Fin d → ℝ) → ℝ}
    {gxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℝ}
    (hgt : Measurable gt) (hgx : ∀ i, Measurable (gx i)) (hgxx : ∀ i j, Measurable (gxx i j))
    (bgt : ∀ z, |gt z| ≤ B₁) (bgx : ∀ i z, |gx i z| ≤ B₁) (bgxx : ∀ i j z, |gxx i j z| ≤ B₁)
    {Φ : (Fin d → ℝ) → Fin d → ℝ} {LΦ : ℝ≥0} (hΦm : Measurable Φ)
    (hΦa : AntilipschitzWith LΦ Φ) {W : Set (Fin d → ℝ)} (hW : MeasurableSet W)
    (Q : Set (ℝ × (Fin d → ℝ))) :
    MemLp (backRc W (neumannCyl k T) Φ Φ' (gaugeComm (pushA a₁ DΦ' G) (pushB a₁ b₁ Φt' DΦ' G)
        (fun y => c₁ (G y)) lam U Ut Ux Uxx g gt gx gxx)) p (volume.restrict Q) ∧
      eLpNorm (backRc W (neumannCyl k T) Φ Φ' (gaugeComm (pushA a₁ DΦ' G)
          (pushB a₁ b₁ Φt' DΦ' G) (fun y => c₁ (G y)) lam U Ut Ux Uxx g gt gx gxx)) p
          (volume.restrict Q) ≤
        ENNReal.ofReal (backCt d p L LΦ Ka Kb B₁ M H K * (Real.sqrt lam)⁻¹) *
          wNormH p (neumannCyl k T) lam U Ut Ux Uxx := by
  set N := neumannCyl k T
  have hNm : MeasurableSet N := measurableSet_neumannCyl k T
  set R := gaugeComm (pushA a₁ DΦ' G) (pushB a₁ b₁ Φt' DΦ' G) (fun y => c₁ (G y)) lam U Ut Ux Uxx
    g gt gx gxx with hRdef
  have hRm : AEStronglyMeasurable R (volume.restrict N) :=
    aestronglyMeasurable_gaugeComm _ lam (fun i j => measurable_pushA hfam ham hGm i j)
      (fun i => measurable_pushB hfam ham hbm hGm i) hU.1.aestronglyMeasurable
      (fun i => (hU.2.2.1 i).aestronglyMeasurable) hgt hgx hgxx
  set f : ℝ × (Fin d → ℝ) → ℂ := fun y => R (timeMap Φ' y) with hf
  have hfm : AEStronglyMeasurable f (volume.restrict N) := by
    have := hfam.aestronglyMeasurable_comp hNm hRm
    rwa [preimage_timeMap_neumannCyl hsign T] at this
  have hfb : eLpNorm f p (volume.restrict N) ≤
      ((L : ℝ≥0∞) ^ (d : ℝ)) ^ (1 / p).toReal *
        (ENNReal.ofReal ((B₁ + d * d * ((d : ℝ) * d * (Ka * M ^ 2)) * B₁ +
          d * (H + (d : ℝ) * d * (Ka * K) + d * (Kb * M)) * B₁ +
          2 * d * ((d : ℝ) * d * (Ka * M ^ 2)) * B₁) * (Real.sqrt lam)⁻¹) *
          BoundaryStraightening.wNormLam p N lam U Ut Ux Uxx) :=
    eLpNorm_back_comm_le hfam hsign hGm T hp1 hp c₁ hlam hKa hKb hB₁ ham hbm haK hbK
      hU.1.aestronglyMeasurable (fun i => (hU.2.2.1 i).aestronglyMeasurable) hgt hgx hgxx bgt
      bgx bgxx
  set P := spaceMap Φ ⁻¹' N
  have hPm : MeasurableSet P := measurable_spaceMap hΦm hNm
  have hle : Measure.map (spaceMap Φ) (volume.restrict P) ≤
      ((LΦ : ℝ≥0∞) ^ (d : ℝ)) • volume.restrict N := by
    rw [← Measure.restrict_map (measurable_spaceMap hΦm) hNm, ← Measure.restrict_smul]
    exact Measure.restrict_mono subset_rfl (map_spaceMap_le hΦm hΦa)
  have hfsp : AEStronglyMeasurable (fun z => f (spaceMap Φ z)) (volume.restrict P) :=
    (hfm.mono_ac (Measure.absolutelyContinuous_of_le_smul hle)).comp_aemeasurable
      (measurable_spaceMap hΦm).aemeasurable
  have hWm : MeasurableSet (spCyl W) := measurable_snd hW
  have hRc : backRc W N Φ Φ' R = (spCyl W).indicator (P.indicator fun z => f (spaceMap Φ z)) :=
    rfl
  have hRcv : AEStronglyMeasurable (backRc W N Φ Φ' R) volume := by
    rw [hRc]
    exact ((aestronglyMeasurable_indicator_iff hPm).2 hfsp).indicator hWm
  have hsp := eLpNorm_comp_spaceMap_le hΦm hΦa hNm hp hfm
  have hbound : eLpNorm (backRc W N Φ Φ' R) p (volume.restrict Q) ≤
      ((LΦ : ℝ≥0∞) ^ (d : ℝ)) ^ (1 / p).toReal * eLpNorm f p (volume.restrict N) := by
    calc eLpNorm (backRc W N Φ Φ' R) p (volume.restrict Q)
        ≤ eLpNorm (backRc W N Φ Φ' R) p volume := eLpNorm_mono_measure _ Measure.restrict_le_self
      _ ≤ eLpNorm (P.indicator fun z => f (spaceMap Φ z)) p volume := by
          rw [hRc]
          exact eLpNorm_mono (hRc ▸ hRcv) fun z => norm_indicator_le_norm_self _ _
      _ = eLpNorm (fun z => f (spaceMap Φ z)) p (volume.restrict P) :=
          eLpNorm_indicator_eq_eLpNorm_restrict hPm.nullMeasurableSet
      _ ≤ _ := hsp
  have hC1 : ((LΦ : ℝ≥0∞) ^ (d : ℝ)) ^ (1 / p).toReal ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
      (ENNReal.rpow_ne_top_of_nonneg (Nat.cast_nonneg _) ENNReal.coe_ne_top)
  have hC2 : ((L : ℝ≥0∞) ^ (d : ℝ)) ^ (1 / p).toReal ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
      (ENNReal.rpow_ne_top_of_nonneg (Nat.cast_nonneg _) ENNReal.coe_ne_top)
  have hlamW := wNormLam_le_wNormH (lam := lam) (p := p) (Ω := N) U Ut
    (fun i => (hU.2.2.1 i).aestronglyMeasurable) (fun i j => (hU.2.2.2.1 i j).aestronglyMeasurable)
  have hM := hfam.M_nonneg
  have hH := hfam.H_nonneg
  have hCg : 0 ≤ B₁ + d * d * ((d : ℝ) * d * (Ka * M ^ 2)) * B₁ +
      d * (H + (d : ℝ) * d * (Ka * K) + d * (Kb * M)) * B₁ +
      2 * d * ((d : ℝ) * d * (Ka * M ^ 2)) * B₁ := by positivity
  have hfin : eLpNorm (backRc W N Φ Φ' R) p (volume.restrict Q) < ∞ :=
    hbound.trans_lt (ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hC1) (hfb.trans_lt
      (ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hC2) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (wNormLam_lt_top_of_sob hU)))))
  refine ⟨hfin, ?_⟩
  calc eLpNorm (backRc W N Φ Φ' R) p (volume.restrict Q)
      ≤ ((LΦ : ℝ≥0∞) ^ (d : ℝ)) ^ (1 / p).toReal * (((L : ℝ≥0∞) ^ (d : ℝ)) ^ (1 / p).toReal *
        (ENNReal.ofReal ((B₁ + d * d * ((d : ℝ) * d * (Ka * M ^ 2)) * B₁ +
          d * (H + (d : ℝ) * d * (Ka * K) + d * (Kb * M)) * B₁ +
          2 * d * ((d : ℝ) * d * (Ka * M ^ 2)) * B₁) * (Real.sqrt lam)⁻¹) *
          (((d : ℝ≥0∞) + 1) ^ 2 * wNormH p N lam U Ut Ux Uxx))) := by
        refine hbound.trans (mul_le_mul_right (hfb.trans ?_) _)
        exact mul_le_mul_right (mul_le_mul_right hlamW _) _
    _ = _ := by
        rw [ofReal_backCt_mul hC1 hC2]
        rfl

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The flat datum of a boundary box

For the back map `B = (t, Ψ) ∘ (t, Φ̃)` (a `C^{1,1}` family `Φ̃` followed by an antilipschitz
spatial chart `Ψ`), a measurable flat box set `E ⊆ N` with `1_E = latInd ∘ B` on `N`, and a
gauge `g` with `|g⁻¹| ≤ B_inv` on `E`, the flat datum `h′ = backDatum Q E B h g = 1_E (1_Q h)∘B / g`
lies in `L_p(N)` and `‖1_E h′‖_{L_p(N)} ≤ C_J ‖latInd · h‖_{L_p(Q)}` whenever
`B_inv L₁^{d/p} L₂^{d/p} ≤ C_J` (`backDatum_bounds`): the inputs `hh'` and `hχ` of
`locChartBody_of_backTransport`.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §8.5 (flattening the boundary).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
open scoped ENNReal NNReal

variable {d : ℕ}

/-- **The flat datum is in `L_p` with the box bound.** -/
theorem backDatum_bounds {Φs Φt : ℝ → (Fin d → ℝ) → Fin d → ℝ}
    {DΦs : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {K L₁ : ℝ≥0} {M H : ℝ}
    (hfam : IsC11Family Φs DΦs Φt K L₁ M H) {Ψ : (Fin d → ℝ) → Fin d → ℝ} {L₂ : ℝ≥0}
    (hΨm : Measurable Ψ) (hΨ : AntilipschitzWith L₂ Ψ) {Q : Set (ℝ × (Fin d → ℝ))}
    (hQ : MeasurableSet Q) {p : ℝ≥0∞} (hp : p ≠ ∞) {h : ℝ × (Fin d → ℝ) → ℂ}
    (hh : MemLp h p (volume.restrict Q)) {E N : Set (ℝ × (Fin d → ℝ))} (hEm : MeasurableSet E)
    (hEN : E ⊆ N) {g : ℝ × (Fin d → ℝ) → ℝ} (hgm : Measurable g) {Binv : ℝ≥0}
    (hginv : ∀ y ∈ E, |(g y)⁻¹| ≤ Binv) {r : ℝ} {q : ℤ × (Fin d → ℤ)}
    (hE : ∀ y ∈ N, E.indicator (1 : ℝ × (Fin d → ℝ) → ℝ) y =
      latInd r q (spaceMap Ψ (timeMap Φs y)))
    {CJ : ℝ≥0}
    (hCJ : (Binv : ℝ≥0∞) * (((L₁ : ℝ≥0∞) ^ (d : ℝ)) ^ (1 / p).toReal *
      ((L₂ : ℝ≥0∞) ^ (d : ℝ)) ^ (1 / p).toReal) ≤ CJ) :
    MemLp (backDatum Q E (fun y => spaceMap Ψ (timeMap Φs y)) h g) p (volume.restrict N) ∧
      eLpNorm (fun y => E.indicator (1 : ℝ × (Fin d → ℝ) → ℝ) y •
          backDatum Q E (fun y => spaceMap Ψ (timeMap Φs y)) h g y) p (volume.restrict N) ≤
        (CJ : ℝ≥0∞) * eLpNorm (fun z => latInd r q z • h z) p (volume.restrict Q) := by
  set B := fun y => spaceMap Ψ (timeMap Φs y)
  set f : ℝ × (Fin d → ℝ) → ℝ := E.indicator fun y => (g y)⁻¹ with hf
  set χ : ℝ × (Fin d → ℝ) → ℝ := E.indicator 1 with hχ
  set g' : ℝ × (Fin d → ℝ) → ℂ := fun z => latInd r q z • h z with hg'
  have hfb : ∀ y, |f y| ≤ Binv := fun y => by
    by_cases hy : y ∈ E
    · rw [hf, indicator_of_mem hy]; exact hginv y hy
    · rw [hf, indicator_of_notMem hy, abs_zero]; exact Binv.coe_nonneg
  have hfm : AEStronglyMeasurable f (volume.restrict N) :=
    ((hgm.inv).indicator hEm).aestronglyMeasurable
  have hχb : ∀ y, |χ y| ≤ 1 := fun y => by
    by_cases hy : y ∈ E
    · rw [hχ, indicator_of_mem hy]; simp
    · rw [hχ, indicator_of_notMem hy]; simp
  have hχm : AEStronglyMeasurable χ (volume.restrict N) :=
    (measurable_const.indicator hEm).aestronglyMeasurable
  have hg'm : AEStronglyMeasurable g' (volume.restrict Q) :=
    (measurable_latInd r q).aestronglyMeasurable.smul hh.aestronglyMeasurable
  have hg'b : eLpNorm g' p (volume.restrict Q) ≤ eLpNorm h p (volume.restrict Q) := by
    refine eLpNorm_mono hg'm fun z => ?_
    rw [hg', norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_latInd_le_one r q z)
  -- the datum in the form of `eLpNorm_flatDatum_gauge_le`
  have key : backDatum Q E B h g = fun y => χ y • ((f y : ℂ) * Q.indicator g' (B y)) := by
    funext y
    by_cases hy : y ∈ E
    · have hl : latInd r q (B y) = 1 := by
        rw [← hE y (hEN hy), hχ, indicator_of_mem hy]; rfl
      rw [backDatum, hχ, hf, indicator_of_mem hy, indicator_of_mem hy, indicator_of_mem hy]
      by_cases hQy : B y ∈ Q
      · rw [indicator_of_mem hQy, indicator_of_mem hQy, hg']
        simp only [hl, Pi.one_apply, one_smul, Complex.ofReal_inv]
        ring
      · rw [indicator_of_notMem hQy, indicator_of_notMem hQy]
        simp
    · rw [backDatum, hχ, indicator_of_notMem hy, indicator_of_notMem hy, zero_smul]
  have key1 : (fun y => E.indicator (1 : ℝ × (Fin d → ℝ) → ℝ) y • backDatum Q E B h g y) =
      backDatum Q E B h g := by
    funext y
    by_cases hy : y ∈ E
    · rw [indicator_of_mem hy, Pi.one_apply, one_smul]
    · rw [indicator_of_notMem hy, zero_smul, backDatum, indicator_of_notMem hy]
  have hb := eLpNorm_flatDatum_gauge_le hfam hΨm hΨ hQ hp hg'm hχb hχm hfb hfm
  rw [← key] at hb
  have hC1 : ((L₁ : ℝ≥0∞) ^ (d : ℝ)) ^ (1 / p).toReal ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
      (ENNReal.rpow_ne_top_of_nonneg (Nat.cast_nonneg _) ENNReal.coe_ne_top)
  have hC2 : ((L₂ : ℝ≥0∞) ^ (d : ℝ)) ^ (1 / p).toReal ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
      (ENNReal.rpow_ne_top_of_nonneg (Nat.cast_nonneg _) ENNReal.coe_ne_top)
  have hb' : eLpNorm (backDatum Q E B h g) p (volume.restrict N) ≤
      (CJ : ℝ≥0∞) * eLpNorm g' p (volume.restrict Q) := by
    refine hb.trans ?_
    calc _ = (Binv : ℝ≥0∞) * (((L₁ : ℝ≥0∞) ^ (d : ℝ)) ^ (1 / p).toReal *
          ((L₂ : ℝ≥0∞) ^ (d : ℝ)) ^ (1 / p).toReal) * eLpNorm g' p (volume.restrict Q) := by
          ring
      _ ≤ _ := by gcongr
  refine ⟨hb'.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
    (hg'b.trans_lt hh.eLpNorm_lt_top)), ?_⟩
  rw [key1]
  exact hb'

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The back-transport of one boundary chart (`hback`)

Composition of the boundary half (`backTransport_bdry`) and the operator half
(`back_identity_ae`, `memLp_backRc_le`, `backRc_eq_zero_of_notMem`) of the back-transport: for
the chart-normalised straightening `Φ̃ = straightenGlob …` with inverse family `Φ′ = invFam Φ̃`,
the inverse gauge `g = invGauge ψ_g m η`, the spatial chart `Φ` (curved → flat, inverse `Ψ`) and
the chart cut-off `φ`, every flat Neumann piece `U` vanishing (with its derivatives) off a set
`S̃` is transported to `u = zext W ((w ∘ Φ) φ)`, `w = (U g) ∘ Φ′`, with all conclusions of
`hback` (`locChartBody_of_backTransport`): `u ∈ W^{1,2}_p(Q_T)`, `W̊(Bu)`, the error identity
with `h′ = backDatum`, the remainder `R_c = backRc` (in `L_p`, zero off `latEnl r q`, bounded by
`ofReal(C_t λ^{−1/2}) ‖U‖_W`).

All hypotheses on the geometry are stated through `S̃` and do not depend on `U`:
`hgeo'` (each point of `Q_T` either lies in the normalisation/straightening region or is mapped
by `Φ′` off `S̃`), `hsupp'` (points of `ℝ × Sᶜ` are mapped off `S̃`), `hcase` (the strengthened
cut-off condition: `φ ≡ 1` near `z`, or `Φ′(Φ z) ∉ S̃`), and the box conditions `hBF`, `hE`,
`hES`, `hout`, `hFS`.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §8.5 (flattening the boundary).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Metric ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
  ReactionDiffusionLib.ParabolicOblique.Flatten
open scoped ENNReal NNReal

variable {n : ℕ}

/-- `w = (U g) ∘ Φ′` and its gradient vanish where `Φ′` maps off the support of `U`. -/
theorem backW_eq_zero_of {U Ut : ℝ × (Fin (n + 1) → ℝ) → ℂ}
    {Ux : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
    {Uxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
    {St : Set (ℝ × (Fin (n + 1) → ℝ))}
    (hUS : ∀ z ∉ St, U z = 0 ∧ Ut z = 0 ∧ (∀ i, Ux i z = 0) ∧ ∀ i j, Uxx i j z = 0)
    (g : ℝ × (Fin (n + 1) → ℝ) → ℝ) (Φs : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (DΦs : ℝ → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ))
    {y : ℝ × (Fin (n + 1) → ℝ)} (hy : timeMap (invFam Φs) y ∉ St) :
    backW U g Φs y = 0 ∧ ∀ i, backWx U Ux g Φs DΦs i y = 0 := by
  obtain ⟨h0, -, hx, -⟩ := hUS _ hy
  exact ⟨by simp [backW, h0], fun i => by simp [backWx, chainDXT, h0, hx]⟩

/-- **`hback` for one boundary chart.** -/
theorem backTransport_of_chart {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) (T : WithBot ℝ)
    {a a' : ℝ × (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {b b' : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ} {c c' : ℝ × (Fin (n + 1) → ℝ) → ℝ}
    {β : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ} {γ : ℝ × (Fin (n + 1) → ℝ) → ℝ}
    {lam : ℝ} (hlam : 1 ≤ lam)
    {Ψ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {DΨ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)}
    {s : ℝ} (hs : s * s = 1) {y₀ : Fin (n + 1) → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    {V1 : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {V' : Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hV1e : V1 = chartV1 (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ ρ)
    (hV'e : V' = chartV' (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ ρ)
    {θ KV LV HV : ℝ} (hV1 : IsBoundaryCoeff θ KV LV HV V1)
    (hV' : ∀ j, IsBoundaryCoeff θ KV LV HV (V' j))
    {mc : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hmce : mc = chartM γ Ψ s y₀ ρ) {Km Lm Hm : ℝ}
    (hmc : IsBoundaryCoeff θ Km Lm Hm mc) (hθ : 1 / 2 < θ) (hHm : 0 ≤ Hm) (hLm : 0 ≤ Lm)
    {KG LG HG : ℝ}
    (hFB : ∀ i, IsBoundaryCoeff θ KG LG HG (globCoeff (flatCoeff β Ψ DΨ i) y₀ ρ))
    (hGB : IsBoundaryCoeff θ KG LG HG (globCoeff (fun z => γ (spaceMap Ψ z)) y₀ ρ))
    (hLG : 0 ≤ LG)
    {ψg : ℝ × (Fin n → ℝ) → ℝ} (hψg : ContDiff ℝ 2 ψg) (hψgc : HasCompactSupport ψg)
    (hψg1 : ∫ q, ψg q = 1) {η : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hη : ContDiff ℝ 2 η) {R : ℝ}
    (hηR : ∀ z, R < ‖z‖ → η z = 0) (hηk : ∀ z, 1 ≤ |z.2 0| → η z = 0)
    (hη0 : ∀ t (x : Fin (n + 1) → ℝ), x 0 = 0 → dX η 0 (t, x) = 0)
    {ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hψ1 : ∫ q, ψ q = 1) {rs τ t₀ : ℝ} (hrs : 0 < rs) (y₁ : EuclideanSpace ℝ (Fin n))
    {Φt Φt' : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ} {K₁ L₁ K₂ L₂ : ℝ≥0} {M₁ H₁ M₂ H₂ : ℝ}
    (hfam : IsC11Family (straightenGlob ψ V1 V' rs τ t₀ y₁)
      (straightenGlobD ψ V1 V' rs τ t₀ y₁) Φt K₁ L₁ M₁ H₁)
    (hfamI : IsC11Family (invFam (straightenGlob ψ V1 V' rs τ t₀ y₁))
      (DinvFam (straightenGlobD ψ V1 V' rs τ t₀ y₁) (straightenGlob ψ V1 V' rs τ t₀ y₁))
      Φt' K₂ L₂ M₂ H₂)
    (hsurj : ∀ t y, straightenGlob ψ V1 V' rs τ t₀ y₁ t
      (invFam (straightenGlob ψ V1 V' rs τ t₀ y₁) t y) = y)
    (hsign : ∀ t y, 0 < invFam (straightenGlob ψ V1 V' rs τ t₀ y₁) t y 0 ↔ 0 < y 0)
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩ : IsOpen Ω)
    {Φ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {DΦ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)}
    {K L : ℝ≥0} {M : ℝ} (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y) (hΦ : ∀ x, HasFDerivAt Φ (DΦ x) x)
    (hDΦ : LipschitzWith K DΦ) (hM : ∀ x, ‖DΦ x‖ ≤ M) (hanti : AntilipschitzWith L Φ)
    {Wo S : Set (Fin (n + 1) → ℝ)} (hWo : IsOpen Wo) (hS : IsCompact S) (hSW : S ⊆ Wo)
    (hΨΦ : ∀ x ∈ Wo, Ψ (Φ x) = x) (hloc : ∀ x ∈ Wo, ∀ᶠ y in 𝓝 (Φ x), Φ (Ψ y) = y)
    (hflat : ∀ t, ∀ x ∈ Wo, (t, Φ x) ∈ neumannCyl 0 T ↔ (t, x) ∈ parabolicCyl Ω T)
    {φ : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hφ : IsC2Bdd φ) {Kφ Λ : ℝ} (hφK : ∀ z, |φ z| ≤ Kφ)
    (hΛ : 0 ≤ Λ) (hφX : ∀ i z, |dX φ i z| ≤ Λ) (hφS : ∀ z, z.2 ∉ S → φ z = 0)
    {St : Set (ℝ × (Fin (n + 1) → ℝ))}
    (hgeo' : ∀ z ∈ neumannCyl (0 : Fin (n + 1)) T,
      ((|z.1 - t₀| ≤ τ ∧ dist (Function.update z.2 0 0) (finBdry y₁) < rs) ∧
          Function.update z.2 0 0 ∈ closedBall y₀ ρ ∧ z.2 ∈ closedBall y₀ ρ) ∨
        timeMap (invFam (straightenGlob ψ V1 V' rs τ t₀ y₁)) z ∉ St)
    (hsupp' : ∀ t y, y ∉ S →
      timeMap (invFam (straightenGlob ψ V1 V' rs τ t₀ y₁)) (t, Φ y) ∉ St)
    (hcase : ∀ z, (φ =ᶠ[𝓝 z] fun _ => 1) ∨
      timeMap (invFam (straightenGlob ψ V1 V' rs τ t₀ y₁)) (spaceMap Φ z) ∉ St)
    (hcoef : ∀ᵐ z ∂(volume.restrict (parabolicCyl Ω T)),
      a z = a' z ∧ (∀ i, b i z = b' i z) ∧ c z = c' z)
    {Ka Kb : ℝ} (hKa : 0 ≤ Ka) (hKb : 0 ≤ Kb)
    (ham : ∀ i j, Measurable fun z => spA a' Ψ DΦ z i j)
    (hbm : ∀ i, Measurable (spB a' b' Ψ DΦ i)) (haK : ∀ z i j, |spA a' Ψ DΦ z i j| ≤ Ka)
    (hbK : ∀ z i, |spB a' b' Ψ DΦ i z| ≤ Kb)
    {BG B₁ : ℝ} (hB₁ : 0 ≤ B₁) (hgc : Continuous (invGauge ψg mc η))
    (hgB : ∀ y, |invGauge ψg mc η y| ≤ BG)
    (hgt : Measurable (dT (invGauge ψg mc η)))
    (hgx : ∀ i, Measurable (dX (invGauge ψg mc η) i))
    (hgxx : ∀ i j, Measurable (sliceDeriv (dX (invGauge ψg mc η) i) j))
    (bgt : ∀ z, |dT (invGauge ψg mc η) z| ≤ B₁)
    (bgx : ∀ i z, |dX (invGauge ψg mc η) i z| ≤ B₁)
    (bgxx : ∀ i j z, |sliceDeriv (dX (invGauge ψg mc η) i) j z| ≤ B₁)
    {E : Set (ℝ × (Fin (n + 1) → ℝ))} {B : ℝ × (Fin (n + 1) → ℝ) → ℝ × (Fin (n + 1) → ℝ)}
    {r : ℝ} {q : ℤ × (Fin (n + 1) → ℤ)} (h : ℝ × (Fin (n + 1) → ℝ) → ℂ)
    (hBF : ∀ z ∈ parabolicCyl Ω T, z.2 ∈ Wo →
      B (timeMap (invFam (straightenGlob ψ V1 V' rs τ t₀ y₁)) (spaceMap Φ z)) = z)
    (hE : ∀ y ∈ neumannCyl (0 : Fin (n + 1)) T,
      E.indicator (1 : ℝ × (Fin (n + 1) → ℝ) → ℝ) y = latInd r q (B y))
    (hES : E ⊆ St)
    (hout : ∀ z ∈ parabolicCyl Ω T, z.2 ∉ Wo → latInd r q z = 0 ∧
      timeMap (invFam (straightenGlob ψ V1 V' rs τ t₀ y₁)) (spaceMap Φ z) ∉ St)
    (hg0 : ∀ y ∈ E, invGauge ψg mc η y ≠ 0)
    (hFS : ∀ z ∈ parabolicCyl Ω T, z ∉ latEnl r q →
      timeMap (invFam (straightenGlob ψ V1 V' rs τ t₀ y₁)) (spaceMap Φ z) ∈
        neumannCyl (0 : Fin (n + 1)) T →
      timeMap (invFam (straightenGlob ψ V1 V' rs τ t₀ y₁)) (spaceMap Φ z) ∉ St) :
    ∀ U Ut Ux Uxx, IsW12pSobolev p (neumannCyl (0 : Fin (n + 1)) T) U Ut Ux Uxx →
      IsW01pZero p (neumannCyl (0 : Fin (n + 1)) T) (Ux 0) →
      (∀ z ∉ St, U z = 0 ∧ Ut z = 0 ∧ (∀ i, Ux i z = 0) ∧ ∀ i j, Uxx i j z = 0) →
      ∃ (u ut : ℝ × (Fin (n + 1) → ℝ) → ℂ) (ux : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ)
        (uxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ)
        (gO : ℝ × (Fin (n + 1) → ℝ) → ℝ) (Rc : ℝ × (Fin (n + 1) → ℝ) → ℂ),
        IsW12pSobolev p (parabolicCyl Ω T) u ut ux uxx ∧
        IsW01pZero p (parabolicCyl Ω T) (obliqueOpB β γ u ux) ∧
        AEStronglyMeasurable gO (volume.restrict (parabolicCyl Ω T)) ∧ (∀ z, |gO z| ≤ BG) ∧
        MemLp Rc p (volume.restrict (parabolicCyl Ω T)) ∧
        (∀ᵐ z ∂(volume.restrict (parabolicCyl Ω T)), z ∉ latEnl r q → Rc z = 0) ∧
        eLpNorm Rc p (volume.restrict (parabolicCyl Ω T)) ≤
          ENNReal.ofReal (backCt (n + 1) p L₂ L Ka Kb B₁ M₂ H₂ K₂ * (Real.sqrt lam)⁻¹) *
            wNormH p (neumannCyl (0 : Fin (n + 1)) T) lam U Ut Ux Uxx ∧
        ∀ᵐ z ∂(volume.restrict (parabolicCyl Ω T)),
          obliqueOpL a b c lam u ut ux uxx z - (latInd r q z : ℂ) * h z =
            (neumannCyl (0 : Fin (n + 1)) T).indicator (fun y =>
              obliqueOpL
                (pushA (spA a' Ψ DΦ)
                  (DinvFam (straightenGlobD ψ V1 V' rs τ t₀ y₁)
                    (straightenGlob ψ V1 V' rs τ t₀ y₁))
                  (timeMap (straightenGlob ψ V1 V' rs τ t₀ y₁)))
                (pushB (spA a' Ψ DΦ) (spB a' b' Ψ DΦ) Φt'
                  (DinvFam (straightenGlobD ψ V1 V' rs τ t₀ y₁)
                    (straightenGlob ψ V1 V' rs τ t₀ y₁))
                  (timeMap (straightenGlob ψ V1 V' rs τ t₀ y₁)))
                (fun y => c' (spaceMap Ψ (timeMap (straightenGlob ψ V1 V' rs τ t₀ y₁) y)))
                lam U Ut Ux Uxx y -
              ((E.indicator (1 : ℝ × (Fin (n + 1) → ℝ) → ℝ) y : ℝ) : ℂ) *
                backDatum (parabolicCyl Ω T) E B h (invGauge ψg mc η) y)
              (timeMap (invFam (straightenGlob ψ V1 V' rs τ t₀ y₁)) (spaceMap Φ z)) *
              (gO z : ℂ) +
            Rc z := by
  intro U Ut Ux Uxx hU hB hUS
  set Φs := straightenGlob ψ V1 V' rs τ t₀ y₁ with hΦs
  set DΦs := straightenGlobD ψ V1 V' rs τ t₀ y₁ with hDΦs
  set g := invGauge ψg mc η with hg
  set Q := parabolicCyl Ω T
  have hQm : MeasurableSet Q := (isOpen_parabolicCyl_of hΩ T).measurableSet
  have hvan : ∀ y, timeMap (invFam Φs) y ∉ St →
      backW U g Φs y = 0 ∧ ∀ i, backWx U Ux g Φs DΦs i y = 0 :=
    fun y hy => backW_eq_zero_of hUS g Φs DΦs hy
  -- boundary half
  obtain ⟨-, -, -, hBu⟩ := backTransport_bdry hp1 hp T hs hρ hV1e hV'e hV1 hV' hmce hmc hθ hHm
    hLm hFB hGB hLG hψg hψgc hψg1 hη hηR hηk hη0 hψ hψc hψ1 hrs y₁ hfam hfamI hsurj hsign hU hB
    (fun z hz => (hgeo' z hz).imp_right (hvan z)) hΩ hΨ hΦ hDΦ hM hanti hWo hS hSW hΨΦ hloc
    hflat (fun t y hy => hvan _ (hsupp' t y hy)) hφ hφK hΛ hφX hφS
    (fun z hz i => (hcase z).elim (fun h1 => dX_eq_zero_of_eventuallyEq h1 i)
      fun h2 => absurd (hvan _ h2).1 hz)
  -- the W^{1,2}_p functions
  obtain ⟨hV, -⟩ := isW01pZero_invGauge_mul hmc hθ hHm hLm hψg hψgc hψg1 hη hηR hηk hη0 T
    hp1 hp hU hB
  have hw := IsW12pSobolev.comp_timeMap_neumannCyl hp1 hp hV hfamI hsign
  have hu := isW12pSobolev_reverse_flat hp1 hp hw hΦ hDΦ hM hanti (isOpen_parabolicCyl_of hΩ T)
    hWo hS hSW (fun t x hx hN => (hflat t x hx).2 hN) hφ hφS
  -- the operator half
  have hG : ∀ z, timeMap Φs (timeMap (invFam Φs) z) = z := fun z => Prod.ext rfl (hsurj z.1 z.2)
  have hΦc : Continuous Φ := continuous_iff_continuousAt.2 fun x => (hΦ x).continuousAt
  have hspc : Continuous (spaceMap Φ) := continuous_fst.prodMk (hΦc.comp continuous_snd)
  have hid := back_identity_ae hfamI hsign T hG (a := a) (a' := a') (b := b) (b' := b')
    (c := c) (c' := c') lam (Ψ := Ψ) (Φ := Φ) (DΦ := DΦ) (W := Wo) (φ := φ) (U := U) (Ut := Ut)
    (Ux := Ux) (Uxx := Uxx) (g := g) (gt := dT g) (gx := dX g)
    (gxx := fun i j => sliceDeriv (dX g i) j) hQm h hcoef hΨΦ
    (fun z hz hzW => (hflat z.1 z.2 hzW).2 hz) hBF hE hES (fun z _ _ => hcase z) hout hg0 hUS
  obtain ⟨hRm, hRb⟩ := memLp_backRc_le hfamI hsign hfam.measurable_timeMap T hp1 hp
    (fun y => c' (spaceMap Ψ y)) hlam hKa hKb hB₁ ham hbm haK hbK hU hgt hgx hgxx bgt bgx bgxx
    hΦc.measurable hanti hWo.measurableSet Q
  have hR0 : ∀ y ∉ St, gaugeComm (pushA (spA a' Ψ DΦ) (DinvFam DΦs Φs) (timeMap Φs))
      (pushB (spA a' Ψ DΦ) (spB a' b' Ψ DΦ) Φt' (DinvFam DΦs Φs) (timeMap Φs))
      (fun y => c' (spaceMap Ψ (timeMap Φs y))) lam U Ut Ux Uxx g (dT g) (dX g)
      (fun i j => sliceDeriv (dX g i) j) y = 0 := fun y hy => by
    obtain ⟨h0, ht, hx, hxx⟩ := hUS y hy
    exact gaugeComm_eq_zero_of h0 ht hx hxx
  refine ⟨_, _, _, _, fun z => g (timeMap (invFam Φs) (spaceMap Φ z)), _, hu, hBu,
    (hgc.comp (hfamI.continuous_timeMap.comp hspc)).aestronglyMeasurable, fun z => hgB _, hRm,
    (ae_restrict_mem hQm).mono fun z hz hzE =>
      backRc_eq_zero_of_notMem hsign T hR0 hFS z hz hzE, hRb, hid⟩

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The regulariser from per-box back-transport data

`locChartBody_of_backTransport` proves the one-box body `LocChartBody` of the chart transport
from flat data, a forward map and a back-transport with an error identity. This section packages
its hypotheses as one proposition per box, `BackTransportData` (`locChartBody_of_backData`),
states the chart interface in these terms, `ChartBackOn` (the quantifier structure of
`ChartTransportOn` with `BackTransportData` as the body; `chartTransportOn_of_back`), and
derives the provider's regulariser input from it (`exists_obliqueRegulariser_of_back`): for
`Ω` open with compact boundary and a finite open cover of `∂Ω` by sets carrying `ChartBackOn`,
there is `λ_E` such that `ObliqueRegulariser p (parabolicCyl Ω T) a b c β γ λ` holds for all `T`
and all `λ ≥ λ_E`.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.4–8.5 (partitions of unity, flattening the boundary and the regularizer).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal NNReal

variable {d : ℕ}

/-- **The hypotheses of `locChartBody_of_backTransport` for one box**, as one proposition. -/
def BackTransportData (p : ℝ≥0∞) (κ : ℝ) (k : Fin d) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (c : ℝ × (Fin d → ℝ) → ℝ) (β : Fin d → ℝ × (Fin d → ℝ) → ℝ) (γ : ℝ × (Fin d → ℝ) → ℝ)
    (CJ : ℝ≥0) (ε r Ka K Λ Ct : ℝ) (T : WithBot ℝ) (lam : ℝ) (q : ℤ × (Fin d → ℤ))
    (h : ℝ × (Fin d → ℝ) → ℂ) : Prop :=
  ∃ (T' : WithBot ℝ) (aF : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (bF : Fin d → ℝ × (Fin d → ℝ) → ℝ) (cF : ℝ × (Fin d → ℝ) → ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (E : Set (ℝ × (Fin d → ℝ))) (ρ₀ δ : ℝ)
    (h' : ℝ × (Fin d → ℝ) → ℂ) (F : ℝ × (Fin d → ℝ) → ℝ × (Fin d → ℝ)) (CF : ℝ≥0) (BG : ℝ),
    (IsCh4Coeff κ fun _ => A) ∧ MeasurableSet E ∧ E ⊆ neumannCyl k T' ∧ 0 < δ ∧
    (∀ e ∈ E, ‖e‖ ≤ ρ₀) ∧ flatLam d δ ≤ Λ ∧ 0 ≤ ε ∧
    (∀ z ∈ Metric.thickening (2 * δ) E, 0 < z.2 k → ∀ i j, |aF z i j - A i j| ≤ ε) ∧
    (∀ i j, AEStronglyMeasurable (fun z => aF z i j) (volume.restrict (neumannCyl k T'))) ∧
    (∀ i, AEStronglyMeasurable (bF i) (volume.restrict (neumannCyl k T'))) ∧
    AEStronglyMeasurable cF (volume.restrict (neumannCyl k T')) ∧
    (∀ᵐ z ∂(volume.restrict (neumannCyl k T')), ∀ i j, |aF z i j| ≤ Ka) ∧
    (∀ᵐ z ∂(volume.restrict (neumannCyl k T')), ∀ i, |bF i z| ≤ K) ∧
    (∀ᵐ z ∂(volume.restrict (neumannCyl k T')), |cF z| ≤ K) ∧
    MemLp h' p (volume.restrict (neumannCyl k T')) ∧
    eLpNorm (fun z => E.indicator (1 : ℝ × (Fin d → ℝ) → ℝ) z • h' z) p
        (volume.restrict (neumannCyl k T')) ≤
      (CJ : ℝ≥0∞) * eLpNorm (fun z => latInd r q z • h z) p
        (volume.restrict (parabolicCyl Ω T)) ∧
    0 ≤ BG ∧ ENNReal.ofReal BG * CF ≤ CJ ∧
    (∀ g : ℝ × (Fin d → ℝ) → ℂ,
      AEStronglyMeasurable g (volume.restrict (neumannCyl k T')) →
      AEStronglyMeasurable (fun z => (neumannCyl k T').indicator g (F z))
        (volume.restrict (parabolicCyl Ω T)) ∧
        eLpNorm (fun z => (neumannCyl k T').indicator g (F z)) p
          (volume.restrict (parabolicCyl Ω T)) ≤
          (CF : ℝ≥0∞) * eLpNorm g p (volume.restrict (neumannCyl k T'))) ∧
    (∀ z ∈ parabolicCyl Ω T, z ∉ latEnl r q → F z ∈ neumannCyl k T' →
      F z ∉ symThick k E (2 * δ)) ∧
    ∀ U Ut Ux Uxx, IsW12pSobolev p (neumannCyl k T') U Ut Ux Uxx →
      IsW01pZero p (neumannCyl k T') (Ux k) →
      (∀ z ∉ symThick k E (2 * δ), U z = 0 ∧ Ut z = 0 ∧ (∀ i, Ux i z = 0) ∧
        ∀ i j, Uxx i j z = 0) →
      ∃ (u ut : ℝ × (Fin d → ℝ) → ℂ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
        (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) (g : ℝ × (Fin d → ℝ) → ℝ)
        (Rc : ℝ × (Fin d → ℝ) → ℂ),
        IsW12pSobolev p (parabolicCyl Ω T) u ut ux uxx ∧
        IsW01pZero p (parabolicCyl Ω T) (obliqueOpB β γ u ux) ∧
        AEStronglyMeasurable g (volume.restrict (parabolicCyl Ω T)) ∧ (∀ z, |g z| ≤ BG) ∧
        MemLp Rc p (volume.restrict (parabolicCyl Ω T)) ∧
        (∀ᵐ z ∂(volume.restrict (parabolicCyl Ω T)), z ∉ latEnl r q → Rc z = 0) ∧
        eLpNorm Rc p (volume.restrict (parabolicCyl Ω T)) ≤
          ENNReal.ofReal (Ct * (Real.sqrt lam)⁻¹) * wNormH p (neumannCyl k T') lam U Ut Ux Uxx ∧
        ∀ᵐ z ∂(volume.restrict (parabolicCyl Ω T)),
          obliqueOpL a b c lam u ut ux uxx z - (latInd r q z : ℂ) * h z =
            (neumannCyl k T').indicator (fun y => obliqueOpL aF bF cF lam U Ut Ux Uxx y -
              ((E.indicator (1 : ℝ × (Fin d → ℝ) → ℝ) y : ℝ) : ℂ) * h' y) (F z) *
              (g z : ℂ) + Rc z

/-- **The one-box body from the back-transport data.** -/
theorem locChartBody_of_backData {p : ℝ≥0∞} (hp : 1 ≤ p) {κ : ℝ} {k : Fin d}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : Fin d → ℝ × (Fin d → ℝ) → ℝ}
    {c : ℝ × (Fin d → ℝ) → ℝ} {β : Fin d → ℝ × (Fin d → ℝ) → ℝ} {γ : ℝ × (Fin d → ℝ) → ℝ}
    {CJ : ℝ≥0} {ε r Ka K Λ Ct : ℝ} {T : WithBot ℝ} {lam : ℝ} {q : ℤ × (Fin d → ℤ)}
    {h : ℝ × (Fin d → ℝ) → ℂ}
    (H : BackTransportData p κ k Ω a b c β γ CJ ε r Ka K Λ Ct T lam q h) :
    LocChartBody p κ k Ω a b c β γ CJ ε r Ka K Λ Ct T lam q h := by
  obtain ⟨T', aF, bF, cF, A, E, ρ₀, δ, h', F, CF, BG, hA, hEm, hEN, hδ, hEρ, hΛ, hε, hosc, ham,
    hbm, hcm, haK, hbK, hcK, hh', hχ, hBG, hCJ, hcomp, hFS, hback⟩ := H
  exact locChartBody_of_backTransport hp hΩ T' aF bF cF A hA hEm hEN hδ hEρ hΛ hε hosc ham hbm
    hcm haK hbK hcK h' hh' hχ F hBG hCJ hcomp hFS hback

/-- **The chart interface in terms of back-transport data**: `ChartTransportOn` with
`BackTransportData` as the body of each box. -/
def ChartBackOn (p : ℝ≥0∞) (κ : ℝ) (k : Fin d) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (c : ℝ × (Fin d → ℝ) → ℝ) (β : Fin d → ℝ × (Fin d → ℝ) → ℝ) (γ : ℝ × (Fin d → ℝ) → ℝ)
    (W : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ CJ : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
    ∀ r : ℝ, 0 < r → r ≤ r₀ → ∃ Ka K Λ Ct : ℝ, 0 ≤ Ka ∧ 0 ≤ K ∧ 0 ≤ Λ ∧ 0 ≤ Ct ∧
      ∀ (T : WithBot ℝ) (lam : ℝ), 1 ≤ lam → ∀ q : ℤ × (Fin d → ℤ),
        (∃ x ∈ latSpBox r q, WithLp.toLp 2 x ∈ Ω) →
        (∃ x ∈ latSpBox r q, WithLp.toLp 2 x ∉ Ω) →
        (∀ y : Fin d → ℝ, (∃ x ∈ latSpBox r q, dist y x ≤ δ) → WithLp.toLp 2 y ∈ W) →
        ∀ h : ℝ × (Fin d → ℝ) → ℂ, MemLp h p (volume.restrict (parabolicCyl Ω T)) →
          BackTransportData p κ k Ω a b c β γ CJ ε r Ka K Λ Ct T lam q h

theorem chartTransportOn_of_back {p : ℝ≥0∞} (hp : 1 ≤ p) {κ : ℝ} {k : Fin d}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : Fin d → ℝ × (Fin d → ℝ) → ℝ}
    {c : ℝ × (Fin d → ℝ) → ℝ} {β : Fin d → ℝ × (Fin d → ℝ) → ℝ} {γ : ℝ × (Fin d → ℝ) → ℝ}
    {W : Set (EuclideanSpace ℝ (Fin d))} (H : ChartBackOn p κ k Ω a b c β γ W) :
    ChartTransportOn p κ k Ω a b c β γ W := by
  intro δ hδ
  obtain ⟨CJ, hCJ⟩ := H δ hδ
  refine ⟨CJ, fun ε hε => ?_⟩
  obtain ⟨r₀, hr₀, hr⟩ := hCJ ε hε
  refine ⟨r₀, hr₀, fun r hr0 hrr => ?_⟩
  obtain ⟨Ka, K, Λ, Ct, hKa, hK, hΛ, hCt, hbody⟩ := hr r hr0 hrr
  exact ⟨Ka, K, Λ, Ct, hKa, hK, hΛ, hCt, fun T lam hlam q h1 h2 h3 h hh =>
    locChartBody_of_backData hp hΩ (hbody T lam hlam q h1 h2 h3 h hh)⟩

/-- **The provider's regulariser input from per-chart back-transport data.** -/
theorem exists_obliqueRegulariser_of_back {n : ℕ} {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p < ∞) {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩ : IsOpen Ω)
    (hfr : IsCompact (frontier Ω)) {κ K θ : ℝ}
    (hκ : 0 < κ ∧ κ < 1) (hK : 0 ≤ K) (hθ : 0 < θ)
    (a : ℝ × (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (b : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ) (c : ℝ × (Fin (n + 1) → ℝ) → ℝ)
    (β : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ) (γ : ℝ × (Fin (n + 1) → ℝ) → ℝ)
    (ha_symm : ∀ z ∈ parabolicCyl Ω ⊥, ∀ i j, a z i j = a z j i)
    (ha_ell : ∀ z ∈ parabolicCyl Ω ⊥, ∀ ξ : Fin (n + 1) → ℝ,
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
    {κ' : ℝ} (hκ' : 0 < κ' ∧ κ' < 1) (k : Fin (n + 1))
    {ι : Type*} (s : Finset ι) {W : ι → Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hWo : ∀ o ∈ s, IsOpen (W o)) (hcov : frontier Ω ⊆ ⋃ o ∈ s, W o)
    (hch : ∀ o ∈ s, ChartBackOn p κ' k Ω a b c β γ (W o)) :
    ∃ lamE : ℝ, ∀ T : WithBot ℝ, ∀ lam : ℝ, lamE ≤ lam →
      ObliqueRegulariser p (parabolicCyl Ω T) a b c β γ lam :=
  exists_obliqueRegulariser_of_charts hp hp' hΩ hfr hκ hK hθ a b c β γ ha_symm ha_ell ha_uc
    hb_meas hb_bdd hc_meas hc_bdd hβ_lipx hβ_holt hβ_bdd hγ_lipx hγ_holt hγ_bdd hκ' k s hWo hcov
    fun o ho => chartTransportOn_of_back hp.le hΩ (hch o ho)

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The back-transport data of one boundary box

Packaging of `backTransport_of_chart` into `BackTransportData` (the per-box body of
`ChartBackOn`) for
the flat set `E = flatBoxSet B N r q` of the box (`B = spaceMap Ψ ∘ timeMap Φ̃`,
`N = neumannCyl 0 T`), the support set `S̃ = symThick 0 E (2δ)` and the forward map
`F = timeMap Φ̃⁻¹ ∘ spaceMap Φ`. Discharged here: `hBF` (from `Ψ ∘ Φ = id` and
`Φ̃ ∘ Φ̃⁻¹ = id`), `hE` (`indicator_flatBoxSet_eq`), `hES` (`E ⊆ S̃`), `hFS`
(`forward_notMem_symThick` on the chart part, `hout` off it), measurability and boundedness of
`E`, the change-of-variables bound `hcomp` (`eLpNorm_indicator_comp_forward_le`), the datum
bounds (`backDatum_bounds`) and the a.e. bounds of the flat coefficients (`abs_pushA_le`,
`abs_pushB_le`). The oscillation of the flat coefficient, the ellipticity of the frozen matrix
and the geometric hypotheses on `S̃` remain hypotheses.

* `norm_le_of_mem_flatBoxSet_comp`: the flat set of a box is bounded.
* **`backTransportData_of_chart`**.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §8.5 (flattening the boundary).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Metric ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
  ReactionDiffusionLib.ParabolicOblique.Flatten
open scoped ENNReal NNReal

variable {n : ℕ}

/-- **The flat set of a box is bounded**: for `B = spaceMap Ψ ∘ timeMap Φ̃` with `Φ̃` a
`C^{1,1}` family (antilipschitz `L₁`, `H₁`-Lipschitz in `t`) and `Ψ` `L_Ψ`-antilipschitz. -/
theorem norm_le_of_mem_flatBoxSet_comp {d : ℕ} {Φs Φt : ℝ → (Fin d → ℝ) → Fin d → ℝ}
    {DΦs : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {K₁ L₁ : ℝ≥0} {M₁ H₁ : ℝ}
    (hfam : IsC11Family Φs DΦs Φt K₁ L₁ M₁ H₁) {Ψ : (Fin d → ℝ) → Fin d → ℝ} {LΨ : ℝ≥0}
    (hΨ : AntilipschitzWith LΨ Ψ) {N : Set (ℝ × (Fin d → ℝ))} {r : ℝ} (hr : 0 < r)
    {q : ℤ × (Fin d → ℤ)} {e : ℝ × (Fin d → ℝ)}
    (he : e ∈ flatBoxSet (fun y => spaceMap Ψ (timeMap Φs y)) N r q) :
    ‖e‖ ≤ r * latBoxRad q + L₁ * (LΨ * (r * latBoxRad q + ‖Ψ 0‖) + ‖Φs 0 0‖ +
      H₁ * (r * latBoxRad q)) := by
  have hB : spaceMap Ψ (timeMap Φs e) ∈ latBox r q := he.2
  have hBn := norm_le_of_mem_latBox hr hB
  set R := r * latBoxRad q with hR
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hBn
  have ht : |e.1| ≤ R := by
    have := norm_fst_le (spaceMap Ψ (timeMap Φs e))
    simp only [spaceMap, timeMap, Real.norm_eq_abs] at this
    exact this.trans hBn
  have hx : ‖Ψ (Φs e.1 e.2)‖ ≤ R := by
    have := norm_snd_le (spaceMap Ψ (timeMap Φs e))
    simp only [spaceMap, timeMap] at this
    exact this.trans hBn
  have hH := hfam.H_nonneg
  have h1 : ‖Φs e.1 e.2‖ ≤ LΨ * (R + ‖Ψ 0‖) := by
    have := hΨ.le_mul_dist (Φs e.1 e.2) 0
    rw [dist_zero_right] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ LΨ.2)
    exact (dist_le_norm_add_norm _ _).trans (by gcongr)
  have h2 : ‖Φs e.1 0‖ ≤ ‖Φs 0 0‖ + H₁ * R := by
    have := hfam.lip_time e.1 0 0
    rw [sub_zero] at this
    calc ‖Φs e.1 0‖ ≤ ‖Φs 0 0‖ + ‖Φs e.1 0 - Φs 0 0‖ := norm_le_insert' _ _
      _ ≤ ‖Φs 0 0‖ + H₁ * R := by gcongr; exact this.trans (by gcongr)
  have h3 : ‖e.2‖ ≤ L₁ * (LΨ * (R + ‖Ψ 0‖) + ‖Φs 0 0‖ + H₁ * R) := by
    have := (hfam.antilipschitz e.1).le_mul_dist e.2 0
    rw [dist_zero_right] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ L₁.2)
    refine (dist_le_norm_add_norm _ _).trans ?_
    linarith
  have hL : 0 ≤ (L₁ : ℝ) * (LΨ * (R + ‖Ψ 0‖) + ‖Φs 0 0‖ + H₁ * R) := by positivity
  rw [Prod.norm_def, Real.norm_eq_abs]
  exact max_le (by linarith) (by linarith)

/-- **The back-transport data of one boundary box.** All hypotheses of `backTransport_of_chart`
except `hBF`, `hE`, `hES`, `hFS` (discharged), for `E = flatBoxSet B N r q`,
`S̃ = symThick 0 E (2δ)`, plus the flat-side inputs: the frozen matrix `A` (`hA`), the
oscillation `hosc`, the bounds `hKaF`, `hKF`, `hcK`, the bound `B_inv` of the inverse gauge on
`E`, the constant `CJ` (`hCJ₁`, `hCJ₂`) and the scale `δ` with `2δL_B ≤ r`. -/
theorem backTransportData_of_chart {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) (T : WithBot ℝ)
    {a a' : ℝ × (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {b b' : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ} {c c' : ℝ × (Fin (n + 1) → ℝ) → ℝ}
    {β : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ} {γ : ℝ × (Fin (n + 1) → ℝ) → ℝ}
    {lam : ℝ} (hlam : 1 ≤ lam)
    {Ψ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {DΨ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)}
    {s : ℝ} (hs : s * s = 1) {y₀ : Fin (n + 1) → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    {V1 : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {V' : Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hV1e : V1 = chartV1 (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ ρ)
    (hV'e : V' = chartV' (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ ρ)
    {θ KV LV HV : ℝ} (hV1 : IsBoundaryCoeff θ KV LV HV V1)
    (hV' : ∀ j, IsBoundaryCoeff θ KV LV HV (V' j))
    {mc : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hmce : mc = chartM γ Ψ s y₀ ρ) {Km Lm Hm : ℝ}
    (hmc : IsBoundaryCoeff θ Km Lm Hm mc) (hθ : 1 / 2 < θ) (hHm : 0 ≤ Hm) (hLm : 0 ≤ Lm)
    {KG LG HG : ℝ}
    (hFB : ∀ i, IsBoundaryCoeff θ KG LG HG (globCoeff (flatCoeff β Ψ DΨ i) y₀ ρ))
    (hGB : IsBoundaryCoeff θ KG LG HG (globCoeff (fun z => γ (spaceMap Ψ z)) y₀ ρ))
    (hLG : 0 ≤ LG)
    {ψg : ℝ × (Fin n → ℝ) → ℝ} (hψg : ContDiff ℝ 2 ψg) (hψgc : HasCompactSupport ψg)
    (hψg1 : ∫ q, ψg q = 1) {η : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hη : ContDiff ℝ 2 η) {R : ℝ}
    (hηR : ∀ z, R < ‖z‖ → η z = 0) (hηk : ∀ z, 1 ≤ |z.2 0| → η z = 0)
    (hη0 : ∀ t (x : Fin (n + 1) → ℝ), x 0 = 0 → dX η 0 (t, x) = 0)
    {ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hψ1 : ∫ q, ψ q = 1) {rs τ t₀ : ℝ} (hrs : 0 < rs) (y₁ : EuclideanSpace ℝ (Fin n))
    {Φt Φt' : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ} {K₁ L₁ K₂ L₂ : ℝ≥0} {M₁ H₁ M₂ H₂ : ℝ}
    (hfam : IsC11Family (straightenGlob ψ V1 V' rs τ t₀ y₁)
      (straightenGlobD ψ V1 V' rs τ t₀ y₁) Φt K₁ L₁ M₁ H₁)
    (hfamI : IsC11Family (invFam (straightenGlob ψ V1 V' rs τ t₀ y₁))
      (DinvFam (straightenGlobD ψ V1 V' rs τ t₀ y₁) (straightenGlob ψ V1 V' rs τ t₀ y₁))
      Φt' K₂ L₂ M₂ H₂)
    (hsurj : ∀ t y, straightenGlob ψ V1 V' rs τ t₀ y₁ t
      (invFam (straightenGlob ψ V1 V' rs τ t₀ y₁) t y) = y)
    (hsign : ∀ t y, 0 < invFam (straightenGlob ψ V1 V' rs τ t₀ y₁) t y 0 ↔ 0 < y 0)
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩ : IsOpen Ω)
    {Φ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {DΦ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)}
    {K L : ℝ≥0} {M : ℝ} (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y) (hΦ : ∀ x, HasFDerivAt Φ (DΦ x) x)
    (hDΦ : LipschitzWith K DΦ) (hM : ∀ x, ‖DΦ x‖ ≤ M) (hanti : AntilipschitzWith L Φ)
    {Wo S : Set (Fin (n + 1) → ℝ)} (hWo : IsOpen Wo) (hS : IsCompact S) (hSW : S ⊆ Wo)
    (hΨΦ : ∀ x ∈ Wo, Ψ (Φ x) = x) (hloc : ∀ x ∈ Wo, ∀ᶠ y in 𝓝 (Φ x), Φ (Ψ y) = y)
    (hflat : ∀ t, ∀ x ∈ Wo, (t, Φ x) ∈ neumannCyl 0 T ↔ (t, x) ∈ parabolicCyl Ω T)
    {φ : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hφ : IsC2Bdd φ) {Kφ Λφ : ℝ} (hφK : ∀ z, |φ z| ≤ Kφ)
    (hΛφ : 0 ≤ Λφ) (hφX : ∀ i z, |dX φ i z| ≤ Λφ) (hφS : ∀ z, z.2 ∉ S → φ z = 0)
    (hΨm : Measurable Ψ) {KΨ LΨ : ℝ≥0} (hΨlip : LipschitzWith KΨ Ψ)
    (hΨanti : AntilipschitzWith LΨ Ψ)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hδr : 2 * δ * max 1 (KΨ * (M₁ + H₁)) ≤ r)
    {q : ℤ × (Fin (n + 1) → ℤ)} {E St : Set (ℝ × (Fin (n + 1) → ℝ))}
    (hEe : E = flatBoxSet (fun y => spaceMap Ψ (timeMap (straightenGlob ψ V1 V' rs τ t₀ y₁) y))
      (neumannCyl (0 : Fin (n + 1)) T) r q)
    (hSte : St = symThick 0 E (2 * δ))
    (hgeo' : ∀ z ∈ neumannCyl (0 : Fin (n + 1)) T,
      ((|z.1 - t₀| ≤ τ ∧ dist (Function.update z.2 0 0) (finBdry y₁) < rs) ∧
          Function.update z.2 0 0 ∈ closedBall y₀ ρ ∧ z.2 ∈ closedBall y₀ ρ) ∨
        timeMap (invFam (straightenGlob ψ V1 V' rs τ t₀ y₁)) z ∉ St)
    (hsupp' : ∀ t y, y ∉ S →
      timeMap (invFam (straightenGlob ψ V1 V' rs τ t₀ y₁)) (t, Φ y) ∉ St)
    (hcase : ∀ z, (φ =ᶠ[𝓝 z] fun _ => 1) ∨
      timeMap (invFam (straightenGlob ψ V1 V' rs τ t₀ y₁)) (spaceMap Φ z) ∉ St)
    (hout : ∀ z ∈ parabolicCyl Ω T, z.2 ∉ Wo → latInd r q z = 0 ∧
      timeMap (invFam (straightenGlob ψ V1 V' rs τ t₀ y₁)) (spaceMap Φ z) ∉ St)
    (hcoef : ∀ᵐ z ∂(volume.restrict (parabolicCyl Ω T)),
      a z = a' z ∧ (∀ i, b i z = b' i z) ∧ c z = c' z)
    {Ka Kb : ℝ} (hKa : 0 ≤ Ka) (hKb : 0 ≤ Kb)
    (ham : ∀ i j, Measurable fun z => spA a' Ψ DΦ z i j)
    (hbm : ∀ i, Measurable (spB a' b' Ψ DΦ i)) (haK : ∀ z i j, |spA a' Ψ DΦ z i j| ≤ Ka)
    (hbK : ∀ z i, |spB a' b' Ψ DΦ i z| ≤ Kb) (hcm : Measurable c')
    {KaF KF : ℝ} (hKaF : ((n + 1 : ℕ) : ℝ) * (n + 1 : ℕ) * (Ka * M₂ ^ 2) ≤ KaF)
    (hKF : H₂ + ((n + 1 : ℕ) : ℝ) * (n + 1 : ℕ) * (Ka * K₂) + (n + 1 : ℕ) * (Kb * M₂) ≤ KF)
    (hcK : ∀ z, |c' z| ≤ KF)
    {BG B₁ : ℝ} (hB₁ : 0 ≤ B₁) (hgc : Continuous (invGauge ψg mc η))
    (hgB : ∀ y, |invGauge ψg mc η y| ≤ BG)
    (hgt : Measurable (dT (invGauge ψg mc η)))
    (hgx : ∀ i, Measurable (dX (invGauge ψg mc η) i))
    (hgxx : ∀ i j, Measurable (sliceDeriv (dX (invGauge ψg mc η) i) j))
    (bgt : ∀ z, |dT (invGauge ψg mc η) z| ≤ B₁)
    (bgx : ∀ i z, |dX (invGauge ψg mc η) i z| ≤ B₁)
    (bgxx : ∀ i j z, |sliceDeriv (dX (invGauge ψg mc η) i) j z| ≤ B₁)
    (hg0 : ∀ y ∈ E, invGauge ψg mc η y ≠ 0) {Binv : ℝ≥0}
    (hginv : ∀ y ∈ E, |(invGauge ψg mc η y)⁻¹| ≤ Binv)
    {κ' ε : ℝ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : IsCh4Coeff κ' fun _ => A)
    (hε : 0 ≤ ε)
    (hosc : ∀ z ∈ thickening (2 * δ) E, 0 < z.2 0 → ∀ i j,
      |pushA (spA a' Ψ DΦ)
          (DinvFam (straightenGlobD ψ V1 V' rs τ t₀ y₁) (straightenGlob ψ V1 V' rs τ t₀ y₁))
          (timeMap (straightenGlob ψ V1 V' rs τ t₀ y₁)) z i j - A i j| ≤ ε)
    {Λ : ℝ} (hΛ : flatLam (n + 1) δ ≤ Λ) {CJ : ℝ≥0}
    (hCJ₁ : (Binv : ℝ≥0∞) * (((L₁ : ℝ≥0∞) ^ ((n + 1 : ℕ) : ℝ)) ^ (1 / p).toReal *
      ((LΨ : ℝ≥0∞) ^ ((n + 1 : ℕ) : ℝ)) ^ (1 / p).toReal) ≤ CJ)
    (hCJ₂ : ENNReal.ofReal BG * (forwardConst (n + 1) p L₂ L : ℝ≥0∞) ≤ CJ)
    (h : ℝ × (Fin (n + 1) → ℝ) → ℂ) (hh : MemLp h p (volume.restrict (parabolicCyl Ω T))) :
    BackTransportData p κ' (0 : Fin (n + 1)) Ω a b c β γ CJ ε r KaF KF Λ
      (backCt (n + 1) p L₂ L Ka Kb B₁ M₂ H₂ K₂) T lam q h := by
  set Φs := straightenGlob ψ V1 V' rs τ t₀ y₁ with hΦs
  set DΦs := straightenGlobD ψ V1 V' rs τ t₀ y₁ with hDΦs
  set g := invGauge ψg mc η with hg
  set N := neumannCyl (0 : Fin (n + 1)) T with hN
  set Q := parabolicCyl Ω T with hQ
  set B : ℝ × (Fin (n + 1) → ℝ) → ℝ × (Fin (n + 1) → ℝ) :=
    fun y => spaceMap Ψ (timeMap Φs y) with hBdef
  set F : ℝ × (Fin (n + 1) → ℝ) → ℝ × (Fin (n + 1) → ℝ) :=
    fun z => timeMap (invFam Φs) (spaceMap Φ z) with hFdef
  have hQm : MeasurableSet Q := (isOpen_parabolicCyl_of hΩ T).measurableSet
  have hNm : MeasurableSet N := measurableSet_neumannCyl 0 T
  have hBm : Measurable B := (measurable_spaceMap hΨm).comp hfam.measurable_timeMap
  have hEm : MeasurableSet E := by rw [hEe]; exact measurableSet_flatBoxSet hBm hNm r q
  have hEN : E ⊆ N := by rw [hEe]; exact flatBoxSet_subset B N r q
  have hES : E ⊆ St := by
    rw [hSte]
    intro e he
    exact self_subset_thickening (by positivity) _ (Or.inl he)
  have hE : ∀ y ∈ N, E.indicator (1 : ℝ × (Fin (n + 1) → ℝ) → ℝ) y = latInd r q (B y) := by
    intro y hy
    rw [hEe]
    exact indicator_flatBoxSet_eq hy
  have hBF : ∀ z ∈ Q, z.2 ∈ Wo → B (F z) = z := by
    intro z _ hzW
    simp only [hBdef, hFdef, spaceMap, timeMap]
    rw [hsurj, hΨΦ _ hzW]
  have hLB : ∀ y y', dist (B y) (B y') ≤ max 1 (KΨ * (M₁ + H₁)) * dist y y' :=
    fun y y' => dist_spaceMap_timeMap_le hfam hΨlip y y'
  have hFS : ∀ z ∈ Q, z ∉ latEnl r q → F z ∈ N → F z ∉ St := by
    intro z hz hzE hFN
    by_cases hzW : z.2 ∈ Wo
    · have key := forward_notMem_symThick (F := F) hLB
        ((zero_le_one).trans (le_max_left _ _)) 0 T hr hδr q
        (Q := {z ∈ Q | z.2 ∈ Wo}) (fun z hz _ => hBF z hz.1 hz.2) z ⟨hz, hzW⟩ hzE hFN
      rw [hSte, hEe]
      exact key
    · exact (hout z hz hzW).2
  have hgm : Measurable g := hgc.measurable
  obtain ⟨hh'm, hχ⟩ := backDatum_bounds hfam hΨm hΨanti hQm hp hh hEm hEN hgm hginv hE hCJ₁
  have hG : ∀ z, timeMap Φs (timeMap (invFam Φs) z) = z := fun z => Prod.ext rfl (hsurj z.1 z.2)
  have hGm : Measurable (timeMap Φs) := hfam.measurable_timeMap
  have hBG : 0 ≤ BG := (abs_nonneg _).trans (hgB 0)
  have hback := backTransport_of_chart hp1 hp T hlam hs hρ hV1e hV'e hV1 hV' hmce hmc hθ hHm hLm
    hFB hGB
    hLG hψg hψgc hψg1 hη hηR hηk hη0 hψ hψc hψ1 hrs y₁ hfam hfamI hsurj hsign hΩ hΨ hΦ hDΦ hM
    hanti hWo hS hSW hΨΦ hloc hflat hφ hφK hΛφ hφX hφS hgeo' hsupp' hcase hcoef hKa hKb ham hbm
    haK hbK hB₁ hgc hgB hgt hgx hgxx bgt bgx bgxx h hBF hE hES hout hg0
    (fun z hz hzE hFN => hFS z hz hzE hFN)
  rw [hSte] at hback
  have hΦm : Measurable Φ :=
    (continuous_iff_continuousAt.2 fun x => (hΦ x).continuousAt).measurable
  refine ⟨T, pushA (spA a' Ψ DΦ) (DinvFam DΦs Φs) (timeMap Φs),
    fun i => pushB (spA a' Ψ DΦ) (spB a' b' Ψ DΦ) Φt' (DinvFam DΦs Φs) (timeMap Φs) i,
    fun y => c' (spaceMap Ψ (timeMap Φs y)), A, E,
    r * latBoxRad q + L₁ * (LΨ * (r * latBoxRad q + ‖Ψ 0‖) + ‖Φs 0 0‖ + H₁ * (r * latBoxRad q)),
    δ, backDatum Q E B h g, F, forwardConst (n + 1) p L₂ L, BG, hA, hEm, hEN, hδ, ?_, hΛ, hε,
    hosc, ?_, ?_, ?_, ?_, ?_, ?_, hh'm, hχ, hBG, hCJ₂, ?_, ?_, ?_⟩
  · intro e he
    rw [hEe] at he
    exact norm_le_of_mem_flatBoxSet_comp hfam hΨanti hr he
  · exact fun i j => (measurable_pushA hfamI ham hGm i j).aestronglyMeasurable
  · exact fun i => (measurable_pushB hfamI ham hbm hGm i).aestronglyMeasurable
  · exact (hcm.comp ((measurable_spaceMap hΨm).comp hGm)).aestronglyMeasurable
  · exact Eventually.of_forall fun y i j =>
      (abs_pushA_le hfamI (fun i j => haK _ i j) i j).trans hKaF
  · exact Eventually.of_forall fun y i =>
      (abs_pushB_le hfamI (fun i j => haK _ i j) (fun i => hbK _ i) i).trans hKF
  · exact Eventually.of_forall fun y => hcK _
  · intro g' hg'
    exact eLpNorm_indicator_comp_forward_le hfamI hΦm hanti hNm Q hp hg'
  · intro z hz hzE hFN
    have := hFS z hz hzE hFN
    rwa [hSte] at this
  · exact hback

end ReactionDiffusionLib.ParabolicOblique.Assembly

end
