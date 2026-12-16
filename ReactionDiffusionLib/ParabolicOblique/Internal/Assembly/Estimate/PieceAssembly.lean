/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.IsCh4Coeff
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Cutoffs
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Solvability
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Localisation
public import ReactionDiffusionLib.ParabolicOblique.ParabolicCyl

/-!
# The a-priori estimate from piece estimates

Local norms, the interface of the pieces, and the global a-priori estimate on `Q_T` from
estimates of the localised pieces and a cut-off family.

Sections, in dependency order (each keeps its own docstring, `open`s and
`variable`s):

* Measurability of `Lu` from the coefficient hypotheses
* Local norms and the interface of the boundary pieces
* Ingredients of the interior pieces
* The global a-priori estimate from estimates of the localised pieces
* The a-priori estimate on `Q_T` from piece estimates and a cut-off family

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008.
-/

/-!
## Measurability of `Lu` from the coefficient hypotheses

For `Ω` open, `a` uniformly continuous on `ℝ × Ω` and `b`, `c` a.e.-measurable on `ℝ × Ω`
(the hypotheses `ha_uc`, `hb_meas`, `hc_meas` of the target theorem), the function
`Lu = u_t + a^{ij} D_{ij} u + b^i D_i u + c u − λ u` is a.e.-strongly measurable on every
`Q ⊆ ℝ × Ω` for `u ∈ W^{1,2}_p(Q)` (`aestronglyMeasurable_opL_of_frozen`). This is the
measurability input `hLm` of the assembly of the a-priori estimate.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §2.1 (the spaces `W^{1,2}_p`).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {d : ℕ}

/-- **`Lu` is a.e.-strongly measurable** on every `Q ⊆ ℝ × Ω`, from the coefficient hypotheses
of the target theorem. -/
theorem aestronglyMeasurable_opL_of_frozen {p : ℝ≥0∞} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) {a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : Fin d → ℝ × (Fin d → ℝ) → ℝ} {c : ℝ × (Fin d → ℝ) → ℝ}
    (ha_uc : ∀ i j, UniformContinuousOn (fun z => a z i j) (parabolicCyl Ω ⊥))
    (hb_meas : ∀ i, AEMeasurable (b i) (volume.restrict (parabolicCyl Ω ⊥)))
    (hc_meas : AEMeasurable c (volume.restrict (parabolicCyl Ω ⊥)))
    {Q : Set (ℝ × (Fin d → ℝ))} (hQ : Q ⊆ parabolicCyl Ω ⊥) (lam : ℝ)
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} (hW : IsW12pSobolev p Q u ut ux uxx) :
    AEStronglyMeasurable (fun z => ut z + ∑ i, ∑ j, (a z i j : ℂ) * uxx i j z +
      ∑ i, (b i z : ℂ) * ux i z + (c z : ℂ) * u z - (lam : ℂ) * u z) (volume.restrict Q) := by
  have hS : MeasurableSet (parabolicCyl Ω ⊥) := measurableSet_parabolicCyl_bot_of_isOpen hΩ
  have hac : volume.restrict Q ≪ volume.restrict (parabolicCyl Ω ⊥) :=
    Measure.absolutelyContinuous_of_le (Measure.restrict_mono hQ le_rfl)
  have hR : ∀ {f : ℝ × (Fin d → ℝ) → ℝ}, AEStronglyMeasurable f (volume.restrict Q) →
      AEStronglyMeasurable (fun z => (f z : ℂ)) (volume.restrict Q) :=
    fun h => Complex.continuous_ofReal.comp_aestronglyMeasurable h
  have ha : ∀ i j, AEStronglyMeasurable (fun z => a z i j) (volume.restrict Q) := fun i j =>
    ((ha_uc i j).continuousOn.aestronglyMeasurable hS).mono_ac hac
  have hb : ∀ i, AEStronglyMeasurable (b i) (volume.restrict Q) := fun i =>
    (hb_meas i).aestronglyMeasurable.mono_ac hac
  have hc : AEStronglyMeasurable c (volume.restrict Q) :=
    hc_meas.aestronglyMeasurable.mono_ac hac
  have hu := hW.1.aestronglyMeasurable
  have hut := hW.2.1.aestronglyMeasurable
  have hux := fun i => (hW.2.2.1 i).aestronglyMeasurable
  have huxx := fun i j => (hW.2.2.2.1 i j).aestronglyMeasurable
  have h2 : AEStronglyMeasurable (fun z => ∑ i, ∑ j, (a z i j : ℂ) * uxx i j z)
      (volume.restrict Q) :=
    Finset.univ.aestronglyMeasurable_fun_sum fun i _ =>
      Finset.univ.aestronglyMeasurable_fun_sum fun j _ => (hR (ha i j)).mul (huxx i j)
  have h1 : AEStronglyMeasurable (fun z => ∑ i, (b i z : ℂ) * ux i z) (volume.restrict Q) :=
    Finset.univ.aestronglyMeasurable_fun_sum fun i _ => (hR (hb i)).mul (hux i)
  exact (((hut.add h2).add h1).add ((hR hc).mul hu)).sub (aestronglyMeasurable_const.mul hu)

end ReactionDiffusionLib.ParabolicOblique.Assembly
end

/-!
## Local norms and the interface of the boundary pieces

For a weight `χ` (in practice the indicator of a box `S`) we write, in `L_p(Q)`,
* `wLoc χ u = ‖χ u_t‖ + ‖χ |D²u|‖ + √λ ‖χ |Du|‖ + λ ‖χ u‖`,
* `gLoc χ g = ‖χ |Dg|‖ + √λ ‖χ g‖ + λ^{-1/2} ‖χ g_t‖`,
* `opLoc χ u = ‖χ Lu‖`, `Lu = u_t + a^{ij} D_{ij} u + b^i D_i u + c u − λ u`.

These are the local quantities of the localisation argument (GSM 96, §§8.3–8.5): the piece
estimates bound the norm of `φ u` by them, and bounded overlap of the weights sums them up.

`BoundaryPieceBound p Ω W a b c β γ` is the estimate of the pieces whose support lies over a
chart neighbourhood `W`: there is `N_b` such that for every `ε > 0` there is a scale `r > 0`
such that for every derivative bound `Λ` and every `c₀ ≥ 0` there is `C_b` such that for every
box `S ⊆ [t₀ − r, t₀ + r] × B_∞(y₀, r)` over `W`, every `C²` cut-off `φ` with `|φ| ≤ c₀ 1_S` and
`|∂_tφ|, |Dφ|, |D²φ| ≤ Λ 1_S`, every `T`, every `λ ≥ max(1, C_b)` and every `u ∈ W^{1,2}_p(Q_T)`
with `Bu − g ∈ W̊^{0,1}_p(Q_T)` for some `g ∈ G(Q_T)`:
`‖φ u‖_{W,λ} ≤ N_b c₀ (opLoc 1_S u + gLoc 1_S g) + N_b c₀ (ε + C_b λ^{-1/2}) wLoc 1_S u
  + C_b lowLoc 1_S u`.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (localisation, flattening, freezing and absorption; elliptic case).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The local four-term quantity `‖χ u_t‖ + ‖χ |D²u|‖ + √λ ‖χ |Du|‖ + λ ‖χ u‖`. -/
noncomputable def wLoc (p : ℝ≥0∞) (Q : Set (ℝ × (Fin d → ℝ))) (lam : ℝ)
    (χ : ℝ × (Fin d → ℝ) → ℝ) (u ut : ℝ × (Fin d → ℝ) → ℂ)
    (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ) (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) :
    ℝ≥0∞ :=
  eLpNorm (fun z => χ z • ut z) p (volume.restrict Q) +
    eLpNorm (fun z => χ z • hessNorm uxx z) p (volume.restrict Q) +
    ENNReal.ofReal (Real.sqrt lam) * eLpNorm (fun z => χ z • gradNorm ux z) p (volume.restrict Q) +
    ENNReal.ofReal lam * eLpNorm (fun z => χ z • u z) p (volume.restrict Q)

/-- The local `G`-quantity `‖χ |Dg|‖ + √λ ‖χ g‖ + λ^{-1/2} ‖χ g_t‖`. -/
noncomputable def gLoc (p : ℝ≥0∞) (Q : Set (ℝ × (Fin d → ℝ))) (lam : ℝ)
    (χ : ℝ × (Fin d → ℝ) → ℝ) (g gt : ℝ × (Fin d → ℝ) → ℂ)
    (gx : Fin d → ℝ × (Fin d → ℝ) → ℂ) : ℝ≥0∞ :=
  eLpNorm (fun z => χ z • gradNorm gx z) p (volume.restrict Q) +
    ENNReal.ofReal (Real.sqrt lam) * eLpNorm (fun z => χ z • g z) p (volume.restrict Q) +
    ENNReal.ofReal (Real.sqrt lam)⁻¹ * eLpNorm (fun z => χ z • gt z) p (volume.restrict Q)

/-- The local operator quantity `‖χ Lu‖`, `Lu` written as in the target equation. -/
noncomputable def opLoc (p : ℝ≥0∞) (Q : Set (ℝ × (Fin d → ℝ))) (lam : ℝ)
    (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (c : ℝ × (Fin d → ℝ) → ℝ) (χ : ℝ × (Fin d → ℝ) → ℝ) (u ut : ℝ × (Fin d → ℝ) → ℂ)
    (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ) (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) :
    ℝ≥0∞ :=
  eLpNorm (fun z => χ z • (ut z + ∑ i, ∑ j, (a z i j : ℂ) * uxx i j z +
      ∑ i, (b i z : ℂ) * ux i z + (c z : ℂ) * u z - (lam : ℂ) * u z)) p (volume.restrict Q)

/-- The four-term norm of `φ u` with the Leibniz derivatives. -/
noncomputable def wCut (p : ℝ≥0∞) (Q : Set (ℝ × (Fin d → ℝ))) (lam : ℝ)
    (φ : ℝ × (Fin d → ℝ) → ℝ) (u ut : ℝ × (Fin d → ℝ) → ℂ)
    (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ) (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) :
    ℝ≥0∞ :=
  wNormH p Q lam (fun z => u z * (φ z : ℂ))
    (fun z => ut z * (φ z : ℂ) + u z * (dT φ z : ℂ))
    (fun i z => ux i z * (φ z : ℂ) + u z * (dX φ i z : ℂ))
    (fun i k z => uxx i k z * (φ z : ℂ) + ux i z * (dX φ k z : ℂ) +
      (ux k z * (dX φ i z : ℂ) + u z * (dXX φ i k z : ℂ)))

/-- A box of radius `r` around `(t₀, y₀)` (sup-distance in space) lying over `W`. -/
def IsBoxOver (W : Set (EuclideanSpace ℝ (Fin d))) (r : ℝ) (S : Set (ℝ × (Fin d → ℝ))) :
    Prop :=
  ∃ (t₀ : ℝ) (y₀ : Fin d → ℝ), MeasurableSet S ∧
    ∀ z ∈ S, |z.1 - t₀| ≤ r ∧ dist z.2 y₀ ≤ r ∧ WithLp.toLp 2 z.2 ∈ W

/-- `φ` is a `C²` cut-off with `|φ| ≤ c₀ 1_S` and all derivatives bounded by `Λ 1_S`. -/
def IsCutOn (S : Set (ℝ × (Fin d → ℝ))) (c₀ Λ : ℝ) (φ : ℝ × (Fin d → ℝ) → ℝ) : Prop :=
  IsC2Bdd φ ∧ ∀ z, |φ z| ≤ c₀ * S.indicator 1 z ∧ |dT φ z| ≤ Λ * S.indicator 1 z ∧
    (∀ i, |dX φ i z| ≤ Λ * S.indicator 1 z) ∧ ∀ i k, |dXX φ i k z| ≤ Λ * S.indicator 1 z

/-- **Piece estimate for the boxes admitted by `Adm`** (`Adm r S`: `S` is an admissible box
at scale `r`). See the section docstring. -/
def PieceBoundOn (p : ℝ≥0∞) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (c : ℝ × (Fin d → ℝ) → ℝ) (β : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (γ : ℝ × (Fin d → ℝ) → ℝ) (Adm : ℝ → Set (ℝ × (Fin d → ℝ)) → Prop) : Prop :=
  ∃ Nb : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ Λ : ℝ, 0 ≤ Λ → ∀ c₀ : ℝ, 0 ≤ c₀ →
    ∃ Cb : ℝ≥0, ∀ (S : Set (ℝ × (Fin d → ℝ))), Adm r S →
      ∀ φ : ℝ × (Fin d → ℝ) → ℝ, IsCutOn S c₀ Λ φ →
      ∀ (T : WithBot ℝ) (lam : ℝ), 1 ≤ lam → (Cb : ℝ) ≤ lam →
      ∀ u ut ux uxx, IsW12pSobolev p (parabolicCyl Ω T) u ut ux uxx →
      ∀ g gt gx, IsLiftClassG p (parabolicCyl Ω T) g gt gx →
      IsW01pZero p (parabolicCyl Ω T)
        (fun z => ∑ i, (β i z : ℂ) * ux i z + (γ z : ℂ) * u z - g z) →
      wCut p (parabolicCyl Ω T) lam φ u ut ux uxx ≤
        (Nb : ℝ≥0∞) * ENNReal.ofReal c₀ *
            (opLoc p (parabolicCyl Ω T) lam a b c (S.indicator 1) u ut ux uxx +
              gLoc p (parabolicCyl Ω T) lam (S.indicator 1) g gt gx) +
          (Nb : ℝ≥0∞) * ENNReal.ofReal c₀ * ENNReal.ofReal (ε + Cb * (Real.sqrt lam)⁻¹) *
            wLoc p (parabolicCyl Ω T) lam (S.indicator 1) u ut ux uxx +
          (Cb : ℝ≥0∞) * lowLoc p (parabolicCyl Ω T) lam (S.indicator 1) u ux

/-- **Interface of the boundary pieces**: the piece estimate for the boxes of radius `r` over a
chart neighbourhood `W` (to be supplied for each flattening chart neighbourhood). -/
def BoundaryPieceBound (p : ℝ≥0∞) (Ω W : Set (EuclideanSpace ℝ (Fin d)))
    (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (c : ℝ × (Fin d → ℝ) → ℝ) (β : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (γ : ℝ × (Fin d → ℝ) → ℝ) : Prop :=
  PieceBoundOn p Ω a b c β γ fun r S => IsBoxOver W r S

section Combine

variable {p : ℝ≥0∞} {Ω : Set (EuclideanSpace ℝ (Fin d))}
  {a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : Fin d → ℝ × (Fin d → ℝ) → ℝ}
  {c : ℝ × (Fin d → ℝ) → ℝ} {β : Fin d → ℝ × (Fin d → ℝ) → ℝ} {γ : ℝ × (Fin d → ℝ) → ℝ}

theorem PieceBoundOn.mono {A A' : ℝ → Set (ℝ × (Fin d → ℝ)) → Prop}
    (h : PieceBoundOn p Ω a b c β γ A) (hA : ∀ r S, A' r S → A r S) :
    PieceBoundOn p Ω a b c β γ A' := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun ε hε => ?_⟩
  obtain ⟨r, hr, hC⟩ := hN ε hε
  exact ⟨r, hr, fun Λ hΛ c₀ hc₀ => (hC Λ hΛ c₀ hc₀).imp fun Cb h S hS => h S (hA r S hS)⟩

theorem PieceBoundOn.empty : PieceBoundOn p Ω a b c β γ fun _ _ => False :=
  ⟨0, fun _ _ => ⟨1, one_pos, fun _ _ _ _ => ⟨0, fun _ h => h.elim⟩⟩⟩

/-- The right side of a piece estimate is monotone in `N_b` and `C_b`. -/
theorem pieceRHS_mono {N N' C C' : ℝ≥0} (hN : N ≤ N') (hC : C ≤ C') (c₀ ε s : ℝ)
    (hs : 0 ≤ s) (F Y L : ℝ≥0∞) :
    (N : ℝ≥0∞) * ENNReal.ofReal c₀ * F + (N : ℝ≥0∞) * ENNReal.ofReal c₀ *
        ENNReal.ofReal (ε + C * s) * Y + (C : ℝ≥0∞) * L ≤
      (N' : ℝ≥0∞) * ENNReal.ofReal c₀ * F + (N' : ℝ≥0∞) * ENNReal.ofReal c₀ *
        ENNReal.ofReal (ε + C' * s) * Y + (C' : ℝ≥0∞) * L := by
  have hC' : (C : ℝ) ≤ C' := hC
  gcongr

/-- **Union of two admissible classes** (each monotone in the scale). -/
theorem PieceBoundOn.or {A₁ A₂ : ℝ → Set (ℝ × (Fin d → ℝ)) → Prop}
    (h₁ : PieceBoundOn p Ω a b c β γ A₁) (h₂ : PieceBoundOn p Ω a b c β γ A₂)
    (hm₁ : ∀ r r' S, r' ≤ r → A₁ r' S → A₁ r S) (hm₂ : ∀ r r' S, r' ≤ r → A₂ r' S → A₂ r S) :
    PieceBoundOn p Ω a b c β γ fun r S => A₁ r S ∨ A₂ r S := by
  obtain ⟨N₁, H₁⟩ := h₁
  obtain ⟨N₂, H₂⟩ := h₂
  refine ⟨max N₁ N₂, fun ε hε => ?_⟩
  obtain ⟨r₁, hr₁, K₁⟩ := H₁ ε hε
  obtain ⟨r₂, hr₂, K₂⟩ := H₂ ε hε
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun Λ hΛ c₀ hc₀ => ?_⟩
  obtain ⟨C₁, L₁⟩ := K₁ Λ hΛ c₀ hc₀
  obtain ⟨C₂, L₂⟩ := K₂ Λ hΛ c₀ hc₀
  refine ⟨max C₁ C₂, fun S hS φ hφ T lam hlam hCl u ut ux uxx hu g gt gx hg hB => ?_⟩
  have hs : 0 ≤ (Real.sqrt lam)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  rcases hS with hS | hS
  · have hC : (C₁ : ℝ) ≤ lam := (NNReal.coe_le_coe.2 (le_max_left C₁ C₂)).trans hCl
    exact (L₁ S (hm₁ r₁ _ S (min_le_left _ _) hS) φ hφ T lam hlam hC u ut ux uxx hu g gt
      gx hg hB).trans (pieceRHS_mono (le_max_left _ _) (le_max_left _ _) c₀ ε _ hs _ _ _)
  · have hC : (C₂ : ℝ) ≤ lam := (NNReal.coe_le_coe.2 (le_max_right C₁ C₂)).trans hCl
    exact (L₂ S (hm₂ r₂ _ S (min_le_right _ _) hS) φ hφ T lam hlam hC u ut ux uxx hu g gt
      gx hg hB).trans (pieceRHS_mono (le_max_right _ _) (le_max_right _ _) c₀ ε _ hs _ _ _)

theorem IsBoxOver.mono {W : Set (EuclideanSpace ℝ (Fin d))} {r r' : ℝ}
    {S : Set (ℝ × (Fin d → ℝ))} (h : IsBoxOver W r' S) (hr : r' ≤ r) : IsBoxOver W r S := by
  obtain ⟨t₀, y₀, hS, h⟩ := h
  exact ⟨t₀, y₀, hS, fun z hz => ⟨(h z hz).1.trans hr, (h z hz).2.1.trans hr, (h z hz).2.2⟩⟩

/-- **Finitely many chart neighbourhoods.** -/
theorem PieceBoundOn.finset {ι : Type*} (s : Finset ι)
    (W : ι → Set (EuclideanSpace ℝ (Fin d)))
    (h : ∀ x ∈ s, BoundaryPieceBound p Ω (W x) a b c β γ) :
    PieceBoundOn p Ω a b c β γ fun r S => ∃ x ∈ s, IsBoxOver (W x) r S := by
  classical
  induction s using Finset.induction_on with
  | empty => exact PieceBoundOn.empty.mono fun r S ⟨x, hx, _⟩ => by simp at hx
  | insert x s hx ih =>
    refine (PieceBoundOn.or (h x (Finset.mem_insert_self x s))
      (ih fun y hy => h y (Finset.mem_insert_of_mem hy)) (fun r r' S hr hS => hS.mono hr)
      (fun r r' S hr ⟨y, hy, hS⟩ => ⟨y, hy, hS.mono hr⟩)).mono fun r S ⟨y, hy, hS⟩ => ?_
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact Or.inl hS
    · exact Or.inr ⟨y, hy, hS⟩

end Combine

end ReactionDiffusionLib.ParabolicOblique.Assembly
end

/-!
## Ingredients of the interior pieces

* `exists_frozen_coeff`: for a symmetric `κ`-elliptic `a` that is uniformly continuous on
  `ℝ × Ω`, for every `ε > 0` there is `r > 0` such that on every box
  `[t₀ − r, t₀ + r] × B_∞(y₀, r)` there is a constant symmetric `κ`-elliptic matrix `A` with
  `|A^{ij} − a^{ij}(z)| ≤ ε` for all `z` of the box in `ℝ × Ω` (`A = a(z₀)` at a point of the
  box, or the identity if the box misses `ℝ × Ω`).
* `norm_opL_cut_sub_le`: the pointwise commutator of the operator with a cut-off,
  `|L(φu) − φ Lu| ≤ Λ χ ((1 + d²κ⁻¹ + dK)|u| + 2d²κ⁻¹ |Du|)` when `|a^{ij}| ≤ κ⁻¹`,
  `|b^i| ≤ K` and `|∂_tφ|, |Dφ|, |D²φ| ≤ Λ χ`.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (freezing of the coefficients and commutators with cut-offs; elliptic case).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The identity matrix is a constant `κ`-elliptic coefficient for `0 < κ < 1`. -/
theorem isCh4Coeff_const_one {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) :
    IsCh4Coeff κ (fun _ => (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  have hq : ∀ ξ : Fin d → ℝ, ∑ i, ∑ j, (1 : Matrix (Fin d) (Fin d) ℝ) i j * ξ i * ξ j =
      ∑ i, ξ i ^ 2 := fun ξ => by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Matrix.one_apply_ne' hj])
      (by simp)]
    simp [sq]
  refine ⟨fun _ _ => aemeasurable_const, fun _ i j => ?_, fun _ ξ => ?_⟩
  · change (1 : Matrix (Fin d) (Fin d) ℝ) i j = (1 : Matrix (Fin d) (Fin d) ℝ) j i
    simp only [Matrix.one_apply, eq_comm]
  · have h0 : 0 ≤ ∑ i, ξ i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have h1 : 1 ≤ κ⁻¹ := one_le_inv₀ hκ.1 |>.2 hκ.2.le
    rw [hq]
    constructor <;> nlinarith

/-- **Frozen coefficient on small boxes.** See the section docstring. -/
theorem exists_frozen_coeff {Ω : Set (EuclideanSpace ℝ (Fin d))} {κ : ℝ} (hκ : 0 < κ ∧ κ < 1)
    {a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (ha_symm : ∀ z ∈ parabolicCyl Ω ⊥, ∀ i j, a z i j = a z j i)
    (ha_ell : ∀ z ∈ parabolicCyl Ω ⊥, ∀ ξ : Fin d → ℝ,
      κ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a z i j * ξ i * ξ j ∧
        ∑ i, ∑ j, a z i j * ξ i * ξ j ≤ κ⁻¹ * ∑ i, ξ i ^ 2)
    (ha_uc : ∀ i j, UniformContinuousOn (fun z => a z i j) (parabolicCyl Ω ⊥))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ (S : Set (ℝ × (Fin d → ℝ))) (t₀ : ℝ) (y₀ : Fin d → ℝ),
      (∀ z ∈ S, |z.1 - t₀| ≤ r ∧ dist z.2 y₀ ≤ r) →
      ∃ A : Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ (fun _ => A) ∧
        ∀ z ∈ S ∩ parabolicCyl Ω ⊥, ∀ i j, |A i j - a z i j| ≤ ε := by
  have hδ : ∀ ij : Fin d × Fin d, ∃ δ > 0, ∀ x ∈ parabolicCyl Ω ⊥, ∀ y ∈ parabolicCyl Ω ⊥,
      dist x y < δ → dist (a x ij.1 ij.2) (a y ij.1 ij.2) < ε :=
    fun ij => Metric.uniformContinuousOn_iff.1 (ha_uc ij.1 ij.2) ε hε
  choose δ hδpos hδ using hδ
  have hsum0 : 0 ≤ ∑ ij, 1 / δ ij :=
    Finset.sum_nonneg fun ij _ => (one_div_pos.2 (hδpos ij)).le
  set m := 1 / (1 + ∑ ij, 1 / δ ij) with hmdef
  have hm : 0 < m := by positivity
  have hmδ : ∀ ij, m ≤ δ ij := fun ij => by
    have h1 : 1 / δ ij ≤ ∑ ij, 1 / δ ij :=
      Finset.single_le_sum (fun k _ => (one_div_pos.2 (hδpos k)).le) (Finset.mem_univ ij)
    refine (one_div_le_one_div (hδpos ij) hm).1 ?_
    rw [hmdef, one_div_one_div]
    linarith
  refine ⟨m / 4, by positivity, fun S t₀ y₀ hS => ?_⟩
  by_cases hne : (S ∩ parabolicCyl Ω ⊥).Nonempty
  · obtain ⟨z₀, hz₀S, hz₀⟩ := hne
    refine ⟨a z₀, ⟨fun _ _ => aemeasurable_const, fun _ i j => ha_symm z₀ hz₀ i j,
      fun _ ξ => ha_ell z₀ hz₀ ξ⟩, fun z hz i j => ?_⟩
    have hd : dist z₀ z < δ (i, j) := by
      refine lt_of_lt_of_le ?_ (hmδ (i, j))
      rw [Prod.dist_eq, max_lt_iff]
      obtain ⟨h1, h2⟩ := hS z₀ hz₀S
      obtain ⟨h3, h4⟩ := hS z hz.1
      constructor
      · rw [Real.dist_eq]
        calc |z₀.1 - z.1| ≤ |z₀.1 - t₀| + |z.1 - t₀| := by
              rw [abs_sub_comm z.1 t₀]; exact abs_sub_le _ _ _
          _ ≤ m / 4 + m / 4 := add_le_add h1 h3
          _ < m := by linarith
      · calc dist z₀.2 z.2 ≤ dist z₀.2 y₀ + dist z.2 y₀ := dist_triangle_right _ _ _
          _ ≤ m / 4 + m / 4 := add_le_add h2 h4
          _ < m := by linarith
    have := hδ (i, j) z₀ hz₀ z hz.2 hd
    rw [Real.dist_eq] at this
    exact this.le
  · refine ⟨1, isCh4Coeff_const_one hκ, fun z hz => absurd ⟨z, hz⟩ hne⟩

/-- **Pointwise commutator of the operator with a cut-off.** -/
theorem norm_opL_cut_sub_le (A : Matrix (Fin d) (Fin d) ℝ) (bz : Fin d → ℝ) (cz lam : ℝ)
    (φ φt : ℝ) (φx : Fin d → ℝ) (φxx : Fin d → Fin d → ℝ) (u ut : ℂ) (ux : Fin d → ℂ)
    (uxx : Fin d → Fin d → ℂ) {κ K Λ χ G : ℝ} (hκ : 0 < κ) (hK : 0 ≤ K)
    (hA : ∀ i j, |A i j| ≤ κ⁻¹) (hb : ∀ i, |bz i| ≤ K)
    (ht : |φt| ≤ Λ * χ) (hx : ∀ i, |φx i| ≤ Λ * χ) (hxx : ∀ i k, |φxx i k| ≤ Λ * χ)
    (hG : ∀ i, ‖ux i‖ ≤ G) :
    ‖((ut * φ + u * φt) + ∑ i, ∑ j, (A i j : ℂ) * (uxx i j * φ + ux i * φx j +
        (ux j * φx i + u * φxx i j)) + ∑ i, (bz i : ℂ) * (ux i * φ + u * φx i) +
        (cz : ℂ) * (u * φ) - (lam : ℂ) * (u * φ)) -
      φ • (ut + ∑ i, ∑ j, (A i j : ℂ) * uxx i j + ∑ i, (bz i : ℂ) * ux i + (cz : ℂ) * u -
        (lam : ℂ) * u)‖ ≤
      Λ * χ * ((1 + (d : ℝ) ^ 2 * κ⁻¹ + d * K) * ‖u‖ + 2 * (d : ℝ) ^ 2 * κ⁻¹ * G) := by
  have s1 : ∑ i, ∑ j, (A i j : ℂ) * (uxx i j * φ + ux i * φx j + (ux j * φx i + u * φxx i j)) =
      (φ : ℂ) * ∑ i, ∑ j, (A i j : ℂ) * uxx i j +
        ∑ i, ∑ j, (A i j : ℂ) * (ux i * φx j + (ux j * φx i + u * φxx i j)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have s2 : ∑ i, (bz i : ℂ) * (ux i * φ + u * φx i) =
      (φ : ℂ) * ∑ i, (bz i : ℂ) * ux i + ∑ i, (bz i : ℂ) * (u * φx i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e : ((ut * φ + u * φt) + ∑ i, ∑ j, (A i j : ℂ) * (uxx i j * φ + ux i * φx j +
        (ux j * φx i + u * φxx i j)) + ∑ i, (bz i : ℂ) * (ux i * φ + u * φx i) +
        (cz : ℂ) * (u * φ) - (lam : ℂ) * (u * φ)) -
      φ • (ut + ∑ i, ∑ j, (A i j : ℂ) * uxx i j + ∑ i, (bz i : ℂ) * ux i + (cz : ℂ) * u -
        (lam : ℂ) * u) =
      u * φt + ∑ i, ∑ j, (A i j : ℂ) * (ux i * φx j + (ux j * φx i + u * φxx i j)) +
        ∑ i, (bz i : ℂ) * (u * φx i) := by
    rw [s1, s2, Complex.real_smul]; ring
  rw [e]
  have hκi : 0 ≤ κ⁻¹ := inv_nonneg.2 hκ.le
  have nr : ∀ (x : ℝ) (w : ℂ), ‖w * (x : ℂ)‖ = ‖w‖ * |x| := fun x w => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have nl : ∀ (x : ℝ) (w : ℂ), ‖(x : ℂ) * w‖ = |x| * ‖w‖ := fun x w => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have t1 : ‖u * (φt : ℂ)‖ ≤ ‖u‖ * (Λ * χ) := by
    rw [nr]; exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)
  have t2 : ∀ i j, ‖(A i j : ℂ) * (ux i * φx j + (ux j * φx i + u * φxx i j))‖ ≤
      κ⁻¹ * (G * (Λ * χ) + G * (Λ * χ) + ‖u‖ * (Λ * χ)) := fun i j => by
    have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG i)
    rw [nl]
    refine mul_le_mul (hA i j) ?_ (norm_nonneg _) hκi
    refine (norm_add_le _ _).trans ?_
    rw [add_assoc]
    refine add_le_add ?_ ((norm_add_le _ _).trans (add_le_add ?_ ?_))
    · rw [nr]; exact mul_le_mul (hG i) (hx j) (abs_nonneg _) hG0
    · rw [nr]; exact mul_le_mul (hG j) (hx i) (abs_nonneg _) hG0
    · rw [nr]; exact mul_le_mul_of_nonneg_left (hxx i j) (norm_nonneg _)
  have t3 : ∀ i, ‖(bz i : ℂ) * (u * φx i)‖ ≤ K * (‖u‖ * (Λ * χ)) := fun i => by
    rw [nl, nr]
    exact mul_le_mul (hb i) (mul_le_mul_of_nonneg_left (hx i) (norm_nonneg _))
      (mul_nonneg (norm_nonneg _) (abs_nonneg _)) hK
  have hS2 : ‖∑ i, ∑ j, (A i j : ℂ) * (ux i * φx j + (ux j * φx i + u * φxx i j))‖ ≤
      (d : ℝ) ^ 2 * (κ⁻¹ * (G * (Λ * χ) + G * (Λ * χ) + ‖u‖ * (Λ * χ))) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i, ‖∑ j, (A i j : ℂ) * (ux i * φx j + (ux j * φx i + u * φxx i j))‖
        ≤ ∑ _i : Fin d, ∑ _j : Fin d, κ⁻¹ * (G * (Λ * χ) + G * (Λ * χ) + ‖u‖ * (Λ * χ)) :=
          Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun j _ => t2 i j)
      _ = _ := by simp [Finset.sum_const, Finset.card_univ, sq, mul_assoc]
  have hS3 : ‖∑ i, (bz i : ℂ) * (u * φx i)‖ ≤ (d : ℝ) * (K * (‖u‖ * (Λ * χ))) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i, ‖(bz i : ℂ) * (u * φx i)‖ ≤ ∑ _i : Fin d, K * (‖u‖ * (Λ * χ)) :=
          Finset.sum_le_sum fun i _ => t3 i
      _ = _ := by simp [Finset.sum_const, Finset.card_univ]
  calc _ ≤ ‖u * (φt : ℂ)‖ +
        ‖∑ i, ∑ j, (A i j : ℂ) * (ux i * φx j + (ux j * φx i + u * φxx i j))‖ +
        ‖∑ i, (bz i : ℂ) * (u * φx i)‖ := norm_add₃_le
    _ ≤ ‖u‖ * (Λ * χ) + (d : ℝ) ^ 2 * (κ⁻¹ * (G * (Λ * χ) + G * (Λ * χ) + ‖u‖ * (Λ * χ))) +
        (d : ℝ) * (K * (‖u‖ * (Λ * χ))) := add_le_add (add_le_add t1 hS2) hS3
    _ = _ := by ring

end ReactionDiffusionLib.ParabolicOblique.Assembly
end

/-!
## The global a-priori estimate from estimates of the localised pieces

Let `Ω` be a set, `1 ≤ p < ∞`, `q = p`, and let `η_j` (`j` in a countable set) be real cut-offs
with `Σ_j |η_j|^p ≥ 1` a.e. on `Ω`, given together with functions `η_{j,t}`, `η_{j,x}`,
`η_{j,xx}`. For `u` with derivatives `u_t, Du, D²u` write
`X = ‖u_t‖ + ‖D²u‖ + √λ‖Du‖ + λ‖u‖` (`wNormH`), `W_j` for the same norm of `η_j u` (Leibniz
derivatives) and `Comm_j` for the commutator norm (`locComm`). Suppose
* piece estimates: `W_j ≤ N (F_j + δ Y_j + L_j)`;
* bounded overlap: `Σ_j F_j^q ≤ M F^q`, `Σ_j Y_j^q ≤ M X^q`, `Σ_j L_j^q ≤ M Lo^q` and
  `Σ_j Comm_j^q ≤ M Lc^q`;
* smallness: `K δ^q ≤ 1/2` and `(2K)^{1/q} μ ≤ 1/2`, where `K = pieceConst q N M`, and
  `Lo + Lc ≤ μ X`;
* `X < ∞`.
Then `X ≤ 2 (2K)^{1/q} F` (`wNormH_le_of_pieces`). With `F = ‖Lu‖ + ‖Dg‖ + √λ‖g‖ + λ^{-1/2}‖g_t‖`
this is the estimate of part (ii) of the target theorem, with the constant `frozenConst q N M`
(`wNormH_le_frozen_of_pieces`, stated with the left and right sides written out exactly as in
part (ii)); uniqueness then follows from `ae_eq_of_estimate`. The smallness conditions are
met by first fixing the localisation scale (so that the oscillation part of `δ` is small) and
then taking `λ` large (`exists_lam_absorb`): `δ = ε + A λ^{-1/2}` and
`μ = B (λ^{-1} + 2 λ^{-1/2})`.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (localisation, flattening, freezing and absorption; elliptic case).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The constant of the summation step: `4^q · 2^{q−1} 2^{q−1} · (N + 1)^q · 2^{q−1} M`. -/
noncomputable def pieceConst (q : ℝ) (N M : ℝ≥0∞) : ℝ≥0∞ :=
  4 ^ q * ((2 : ℝ≥0∞) ^ (q - 1) * (2 : ℝ≥0∞) ^ (q - 1)) * (N + 1) ^ q *
    ((2 : ℝ≥0∞) ^ (q - 1) * M)

/-- The constant of the global estimate: `2 (2 · pieceConst q N M)^{1/q}`, as a real number. -/
noncomputable def frozenConst (q : ℝ) (N M : ℝ≥0∞) : ℝ≥0 :=
  (2 * (2 * pieceConst q N M) ^ (1 / q)).toNNReal

theorem pieceConst_ne_top {q : ℝ} (hq : 1 ≤ q) {N M : ℝ≥0∞} (hN : N ≠ ∞) (hM : M ≠ ∞) :
    pieceConst q N M ≠ ∞ := by
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have h1 : (0 : ℝ) ≤ q - 1 := by linarith
  unfold pieceConst
  refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ ?_) ?_) ?_
  · exact ENNReal.rpow_ne_top_of_nonneg hq0 (by norm_num)
  · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg h1 (by norm_num))
      (ENNReal.rpow_ne_top_of_nonneg h1 (by norm_num))
  · exact ENNReal.rpow_ne_top_of_nonneg hq0 (ENNReal.add_ne_top.2 ⟨hN, by norm_num⟩)
  · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg h1 (by norm_num)) hM

theorem coe_frozenConst {q : ℝ} (hq : 1 ≤ q) {N M : ℝ≥0∞} (hN : N ≠ ∞) (hM : M ≠ ∞) :
    (frozenConst q N M : ℝ≥0∞) = 2 * (2 * pieceConst q N M) ^ (1 / q) := by
  have hq0 : 0 ≤ 1 / q := by have : 0 < q := zero_lt_one.trans_le hq; positivity
  refine ENNReal.coe_toNNReal (ENNReal.mul_ne_top (by norm_num) ?_)
  exact ENNReal.rpow_ne_top_of_nonneg hq0
    (ENNReal.mul_ne_top (by norm_num) (pieceConst_ne_top hq hN hM))

/-- **Global estimate from the localised pieces.** See the section docstring. -/
theorem wNormH_le_of_pieces {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {Ω : Set (ℝ × (Fin d → ℝ))} {ι : Type*} [Countable ι] (lam : ℝ)
    (η ηt : ι → ℝ × (Fin d → ℝ) → ℝ) (ηx : ι → Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (ηxx : ι → Fin d → Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (hη : ∀ j, AEStronglyMeasurable (η j) (volume.restrict Ω))
    (hcov : ∀ᵐ z ∂(volume.restrict Ω), 1 ≤ ∑' j, ‖η j z‖ₑ ^ p.toReal)
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : AEStronglyMeasurable u (volume.restrict Ω))
    (hut : AEStronglyMeasurable ut (volume.restrict Ω))
    (hux : ∀ i, AEStronglyMeasurable (ux i) (volume.restrict Ω))
    (huxx : ∀ i k, AEStronglyMeasurable (uxx i k) (volume.restrict Ω))
    (hX : wNormH p Ω lam u ut ux uxx ≠ ∞)
    {N M δ μ F Lo Lc : ℝ≥0∞} {Fj Yj Lj : ι → ℝ≥0∞}
    (hpiece : ∀ j, wNormH p Ω lam (fun z => u z * (η j z : ℂ))
        (fun z => ut z * (η j z : ℂ) + u z * (ηt j z : ℂ))
        (fun i z => ux i z * (η j z : ℂ) + u z * (ηx j i z : ℂ))
        (fun i k z => uxx i k z * (η j z : ℂ) + ux i z * (ηx j k z : ℂ) +
          (ux k z * (ηx j i z : ℂ) + u z * (ηxx j i k z : ℂ))) ≤
        N * (Fj j + δ * Yj j + Lj j))
    (hF : ∑' j, Fj j ^ p.toReal ≤ M * F ^ p.toReal)
    (hY : ∑' j, Yj j ^ p.toReal ≤ M * wNormH p Ω lam u ut ux uxx ^ p.toReal)
    (hL : ∑' j, Lj j ^ p.toReal ≤ M * Lo ^ p.toReal)
    (hC : ∑' j, locComm p Ω lam u ux (ηt j) (ηx j) (ηxx j) ^ p.toReal ≤ M * Lc ^ p.toReal)
    (hsmall : pieceConst p.toReal N M * δ ^ p.toReal ≤ 2⁻¹)
    (hLo : Lo + Lc ≤ μ * wNormH p Ω lam u ut ux uxx)
    (hμ : (2 * pieceConst p.toReal N M) ^ (1 / p.toReal) * μ ≤ 2⁻¹) :
    wNormH p Ω lam u ut ux uxx ≤
      2 * ((2 * pieceConst p.toReal N M) ^ (1 / p.toReal) * F) := by
  set q := p.toReal with hqdef
  have hq : 1 ≤ q := by
    simpa using ENNReal.toReal_mono hp hp1
  set k := (2 : ℝ≥0∞) ^ (q - 1)
  have hk1 : (1 : ℝ≥0∞) ≤ k := by
    simpa using ENNReal.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num)
      (show (0 : ℝ) ≤ q - 1 by linarith)
  have hM : ∀ x : ℝ≥0∞, M * x ≤ k * M * x := fun x =>
    mul_le_mul_left (le_mul_of_one_le_left zero_le hk1) x
  set Cm : ι → ℝ≥0∞ := fun j => locComm p Ω lam u ux (ηt j) (ηx j) (ηxx j)
  have hloc := wNormH_rpow_le_tsum hp1 hp lam η ηt ηx ηxx hη hcov hu hut hux huxx
  refine le_of_sum_pieces_absorb (C₀ := 4 ^ q) (N := N + 1) (M := k * M) (Lo := Lo + Lc)
    (Fj := Fj) (Yj := Yj) (Lj := fun j => Lj j + Cm j) hq hX hloc (fun j => ?_)
    (hF.trans (hM _)) (hY.trans (hM _)) ?_ hsmall hLo hμ
  · set a := Fj j + δ * Yj j + Lj j
    calc _ ≤ N * a + Cm j := add_le_add (hpiece j) le_rfl
      _ ≤ N * a + (N * Cm j + a + Cm j) := add_le_add le_rfl le_add_self
      _ = (N + 1) * (Fj j + δ * Yj j + (Lj j + Cm j)) := by ring
  · calc ∑' j, (Lj j + Cm j) ^ q ≤ k * (∑' j, Lj j ^ q + ∑' j, Cm j ^ q) :=
          tsum_add_rpow_le hq _ _
      _ ≤ k * (M * Lo ^ q + M * Lc ^ q) := by gcongr
      _ = k * M * (Lo ^ q + Lc ^ q) := by ring
      _ ≤ k * M * (Lo + Lc) ^ q := by gcongr; exact ENNReal.add_rpow_le_rpow_add _ _ hq

/-- **The global estimate in the form of part (ii).** Same hypotheses as `wNormH_le_of_pieces`
with `F = ‖Lu‖ + ‖|Dg|‖ + √λ‖g‖ + λ^{-1/2}‖g_t‖` and `N, M < ∞`; the conclusion is written
exactly as the inequality of part (ii) of the target theorem, with the constant
`frozenConst q N M`, which depends only on `q`, `N`, `M`. -/
theorem wNormH_le_frozen_of_pieces {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {Ω : Set (ℝ × (Fin d → ℝ))} {ι : Type*} [Countable ι] (lam : ℝ)
    (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (c : ℝ × (Fin d → ℝ) → ℝ)
    (η ηt : ι → ℝ × (Fin d → ℝ) → ℝ) (ηx : ι → Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (ηxx : ι → Fin d → Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (hη : ∀ j, AEStronglyMeasurable (η j) (volume.restrict Ω))
    (hcov : ∀ᵐ z ∂(volume.restrict Ω), 1 ≤ ∑' j, ‖η j z‖ₑ ^ p.toReal)
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : AEStronglyMeasurable u (volume.restrict Ω))
    (hut : AEStronglyMeasurable ut (volume.restrict Ω))
    (hux : ∀ i, AEStronglyMeasurable (ux i) (volume.restrict Ω))
    (huxx : ∀ i k, AEStronglyMeasurable (uxx i k) (volume.restrict Ω))
    (hX : wNormH p Ω lam u ut ux uxx ≠ ∞)
    (g gt : ℝ × (Fin d → ℝ) → ℂ) (gx : Fin d → ℝ × (Fin d → ℝ) → ℂ)
    {N M δ μ Lo Lc : ℝ≥0∞} (hN : N ≠ ∞) (hMt : M ≠ ∞) {Fj Yj Lj : ι → ℝ≥0∞}
    (hpiece : ∀ j, wNormH p Ω lam (fun z => u z * (η j z : ℂ))
        (fun z => ut z * (η j z : ℂ) + u z * (ηt j z : ℂ))
        (fun i z => ux i z * (η j z : ℂ) + u z * (ηx j i z : ℂ))
        (fun i k z => uxx i k z * (η j z : ℂ) + ux i z * (ηx j k z : ℂ) +
          (ux k z * (ηx j i z : ℂ) + u z * (ηxx j i k z : ℂ))) ≤
        N * (Fj j + δ * Yj j + Lj j))
    (hF : ∑' j, Fj j ^ p.toReal ≤ M *
      (eLpNorm (fun z => ut z + ∑ i, ∑ j, (a z i j : ℂ) * uxx i j z +
          ∑ i, (b i z : ℂ) * ux i z + (c z : ℂ) * u z - (lam : ℂ) * u z) p
          (volume.restrict Ω) + gNormH p Ω lam g gt gx) ^ p.toReal)
    (hY : ∑' j, Yj j ^ p.toReal ≤ M * wNormH p Ω lam u ut ux uxx ^ p.toReal)
    (hL : ∑' j, Lj j ^ p.toReal ≤ M * Lo ^ p.toReal)
    (hC : ∑' j, locComm p Ω lam u ux (ηt j) (ηx j) (ηxx j) ^ p.toReal ≤ M * Lc ^ p.toReal)
    (hsmall : pieceConst p.toReal N M * δ ^ p.toReal ≤ 2⁻¹)
    (hLo : Lo + Lc ≤ μ * wNormH p Ω lam u ut ux uxx)
    (hμ : (2 * pieceConst p.toReal N M) ^ (1 / p.toReal) * μ ≤ 2⁻¹) :
    eLpNorm ut p (volume.restrict Ω) +
        eLpNorm (hessNorm uxx) p (volume.restrict Ω) +
        ENNReal.ofReal (Real.sqrt lam) * eLpNorm (gradNorm ux) p (volume.restrict Ω) +
        ENNReal.ofReal lam * eLpNorm u p (volume.restrict Ω) ≤
      (frozenConst p.toReal N M : ℝ≥0∞) *
        (eLpNorm (fun z => ut z + ∑ i, ∑ j, (a z i j : ℂ) * uxx i j z +
            ∑ i, (b i z : ℂ) * ux i z + (c z : ℂ) * u z - (lam : ℂ) * u z) p
            (volume.restrict Ω) +
          eLpNorm (gradNorm gx) p (volume.restrict Ω) +
          ENNReal.ofReal (Real.sqrt lam) * eLpNorm g p (volume.restrict Ω) +
          ENNReal.ofReal (Real.sqrt lam)⁻¹ * eLpNorm gt p (volume.restrict Ω)) := by
  have hq : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hp1
  have h := wNormH_le_of_pieces hp1 hp lam η ηt ηx ηxx hη hcov hu hut hux huxx hX hpiece hF hY
    hL hC hsmall hLo hμ
  rw [coe_frozenConst hq hN hMt]
  have e : eLpNorm (fun z => ut z + ∑ i, ∑ j, (a z i j : ℂ) * uxx i j z +
            ∑ i, (b i z : ℂ) * ux i z + (c z : ℂ) * u z - (lam : ℂ) * u z) p
            (volume.restrict Ω) +
          eLpNorm (gradNorm gx) p (volume.restrict Ω) +
          ENNReal.ofReal (Real.sqrt lam) * eLpNorm g p (volume.restrict Ω) +
          ENNReal.ofReal (Real.sqrt lam)⁻¹ * eLpNorm gt p (volume.restrict Ω) =
      eLpNorm (fun z => ut z + ∑ i, ∑ j, (a z i j : ℂ) * uxx i j z +
            ∑ i, (b i z : ℂ) * ux i z + (c z : ℂ) * u z - (lam : ℂ) * u z) p
            (volume.restrict Ω) + gNormH p Ω lam g gt gx := by
    simp only [gNormH, add_assoc]
  rw [e, mul_assoc]
  exact h

/-- **Choice of `λ₀` for the absorption.** Let `q ≥ 1`, `K < ∞`, `ε > 0` with
`K (2ε)^q ≤ 1/2`, and `A, B ≥ 0`. Then there is `λ₀ ≥ 1` such that for `λ ≥ λ₀`:
`K (ε + A λ^{-1/2})^q ≤ 1/2` and `(2K)^{1/q} B (λ^{-1} + 2 λ^{-1/2}) ≤ 1/2`. -/
theorem exists_lam_absorb {q : ℝ} (hq : 1 ≤ q) {K : ℝ≥0∞} (hK : K ≠ ∞) {ε A B : ℝ}
    (hε : 0 < ε) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hKε : K * ENNReal.ofReal (2 * ε) ^ q ≤ 2⁻¹) :
    ∃ lam0 : ℝ, 1 ≤ lam0 ∧ ∀ lam : ℝ, lam0 ≤ lam →
      K * ENNReal.ofReal (ε + A * (Real.sqrt lam)⁻¹) ^ q ≤ 2⁻¹ ∧
      (2 * K) ^ (1 / q) * ENNReal.ofReal (B * (lam⁻¹ + 2 * (Real.sqrt lam)⁻¹)) ≤ 2⁻¹ := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  set C := ((2 * K) ^ (1 / q)).toReal with hC
  have hCe : (2 * K) ^ (1 / q) = ENNReal.ofReal C := by
    rw [hC, ENNReal.ofReal_toReal]
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.mul_ne_top (by norm_num) hK)
  have hC0 : 0 ≤ C := ENNReal.toReal_nonneg
  set s0 := max 1 (max (A / ε) (6 * B * C)) with hs0
  refine ⟨s0 ^ 2, by nlinarith [le_max_left 1 (max (A / ε) (6 * B * C))], fun lam hlam => ?_⟩
  have hs1 : 1 ≤ s0 := le_max_left _ _
  have hsA : A / ε ≤ s0 := (le_max_left _ _).trans (le_max_right _ _)
  have hsB : 6 * B * C ≤ s0 := (le_max_right _ _).trans (le_max_right _ _)
  have hsl : s0 ≤ Real.sqrt lam := Real.le_sqrt_of_sq_le hlam
  have hsq : 0 < Real.sqrt lam := by linarith
  have hlam1 : 1 ≤ lam := by nlinarith
  have hlam0 : 0 < lam := by linarith
  have hinv : (Real.sqrt lam)⁻¹ ≤ s0⁻¹ := inv_anti₀ (by linarith) hsl
  have hs0' : 0 < s0 := by linarith
  have hlinv : lam⁻¹ ≤ (Real.sqrt lam)⁻¹ := by
    refine inv_anti₀ hsq ?_
    calc Real.sqrt lam ≤ Real.sqrt lam * Real.sqrt lam := le_mul_of_one_le_left hsq.le
          (hs1.trans hsl)
      _ = lam := Real.mul_self_sqrt hlam0.le
  constructor
  · refine le_trans ?_ hKε
    gcongr
    have h1 : A * (Real.sqrt lam)⁻¹ ≤ A * s0⁻¹ := mul_le_mul_of_nonneg_left hinv hA
    have h2 : A * s0⁻¹ ≤ ε := by
      rw [← div_eq_mul_inv, div_le_iff₀ hs0']
      rw [div_le_iff₀ hε] at hsA
      linarith
    linarith
  · rw [hCe, ← ENNReal.ofReal_mul hC0]
    have h3 : C * (B * (lam⁻¹ + 2 * (Real.sqrt lam)⁻¹)) ≤ 2⁻¹ := by
      have h4 : C * (B * (lam⁻¹ + 2 * (Real.sqrt lam)⁻¹)) ≤
          3 * (B * C) * (Real.sqrt lam)⁻¹ := by
        have := mul_nonneg hC0 hB
        nlinarith
      have h5 : 3 * (B * C) * (Real.sqrt lam)⁻¹ ≤ 2⁻¹ := by
        rw [← div_eq_mul_inv, div_le_iff₀ hsq]
        linarith
      linarith
    calc ENNReal.ofReal (C * (B * (lam⁻¹ + 2 * (Real.sqrt lam)⁻¹))) ≤ ENNReal.ofReal 2⁻¹ :=
          ENNReal.ofReal_le_ofReal h3
      _ = 2⁻¹ := by rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; simp

end ReactionDiffusionLib.ParabolicOblique.Assembly
end

/-!
## The a-priori estimate on `Q_T` from piece estimates and a cut-off family

Let `φ_j` (`j` in a countable set) be `C²` cut-offs with `|φ_j| ≤ c₀ 1_{S_j}` and
`|∂_tφ_j|, |Dφ_j|, |D²φ_j| ≤ Λ 1_{S_j}`, covering `Q` (`Σ_j |φ_j|^p ≥ 1` a.e. on `Q`), with
boxes `S_j` of bounded overlap `Σ_j 1_{S_j} ≤ M₀`. If every piece satisfies
`‖φ_j u‖_{W,λ} ≤ N₁ c₀ (‖1_{S_j} Lu‖ + gLoc_j) + N₁ c₀ (ε + C_b λ^{-1/2}) wLoc_j + C_b lowLoc_j`,
then the overlap sums are bounded by `M = 4 (2^{q-1})^3 M₀` and the absorption of
`wNormH_le_frozen_of_pieces` gives the estimate of part (ii) of the target theorem
(`frozen_estimate_of_family`), with constant `frozenConst q (N₁ c₀ + 1) M` independent of
`Λ`, `C_b`, `λ` and `T`, provided the two smallness conditions hold; these are exactly the
output of `exists_lam_absorb` (first fix `ε`, then the scale, then `λ₀`).

`exists_estimate_of_pieces` performs this choice of constants: from a piece estimate for an
admissible class of boxes (`PieceBoundOn`) and, for every scale, a cut-off family with boxes in
that class (`HasCutFamily`, with `c₀` and `M₀` independent of the scale), it gives
`∃ λ₀ > 0, ∃ N, ∀ T, ∀ λ ≥ λ₀`, the inequality of part (ii) — the quantifier structure of the
target theorem.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (localisation, freezing and absorption; elliptic case).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {d : ℕ}

theorem one_le_two_rpow {q : ℝ} (hq : 1 ≤ q) : (1 : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ (q - 1) := by
  simpa using ENNReal.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num)
    (show (0 : ℝ) ≤ q - 1 by linarith)

/-- `(a + b + c + e)^q ≤ (2^{q−1})^3 (a^q + b^q + c^q + e^q)` for `q ≥ 1`. -/
theorem rpow_add4_le {q : ℝ} (hq : 1 ≤ q) (a b c e : ℝ≥0∞) :
    (a + b + c + e) ^ q ≤ (2 : ℝ≥0∞) ^ (q - 1) * (2 : ℝ≥0∞) ^ (q - 1) * (2 : ℝ≥0∞) ^ (q - 1) *
      (a ^ q + b ^ q + c ^ q + e ^ q) := by
  set k := (2 : ℝ≥0∞) ^ (q - 1)
  have hk : 1 ≤ k := one_le_two_rpow hq
  calc (a + b + c + e) ^ q ≤ k * ((a + b + c) ^ q + e ^ q) :=
        ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hq
    _ ≤ k * (k * k * (a ^ q + b ^ q + c ^ q) + k * k * e ^ q) := by
        gcongr
        · exact rpow_add3_le hq a b c
        · calc e ^ q = 1 * 1 * e ^ q := by ring
            _ ≤ k * k * e ^ q := by gcongr
    _ = _ := by ring

section Overlap

variable {p : ℝ≥0∞} {Q : Set (ℝ × (Fin d → ℝ))} {ι : Type*} [Countable ι]
  {χ : ι → ℝ × (Fin d → ℝ) → ℝ} {M₀ : ℝ≥0∞}

/-- Weighted overlap: `Σ_j (s ‖χ_j F‖)^q ≤ M₀ (s ‖F‖)^q`. -/
theorem tsum_mul_eLpNorm_rpow_le (hp0 : p ≠ 0) (hp : p ≠ ∞) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ × (Fin d → ℝ) → E}
    (hF : AEStronglyMeasurable F (volume.restrict Q))
    (hχ : ∀ j, AEStronglyMeasurable (χ j) (volume.restrict Q))
    (hover : ∀ᵐ z ∂(volume.restrict Q), ∑' j, ‖χ j z‖ₑ ^ p.toReal ≤ M₀) (s : ℝ≥0∞) :
    ∑' j, (s * eLpNorm (fun z => χ j z • F z) p (volume.restrict Q)) ^ p.toReal ≤
      M₀ * (s * eLpNorm F p (volume.restrict Q)) ^ p.toReal := by
  have hq : 0 ≤ p.toReal := ENNReal.toReal_nonneg
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq]
  rw [ENNReal.tsum_mul_left]
  calc s ^ p.toReal * ∑' j, eLpNorm (fun z => χ j z • F z) p (volume.restrict Q) ^ p.toReal
      ≤ s ^ p.toReal * (M₀ * eLpNorm F p (volume.restrict Q) ^ p.toReal) := by
        gcongr; exact tsum_eLpNorm_rpow_le_of_le hp0 hp hF hχ hover
    _ = _ := by ring

variable (hp1 : 1 ≤ p) (hp : p ≠ ∞) (hχ : ∀ j, AEStronglyMeasurable (χ j) (volume.restrict Q))
  (hover : ∀ᵐ z ∂(volume.restrict Q), ∑' j, ‖χ j z‖ₑ ^ p.toReal ≤ M₀)
include hp1 hp hχ hover

/-- **Overlap of the local four-term quantities.** -/
theorem tsum_wLoc_rpow_le (lam : ℝ) {u ut : ℝ × (Fin d → ℝ) → ℂ}
    {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ} {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : AEStronglyMeasurable u (volume.restrict Q))
    (hut : AEStronglyMeasurable ut (volume.restrict Q))
    (hux : ∀ i, AEStronglyMeasurable (ux i) (volume.restrict Q))
    (huxx : ∀ i k, AEStronglyMeasurable (uxx i k) (volume.restrict Q)) :
    ∑' j, wLoc p Q lam (χ j) u ut ux uxx ^ p.toReal ≤
      (2 : ℝ≥0∞) ^ (p.toReal - 1) * (2 : ℝ≥0∞) ^ (p.toReal - 1) * (2 : ℝ≥0∞) ^ (p.toReal - 1) *
        (4 * M₀) * wNormH p Q lam u ut ux uxx ^ p.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hq1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hp1
  set q := p.toReal
  set μ := volume.restrict Q
  set k := (2 : ℝ≥0∞) ^ (q - 1)
  set X := wNormH p Q lam u ut ux uxx
  have h1 := tsum_mul_eLpNorm_rpow_le hp0 hp hut hχ hover 1
  have h2 := tsum_mul_eLpNorm_rpow_le hp0 hp (aestronglyMeasurable_hessNorm huxx) hχ hover 1
  have h3 := tsum_mul_eLpNorm_rpow_le hp0 hp (aestronglyMeasurable_gradNorm hux) hχ hover
    (ENNReal.ofReal (Real.sqrt lam))
  have h4 := tsum_mul_eLpNorm_rpow_le hp0 hp hu hχ hover (ENNReal.ofReal lam)
  simp only [one_mul] at h1 h2
  have e1 : eLpNorm ut p μ ≤ X := le_add_right (le_add_right (le_add_right le_rfl))
  have e2 : eLpNorm (hessNorm uxx) p μ ≤ X := le_add_right (le_add_right le_add_self)
  have e3 : ENNReal.ofReal (Real.sqrt lam) * eLpNorm (gradNorm ux) p μ ≤ X :=
    le_add_right le_add_self
  have e4 : ENNReal.ofReal lam * eLpNorm u p μ ≤ X := le_add_self
  calc ∑' j, wLoc p Q lam (χ j) u ut ux uxx ^ q
      ≤ ∑' j, k * k * k * (eLpNorm (fun z => χ j z • ut z) p μ ^ q +
          eLpNorm (fun z => χ j z • hessNorm uxx z) p μ ^ q +
          (ENNReal.ofReal (Real.sqrt lam) *
            eLpNorm (fun z => χ j z • gradNorm ux z) p μ) ^ q +
          (ENNReal.ofReal lam * eLpNorm (fun z => χ j z • u z) p μ) ^ q) :=
        tsum_le_tsum fun j => rpow_add4_le hq1 _ _ _ _
    _ = k * k * k * (∑' j, eLpNorm (fun z => χ j z • ut z) p μ ^ q +
          ∑' j, eLpNorm (fun z => χ j z • hessNorm uxx z) p μ ^ q +
          ∑' j, (ENNReal.ofReal (Real.sqrt lam) *
            eLpNorm (fun z => χ j z • gradNorm ux z) p μ) ^ q +
          ∑' j, (ENNReal.ofReal lam * eLpNorm (fun z => χ j z • u z) p μ) ^ q) := by
        rw [ENNReal.tsum_mul_left, tsum_add, tsum_add, tsum_add]
    _ ≤ k * k * k * (M₀ * X ^ q + M₀ * X ^ q + M₀ * X ^ q + M₀ * X ^ q) := by
        gcongr
        · exact h1.trans (by gcongr)
        · exact h2.trans (by gcongr)
        · exact h3.trans (by gcongr)
        · exact h4.trans (by gcongr)
    _ = _ := by ring

/-- **Overlap of the local `G`-quantities.** -/
theorem tsum_gLoc_rpow_le (lam : ℝ) {g gt : ℝ × (Fin d → ℝ) → ℂ}
    {gx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hg : AEStronglyMeasurable g (volume.restrict Q))
    (hgt : AEStronglyMeasurable gt (volume.restrict Q))
    (hgx : ∀ i, AEStronglyMeasurable (gx i) (volume.restrict Q)) :
    ∑' j, gLoc p Q lam (χ j) g gt gx ^ p.toReal ≤
      (2 : ℝ≥0∞) ^ (p.toReal - 1) * (2 : ℝ≥0∞) ^ (p.toReal - 1) * (3 * M₀) *
        gNormH p Q lam g gt gx ^ p.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hq1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hp1
  set q := p.toReal
  set μ := volume.restrict Q
  set k := (2 : ℝ≥0∞) ^ (q - 1)
  set G := gNormH p Q lam g gt gx
  have h1 := tsum_mul_eLpNorm_rpow_le hp0 hp (aestronglyMeasurable_gradNorm hgx) hχ hover 1
  have h2 := tsum_mul_eLpNorm_rpow_le hp0 hp hg hχ hover (ENNReal.ofReal (Real.sqrt lam))
  have h3 := tsum_mul_eLpNorm_rpow_le hp0 hp hgt hχ hover (ENNReal.ofReal (Real.sqrt lam)⁻¹)
  simp only [one_mul] at h1
  have e1 : eLpNorm (gradNorm gx) p μ ≤ G := le_add_right (le_add_right le_rfl)
  have e2 : ENNReal.ofReal (Real.sqrt lam) * eLpNorm g p μ ≤ G := le_add_right le_add_self
  have e3 : ENNReal.ofReal (Real.sqrt lam)⁻¹ * eLpNorm gt p μ ≤ G := le_add_self
  calc ∑' j, gLoc p Q lam (χ j) g gt gx ^ q
      ≤ ∑' j, k * k * (eLpNorm (fun z => χ j z • gradNorm gx z) p μ ^ q +
          (ENNReal.ofReal (Real.sqrt lam) * eLpNorm (fun z => χ j z • g z) p μ) ^ q +
          (ENNReal.ofReal (Real.sqrt lam)⁻¹ * eLpNorm (fun z => χ j z • gt z) p μ) ^ q) :=
        tsum_le_tsum fun j => rpow_add3_le hq1 _ _ _
    _ = k * k * (∑' j, eLpNorm (fun z => χ j z • gradNorm gx z) p μ ^ q +
          ∑' j, (ENNReal.ofReal (Real.sqrt lam) * eLpNorm (fun z => χ j z • g z) p μ) ^ q +
          ∑' j, (ENNReal.ofReal (Real.sqrt lam)⁻¹ *
            eLpNorm (fun z => χ j z • gt z) p μ) ^ q) := by
        rw [ENNReal.tsum_mul_left, tsum_add, tsum_add]
    _ ≤ k * k * (M₀ * G ^ q + M₀ * G ^ q + M₀ * G ^ q) := by
        gcongr
        · exact h1.trans (by gcongr)
        · exact h2.trans (by gcongr)
        · exact h3.trans (by gcongr)
    _ = _ := by ring

end Overlap

/-- `‖u‖_{W,λ} < ∞` for `u ∈ W^{1,2}_p(Q)`. -/
theorem wNormH_ne_top {p : ℝ≥0∞} (hp1 : 1 ≤ p) {Q : Set (ℝ × (Fin d → ℝ))} (lam : ℝ)
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} (hu : IsW12pSobolev p Q u ut ux uxx) :
    wNormH p Q lam u ut ux uxx ≠ ∞ := by
  have h1 := hu.1
  have h2 := hu.2.1
  have h3 := hu.2.2.1
  have h4 := hu.2.2.2.1
  have hH : eLpNorm (hessNorm uxx) p (volume.restrict Q) ≠ ∞ :=
    ((eLpNorm_hessNorm_le hp1 fun i j => (h4 i j).aestronglyMeasurable).trans_lt
      (ENNReal.sum_lt_top.2 fun i _ => ENNReal.sum_lt_top.2 fun j _ =>
        (h4 i j).eLpNorm_lt_top)).ne
  have hG : eLpNorm (gradNorm ux) p (volume.restrict Q) ≠ ∞ :=
    ((eLpNorm_gradNorm_le hp1 fun i => (h3 i).aestronglyMeasurable).trans_lt
      (ENNReal.sum_lt_top.2 fun i _ => (h3 i).eLpNorm_lt_top)).ne
  unfold wNormH
  exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
    ⟨h2.eLpNorm_ne_top, hH⟩, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG⟩,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top h1.eLpNorm_ne_top⟩

/-- The overlap constant of the localisation: `4 (2^{q−1})^3 M₀`. -/
noncomputable def famConst (q : ℝ) (M₀ : ℝ≥0∞) : ℝ≥0∞ :=
  (2 : ℝ≥0∞) ^ (q - 1) * (2 : ℝ≥0∞) ^ (q - 1) * (2 : ℝ≥0∞) ^ (q - 1) * (4 * M₀)

theorem famConst_ne_top {q : ℝ} (hq : 1 ≤ q) {M₀ : ℝ≥0∞} (hM₀ : M₀ ≠ ∞) :
    famConst q M₀ ≠ ∞ := by
  have h : (2 : ℝ≥0∞) ^ (q - 1) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num)
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top h h) h)
    (ENNReal.mul_ne_top (by norm_num) hM₀)

/-- **The estimate of part (ii) from a cut-off family and piece estimates** (fixed `Q`, `λ`).
See the section docstring. -/
theorem frozen_estimate_of_family {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {Q : Set (ℝ × (Fin d → ℝ))} {ι : Type*} [Countable ι] {lam : ℝ} (hlam : 0 < lam)
    (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (c : ℝ × (Fin d → ℝ) → ℝ)
    (φ : ι → ℝ × (Fin d → ℝ) → ℝ) (S : ι → Set (ℝ × (Fin d → ℝ)))
    (hS : ∀ j, MeasurableSet (S j)) {c₀ Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hφ : ∀ j, IsCutOn (S j) c₀ Λ (φ j))
    (hcov : ∀ᵐ z ∂(volume.restrict Q), 1 ≤ ∑' j, ‖φ j z‖ₑ ^ p.toReal)
    {M₀ : ℝ≥0∞} (hM₀ : M₀ ≠ ∞)
    (hover : ∀ z, ∑' j, ‖(S j).indicator (1 : ℝ × (Fin d → ℝ) → ℝ) z‖ₑ ^ p.toReal ≤ M₀)
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} (hu : IsW12pSobolev p Q u ut ux uxx)
    (hLm : AEStronglyMeasurable (fun z => ut z + ∑ i, ∑ j, (a z i j : ℂ) * uxx i j z +
      ∑ i, (b i z : ℂ) * ux i z + (c z : ℂ) * u z - (lam : ℂ) * u z) (volume.restrict Q))
    {g gt : ℝ × (Fin d → ℝ) → ℂ} {gx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hg : IsLiftClassG p Q g gt gx) {N₁ Cb : ℝ≥0} {ε : ℝ}
    (hpiece : ∀ j, wCut p Q lam (φ j) u ut ux uxx ≤
        (N₁ : ℝ≥0∞) * ENNReal.ofReal c₀ *
            (opLoc p Q lam a b c ((S j).indicator 1) u ut ux uxx +
              gLoc p Q lam ((S j).indicator 1) g gt gx) +
          (N₁ : ℝ≥0∞) * ENNReal.ofReal c₀ * ENNReal.ofReal (ε + Cb * (Real.sqrt lam)⁻¹) *
            wLoc p Q lam ((S j).indicator 1) u ut ux uxx +
          (Cb : ℝ≥0∞) * lowLoc p Q lam ((S j).indicator 1) u ux)
    (hsmall : pieceConst p.toReal ((N₁ : ℝ≥0∞) * ENNReal.ofReal c₀ + 1)
        (famConst p.toReal M₀) * ENNReal.ofReal (ε + Cb * (Real.sqrt lam)⁻¹) ^ p.toReal ≤ 2⁻¹)
    (hμ : (2 * pieceConst p.toReal ((N₁ : ℝ≥0∞) * ENNReal.ofReal c₀ + 1)
        (famConst p.toReal M₀)) ^ (1 / p.toReal) *
        ENNReal.ofReal ((Cb + 2 * Λ * ((d : ℝ) + 1) ^ 2) * (lam⁻¹ + 2 * (Real.sqrt lam)⁻¹)) ≤
          2⁻¹) :
    eLpNorm ut p (volume.restrict Q) +
        eLpNorm (hessNorm uxx) p (volume.restrict Q) +
        ENNReal.ofReal (Real.sqrt lam) * eLpNorm (gradNorm ux) p (volume.restrict Q) +
        ENNReal.ofReal lam * eLpNorm u p (volume.restrict Q) ≤
      (frozenConst p.toReal ((N₁ : ℝ≥0∞) * ENNReal.ofReal c₀ + 1) (famConst p.toReal M₀) :
          ℝ≥0∞) *
        (eLpNorm (fun z => ut z + ∑ i, ∑ j, (a z i j : ℂ) * uxx i j z +
            ∑ i, (b i z : ℂ) * ux i z + (c z : ℂ) * u z - (lam : ℂ) * u z) p
            (volume.restrict Q) +
          eLpNorm (gradNorm gx) p (volume.restrict Q) +
          ENNReal.ofReal (Real.sqrt lam) * eLpNorm g p (volume.restrict Q) +
          ENNReal.ofReal (Real.sqrt lam)⁻¹ * eLpNorm gt p (volume.restrict Q)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hq1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hp1
  have hq0 : 0 ≤ p.toReal := zero_le_one.trans hq1
  set q := p.toReal with hqdef
  set μ := volume.restrict Q
  set χ : ι → ℝ × (Fin d → ℝ) → ℝ := fun j => (S j).indicator 1 with hχdef
  have hχm : ∀ j, AEStronglyMeasurable (χ j) μ := fun j =>
    (measurable_const.indicator (hS j)).aestronglyMeasurable
  have hover' : ∀ᵐ z ∂μ, ∑' j, ‖χ j z‖ₑ ^ q ≤ M₀ := Filter.Eventually.of_forall hover
  have hχ0 : ∀ j z, 0 ≤ χ j z := fun j z =>
    Set.indicator_nonneg (fun _ _ => zero_le_one) z
  set k := (2 : ℝ≥0∞) ^ (q - 1)
  have hk : 1 ≤ k := one_le_two_rpow hq1
  have hM3 : k * k * (3 * M₀) ≤ famConst q M₀ := by
    unfold famConst
    calc k * k * (3 * M₀) = 1 * (k * k * (3 * M₀)) := (one_mul _).symm
      _ ≤ k * (k * k * (4 * M₀)) := by gcongr; norm_num
      _ = k * k * k * (4 * M₀) := by ring
  have hu0 := hu.1.aestronglyMeasurable
  have hut := hu.2.1.aestronglyMeasurable
  have hux := fun i => (hu.2.2.1 i).aestronglyMeasurable
  have huxx := fun i k => (hu.2.2.2.1 i k).aestronglyMeasurable
  have hg0 := hg.1.aestronglyMeasurable
  have hgt := hg.2.1.aestronglyMeasurable
  have hgx := fun i => (hg.2.2.1 i).aestronglyMeasurable
  set X := wNormH p Q lam u ut ux uxx
  set low := lowNorm p Q lam u ux
  set Fop := eLpNorm (fun z => ut z + ∑ i, ∑ j, (a z i j : ℂ) * uxx i j z +
      ∑ i, (b i z : ℂ) * ux i z + (c z : ℂ) * u z - (lam : ℂ) * u z) p μ
  set G := gNormH p Q lam g gt gx
  set A := (N₁ : ℝ≥0∞) * ENNReal.ofReal c₀
  set δ := ENNReal.ofReal (ε + Cb * (Real.sqrt lam)⁻¹)
  set Λ' := ENNReal.ofReal (2 * Λ * ((d : ℝ) + 1) ^ 2)
  refine wNormH_le_frozen_of_pieces hp1 hp lam a b c φ (fun j => dT (φ j))
    (fun j i => dX (φ j) i) (fun j i k => dXX (φ j) i k)
    (fun j => (hφ j).1.1.continuous.aestronglyMeasurable) hcov hu0 hut hux huxx
    (wNormH_ne_top hp1 lam hu) g gt gx (N := A + 1) (M := famConst q M₀) (δ := δ)
    (Lo := (Cb : ℝ≥0∞) * low) (Lc := Λ' * low)
    (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top,
      ENNReal.one_ne_top⟩) (famConst_ne_top hq1 hM₀)
    (Fj := fun j => opLoc p Q lam a b c (χ j) u ut ux uxx + gLoc p Q lam (χ j) g gt gx)
    (Yj := fun j => wLoc p Q lam (χ j) u ut ux uxx)
    (Lj := fun j => (Cb : ℝ≥0∞) * lowLoc p Q lam (χ j) u ux) (fun j => ?_) ?_ ?_ ?_ ?_ hsmall
    ?_ hμ
  · -- the piece estimates
    refine (hpiece j).trans ?_
    set F := opLoc p Q lam a b c (χ j) u ut ux uxx + gLoc p Q lam (χ j) g gt gx
    set Y := wLoc p Q lam (χ j) u ut ux uxx
    set L := (Cb : ℝ≥0∞) * lowLoc p Q lam (χ j) u ux
    calc A * F + A * δ * Y + L = A * (F + δ * Y) + L := by ring
      _ ≤ A * (F + δ * Y + L) + (F + δ * Y + L) :=
          add_le_add (mul_le_mul_right le_self_add A) le_add_self
      _ = (A + 1) * (F + δ * Y + L) := by ring
  · -- overlap of the data
    have h1 : ∑' j, opLoc p Q lam a b c (χ j) u ut ux uxx ^ q ≤ M₀ * Fop ^ q :=
      tsum_eLpNorm_rpow_le_of_le hp0 hp hLm hχm hover'
    have h2 := tsum_gLoc_rpow_le hp1 hp hχm hover' lam hg0 hgt hgx
    have e1 : Fop ^ q ≤ (Fop + G) ^ q := ENNReal.rpow_le_rpow le_self_add hq0
    have e2 : G ^ q ≤ (Fop + G) ^ q := ENNReal.rpow_le_rpow le_add_self hq0
    calc ∑' j, (opLoc p Q lam a b c (χ j) u ut ux uxx + gLoc p Q lam (χ j) g gt gx) ^ q
        ≤ k * (∑' j, opLoc p Q lam a b c (χ j) u ut ux uxx ^ q +
            ∑' j, gLoc p Q lam (χ j) g gt gx ^ q) := tsum_add_rpow_le hq1 _ _
      _ ≤ k * (k * k * M₀ * (Fop + G) ^ q + k * k * (3 * M₀) * (Fop + G) ^ q) := by
          gcongr
          · calc ∑' j, opLoc p Q lam a b c (χ j) u ut ux uxx ^ q ≤ M₀ * Fop ^ q := h1
              _ = 1 * 1 * M₀ * Fop ^ q := by ring
              _ ≤ k * k * M₀ * (Fop + G) ^ q := by gcongr
          · exact h2.trans (by gcongr)
      _ = famConst q M₀ * (Fop + G) ^ q := by unfold famConst; ring
  · exact tsum_wLoc_rpow_le hp1 hp hχm hover' lam hu0 hut hux huxx
  · -- lower-order terms of the pieces
    have h := tsum_lower_rpow_le hp1 hp lam χ hχm hover' hu0 hux
    change ∑' j, ((Cb : ℝ≥0∞) * lowLoc p Q lam (χ j) u ux) ^ q ≤
      famConst q M₀ * ((Cb : ℝ≥0∞) * low) ^ q
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq0]
    rw [ENNReal.tsum_mul_left]
    calc (Cb : ℝ≥0∞) ^ q * ∑' j, lowLoc p Q lam (χ j) u ux ^ q
        ≤ (Cb : ℝ≥0∞) ^ q * (k * k * (3 * M₀) * low ^ q) := by gcongr
      _ ≤ (Cb : ℝ≥0∞) ^ q * (famConst q M₀ * low ^ q) := by gcongr
      _ = _ := by ring
  · -- commutators
    have h := tsum_locComm_rpow_le hp1 hp lam hΛ χ (fun j => dT (φ j))
      (fun j i => dX (φ j) i) (fun j i k => dXX (φ j) i k) hχm
      (fun j => (hφ j).1.continuous_dT.aestronglyMeasurable)
      (fun j i => ((hφ j).1.differentiable_dX i).continuous.aestronglyMeasurable)
      (fun j i k => ((hφ j).1.continuous_dXX i k).aestronglyMeasurable) hχ0
      (fun j z => ((hφ j).2 z).2.1) (fun j i z => ((hφ j).2 z).2.2.1 i)
      (fun j i k z => ((hφ j).2 z).2.2.2 i k) hover' hu0 hux
    refine h.trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0]
    calc Λ' ^ q * (k * k * (3 * M₀)) * low ^ q ≤ Λ' ^ q * famConst q M₀ * low ^ q := by
          gcongr
      _ = _ := by ring
  · -- absorption of the lower-order norm
    have hlow := lowNorm_le_wNormH (Ω := Q) (p := p) hlam u ut ux uxx
    have hB : (0 : ℝ) ≤ Cb + 2 * Λ * ((d : ℝ) + 1) ^ 2 := by positivity
    calc (Cb : ℝ≥0∞) * low + Λ' * low = ENNReal.ofReal (Cb + 2 * Λ * ((d : ℝ) + 1) ^ 2) * low := by
          rw [← add_mul, ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_coe_nnreal]
      _ ≤ ENNReal.ofReal (Cb + 2 * Λ * ((d : ℝ) + 1) ^ 2) *
            (ENNReal.ofReal (lam⁻¹ + 2 * (Real.sqrt lam)⁻¹) * X) := by gcongr
      _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul hB]

/-- **A cut-off family at scale `r`**: countably many `C²` cut-offs `φ_j` with boxes `S_j`
admissible at scale `r`, `|φ_j| ≤ c₀ 1_{S_j}`, derivatives bounded by some `Λ 1_{S_j}`,
`Σ_j |φ_j|^p ≥ 1` a.e. on every `Q_T`, and overlap `Σ_j 1_{S_j} ≤ M₀`. -/
def HasCutFamily (p : ℝ≥0∞) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (Adm : ℝ → Set (ℝ × (Fin d → ℝ)) → Prop) (c₀ : ℝ) (M₀ : ℝ≥0∞) (r : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (φ : ι → ℝ × (Fin d → ℝ) → ℝ)
    (S : ι → Set (ℝ × (Fin d → ℝ))) (Λ : ℝ), 0 ≤ Λ ∧ (∀ j, MeasurableSet (S j)) ∧
    (∀ j, Adm r (S j)) ∧ (∀ j, IsCutOn (S j) c₀ Λ (φ j)) ∧
    (∀ T : WithBot ℝ, ∀ᵐ z ∂(volume.restrict (parabolicCyl Ω T)),
      1 ≤ ∑' j, ‖φ j z‖ₑ ^ p.toReal) ∧
    ∀ z, ∑' j, ‖(S j).indicator (1 : ℝ × (Fin d → ℝ) → ℝ) z‖ₑ ^ p.toReal ≤ M₀

/-- For `K < ∞` and `q > 0` there is `ε > 0` with `K (2ε)^q ≤ 1/2`. -/
theorem exists_eps_small {q : ℝ} (hq : 0 < q) {K : ℝ≥0∞} (hK : K ≠ ∞) :
    ∃ ε : ℝ, 0 < ε ∧ K * ENNReal.ofReal (2 * ε) ^ q ≤ 2⁻¹ := by
  have hc : Continuous fun ε : ℝ => K * ENNReal.ofReal (2 * ε) ^ q :=
    ENNReal.continuous_const_mul hK |>.comp ((ENNReal.continuous_rpow_const).comp
      (ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)))
  have h0 : K * ENNReal.ofReal (2 * 0) ^ q = 0 := by
    simp [ENNReal.zero_rpow_of_pos hq]
  have ht := hc.tendsto 0
  rw [h0] at ht
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      K * ENNReal.ofReal (2 * ε) ^ q < 2⁻¹ :=
    (ht.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by norm_num))
  obtain ⟨ε, hε, hεpos⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨ε, hεpos, hε.le⟩

/-- **The a-priori estimate on `Q_T` with the quantifiers of the target theorem.** From a piece
estimate for an admissible class of boxes and cut-off families at every scale (normalisation
`c₀` and overlap `M₀` independent of the scale): there are `λ₀ > 0` and `N` such that for every
`T ∈ [−∞, ∞)` and `λ ≥ λ₀` the inequality of part (ii) holds. Order of choice: `ε` (from `N_b`,
`c₀`, `M₀`), then the scale `r(ε)`, then the family and its derivative bound `Λ`, then
`C_b(ε, Λ, c₀)`, then `λ₀`. -/
theorem exists_estimate_of_pieces {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : Fin d → ℝ × (Fin d → ℝ) → ℝ}
    {c : ℝ × (Fin d → ℝ) → ℝ} {β : Fin d → ℝ × (Fin d → ℝ) → ℝ} {γ : ℝ × (Fin d → ℝ) → ℝ}
    {Adm : ℝ → Set (ℝ × (Fin d → ℝ)) → Prop} (hpc : PieceBoundOn p Ω a b c β γ Adm)
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀) {M₀ : ℝ≥0∞} (hM₀ : M₀ ≠ ∞)
    (hfam : ∀ r, 0 < r → HasCutFamily p Ω Adm c₀ M₀ r)
    (hLm : ∀ (T : WithBot ℝ) (lam : ℝ) u ut ux uxx,
      IsW12pSobolev p (parabolicCyl Ω T) u ut ux uxx →
      AEStronglyMeasurable (fun z => ut z + ∑ i, ∑ j, (a z i j : ℂ) * uxx i j z +
        ∑ i, (b i z : ℂ) * ux i z + (c z : ℂ) * u z - (lam : ℂ) * u z)
        (volume.restrict (parabolicCyl Ω T))) :
    ∃ lam0 : ℝ, 0 < lam0 ∧ ∃ N : ℝ≥0, ∀ T : WithBot ℝ, ∀ lam : ℝ, lam0 ≤ lam →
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
  have hq1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hp1
  obtain ⟨Nb, hNb⟩ := hpc
  set K := pieceConst p.toReal ((Nb : ℝ≥0∞) * ENNReal.ofReal c₀ + 1) (famConst p.toReal M₀)
  have hK : K ≠ ∞ := pieceConst_ne_top hq1
    (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top,
      ENNReal.one_ne_top⟩) (famConst_ne_top hq1 hM₀)
  obtain ⟨ε, hε, hKε⟩ := exists_eps_small (zero_lt_one.trans_le hq1) hK
  obtain ⟨r, hr, hCb⟩ := hNb ε hε
  obtain ⟨ι, hι, φ, S, Λ, hΛ, hSm, hAdm, hφ, hcov, hover⟩ := hfam r hr
  obtain ⟨Cb, hpb⟩ := hCb Λ hΛ c₀ hc₀
  obtain ⟨lam1, hlam1, hlam⟩ := exists_lam_absorb hq1 hK hε (A := Cb) (B := Cb + 2 * Λ *
    ((d : ℝ) + 1) ^ 2) Cb.coe_nonneg (by positivity) hKε
  refine ⟨max lam1 Cb, zero_lt_one.trans_le (hlam1.trans (le_max_left _ _)),
    frozenConst p.toReal ((Nb : ℝ≥0∞) * ENNReal.ofReal c₀ + 1) (famConst p.toReal M₀),
    fun T lam hl u ut ux uxx hu g gt gx hg hB => ?_⟩
  have hl1 : lam1 ≤ lam := (le_max_left _ _).trans hl
  have hlC : (Cb : ℝ) ≤ lam := (le_max_right _ _).trans hl
  have hlam1' : 1 ≤ lam := hlam1.trans hl1
  obtain ⟨hs, hμ⟩ := hlam lam hl1
  exact frozen_estimate_of_family hp1 hp (zero_lt_one.trans_le hlam1') a b c φ S hSm hΛ hφ
    (hcov T) hM₀ hover hu (hLm T lam u ut ux uxx hu) hg
    (fun j => hpb (S j) (hAdm j) (φ j) (hφ j) T lam hlam1' hlC u ut ux uxx hu g gt gx hg
      hB) hs hμ

end ReactionDiffusionLib.ParabolicOblique.Assembly
end
