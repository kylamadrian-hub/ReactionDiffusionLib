/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.LatticeFamily
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.MarginPieces
public import ReactionDiffusionLib.ParabolicOblique.Internal.Flatten.Package
public import ReactionDiffusionLib.ParabolicOblique.Internal.Flatten.PackageCentre

/-!
# The a-priori estimate from the boundary pieces

The a-priori estimate on `Q_T` from estimates of the boundary pieces, in successively
refined forms (margin, radius-dependent constants, mixed derivatives, charts meeting the
boundary).

Sections, in dependency order (each keeps its own docstring, `open`s and
`variable`s):

* The a-priori estimate on `Q_T` from the boundary pieces
* The a-priori estimate on `Q_T` from the boundary pieces, margin form
* The a-priori estimate on `Q_T` from the boundary pieces, radius-dependent constants
* The a-priori estimate on `Q_T` from boundary pieces with bounded mixed derivatives
* The a-priori estimate from boundary pieces over charts meeting the boundary

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008.
-/

/-!
## The a-priori estimate on `Q_T` from the boundary pieces

Let `Ω` be a bounded `C^{1,1}` domain and let the coefficients satisfy the hypotheses of the
target theorem. Cover `∂Ω` by finitely many flattening chart neighbourhoods `W_x`
(`exists_finite_flatPair_cover`) and take the subordinate partition `η_o`, `o ∈ Option s`
(`exists_flat_partition`). Suppose that for every chart neighbourhood the piece estimate of
the boxes over it holds (`BoundaryPieceBound`, an explicit hypothesis here). Then
(`exists_estimate_of_boundary_pieces`) there are `λ₀ > 0` and `N` such that for every
`T ∈ [−∞, ∞)` and `λ ≥ λ₀` the estimate of part (ii) of the target theorem holds, and
(`exists_estimate_unique_of_boundary_pieces`) solutions of the problem of part (i) are unique.

The interior pieces are `pieceBoundOn_interior`, the cut-off family at every scale is the
lattice family `hasCutFamily_lattice` (normalisation `|Option s|`, overlap
`3 · 3^d · |Option s|`), measurability of `Lu` is `aestronglyMeasurable_opL_of_frozen`, and the
choice of constants is `exists_estimate_of_pieces`.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (localisation, flattening, freezing and absorption; elliptic case).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {d : ℕ}

theorem IsBoxOver.mono_set {W W' : Set (EuclideanSpace ℝ (Fin d))} {r : ℝ}
    {S : Set (ℝ × (Fin d → ℝ))} (h : IsBoxOver W r S) (hW : W ⊆ W') : IsBoxOver W' r S := by
  obtain ⟨t₀, y₀, hS, h⟩ := h
  exact ⟨t₀, y₀, hS, fun z hz => ⟨(h z hz).1, (h z hz).2.1, hW (h z hz).2.2⟩⟩

/-- **The estimate of part (ii) from the boundary pieces.** See the section docstring. The
boundary piece estimates enter as the explicit hypothesis `hbdry`. -/
theorem exists_estimate_of_boundary_pieces (hd : 0 < d) {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p < ∞) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsC11Domain hd Ω)
    {κ K : ℝ} (hκ : 0 < κ ∧ κ < 1) (hK : 0 ≤ K)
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
    (hbdry : ∀ W : Set (EuclideanSpace ℝ (Fin d)), IsOpen W → Bornology.IsBounded W →
      Flatten.IsFlatChartPair p hd Ω W → BoundaryPieceBound p Ω W a b c β γ) :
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
  obtain ⟨s, W, hW, hcov⟩ := Flatten.exists_finite_flatPair_cover hp.le hp'.ne hd hΩ
  obtain ⟨η, hη, hc, hη01, hnone, hsome, hsum⟩ := Flatten.exists_flat_partition hΩ.isOpen
    hΩ.isBounded (fun x hx => (hW x hx).2.1) (fun x hx => (hW x hx).2.2.1) hcov
  have hpc := (pieceBoundOn_interior hp hp' hΩ.isOpen hκ hK β γ ha_symm ha_ell ha_uc hb_meas
    hb_bdd hc_meas hc_bdd).or (PieceBoundOn.finset s W fun x hx =>
      hbdry (W x) (hW x hx).2.1 (hW x hx).2.2.1 (hW x hx).2.2.2)
    (fun r r' S hr hS => hS.mono hr) (fun r r' S hr ⟨x, hx, hS⟩ => ⟨x, hx, hS.mono hr⟩)
  have hAdm : ∀ r S (o : Option s), IsBoxOver (tsupport (η o)) r S →
      (IsInteriorBox Ω r S ∨ ∃ x ∈ s, IsBoxOver (W x) r S) := fun r S o hS => by
    rcases o with _ | x
    · obtain ⟨t₀, y₀, hSm, hS'⟩ := hS
      exact Or.inl ⟨IsBoxOver.mono_set ⟨t₀, y₀, hSm, hS'⟩ hnone, tsupport (η none), hc none,
        hnone, fun z hz => (hS' z hz).2.2⟩
    · exact Or.inr ⟨x.1, x.2, hS.mono_set (hsome x)⟩
  exact exists_estimate_of_pieces hp.le hp'.ne hpc (Nat.cast_nonneg _)
    (by simp [ENNReal.mul_eq_top])
    (fun r hr => hasCutFamily_lattice hη hc hη01 hsum p hp.le hp'.ne hAdm hr)
    (fun T lam u ut ux uxx hu => aestronglyMeasurable_opL_of_frozen hΩ.isOpen ha_uc hb_meas
      hc_meas (fun z (hz : z ∈ parabolicCyl Ω T) => ⟨WithBot.bot_lt_coe _, hz.2⟩) lam hu)

/-- **Uniqueness and the estimate of part (ii) from the boundary pieces**: for `λ ≥ λ₀` two
solutions in `W^{1,2}_p(Q_T)` of `Lu = f`, `Bu − g ∈ W̊^{0,1}_p(Q_T)` agree a.e., and the
estimate of part (ii) holds. -/
theorem exists_estimate_unique_of_boundary_pieces (hd : 0 < d) {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p < ∞) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsC11Domain hd Ω)
    {κ K : ℝ} (hκ : 0 < κ ∧ κ < 1) (hK : 0 ≤ K)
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
    (hbdry : ∀ W : Set (EuclideanSpace ℝ (Fin d)), IsOpen W → Bornology.IsBounded W →
      Flatten.IsFlatChartPair p hd Ω W → BoundaryPieceBound p Ω W a b c β γ) :
    ∃ lam0 : ℝ, 0 < lam0 ∧ ∃ N : ℝ≥0, ∀ T : WithBot ℝ, ∀ lam : ℝ, lam0 ≤ lam →
      (∀ f g : ℝ × (Fin d → ℝ) → ℂ, ∀ u ut ux uxx,
        IsW12pSobolev p (parabolicCyl Ω T) u ut ux uxx →
        (∀ᵐ z ∂(volume.restrict (parabolicCyl Ω T)),
          ut z + ∑ i, ∑ j, (a z i j : ℂ) * uxx i j z + ∑ i, (b i z : ℂ) * ux i z +
            (c z : ℂ) * u z - (lam : ℂ) * u z = f z) →
        IsW01pZero p (parabolicCyl Ω T)
          (fun z => ∑ i, (β i z : ℂ) * ux i z + (γ z : ℂ) * u z - g z) →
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
  obtain ⟨lam0, h0, N, hN⟩ := exists_estimate_of_boundary_pieces hd hp hp' hΩ hκ hK ha_symm
    ha_ell ha_uc hb_meas hb_bdd hc_meas hc_bdd hbdry
  exact ⟨lam0, h0, N, fun T lam hl =>
    ⟨fun f g u ut ux uxx hu hLu hBu u' ut' ux' uxx' hu' hLu' hBu' =>
      ae_eq_of_estimate hp.le a b c β γ (h0.trans_le hl) (hN T lam hl) hu hLu hBu hu' hLu'
        hBu', hN T lam hl⟩⟩

end ReactionDiffusionLib.ParabolicOblique.Assembly
end

/-!
## The a-priori estimate on `Q_T` from the boundary pieces, margin form

The same result as `exists_estimate_of_boundary_pieces`, with the boundary pieces in margin
form (`BoundaryPieceBoundM`): the cut-off lives on a box of radius `ρ ≤ r` and the right-hand
side is localised on the doubled box, which lies over the chart neighbourhood.

* `exists_estimate_of_piecesM`: from `PieceBoundOnM` for an admissible class and margin
  cut-off families at every scale (normalisation `c₀` and overlap `M₀` independent of the
  scale), `∃ λ₀ > 0, ∃ N, ∀ T, ∀ λ ≥ λ₀` the inequality of part (ii) of the target theorem.
  The inner cut-off bounds pass to the outer sets (`IsCutOn.mono_set`), so the summation is
  `frozen_estimate_of_family` with the outer sets.
* `exists_estimate_of_boundary_piecesM`: the admissible class is the union of the interior
  boxes (`pieceBoundOnM_interior`), the margin boxes over the finitely many chart
  neighbourhoods `W_x` of `exists_finite_flatPair_cover` (`PieceBoundOnM.finset`), and the
  pieces with empty inner set (`PieceBoundOnM.emptyInner`). The family is the lattice family
  with doubled boxes at the scale `ρ = min(r, δ / (3(L + 1)))`, where `δ > 0` is a common
  margin with `cthickening δ (supp η_x) ⊆ W_x` for all `x` and `L` is the Lipschitz constant
  of `ℝ^d → EuclideanSpace` (sup norm to Euclidean norm): then every doubled box meeting
  `supp η_x` lies over `W_x`. Normalisation `|Option s|`, overlap `5 · 5^d · |Option s|`.
* `exists_estimate_unique_of_boundary_piecesM`: uniqueness and the estimate.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (localisation, flattening, freezing and absorption; elliptic case).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {d : ℕ}

/-- **The a-priori estimate on `Q_T` from margin piece estimates and margin cut-off families.**
Order of choice as in `exists_estimate_of_pieces`: `ε` (from `N_b`, `c₀`, `M₀`), the scale
`r(ε)`, the family and its derivative bound `Λ`, `C_b(ε, Λ, c₀)`, then `λ₀`. -/
theorem exists_estimate_of_piecesM {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : Fin d → ℝ × (Fin d → ℝ) → ℝ}
    {c : ℝ × (Fin d → ℝ) → ℝ} {β : Fin d → ℝ × (Fin d → ℝ) → ℝ} {γ : ℝ × (Fin d → ℝ) → ℝ}
    {Adm : ℝ → Set (ℝ × (Fin d → ℝ)) → Set (ℝ × (Fin d → ℝ)) → Prop}
    (hpc : PieceBoundOnM p Ω a b c β γ Adm)
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀) {M₀ : ℝ≥0∞} (hM₀ : M₀ ≠ ∞)
    (hfam : ∀ r, 0 < r → HasCutFamilyM p Ω Adm c₀ M₀ r)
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
  obtain ⟨ι, hι, φ, S₀, S, Λ, hΛ, hSm, hAdm, hsub, hφ, hcov, hover⟩ := hfam r hr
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
  exact frozen_estimate_of_family hp1 hp (zero_lt_one.trans_le hlam1') a b c φ S hSm hΛ
    (fun j => (hφ j).mono_set (hsub j) hc₀ hΛ) (hcov T) hM₀ hover hu
    (hLm T lam u ut ux uxx hu) hg
    (fun j => hpb (S₀ j) (S j) (hAdm j) (φ j) (hφ j) T lam hlam1' hlC u ut ux uxx hu g gt gx
      hg hB) hs hμ

/-- **The estimate of part (ii) from the boundary pieces, margin form.** See the module
docstring. The boundary piece estimates enter as the explicit hypothesis `hbdryM`. -/
theorem exists_estimate_of_boundary_piecesM (hd : 0 < d) {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p < ∞) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsC11Domain hd Ω)
    {κ K : ℝ} (hκ : 0 < κ ∧ κ < 1) (hK : 0 ≤ K)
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
    (hbdryM : ∀ W : Set (EuclideanSpace ℝ (Fin d)), IsOpen W → Bornology.IsBounded W →
      Flatten.IsFlatChartPair p hd Ω W → BoundaryPieceBoundM p Ω W a b c β γ) :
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
  obtain ⟨s, W, hW, hcov⟩ := Flatten.exists_finite_flatPair_cover hp.le hp'.ne hd hΩ
  obtain ⟨η, hη, hc, hη01, hnone, hsome, hsum⟩ := Flatten.exists_flat_partition hΩ.isOpen
    hΩ.isBounded (fun x hx => (hW x hx).2.1) (fun x hx => (hW x hx).2.2.1) hcov
  -- the piece estimates: interior, margin boxes over the charts, empty inner sets
  have hpc := ((pieceBoundOnM_interior hp hp' hΩ.isOpen hκ hK β γ ha_symm ha_ell ha_uc
    hb_meas hb_bdd hc_meas hc_bdd).or (PieceBoundOnM.finset s W fun x hx =>
      hbdryM (W x) (hW x hx).2.1 (hW x hx).2.2.1 (hW x hx).2.2.2)
    (fun r r' S₀ S hr hS => ⟨hS.1.mono hr, hS.2⟩)
    (fun r r' S₀ S hr ⟨x, hx, hS⟩ => ⟨x, hx, hS.mono hr⟩)).or PieceBoundOnM.emptyInner
    (fun r r' S₀ S hr hS => hS.imp (fun h => ⟨h.1.mono hr, h.2⟩)
      fun ⟨x, hx, h⟩ => ⟨x, hx, h.mono hr⟩) (fun _ _ _ _ _ h => h)
  -- a common margin `δ` of the supports `supp η_x` inside the chart neighbourhoods
  have hδx : ∀ x : s, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      Metric.cthickening δ (tsupport (η (some x))) ⊆ W x := fun x => by
    obtain ⟨δ, hδ, hsub⟩ := (hc (some x)).exists_cthickening_subset_open (hW x x.2).2.1
      (hsome x)
    filter_upwards [Ioo_mem_nhdsGT hδ] with δ' hδ'
    exact (Metric.cthickening_mono hδ'.2.le _).trans hsub
  obtain ⟨δ, hδW, hδ⟩ := ((Filter.eventually_all.2 hδx).and self_mem_nhdsWithin).exists
  obtain ⟨L, hL⟩ : ∃ L : ℝ≥0, LipschitzWith L
      (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
    ⟨_, PiLp.lipschitzWith_toLp 2 fun _ : Fin d => ℝ⟩
  have hδ' : 0 < δ / (3 * ((L : ℝ) + 1)) := div_pos hδ (by positivity)
  -- admissibility of the lattice pairs at the scale `ρ = min(r, δ / (3(L + 1)))`
  have hAdm : ∀ r, 0 < r → ∀ m : ℤ × (Fin d → ℤ) × Option s,
      (((IsInteriorBox Ω r (latSupp (min r (δ / (3 * ((L : ℝ) + 1)))) η m) ∧
          latSupp (min r (δ / (3 * ((L : ℝ) + 1)))) η m ⊆
            latOuter (min r (δ / (3 * ((L : ℝ) + 1)))) m) ∨
        ∃ x ∈ s, IsMarginBoxOver (W x) r (latSupp (min r (δ / (3 * ((L : ℝ) + 1)))) η m)
          (latOuter (min r (δ / (3 * ((L : ℝ) + 1)))) m)) ∨
        latSupp (min r (δ / (3 * ((L : ℝ) + 1)))) η m = ∅) := by
    intro r hr m
    set ρ := min r (δ / (3 * ((L : ℝ) + 1))) with hρdef
    have hρ : 0 < ρ := lt_min hr hδ'
    rcases (latSupp ρ η m).eq_empty_or_nonempty with he | ⟨w, hw⟩
    · exact Or.inr he
    refine Or.inl ?_
    obtain ⟨j, k, o⟩ := m
    have hbox := latSupp_subset_closedBox hρ η (j, k, o)
    rcases o with _ | x
    · refine Or.inl ⟨IsInteriorBox.mono ⟨⟨ρ * j, fun i => ρ * k i,
        (isClosed_latSupp ρ η _).measurableSet, fun z hz => ⟨(hbox hz).1, (hbox hz).2,
          hnone hz.2⟩⟩, tsupport (η none), hc none, hnone, fun z hz => hz.2⟩
        (min_le_left _ _), latSupp_subset_latOuter hρ η _⟩
    · refine Or.inr ⟨x.1, x.2, ρ * j, fun i => ρ * k i, ρ, hρ, min_le_left _ _, hbox, rfl,
        fun z hz => ?_⟩
      have hz2 : dist z.2 (fun i => ρ * k i) ≤ 2 * ρ := hz.2
      have hzw : dist z.2 w.2 ≤ 3 * ρ := by
        calc dist z.2 w.2 ≤ dist z.2 (fun i => ρ * k i) + dist w.2 (fun i => ρ * k i) :=
              dist_triangle_right _ _ _
          _ ≤ 2 * ρ + ρ := add_le_add hz2 (hbox hw).2
          _ = 3 * ρ := by ring
      have hdist : dist (WithLp.toLp 2 z.2) (WithLp.toLp 2 w.2) ≤ δ := by
        refine (hL.dist_le_mul _ _).trans ?_
        have hρδ : ρ ≤ δ / (3 * ((L : ℝ) + 1)) := min_le_right _ _
        have hL0 : (0 : ℝ) ≤ L := L.coe_nonneg
        calc (L : ℝ) * dist z.2 w.2 ≤ ((L : ℝ) + 1) * (3 * (δ / (3 * ((L : ℝ) + 1)))) := by
              gcongr
              · linarith
              · linarith
          _ = δ := by field_simp
      exact hδW x (Metric.mem_cthickening_of_dist_le _ _ δ _ hw.2 hdist)
  exact exists_estimate_of_piecesM hp.le hp'.ne hpc (Nat.cast_nonneg _)
    (by simp [ENNReal.mul_eq_top])
    (fun r hr => hasCutFamilyM_lattice hη hc hη01 hsum p hp.le hp'.ne (lt_min hr hδ')
      (hAdm r hr))
    (fun T lam u ut ux uxx hu => aestronglyMeasurable_opL_of_frozen hΩ.isOpen ha_uc hb_meas
      hc_meas (fun z (hz : z ∈ parabolicCyl Ω T) => ⟨WithBot.bot_lt_coe _, hz.2⟩) lam hu)

/-- **Uniqueness and the estimate of part (ii) from the boundary pieces, margin form**: for
`λ ≥ λ₀` two solutions in `W^{1,2}_p(Q_T)` of `Lu = f`, `Bu − g ∈ W̊^{0,1}_p(Q_T)` agree a.e.,
and the estimate of part (ii) holds. -/
theorem exists_estimate_unique_of_boundary_piecesM (hd : 0 < d) {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p < ∞) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsC11Domain hd Ω)
    {κ K : ℝ} (hκ : 0 < κ ∧ κ < 1) (hK : 0 ≤ K)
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
    (hbdryM : ∀ W : Set (EuclideanSpace ℝ (Fin d)), IsOpen W → Bornology.IsBounded W →
      Flatten.IsFlatChartPair p hd Ω W → BoundaryPieceBoundM p Ω W a b c β γ) :
    ∃ lam0 : ℝ, 0 < lam0 ∧ ∃ N : ℝ≥0, ∀ T : WithBot ℝ, ∀ lam : ℝ, lam0 ≤ lam →
      (∀ f g : ℝ × (Fin d → ℝ) → ℂ, ∀ u ut ux uxx,
        IsW12pSobolev p (parabolicCyl Ω T) u ut ux uxx →
        (∀ᵐ z ∂(volume.restrict (parabolicCyl Ω T)),
          ut z + ∑ i, ∑ j, (a z i j : ℂ) * uxx i j z + ∑ i, (b i z : ℂ) * ux i z +
            (c z : ℂ) * u z - (lam : ℂ) * u z = f z) →
        IsW01pZero p (parabolicCyl Ω T)
          (fun z => ∑ i, (β i z : ℂ) * ux i z + (γ z : ℂ) * u z - g z) →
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
  obtain ⟨lam0, h0, N, hN⟩ := exists_estimate_of_boundary_piecesM hd hp hp' hΩ hκ hK ha_symm
    ha_ell ha_uc hb_meas hb_bdd hc_meas hc_bdd hbdryM
  exact ⟨lam0, h0, N, fun T lam hl =>
    ⟨fun f g u ut ux uxx hu hLu hBu u' ut' ux' uxx' hu' hLu' hBu' =>
      ae_eq_of_estimate hp.le a b c β γ (h0.trans_le hl) (hN T lam hl) hu hLu hBu hu' hLu'
        hBu', hN T lam hl⟩⟩

end ReactionDiffusionLib.ParabolicOblique.Assembly
end

/-!
## The a-priori estimate on `Q_T` from the boundary pieces, radius-dependent constants

The same result as `exists_estimate_of_boundary_piecesM`, with the boundary pieces in the form
`BoundaryPieceBoundMρ`: the constant `C_b` of a piece estimate may depend on the radius `ρ` of
the box carrying the cut-off (as well as on `Λ` and `c₀`); `N_b` and the scale `r(ε)` stay
uniform.

* `exists_estimate_of_piecesMρ`: from `PieceBoundOnMρ` for an admissible class and, for every
  `r > 0`, a margin cut-off family at some scale `ρ ∈ (0, r]` (normalisation `c₀` and overlap
  `M₀` independent of the scale), `∃ λ₀ > 0, ∃ N, ∀ T, ∀ λ ≥ λ₀` the inequality of part (ii)
  of the target theorem. The order of choice is `ε`, `r(ε)`, the scale `ρ` and the family
  (hence `Λ`), then `C_b(ε, ρ, Λ, c₀)`, then `λ₀`.
* `exists_estimate_of_boundary_piecesMρ`: the admissible class is the union of the interior
  boxes (`pieceBoundOnMρ_interior`), the margin boxes over the finitely many chart
  neighbourhoods (`PieceBoundOnMρ.finset`) and the pieces with empty inner set
  (`PieceBoundOnMρ.emptyInner`). The family is the lattice family with doubled boxes at the
  scale `ρ = min(r, δ / (3(L + 1)))`, as in `exists_estimate_of_boundary_piecesM`.
  Normalisation `|Option s|`, overlap `5 · 5^d · |Option s|`.
* `exists_estimate_unique_of_boundary_piecesMρ`: uniqueness and the estimate.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (localisation, flattening, freezing and absorption; elliptic case).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {d : ℕ}

/-- **The a-priori estimate on `Q_T` from margin piece estimates and margin cut-off families.**
Order of choice as in `exists_estimate_of_pieces`: `ε` (from `N_b`, `c₀`, `M₀`), the scale
`r(ε)`, the family and its derivative bound `Λ`, `C_b(ε, ρ, Λ, c₀)`, then `λ₀`. -/
theorem exists_estimate_of_piecesMρ {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : Fin d → ℝ × (Fin d → ℝ) → ℝ}
    {c : ℝ × (Fin d → ℝ) → ℝ} {β : Fin d → ℝ × (Fin d → ℝ) → ℝ} {γ : ℝ × (Fin d → ℝ) → ℝ}
    {Adm : ℝ → Set (ℝ × (Fin d → ℝ)) → Set (ℝ × (Fin d → ℝ)) → Prop}
    (hpc : PieceBoundOnMρ p Ω a b c β γ Adm)
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀) {M₀ : ℝ≥0∞} (hM₀ : M₀ ≠ ∞)
    (hfam : ∀ r, 0 < r → ∃ ρ, 0 < ρ ∧ ρ ≤ r ∧ HasCutFamilyM p Ω Adm c₀ M₀ ρ)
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
  obtain ⟨ρ, hρ, hρr, ι, hι, φ, S₀, S, Λ, hΛ, hSm, hAdm, hsub, hφ, hcov, hover⟩ := hfam r hr
  obtain ⟨Cb, hpb⟩ := hCb ρ hρ hρr Λ hΛ c₀ hc₀
  obtain ⟨lam1, hlam1, hlam⟩ := exists_lam_absorb hq1 hK hε (A := Cb) (B := Cb + 2 * Λ *
    ((d : ℝ) + 1) ^ 2) Cb.coe_nonneg (by positivity) hKε
  refine ⟨max lam1 Cb, zero_lt_one.trans_le (hlam1.trans (le_max_left _ _)),
    frozenConst p.toReal ((Nb : ℝ≥0∞) * ENNReal.ofReal c₀ + 1) (famConst p.toReal M₀),
    fun T lam hl u ut ux uxx hu g gt gx hg hB => ?_⟩
  have hl1 : lam1 ≤ lam := (le_max_left _ _).trans hl
  have hlC : (Cb : ℝ) ≤ lam := (le_max_right _ _).trans hl
  have hlam1' : 1 ≤ lam := hlam1.trans hl1
  obtain ⟨hs, hμ⟩ := hlam lam hl1
  exact frozen_estimate_of_family hp1 hp (zero_lt_one.trans_le hlam1') a b c φ S hSm hΛ
    (fun j => (hφ j).mono_set (hsub j) hc₀ hΛ) (hcov T) hM₀ hover hu
    (hLm T lam u ut ux uxx hu) hg
    (fun j => hpb (S₀ j) (S j) (hAdm j) (φ j) (hφ j) T lam hlam1' hlC u ut ux uxx hu g gt gx
      hg hB) hs hμ

/-- **The estimate of part (ii) from the boundary pieces, margin form.** See the module
docstring. The boundary piece estimates enter as the explicit hypothesis `hbdryMρ`. -/
theorem exists_estimate_of_boundary_piecesMρ (hd : 0 < d) {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p < ∞) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsC11Domain hd Ω)
    {κ K : ℝ} (hκ : 0 < κ ∧ κ < 1) (hK : 0 ≤ K)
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
    (hbdryMρ : ∀ W : Set (EuclideanSpace ℝ (Fin d)), IsOpen W → Bornology.IsBounded W →
      Flatten.IsFlatChartPair p hd Ω W → BoundaryPieceBoundMρ p Ω W a b c β γ) :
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
  obtain ⟨s, W, hW, hcov⟩ := Flatten.exists_finite_flatPair_cover hp.le hp'.ne hd hΩ
  obtain ⟨η, hη, hc, hη01, hnone, hsome, hsum⟩ := Flatten.exists_flat_partition hΩ.isOpen
    hΩ.isBounded (fun x hx => (hW x hx).2.1) (fun x hx => (hW x hx).2.2.1) hcov
  -- the piece estimates: interior, margin boxes over the charts, empty inner sets
  have hpc := ((pieceBoundOnMρ_interior hp hp' hΩ.isOpen hκ hK β γ ha_symm ha_ell ha_uc
    hb_meas hb_bdd hc_meas hc_bdd).or (PieceBoundOnMρ.finset s W fun x hx =>
      hbdryMρ (W x) (hW x hx).2.1 (hW x hx).2.2.1 (hW x hx).2.2.2)).or
    PieceBoundOnMρ.emptyInner
  -- a common margin `δ` of the supports `supp η_x` inside the chart neighbourhoods
  have hδx : ∀ x : s, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      Metric.cthickening δ (tsupport (η (some x))) ⊆ W x := fun x => by
    obtain ⟨δ, hδ, hsub⟩ := (hc (some x)).exists_cthickening_subset_open (hW x x.2).2.1
      (hsome x)
    filter_upwards [Ioo_mem_nhdsGT hδ] with δ' hδ'
    exact (Metric.cthickening_mono hδ'.2.le _).trans hsub
  obtain ⟨δ, hδW, hδ⟩ := ((Filter.eventually_all.2 hδx).and self_mem_nhdsWithin).exists
  obtain ⟨L, hL⟩ : ∃ L : ℝ≥0, LipschitzWith L
      (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
    ⟨_, PiLp.lipschitzWith_toLp 2 fun _ : Fin d => ℝ⟩
  have hδ' : 0 < δ / (3 * ((L : ℝ) + 1)) := div_pos hδ (by positivity)
  -- admissibility of the lattice pairs at every scale `ρ ≤ δ / (3(L + 1))`
  have hAdm : ∀ ρ, 0 < ρ → ρ ≤ δ / (3 * ((L : ℝ) + 1)) → ∀ m : ℤ × (Fin d → ℤ) × Option s,
      (((IsInteriorBox Ω ρ (latSupp ρ η m) ∧ latSupp ρ η m ⊆ latOuter ρ m) ∨
        ∃ x ∈ s, IsMarginBoxOverρ (W x) ρ (latSupp ρ η m) (latOuter ρ m)) ∨
        latSupp ρ η m = ∅) := by
    intro ρ hρ hρδ m
    rcases (latSupp ρ η m).eq_empty_or_nonempty with he | ⟨w, hw⟩
    · exact Or.inr he
    refine Or.inl ?_
    obtain ⟨j, k, o⟩ := m
    have hbox := latSupp_subset_closedBox hρ η (j, k, o)
    rcases o with _ | x
    · refine Or.inl ⟨⟨⟨ρ * j, fun i => ρ * k i,
        (isClosed_latSupp ρ η _).measurableSet, fun z hz => ⟨(hbox hz).1, (hbox hz).2,
          hnone hz.2⟩⟩, tsupport (η none), hc none, hnone, fun z hz => hz.2⟩,
        latSupp_subset_latOuter hρ η _⟩
    · refine Or.inr ⟨x.1, x.2, ρ * j, fun i => ρ * k i, hbox, rfl, fun z hz => ?_⟩
      have hz2 : dist z.2 (fun i => ρ * k i) ≤ 2 * ρ := hz.2
      have hzw : dist z.2 w.2 ≤ 3 * ρ := by
        calc dist z.2 w.2 ≤ dist z.2 (fun i => ρ * k i) + dist w.2 (fun i => ρ * k i) :=
              dist_triangle_right _ _ _
          _ ≤ 2 * ρ + ρ := add_le_add hz2 (hbox hw).2
          _ = 3 * ρ := by ring
      have hdist : dist (WithLp.toLp 2 z.2) (WithLp.toLp 2 w.2) ≤ δ := by
        refine (hL.dist_le_mul _ _).trans ?_
        have hL0 : (0 : ℝ) ≤ L := L.coe_nonneg
        calc (L : ℝ) * dist z.2 w.2 ≤ ((L : ℝ) + 1) * (3 * (δ / (3 * ((L : ℝ) + 1)))) := by
              gcongr
              · linarith
              · linarith
          _ = δ := by field_simp
      exact hδW x (Metric.mem_cthickening_of_dist_le _ _ δ _ hw.2 hdist)
  exact exists_estimate_of_piecesMρ hp.le hp'.ne hpc (Nat.cast_nonneg _)
    (by simp [ENNReal.mul_eq_top])
    (fun r hr => ⟨min r (δ / (3 * ((L : ℝ) + 1))), lt_min hr hδ', min_le_left _ _,
      hasCutFamilyM_lattice hη hc hη01 hsum p hp.le hp'.ne (lt_min hr hδ')
        (hAdm _ (lt_min hr hδ') (min_le_right _ _))⟩)
    (fun T lam u ut ux uxx hu => aestronglyMeasurable_opL_of_frozen hΩ.isOpen ha_uc hb_meas
      hc_meas (fun z (hz : z ∈ parabolicCyl Ω T) => ⟨WithBot.bot_lt_coe _, hz.2⟩) lam hu)

/-- **Uniqueness and the estimate of part (ii) from the boundary pieces, margin form**: for
`λ ≥ λ₀` two solutions in `W^{1,2}_p(Q_T)` of `Lu = f`, `Bu − g ∈ W̊^{0,1}_p(Q_T)` agree a.e.,
and the estimate of part (ii) holds. -/
theorem exists_estimate_unique_of_boundary_piecesMρ (hd : 0 < d) {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p < ∞) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsC11Domain hd Ω)
    {κ K : ℝ} (hκ : 0 < κ ∧ κ < 1) (hK : 0 ≤ K)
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
    (hbdryMρ : ∀ W : Set (EuclideanSpace ℝ (Fin d)), IsOpen W → Bornology.IsBounded W →
      Flatten.IsFlatChartPair p hd Ω W → BoundaryPieceBoundMρ p Ω W a b c β γ) :
    ∃ lam0 : ℝ, 0 < lam0 ∧ ∃ N : ℝ≥0, ∀ T : WithBot ℝ, ∀ lam : ℝ, lam0 ≤ lam →
      (∀ f g : ℝ × (Fin d → ℝ) → ℂ, ∀ u ut ux uxx,
        IsW12pSobolev p (parabolicCyl Ω T) u ut ux uxx →
        (∀ᵐ z ∂(volume.restrict (parabolicCyl Ω T)),
          ut z + ∑ i, ∑ j, (a z i j : ℂ) * uxx i j z + ∑ i, (b i z : ℂ) * ux i z +
            (c z : ℂ) * u z - (lam : ℂ) * u z = f z) →
        IsW01pZero p (parabolicCyl Ω T)
          (fun z => ∑ i, (β i z : ℂ) * ux i z + (γ z : ℂ) * u z - g z) →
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
  obtain ⟨lam0, h0, N, hN⟩ := exists_estimate_of_boundary_piecesMρ hd hp hp' hΩ hκ hK ha_symm
    ha_ell ha_uc hb_meas hb_bdd hc_meas hc_bdd hbdryMρ
  exact ⟨lam0, h0, N, fun T lam hl =>
    ⟨fun f g u ut ux uxx hu hLu hBu u' ut' ux' uxx' hu' hLu' hBu' =>
      ae_eq_of_estimate hp.le a b c β γ (h0.trans_le hl) (hN T lam hl) hu hLu hBu hu' hLu'
        hBu', hN T lam hl⟩⟩

end ReactionDiffusionLib.ParabolicOblique.Assembly
end

/-!
## The a-priori estimate on `Q_T` from boundary pieces with bounded mixed derivatives

The same result as `exists_estimate_of_boundary_piecesMρ`, with the boundary pieces in the form
`BoundaryPieceBoundMρT`: the piece estimates are required only for cut-offs in the class
`IsCutOnT` (`IsCutOn` together with `|∂_t D_i φ| ≤ Λ 1_{S₀}`). The lattice family with doubled
boxes lies in this class (`hasCutFamilyMT_lattice`), so the argument is unchanged. The
constant `C_b` may depend on `ρ`, `Λ` and `c₀`; `N_b` and the scale `r(ε)` stay uniform.

* `exists_estimate_of_piecesMρT`: from `PieceBoundOnMρT` for an admissible class and, for every
  `r > 0`, a margin cut-off family at some scale `ρ ∈ (0, r]` (normalisation `c₀` and overlap
  `M₀` independent of the scale), `∃ λ₀ > 0, ∃ N, ∀ T, ∀ λ ≥ λ₀` the inequality of part (ii)
  of the target theorem. The order of choice is `ε`, `r(ε)`, the scale `ρ` and the family
  (hence `Λ`), then `C_b(ε, ρ, Λ, c₀)`, then `λ₀`.
* `exists_estimate_of_boundary_piecesMρT`: the admissible class is the union of the interior
  boxes (`pieceBoundOnMρT_interior`), the margin boxes over the finitely many chart
  neighbourhoods (`PieceBoundOnMρT.finset`) and the pieces with empty inner set
  (`PieceBoundOnMρT.emptyInner`). The family is the lattice family with doubled boxes at the
  scale `ρ = min(r, δ / (3(L + 1)))`, as in `exists_estimate_of_boundary_piecesM`.
  Normalisation `|Option s|`, overlap `5 · 5^d · |Option s|`.
* `exists_estimate_unique_of_boundary_piecesMρT`: uniqueness and the estimate.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (localisation, flattening, freezing and absorption; elliptic case).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {d : ℕ}

/-- **The a-priori estimate on `Q_T` from margin piece estimates for cut-offs with bounded
mixed derivatives, and margin cut-off families in that class.**
Order of choice as in `exists_estimate_of_pieces`: `ε` (from `N_b`, `c₀`, `M₀`), the scale
`r(ε)`, the family and its derivative bound `Λ`, `C_b(ε, ρ, Λ, c₀)`, then `λ₀`. -/
theorem exists_estimate_of_piecesMρT {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : Fin d → ℝ × (Fin d → ℝ) → ℝ}
    {c : ℝ × (Fin d → ℝ) → ℝ} {β : Fin d → ℝ × (Fin d → ℝ) → ℝ} {γ : ℝ × (Fin d → ℝ) → ℝ}
    {Adm : ℝ → Set (ℝ × (Fin d → ℝ)) → Set (ℝ × (Fin d → ℝ)) → Prop}
    (hpc : PieceBoundOnMρT p Ω a b c β γ Adm)
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀) {M₀ : ℝ≥0∞} (hM₀ : M₀ ≠ ∞)
    (hfam : ∀ r, 0 < r → ∃ ρ, 0 < ρ ∧ ρ ≤ r ∧ HasCutFamilyMT p Ω Adm c₀ M₀ ρ)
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
  obtain ⟨ρ, hρ, hρr, ι, hι, φ, S₀, S, Λ, hΛ, hSm, hAdm, hsub, hφ, hcov, hover⟩ := hfam r hr
  obtain ⟨Cb, hpb⟩ := hCb ρ hρ hρr Λ hΛ c₀ hc₀
  obtain ⟨lam1, hlam1, hlam⟩ := exists_lam_absorb hq1 hK hε (A := Cb) (B := Cb + 2 * Λ *
    ((d : ℝ) + 1) ^ 2) Cb.coe_nonneg (by positivity) hKε
  refine ⟨max lam1 Cb, zero_lt_one.trans_le (hlam1.trans (le_max_left _ _)),
    frozenConst p.toReal ((Nb : ℝ≥0∞) * ENNReal.ofReal c₀ + 1) (famConst p.toReal M₀),
    fun T lam hl u ut ux uxx hu g gt gx hg hB => ?_⟩
  have hl1 : lam1 ≤ lam := (le_max_left _ _).trans hl
  have hlC : (Cb : ℝ) ≤ lam := (le_max_right _ _).trans hl
  have hlam1' : 1 ≤ lam := hlam1.trans hl1
  obtain ⟨hs, hμ⟩ := hlam lam hl1
  exact frozen_estimate_of_family hp1 hp (zero_lt_one.trans_le hlam1') a b c φ S hSm hΛ
    (fun j => (hφ j).1.mono_set (hsub j) hc₀ hΛ) (hcov T) hM₀ hover hu
    (hLm T lam u ut ux uxx hu) hg
    (fun j => hpb (S₀ j) (S j) (hAdm j) (φ j) (hφ j) T lam hlam1' hlC u ut ux uxx hu g gt gx
      hg hB) hs hμ

/-- **The estimate of part (ii) from the boundary pieces, cut-offs with bounded mixed
derivatives.** See the section docstring. The boundary piece estimates enter as the explicit
hypothesis `hbdryMρT`. -/
theorem exists_estimate_of_boundary_piecesMρT (hd : 0 < d) {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p < ∞) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsC11Domain hd Ω)
    {κ K : ℝ} (hκ : 0 < κ ∧ κ < 1) (hK : 0 ≤ K)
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
    (hbdryMρT : ∀ W : Set (EuclideanSpace ℝ (Fin d)), IsOpen W → Bornology.IsBounded W →
      Flatten.IsFlatChartPair p hd Ω W → BoundaryPieceBoundMρT p Ω W a b c β γ) :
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
  obtain ⟨s, W, hW, hcov⟩ := Flatten.exists_finite_flatPair_cover hp.le hp'.ne hd hΩ
  obtain ⟨η, hη, hc, hη01, hnone, hsome, hsum⟩ := Flatten.exists_flat_partition hΩ.isOpen
    hΩ.isBounded (fun x hx => (hW x hx).2.1) (fun x hx => (hW x hx).2.2.1) hcov
  -- the piece estimates: interior, margin boxes over the charts, empty inner sets
  have hpc := ((pieceBoundOnMρT_interior hp hp' hΩ.isOpen hκ hK β γ ha_symm ha_ell ha_uc
    hb_meas hb_bdd hc_meas hc_bdd).or (PieceBoundOnMρT.finset s W fun x hx =>
      hbdryMρT (W x) (hW x hx).2.1 (hW x hx).2.2.1 (hW x hx).2.2.2)).or
    PieceBoundOnMρT.emptyInner
  -- a common margin `δ` of the supports `supp η_x` inside the chart neighbourhoods
  have hδx : ∀ x : s, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      Metric.cthickening δ (tsupport (η (some x))) ⊆ W x := fun x => by
    obtain ⟨δ, hδ, hsub⟩ := (hc (some x)).exists_cthickening_subset_open (hW x x.2).2.1
      (hsome x)
    filter_upwards [Ioo_mem_nhdsGT hδ] with δ' hδ'
    exact (Metric.cthickening_mono hδ'.2.le _).trans hsub
  obtain ⟨δ, hδW, hδ⟩ := ((Filter.eventually_all.2 hδx).and self_mem_nhdsWithin).exists
  obtain ⟨L, hL⟩ : ∃ L : ℝ≥0, LipschitzWith L
      (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
    ⟨_, PiLp.lipschitzWith_toLp 2 fun _ : Fin d => ℝ⟩
  have hδ' : 0 < δ / (3 * ((L : ℝ) + 1)) := div_pos hδ (by positivity)
  -- admissibility of the lattice pairs at every scale `ρ ≤ δ / (3(L + 1))`
  have hAdm : ∀ ρ, 0 < ρ → ρ ≤ δ / (3 * ((L : ℝ) + 1)) → ∀ m : ℤ × (Fin d → ℤ) × Option s,
      (((IsInteriorBox Ω ρ (latSupp ρ η m) ∧ latSupp ρ η m ⊆ latOuter ρ m) ∨
        ∃ x ∈ s, IsMarginBoxOverρ (W x) ρ (latSupp ρ η m) (latOuter ρ m)) ∨
        latSupp ρ η m = ∅) := by
    intro ρ hρ hρδ m
    rcases (latSupp ρ η m).eq_empty_or_nonempty with he | ⟨w, hw⟩
    · exact Or.inr he
    refine Or.inl ?_
    obtain ⟨j, k, o⟩ := m
    have hbox := latSupp_subset_closedBox hρ η (j, k, o)
    rcases o with _ | x
    · refine Or.inl ⟨⟨⟨ρ * j, fun i => ρ * k i,
        (isClosed_latSupp ρ η _).measurableSet, fun z hz => ⟨(hbox hz).1, (hbox hz).2,
          hnone hz.2⟩⟩, tsupport (η none), hc none, hnone, fun z hz => hz.2⟩,
        latSupp_subset_latOuter hρ η _⟩
    · refine Or.inr ⟨x.1, x.2, ρ * j, fun i => ρ * k i, hbox, rfl, fun z hz => ?_⟩
      have hz2 : dist z.2 (fun i => ρ * k i) ≤ 2 * ρ := hz.2
      have hzw : dist z.2 w.2 ≤ 3 * ρ := by
        calc dist z.2 w.2 ≤ dist z.2 (fun i => ρ * k i) + dist w.2 (fun i => ρ * k i) :=
              dist_triangle_right _ _ _
          _ ≤ 2 * ρ + ρ := add_le_add hz2 (hbox hw).2
          _ = 3 * ρ := by ring
      have hdist : dist (WithLp.toLp 2 z.2) (WithLp.toLp 2 w.2) ≤ δ := by
        refine (hL.dist_le_mul _ _).trans ?_
        have hL0 : (0 : ℝ) ≤ L := L.coe_nonneg
        calc (L : ℝ) * dist z.2 w.2 ≤ ((L : ℝ) + 1) * (3 * (δ / (3 * ((L : ℝ) + 1)))) := by
              gcongr
              · linarith
              · linarith
          _ = δ := by field_simp
      exact hδW x (Metric.mem_cthickening_of_dist_le _ _ δ _ hw.2 hdist)
  exact exists_estimate_of_piecesMρT hp.le hp'.ne hpc (Nat.cast_nonneg _)
    (by simp [ENNReal.mul_eq_top])
    (fun r hr => ⟨min r (δ / (3 * ((L : ℝ) + 1))), lt_min hr hδ', min_le_left _ _,
      hasCutFamilyMT_lattice hη hc hη01 hsum p hp.le hp'.ne (lt_min hr hδ')
        (hAdm _ (lt_min hr hδ') (min_le_right _ _))⟩)
    (fun T lam u ut ux uxx hu => aestronglyMeasurable_opL_of_frozen hΩ.isOpen ha_uc hb_meas
      hc_meas (fun z (hz : z ∈ parabolicCyl Ω T) => ⟨WithBot.bot_lt_coe _, hz.2⟩) lam hu)

/-- **Uniqueness and the estimate of part (ii) from the boundary pieces, cut-offs with bounded
mixed derivatives**: for `λ ≥ λ₀` two solutions in `W^{1,2}_p(Q_T)` of `Lu = f`,
`Bu − g ∈ W̊^{0,1}_p(Q_T)` agree a.e., and the estimate of part (ii) holds. -/
theorem exists_estimate_unique_of_boundary_piecesMρT (hd : 0 < d) {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p < ∞) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsC11Domain hd Ω)
    {κ K : ℝ} (hκ : 0 < κ ∧ κ < 1) (hK : 0 ≤ K)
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
    (hbdryMρT : ∀ W : Set (EuclideanSpace ℝ (Fin d)), IsOpen W → Bornology.IsBounded W →
      Flatten.IsFlatChartPair p hd Ω W → BoundaryPieceBoundMρT p Ω W a b c β γ) :
    ∃ lam0 : ℝ, 0 < lam0 ∧ ∃ N : ℝ≥0, ∀ T : WithBot ℝ, ∀ lam : ℝ, lam0 ≤ lam →
      (∀ f g : ℝ × (Fin d → ℝ) → ℂ, ∀ u ut ux uxx,
        IsW12pSobolev p (parabolicCyl Ω T) u ut ux uxx →
        (∀ᵐ z ∂(volume.restrict (parabolicCyl Ω T)),
          ut z + ∑ i, ∑ j, (a z i j : ℂ) * uxx i j z + ∑ i, (b i z : ℂ) * ux i z +
            (c z : ℂ) * u z - (lam : ℂ) * u z = f z) →
        IsW01pZero p (parabolicCyl Ω T)
          (fun z => ∑ i, (β i z : ℂ) * ux i z + (γ z : ℂ) * u z - g z) →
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
  obtain ⟨lam0, h0, N, hN⟩ := exists_estimate_of_boundary_piecesMρT hd hp hp' hΩ hκ hK ha_symm
    ha_ell ha_uc hb_meas hb_bdd hc_meas hc_bdd hbdryMρT
  exact ⟨lam0, h0, N, fun T lam hl =>
    ⟨fun f g u ut ux uxx hu hLu hBu u' ut' ux' uxx' hu' hLu' hBu' =>
      ae_eq_of_estimate hp.le a b c β γ (h0.trans_le hl) (hN T lam hl) hu hLu hBu hu' hLu'
        hBu', hN T lam hl⟩⟩

end ReactionDiffusionLib.ParabolicOblique.Assembly
end

/-!
## The a-priori estimate from boundary pieces over charts meeting the boundary

The same result as `exists_estimate_of_boundary_piecesMρT`, with a weaker boundary-piece
hypothesis: the margin piece estimates `BoundaryPieceBoundMρT p Ω W a b c β γ` are required only
for chart neighbourhoods `W` that meet `∂Ω` (`∃ x ∈ W, x ∈ frontier Ω`). The finite chart cover
is taken from `exists_finite_flatPair_cover_centre`, whose neighbourhoods contain their boundary
centres; the rest of the argument is that of `exists_estimate_of_boundary_piecesMρT` (interior
boxes, margin boxes over the charts, pieces with empty inner set; the lattice family with
doubled boxes at the scale `ρ = min(r, δ / (3(L + 1)))`; `exists_estimate_of_piecesMρT`).

* `exists_estimate_of_boundary_piecesMρT'`: `∃ λ₀ > 0, ∃ N, ∀ T, ∀ λ ≥ λ₀` the inequality of
  part (ii) of the target theorem.
* `exists_estimate_unique_of_boundary_piecesMρT'`: uniqueness and the estimate.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (localisation, flattening, freezing and absorption; elliptic case).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {d : ℕ}

/-- **The estimate of part (ii) from the boundary pieces over charts meeting `∂Ω`.** As
`exists_estimate_of_boundary_piecesMρT`, with the boundary piece estimates required only for
chart neighbourhoods containing a boundary point (hypothesis `hbdryMρT'`). -/
theorem exists_estimate_of_boundary_piecesMρT' (hd : 0 < d) {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p < ∞) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsC11Domain hd Ω)
    {κ K : ℝ} (hκ : 0 < κ ∧ κ < 1) (hK : 0 ≤ K)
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
    (hbdryMρT' : ∀ W : Set (EuclideanSpace ℝ (Fin d)), IsOpen W → Bornology.IsBounded W →
      Flatten.IsFlatChartPair p hd Ω W → (∃ x ∈ W, x ∈ frontier Ω) →
        BoundaryPieceBoundMρT p Ω W a b c β γ) :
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
  obtain ⟨s, W, hW, hcov⟩ := Flatten.exists_finite_flatPair_cover_centre hp.le hp'.ne hd hΩ
  obtain ⟨η, hη, hc, hη01, hnone, hsome, hsum⟩ := Flatten.exists_flat_partition hΩ.isOpen
    hΩ.isBounded (fun x hx => (hW x hx).2.2.1) (fun x hx => (hW x hx).2.2.2.1) hcov
  -- the piece estimates: interior, margin boxes over the charts, empty inner sets
  have hpc := ((pieceBoundOnMρT_interior hp hp' hΩ.isOpen hκ hK β γ ha_symm ha_ell ha_uc
    hb_meas hb_bdd hc_meas hc_bdd).or (PieceBoundOnMρT.finset s W fun x hx =>
      hbdryMρT' (W x) (hW x hx).2.2.1 (hW x hx).2.2.2.1 (hW x hx).2.2.2.2
        ⟨x, (hW x hx).2.1, (hW x hx).1⟩)).or
    PieceBoundOnMρT.emptyInner
  -- a common margin `δ` of the supports `supp η_x` inside the chart neighbourhoods
  have hδx : ∀ x : s, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      Metric.cthickening δ (tsupport (η (some x))) ⊆ W x := fun x => by
    obtain ⟨δ, hδ, hsub⟩ := (hc (some x)).exists_cthickening_subset_open (hW x x.2).2.2.1
      (hsome x)
    filter_upwards [Ioo_mem_nhdsGT hδ] with δ' hδ'
    exact (Metric.cthickening_mono hδ'.2.le _).trans hsub
  obtain ⟨δ, hδW, hδ⟩ := ((Filter.eventually_all.2 hδx).and self_mem_nhdsWithin).exists
  obtain ⟨L, hL⟩ : ∃ L : ℝ≥0, LipschitzWith L
      (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
    ⟨_, PiLp.lipschitzWith_toLp 2 fun _ : Fin d => ℝ⟩
  have hδ' : 0 < δ / (3 * ((L : ℝ) + 1)) := div_pos hδ (by positivity)
  -- admissibility of the lattice pairs at every scale `ρ ≤ δ / (3(L + 1))`
  have hAdm : ∀ ρ, 0 < ρ → ρ ≤ δ / (3 * ((L : ℝ) + 1)) → ∀ m : ℤ × (Fin d → ℤ) × Option s,
      (((IsInteriorBox Ω ρ (latSupp ρ η m) ∧ latSupp ρ η m ⊆ latOuter ρ m) ∨
        ∃ x ∈ s, IsMarginBoxOverρ (W x) ρ (latSupp ρ η m) (latOuter ρ m)) ∨
        latSupp ρ η m = ∅) := by
    intro ρ hρ hρδ m
    rcases (latSupp ρ η m).eq_empty_or_nonempty with he | ⟨w, hw⟩
    · exact Or.inr he
    refine Or.inl ?_
    obtain ⟨j, k, o⟩ := m
    have hbox := latSupp_subset_closedBox hρ η (j, k, o)
    rcases o with _ | x
    · refine Or.inl ⟨⟨⟨ρ * j, fun i => ρ * k i,
        (isClosed_latSupp ρ η _).measurableSet, fun z hz => ⟨(hbox hz).1, (hbox hz).2,
          hnone hz.2⟩⟩, tsupport (η none), hc none, hnone, fun z hz => hz.2⟩,
        latSupp_subset_latOuter hρ η _⟩
    · refine Or.inr ⟨x.1, x.2, ρ * j, fun i => ρ * k i, hbox, rfl, fun z hz => ?_⟩
      have hz2 : dist z.2 (fun i => ρ * k i) ≤ 2 * ρ := hz.2
      have hzw : dist z.2 w.2 ≤ 3 * ρ := by
        calc dist z.2 w.2 ≤ dist z.2 (fun i => ρ * k i) + dist w.2 (fun i => ρ * k i) :=
              dist_triangle_right _ _ _
          _ ≤ 2 * ρ + ρ := add_le_add hz2 (hbox hw).2
          _ = 3 * ρ := by ring
      have hdist : dist (WithLp.toLp 2 z.2) (WithLp.toLp 2 w.2) ≤ δ := by
        refine (hL.dist_le_mul _ _).trans ?_
        have hL0 : (0 : ℝ) ≤ L := L.coe_nonneg
        calc (L : ℝ) * dist z.2 w.2 ≤ ((L : ℝ) + 1) * (3 * (δ / (3 * ((L : ℝ) + 1)))) := by
              gcongr
              · linarith
              · linarith
          _ = δ := by field_simp
      exact hδW x (Metric.mem_cthickening_of_dist_le _ _ δ _ hw.2 hdist)
  exact exists_estimate_of_piecesMρT hp.le hp'.ne hpc (Nat.cast_nonneg _)
    (by simp [ENNReal.mul_eq_top])
    (fun r hr => ⟨min r (δ / (3 * ((L : ℝ) + 1))), lt_min hr hδ', min_le_left _ _,
      hasCutFamilyMT_lattice hη hc hη01 hsum p hp.le hp'.ne (lt_min hr hδ')
        (hAdm _ (lt_min hr hδ') (min_le_right _ _))⟩)
    (fun T lam u ut ux uxx hu => aestronglyMeasurable_opL_of_frozen hΩ.isOpen ha_uc hb_meas
      hc_meas (fun z (hz : z ∈ parabolicCyl Ω T) => ⟨WithBot.bot_lt_coe _, hz.2⟩) lam hu)

/-- **Uniqueness and the estimate of part (ii) from the boundary pieces over charts meeting
`∂Ω`**: for `λ ≥ λ₀` two solutions in `W^{1,2}_p(Q_T)` of `Lu = f`,
`Bu − g ∈ W̊^{0,1}_p(Q_T)` agree a.e., and the estimate of part (ii) holds. -/
theorem exists_estimate_unique_of_boundary_piecesMρT' (hd : 0 < d) {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p < ∞) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsC11Domain hd Ω)
    {κ K : ℝ} (hκ : 0 < κ ∧ κ < 1) (hK : 0 ≤ K)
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
    (hbdryMρT' : ∀ W : Set (EuclideanSpace ℝ (Fin d)), IsOpen W → Bornology.IsBounded W →
      Flatten.IsFlatChartPair p hd Ω W → (∃ x ∈ W, x ∈ frontier Ω) →
        BoundaryPieceBoundMρT p Ω W a b c β γ) :
    ∃ lam0 : ℝ, 0 < lam0 ∧ ∃ N : ℝ≥0, ∀ T : WithBot ℝ, ∀ lam : ℝ, lam0 ≤ lam →
      (∀ f g : ℝ × (Fin d → ℝ) → ℂ, ∀ u ut ux uxx,
        IsW12pSobolev p (parabolicCyl Ω T) u ut ux uxx →
        (∀ᵐ z ∂(volume.restrict (parabolicCyl Ω T)),
          ut z + ∑ i, ∑ j, (a z i j : ℂ) * uxx i j z + ∑ i, (b i z : ℂ) * ux i z +
            (c z : ℂ) * u z - (lam : ℂ) * u z = f z) →
        IsW01pZero p (parabolicCyl Ω T)
          (fun z => ∑ i, (β i z : ℂ) * ux i z + (γ z : ℂ) * u z - g z) →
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
  obtain ⟨lam0, h0, N, hN⟩ := exists_estimate_of_boundary_piecesMρT' hd hp hp' hΩ hκ hK ha_symm
    ha_ell ha_uc hb_meas hb_bdd hc_meas hc_bdd hbdryMρT'
  exact ⟨lam0, h0, N, fun T lam hl =>
    ⟨fun f g u ut ux uxx hu hLu hBu u' ut' ux' uxx' hu' hLu' hBu' =>
      ae_eq_of_estimate hp.le a b c β γ (h0.trans_le hl) (hN T lam hl) hu hLu hBu hu' hLu'
        hBu', hN T lam hl⟩⟩

end ReactionDiffusionLib.ParabolicOblique.Assembly
end
