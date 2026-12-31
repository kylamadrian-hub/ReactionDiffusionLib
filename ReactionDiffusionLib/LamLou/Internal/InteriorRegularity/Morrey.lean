/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.HasW2pWeakDerivs
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.InnerProductSpace.PiL2
import ReactionDiffusionLib.GilbargTrudinger.Internal.Ch09.W2nBridge
import TauCeti.Analysis.Sobolev.W1p.InteriorMorrey
import TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.Topology.MetricSpace.Holder

/-!
# Hölder continuity of the gradient of a `W^{2,p}` function, `p > n`

If `u ∈ W^{2,p}(Ω)` with `n < p`, `Ω ⊆ ℝⁿ` open, and the weak gradient `Du` is continuous in `Ω`,
then every `Dᵢu` is `(1 − n/p)`-Hölder on every compact subset of `Ω` (Morrey's inequality,
Gilbarg–Trudinger, Theorem 7.17, applied to `Dᵢu ∈ W^{1,p}(Ω)`; here Tau Ceti's
`TauCeti.W1p.exists_holderOnWith_preciseRepresentative_of_isCompact`). The continuous `Dᵢu` agrees
with the precise representative everywhere in `Ω`.

## Main statements

* `exists_holderOnWith_Du`: the Hölder estimate above.
* `exists_holderOnWith_Du_of_lt_one`: the exponent `α` for any `0 < α < 1`, choosing
  `p = n/(1 − α)`.

## References

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  2nd ed., Springer, Theorem 7.17.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.InteriorRegularity

open MeasureTheory Set TauCeti TopologicalSpace Module ReactionDiffusionLib.GilbargTrudinger
open scoped ENNReal NNReal

variable {n : ℕ}

/-- **Morrey for the gradient.** If `u ∈ W^{2,p}(Ω)`, `n < p`, `Ω` open, with continuous weak
gradient in `Ω`, then each `Dᵢu` is `(1 − n/p)`-Hölder on every compact `K ⊆ Ω`. -/
theorem exists_holderOnWith_Du {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : (n : ℝ≥0∞) < p) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {Du : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    {D2u : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} (h : HasW2pWeakDerivs Ω p u Du D2u)
    (hDc : ∀ i, ContinuousOn (Du i) Ω) {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) (i : Fin n) :
    ∃ C : ℝ≥0, HolderOnWith C ((1 : ℝ≥0∞) - n / p).toNNReal (Du i) K := by
  set O : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Ω, hΩ⟩
  have h' : HasW2pWeakDerivs (O : Set (EuclideanSpace ℝ (Fin n))) p u Du D2u := h
  obtain ⟨-, -, hDu, hD2u, -, -⟩ := h
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  have hb (j : Fin n) : b j = EuclideanSpace.single j 1 := EuclideanSpace.basisFun_apply _ _ _
  obtain ⟨d, hd⟩ : ∃ d : Wkp volume O p 1, Wkp.value 1 d = (hDu i).toLp (Du i) := by
    refine Wkp.exists_value_eq_of_forall_hasWeakLineDerivOn b ((hDu i).toLp (Du i)) 0
      fun j ↦ ⟨(hD2u i j).toLp (D2u i j), ?_⟩
    rw [Wkp.value_zero, hb]
    exact ((hasWeakLineDerivOn_D2u h' i j).congr_ae (hDu i).coeFn_toLp.symm).congr_ae_deriv
      (hD2u i j).coeFn_toLp.symm
  have hfin : (finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ≥0∞) < p := by
    rw [finrank_euclideanSpace_fin]; exact hp
  obtain ⟨C, hC⟩ := W1p.exists_holderOnWith_preciseRepresentative_of_isCompact hfin
    (d : W1p volume O p) hK hKΩ
  have hcont := W1p.continuousOn_preciseRepresentative hfin (d : W1p volume O p)
  have hae : TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value (d : W1p volume O p))
      =ᵐ[volume.restrict Ω] Du i := by
    have h1 := W1p.ae_eq_preciseRepresentative (d : W1p volume O p)
    rw [← Wkp.value_one, hd] at h1 ⊢
    exact h1.symm.trans (hDu i).coeFn_toLp
  have heq := Measure.eqOn_open_of_ae_eq hae hΩ hcont (hDc i)
  rw [finrank_euclideanSpace_fin] at hC
  exact ⟨C, HolderOnWith.of_dist_le fun x hx y hy => by
    rw [← heq (hKΩ hx), ← heq (hKΩ hy)]; exact hC.dist_le hx hy⟩

/-- **Morrey for the gradient, prescribed exponent.** If `u ∈ W^{2,p}(Ω)` for every finite
`p > 1`, `Ω` open, `n ≥ 1`, with continuous weak gradient in `Ω`, then for each `0 < α < 1` every
`Dᵢu` is `α`-Hölder on every compact `K ⊆ Ω`. -/
theorem exists_holderOnWith_Du_of_lt_one (hn : 0 < n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {Du : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    {D2u : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (h : ∀ q : ℝ≥0∞, 1 < q → q < ∞ → HasW2pWeakDerivs Ω q u Du D2u)
    (hDc : ∀ i, ContinuousOn (Du i) Ω) {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) (i : Fin n) :
    ∃ C : ℝ≥0, HolderOnWith C α (Du i) K := by
  have h1α : (0 : ℝ≥0) < 1 - α := tsub_pos_of_lt hα1
  have hn0 : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  set q : ℝ≥0 := (n : ℝ≥0) / (1 - α) with hqdef
  have hq0 : q ≠ 0 := div_ne_zero hn0 h1α.ne'
  have hnq : (n : ℝ≥0) < q := by
    rw [hqdef, lt_div_iff₀ h1α]
    calc (n : ℝ≥0) * (1 - α) < n * 1 :=
          mul_lt_mul_of_pos_left (tsub_lt_self zero_lt_one hα) (pos_iff_ne_zero.2 hn0)
      _ = n := mul_one _
  have hnq' : (n : ℝ≥0∞) < q := by
    rw [← ENNReal.coe_natCast]; exact ENNReal.coe_lt_coe.2 hnq
  have h1q : (1 : ℝ≥0∞) < q :=
    lt_of_le_of_lt (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn.ne') hnq'
  have : Fact (1 ≤ (q : ℝ≥0∞)) := ⟨h1q.le⟩
  obtain ⟨C, hC⟩ := exists_holderOnWith_Du hΩ hnq' (h q h1q ENNReal.coe_lt_top) hDc hK hKΩ i
  have hexp : ((1 : ℝ≥0∞) - n / q).toNNReal = α := by
    have e1 : (n : ℝ≥0∞) / (q : ℝ≥0∞) = ((1 - α : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.coe_natCast, ← ENNReal.coe_div hq0, hqdef, div_div_cancel₀ hn0]
    rw [e1, ← ENNReal.coe_one, ← ENNReal.coe_sub, tsub_tsub_cancel_of_le hα1.le,
      ENNReal.toNNReal_coe]
  exact ⟨C, hexp ▸ hC⟩

end ReactionDiffusionLib.LamLou.Internal.InteriorRegularity
