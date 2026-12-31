/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Thm231.Coef
public import ReactionDiffusionLib.LamLou.Internal.Ch02Comp.TauEig
public import ReactionDiffusionLib.LamLou.Internal.Ch02Param.ConstSetting
public import Mathlib.Analysis.Calculus.Deriv.Basic
import ReactionDiffusionLib.LamLou.Internal.Ch02Comp.Shift
import ReactionDiffusionLib.LamLou.Internal.Ch02Cor.Cor2211
import ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.PerIco
import ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.NeuSys
import ReactionDiffusionLib.LamLou.Internal.Ch02Qual.Rem222
import ReactionDiffusionLib.LamLou.Internal.Ch02Thm232.MHolder
import ReactionDiffusionLib.LamLou.Internal.Ch02Thm232.Transfer

/-!
# Theorem 2.3.1: the data of the construction (internal)

Lam–Lou, Theorem 2.3.1 (p. 51), the data of the construction. The book's proof: take `c` and `d₁`
with `∂_d λ(d₁, c) < 0` (Corollary 2.2.11 (i)), `λ₁ = λ(d₁, c)` and the principal eigenfunction
`φ₁ > 0`; set `m = c + λ₁ + η φ₁` with `η` large, so that `m > 0` and `ũ = η φ₁` is a positive
periodic solution of the `d₁`-logistic equation `ũ_t − d₁Δũ = ũ(m − ũ)`.

* `T1Data Ω`: the data `(c, λ(·, c), d₁, φ₁, η)` with the properties used later (`φ₁` the
  `1`-periodic extension of the principal eigenfunction, written with the shifted potential
  `c + λ₁` and right side `0`);
* `T1Data.m`, `T1Data.m_cont`, `T1Data.m_per`, `T1Data.m_pos`, `T1Data.isPeriodicStrong_u`
  (`ũ = η φ₁` solves the `d₁`-logistic equation);
* `exists_t1Data`: such data exist for `N ≥ 1`, with the smooth `c = sin(2πt) x₁` (`cfun`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Thm231.T1Data`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Thm231.exists_t1Data`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Thm231

open MeasureTheory Set Filter Topology TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.Ch02Comp ReactionDiffusionLib.LamLou.Internal.Ch02Param
open scoped NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- **The data of the construction in Theorem 2.3.1.** `c` continuous, `1`-periodic,
`1/3`-Hölder and `C¹` on `Ω̄ × ℝ` (the `C¹` field is for the classical regularity input `hE4`);
`lam d = λ(d, c)` for `d > 0`; `∂_d λ(d₁, c) < 0`; `φ > 0` continuous
and `1`-periodic on `Ω̄ × ℝ`, a periodic strong solution of `φ_t − d₁Δφ = (c + λ(d₁, c)) φ`
(Neumann), i.e. the principal eigenfunction; `η > 0` with `m = c + λ(d₁, c) + η φ > 0`. -/
structure T1Data (Ω : Set E) where
  /-- The coefficient `c`. -/
  c : E × ℝ → ℝ
  hc : ContinuousOn c (closure Ω ×ˢ univ)
  hcper : ∀ x t, c (x, t + 1) = c (x, t)
  hchol : ∃ K : ℝ≥0, HolderOnWith K (1 / 3 : ℝ≥0) c (closure Ω ×ˢ univ)
  hcC1 : ContDiffOn ℝ 1 c (closure Ω ×ˢ univ)
  /-- `λ(d, c)` (for `d > 0`). -/
  lam : ℝ → ℝ
  hlam : ∀ d : ℝ, 0 < d → IsTauEig Ω 1 d c (lam d)
  /-- The diffusion rate `d₁`. -/
  d₁ : ℝ
  hd₁ : 0 < d₁
  hderiv : ∃ D : ℝ, D < 0 ∧ HasDerivAt lam D d₁
  /-- The principal eigenfunction `φ₁` (extended periodically). -/
  φ : E × ℝ → ℝ
  hφ : IsPeriodicParabolicStrongSolution Ω 1 (constA N d₁) 0 (fun X => c X + lam d₁)
    (fun X => -inwardUnitNormal Ω X.1) 0 φ (fun _ => 0)
  hφc : ContinuousOn φ (closure Ω ×ˢ univ)
  hφper : ∀ x t, φ (x, t + 1) = φ (x, t)
  hφpos : ∀ X ∈ closure Ω ×ˢ univ, 0 < φ X
  /-- The amplitude `η`. -/
  η : ℝ
  hη : 0 < η
  hmpos : ∀ X ∈ closure Ω ×ˢ univ, 0 < c X + lam d₁ + η * φ X

namespace T1Data

variable {Ω : Set E} (D : T1Data Ω)

/-- The growth rate `m = c + λ(d₁, c) + η φ₁`. -/
@[expose] def m : E × ℝ → ℝ := fun X => D.c X + D.lam D.d₁ + D.η * D.φ X

theorem m_cont : ContinuousOn D.m (closure Ω ×ˢ univ) :=
  (D.hc.add continuousOn_const).add (continuousOn_const.mul D.hφc)

theorem m_per (x : E) (t : ℝ) : D.m (x, t + 1) = D.m (x, t) := by
  simp only [m, D.hcper, D.hφper]

theorem m_pos : ∀ X ∈ closure Ω ×ˢ univ, 0 < D.m X := D.hmpos

/-- `m − ũ = c + λ(d₁, c)` for `ũ = η φ₁`. -/
theorem m_sub (X : E × ℝ) : D.m X - D.η * D.φ X = D.c X + D.lam D.d₁ := by
  simp only [m]; ring

/-- **`ũ = η φ₁` is a periodic solution of the `d₁`-logistic equation**
`ũ_t − d₁Δũ = (m − ũ) ũ`. -/
theorem isPeriodicStrong_u (hΩ : IsOpen Ω) :
    IsPeriodicParabolicStrongSolution Ω 1 (constA N D.d₁) 0 (fun X => D.m X - D.η * D.φ X)
      (fun X => -inwardUnitNormal Ω X.1) 0 (fun X => D.η * D.φ X) (fun _ => 0) :=
  Ch02Thm232.isPeriodicStrong_congr_c (fun X _ => (D.m_sub X).symm)
    (Ch02Thm232.isPeriodicStrong_const_mul D.hη.le D.hφ) hΩ

end T1Data

/-- **Existence of the data** (`N ≥ 1`), with `c = sin(2πt) x₁`. -/
theorem exists_t1Data (hN : 1 ≤ N) {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) :
    Nonempty (T1Data Ω) := by
  have hΩo : IsOpen Ω := hΩ.isOpen
  have hΩb : Bornology.IsBounded Ω := hΩ.isBounded
  set c := cfun hN with hcdef
  have hcc : Continuous c := continuous_cfun hN
  have hcper : ∀ x t, c (x, t + 1) = c (x, t) := cfun_per hN
  have hex : ∀ d : ℝ, 0 < d → ∃ l, IsTauEig Ω 1 d c l := fun d hd =>
    exists_isTauEig hΩ hcc.continuousOn (fun x _ t => hcper x t) one_pos hd
  choose! lam hlam using hex
  obtain ⟨⟨d₁, hd₁, D, hD, hderiv⟩, -⟩ := Ch02Cor.cor_2_2_11 hΩ hcc.continuousOn
    (fun x _ t => hcper x t) (cfun_nonconst hN hΩo hΩ.nonempty)
    (fun x _ y _ => by rw [hcdef, cfun_hat, cfun_hat])
    (fun d hd => isTauEig_one_iff.1 (hlam d hd))
  obtain ⟨φ₀, hφ₀, hφ₀pos, -⟩ := isTauEig_one_iff.1 (hlam d₁ hd₁)
  have hφ₁ : IsPeriodicParabolicStrongSolution Ω 1 (constA N d₁) 0 (fun X => c X + lam d₁)
      (fun X => -inwardUnitNormal Ω X.1) 0 φ₀ (fun _ => 0) :=
    isPeriodicStrong_add_const hφ₀ (fun _ => rfl) (fun _ => by ring)
  have hφc : ContinuousOn φ₀ (closure Ω ×ˢ Icc 0 1) := hφ₀.2.1.1
  have hper := Ch02Qual.eq_one_closure hφc hφ₀.2.2.2
  set φ := Ch02Sys2.perIco φ₀ with hφdef
  have hφeq : ∀ X ∈ closure Ω ×ˢ Icc 0 1, φ X = φ₀ X := Ch02Sys2.perIco_eq hper
  have hφs := isPeriodicStrong_congr_eqOn hΩo zero_le_one hφ₁ (fun X hX => (hφeq X hX).symm)
    (fun _ _ => rfl)
  -- a positive lower bound of `φ`
  have hK : IsCompact (closure Ω ×ˢ Icc (0 : ℝ) 1) := hΩb.isCompact_closure.prod isCompact_Icc
  obtain ⟨x₀, hx₀⟩ := hΩ.nonempty
  have hKne : (closure Ω ×ˢ Icc (0 : ℝ) 1).Nonempty :=
    ⟨(x₀, 0), subset_closure hx₀, le_rfl, zero_le_one⟩
  obtain ⟨X₀, hX₀, hmin⟩ := hK.exists_isMinOn hKne hφc
  set δ := φ₀ X₀ with hδ
  have hδpos : 0 < δ := hφ₀pos X₀ hX₀
  have hφδ : ∀ X ∈ closure Ω ×ˢ (univ : Set ℝ), δ ≤ φ X := fun X hX => by
    have hm := toIcoMod_mem_Ico one_pos (0 : ℝ) X.2
    have hmem : (X.1, toIcoMod one_pos 0 X.2) ∈ closure Ω ×ˢ Icc (0 : ℝ) 1 :=
      ⟨hX.1, hm.1, by linarith [hm.2]⟩
    exact hmin hmem
  -- the amplitude
  obtain ⟨B, hB0, hB⟩ := Ch02Sys2.exists_abs_le_of_periodic hΩb hcc.continuousOn hcper
  set η := (B + |lam d₁| + 1) / δ with hη
  have hηpos : 0 < η := div_pos (by positivity) hδpos
  have hηδ : η * δ = B + |lam d₁| + 1 := by rw [hη]; exact div_mul_cancel₀ _ hδpos.ne'
  refine ⟨⟨c, hcc.continuousOn, hcper, ?_, (contDiff_cfun hN).contDiffOn, lam, hlam, d₁, hd₁,
    ⟨D, hD, hderiv⟩, φ, hφs,
    Ch02Sys2.continuousOn_perIco hφc hper, Ch02Sys2.perIco_add_one φ₀,
    fun X hX => hδpos.trans_le (hφδ X hX), η, hηpos, fun X hX => ?_⟩⟩
  · exact Ch02Thm232.holderOnWith_of_contDiffOn hΩ (contDiff_cfun hN).contDiffOn
      (fun x _ t => hcper x t) (by norm_num) (div_le_one_of_le₀ (by norm_num) (by norm_num))
  · have h1 := hB X hX
    have h2 : η * δ ≤ η * φ X := mul_le_mul_of_nonneg_left (hφδ X hX) hηpos.le
    have h3 := neg_abs_le (c X)
    have h4 := neg_abs_le (lam d₁)
    linarith

end ReactionDiffusionLib.LamLou.Internal.Ch02Thm231

end
