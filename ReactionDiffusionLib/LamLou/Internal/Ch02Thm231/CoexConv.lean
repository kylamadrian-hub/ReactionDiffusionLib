/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Thm231.CoexLim
public import ReactionDiffusionLib.LamLou.Internal.Ch02Thm231.JointEig
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Theorem 2.3.1: convergence of coexistence states, and the final assembly (internal)

Lam–Lou, Theorem 2.3.1 (p. 52, step 5), and the final assembly. The book: for
coexistence states `(u_k, v_k)` with `d₂ = d₁ + ε_k → d₁`, the maximum principle bounds them,
parabolic `L^p` estimates give convergence, the limit `u_∞ + v_∞` is a positive periodic solution
of the `d₁`-logistic equation, hence `ũ`. Here:

* `T1Data.coex_rep`: the resolvent representation at `d₁` of a coexistence state:
  `u = R_Y((m − u − v + 1) u)`, `v = R_Y g` with `g − (d₂ − d₁) B g = (m − u − v + 1) v`, and
  `L^q` bounds uniform in `d₂` (from the a priori bound `IsCoexPair.le_bound`);
* `T1Data.coexConv`: **`CoexConv` holds** (compactness of `R_Y`, the limit equation,
  `lim_cases`, and `false_of_small` for the zero limit);
* `T1Data.noCoexNear`: **`NoCoexNear` holds** (with `T1Data.eigGap`);
* `thm_2_3_1_rel_E4`: **Theorem 2.3.1 relative to the regularity input only** (hypothesis
  `hE4 : ∀ D, D.E4Hyp`, the classical regularity of the periodic state `(0, ṽ)`), with exactly
  the conclusion of the statement `lamlou_thm_2_3_1`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Thm231.T1Data.coexConv`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Thm231.thm_2_3_1_rel_E4`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Thm231

open MeasureTheory Set Filter Topology TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.Ch02Comp ReactionDiffusionLib.LamLou.Internal.Ch02Param
open ReactionDiffusionLib.LamLou.Internal.Ch02Sys2
open scoped ENNReal NNReal BoundedContinuousFunction

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

variable {Ω : Set E}

/-- Lipschitz bound of `(a, b) ↦ (m − a − b + 1) a` on `[0, B]²`, `|m| ≤ B`. -/
theorem abs_src_sub_le {m a b a' b' B : ℝ} (hm : |m| ≤ B) (ha : 0 ≤ a ∧ a ≤ B)
    (hb : 0 ≤ b ∧ b ≤ B) (ha' : 0 ≤ a' ∧ a' ≤ B) :
    |(m - a - b + 1) * a - (m - a' - b' + 1) * a'| ≤ (4 * B + 1) * (|a - a'| + |b - b'|) := by
  have e : (m - a - b + 1) * a - (m - a' - b' + 1) * a' =
      (m - a - b + 1) * (a - a') + a' * ((a' - a) + (b' - b)) := by ring
  rw [e]
  have h1 : |m - a - b + 1| ≤ 3 * B + 1 := by
    rw [abs_le] at hm ⊢
    constructor <;> linarith
  have h2 : |a'| ≤ B := by rw [abs_of_nonneg ha'.1]; exact ha'.2
  have h3 : |(a' - a) + (b' - b)| ≤ |a - a'| + |b - b'| := by
    rw [abs_sub_comm a a', abs_sub_comm b b']
    exact abs_add_le _ _
  calc |(m - a - b + 1) * (a - a') + a' * ((a' - a) + (b' - b))|
      ≤ |m - a - b + 1| * |a - a'| + |a'| * |(a' - a) + (b' - b)| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ (3 * B + 1) * |a - a'| + B * (|a - a'| + |b - b'|) := by
        have : 0 ≤ B := (abs_nonneg _).trans hm
        gcongr
    _ ≤ (4 * B + 1) * (|a - a'| + |b - b'|) := by
        have := abs_nonneg (a - a')
        have := abs_nonneg (b - b')
        have : 0 ≤ B := (abs_nonneg _).trans hm
        nlinarith

/-- Lipschitz bound of `(u, v, w) ↦ (m − u − v + 1) w` on `[0, B]³`, `|m| ≤ B`. -/
theorem abs_src3_sub_le {m u v w u' v' w' B : ℝ} (hm : |m| ≤ B) (hu : 0 ≤ u ∧ u ≤ B)
    (hv : 0 ≤ v ∧ v ≤ B) (hw' : 0 ≤ w' ∧ w' ≤ B) :
    |(m - u - v + 1) * w - (m - u' - v' + 1) * w'| ≤
      (4 * B + 1) * (|u - u'| + |v - v'| + |w - w'|) := by
  have e : (m - u - v + 1) * w - (m - u' - v' + 1) * w' =
      (m - u - v + 1) * (w - w') + w' * ((u' - u) + (v' - v)) := by ring
  rw [e]
  have hB : 0 ≤ B := (abs_nonneg _).trans hm
  have h1 : |m - u - v + 1| ≤ 3 * B + 1 := by
    rw [abs_le] at hm ⊢
    constructor <;> linarith
  have h2 : |w'| ≤ B := by rw [abs_of_nonneg hw'.1]; exact hw'.2
  have h3 : |(u' - u) + (v' - v)| ≤ |u - u'| + |v - v'| := by
    rw [abs_sub_comm u u', abs_sub_comm v v']
    exact abs_add_le _ _
  calc |(m - u - v + 1) * (w - w') + w' * ((u' - u) + (v' - v))|
      ≤ |m - u - v + 1| * |w - w'| + |w'| * |(u' - u) + (v' - v)| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ (3 * B + 1) * |w - w'| + B * (|u - u'| + |v - v'|) := by gcongr
    _ ≤ (4 * B + 1) * (|u - u'| + |v - v'| + |w - w'|) := by
        have := abs_nonneg (u - u')
        have := abs_nonneg (v - v')
        have := abs_nonneg (w - w')
        nlinarith

/-- **Convergence of the sources in `L^q`** from uniform convergence on `Ω̄ × [0, 1]`. -/
theorem tendsto_toLp_src {p : ℝ≥0∞} [Fact (1 ≤ p)]
    [IsFiniteMeasure (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1))] (hΩo : IsOpen Ω)
    {m : E × ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hmB : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, |m X| ≤ B)
    {u v w : ℕ → E × ℝ → ℝ} {ub vb wb : E × ℝ → ℝ}
    (hm : ∀ n, MemLp (fun X => (m X - u n X - v n X + 1) * w n X) p
      (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)))
    (hmb : MemLp (fun X => (m X - ub X - vb X + 1) * wb X) p
      (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)))
    {e : ℕ → ℝ} (he0 : ∀ n, 0 ≤ e n) (he : Tendsto e atTop (𝓝 0))
    (hu : ∀ n, ∀ Y ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, |u n Y - ub Y| ≤ e n)
    (hv : ∀ n, ∀ Y ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, |v n Y - vb Y| ≤ e n)
    (hw : ∀ n, ∀ Y ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, |w n Y - wb Y| ≤ e n)
    (hub : ∀ n, ∀ Y ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 ≤ u n Y ∧ u n Y ≤ B)
    (hvb : ∀ n, ∀ Y ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 ≤ v n Y ∧ v n Y ≤ B)
    (hwb : ∀ Y ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 ≤ wb Y ∧ wb Y ≤ B) :
    Tendsto (fun n => (hm n).toLp _) atTop (𝓝 (hmb.toLp _)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun n => (measureUnivNNReal (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) : ℝ) ^
      p.toReal⁻¹ * ((4 * B + 1) * (3 * e n))) atTop (𝓝 0) := by
    simpa using ((he.const_mul 3).const_mul (4 * B + 1)).const_mul
      ((measureUnivNNReal (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) : ℝ) ^ p.toReal⁻¹)
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hlim
  have he0' := he0 n
  refine norm_toLp_sub_le hΩo _ _ (by positivity) fun Y hY => ?_
  · refine (abs_src3_sub_le (hmB Y hY) (hub n Y hY) (hvb n Y hY) (hwb Y hY)).trans ?_
    have hB' : 0 ≤ 4 * B + 1 := by linarith
    have := hu n Y hY
    have := hv n Y hY
    have := hw n Y hY
    gcongr
    linarith

namespace T1Data

variable (D : T1Data Ω)

/-- **Resolvent representation of a coexistence state at `d₁`**, with `L^q` bounds depending
only on a bound `B` of `|m|`, `u`, `v`. -/
theorem coex_rep (hN : 0 < N) (hΩ : IsSmoothConnectedDomain Ω)
    [Fact (1 ≤ ENNReal.ofReal ((N : ℝ) + 3))]
    [IsFiniteMeasure (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1))]
    {R0 B : Lp ℝ (ENNReal.ofReal ((N : ℝ) + 3)) (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) →L[ℝ]
      Lp ℝ (ENNReal.ofReal ((N : ℝ) + 3)) (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1))}
    {RY : Lp ℝ (ENNReal.ofReal ((N : ℝ) + 3)) (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) →L[ℝ]
      (↥(closure Ω ×ˢ Icc (0 : ℝ) 1) →ᵇ ℝ)}
    (hspec : ResSpec Ω D.d₁ 1 ((N : ℝ) + 3) R0 B RY) {d₂ : ℝ} (hd₂ : 0 < d₂)
    (hsm : |d₂ - D.d₁| * ‖B‖ ≤ 1 / 2) {U V : E × ℝ → ℝ} (h : IsCoexPair Ω D.d₁ d₂ D.m U V)
    {Bb : ℝ} (hbd : ∀ Y ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, U Y ≤ Bb ∧ V Y ≤ Bb)
    (hmB : ∀ X ∈ closure Ω ×ˢ univ, |D.m X| ≤ Bb) :
    ∃ (hU : MemLp (fun X => (D.m X - U X - V X + 1) * U X) (ENNReal.ofReal ((N : ℝ) + 3))
        (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)))
      (hV : MemLp (fun X => (D.m X - U X - V X + 1) * V X) (ENNReal.ofReal ((N : ℝ) + 3))
        (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)))
      (g : Lp ℝ (ENNReal.ofReal ((N : ℝ) + 3)) (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1))),
      (∀ Y : ↥(closure Ω ×ˢ Icc (0 : ℝ) 1), RY (hU.toLp _) Y = U Y) ∧
      (∀ Y : ↥(closure Ω ×ˢ Icc (0 : ℝ) 1), RY g Y = V Y) ∧
      g - (d₂ - D.d₁) • B g = hV.toLp _ ∧
      ‖hU.toLp _‖ ≤ (measureUnivNNReal (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) : ℝ) ^
        (ENNReal.ofReal ((N : ℝ) + 3)).toReal⁻¹ * ((3 * Bb + 1) * Bb) ∧
      ‖hV.toLp _‖ ≤ (measureUnivNNReal (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) : ℝ) ^
        (ENNReal.ofReal ((N : ℝ) + 3)).toReal⁻¹ * ((3 * Bb + 1) * Bb) ∧
      ‖g‖ ≤ 2 * ((measureUnivNNReal (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) : ℝ) ^
        (ENNReal.ofReal ((N : ℝ) + 3)).toReal⁻¹ * ((3 * Bb + 1) * Bb)) := by
  have hΩo : IsOpen Ω := hΩ.isOpen
  have hΩb : Bornology.IsBounded Ω := hΩ.isBounded
  have hQm : MeasurableSet (Ω ×ˢ Ioc (0 : ℝ) 1) := hΩo.measurableSet.prod measurableSet_Ioc
  have hQK : Ω ×ˢ Ioc (0 : ℝ) 1 ⊆ closure Ω ×ˢ Icc 0 1 :=
    prod_mono subset_closure Ioc_subset_Icc_self
  have hsub : closure Ω ×ˢ Icc (0 : ℝ) 1 ⊆ closure Ω ×ˢ univ := prod_mono subset_rfl (subset_univ _)
  obtain ⟨cU, cV, pU, pV, nU, nV, -, -, sU, sV⟩ := h
  have hcK : ContinuousOn (fun X => D.m X - U X - V X) (closure Ω ×ˢ Icc 0 1) :=
    ((D.m_cont.sub cU).sub cV).mono hsub
  have hU : MemLp (fun X => (D.m X - U X - V X + 1) * U X) (ENNReal.ofReal ((N : ℝ) + 3))
      (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) :=
    (memLp_of_continuousOn_K hΩo hΩb ((hcK.add (continuousOn_const (c := (1 : ℝ)))).mul
      (cU.mono hsub))).2 _
  have hV : MemLp (fun X => (D.m X - U X - V X + 1) * V X) (ENNReal.ofReal ((N : ℝ) + 3))
      (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) :=
    (memLp_of_continuousOn_K hΩo hΩb ((hcK.add (continuousOn_const (c := (1 : ℝ)))).mul
      (cV.mono hsub))).2 _
  have hsm' : |d₂ - D.d₁| * ‖B‖ < 1 := hsm.trans_lt (by norm_num)
  obtain ⟨g, -, hgY, hgf⟩ := pertRes_spec₂ (R0 := R0) (RY := RY) hsm' (hV.toLp _)
  -- pointwise bounds
  set Cμ := (measureUnivNNReal (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) : ℝ) ^
    (ENNReal.ofReal ((N : ℝ) + 3)).toReal⁻¹ with hCμ
  have hCμ0 : 0 ≤ Cμ := Real.rpow_nonneg (NNReal.coe_nonneg _) _
  have hpt : ∀ (w : E × ℝ → ℝ), (∀ Y ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 ≤ w Y ∧ w Y ≤ Bb) →
      ∀ Y ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, |(D.m Y - U Y - V Y + 1) * w Y| ≤ (3 * Bb + 1) * Bb := by
    intro w hw Y hY
    have h1 := hmB Y (hsub hY)
    have h2 := hbd Y hY
    have h3 := nU Y (hsub hY)
    have h4 := nV Y (hsub hY)
    have h5 := hw Y hY
    rw [abs_mul]
    have h6 : |D.m Y - U Y - V Y + 1| ≤ 3 * Bb + 1 := by
      rw [abs_le] at h1 ⊢
      constructor <;> linarith
    have h7 : |w Y| ≤ Bb := by rw [abs_of_nonneg h5.1]; exact h5.2
    exact mul_le_mul h6 h7 (abs_nonneg _) (by linarith [abs_nonneg (D.m Y - U Y - V Y + 1)])
  obtain ⟨x₀, hx₀⟩ := hΩ.nonempty
  have hBb0 : 0 ≤ Bb := (abs_nonneg _).trans (hmB (x₀, 0) ⟨subset_closure hx₀, mem_univ _⟩)
  have hB0 : 0 ≤ (3 * Bb + 1) * Bb := by positivity
  have hnorm : ∀ (w : E × ℝ → ℝ)
      (hw : MemLp (fun X => (D.m X - U X - V X + 1) * w X) (ENNReal.ofReal ((N : ℝ) + 3))
        (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1))),
      (∀ Y ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 ≤ w Y ∧ w Y ≤ Bb) →
      ‖hw.toLp _‖ ≤ Cμ * ((3 * Bb + 1) * Bb) := by
    intro w hw hwb
    refine Lp.norm_le_of_ae_bound hB0 ?_
    filter_upwards [hw.coeFn_toLp, ae_restrict_mem hQm] with X hX hXQ
    rw [hX, Real.norm_eq_abs]
    exact hpt w hwb X (hQK hXQ)
  have hUb : ∀ Y ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 ≤ U Y ∧ U Y ≤ Bb := fun Y hY =>
    ⟨nU Y (hsub hY), (hbd Y hY).1⟩
  have hVb : ∀ Y ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 ≤ V Y ∧ V Y ≤ Bb := fun Y hY =>
    ⟨nV Y (hsub hY), (hbd Y hY).2⟩
  have hVY := rep_of_periodic_pert hN hΩ hspec hd₂ hsm' sV hV
  have hnV := hnorm V hV hVb
  refine ⟨hU, hV, g, rep_of_periodic hN hΩ D.hd₁ hspec sU hU, fun Y => by
    rw [← hgY]; exact hVY Y, hgf, hnorm U hU hUb, hnV, ?_⟩
  have e : g = hV.toLp _ + (d₂ - D.d₁) • B g := by rw [← hgf]; abel
  have h1 : ‖(d₂ - D.d₁) • B g‖ ≤ 1 / 2 * ‖g‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |d₂ - D.d₁| * ‖B g‖ ≤ |d₂ - D.d₁| * (‖B‖ * ‖g‖) :=
          mul_le_mul_of_nonneg_left (B.le_opNorm g) (abs_nonneg _)
      _ = (|d₂ - D.d₁| * ‖B‖) * ‖g‖ := by ring
      _ ≤ 1 / 2 * ‖g‖ := mul_le_mul_of_nonneg_right hsm (norm_nonneg _)
  have h2 : ‖g‖ ≤ ‖hV.toLp _‖ + ‖(d₂ - D.d₁) • B g‖ := by
    calc ‖g‖ = ‖hV.toLp _ + (d₂ - D.d₁) • B g‖ := congrArg norm e
      _ ≤ _ := norm_add_le _ _
  linarith

/-- **`CoexConv` holds** (for every data set, `N ≥ 1`). -/
theorem coexConv (hN : 1 ≤ N) (hΩ : IsSmoothConnectedDomain Ω) : D.CoexConv := by
  have hN0 : 0 < N := hN
  have := fact_one_le_expQ (N := N)
  have hΩo : IsOpen Ω := hΩ.isOpen
  have hΩb : Bornology.IsBounded Ω := hΩ.isBounded
  have hQK : Ω ×ˢ Ioc (0 : ℝ) 1 ⊆ closure Ω ×ˢ Icc 0 1 :=
    prod_mono subset_closure Ioc_subset_Icc_self
  have hKc : IsCompact (closure Ω ×ˢ Icc (0 : ℝ) 1) := hΩb.isCompact_closure.prod isCompact_Icc
  have hsub : closure Ω ×ˢ Icc (0 : ℝ) 1 ⊆ closure Ω ×ˢ univ :=
    prod_mono subset_rfl (subset_univ _)
  have : IsFiniteMeasure (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.2 ((measure_mono hQK).trans_lt hKc.measure_lt_top).ne
  obtain ⟨R0, B, RY, hspec, hRYc⟩ := exists_resSpec_compact hN0 hΩ D.hd₁
  obtain ⟨Bm, hBm0, hBm⟩ := exists_abs_le_of_periodic hΩb D.m_cont D.m_per
  set Bb := Bm + 1 with hBbdef
  have hBb : 0 < Bb := by linarith
  have hmB : ∀ X ∈ closure Ω ×ˢ univ, |D.m X| ≤ Bb := fun X hX =>
    (hBm X hX).trans (by linarith)
  have hmB' : ∀ X ∈ closure Ω ×ˢ univ, D.m X ≤ Bb := fun X hX =>
    (le_abs_self _).trans (hmB X hX)
  set Cμ := (measureUnivNNReal (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) : ℝ) ^
    (ENNReal.ofReal ((N : ℝ) + 3)).toReal⁻¹ with hCμ
  have hCμ0 : 0 ≤ Cμ := Real.rpow_nonneg (NNReal.coe_nonneg _) _
  set G := (3 * Bb + 1) * Bb with hG
  have hG0 : 0 ≤ G := by positivity
  set Lc := 4 * Bb + 1 with hLc
  have hLc0 : 0 ≤ Lc := by positivity
  intro ρ hρ
  by_contra hcon
  push Not at hcon
  set ε₀ := 1 / (2 * (‖B‖ + 1)) with hε₀
  have hε₀0 : 0 < ε₀ := by positivity
  have hε₀B : ε₀ * ‖B‖ ≤ 1 / 2 := by
    rw [hε₀, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [norm_nonneg B]
  choose d₂ hd₂a hd₂b U V hUV X hX hXρ using fun n : ℕ => hcon (ε₀ / (n + 1)) (by positivity)
  have hd₂pos : ∀ n, 0 < d₂ n := fun n => D.hd₁.trans (hd₂a n)
  have hdiff : ∀ n, |d₂ n - D.d₁| ≤ ε₀ / (n + 1) := fun n => by
    rw [abs_of_pos (by linarith [hd₂a n])]; linarith [hd₂b n]
  have hsm : ∀ n, |d₂ n - D.d₁| * ‖B‖ ≤ 1 / 2 := fun n => by
    have h1 : ε₀ / (n + 1) ≤ ε₀ :=
      div_le_self hε₀0.le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    calc _ ≤ ε₀ * ‖B‖ := mul_le_mul_of_nonneg_right ((hdiff n).trans h1) (norm_nonneg _)
      _ ≤ 1 / 2 := hε₀B
  have hbd : ∀ n, ∀ Y ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, U n Y ≤ Bb ∧ V n Y ≤ Bb := fun n =>
    (hUV n).le_bound hN hΩ D.hd₁ (hd₂pos n) hBb hmB'
  have hnn : ∀ n, ∀ Y ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 ≤ U n Y ∧ 0 ≤ V n Y := fun n Y hY => by
    obtain ⟨-, -, -, -, nU, nV, -⟩ := hUV n
    exact ⟨nU Y (hsub hY), nV Y (hsub hY)⟩
  choose hUm hVm g hrU hrV hgeq hnU hnV hng using fun n =>
    D.coex_rep hN0 hΩ hspec (hd₂pos n) (hsm n) (hUV n) (hbd n) hmB
  -- extraction of convergent subsequences
  have hcpt := hRYc.isCompact_closure_image_closedBall (2 * (Cμ * G))
  have hamem : ∀ n, RY ((hUm n).toLp _) ∈ closure (RY '' Metric.closedBall 0 (2 * (Cμ * G))) :=
    fun n => subset_closure ⟨_, mem_closedBall_zero_iff.2 ((hnU n).trans
      (by nlinarith [mul_nonneg hCμ0 hG0])), rfl⟩
  have hbmem : ∀ n, RY (g n) ∈ closure (RY '' Metric.closedBall 0 (2 * (Cμ * G))) :=
    fun n => subset_closure ⟨_, mem_closedBall_zero_iff.2 (hng n), rfl⟩
  obtain ⟨Uh, -, φ₁, hφ₁, hlim1⟩ := hcpt.tendsto_subseq hamem
  obtain ⟨Vh, -, φ₂, hφ₂, hlim2⟩ := hcpt.tendsto_subseq fun n => hbmem (φ₁ n)
  set ψ := φ₁ ∘ φ₂ with hψdef
  have hψ : StrictMono ψ := hφ₁.comp hφ₂
  have hlimU : Tendsto (fun n => RY ((hUm (ψ n)).toLp _)) atTop (𝓝 Uh) :=
    hlim1.comp hφ₂.tendsto_atTop
  have hlimV : Tendsto (fun n => RY (g (ψ n))) atTop (𝓝 Vh) := hlim2
  have hdU := tendsto_iff_dist_tendsto_zero.1 hlimU
  have hdV := tendsto_iff_dist_tendsto_zero.1 hlimV
  -- pointwise comparison with the limits
  have hptU : ∀ n, ∀ Y (hY : Y ∈ closure Ω ×ˢ Icc (0 : ℝ) 1),
      |U (ψ n) Y - Uh ⟨Y, hY⟩| ≤ dist (RY ((hUm (ψ n)).toLp _)) Uh := fun n Y hY => by
    rw [← hrU (ψ n) ⟨Y, hY⟩, ← Real.dist_eq]
    exact BoundedContinuousFunction.dist_coe_le_dist _
  have hptV : ∀ n, ∀ Y (hY : Y ∈ closure Ω ×ˢ Icc (0 : ℝ) 1),
      |V (ψ n) Y - Vh ⟨Y, hY⟩| ≤ dist (RY (g (ψ n))) Vh := fun n Y hY => by
    rw [← hrV (ψ n) ⟨Y, hY⟩, ← Real.dist_eq]
    exact BoundedContinuousFunction.dist_coe_le_dist _
  have hUhb : ∀ Y (hY : Y ∈ closure Ω ×ˢ Icc (0 : ℝ) 1), 0 ≤ Uh ⟨Y, hY⟩ ∧ Uh ⟨Y, hY⟩ ≤ Bb := by
    intro Y hY
    have ht := ((continuous_eval_const (⟨Y, hY⟩ : ↥(closure Ω ×ˢ Icc (0 : ℝ) 1))).tendsto
      _).comp hlimU
    refine ⟨ge_of_tendsto' ht fun n => ?_, le_of_tendsto' ht fun n => ?_⟩
    · change 0 ≤ RY ((hUm (ψ n)).toLp _) ⟨Y, hY⟩
      rw [hrU]; exact (hnn _ Y hY).1
    · change RY ((hUm (ψ n)).toLp _) ⟨Y, hY⟩ ≤ Bb
      rw [hrU]; exact (hbd _ Y hY).1
  have hVhb : ∀ Y (hY : Y ∈ closure Ω ×ˢ Icc (0 : ℝ) 1), 0 ≤ Vh ⟨Y, hY⟩ ∧ Vh ⟨Y, hY⟩ ≤ Bb := by
    intro Y hY
    have ht := ((continuous_eval_const (⟨Y, hY⟩ : ↥(closure Ω ×ˢ Icc (0 : ℝ) 1))).tendsto
      _).comp hlimV
    refine ⟨ge_of_tendsto' ht fun n => ?_, le_of_tendsto' ht fun n => ?_⟩
    · change 0 ≤ RY (g (ψ n)) ⟨Y, hY⟩
      rw [hrV]; exact (hnn _ Y hY).2
    · change RY (g (ψ n)) ⟨Y, hY⟩ ≤ Bb
      rw [hrV]; exact (hbd _ Y hY).2
  -- the limit functions and their sources
  set Ub := extK Ω Uh with hUbdef
  set Vb := extK Ω Vh with hVbdef
  have hUbe : ∀ Y (hY : Y ∈ closure Ω ×ˢ Icc (0 : ℝ) 1), Ub Y = Uh ⟨Y, hY⟩ := fun Y hY =>
    extK_of_mem Uh ⟨Y, hY⟩
  have hVbe : ∀ Y (hY : Y ∈ closure Ω ×ˢ Icc (0 : ℝ) 1), Vb Y = Vh ⟨Y, hY⟩ := fun Y hY =>
    extK_of_mem Vh ⟨Y, hY⟩
  have hcm : ContinuousOn (fun X => D.m X - Ub X - Vb X) (closure Ω ×ˢ Icc 0 1) :=
    ((D.m_cont.mono hsub).sub (continuousOn_extK Uh)).sub (continuousOn_extK Vh)
  have hUhm : MemLp (fun X => (D.m X - Ub X - Vb X + 1) * Ub X)
      (ENNReal.ofReal ((N : ℝ) + 3)) (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) :=
    (memLp_of_continuousOn_K hΩo hΩb ((hcm.add (continuousOn_const (c := (1 : ℝ)))).mul
      (continuousOn_extK Uh))).2 _
  have hVhm : MemLp (fun X => (D.m X - Ub X - Vb X + 1) * Vb X)
      (ENNReal.ofReal ((N : ℝ) + 3)) (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) :=
    (memLp_of_continuousOn_K hΩo hΩb ((hcm.add (continuousOn_const (c := (1 : ℝ)))).mul
      (continuousOn_extK Vh))).2 _
  obtain ⟨e, hedef⟩ : ∃ e : ℕ → ℝ,
      e = fun n => dist (RY ((hUm (ψ n)).toLp _)) Uh + dist (RY (g (ψ n))) Vh := ⟨_, rfl⟩
  have he0 : ∀ n, 0 ≤ e n := fun n => by rw [hedef]; exact add_nonneg dist_nonneg dist_nonneg
  have he : Tendsto e atTop (𝓝 0) := by rw [hedef]; simpa using hdU.add hdV
  have heU : ∀ n, ∀ Y ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, |U (ψ n) Y - Ub Y| ≤ e n := fun n Y hY => by
    rw [hUbe Y hY, hedef]; exact (hptU n Y hY).trans (le_add_of_nonneg_right dist_nonneg)
  have heV : ∀ n, ∀ Y ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, |V (ψ n) Y - Vb Y| ≤ e n := fun n Y hY => by
    rw [hVbe Y hY, hedef]; exact (hptV n Y hY).trans (le_add_of_nonneg_left dist_nonneg)
  have hbU : ∀ n, ∀ Y ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 ≤ U (ψ n) Y ∧ U (ψ n) Y ≤ Bb :=
    fun n Y hY => ⟨(hnn _ Y hY).1, (hbd _ Y hY).1⟩
  have hbV : ∀ n, ∀ Y ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 ≤ V (ψ n) Y ∧ V (ψ n) Y ≤ Bb :=
    fun n Y hY => ⟨(hnn _ Y hY).2, (hbd _ Y hY).2⟩
  have hmK : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, |D.m X| ≤ Bb := fun X hX => hmB X (hsub hX)
  have hcU : Tendsto (fun n => (hUm (ψ n)).toLp _) atTop (𝓝 (hUhm.toLp _)) :=
    tendsto_toLp_src hΩo hBb.le hmK (fun n => hUm (ψ n)) hUhm he0 he heU heV heU hbU hbV
      fun Y hY => by rw [hUbe Y hY]; exact hUhb Y hY
  have hcV : Tendsto (fun n => (hVm (ψ n)).toLp _) atTop (𝓝 (hVhm.toLp _)) :=
    tendsto_toLp_src hΩo hBb.le hmK (fun n => hVm (ψ n)) hVhm he0 he heU heV heV hbU hbV
      fun Y hY => by rw [hVbe Y hY]; exact hVhb Y hY
  -- `g (ψ n) − [(m − u − v + 1) v] → 0`
  have hgd : Tendsto (fun n => g (ψ n) - (hVm (ψ n)).toLp _) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim0 : Tendsto (fun n : ℕ => ε₀ * (1 / ((n : ℝ) + 1)) * ‖B‖ * (2 * (Cμ * G)))
        atTop (𝓝 0) := by
      simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ε₀).mul_const
        ‖B‖).mul_const (2 * (Cμ * G))
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hlim0
    have e : g (ψ n) - (hVm (ψ n)).toLp _ = (d₂ (ψ n) - D.d₁) • B (g (ψ n)) := by
      rw [← hgeq (ψ n)]; abel
    rw [e, norm_smul, Real.norm_eq_abs]
    have hψn : (n : ℝ) ≤ ψ n := by exact_mod_cast hψ.id_le n
    have h1 : |d₂ (ψ n) - D.d₁| ≤ ε₀ * (1 / ((n : ℝ) + 1)) := by
      refine (hdiff (ψ n)).trans ?_
      rw [mul_one_div]
      exact div_le_div_of_nonneg_left hε₀0.le (by positivity) (by linarith)
    calc |d₂ (ψ n) - D.d₁| * ‖B (g (ψ n))‖ ≤ |d₂ (ψ n) - D.d₁| * (‖B‖ * ‖g (ψ n)‖) :=
          mul_le_mul_of_nonneg_left (B.le_opNorm _) (abs_nonneg _)
      _ ≤ ε₀ * (1 / ((n : ℝ) + 1)) * (‖B‖ * (2 * (Cμ * G))) := by
          gcongr
          exact hng _
      _ = _ := by ring
  have hcg : Tendsto (fun n => g (ψ n)) atTop (𝓝 (hVhm.toLp _)) := by
    have := hgd.add hcV
    simpa using this
  -- identification of the limits
  have hUid : Uh = RY (hUhm.toLp _) :=
    tendsto_nhds_unique hlimU ((RY.continuous.tendsto _).comp hcU)
  have hVid : Vh = RY (hVhm.toLp _) :=
    tendsto_nhds_unique hlimV ((RY.continuous.tendsto _).comp hcg)
  obtain ⟨W, hWdef⟩ : ∃ W : E × ℝ → ℝ, W = fun X => Ub X + Vb X := ⟨_, rfl⟩
  have hWc : ContinuousOn W (closure Ω ×ˢ Icc 0 1) := by
    rw [hWdef]; exact (continuousOn_extK Uh).add (continuousOn_extK Vh)
  have hWn : ∀ Y ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 ≤ W Y := fun Y hY => by
    simp only [hWdef, hUbe Y hY, hVbe Y hY]
    linarith [(hUhb Y hY).1, (hVhb Y hY).1]
  have hWm : MemLp (fun X => (D.m X - W X + 1) * W X) (ENNReal.ofReal ((N : ℝ) + 3))
      (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) :=
    (memLp_of_continuousOn_K hΩo hΩb ((((D.m_cont.mono hsub).sub hWc).add
      (continuousOn_const (c := (1 : ℝ)))).mul hWc)).2 _
  have hsum : hUhm.toLp _ + hVhm.toLp _ = hWm.toLp _ := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_add (hUhm.toLp _) (hVhm.toLp _), hUhm.coeFn_toLp, hVhm.coeFn_toLp,
      hWm.coeFn_toLp] with X e1 e2 e3 e4
    rw [e1, Pi.add_apply, e2, e3, e4]
    simp only [hWdef]
    ring
  have hrepW : ∀ Y : ↥(closure Ω ×ˢ Icc (0 : ℝ) 1), RY (hWm.toLp _) Y = W Y := fun Y => by
    rw [← hsum, map_add, FunLike.coe_add, Pi.add_apply, ← hUid, ← hVid]
    simp only [hWdef, hUbe Y Y.2, hVbe Y Y.2]
  -- the two cases
  have hsumc : ∀ n, ∀ Y ∈ closure Ω ×ˢ Icc (0 : ℝ) 1,
      |U (ψ n) Y + V (ψ n) Y - W Y| ≤ 2 * e n := fun n Y hY => by
    have h1 := heU n Y hY
    have h2 := heV n Y hY
    have e' : U (ψ n) Y + V (ψ n) Y - W Y = (U (ψ n) Y - Ub Y) + (V (ψ n) Y - Vb Y) := by
      rw [hWdef]; ring
    rw [e']
    linarith [abs_add_le (U (ψ n) Y - Ub Y) (V (ψ n) Y - Vb Y)]
  rcases D.lim_cases hN hΩ hspec hWc hWn hWm hrepW with hW | hW
  · obtain ⟨n₀, hn₀⟩ := (Metric.tendsto_atTop.1 he) (ρ / 2) (by positivity)
    have h1 := hn₀ n₀ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (he0 n₀)] at h1
    have h2 := hsumc n₀ _ (hX (ψ n₀))
    rw [hW _ (hX (ψ n₀))] at h2
    have h3 := hXρ (ψ n₀)
    linarith
  · obtain ⟨X₀, hX₀, hmin⟩ := hKc.exists_isMinOn ⟨_, hX 0⟩ (D.hφc.mono hsub)
    have hφ0 : 0 < D.φ X₀ := D.hφpos X₀ (hsub hX₀)
    set κ := D.η * D.φ X₀ / 2 with hκ
    have hκ0 : 0 < κ := by have := D.hη; positivity
    obtain ⟨n₀, hn₀⟩ := (Metric.tendsto_atTop.1 he) (κ / 2) (by positivity)
    have h1 := hn₀ n₀ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (he0 n₀)] at h1
    refine D.false_of_small hΩ (hd₂pos (ψ n₀)) (hUV (ψ n₀)) hκ0 fun Y hY => ?_
    have h2 := hsumc n₀ Y hY
    rw [hW Y hY, sub_zero] at h2
    have h3 : D.φ X₀ ≤ D.φ Y := hmin hY
    have h4 : D.η * D.φ X₀ ≤ D.η * D.φ Y := mul_le_mul_of_nonneg_left h3 D.hη.le
    linarith [le_abs_self (U (ψ n₀) Y + V (ψ n₀) Y)]

/-- **`NoCoexNear` holds** (from `EigGap` and `CoexConv`). -/
theorem noCoexNear (hN : 1 ≤ N) (hΩ : IsSmoothConnectedDomain Ω) : D.NoCoexNear hN :=
  D.noCoexNear_of hN hΩ (D.eigGap hN hΩ) (D.coexConv hN hΩ)

end T1Data

/-- **Theorem 2.3.1, relative to the regularity input only**: the hypothesis `hE4` is the classical
regularity of the semi-trivial periodic state `(0, Θ)` (`T1Data.E4Hyp`, the same kind of input as
`hE4v` of `thm_2_3_2_rel`); the conclusion is exactly that of the statement `lamlou_thm_2_3_1`. -/
theorem thm_2_3_1_rel_E4 (hN : 1 ≤ N) (hΩ : IsSmoothConnectedDomain Ω)
    (hE4 : ∀ D : T1Data Ω, D.E4Hyp) :
    ∃ (m : E × ℝ → ℝ) (d₁ d₂ : ℝ), 0 < d₁ ∧ d₁ < d₂ ∧
      ContinuousOn m (closure Ω ×ˢ Set.univ) ∧
      (∃ α K : ℝ≥0, 0 < α ∧ α < 1 ∧ HolderOnWith K α m (closure Ω ×ˢ Set.univ)) ∧
      (∀ X ∈ closure Ω ×ˢ Set.univ, 0 < m X) ∧
      (∀ x ∈ closure Ω, ∀ t : ℝ, m (x, t + 1) = m (x, t)) ∧
      ∃ V : E × ℝ → ℝ, (∀ X ∈ closure Ω ×ˢ Set.Ici 0, 0 < V X) ∧
        (∀ x ∈ closure Ω, ∀ t : ℝ, 0 ≤ t → V (x, t + 1) = V (x, t)) ∧
        IsCompetitionNeumannSolution Ω 1 d₁ d₂ m 0 V ∧
        IsCompetitionGloballyAsymptoticallyStable Ω 1 d₁ d₂ m 0 V :=
  thm_2_3_1_rel_conv hN hΩ hE4 fun D => D.coexConv hN hΩ

end ReactionDiffusionLib.LamLou.Internal.Ch02Thm231

end
