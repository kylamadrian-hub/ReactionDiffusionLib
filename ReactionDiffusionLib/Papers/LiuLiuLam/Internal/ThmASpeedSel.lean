/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.Order.Field

/-!
# Choice of the speed in Lemma 3.12 and Proposition 3.13 of part III

Internal lemmas for Q. Liu, S. Liu, K.-Y. Lam, *Stacked invasion waves in a
competition–diffusion model with three species* (arXiv:1910.04217v2), Lemma 3.12 and Steps 1 and 3
of the proof of Proposition 3.13. With `λ₋(c) = (c − √(c² − 4dR))/(2d)` and
`λ₊(c) = (c + √(c² − 4dR))/(2d)` (the roots of `dλ² − cλ + R`):

* `lamM_eq`, `lamM_pos`, `antitoneOn_lamM`: `λ₋(c) = 2R/(c + √(c² − 4dR))` decreases on
  `c ≥ 2√(dR)`;
* `strictAntiOn_lamM_mul`: `c ↦ λ₋(c)(ĉ − c)` is strictly decreasing on `[c_L, ĉ]` when
  `4dR ≤ c_L²`, `0 < c_L`;
* `lamP_root`, `lamM_root`: both are roots;
* `exists_speed_sel`: the speed `c'` used in place of `s^μ(ĉ)`. If every speed `c ∈ (c_L, ĉ)`
  with `λ₋(c)(ĉ − c) < rh` is at least `b`, and `c_L < b`, then there is such a speed `c' > b`
  with moreover `rh < λ₊'(c')(ĉ − c')`, where `λ₊'` is the larger root for a smaller constant
  `R' < R`. (Lemma 3.12 states the bound `c̄₃ ≤ s^μ(ĉ)` through the infimum `s_ĉ` of these
  speeds; the proof of Proposition 3.13 only uses a speed with these two inequalities.)
-/

public section

namespace LiuLiuLam.Internal.ThmAMu

open Set Filter Topology Real

/-- The smaller root `(c − √(c² − 4dR))/(2d)` of `dλ² − cλ + R`. -/
@[expose] noncomputable def lamM (d R c : ℝ) : ℝ := (c - Real.sqrt (c ^ 2 - 4 * d * R)) / (2 * d)

/-- The larger root `(c + √(c² − 4dR))/(2d)` of `dλ² − cλ + R`. -/
@[expose] noncomputable def lamP (d R c : ℝ) : ℝ := (c + Real.sqrt (c ^ 2 - 4 * d * R)) / (2 * d)

variable {d R : ℝ}

theorem lamP_root (hd : 0 < d) {c : ℝ} (hc : 4 * d * R ≤ c ^ 2) :
    d * lamP d R c ^ 2 - c * lamP d R c + R = 0 := by
  have hs := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ c ^ 2 - 4 * d * R)
  set S := Real.sqrt (c ^ 2 - 4 * d * R) with hS
  set x := lamP d R c with hxdef
  have hx : 2 * d * x = c + S := by
    rw [hxdef, lamP, ← hS]; field_simp
  have h4 : 4 * d * (d * x ^ 2 - c * x + R) = 0 := by
    linear_combination (2 * d * x + c + S - 2 * c) * hx + hs
  exact (mul_eq_zero.1 h4).resolve_left (by positivity)

theorem lamM_root (hd : 0 < d) {c : ℝ} (hc : 4 * d * R ≤ c ^ 2) :
    d * lamM d R c ^ 2 - c * lamM d R c + R = 0 := by
  have hs := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ c ^ 2 - 4 * d * R)
  set S := Real.sqrt (c ^ 2 - 4 * d * R) with hS
  set x := lamM d R c with hxdef
  have hx : 2 * d * x = c - S := by
    rw [hxdef, lamM, ← hS]; field_simp
  have h4 : 4 * d * (d * x ^ 2 - c * x + R) = 0 := by
    linear_combination (2 * d * x + c - S - 2 * c) * hx + hs
  exact (mul_eq_zero.1 h4).resolve_left (by positivity)

theorem lamM_eq (hd : 0 < d) {c : ℝ} (hc0 : 0 < c) (hc : 4 * d * R ≤ c ^ 2) :
    lamM d R c = 2 * R / (c + Real.sqrt (c ^ 2 - 4 * d * R)) := by
  have hs := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ c ^ 2 - 4 * d * R)
  have hpos : 0 < c + Real.sqrt (c ^ 2 - 4 * d * R) := by positivity
  unfold lamM
  rw [div_eq_div_iff (by positivity) hpos.ne']
  linear_combination (-1 : ℝ) * hs

theorem lamM_pos (hd : 0 < d) (hR : 0 < R) {c : ℝ} (hc0 : 0 < c) (hc : 4 * d * R ≤ c ^ 2) :
    0 < lamM d R c := by
  rw [lamM_eq hd hc0 hc]; positivity

theorem lamM_le_half (hd : 0 < d) (c : ℝ) : lamM d R c ≤ c / (2 * d) := by
  unfold lamM
  have := Real.sqrt_nonneg (c ^ 2 - 4 * d * R)
  rw [div_le_div_iff_of_pos_right (by positivity)]
  linarith

theorem half_le_lamP (hd : 0 < d) (c : ℝ) : c / (2 * d) ≤ lamP d R c := by
  unfold lamP
  have := Real.sqrt_nonneg (c ^ 2 - 4 * d * R)
  rw [div_le_div_iff_of_pos_right (by positivity)]
  linarith

theorem antitoneOn_lamM (hd : 0 < d) (hR : 0 < R) {cL : ℝ} (hcL0 : 0 < cL)
    (hcL : 4 * d * R ≤ cL ^ 2) : AntitoneOn (lamM d R) (Ici cL) := by
  intro c₁ h₁ c₂ h₂ h12
  simp only [mem_Ici] at h₁ h₂
  have h₁' : 4 * d * R ≤ c₁ ^ 2 := hcL.trans (pow_le_pow_left₀ hcL0.le h₁ 2)
  have h₂' : 4 * d * R ≤ c₂ ^ 2 := hcL.trans (pow_le_pow_left₀ hcL0.le h₂ 2)
  rw [lamM_eq hd (hcL0.trans_le h₁) h₁', lamM_eq hd (hcL0.trans_le h₂) h₂']
  have hsq : Real.sqrt (c₁ ^ 2 - 4 * d * R) ≤ Real.sqrt (c₂ ^ 2 - 4 * d * R) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have hp : 0 < c₁ + Real.sqrt (c₁ ^ 2 - 4 * d * R) := by
    have := Real.sqrt_nonneg (c₁ ^ 2 - 4 * d * R); linarith
  exact div_le_div_of_nonneg_left (by positivity) hp (by linarith)

/-- **Monotonicity of `c ↦ λ₋(c)(ĉ − c)`**: strictly decreasing on `[c_L, ĉ]`. -/
theorem strictAntiOn_lamM_mul (hd : 0 < d) (hR : 0 < R) {cL ĉ : ℝ} (hcL0 : 0 < cL)
    (hcL : 4 * d * R ≤ cL ^ 2) : StrictAntiOn (fun c => lamM d R c * (ĉ - c)) (Icc cL ĉ) := by
  intro c₁ h₁ c₂ h₂ h12
  simp only
  have hanti := antitoneOn_lamM hd hR hcL0 hcL (mem_Ici.2 h₁.1) (mem_Ici.2 h₂.1) h12.le
  have h₂' : 4 * d * R ≤ c₂ ^ 2 := hcL.trans (pow_le_pow_left₀ hcL0.le h₂.1 2)
  have hpos := lamM_pos hd hR (hcL0.trans_le h₂.1) h₂'
  have e1 : lamM d R c₂ * (ĉ - c₂) < lamM d R c₂ * (ĉ - c₁) :=
    mul_lt_mul_of_pos_left (by linarith) hpos
  have e2 : lamM d R c₂ * (ĉ - c₁) ≤ lamM d R c₁ * (ĉ - c₁) :=
    mul_le_mul_of_nonneg_right hanti (by linarith [h₁.2, h₂.2])
  linarith

/-- **Choice of the speed** (Steps 1 and 3 of the proof of Proposition 3.13). Let
`0 < R' < R`, `0 < c_L < ĉ`, `4dR ≤ c_L²`, `rh > 0`. If `c_L < b` and every `c ∈ (c_L, ĉ)` with
`λ₋(c)(ĉ − c) < rh` satisfies `b ≤ c`, then some `c' ∈ (b, ĉ)` satisfies
`λ₋(c')(ĉ − c') < rh < λ₊'(c')(ĉ − c')` (with `λ₊'` the larger root for `R'`). -/
theorem exists_speed_sel (hd : 0 < d) (hR : 0 < R) {R' cL ĉ rh b : ℝ} (hR' : R' < R)
    (hcL0 : 0 < cL) (hcL : 4 * d * R ≤ cL ^ 2) (hcLĉ : cL < ĉ) (hrh : 0 < rh) (hb : cL < b)
    (hP : ∀ c, cL < c → c < ĉ → lamM d R c * (ĉ - c) < rh → b ≤ c) :
    ∃ c', b < c' ∧ c' < ĉ ∧ cL < c' ∧ lamM d R c' * (ĉ - c') < rh ∧
      rh < lamP d R' c' * (ĉ - c') := by
  set g : ℝ → ℝ := fun c => lamM d R c * (ĉ - c) with hg
  have hanti := strictAntiOn_lamM_mul (ĉ := ĉ) hd hR hcL0 hcL
  have hgc : Continuous g := by
    simp only [hg, lamM]; fun_prop
  -- `g c_L > rh`
  have hgL : rh < g cL := by
    by_contra hcon
    push Not at hcon
    have hmid : cL < (cL + b) / 2 := by linarith
    by_cases hbĉ : (cL + b) / 2 < ĉ
    · have h1 : g ((cL + b) / 2) < g cL :=
        hanti ⟨le_rfl, hcLĉ.le⟩ ⟨hmid.le, hbĉ.le⟩ hmid
      have := hP _ hmid hbĉ (by simp only [hg] at h1 hcon ⊢; linarith)
      linarith
    · push Not at hbĉ
      have hm' : cL < (cL + ĉ) / 2 := by linarith
      have hm'' : (cL + ĉ) / 2 < ĉ := by linarith
      have h1 : g ((cL + ĉ) / 2) < g cL := hanti ⟨le_rfl, hcLĉ.le⟩ ⟨hm'.le, hm''.le⟩ hm'
      have := hP _ hm' hm'' (by simp only [hg] at h1 hcon ⊢; linarith)
      linarith
  have hgĉ : g ĉ = 0 := by simp [hg]
  -- the crossing point `c*`
  obtain ⟨cs, hcs, hgcs⟩ := intermediate_value_Icc' hcLĉ.le hgc.continuousOn
    (⟨by rw [hgĉ]; exact hrh.le, hgL.le⟩ : rh ∈ Icc (g ĉ) (g cL))
  have hcsL : cL < cs := lt_of_le_of_ne hcs.1 (by rintro rfl; linarith)
  have hcsĉ : cs < ĉ := lt_of_le_of_ne hcs.2 (by rintro rfl; rw [hgĉ] at hgcs; linarith)
  have hbcs : b ≤ cs := by
    refine le_of_forall_gt fun c hc => ?_
    have hmin := lt_min hc hcsĉ
    set m := (cs + min c ĉ) / 2 with hm
    have hm1 : cs < m := by rw [hm]; linarith
    have hm2 : m < min c ĉ := by rw [hm]; linarith
    have hmc : m < c := hm2.trans_le (min_le_left _ _)
    have hmĉ : m < ĉ := hm2.trans_le (min_le_right _ _)
    have h1 : g m < g cs := hanti hcs ⟨hcsL.le.trans hm1.le, hmĉ.le⟩ hm1
    exact (hP m (hcsL.trans hm1) hmĉ (by simp only [hg] at h1 hgcs ⊢; linarith)).trans_lt hmc
  -- `rh < λ₊'(c*)(ĉ − c*)`
  have hcs0 : 0 < cs := hcL0.trans hcsL
  have hstrict : lamM d R cs < lamP d R' cs := by
    have h1 := lamM_le_half (R := R) hd cs
    have h2 := half_le_lamP (R := R') hd cs
    rcases lt_or_eq_of_le h1 with h | h
    · linarith
    rcases lt_or_eq_of_le h2 with h' | h'
    · linarith
    exfalso
    have e1 : Real.sqrt (cs ^ 2 - 4 * d * R) = 0 := by
      unfold lamM at h
      rw [div_left_inj₀ (by positivity)] at h
      linarith
    have e2 : Real.sqrt (cs ^ 2 - 4 * d * R') = 0 := by
      unfold lamP at h'
      rw [div_left_inj₀ (by positivity)] at h'
      linarith
    have hcs2 : 4 * d * R ≤ cs ^ 2 := hcL.trans (pow_le_pow_left₀ hcL0.le hcsL.le 2)
    rw [Real.sqrt_eq_zero (by linarith)] at e1
    rw [Real.sqrt_eq_zero'] at e2
    nlinarith
  have hk : rh < lamP d R' cs * (ĉ - cs) := by
    have : g cs < lamP d R' cs * (ĉ - cs) :=
      mul_lt_mul_of_pos_right hstrict (by linarith)
    simp only [hg] at this hgcs; linarith
  set k : ℝ → ℝ := fun c => lamP d R' c * (ĉ - c) with hkdef
  have hkc : Continuous k := by
    simp only [hkdef, lamP]; fun_prop
  have hev : ∀ᶠ c in 𝓝[>] cs, rh < k c ∧ c < ĉ :=
    ((hkc.tendsto cs).eventually (lt_mem_nhds hk)).filter_mono nhdsWithin_le_nhds |>.and
      ((gt_mem_nhds hcsĉ).filter_mono nhdsWithin_le_nhds)
  obtain ⟨c', ⟨hk', hc'ĉ⟩, hc'⟩ := (hev.and self_mem_nhdsWithin).exists
  have hc'cs : cs < c' := hc'
  refine ⟨c', hbcs.trans_lt hc'cs, hc'ĉ, hcsL.trans hc'cs, ?_, hk'⟩
  have h1 : g c' < g cs := hanti hcs ⟨hcsL.le.trans hc'cs.le, hc'ĉ.le⟩ hc'cs
  simp only [hg] at h1 hgcs; linarith

end LiuLiuLam.Internal.ThmAMu

end
