/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmAProp313
public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmASuper
public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmARateDecay
public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmAA2Speed

/-!
# Theorem A of part III: Propositions 3.13 and 3.14 for the solution

Internal lemma for Q. Liu, S. Liu, K.-Y. Lam III (arXiv:1910.04217v2), Propositions 3.13
and 3.14 for a solution under `(H_{c₁,c₂,λ})`, with Lemma 3.12 as a hypothesis (`h312`, the
conclusion of Lemma A.2 at the speeds it reaches). Let `f` be a `C¹` solution of
`ρ − sρ' + d₃|ρ'|² + r₃(1 − a₃₂) ≤ 0` on `(b₁, c₂)`, positive on `[b₁, c₂]`, with
`f(c₂) ≤ w_{3,*}(1, c₂)`, where `b₁` exceeds a speed `c_W` of a wave of (1.11). Then every
`c > b₁` is above an element of the upper speed set of `u₃` (`exists_upper_lt_of_mem_E`).

The number `c̄₃` is `sInf (upperSpeedSet (u 2))`; the set is nonempty (every speed above
`σ₃(λ)`, `mem_upperSpeedSet_of_sigma3_lt`) and bounded below by `0`.
-/

public section

namespace LiuLiuLam.Internal.ThmAMu

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Spreading LiuLiuLam.III
  LiuLiuLam.Internal LiuLiuLam.Internal.Rate LiuLiuLam.Internal.ThmB LiuLiuLam.Internal.ThmAC
  LiuLiuLam.Internal.ThmAA2
open scoped ENNReal

variable {d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ c₁ c₂ : ℝ} {lam : ℝ≥0∞}
  {u₀ : Fin 3 → ℝ → ℝ} {u : Fin 3 → ℝ → ℝ → ℝ}

/-- `c̄₃ ≤ b` in the encoding of the statement, from `sInf`. -/
theorem forall_exists_of_sInf_le {S : Set ℝ} {b : ℝ} (hS : S.Nonempty) (h : sInf S ≤ b) :
    ∀ c > b, ∃ c' ∈ S, c' < c := fun _ hc => exists_lt_of_csInf_lt hS (h.trans_lt hc)

theorem sInf_le_of_forall_exists {S : Set ℝ} {b : ℝ} (hbdd : BddBelow S)
    (h : ∀ c > b, ∃ c' ∈ S, c' < c) : sInf S ≤ b := by
  refine le_of_forall_gt fun c hc => ?_
  obtain ⟨c', hc', hlt⟩ := h c hc
  exact (csInf_le hbdd hc').trans_lt hlt

/-- **Propositions 3.13 and 3.14 for the solution**, given Lemma 3.12 (`h312`). -/
theorem exists_upper_lt_of_mem_E (hd₁ : 0 < d₁) (hd₃ : 0 < d₃) (hr₁ : 0 < r₁) (hr₃ : 0 < r₃)
    (ha₁₂ : 0 < a₁₂) (ha₁₃ : 0 < a₁₃) (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃) (ha₃₁ : 0 < a₃₁)
    (ha₃₂ : 0 < a₃₂) (ha₃ : a₃₁ + a₃₂ < 1) (ha₂₁₁ : a₂₁ < 1) (hlam : 0 < lam)
    (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u)
    (hH : SatisfiesHc1c2 d₃ r₃ c₁ c₂ lam u₀ u) {cW b₁ : ℝ}
    (hcW : cW ∈ llwSpeeds3 d₃ r₃ a₂₁ a₂₃ a₃₂) (hcWb : cW < b₁) (hb₁ : b₁ < c₂) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f)
    (hfs : ∀ s ∈ Ioo b₁ c₂, f s - s * deriv f s + d₃ * deriv f s ^ 2 + r₃ * (1 - a₃₂) ≤ 0)
    (hfpos : ∀ s ∈ Icc b₁ c₂, 0 < f s) (hc₂ : f c₂ ≤ lowerRate (u 2) c₂)
    (h312 : ∀ b, (∃ c' ∈ upperSpeedSet (u 2), c' < b) → b < c₂ → ∀ μ, 0 < μ →
      μ < lowerRate (u 2) b → ∀ c, cW < c → c < b →
        lamM d₃ (r₃ * (1 - a₃₂ * (1 - a₂₁))) c * (b - c) < μ →
        ∀ c₄ > c, ∃ c' ∈ upperSpeedSet (u 2), c' < c₄) :
    ∀ c > b₁, ∃ c' ∈ upperSpeedSet (u 2), c' < c := by
  obtain ⟨hmem, hpos⟩ := u3_basic hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hsol hH
  have h1 : ∀ t, 0 < t → ∀ x, u 2 t x ≤ 1 := fun t ht x => (hmem 2 t ht.le x).2
  have hC : HasC21d (u 2) (Ioi 0 ×ˢ univ) := lvn_hasC21 hsol 2
  have hcont : ContinuousOn (Function.uncurry (u 2)) (Ici 0 ×ˢ univ) := (hsol 2).1
  have hfin : ∀ Ω, RateFin (u 2) Ω := fun Ω => rateFin_of_linear (D := d₃)
    (K := r₃ * (a₃₁ + a₃₂ + 1)) hd₃ (by positivity) hC hcont hpos h1
    (u3_linear hr₃ ha₃₁ ha₃₂ hmem hsol) Ω
  have hσ := hH.1.2
  -- wave speed bound
  have ha₁ : a₃₂ * (1 - a₂₁) < 1 := by
    have : a₃₂ * (1 - a₂₁) ≤ a₃₂ := mul_le_of_le_one_right ha₃₂.le (by linarith)
    linarith
  obtain ⟨hcW0, hcW2⟩ := llwSpeeds3_sq_ge hd₃ hr₃ ha₂₁₁ ha₂₃ ha₃₂ ha₁ hcW
  -- a speed `c₂' ∈ (σ₃, c₂)` in the upper speed set
  set c₂' := (max (sigma3 d₃ r₃ lam) 0 + c₂) / 2 with hc₂'
  have hm1 := le_max_left (sigma3 d₃ r₃ lam) 0
  have hm2 := le_max_right (sigma3 d₃ r₃ lam) 0
  have hc₂0 : 0 < c₂ := hcW0.trans (hcWb.trans hb₁)
  have hmaxc₂ : max (sigma3 d₃ r₃ lam) 0 < c₂ := max_lt hσ hc₂0
  have hc₂'c₂ : c₂' < c₂ := by rw [hc₂']; linarith
  have hc₂'mem : c₂' ∈ upperSpeedSet (u 2) :=
    mem_upperSpeedSet_of_sigma3_lt hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hlam hsol hH
      (by rw [hc₂']; linarith) (by rw [hc₂']; linarith)
  have hne : (upperSpeedSet (u 2)).Nonempty := ⟨c₂', hc₂'mem⟩
  have hbdd : BddBelow (upperSpeedSet (u 2)) := ⟨0, fun c hc => hc.1.le⟩
  set cbar := sInf (upperSpeedSet (u 2)) with hcbar
  have hcbarc₂ : cbar < c₂ := (csInf_le hbdd hc₂'mem).trans_lt (by rw [hc₂']; linarith)
  have hex : ∀ c, cbar < c → ∃ c' ∈ upperSpeedSet (u 2), c' < c :=
    fun c hc => exists_lt_of_csInf_lt hne hc
  have hR₂ : 0 < r₃ * (1 - a₃₂) := mul_pos hr₃ (by linarith)
  have hRR : r₃ * (1 - a₃₂) < r₃ * (1 - a₃₂ * (1 - a₂₁)) := by
    have : a₃₂ * (1 - a₂₁) < a₃₂ := by nlinarith
    exact mul_lt_mul_of_pos_left (by linarith) hr₃
  have hb₁0 : 0 < b₁ := hcW0.trans hcWb
  have hIcc : Icc b₁ c₂ ⊆ Ioi 0 := fun s hs => hb₁0.trans_le hs.1
  have hcb := cbar_le_of_push (Rf := fun _ => r₃ * (1 - a₃₂)) (F := lowerRate (u 2)) hd₃ hR₂
    hRR hcW0 hcW2 hcWb hb₁ hcbarc₂ hf hfs hfpos
    (lowerSemicontinuousOn_lowerRate hpos h1 (hfin _))
    (fun s hs => lowerRate_nonneg hpos h1 (hfin (Icc b₁ c₂)) hs) hc₂
    (fun c' hc' hc'2 => ⟨u3_isSpeedSuper_mid hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂
      hsol hH (hex c' hc'), fun s _ => by rw [limsup_const]⟩)
    (fun b hb hb2 μ hμ hμb c hc1 hc2 hc3 => sInf_le_of_forall_exists hbdd
      (h312 b (hex b hb) hb2 μ hμ hμb c hc1 hc2 hc3))
    (fun ĉ hĉ1 hĉ2 hright => by
      rcases le_or_gt c₂' ĉ with h | h
      · exact (csInf_le hbdd hc₂'mem).trans h
      refine le_of_forall_gt fun b hb => ?_
      set b' := min ((ĉ + b) / 2) ((ĉ + c₂') / 2) with hb'
      have hb'1 : ĉ < b' := lt_min (by linarith) (by linarith)
      have hb'2 : b' < c₂' := (min_le_right _ _).trans_lt (by linarith)
      have hb'b : b' < b := (min_le_left _ _).trans_lt (by linarith)
      have hdec := uniform_decay_of_le_lowerRate hpos h1 hb'2.le
        (hf.continuous.continuousOn)
        (fun s hs => hfpos s ⟨hĉ1.trans (hb'1.le.trans hs.1), hs.2.trans hc₂'c₂.le⟩)
        (fun s hs => hright s ⟨hb'1.trans_le hs.1, hs.2.trans hc₂'c₂.le⟩)
      have hmem' : b' ∈ upperSpeedSet (u 2) :=
        mem_upperSpeedSet_of_decay (hb₁0.trans_le (hĉ1.trans hb'1.le)) hdec
          (fun η hη => (hc₂'mem.2 η hη))
      exact (csInf_le hbdd hmem').trans_lt hb'b)
  exact forall_exists_of_sInf_le hne hcb

end LiuLiuLam.Internal.ThmAMu

end
