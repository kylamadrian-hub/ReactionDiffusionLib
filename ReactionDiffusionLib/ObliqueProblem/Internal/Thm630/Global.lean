/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.Thm630.ChartLocal

/-!
# The global oblique estimate on a `C^{2,α}` domain

This is the covering argument of Gilbarg–Trudinger Theorem 6.30 ("a repetition of the arguments
in Lemma 6.5 and Theorem 6.6"):

* `exists_interior_estimate`: Lemma 6.29 with an empty flat portion, applied to a translate of
  `Ω`, is the interior weighted estimate `d_x |Du|, d_x² |D²u|, d_{x,y}^{2+α} [D²u]_α ≤ C (...)`
  with `d_x = dist (x, ∂Ω)`;
* `exists_global_estimate`: finitely many boundary charts cover `∂Ω`
  (`exists_chart_local_estimate`), the rest of `Ω̄` lies at positive distance from `∂Ω`, and a
  Lebesgue number of the cover separates near pairs (estimated in one chart or in the interior)
  from far pairs (estimated by the sup bound of `D²u`).
-/

public section

noncomputable section

namespace ReactionDiffusionLib.ObliqueProblem.Thm630

open Set Metric Filter Topology TauCeti.PDE
open scoped NNReal

variable {m : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}

local notation "Eₘ" => EuclideanSpace ℝ (Fin (m + 1))

/-- **Interior estimate** (Lemma 6.29 with `T = ∅`): with `d_x = dist (x, ∂Ω)`,
`d_x |Du|, d_x² |D²u| ≤ C (M₀ + Mφ + Mf)` and
`min (d_x, d_y)^{2+α} |D²u(x) - D²u(y)| ≤ C (M₀ + Mφ + Mf) |x - y|^α` in `Ω`. -/
theorem exists_interior_estimate (h629 : Lemma629) (hα : 0 < α) (hα1 : α < 1)
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {lam Lam κ : ℝ} (hlam : 0 < lam)
    (hLam : 0 ≤ Lam) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {a : Eₘ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {b β : Eₘ → Eₘ} {c γ u φ : Eₘ → ℝ}
        {Du : Eₘ → Eₘ →L[ℝ] ℝ} {M₀ Mφ Mf : ℝ},
        Hyps630 Ω α lam Lam κ a b β c γ u φ Du M₀ Mφ Mf →
        ∀ x ∈ Ω, infDist x (frontier Ω) * ‖fderiv ℝ u x‖ ≤ C * (M₀ + Mφ + Mf) ∧
          infDist x (frontier Ω) ^ 2 * ‖iteratedFDeriv ℝ 2 u x‖ ≤ C * (M₀ + Mφ + Mf) ∧
          ∀ y ∈ Ω, min (infDist x (frontier Ω)) (infDist y (frontier Ω)) ^ (2 + (α : ℝ)) *
              ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ ≤
            C * (M₀ + Mφ + Mf) * dist x y ^ (α : ℝ) := by
  obtain ⟨r₀, hr₀⟩ := (isBounded_iff_subset_ball (0 : Eₘ)).1 hΩb
  set v : Eₘ := (-r₀) • EuclideanSpace.single 0 1 with hv
  obtain ⟨C, hC, hest⟩ := lemma629_shift h629 hα hα1 (lam := lam) (Lam := Lam) (κ := κ)
    (d := diam Ω) hlam hLam hκ v
  refine ⟨C, hC, ?_⟩
  intro a b β c γ u φ Du M₀ Mφ Mf H x hx
  have hsub : Ω ∪ shiftFlat m v '' ∅ ⊆ closure Ω := by
    rw [image_empty, union_empty]; exact subset_closure
  have hΩv : Ω ⊆ {x : Eₘ | v 0 < x 0} := fun z hz ↦ by
    have h1 := PiLp.norm_apply_le z 0
    have h2 := mem_ball_zero_iff.1 (hr₀ hz)
    rw [Real.norm_eq_abs] at h1
    have h3 : v 0 = -r₀ := by simp [hv]
    change v 0 < z 0
    rw [h3]
    linarith [neg_abs_le (z 0)]
  have key := @hest Ω ∅ a b c u (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) Du M₀ 0 Mf hΩo hΩb rfl
    hΩv isOpen_empty (by simp) H.hell H.ha H.hb H.hc contDiffOn_empty
    (fun i ↦ ⟨fun x' hx' ↦ hx'.elim, fun j ↦ ⟨fun x' hx' ↦ hx'.elim, fun x' hx' ↦ hx'.elim⟩⟩)
    contDiffOn_empty (fun x' hx' ↦ hx'.elim)
    (fun j ↦ ⟨fun x' hx' ↦ hx'.elim, fun x' hx' ↦ hx'.elim⟩) (fun x' hx' ↦ hx'.elim)
    H.hM₀ le_rfl H.hMf (H.huc.mono hsub) H.hu2
    (fun K _ _ ↦ by obtain ⟨Ku, h⟩ := H.huh; exact ⟨Ku, h.mono inter_subset_right⟩)
    (H.hDuc.mono hsub) H.hDu H.hu0 contDiffOn_empty (fun x' hx' ↦ hx'.elim)
    (fun j ↦ ⟨fun x' hx' ↦ hx'.elim, fun x' hx' ↦ hx'.elim⟩) (fun x' hx' ↦ hx'.elim) H.hf0 H.hfh
  have hfd : ∀ z, flatDist Ω ∅ v z = infDist z (frontier Ω) := fun z ↦ by
    simp [flatDist]
  have hQ : C * (M₀ + 0 + Mf) ≤ C * (M₀ + Mφ + Mf) :=
    mul_le_mul_of_nonneg_left (by linarith [H.hMφ]) hC.le
  obtain ⟨k1, k2, k3⟩ := key x hx
  rw [hfd] at k1 k2
  refine ⟨k1.trans hQ, k2.trans hQ, fun y hy ↦ ?_⟩
  have := k3 y hy
  rw [hfd, hfd] at this
  exact this.trans (mul_le_mul_of_nonneg_right hQ (by positivity))

/-- **The global estimate.** For a bounded `C^{2,α}` domain `Ω`, under the hypotheses of
Theorem 6.30: `|Du|, |D²u| ≤ C (M₀ + Mφ + Mf)` in `Ω` and `D²u` is `α`-Hölder on `Ω` with
constant `C (M₀ + Mφ + Mf)`, with `C` depending only on `Ω, m, α, λ, Λ, κ`. -/
theorem exists_global_estimate (h629 : Lemma629) (hα : 0 < α) (hα1 : α < 1)
    (hΩ : IsC2AlphaDomain (Nat.succ_pos m) Ω α) {lam Lam κ : ℝ} (hlam : 0 < lam)
    (hLam : 0 ≤ Lam) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {a : Eₘ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {b β : Eₘ → Eₘ} {c γ u φ : Eₘ → ℝ}
        {Du : Eₘ → Eₘ →L[ℝ] ℝ} {M₀ Mφ Mf : ℝ},
        Hyps630 Ω α lam Lam κ a b β c γ u φ Du M₀ Mφ Mf →
        (∀ x ∈ Ω, ‖fderiv ℝ u x‖ ≤ C * (M₀ + Mφ + Mf) ∧
          ‖iteratedFDeriv ℝ 2 u x‖ ≤ C * (M₀ + Mφ + Mf)) ∧
        HolderOnWith (C * (M₀ + Mφ + Mf)).toNNReal α (iteratedFDeriv ℝ 2 u) Ω := by
  have hΩo := hΩ.isOpen
  have hΩb := hΩ.isBounded
  rcases Ω.eq_empty_or_nonempty with hempty | hne
  · subst hempty
    exact ⟨1, one_pos, fun _ ↦ ⟨fun x hx ↦ hx.elim, fun x hx ↦ hx.elim⟩⟩
  have hfrne : (frontier Ω).Nonempty := by
    by_contra hfr
    rw [not_nonempty_iff_eq_empty, ← isClopen_iff_frontier_eq_empty, isClopen_iff] at hfr
    rcases hfr with h | h
    · exact hne.ne_empty h
    · exact NormedSpace.unbounded_univ ℝ Eₘ (h ▸ hΩb)
  -- the boundary charts
  have hfrc : IsCompact (frontier Ω) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  choose ch hch using fun p : frontier Ω ↦ exists_c2AlphaChart hΩ p.2
  choose Cc hCc hloc using fun p : frontier Ω ↦
    exists_chart_local_estimate h629 hα hα1 hΩo hΩb (ch p) hlam hLam hκ
  obtain ⟨s, hs⟩ := hfrc.elim_finite_subcover (fun p ↦ (ch p).subDomain (ch p).ρ)
    (fun p ↦ (ch p).isOpen_subDomain _)
    (fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, by
      have := (ch ⟨x, hx⟩).mem_subDomain_self (ch ⟨x, hx⟩).hρ
      rwa [hch] at this⟩)
  set W : Set Eₘ := ⋃ p ∈ s, (ch p).subDomain (ch p).ρ with hW
  have hWo : IsOpen W := isOpen_biUnion fun p _ ↦ (ch p).isOpen_subDomain _
  -- the interior part
  set K := closure Ω \ W with hK
  have hKc : IsCompact K := hΩ.isCompact_closure.diff hWo
  have hKΩ : K ⊆ Ω := fun x hx ↦ by
    by_contra hxΩ
    exact hx.2 (hs ⟨hx.1, by rwa [hΩo.interior_eq]⟩)
  obtain ⟨δ₀, hδ₀, hleb₀⟩ := lebesgue_number_lemma_of_metric hKc (c := fun _ : Unit ↦ Ω)
    (fun _ ↦ hΩo) (by rw [iUnion_const]; exact hKΩ)
  have hKδ : ∀ x ∈ K, δ₀ ≤ infDist x (frontier Ω) := by
    intro x hx
    obtain ⟨_, hball⟩ := hleb₀ x hx
    rw [le_infDist hfrne]
    intro z hz
    by_contra hlt
    push Not at hlt
    have hzΩ : z ∈ Ω := hball (by rw [mem_ball, dist_comm]; exact hlt)
    exact (hΩo.frontier_eq ▸ hz).2 hzΩ
  obtain ⟨Ci, hCi, hint⟩ := exists_interior_estimate h629 hα hα1 hΩo hΩb hlam hLam hκ
  -- the Lebesgue number of the cover of `Ω̄`
  set V : Set Eₘ := {x | δ₀ / 2 < infDist x (frontier Ω)} with hV
  have hVo : IsOpen V := isOpen_lt continuous_const (continuous_infDist_pt _)
  obtain ⟨ε, hε, hleb⟩ := lebesgue_number_lemma_of_metric hΩ.isCompact_closure
    (c := fun o : Option s ↦ o.elim V fun p ↦ (ch p.1).subDomain (ch p.1).ρ)
    (fun o ↦ by cases o with | none => exact hVo | some p => exact (ch p.1).isOpen_subDomain _)
    (fun x hx ↦ by
      by_cases hxW : x ∈ W
      · obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hxW
        exact mem_iUnion.2 ⟨some ⟨p, hp⟩, hxp⟩
      · exact mem_iUnion.2 ⟨none, show δ₀ / 2 < infDist x (frontier Ω) by
          linarith [hKδ x ⟨hx, hxW⟩]⟩)
  -- constants
  set Cs : ℝ := ∑ p ∈ s, Cc p with hCs
  have hCs0 : 0 ≤ Cs := Finset.sum_nonneg fun p _ ↦ (hCc p).le
  have hCcs : ∀ p ∈ s, Cc p ≤ Cs := fun p hp ↦
    Finset.single_le_sum (fun q _ ↦ (hCc q).le) hp
  set Cin : ℝ := ((δ₀ / 2)⁻¹ + 1) ^ 3 * Ci with hCin
  have hδ2 : 0 < δ₀ / 2 := by positivity
  have hCin0 : 0 ≤ Cin := by positivity
  set Csup : ℝ := Cs + Cin with hCsup
  set Ctot : ℝ := Csup + 2 * Csup * ε ^ (-(α : ℝ)) with hCtotdef
  have hCsup0 : 0 < Csup := by
    rcases s.eq_empty_or_nonempty with hs0 | ⟨p, hp⟩
    · exact lt_of_lt_of_le (by positivity) (le_add_of_nonneg_left hCs0)
    · exact lt_of_lt_of_le (hCc p) ((hCcs p hp).trans (le_add_of_nonneg_right hCin0))
  have hCtot : Csup ≤ Ctot := le_add_of_nonneg_right (by positivity)
  refine ⟨Ctot, by positivity, ?_⟩
  intro a b β c γ u φ Du M₀ Mφ Mf H
  set Q := M₀ + Mφ + Mf with hQ
  have hQ0 : 0 ≤ Q := by have := H.hM₀; have := H.hMφ; have := H.hMf; positivity
  have hint' := hint H
  -- sup bounds
  have hsup : ∀ x ∈ Ω, ‖fderiv ℝ u x‖ ≤ Csup * Q ∧ ‖iteratedFDeriv ℝ 2 u x‖ ≤ Csup * Q := by
    intro x hx
    by_cases hxW : x ∈ W
    · obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hxW
      obtain ⟨h1, h2⟩ := ((hloc p) H).1 x ⟨hxp, hx⟩
      have hle : Cc p * Q ≤ Csup * Q :=
        mul_le_mul_of_nonneg_right ((hCcs p hp).trans (le_add_of_nonneg_right hCin0)) hQ0
      exact ⟨h1.trans hle, h2.trans hle⟩
    · have hδx := hKδ x ⟨subset_closure hx, hxW⟩
      have hδx' : δ₀ / 2 ≤ infDist x (frontier Ω) := by linarith
      obtain ⟨k1, k2, -⟩ := hint' x hx
      have hle : ((δ₀ / 2)⁻¹ + 1) ^ 3 * (Ci * Q) ≤ Csup * Q := by
        rw [← mul_assoc, ← hCin]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCs0) hQ0
      refine ⟨(le_of_rpow_mul_le hδ2 hδx' zero_le_one (by norm_num) (norm_nonneg _)
          (by rwa [Real.rpow_one])).trans hle,
        (le_of_rpow_mul_le hδ2 hδx' zero_le_two (by norm_num) (norm_nonneg _)
          (by rwa [Real.rpow_two])).trans hle⟩
  refine ⟨fun x hx ↦ ⟨(hsup x hx).1.trans (mul_le_mul_of_nonneg_right hCtot hQ0),
    (hsup x hx).2.trans (mul_le_mul_of_nonneg_right hCtot hQ0)⟩, ?_⟩
  -- the Hölder bound
  have hnear : ∀ x ∈ Ω, ∀ y ∈ Ω, dist x y < (ε.toNNReal : ℝ) →
      dist (iteratedFDeriv ℝ 2 u x) (iteratedFDeriv ℝ 2 u y) ≤
        ((Csup * Q).toNNReal : ℝ) * dist x y ^ (α : ℝ) := by
    intro x hx y hy hxy
    rw [Real.coe_toNNReal _ hε.le] at hxy
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm]
    obtain ⟨o, ho⟩ := hleb x (subset_closure hx)
    have hxo := ho (mem_ball_self hε)
    have hyo := ho (by rwa [mem_ball, dist_comm])
    cases o with
    | none =>
      have hmin : δ₀ / 2 ≤ min (infDist x (frontier Ω)) (infDist y (frontier Ω)) :=
        le_min (le_of_lt hxo) (le_of_lt hyo)
      have h := le_of_rpow_mul_le hδ2 hmin (by positivity)
        (by linarith [show (α : ℝ) < 1 from hα1]) (norm_nonneg _) ((hint' x hx).2.2 y hy)
      refine h.trans ?_
      calc ((δ₀ / 2)⁻¹ + 1) ^ 3 * (Ci * Q * dist x y ^ (α : ℝ))
          = Cin * Q * dist x y ^ (α : ℝ) := by rw [hCin]; ring
        _ ≤ Csup * Q * dist x y ^ (α : ℝ) := by
          gcongr
          exact le_add_of_nonneg_left hCs0
    | some p =>
      have h := ((hloc p.1) H).2.dist_le ⟨hxo, hx⟩ ⟨hyo, hy⟩
      rw [dist_eq_norm, Real.coe_toNNReal _ (by have := hCc p.1; positivity)] at h
      refine h.trans ?_
      gcongr
      exact (hCcs p.1 p.2).trans (le_add_of_nonneg_right hCin0)
  have hfar : ∀ x ∈ Ω, ∀ y ∈ Ω, dist (iteratedFDeriv ℝ 2 u x) (iteratedFDeriv ℝ 2 u y) ≤
      ((2 * (Csup * Q)).toNNReal : ℝ) := fun x hx y hy ↦ by
    rw [dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
    exact (norm_sub_le _ _).trans (by linarith [(hsup x hx).2, (hsup y hy).2])
  have hhol := HolderOnWith.of_dist_lt_of_dist_le (Real.toNNReal_pos.2 hε) hnear hfar
  refine hhol.mono_const ?_
  rw [← NNReal.coe_le_coe]
  push_cast
  rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity),
    Real.coe_toNNReal _ hε.le, Real.coe_toNNReal _ (by positivity)]
  rw [hCtotdef]
  nlinarith [Real.rpow_nonneg hε.le (-(α : ℝ))]

end ReactionDiffusionLib.ObliqueProblem.Thm630
