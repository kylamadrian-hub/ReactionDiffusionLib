/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Monotone.Defs

/-!
# A right-continuous function with left limits whose downward jumps are excluded is monotone

Calvez–Lam (arXiv:1809.05317v1), Section 4, Step #3 (p. 14): "Suppose to the contrary that
`I(t₂) < I(t₁)` for some `t₁ < t₂`. Since `I` is right-continuous [...]".

`monotoneOn_of_forall_eq_of_le`: let `J` be right-continuous on `(0, T)` with left limits
`Il`. If, whenever `J ≤ Il(t)` on an interval `(t, t′)`, in fact `J = Il(t)` on `(t, t′)`, then
`J` is non-decreasing on `(0, T)`.
-/

public section

namespace CalvezLam.Internal

open Set

/-- A right-continuous function with left limits that cannot stay below its left limit without
being constant is non-decreasing. -/
theorem monotoneOn_of_forall_eq_of_le {J Il : ℝ → ℝ} {T : ℝ}
    (hR2 : ∀ t ∈ Ioo 0 T, ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Ioo t (t + δ), s < T → |J s - J t| ≤ ε)
    (hR1 : ∀ t ∈ Ioo 0 T, ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Ioo (t - δ) t, 0 < s → |J s - Il t| ≤ ε)
    (hP : ∀ t ∈ Ioo 0 T, ∀ t' ∈ Ioo t T, (∀ s ∈ Ioo t t', J s ≤ Il t) →
      ∀ s ∈ Ioo t t', J s = Il t) :
    MonotoneOn J (Ioo 0 T) := by
  intro a ha b hb hab
  by_contra hlt
  rw [not_le] at hlt
  have hab' : a < b := lt_of_le_of_ne hab fun h ↦ by rw [h] at hlt; exact lt_irrefl _ hlt
  set c : ℝ := (J a + J b) / 2 with hc
  have hca : c < J a := by rw [hc]; linarith
  have hcb : J b < c := by rw [hc]; linarith
  set S : Set ℝ := {s | s ∈ Icc a b ∧ c < J s} with hS
  have haS : a ∈ S := ⟨⟨le_rfl, hab⟩, hca⟩
  have hSb : BddAbove S := ⟨b, fun s hs ↦ hs.1.2⟩
  set r : ℝ := sSup S with hr
  have har : a ≤ r := le_csSup hSb haS
  have hrb : r ≤ b := csSup_le ⟨a, haS⟩ fun s hs ↦ hs.1.2
  have hrT : r ∈ Ioo 0 T := ⟨ha.1.trans_le har, hrb.trans_lt hb.2⟩
  -- `r` is not in `S`
  have hrS : J r ≤ c := by
    by_contra hcon
    rw [not_le] at hcon
    have hrb' : r < b := lt_of_le_of_ne hrb fun h ↦ by
      rw [h] at hcon
      exact lt_irrefl _ (hcon.trans hcb)
    obtain ⟨δ, hδ, hδJ⟩ := hR2 r hrT ((J r - c) / 2) (by linarith)
    set s : ℝ := r + min δ (b - r) / 2 with hs
    have hmin : 0 < min δ (b - r) := lt_min hδ (sub_pos.mpr hrb')
    have hsr : r < s := by rw [hs]; linarith
    have hsδ : s < r + δ := by rw [hs]; linarith [min_le_left δ (b - r)]
    have hsb : s ≤ b := by rw [hs]; linarith [min_le_right δ (b - r)]
    have h1 := hδJ s ⟨hsr, hsδ⟩ (hsb.trans_lt hb.2)
    have hsS : s ∈ S := ⟨⟨har.trans hsr.le, hsb⟩, by linarith [(abs_le.mp h1).1]⟩
    linarith [le_csSup hSb hsS]
  have har' : a < r := lt_of_le_of_ne har fun h ↦ by
    rw [← h] at hrS
    exact lt_irrefl _ (hca.trans_le hrS)
  -- the left limit at `r` is at least `c`
  have hIlr : c ≤ Il r := by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hδJ⟩ := hR1 r hrT ε hε
    obtain ⟨s, hsS, hs⟩ := exists_lt_of_lt_csSup ⟨a, haS⟩ (show r - δ < sSup S by linarith)
    have hsr : s < r := lt_of_le_of_ne (le_csSup hSb hsS) fun h ↦ by
      rw [h] at hsS
      exact lt_irrefl _ (hsS.2.trans_le hrS)
    have h1 := hδJ s ⟨hs, hsr⟩ (ha.1.trans_le hsS.1.1)
    linarith [(abs_le.mp h1).2, hsS.2]
  have hafter : ∀ s ∈ Ioc r b, J s ≤ c := fun s hs ↦ by
    by_contra hcon
    rw [not_le] at hcon
    linarith [le_csSup hSb (show s ∈ S from ⟨⟨har.trans hs.1.le, hs.2⟩, hcon⟩), hs.1]
  -- the left limit at `b` is at least `c`
  have hIlb : c ≤ Il b := by
    rcases hrb.eq_or_lt with h | hrb'
    · rwa [h] at hIlr
    have hconst := hP r hrT b ⟨hrb', hb.2⟩ fun s hs ↦ (hafter s ⟨hs.1, hs.2.le⟩).trans hIlr
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hδJ⟩ := hR1 b hb ε hε
    set s : ℝ := (max r (b - δ) + b) / 2 with hs
    have hm : max r (b - δ) < b := max_lt hrb' (by linarith)
    have hs1 : max r (b - δ) < s := by rw [hs]; linarith
    have hs2 : s < b := by rw [hs]; linarith
    have hsr : r < s := (le_max_left _ _).trans_lt hs1
    have h1 := hδJ s ⟨(le_max_right _ _).trans_lt hs1, hs2⟩ (hrT.1.trans hsr)
    rw [hconst s ⟨hsr, hs2⟩] at h1
    linarith [(abs_le.mp h1).2]
  -- contradiction just after `b`
  obtain ⟨δ, hδ, hδJ⟩ := hR2 b hb ((c - J b) / 2) (by linarith)
  set t' : ℝ := min (b + δ) ((b + T) / 2) with ht'
  have ht'b : b < t' := lt_min (by linarith) (by linarith [hb.2])
  have ht'T : t' < T := (min_le_right _ _).trans_lt (by linarith [hb.2])
  have hlow : ∀ s ∈ Ioo b t', J s < c := fun s hs ↦ by
    have h1 := hδJ s ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩ (hs.2.trans ht'T)
    linarith [(abs_le.mp h1).2]
  have hconst := hP b hb t' ⟨ht'b, ht'T⟩ fun s hs ↦ ((hlow s hs).le).trans hIlb
  have hmid : (b + t') / 2 ∈ Ioo b t' := ⟨by linarith, by linarith⟩
  linarith [hlow _ hmid, hconst _ hmid]

end CalvezLam.Internal
