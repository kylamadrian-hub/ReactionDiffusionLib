/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.ODE.ExistUnique

/-!
# Linear ODE systems with continuous coefficients

For `A : ℝ → E →L[ℝ] E` and `b : ℝ → E` continuous, the equation `x' = A t x + b t` has, for
every initial datum, a unique solution defined on all of `ℝ`.

Mathlib provides local existence (Picard–Lindelöf on a ball) and uniqueness. Global existence
is assembled here:
1. with bounded coefficients, a local solution exists on `[s − h, s + h]` from any `(s, y)`, with a
   step `h` independent of `(s, y)`;
2. these are glued step by step to `[t₀ − (n+1)h, t₀ + (n+1)h]`;
3. general coefficients are clamped to a time window, which gives a solution on every window;
4. the windows agree by uniqueness and patch to a solution on `ℝ`.
-/

public section

namespace ReactionDiffusionLib.ODE

open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Any derivative is a derivative within a set whose closure avoids the point. -/
theorem hasDerivWithinAt_of_notMem_closure {f : ℝ → E} {f' : E} {s : Set ℝ} {x : ℝ}
    (h : x ∉ closure s) : HasDerivWithinAt f f' s x :=
  HasFDerivWithinAt.of_notMem_closure h

/-- Gluing two solutions on adjacent closed intervals. -/
theorem hasDerivWithinAt_glue {v : ℝ → E → E} {f₁ f₂ : ℝ → E} {a m b : ℝ}
    (hf₁ : ∀ t ∈ Icc a m, HasDerivWithinAt f₁ (v t (f₁ t)) (Icc a m) t)
    (hf₂ : ∀ t ∈ Icc m b, HasDerivWithinAt f₂ (v t (f₂ t)) (Icc m b) t)
    (hm : f₁ m = f₂ m) (ham : a ≤ m) (hmb : m ≤ b) :
    ∀ t ∈ Icc a b, HasDerivWithinAt (fun s => if s ≤ m then f₁ s else f₂ s)
      (v t (if t ≤ m then f₁ t else f₂ t)) (Icc a b) t := by
  intro t _
  set γ : ℝ → E := fun s => if s ≤ m then f₁ s else f₂ s with hγ
  have e₁ : ∀ s ∈ Icc a m, γ s = f₁ s := fun s hs => by simp [hγ, hs.2]
  have e₂ : ∀ s ∈ Icc m b, γ s = f₂ s := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with h | h
    · subst h; simp [hγ, hm]
    · simp [hγ, not_le.mpr h]
  rw [← Icc_union_Icc_eq_Icc ham hmb]
  refine HasDerivWithinAt.union ?_ ?_
  · by_cases ht : t ∈ Icc a m
    · change HasDerivWithinAt γ (v t (γ t)) _ t
      rw [e₁ t ht]
      exact (hf₁ t ht).congr e₁ (e₁ t ht)
    · exact hasDerivWithinAt_of_notMem_closure (by rw [closure_Icc a m]; exact ht)
  · by_cases ht : t ∈ Icc m b
    · change HasDerivWithinAt γ (v t (γ t)) _ t
      rw [e₂ t ht]
      exact (hf₂ t ht).congr e₂ (e₂ t ht)
    · exact hasDerivWithinAt_of_notMem_closure (by rw [closure_Icc m b]; exact ht)

variable [CompleteSpace E]

/-- Local step with bounded coefficients: from any `(s, y)` there is a solution on
`[s − h, s + h]`, `h = (2M + B + 1)⁻¹`. -/
theorem linear_local {A : ℝ → E →L[ℝ] E} {b : ℝ → E} {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hAc : Continuous A) (hbc : Continuous b) (hA : ∀ t, ‖A t‖ ≤ M) (hb : ∀ t, ‖b t‖ ≤ B)
    (s : ℝ) (y : E) :
    ∃ β : ℝ → E, β s = y ∧ ∀ t ∈ Icc (s - (2 * M + B + 1)⁻¹) (s + (2 * M + B + 1)⁻¹),
      HasDerivWithinAt β (A t (β t) + b t)
        (Icc (s - (2 * M + B + 1)⁻¹) (s + (2 * M + B + 1)⁻¹)) t := by
  set h := (2 * M + B + 1)⁻¹ with hh
  have hpos : 0 < 2 * M + B + 1 := by positivity
  have hh0 : 0 ≤ h := by positivity
  have hs : s ∈ Icc (s - h) (s + h) := ⟨by linarith, by linarith⟩
  set aR : ℝ := ‖y‖ + 1
  set LR : ℝ := M * (2 * ‖y‖ + 1) + B
  have haR : 0 ≤ aR := by positivity
  have hLR : 0 ≤ LR := by positivity
  have hPL : IsPicardLindelof (fun t x => A t x + b t) (tmin := s - h) (tmax := s + h)
      ⟨s, hs⟩ y ⟨aR, haR⟩ 0 ⟨LR, hLR⟩ ⟨M, hM⟩ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t _
      refine LipschitzOnWith.of_dist_le_mul fun x _ x' _ => ?_
      simp only [dist_eq_norm]
      calc ‖A t x + b t - (A t x' + b t)‖ = ‖A t (x - x')‖ := by
            rw [map_sub]; congr 1; abel
        _ ≤ ‖A t‖ * ‖x - x'‖ := (A t).le_opNorm _
        _ ≤ M * ‖x - x'‖ := by gcongr; exact hA t
    · intro x _
      exact ((hAc.clm_apply continuous_const).add hbc).continuousOn
    · intro t _ x hx
      have hx2 : ‖x - y‖ ≤ aR := by
        have := Metric.mem_closedBall.mp hx
        rwa [dist_eq_norm] at this
      have hx' : ‖x‖ ≤ ‖y‖ + aR := by
        calc ‖x‖ = ‖(x - y) + y‖ := by abel_nf
          _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
          _ ≤ ‖y‖ + aR := by linarith
      calc ‖A t x + b t‖ ≤ ‖A t x‖ + ‖b t‖ := norm_add_le _ _
        _ ≤ ‖A t‖ * ‖x‖ + B := add_le_add ((A t).le_opNorm x) (hb t)
        _ ≤ M * (‖y‖ + aR) + B := by gcongr; exact hA t
        _ = LR := by simp only [aR, LR]; ring
    · change LR * max (s + h - s) (s - (s - h)) ≤ aR - 0
      rw [sub_zero]
      have e : max (s + h - s) (s - (s - h)) = h := by
        rw [show s + h - s = h by ring, show s - (s - h) = h by ring, max_self]
      rw [e, hh, ← div_eq_mul_inv, div_le_iff₀ hpos]
      have : 0 ≤ ‖y‖ := norm_nonneg _
      simp only [aR, LR]
      nlinarith
  obtain ⟨β, hβ0, hβ⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨β, hβ0, hβ⟩

/-- With bounded coefficients, a solution exists on `[t₀ − (n+1)h, t₀ + (n+1)h]` for every `n`,
`h = (2M + B + 1)⁻¹`. -/
theorem linear_bounded_window {A : ℝ → E →L[ℝ] E} {b : ℝ → E} {M B : ℝ} (hM : 0 ≤ M)
    (hB : 0 ≤ B) (hAc : Continuous A) (hbc : Continuous b) (hA : ∀ t, ‖A t‖ ≤ M)
    (hb : ∀ t, ‖b t‖ ≤ B) (t₀ : ℝ) (x₀ : E) (n : ℕ) :
    ∃ α : ℝ → E, α t₀ = x₀ ∧
      ∀ t ∈ Icc (t₀ - (n + 1) * (2 * M + B + 1)⁻¹) (t₀ + (n + 1) * (2 * M + B + 1)⁻¹),
        HasDerivWithinAt α (A t (α t) + b t)
          (Icc (t₀ - (n + 1) * (2 * M + B + 1)⁻¹) (t₀ + (n + 1) * (2 * M + B + 1)⁻¹)) t := by
  set h := (2 * M + B + 1)⁻¹ with hh
  have hh0 : 0 < h := by positivity
  induction n with
  | zero =>
    obtain ⟨β, hβ0, hβ⟩ := linear_local hM hB hAc hbc hA hb t₀ x₀
    refine ⟨β, hβ0, ?_⟩
    simpa using hβ
  | succ n ih =>
    obtain ⟨α, hα0, hα⟩ := ih
    set L := t₀ - (n + 1) * h with hL
    set R := t₀ + (n + 1) * h with hR
    have hLR : L ≤ R := by
      have : 0 ≤ ((n : ℝ) + 1) * h := by positivity
      linarith
    -- extend to the right
    obtain ⟨βR, hβR0, hβR⟩ := linear_local hM hB hAc hbc hA hb R (α R)
    have hβR' : ∀ t ∈ Icc R (R + h), HasDerivWithinAt βR (A t (βR t) + b t) (Icc R (R + h)) t :=
      fun t ht => (hβR t ⟨by linarith [ht.1], ht.2⟩).mono (Icc_subset_Icc (by linarith) le_rfl)
    have hγ₁ := hasDerivWithinAt_glue (v := fun t x => A t x + b t) hα hβR' hβR0.symm hLR
      (by linarith)
    set γ₁ : ℝ → E := fun s => if s ≤ R then α s else βR s with hγ₁def
    -- extend to the left
    obtain ⟨βL, hβL0, hβL⟩ := linear_local hM hB hAc hbc hA hb L (γ₁ L)
    have hβL' : ∀ t ∈ Icc (L - h) L, HasDerivWithinAt βL (A t (βL t) + b t) (Icc (L - h) L) t :=
      fun t ht => (hβL t ⟨ht.1, by linarith [ht.2]⟩).mono (Icc_subset_Icc le_rfl (by linarith))
    have hγ := hasDerivWithinAt_glue (v := fun t x => A t x + b t) hβL' hγ₁ hβL0
      (by linarith) (by linarith)
    refine ⟨fun s => if s ≤ L then βL s else γ₁ s, ?_, ?_⟩
    · have h1 : ¬ t₀ ≤ L := by
        have : 0 < ((n : ℝ) + 1) * h := by positivity
        linarith
      have h2 : t₀ ≤ R := by
        have : 0 ≤ ((n : ℝ) + 1) * h := by positivity
        linarith
      simp only [h1, ite_false, hγ₁def, h2, ite_true, hα0]
    · have e1 : t₀ - ((n + 1 : ℕ) + 1) * h = L - h := by push_cast; ring
      have e2 : t₀ + ((n + 1 : ℕ) + 1) * h = R + h := by push_cast; ring
      rw [e1, e2]
      exact hγ

omit [CompleteSpace E] in
/-- A uniform bound for the coefficients on a compact interval. -/
theorem exists_coeff_bound {A : ℝ → E →L[ℝ] E} {b : ℝ → E} (hAc : Continuous A)
    (hbc : Continuous b) (p q : ℝ) :
    ∃ M B : ℝ, 0 ≤ M ∧ 0 ≤ B ∧ (∀ t ∈ Icc p q, ‖A t‖ ≤ M) ∧ ∀ t ∈ Icc p q, ‖b t‖ ≤ B := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hAc.continuousOn
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hbc.continuousOn
  exact ⟨max M 0, max B 0, le_max_right _ _, le_max_right _ _,
    fun t ht => (hM t ht).trans (le_max_left _ _), fun t ht => (hB t ht).trans (le_max_left _ _)⟩

/-- Existence on every window `(t₀ − T, t₀ + T)`, for continuous coefficients. -/
theorem linear_window {A : ℝ → E →L[ℝ] E} {b : ℝ → E} (hAc : Continuous A)
    (hbc : Continuous b) (t₀ : ℝ) (x₀ : E) {T : ℝ} (hT : 0 < T) :
    ∃ α : ℝ → E, α t₀ = x₀ ∧ ∀ t ∈ Ioo (t₀ - T) (t₀ + T), HasDerivAt α (A t (α t) + b t) t := by
  have hpq : t₀ - T ≤ t₀ + T := by linarith
  set c : ℝ → ℝ := fun t => (projIcc (t₀ - T) (t₀ + T) hpq t : ℝ) with hc
  have hcc : Continuous c := continuous_subtype_val.comp continuous_projIcc
  have hcW : ∀ t, c t ∈ Icc (t₀ - T) (t₀ + T) := fun t => (projIcc _ _ hpq t).2
  have hcid : ∀ t ∈ Icc (t₀ - T) (t₀ + T), c t = t := fun t ht => by
    simp only [hc, projIcc_of_mem hpq ht]
  obtain ⟨M, B, hM, hB, hAM, hbB⟩ := exists_coeff_bound hAc hbc (t₀ - T) (t₀ + T)
  set h := (2 * M + B + 1)⁻¹ with hh
  have hh0 : 0 < h := by positivity
  obtain ⟨n, hn⟩ := exists_nat_ge (T / h)
  have hnT : T ≤ (n + 1) * h := by
    rw [div_le_iff₀ hh0] at hn; nlinarith
  obtain ⟨α, hα0, hα⟩ := linear_bounded_window (A := fun t => A (c t)) (b := fun t => b (c t))
    hM hB (hAc.comp hcc) (hbc.comp hcc) (fun t => hAM _ (hcW t)) (fun t => hbB _ (hcW t)) t₀ x₀ n
  refine ⟨α, hα0, fun t ht => ?_⟩
  have htW : t ∈ Icc (t₀ - T) (t₀ + T) := Ioo_subset_Icc_self ht
  have hmem : Icc (t₀ - (n + 1) * h) (t₀ + (n + 1) * h) ∈ 𝓝 t :=
    Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
  have := (hα t ⟨by linarith [ht.1], by linarith [ht.2]⟩).hasDerivAt hmem
  simpa only [hcid t htW] using this

omit [CompleteSpace E] in
/-- Uniqueness on an open interval. -/
theorem linear_unique_Ioo {A : ℝ → E →L[ℝ] E} {b : ℝ → E} (hAc : Continuous A)
    (hbc : Continuous b) {p q t₀ : ℝ} (ht₀ : t₀ ∈ Ioo p q) {x y : ℝ → E}
    (hx : ∀ t ∈ Ioo p q, HasDerivAt x (A t (x t) + b t) t)
    (hy : ∀ t ∈ Ioo p q, HasDerivAt y (A t (y t) + b t) t) (h0 : x t₀ = y t₀) :
    EqOn x y (Ioo p q) := by
  obtain ⟨M, B, hM, -, hAM, -⟩ := exists_coeff_bound hAc hbc p q
  have hv : ∀ t ∈ Ioo p q, LipschitzOnWith ⟨M, hM⟩ (fun x => A t x + b t) (univ : Set E) := by
    intro t ht
    refine LipschitzOnWith.of_dist_le_mul fun x _ x' _ => ?_
    simp only [dist_eq_norm]
    calc ‖A t x + b t - (A t x' + b t)‖ = ‖A t (x - x')‖ := by
          rw [map_sub]; congr 1; abel
      _ ≤ ‖A t‖ * ‖x - x'‖ := (A t).le_opNorm _
      _ ≤ M * ‖x - x'‖ := by gcongr; exact hAM t (Ioo_subset_Icc_self ht)
  exact ODE_solution_unique_of_mem_Ioo (s := fun _ => univ) hv ht₀
    (fun t ht => ⟨hx t ht, mem_univ _⟩) (fun t ht => ⟨hy t ht, mem_univ _⟩) h0

omit [CompleteSpace E] in
/-- **Linear ODE, uniqueness on `ℝ`.** -/
theorem linear_unique {A : ℝ → E →L[ℝ] E} {b : ℝ → E} (hAc : Continuous A)
    (hbc : Continuous b) {t₀ : ℝ} {x y : ℝ → E}
    (hx : ∀ t, HasDerivAt x (A t (x t) + b t) t) (hy : ∀ t, HasDerivAt y (A t (y t) + b t) t)
    (h0 : x t₀ = y t₀) : x = y := by
  funext t
  have hR : 0 < |t - t₀| + 1 := by positivity
  refine linear_unique_Ioo hAc hbc (p := t₀ - (|t - t₀| + 1)) (q := t₀ + (|t - t₀| + 1))
    ⟨by linarith, by linarith⟩ (fun s _ => hx s) (fun s _ => hy s) h0 ?_
  constructor
  · linarith [neg_abs_le (t - t₀)]
  · linarith [le_abs_self (t - t₀)]

/-- **Linear ODE, global existence.** For continuous `A`, `b` and any `(t₀, x₀)` there is a
solution of `x' = A t x + b t` on all of `ℝ` with `x t₀ = x₀`. -/
theorem linear_exists {A : ℝ → E →L[ℝ] E} {b : ℝ → E} (hAc : Continuous A)
    (hbc : Continuous b) (t₀ : ℝ) (x₀ : E) :
    ∃ x : ℝ → E, x t₀ = x₀ ∧ ∀ t, HasDerivAt x (A t (x t) + b t) t := by
  have hw : ∀ N : ℕ, ∃ α : ℝ → E, α t₀ = x₀ ∧
      ∀ t ∈ Ioo (t₀ - (N + 1)) (t₀ + (N + 1)), HasDerivAt α (A t (α t) + b t) t :=
    fun N => linear_window hAc hbc t₀ x₀ (by positivity)
  choose α hα0 hα using hw
  -- consistency of the windows
  have hcons : ∀ N N' : ℕ, N ≤ N' → EqOn (α N) (α N') (Ioo (t₀ - (N + 1)) (t₀ + (N + 1))) := by
    intro N N' hNN'
    have hle : (N : ℝ) + 1 ≤ N' + 1 := by exact_mod_cast Nat.succ_le_succ hNN'
    refine linear_unique_Ioo hAc hbc ⟨by linarith, by linarith⟩ (hα N)
      (fun t ht => hα N' t ⟨by linarith [ht.1], by linarith [ht.2]⟩) ((hα0 N).trans (hα0 N').symm)
  set Nf : ℝ → ℕ := fun t => ⌈|t - t₀|⌉₊ with hNf
  have hin : ∀ t, t ∈ Ioo (t₀ - ((Nf t : ℝ) + 1)) (t₀ + ((Nf t : ℝ) + 1)) := by
    intro t
    have h1 : |t - t₀| ≤ (Nf t : ℝ) := Nat.le_ceil _
    constructor
    · linarith [neg_abs_le (t - t₀)]
    · linarith [le_abs_self (t - t₀)]
  refine ⟨fun t => α (Nf t) t, ?_, fun t => ?_⟩
  · simp only [hNf, sub_self, abs_zero, Nat.ceil_zero]
    exact hα0 0
  · set N' := Nf t + 1
    -- near `t`, the patched solution coincides with `α N'`
    have hev : (fun s => α (Nf s) s) =ᶠ[𝓝 t] α N' := by
      have hball : Ioo (t - 1) (t + 1) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
      filter_upwards [hball] with s hs
      have hNs : Nf s ≤ N' := by
        have h1 : |s - t₀| ≤ |t - t₀| + 1 := by
          calc |s - t₀| = |(s - t) + (t - t₀)| := by ring_nf
            _ ≤ |s - t| + |t - t₀| := abs_add_le _ _
            _ ≤ 1 + |t - t₀| := by
                have : |s - t| < 1 := abs_sub_lt_iff.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩
                linarith
            _ = |t - t₀| + 1 := by ring
        have h2 : ⌈|s - t₀|⌉₊ ≤ ⌈|t - t₀| + 1⌉₊ := Nat.ceil_mono h1
        rw [Nat.ceil_add_one (abs_nonneg _)] at h2
        exact h2
      exact hcons (Nf s) N' hNs (hin s)
    have htin : t ∈ Ioo (t₀ - ((N' : ℝ) + 1)) (t₀ + ((N' : ℝ) + 1)) := by
      have := hin t
      have hle : (Nf t : ℝ) + 1 ≤ (N' : ℝ) + 1 := by simp [N']
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    have hd := hα N' t htin
    have hval : α (Nf t) t = α N' t := hev.eq_of_nhds
    rw [show (fun s => α (Nf s) s) t = α N' t from hval]
    exact hd.congr_of_eventuallyEq hev

end ReactionDiffusionLib.ODE

end
