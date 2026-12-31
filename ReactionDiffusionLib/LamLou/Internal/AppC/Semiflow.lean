/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.AppC.Alternative
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Lam–Lou, Theorem C.2.1 and Corollaries C.2.2, C.2.3 (proofs)

For a continuous semiflow `Φ` on `C` satisfying (S1')–(S3') and (S4') or (S5'), the time-one map
`S = Φ₁` satisfies (S1)–(S3) and (S4) or (S5), so Theorem C.1.3 and Corollaries C.1.4, C.1.5
apply to `S`. A fixed point of `Φ₁` in `C ∩ Int K` is an equilibrium: `Φ_t(x*)` is again a
fixed point of `Φ₁` in `C ∩ Int K`, hence equal to `x*` (the fixed points of `Φ₁` in `C ∩ Int K`
are ordered by (S1), (S3)). Convergence along integer times gives convergence as `t → ∞` by
joint continuity of `(t, x) ↦ Φ_t(x)` on `[0, 1] × C`.

## Main results

* `ReactionDiffusionLib.LamLou.AppC.tendsto_atTop_of_tendsto_nat`
* `ReactionDiffusionLib.LamLou.AppC.equilibrium_of_fixed_one`
* `ReactionDiffusionLib.LamLou.AppC.thm_C_2_1`
* `ReactionDiffusionLib.LamLou.AppC.cor_C_2_2`
* `ReactionDiffusionLib.LamLou.AppC.cor_C_2_3`

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Appendix C, Section C.2.
-/

public section

namespace ReactionDiffusionLib.LamLou.AppC

open Set Filter Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {K C : Set X} {Φ : ℝ → X → X}

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
/-- `Φ₁ⁿ = Φₙ` on `C`. -/
theorem iterate_one_eq (hΦ0 : ∀ x ∈ C, Φ 0 x = x)
    (hΦadd : ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → ∀ x ∈ C, Φ t (Φ s x) = Φ (t + s) x) :
    ∀ n : ℕ, ∀ x ∈ C, (Φ 1)^[n] x = Φ n x := by
  intro n
  induction n with
  | zero => intro x hx; simp [hΦ0 x hx]
  | succ n ih =>
    intro x hx
    rw [Function.iterate_succ_apply', ih x hx, hΦadd 1 n zero_le_one (Nat.cast_nonneg n) x hx]
    congr 1
    push_cast
    ring

omit [NormedSpace ℝ X] in
theorem continuousOn_one (hΦcont : ContinuousOn (fun p : ℝ × X => Φ p.1 p.2) (Ici 0 ×ˢ C)) :
    ContinuousOn (Φ 1) C :=
  hΦcont.comp (continuousOn_const.prodMk continuousOn_id)
    fun _ hx => ⟨mem_Ici.mpr zero_le_one, hx⟩

omit [NormedSpace ℝ X] in
theorem isCompact_orbit_one (hΦ0 : ∀ x ∈ C, Φ 0 x = x)
    (hΦadd : ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → ∀ x ∈ C, Φ t (Φ s x) = Φ (t + s) x)
    (hS2 : ∀ x ∈ C, IsCompact (closure ((fun t : ℝ => Φ t x) '' Ioi 0))) :
    ∀ x ∈ C, IsCompact (closure (range fun n : ℕ => (Φ 1)^[n + 1] x)) := by
  intro x hx
  refine (hS2 x hx).of_isClosed_subset isClosed_closure (closure_mono ?_)
  rintro _ ⟨n, rfl⟩
  refine ⟨((n + 1 : ℕ) : ℝ), ?_, (iterate_one_eq hΦ0 hΦadd (n + 1) x hx).symm⟩
  exact mem_Ioi.mpr (by positivity)

omit [NormedSpace ℝ X] in
/-- Convergence along integer times to a point `e` fixed by `Φ_s`, `s ∈ [0, 1]`, gives
convergence as `t → ∞`. -/
theorem tendsto_atTop_of_tendsto_nat
    (hΦC : ∀ t : ℝ, 0 ≤ t → MapsTo (Φ t) C C)
    (hΦcont : ContinuousOn (fun p : ℝ × X => Φ p.1 p.2) (Ici 0 ×ˢ C))
    (hΦadd : ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → ∀ x ∈ C, Φ t (Φ s x) = Φ (t + s) x)
    {x e : X} (hx : x ∈ C) (he : e ∈ C) (heq : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → Φ s e = e)
    (hn : Tendsto (fun n : ℕ => Φ n x) atTop (𝓝 e)) :
    Tendsto (fun t : ℝ => Φ t x) atTop (𝓝 e) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  set m : ℕ → ℕ := fun k => ⌊ns k⌋₊
  set s : ℕ → ℝ := fun k => ns k - m k
  have hpos : ∀ᶠ k in atTop, 0 ≤ ns k := hns.eventually (eventually_ge_atTop 0)
  have hsI : ∀ k, 0 ≤ ns k → s k ∈ Icc (0 : ℝ) 1 := fun k hk =>
    ⟨sub_nonneg.mpr (Nat.floor_le hk), by
      have := Nat.lt_floor_add_one (ns k)
      simp only [s, m]; linarith⟩
  obtain ⟨σ, hσ, φ, hφ, hsφ⟩ :=
    isCompact_Icc.tendsto_subseq' (hpos.mono fun k hk => hsI k hk).frequently
  have hm : Tendsto (fun k => m (φ k)) atTop atTop :=
    (tendsto_nat_floor_atTop.comp hns).comp hφ.tendsto_atTop
  have hxm : Tendsto (fun k => Φ (m (φ k)) x) atTop (𝓝 e) := hn.comp hm
  have hposφ : ∀ᶠ k in atTop, 0 ≤ ns (φ k) := hφ.tendsto_atTop.eventually hpos
  have hpair : Tendsto (fun k => (s (φ k), Φ (m (φ k)) x)) atTop (𝓝[Ici 0 ×ˢ C] (σ, e)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hsφ.prodMk_nhds hxm, ?_⟩
    filter_upwards [hposφ] with k hk
    exact ⟨(hsI _ hk).1, hΦC _ (Nat.cast_nonneg _) hx⟩
  have hlim := ((hΦcont (σ, e) ⟨hσ.1, he⟩).tendsto.comp hpair)
  simp only [Function.comp_def, heq σ hσ.1 hσ.2] at hlim
  refine ⟨φ, hlim.congr' ?_⟩
  filter_upwards [hposφ] with k hk
  rw [hΦadd _ _ (hsI _ hk).1 (Nat.cast_nonneg _) x hx]
  simp only [s, sub_add_cancel]

/-- A fixed point of `Φ₁` in `C ∩ Int K` is an equilibrium. -/
theorem equilibrium_of_fixed_one (hK : IsCone K) (hC : IsCone C) (hCK : C ⊆ K)
    (hΦC : ∀ t : ℝ, 0 ≤ t → MapsTo (Φ t) C C) (hΦ0 : ∀ x ∈ C, Φ 0 x = x)
    (hΦadd : ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → ∀ x ∈ C, Φ t (Φ s x) = Φ (t + s) x)
    (hS1 : ∀ t : ℝ, 0 < t → Φ t 0 = 0 ∧
      ∀ x₁ ∈ C, ∀ x₂ ∈ C, x₂ - x₁ ∈ K \ {0} → Φ t x₂ - Φ t x₁ ∈ interior K)
    (hS3 : ∀ x ∈ C ∩ interior K, ∀ lam : ℝ, 0 < lam → lam < 1 → ∀ t : ℝ, 0 < t →
      Φ t (lam • x) - lam • Φ t x ∈ K \ {0})
    {xs : X} (hxs : xs ∈ C ∩ interior K) (hfix : Φ 1 xs = xs) :
    ∀ t : ℝ, 0 ≤ t → Φ t xs = xs := by
  have hS3' : ∀ x ∈ C ∩ interior K, ∀ lam : ℝ, 0 < lam → lam < 1 →
      Φ 1 (lam • x) - lam • Φ 1 x ∈ K \ {0} :=
    fun x hx lam h0 h1 => hS3 x hx lam h0 h1 1 one_pos
  intro t ht
  rcases ht.eq_or_lt with h | h
  · rw [← h]; exact hΦ0 xs hxs.1
  have hxs0 : xs ≠ 0 := fun h0 =>
    zero_notMem_inter_interior (hS1 1 one_pos).1 hS3' (h0 ▸ hxs)
  have hyC : Φ t xs ∈ C := hΦC t h.le hxs.1
  have hyK : Φ t xs ∈ interior K := by
    have := (hS1 t h).2 0 (zero_mem hC) xs hxs.1 ⟨by simpa using hCK hxs.1, by simpa using hxs0⟩
    simpa [(hS1 t h).1] using this
  have hyfix : Φ 1 (Φ t xs) = Φ t xs := by
    rw [hΦadd 1 t zero_le_one h.le xs hxs.1, add_comm, ← hΦadd t 1 h.le zero_le_one xs hxs.1,
      hfix]
  exact eq_of_sub_mem_of_sub_mem hK
    (fixed_sub_mem_of_fixed hK hC (hS1 1 one_pos).2 hS3' ⟨hyC, hyK⟩ hxs hyfix hfix)
    (fixed_sub_mem_of_fixed hK hC (hS1 1 one_pos).2 hS3' hxs ⟨hyC, hyK⟩ hfix hyfix)

/-- Transfer of convergence to `0` from `Φ₁` to `Φ`. -/
theorem tendsto_zero_of_iterate (hC : IsCone C)
    (hΦC : ∀ t : ℝ, 0 ≤ t → MapsTo (Φ t) C C)
    (hΦcont : ContinuousOn (fun p : ℝ × X => Φ p.1 p.2) (Ici 0 ×ˢ C))
    (hΦ0 : ∀ x ∈ C, Φ 0 x = x)
    (hΦadd : ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → ∀ x ∈ C, Φ t (Φ s x) = Φ (t + s) x)
    (hS10 : ∀ t : ℝ, 0 < t → Φ t 0 = 0) {x : X} (hx : x ∈ C)
    (h : Tendsto (fun n : ℕ => (Φ 1)^[n] x) atTop (𝓝 0)) :
    Tendsto (fun t : ℝ => Φ t x) atTop (𝓝 0) := by
  refine tendsto_atTop_of_tendsto_nat hΦC hΦcont hΦadd hx (zero_mem hC) (fun s hs _ => ?_)
    (h.congr fun n => iterate_one_eq hΦ0 hΦadd n x hx)
  rcases hs.eq_or_lt with h0 | h0
  · rw [← h0]; exact hΦ0 0 (zero_mem hC)
  · exact hS10 s h0

/-- Transfer of the fixed-point conclusion from `Φ₁` to `Φ`. -/
theorem exists_equilibrium_of_fixed (hK : IsCone K) (hC : IsCone C) (hCK : C ⊆ K)
    (hΦC : ∀ t : ℝ, 0 ≤ t → MapsTo (Φ t) C C)
    (hΦcont : ContinuousOn (fun p : ℝ × X => Φ p.1 p.2) (Ici 0 ×ˢ C))
    (hΦ0 : ∀ x ∈ C, Φ 0 x = x)
    (hΦadd : ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → ∀ x ∈ C, Φ t (Φ s x) = Φ (t + s) x)
    (hS1 : ∀ t : ℝ, 0 < t → Φ t 0 = 0 ∧
      ∀ x₁ ∈ C, ∀ x₂ ∈ C, x₂ - x₁ ∈ K \ {0} → Φ t x₂ - Φ t x₁ ∈ interior K)
    (hS3 : ∀ x ∈ C ∩ interior K, ∀ lam : ℝ, 0 < lam → lam < 1 → ∀ t : ℝ, 0 < t →
      Φ t (lam • x) - lam • Φ t x ∈ K \ {0})
    (h : ∃ xs ∈ C ∩ interior K, Φ 1 xs = xs ∧ (∀ y ∈ C ∩ interior K, Φ 1 y = y → y = xs) ∧
        ∀ x ∈ C \ {0}, Tendsto (fun n : ℕ => (Φ 1)^[n] x) atTop (𝓝 xs)) :
    ∃ xs ∈ C ∩ interior K, (∀ t : ℝ, 0 ≤ t → Φ t xs = xs) ∧
      (∀ y ∈ C ∩ interior K, (∀ t : ℝ, 0 ≤ t → Φ t y = y) → y = xs) ∧
      ∀ x ∈ C \ {0}, Tendsto (fun t : ℝ => Φ t x) atTop (𝓝 xs) := by
  obtain ⟨xs, hxs, hfix, huniq, hconv⟩ := h
  have heq := equilibrium_of_fixed_one hK hC hCK hΦC hΦ0 hΦadd hS1 hS3 hxs hfix
  refine ⟨xs, hxs, heq, fun y hy hyeq => huniq y hy (hyeq 1 zero_le_one), fun x hx => ?_⟩
  exact tendsto_atTop_of_tendsto_nat hΦC hΦcont hΦadd hx.1 hxs.1
    (fun s hs _ => heq s hs) ((hconv x hx).congr fun n => iterate_one_eq hΦ0 hΦadd n x hx.1)

/-- **Lam–Lou, Theorem C.2.1** (statement of `lamlou_thm_C_2_1`). -/
theorem thm_C_2_1 [CompleteSpace X]
    {K C : Set X} (hK : IsSolidCone K) (hC : IsCone C) (hCK : C ⊆ K)
    {Φ : ℝ → X → X} (hΦC : ∀ t : ℝ, 0 ≤ t → MapsTo (Φ t) C C)
    (hΦcont : ContinuousOn (fun p : ℝ × X => Φ p.1 p.2) (Ici 0 ×ˢ C))
    (hΦ0 : ∀ x ∈ C, Φ 0 x = x)
    (hΦadd : ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → ∀ x ∈ C, Φ t (Φ s x) = Φ (t + s) x)
    (hS1 : ∀ t : ℝ, 0 < t → Φ t 0 = 0 ∧
      ∀ x₁ ∈ C, ∀ x₂ ∈ C, x₂ - x₁ ∈ K \ {0} → Φ t x₂ - Φ t x₁ ∈ interior K)
    (hS2 : ∀ x ∈ C, IsCompact (closure ((fun t : ℝ => Φ t x) '' Ioi 0)))
    (hS3 : ∀ x ∈ C ∩ interior K, ∀ lam : ℝ, 0 < lam → lam < 1 → ∀ t : ℝ, 0 < t →
      Φ t (lam • x) - lam • Φ t x ∈ K \ {0})
    {f : ℝ → X → X} (hfC : ∀ t : ℝ, 0 < t → MapsTo (f t) C C)
    (hfc : ∀ t : ℝ, 0 < t → IsCompactMapOn C (f t))
    (hfcont : ∀ t : ℝ, 0 < t → ContinuousOn (f t) C)
    (hS4 : ∀ t : ℝ, 0 < t → ∀ x ∈ C,
      Tendsto (fun lam : ℝ => lam⁻¹ • Φ t (lam • x)) (𝓝[>] 0) (𝓝 (f t x))) :
    (C ≠ {0} → 0 < bonsallConeSpectralRadius C (f 1)) ∧
    (bonsallConeSpectralRadius C (f 1) ≤ 1 →
      ∀ x ∈ C, Tendsto (fun t : ℝ => Φ t x) atTop (𝓝 0)) ∧
    (1 < bonsallConeSpectralRadius C (f 1) →
      ∃ xs ∈ C ∩ interior K, (∀ t : ℝ, 0 ≤ t → Φ t xs = xs) ∧
        (∀ y ∈ C ∩ interior K, (∀ t : ℝ, 0 ≤ t → Φ t y = y) → y = xs) ∧
        ∀ x ∈ C \ {0}, Tendsto (fun t : ℝ => Φ t x) atTop (𝓝 xs)) := by
  have h13 := thm_C_1_3 hK hC hCK (hΦC 1 zero_le_one) (continuousOn_one hΦcont) (hS1 1 one_pos)
    (isCompact_orbit_one hΦ0 hΦadd hS2) (fun x hx lam h0 h1 => hS3 x hx lam h0 h1 1 one_pos)
    (hfC 1 one_pos) (hfc 1 one_pos) (hfcont 1 one_pos) (hS4 1 one_pos)
  refine ⟨h13.1, fun hr x hx => ?_, fun hr => ?_⟩
  · exact tendsto_zero_of_iterate hC hΦC hΦcont hΦ0 hΦadd (fun t ht => (hS1 t ht).1) hx
      (h13.2.1 hr x hx)
  · exact exists_equilibrium_of_fixed hK.1 hC hCK hΦC hΦcont hΦ0 hΦadd hS1 hS3 (h13.2.2 hr)

/-- **Lam–Lou, Corollary C.2.2** (statement of `lamlou_cor_C_2_2`). -/
theorem cor_C_2_2 [CompleteSpace X]
    {K C : Set X} (hK : IsSolidCone K) (hC : IsCone C) (hCK : C ⊆ K)
    {Φ : ℝ → X → X} (hΦC : ∀ t : ℝ, 0 ≤ t → MapsTo (Φ t) C C)
    (hΦcont : ContinuousOn (fun p : ℝ × X => Φ p.1 p.2) (Ici 0 ×ˢ C))
    (hΦ0 : ∀ x ∈ C, Φ 0 x = x)
    (hΦadd : ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → ∀ x ∈ C, Φ t (Φ s x) = Φ (t + s) x)
    (hS1 : ∀ t : ℝ, 0 < t → Φ t 0 = 0 ∧
      ∀ x₁ ∈ C, ∀ x₂ ∈ C, x₂ - x₁ ∈ K \ {0} → Φ t x₂ - Φ t x₁ ∈ interior K)
    (hS2 : ∀ x ∈ C, IsCompact (closure ((fun t : ℝ => Φ t x) '' Ioi 0)))
    (hS3 : ∀ x ∈ C ∩ interior K, ∀ lam : ℝ, 0 < lam → lam < 1 → ∀ t : ℝ, 0 < t →
      Φ t (lam • x) - lam • Φ t x ∈ K \ {0})
    (hS5 : ∀ t : ℝ, 0 < t →
      IsCompactMapOn C (Φ t) ∧ ∃ L : X →L[ℝ] X, HasFDerivWithinAt (Φ t) L C 0)
    {L : X →L[ℝ] X} (hL : HasFDerivWithinAt (Φ 1) L C 0) :
    (gelfandRadius L ≤ 1 → ∀ x ∈ C, Tendsto (fun t : ℝ => Φ t x) atTop (𝓝 0)) ∧
    (IsTotalCone C → IsCompactOperator L → 1 < gelfandRadius L →
      ∃ xs ∈ C ∩ interior K, (∀ t : ℝ, 0 ≤ t → Φ t xs = xs) ∧
        (∀ y ∈ C ∩ interior K, (∀ t : ℝ, 0 ≤ t → Φ t y = y) → y = xs) ∧
        ∀ x ∈ C \ {0}, Tendsto (fun t : ℝ => Φ t x) atTop (𝓝 xs)) := by
  have h14 := cor_C_1_4 hK hC hCK (hΦC 1 zero_le_one) (continuousOn_one hΦcont) (hS1 1 one_pos)
    (isCompact_orbit_one hΦ0 hΦadd hS2) (fun x hx lam h0 h1 => hS3 x hx lam h0 h1 1 one_pos)
    (hS5 1 one_pos).1 hL
  refine ⟨fun hg x hx => ?_, fun htot hcomp hg => ?_⟩
  · exact tendsto_zero_of_iterate hC hΦC hΦcont hΦ0 hΦadd (fun t ht => (hS1 t ht).1) hx
      (h14.1 hg x hx)
  · exact exists_equilibrium_of_fixed hK.1 hC hCK hΦC hΦcont hΦ0 hΦadd hS1 hS3
      (h14.2 htot hcomp hg)

/-- **Lam–Lou, Corollary C.2.3** (statement of `lamlou_cor_C_2_3`). -/
theorem cor_C_2_3 [CompleteSpace X]
    {K C : Set X} (hK : IsSolidCone K) (hC : IsCone C) (hCK : C ⊆ K)
    {Φ : ℝ → X → X} (hΦC : ∀ t : ℝ, 0 ≤ t → MapsTo (Φ t) C C)
    (hΦcont : ContinuousOn (fun p : ℝ × X => Φ p.1 p.2) (Ici 0 ×ˢ C))
    (hΦ0 : ∀ x ∈ C, Φ 0 x = x)
    (hΦadd : ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → ∀ x ∈ C, Φ t (Φ s x) = Φ (t + s) x)
    (hS1 : ∀ t : ℝ, 0 < t → Φ t 0 = 0 ∧
      ∀ x₁ ∈ C, ∀ x₂ ∈ C, x₂ - x₁ ∈ K \ {0} → Φ t x₂ - Φ t x₁ ∈ interior K)
    (hS2 : ∀ x ∈ C, IsCompact (closure ((fun t : ℝ => Φ t x) '' Ioi 0)))
    (hS3 : ∀ x ∈ C ∩ interior K, ∀ lam : ℝ, 0 < lam → lam < 1 → ∀ t : ℝ, 0 < t →
      Φ t (lam • x) - lam • Φ t x ∈ K \ {0})
    (hS45 : (∀ t : ℝ, 0 < t → ∃ g : X → X, MapsTo g C C ∧ IsCompactMapOn C g ∧
        ContinuousOn g C ∧
        ∀ x ∈ C, Tendsto (fun lam : ℝ => lam⁻¹ • Φ t (lam • x)) (𝓝[>] 0) (𝓝 (g x))) ∨
      (∀ t : ℝ, 0 < t →
        IsCompactMapOn C (Φ t) ∧ ∃ L : X →L[ℝ] X, HasFDerivWithinAt (Φ t) L C 0)) :
    Xor (¬ ∃ x ∈ C ∩ interior K, ∀ t : ℝ, 0 ≤ t → Φ t x = x)
      (∃ x₀ ∈ C \ {0}, ∀ t : ℝ, 0 < t → Φ t x₀ - x₀ ∈ K) ∧
    ((¬ ∃ x ∈ C ∩ interior K, ∀ t : ℝ, 0 ≤ t → Φ t x = x) →
      ∀ x ∈ C \ {0}, Tendsto (fun t : ℝ => Φ t x) atTop (𝓝 0)) ∧
    ((∃ x₀ ∈ C \ {0}, ∀ t : ℝ, 0 < t → Φ t x₀ - x₀ ∈ K) →
      ∃ xs ∈ C ∩ interior K, (∀ t : ℝ, 0 ≤ t → Φ t xs = xs) ∧
        (∀ y ∈ C ∩ interior K, (∀ t : ℝ, 0 ≤ t → Φ t y = y) → y = xs) ∧
        ∀ x ∈ C \ {0}, Tendsto (fun t : ℝ => Φ t x) atTop (𝓝 xs)) := by
  have hS3' : ∀ x ∈ C ∩ interior K, ∀ lam : ℝ, 0 < lam → lam < 1 →
      Φ 1 (lam • x) - lam • Φ 1 x ∈ K \ {0} :=
    fun x hx lam h0 h1 => hS3 x hx lam h0 h1 1 one_pos
  obtain ⟨hxor, hA, hB⟩ := cor_C_1_5 hK hC hCK (hΦC 1 zero_le_one) (continuousOn_one hΦcont)
    (hS1 1 one_pos) (isCompact_orbit_one hΦ0 hΦadd hS2) hS3'
    (hS45.imp (fun h => h 1 one_pos) (fun h => h 1 one_pos))
  have h0 := zero_notMem_inter_interior (hS1 1 one_pos).1 hS3'
  have hAA : (¬ ∃ x ∈ C ∩ interior K, ∀ t : ℝ, 0 ≤ t → Φ t x = x) ↔
      (¬ ∃ x ∈ C ∩ interior K, Φ 1 x = x) := by
    constructor
    · rintro hA' ⟨x, hx, hSx⟩
      exact hA' ⟨x, hx, equilibrium_of_fixed_one hK.1 hC hCK hΦC hΦ0 hΦadd hS1 hS3 hx hSx⟩
    · rintro hA' ⟨x, hx, heq⟩
      exact hA' ⟨x, hx, heq 1 zero_le_one⟩
  have hBB : (∃ x₀ ∈ C \ {0}, ∀ t : ℝ, 0 < t → Φ t x₀ - x₀ ∈ K) ↔
      (∃ x₀ ∈ C \ {0}, Φ 1 x₀ - x₀ ∈ K) := by
    constructor
    · rintro ⟨x₀, hx₀, h⟩
      exact ⟨x₀, hx₀, h 1 one_pos⟩
    · intro hB'
      obtain ⟨xs, hxs, hfix, -⟩ := hB hB'
      have heq := equilibrium_of_fixed_one hK.1 hC hCK hΦC hΦ0 hΦadd hS1 hS3 hxs hfix
      refine ⟨xs, ⟨hxs.1, fun h => h0 (h ▸ hxs)⟩, fun t ht => ?_⟩
      rw [heq t ht.le, sub_self]
      exact zero_mem hK.1
  refine ⟨?_, fun hA' x hx => ?_, fun hB' => ?_⟩
  · rw [hAA, hBB]; exact hxor
  · exact tendsto_zero_of_iterate hC hΦC hΦcont hΦ0 hΦadd (fun t ht => (hS1 t ht).1) hx.1
      (hA (hAA.mp hA') x hx)
  · exact exists_equilibrium_of_fixed hK.1 hC hCK hΦC hΦcont hΦ0 hΦadd hS1 hS3 (hB (hBB.mp hB'))

end ReactionDiffusionLib.LamLou.AppC

end
