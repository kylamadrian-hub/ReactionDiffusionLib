/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.WMPSource

/-!
# Weak maximum principle for cooperative systems of strong subsolutions (internal)

Let `Ω` be a smooth bounded domain (`N ≥ 1`) and `u = (u_1, …, u_K)` continuous on
`Ω̄ × [τ, T]`, each `u_k` a strong subsolution of
`∂_t u_k − a_kⁱʲ D_{ij} u_k − b_kⁱ D_i u_k − c_kk u_k ≤ Σ_{ℓ ≠ k} c_kℓ u_ℓ` in `Ω × (τ, T)`
(`W^{2,1}_{N+1}` on compact subcylinders, bounded measurable coefficients), with the cooperative
coupling `0 ≤ c_kℓ ≤ Λ` (`k ≠ ℓ`), the oblique boundary inequality
`p_k · D u_k + p⁰_k u_k ≤ 0` on `∂Ω × (τ, T]` and `u_k(·, τ) ≤ 0`. Then `u_k ≤ 0` on
`Ω̄ × [τ, T]` for every `k` (`wmp_system`).

Proof: on a window of length `h = 1/(2 K Λ e^Λ + 2)`, let `m ≥ 0` be the supremum of the `u_ℓ⁺`;
the coupling is a source `≤ K Λ m`, and the scalar principle with a source (`wmp_source`) gives
`u_k ≤ e^{Λ h} K Λ m h ≤ m / 2`, so `m = 0`. The windows cover `[τ, T]` in finitely many steps.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Evol.SysHyp`: the hypotheses on `[τ, T]`.
* `ReactionDiffusionLib.LamLou.Internal.Ch02Evol.wmp_system_window`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Evol.wmp_system`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Evol

open MeasureTheory Set Filter TauCeti TauCeti.PDE Metric ReactionDiffusionLib.ParabolicEmbedding
open ReactionDiffusionLib.LamLou.Internal.Ch01Huska
open scoped ENNReal Topology RealInnerProductSpace

/-- The hypotheses of the cooperative-system weak maximum principle on `Ω × [τ, T]`. -/
structure SysHyp {N K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (τ T lam Λ : ℝ)
    (a : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
    (b p : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
    (c : Fin K → Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (p0 u : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (Du : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) :
    Prop where
  hco : ∀ k, CoeffBdOn (Ω ×ˢ Ioo τ T) lam Λ (a k) (b k) (c k k)
  hcoup : ∀ k ℓ, k ≠ ℓ → ∀ X ∈ Ω ×ˢ Ioo τ T, 0 ≤ c k ℓ X ∧ c k ℓ X ≤ Λ
  hu : ∀ k, ContinuousOn (u k) (closure Ω ×ˢ Icc τ T)
  hsub : ∀ k, ∀ Q' : Set (EuclideanSpace ℝ (Fin N) × ℝ), IsOpen Q' → IsCompact (closure Q') →
    closure Q' ⊆ Ω ×ˢ Ioo τ T →
    LamLou.IsParabolicStrongSubsolution ((N : ℝ) + 1) Q' (a k) (b k) (c k k)
      (fun X => ∑ ℓ ∈ Finset.univ.erase k, c k ℓ X * u ℓ X) (u k)
  hDc : ∀ k, ContinuousOn (Du k) (closure Ω ×ˢ Ioc τ T)
  hDd : ∀ k, ∀ X ∈ Ω ×ˢ Ioc τ T, HasFDerivAt (fun y => u k (y, X.2)) (Du k X) X.1
  hBc : ∀ k, ∀ X ∈ frontier Ω ×ˢ Ioc τ T, Du k X (p k X) + p0 k X * u k X ≤ 0
  hobl : ∀ k, ∀ X ∈ frontier Ω ×ˢ Ioc τ T,
    0 < inner ℝ (p k X) (-inwardUnitNormal Ω X.1) ∧ 0 ≤ p0 k X

/-- Restriction of `SysHyp` to a subinterval. -/
theorem SysHyp.mono {N K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {τ T lam Λ : ℝ}
    {a : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c : Fin K → Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {p0 u : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {Du : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ}
    (h : SysHyp Ω τ T lam Λ a b p c p0 u Du) {s s' : ℝ} (hs : τ ≤ s) (hs' : s' ≤ T) :
    SysHyp Ω s s' lam Λ a b p c p0 u Du := by
  have h1 : Ω ×ˢ Ioo s s' ⊆ Ω ×ˢ Ioo τ T := prod_mono le_rfl (Ioo_subset_Ioo hs hs')
  have h2 : Ioc s s' ⊆ Ioc τ T := Ioc_subset_Ioc hs hs'
  exact ⟨fun k => (h.hco k).mono h1, fun k ℓ hkl X hX => h.hcoup k ℓ hkl X (h1 hX),
    fun k => (h.hu k).mono (prod_mono le_rfl (Icc_subset_Icc hs hs')),
    fun k Q' hQ hQc hQs => h.hsub k Q' hQ hQc (hQs.trans h1),
    fun k => (h.hDc k).mono (prod_mono le_rfl h2),
    fun k X hX => h.hDd k X (prod_mono le_rfl h2 hX),
    fun k X hX => h.hBc k X (prod_mono le_rfl h2 hX),
    fun k X hX => h.hobl k X (prod_mono le_rfl h2 hX)⟩

/-- The window length `h = 1/(2 K Λ e^Λ + 2)`. -/
def sysWindow (K : ℕ) (Λ : ℝ) : ℝ := 1 / (2 * (K * Λ * Real.exp Λ) + 2)

theorem sysWindow_pos (K : ℕ) {Λ : ℝ} (hΛ : 0 ≤ Λ) : 0 < sysWindow K Λ := by
  unfold sysWindow; positivity

/-- The arithmetic of one window: `e^{Λ s} K Λ m s ≤ m / 2` for `0 ≤ s ≤ h`. -/
theorem window_arith (K : ℕ) {Λ m s : ℝ} (hΛ : 0 ≤ Λ) (hm : 0 ≤ m) (hs : 0 ≤ s)
    (hsh : s ≤ sysWindow K Λ) :
    Real.exp (Λ * s) * (0 + K * Λ * m * s) ≤ m / 2 := by
  have hA : 0 ≤ (K : ℝ) * Λ * Real.exp Λ := by positivity
  have hh1 : sysWindow K Λ ≤ 1 := by
    unfold sysWindow
    rw [div_le_one (by positivity)]; linarith
  have he : Real.exp (Λ * s) ≤ Real.exp Λ :=
    Real.exp_le_exp.2 (by nlinarith)
  have hAh : (K : ℝ) * Λ * Real.exp Λ * sysWindow K Λ ≤ 1 / 2 := by
    unfold sysWindow
    rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
  have hKΛm : 0 ≤ (K : ℝ) * Λ * m * s := by positivity
  calc Real.exp (Λ * s) * (0 + K * Λ * m * s) ≤ Real.exp Λ * (K * Λ * m * s) := by
        rw [zero_add]; exact mul_le_mul_of_nonneg_right he hKΛm
    _ = (K * Λ * Real.exp Λ * s) * m := by ring
    _ ≤ (K * Λ * Real.exp Λ * sysWindow K Λ) * m := by gcongr
    _ ≤ 1 / 2 * m := by gcongr
    _ = m / 2 := by ring

/-- **One window.** Under `SysHyp` on `[τ, T]` with `T − τ ≤ sysWindow K Λ` and zero initial
bound, every component is `≤ 0` on `Ω̄ × [τ, T]`. -/
theorem wmp_system_window {N K : ℕ} (hN : 0 < N) {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain Ω) {τ T lam Λ : ℝ} (hlam : 0 < lam) (hΛ : 0 ≤ Λ)
    {a : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c : Fin K → Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {p0 u : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {Du : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ}
    (h : SysHyp Ω τ T lam Λ a b p c p0 u Du) (hT : T - τ ≤ sysWindow K Λ)
    (h0 : ∀ k, ∀ x ∈ closure Ω, u k (x, τ) ≤ 0) :
    ∀ k, ∀ x ∈ closure Ω, ∀ t ∈ Icc τ T, u k (x, t) ≤ 0 := by
  set W := closure Ω ×ˢ Icc τ T with hW
  have hWc : IsCompact W := hΩ.isCompact_closure.prod isCompact_Icc
  set S : Set ℝ := insert 0 (⋃ ℓ, u ℓ '' W) with hS
  have hbdd : BddAbove S := by
    have := (Set.finite_univ (α := Fin K)).bddAbove_biUnion.2
      (fun ℓ _ => hWc.bddAbove_image (h.hu ℓ))
    rw [biUnion_univ] at this
    exact this.insert 0
  set m := sSup S with hm
  have hm0 : 0 ≤ m := le_csSup hbdd (mem_insert 0 _)
  have hle : ∀ ℓ, ∀ X ∈ W, u ℓ X ≤ m := fun ℓ X hX =>
    le_csSup hbdd (mem_insert_of_mem _ (mem_iUnion.2 ⟨ℓ, mem_image_of_mem _ hX⟩))
  have hWΩ : Ω ×ˢ Ioo τ T ⊆ W := prod_mono subset_closure Ioo_subset_Icc_self
  -- each component is at most `m / 2`
  have half : ∀ k, ∀ X ∈ W, u k X ≤ m / 2 := by
    intro k X hX
    have hsrc : ∀ X ∈ Ω ×ˢ Ioo τ T,
        ∑ ℓ ∈ Finset.univ.erase k, c k ℓ X * u ℓ X ≤ K * Λ * m := by
      intro Y hY
      calc ∑ ℓ ∈ Finset.univ.erase k, c k ℓ Y * u ℓ Y
          ≤ ∑ ℓ ∈ Finset.univ.erase k, Λ * m := by
            refine Finset.sum_le_sum fun ℓ hℓ => ?_
            have hkl : k ≠ ℓ := (Finset.ne_of_mem_erase hℓ).symm
            obtain ⟨hc0, hcΛ⟩ := h.hcoup k ℓ hkl Y hY
            calc c k ℓ Y * u ℓ Y ≤ c k ℓ Y * m :=
                  mul_le_mul_of_nonneg_left (hle ℓ Y (hWΩ hY)) hc0
              _ ≤ Λ * m := mul_le_mul_of_nonneg_right hcΛ hm0
        _ ≤ ∑ _ℓ : Fin K, Λ * m :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              fun _ _ _ => mul_nonneg hΛ hm0
        _ = K * Λ * m := by simp [Finset.sum_const, mul_assoc]
    have hck : ∀ X ∈ Ω ×ˢ Ioo τ T, c k k X ≤ Λ := fun Y hY =>
      (le_abs_self _).trans ((h.hco k).hbd Y hY).2.2
    have hb := wmp_source hN hΩ hlam (h.hco k) hΛ hck (h.hu k) (h.hsub k)
      (by positivity : (0 : ℝ) ≤ K * Λ * m) (ae_restrict_of_forall_mem
        (hΩ.isOpen.prod isOpen_Ioo).measurableSet hsrc) (h.hDc k) (h.hDd k) (h.hBc k)
      (h.hobl k) le_rfl (h0 k) X.1 hX.1 X.2 hX.2
    have hts : 0 ≤ X.2 - τ := by linarith [hX.2.1]
    have hth : X.2 - τ ≤ sysWindow K Λ := by linarith [hX.2.2]
    exact hb.trans (window_arith K hΛ hm0 hts hth)
  have hmle : m ≤ m / 2 := by
    refine csSup_le (insert_nonempty 0 _) fun y hy => ?_
    rcases hy with rfl | hy
    · linarith
    · obtain ⟨ℓ, hℓ⟩ := mem_iUnion.1 hy
      obtain ⟨X, hX, rfl⟩ := hℓ
      exact half ℓ X hX
  intro k x hx t ht
  exact (hle k (x, t) ⟨hx, ht⟩).trans (by linarith)

/-- **Weak maximum principle for cooperative systems** (oblique boundary conditions, `N ≥ 1`).
Under `SysHyp` on `[τ, T]` with `0 ≤ Λ` and `u_k(·, τ) ≤ 0` for every `k`, every component
satisfies `u_k ≤ 0` on `Ω̄ × [τ, T]`. -/
theorem wmp_system {N K : ℕ} (hN : 0 < N) {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain Ω) {τ T lam Λ : ℝ} (hlam : 0 < lam) (hΛ : 0 ≤ Λ)
    {a : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c : Fin K → Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {p0 u : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {Du : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ}
    (h : SysHyp Ω τ T lam Λ a b p c p0 u Du) (h0 : ∀ k, ∀ x ∈ closure Ω, u k (x, τ) ≤ 0) :
    ∀ k, ∀ x ∈ closure Ω, ∀ t ∈ Icc τ T, u k (x, t) ≤ 0 := by
  set hw := sysWindow K Λ with hhw
  have hwpos : 0 < hw := sysWindow_pos K hΛ
  have step : ∀ j : ℕ, ∀ k, ∀ x ∈ closure Ω, ∀ t ∈ Icc τ (τ + j * hw), t ≤ T →
      u k (x, t) ≤ 0 := by
    intro j
    induction j with
    | zero =>
      intro k x hx t ht _
      have : t = τ := le_antisymm (by simpa using ht.2) ht.1
      subst this; exact h0 k x hx
    | succ j ih =>
      intro k x hx t ht htT
      by_cases htj : t ≤ τ + j * hw
      · exact ih k x hx t ⟨ht.1, htj⟩ htT
      rw [not_le] at htj
      set s := τ + j * hw with hs
      have hτs : τ ≤ s := by have : (0 : ℝ) ≤ j * hw := by positivity
                             linarith
      have hsT : s ≤ T := htj.le.trans htT
      have hwin := wmp_system_window hN hΩ hlam hΛ
        (h.mono hτs (min_le_right (s + hw) T)) (by
          have := min_le_left (s + hw) T; linarith)
        (fun k x hx => ih k x hx s ⟨hτs, le_rfl⟩ hsT)
      refine hwin k x hx t ⟨htj.le, le_min ?_ htT⟩
      have : τ + ((j + 1 : ℕ) : ℝ) * hw = s + hw := by push_cast; ring
      linarith [ht.2]
  intro k x hx t ht
  obtain ⟨j, hj⟩ := exists_nat_ge ((T - τ) / hw)
  refine step j k x hx t ⟨ht.1, ?_⟩ ht.2
  have : T - τ ≤ j * hw := by rwa [div_le_iff₀ hwpos] at hj
  linarith [ht.2]

end ReactionDiffusionLib.LamLou.Internal.Ch02Evol

end

end
