/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.Hopf
public import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.Translate

/-!
# The boundary point barrier with an arbitrary time origin (internal)

`hopf_barrier_le` is stated on `Ω × (0, s)`. Translating in time by `τ`
(`isW21pSobolev_comp_add_right`, `measurePreserving_add_right_restrict`) gives the same
barrier inequality on `Ω × (τ, s)` (`hopf_barrier_le_shift`), as needed for local
comparison arguments starting at time `τ`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.hopf_barrier_le_shift`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Huska

open MeasureTheory Set Filter TauCeti Metric ReactionDiffusionLib.ParabolicEmbedding
open scoped ENNReal Topology RealInnerProductSpace

variable {n : ℕ}

/-- The time translate of a cylinder `S × (α, β)` by `(0, τ)`. -/
theorem preimage_add_time_prod (S : Set (EuclideanSpace ℝ (Fin n))) (I : Set ℝ) (τ : ℝ) :
    (· + ((0 : EuclideanSpace ℝ (Fin n)), τ)) ⁻¹' (S ×ˢ I) = S ×ˢ ((· + τ) ⁻¹' I) := by
  ext ⟨x, t⟩; simp

theorem preimage_add_Ioo (τ α β : ℝ) : (· + τ) ⁻¹' Ioo α β = Ioo (α - τ) (β - τ) := by
  ext t; simp only [mem_preimage, mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith

theorem preimage_add_Icc (τ α β : ℝ) : (· + τ) ⁻¹' Icc α β = Icc (α - τ) (β - τ) := by
  ext t; simp only [mem_preimage, mem_Icc]; constructor <;> intro h <;> constructor <;> linarith

theorem preimage_add_Ioc (τ α β : ℝ) : (· + τ) ⁻¹' Ioc α β = Ioc (α - τ) (β - τ) := by
  ext t; simp only [mem_preimage, mem_Ioc]; constructor <;> intro h <;> constructor <;> linarith

/-- The fields form of a strong supersolution of `v_t − aⁱʲ D_{ij} v − bⁱ D_i v + K v ≥ 0`
on `Q` is preserved by translation. -/
theorem supFields_comp_add_right {Q : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hQ : MeasurableSet Q) (h : EuclideanSpace ℝ (Fin n) × ℝ) {K : ℝ}
    {a : EuclideanSpace ℝ (Fin n) × ℝ → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hv : ∃ (vt : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
        (vx : Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
        (vxx : Fin n → Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℝ),
        IsW21pSobolev ((n : ℝ) + 1) Q (fun X => (v X : ℂ)) (fun X => (vt X : ℂ))
          (fun i X => (vx i X : ℂ)) (fun i j X => (vxx i j X : ℂ)) ∧
        ∀ᵐ X ∂(volume.restrict Q),
          0 ≤ vt X - ∑ i, ∑ l, a X i l * vxx i l X - ∑ i, b X i * vx i X + K * v X) :
    ∃ (vt : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (vx : Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
      (vxx : Fin n → Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℝ),
      IsW21pSobolev ((n : ℝ) + 1) ((· + h) ⁻¹' Q) (fun X => (v (X + h) : ℂ))
        (fun X => (vt X : ℂ)) (fun i X => (vx i X : ℂ)) (fun i j X => (vxx i j X : ℂ)) ∧
      ∀ᵐ X ∂(volume.restrict ((· + h) ⁻¹' Q)),
        0 ≤ vt X - ∑ i, ∑ l, a (X + h) i l * vxx i l X - ∑ i, b (X + h) i * vx i X +
          K * v (X + h) := by
  obtain ⟨vt, vx, vxx, hW, hineq⟩ := hv
  exact ⟨fun X => vt (X + h), fun i X => vx i (X + h), fun i j X => vxx i j (X + h),
    isW21pSobolev_comp_add_right hQ h hW,
    (measurePreserving_add_right_restrict hQ h).quasiMeasurePreserving.ae hineq⟩

/-- **Barrier comparison of the boundary point lemma, time origin `τ`.** As
`hopf_barrier_le`, with `Ω × (0, s)` replaced by `Ω × (τ, s)` and `R² < s − τ`. -/
theorem hopf_barrier_le_shift (hn : 0 < n) {lam Λ K : ℝ} (hlam : 0 < lam) (hΛ : 0 ≤ Λ)
    (hK : 0 ≤ K) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) {τ s R : ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hR : 0 < R) (hball : ball y R ⊆ Ω) (hRs : R ^ 2 < s - τ)
    {a : EuclideanSpace ℝ (Fin n) × ℝ → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)}
    (hell : ∀ X ∈ Ω ×ˢ Ioo τ s, ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, a X i k * ξ i * ξ k)
    (hbd : ∀ X ∈ Ω ×ˢ Ioo τ s, (∀ i k, |a X i k| ≤ Λ) ∧ ‖b X‖ ≤ Λ)
    (ham : ∀ i k, AEStronglyMeasurable (fun X => a X i k) (volume.restrict (Ω ×ˢ Ioo τ s)))
    (hbm : ∀ i, AEStronglyMeasurable (fun X => b X i) (volume.restrict (Ω ×ˢ Ioo τ s)))
    {v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hvc : ContinuousOn v (closedBall y R ×ˢ Icc (s - R ^ 2) s))
    (hvnn : ∀ X ∈ closedBall y R ×ˢ Icc (s - R ^ 2) s, 0 ≤ v X)
    (hvpos : ∀ X ∈ ball y R ×ˢ Ioc (s - R ^ 2) s, 0 < v X)
    (hsup : ∀ Q' : Set (EuclideanSpace ℝ (Fin n) × ℝ), IsOpen Q' → IsCompact (closure Q') →
      closure Q' ⊆ Ω ×ˢ Ioo τ s →
      ∃ (vt : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (vx : Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
        (vxx : Fin n → Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℝ),
        IsW21pSobolev ((n : ℝ) + 1) Q' (fun X => (v X : ℂ)) (fun X => (vt X : ℂ))
          (fun i X => (vx i X : ℂ)) (fun i j X => (vxx i j X : ℂ)) ∧
        ∀ᵐ X ∂(volume.restrict Q'),
          0 ≤ vt X - ∑ i, ∑ l, a X i l * vxx i l X - ∑ i, b X i * vx i X + K * v X) :
    ∃ ε α : ℝ, 0 < ε ∧ 0 < α ∧ ∀ x : EuclideanSpace ℝ (Fin n), R / 2 < ‖x - y‖ →
      ‖x - y‖ < R → ε * (Real.exp (-α * ‖x - y‖ ^ 2) - Real.exp (-α * R ^ 2)) ≤ v (x, s) := by
  set h : EuclideanSpace ℝ (Fin n) × ℝ := (0, τ) with hh
  have hpre : (· + h) ⁻¹' (Ω ×ˢ Ioo τ s) = Ω ×ˢ Ioo 0 (s - τ) := by
    rw [hh, preimage_add_time_prod, preimage_add_Ioo, sub_self]
  have hmeas : MeasurableSet (Ω ×ˢ Ioo τ s) := hΩ.measurableSet.prod measurableSet_Ioo
  have hmp := measurePreserving_add_right_restrict hmeas h
  rw [hpre] at hmp
  have hmem : ∀ X ∈ Ω ×ˢ Ioo 0 (s - τ), X + h ∈ Ω ×ˢ Ioo τ s := by
    intro X hX
    have : X ∈ (· + h) ⁻¹' (Ω ×ˢ Ioo τ s) := by rw [hpre]; exact hX
    exact this
  have hadd : ∀ x : EuclideanSpace ℝ (Fin n), ∀ t : ℝ, (x, t) + h = (x, t + τ) := by
    intro x t; simp [hh]
  have hcyl : (· + h) ⁻¹' (closedBall y R ×ˢ Icc (s - R ^ 2) s) =
      closedBall y R ×ˢ Icc (s - τ - R ^ 2) (s - τ) := by
    rw [hh, preimage_add_time_prod, preimage_add_Icc]; congr 2; ring
  have hcyl' : (· + h) ⁻¹' (ball y R ×ˢ Ioc (s - R ^ 2) s) =
      ball y R ×ˢ Ioc (s - τ - R ^ 2) (s - τ) := by
    rw [hh, preimage_add_time_prod, preimage_add_Ioc]; congr 2; ring
  have hcont : Continuous fun X : EuclideanSpace ℝ (Fin n) × ℝ => X + h :=
    continuous_id.add continuous_const
  obtain ⟨ε, α, hε, hα, hbar⟩ := hopf_barrier_le hn hlam hΛ hK (Ω := Ω) (s := s - τ) hR hball
    hRs (a := fun X => a (X + h)) (b := fun X => b (X + h)) (v := fun X => v (X + h))
    (fun X hX => hell _ (hmem X hX)) (fun X hX => hbd _ (hmem X hX))
    (fun i k => (ham i k).comp_measurePreserving hmp)
    (fun i => (hbm i).comp_measurePreserving hmp)
    (by rw [← hcyl]; exact hvc.comp hcont.continuousOn (fun X hX => hX))
    (fun X hX => hvnn _ (by rw [← hcyl] at hX; exact hX))
    (fun X hX => hvpos _ (by rw [← hcyl'] at hX; exact hX))
    (by
      intro Q' hQ'o hQ'c hQ'sub
      set e := Homeomorph.addRight (-h) with he
      set Q'' := (· + -h) ⁻¹' Q' with hQ''
      have hQ''o : IsOpen Q'' := hQ'o.preimage (continuous_id.add continuous_const)
      have hclQ'' : closure Q'' = (· + -h) ⁻¹' closure Q' := (e.preimage_closure Q').symm
      have hQ''c : IsCompact (closure Q'') := by
        rw [hclQ'']
        have : (· + -h) ⁻¹' closure Q' = e.symm '' closure Q' := by
          rw [e.image_symm]; rfl
        rw [this]; exact hQ'c.image e.symm.continuous
      have hQ''sub : closure Q'' ⊆ Ω ×ˢ Ioo τ s := by
        rw [hclQ'']
        intro X hX
        have h1 := hmem _ (hQ'sub hX)
        simpa using h1
      have hfin := supFields_comp_add_right hQ''o.measurableSet h
        (hsup Q'' hQ''o hQ''c hQ''sub)
      have hQeq : (· + h) ⁻¹' Q'' = Q' := by ext X; simp [hQ'']
      rw [hQeq] at hfin
      exact hfin)
  refine ⟨ε, α, hε, hα, fun x hx1 hx2 => ?_⟩
  have := hbar x hx1 hx2
  simpa [hadd] using this

end ReactionDiffusionLib.LamLou.Internal.Ch01Huska

end
