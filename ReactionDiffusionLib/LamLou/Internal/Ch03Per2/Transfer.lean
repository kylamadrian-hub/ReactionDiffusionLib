/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch03Per2.PerOp
import ReactionDiffusionLib.LamLou.Internal.Ch03Per2.SrcTimeMul
import ReactionDiffusionLib.LamLou.Internal.Ch03Per2.Strong22

/-!
# Transfer of positivity through a coupling positive near one point (internal)

In the context `SysContext` (`N ≥ 1`), assume that scalar homogeneous solutions of each component
can be started at every time `s ∈ (0, T)` from a bump (`StartHyp`, discharged by translating the
system in time), and that class solutions of the components are strongly positive. If `v ≥ 0` is
liftable, `v_l > 0` on `Ω̄`, and `c_{kl}(Y₀) > 0` at one point `Y₀ ∈ Ω × (0, T]` (`k ≠ l`), then
`(Pl v)_k > 0` on `Ω̄` (`transfer`).

Proof. `u_l ≥ m₁ > 0` on `Ω̄ × [0, T]`; `c_{kl} ≥ C Y₀ k l/2` on `B × [t₁, t₀]` (`B` a ball around
`x₀`). Let `g` be the solution of the `k`-th scalar equation on `[t₁, T]` with `g(t₁) = ψ` (a bump
in `B`), `μ = min g(·, T) > 0`, and `t₂ ∈ (t₁, t₀]` so close to `t₁` that `g < μ/2` off `B` on
`[t₁, t₂]` (uniform continuity). With `z = e^{M t} u_k` and `η = (C Y₀ k l/2) m₁ / Γ` (`g ≤ Γ`):
`z − η (t − t₁) g` has source `≥ −η μ/2` on `(t₁, t₂)`, so it is `≥ −η (μ/2)(t₂ − t₁)` at `t₂`;
`z − η (t₂ − t₁) g` has a nonnegative source on `(t₂, T)`; hence
`z(·, T) ≥ η (t₂ − t₁)(g(·, T) − μ/2) > 0`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch03Per2.SysContext.transfer`
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Per2

open MeasureTheory Set Filter Topology
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch02Eig
  ReactionDiffusionLib.LamLou.Internal.Ch03Per
open scoped ContDiff

namespace SysContext

variable {N K : ℕ} {hN : 0 < N} {Ω : Set (EuclideanSpace ℝ (Fin N))} [CompactSpace (closure Ω)]
  {T : ℝ} {a : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b p : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {p0 : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
  {C : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin K) (Fin K) ℝ}

/-- **Scalar solutions started at a positive time from a bump.** -/
def StartHyp (X : SysContext hN Ω T a b p p0 C) : Prop :=
  ∀ s, 0 < s → s < T → ∀ k (ψ : EuclideanSpace ℝ (Fin N) → ℝ), ContDiff ℝ 2 ψ →
    HasCompactSupport ψ → tsupport ψ ⊆ Ω → (∀ x, 0 ≤ ψ x) → (∃ x ∈ Ω, ψ x ≠ 0) →
    ∃ g, IsSrcSol Ω (symmT (a k)) (b k) (ptOf (X.β k)) (fun _ => 0) (p0Of (X.γ k)) s T
        (fun _ => 0) g ∧ (∀ x ∈ closure Ω, g (x, s) = ψ x) ∧
      (∀ x ∈ closure Ω, 0 < g (x, T)) ∧ ∀ Y ∈ closure Ω ×ˢ Icc s T, 0 ≤ g Y

/-- **Transfer of positivity.** See the module docstring. -/
theorem transfer (X : SysContext hN Ω T a b p p0 C) (hstart : (StartHyp X))
    (hsc : ∀ k (h : EuclideanSpace ℝ (Fin N) × ℝ → ℝ),
      IsEvolSol Ω (symmT (a k)) (b k) (ptOf (X.β k)) (fun _ => 0) (p0Of (X.γ k)) 0 T h →
      (∀ x ∈ closure Ω, 0 ≤ h (x, 0)) → (∃ x ∈ closure Ω, h (x, 0) ≠ 0) →
      ∀ x ∈ closure Ω, ∀ t ∈ Ioc 0 T, 0 < h (x, t))
    (v : liftSys X.Linf) (hv : ∀ z, 0 ≤ (v : C(closure Ω × Fin K, ℝ)) z) {k l : Fin K}
    (hkl : k ≠ l) (hl : ∀ x, 0 < (v : C(closure Ω × Fin K, ℝ)) (x, l))
    {Y₀ : EuclideanSpace ℝ (Fin N) × ℝ} (hY₀ : Y₀ ∈ Ω ×ˢ Ioc 0 T) (hC₀ : 0 < C Y₀ k l)
    (x : closure Ω) : 0 < (((Pl X) v : liftSys X.Linf) : C(closure Ω × Fin K, ℝ)) (x, k) := by
  have hT := X.hT
  set H := X.base hT with hH
  set M := X.M with hMdef
  have hM0 : 0 ≤ M := X.hM
  rw [coe_Pl]
  obtain ⟨u, hu, hu0⟩ := liftSys_le H X.svInf v.2
  rw [sysPer_apply H X.svInf v hu hu0]
  have hu0' : ∀ l, ∀ y ∈ closure Ω, 0 ≤ u l (y, 0) := fun l y hy => by
    rw [hu0 (⟨y, hy⟩, l)]; exact hv _
  have hunn := hu.nonneg H.hH X.hM H.hCb' H.hcoop hu0'
  choose Kh hKh using X.svInf.hL
  -- the lower bound `u_l ≥ m₁ > 0`
  obtain ⟨hl', hhl, hhl0, -⟩ := hKh l (sliceL l (v : C(closure Ω × Fin K, ℝ)))
    (mem_liftSys.1 v.2 l)
  have hhl0' : ∀ y ∈ closure Ω, hl' (y, 0) = u l (y, 0) := fun y hy => by
    rw [hhl0 ⟨y, hy⟩, sliceL_apply, hu0 (⟨y, hy⟩, l)]
  have hhlnn : ∀ Y ∈ closure Ω ×ˢ Icc 0 T, 0 ≤ hl' Y := fun Y hY =>
    hhl.isEvolSol.nonneg (X.hH l) (fun y hy => by rw [hhl0' y hy]; exact hu0' l y hy)
      Y.1 hY.1 Y.2 hY.2
  have hlow := hu.exp_mul_le H hu0' l hhl (fun y hy => (hhl0' y hy).le) hhlnn
  have hlpos : ∀ Y ∈ closure Ω ×ˢ Icc 0 T, 0 < Real.exp (-M * Y.2) * hl' Y := by
    rintro ⟨y, t⟩ ⟨hy, ht⟩
    refine mul_pos (Real.exp_pos _) ?_
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · subst h0; rw [hhl0 ⟨y, hy⟩]; exact hl _
    · exact hsc l hl' hhl.isEvolSol (fun y hy => by rw [hhl0' y hy]; exact hu0' l y hy)
        ⟨x, x.2, by rw [hhl0 x]; exact (hl x).ne'⟩ y hy t ⟨h0, ht.2⟩
  have hK0 : IsCompact (closure Ω ×ˢ Icc (0 : ℝ) T) :=
    (isCompact_iff_compactSpace.2 ‹_›).prod isCompact_Icc
  have hlc : ContinuousOn (fun Y : EuclideanSpace ℝ (Fin N) × ℝ => Real.exp (-M * Y.2) * hl' Y)
      (closure Ω ×ˢ Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).continuousOn.mul hhl.cont
  obtain ⟨Y₁, hY₁, hmin₁⟩ := hK0.exists_isMinOn ⟨((x : EuclideanSpace ℝ (Fin N)), 0), x.2,
    le_rfl, hT.le⟩ hlc
  set m₁ := Real.exp (-M * Y₁.2) * hl' Y₁ with hm₁
  have hm₁0 : 0 < m₁ := hlpos Y₁ hY₁
  have hulm : ∀ Y ∈ closure Ω ×ˢ Icc 0 T, m₁ ≤ u l Y := fun Y hY =>
    (hmin₁ hY).trans (by simpa using hlow Y.1 hY.1 Y.2 hY.2)
  -- the coupling near `Y₀`
  have hCc : ContinuousOn (fun Y => C Y k l) (closure Ω ×ˢ univ) :=
    (continuous_apply l).comp_continuousOn ((continuous_apply k).comp_continuousOn X.hCc)
  obtain ⟨r, hr, hrC⟩ := Metric.continuousWithinAt_iff.1
    (hCc Y₀ ⟨subset_closure hY₀.1, mem_univ _⟩) (C Y₀ k l / 2) (by linarith)
  have hΩo : IsOpen Ω := (X.hH k).hΩ.isOpen
  obtain ⟨r', hr', hr'Ω⟩ := Metric.isOpen_iff.1 hΩo Y₀.1 hY₀.1
  set ρ := min r' r / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρr : ρ < r := by have := min_le_right r' r; linarith
  have hρr' : ρ < r' := by have := min_le_left r' r; linarith
  set B := Metric.ball Y₀.1 ρ with hB
  have hBΩ : B ⊆ Ω := (Metric.ball_subset_ball hρr'.le).trans hr'Ω
  have hCB : ∀ y ∈ B, ∀ t, |t - Y₀.2| < ρ → C Y₀ k l / 2 ≤ C (y, t) k l := by
    intro y hy t ht
    have hd : dist ((y, t) : EuclideanSpace ℝ (Fin N) × ℝ) Y₀ < r := by
      rw [Prod.dist_eq]
      refine max_lt (lt_trans hy hρr) ?_
      rw [Real.dist_eq]; exact lt_trans ht hρr
    have hmem : ((y, t) : EuclideanSpace ℝ (Fin N) × ℝ) ∈ closure Ω ×ˢ univ :=
      ⟨subset_closure (hBΩ hy), mem_univ _⟩
    have h1 := hrC hmem hd
    rw [Real.dist_eq] at h1
    linarith [(abs_lt.1 h1).1]
  -- the starting time and the bump
  set t₁ := max (Y₀.2 - ρ / 2) (Y₀.2 / 2) with ht₁
  have ht₁0 : 0 < t₁ := lt_of_lt_of_le (by linarith [hY₀.2.1]) (le_max_right _ _)
  have ht₁t₀ : t₁ < Y₀.2 := max_lt (by linarith) (by linarith [hY₀.2.1])
  have ht₀t₁ : Y₀.2 - t₁ ≤ ρ / 2 := by have := le_max_left (Y₀.2 - ρ / 2) (Y₀.2 / 2); linarith
  have ht₁T : t₁ < T := lt_of_lt_of_le ht₁t₀ hY₀.2.2
  obtain ⟨ψ, hψ2, hψs, hψsupp, hψle, x₂, hx₂⟩ := exists_bump_le Metric.isOpen_ball
    (1 : C(closure B, ℝ)) (fun _ => zero_le_one) ⟨⟨Y₀.1, subset_closure
      (Metric.mem_ball_self hρ0)⟩, one_ne_zero⟩
  have hψ0 : ∀ y ∉ B, ψ y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun h => hy (hψsupp h)
  have hψnn : ∀ y, 0 ≤ ψ y := fun y => by
    by_cases hy : y ∈ B
    · exact (hψle ⟨y, subset_closure hy⟩).1
    · rw [hψ0 y hy]
  have hx₂B : (x₂ : EuclideanSpace ℝ (Fin N)) ∈ B := by
    by_contra h; rw [hψ0 _ h] at hx₂; exact lt_irrefl _ hx₂
  obtain ⟨g, hg, hg0, hgT, hgnn⟩ := hstart t₁ ht₁0 ht₁T k ψ hψ2 hψs (hψsupp.trans hBΩ) hψnn
    ⟨x₂, hBΩ hx₂B, hx₂.ne'⟩
  -- bounds for `g`
  have hK1 : IsCompact (closure Ω ×ˢ Icc t₁ T) :=
    (isCompact_iff_compactSpace.2 ‹_›).prod isCompact_Icc
  have hKΩ : IsCompact (closure Ω) := isCompact_iff_compactSpace.2 ‹_›
  obtain ⟨Y₂, hY₂, hmin₂⟩ := hKΩ.exists_isMinOn ⟨x, x.2⟩
    (hg.cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun y hy => ⟨hy, ht₁T.le, le_rfl⟩)
  set μ := g (Y₂, T) with hμ
  have hμ0 : 0 < μ := hgT Y₂ hY₂
  have hgμ : ∀ y ∈ closure Ω, μ ≤ g (y, T) := fun y hy => hmin₂ hy
  obtain ⟨Γ, hΓ⟩ := hK1.exists_bound_of_continuousOn hg.cont
  set Γ' := max Γ 1 with hΓ'
  have hΓ'0 : 0 < Γ' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hgΓ : ∀ Y ∈ closure Ω ×ˢ Icc t₁ T, g Y ≤ Γ' := fun Y hY =>
    ((le_abs_self _).trans (by simpa using hΓ Y hY)).trans (le_max_left _ _)
  obtain ⟨δ, hδ, hδg⟩ := Metric.uniformContinuousOn_iff.1
    (hK1.uniformContinuousOn_of_continuous hg.cont) (μ / 2) (by linarith)
  set t₂ := min (t₁ + δ / 2) Y₀.2 with ht₂
  have ht₁t₂ : t₁ < t₂ := lt_min (by linarith) ht₁t₀
  have ht₂t₀ : t₂ ≤ Y₀.2 := min_le_right _ _
  have ht₂T : t₂ ≤ T := ht₂t₀.trans hY₀.2.2
  have hgoff : ∀ y ∈ closure Ω, y ∉ B → ∀ τ ∈ Icc t₁ t₂, g (y, τ) < μ / 2 := by
    intro y hy hyB τ hτ
    have hd : dist ((y, τ) : EuclideanSpace ℝ (Fin N) × ℝ) (y, t₁) < δ := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, abs_of_nonneg (by linarith [hτ.1])]
      refine max_lt hδ ?_
      linarith [hτ.2, min_le_left (t₁ + δ / 2) Y₀.2]
    have := hδg (y, τ) ⟨hy, hτ.1, hτ.2.trans ht₂T⟩ (y, t₁) ⟨hy, le_rfl, ht₁T.le⟩ hd
    rw [Real.dist_eq, hg0 y hy, hψ0 y hyB, sub_zero] at this
    exact (abs_lt.1 this).2
  -- the comparison functions
  set ε₁ := C Y₀ k l / 2 * m₁ with hε₁
  set η := ε₁ / Γ' with hη
  have hη0 : 0 < η := by positivity
  have hmexp : ContDiff ℝ ∞ (fun t => Real.exp (M * t)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hder1 : ∀ t, deriv (fun t => Real.exp (M * t)) t = M * Real.exp (M * t) := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => M * t) M t := by
      simpa using (hasDerivAt_id t).const_mul M
    rw [h1.exp.deriv, mul_comm]
  have hder2 : ∀ t, deriv (fun t => η * (t - t₁)) t = η := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => η * (t - t₁)) (η * 1) t :=
      ((hasDerivAt_id t).sub_const t₁).const_mul η
    rw [h1.deriv, mul_one]
  have hz := src_timeMul (hu k) hmexp
  -- the source of `z` is nonnegative, and `≥ ε₁` on `B × [t₁, t₂]`
  have hF : ∀ Y ∈ Ω ×ˢ Ioo 0 T, Real.exp (M * Y.2) * C Y k l * u l Y ≤
      Real.exp (M * Y.2) * (∑ i, C Y k i * u i Y) + deriv (fun t => Real.exp (M * t)) Y.2 *
        u k Y := by
    intro Y hY
    have hYc : Y ∈ closure Ω ×ˢ Icc 0 T := ⟨subset_closure hY.1, hY.2.1.le, hY.2.2.le⟩
    have hc := coupling_ge (A := C Y) (v := fun i => u i Y) (M := M) hkl
      (fun i => hunn i Y.1 hYc.1 Y.2 hYc.2)
      (fun i hi => X.hcoop k i (Ne.symm hi) Y.1 hY.1 Y.2) (X.hCb Y.1 hYc.1 Y.2 k k)
    rw [hder1]
    have := mul_le_mul_of_nonneg_left hc (Real.exp_pos (M * Y.2)).le
    linarith
  have hF0 : ∀ Y ∈ Ω ×ˢ Ioo 0 T, 0 ≤ Real.exp (M * Y.2) * C Y k l * u l Y := fun Y hY =>
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (X.hcoop k l hkl Y.1 hY.1 Y.2))
      (hunn l Y.1 (subset_closure hY.1) Y.2 ⟨hY.2.1.le, hY.2.2.le⟩)
  -- stage 1 on `[t₁, t₂]`
  have hD1 := ((hz.mono_left (s' := t₁) ht₁0.le).mono_right ht₂T).sub
    (src_timeMul (hg.mono_right ht₂T) (m := fun t => η * (t - t₁))
      (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  have hsrc1 : ∀ Y ∈ Ω ×ˢ Ioo t₁ t₂, -(η * (μ / 2)) ≤
      Real.exp (M * Y.2) * (∑ i, C Y k i * u i Y) + deriv (fun t => Real.exp (M * t)) Y.2 *
        u k Y - ((fun t => η * (t - t₁)) Y.2 * 0 + deriv (fun t => η * (t - t₁)) Y.2 * g Y) := by
    intro Y hY
    obtain ⟨hYΩ, hYt⟩ := hY
    have hY0T : Y ∈ Ω ×ˢ Ioo 0 T := ⟨hYΩ, by linarith [hYt.1], by linarith [hYt.2]⟩
    have hYc : Y ∈ closure Ω ×ˢ Icc t₁ T := ⟨subset_closure hYΩ, hYt.1.le, by linarith [hYt.2]⟩
    simp only [hder2, mul_zero, zero_add]
    have h1 := hF Y hY0T
    have hgY := hgΓ Y hYc
    by_cases hYB : Y.1 ∈ B
    · have hCY : C Y₀ k l / 2 ≤ C Y k l := by
        have := hCB Y.1 hYB Y.2 (by rw [abs_lt]; constructor <;> linarith [hYt.1, hYt.2])
        simpa using this
      have hE : 1 ≤ Real.exp (M * Y.2) :=
        Real.one_le_exp (mul_nonneg hM0 (by linarith [hYt.1]))
      have hul := hulm Y ⟨subset_closure hYΩ, by linarith [hYt.1], by linarith [hYt.2]⟩
      have s1 : η * g Y ≤ ε₁ := by
        rw [hη]
        calc ε₁ / Γ' * g Y ≤ ε₁ / Γ' * Γ' := mul_le_mul_of_nonneg_left hgY (by positivity)
          _ = ε₁ := div_mul_cancel₀ _ hΓ'0.ne'
      have s2 : ε₁ ≤ Real.exp (M * Y.2) * C Y k l * u l Y := by
        rw [hε₁]
        calc C Y₀ k l / 2 * m₁ ≤ C Y k l * u l Y := mul_le_mul hCY hul hm₁0.le (by linarith)
          _ ≤ Real.exp (M * Y.2) * (C Y k l * u l Y) := le_mul_of_one_le_left
              (mul_nonneg (by linarith) (by linarith)) hE
          _ = _ := by ring
      have : 0 ≤ η * (μ / 2) := by positivity
      linarith
    · have hgo := hgoff Y.1 (subset_closure hYΩ) hYB Y.2 ⟨hYt.1.le, hYt.2.le⟩
      have h2 := hF0 Y hY0T
      have : η * g Y ≤ η * (μ / 2) := mul_le_mul_of_nonneg_left hgo.le hη0.le
      linarith
  have hD1' := src_ge_of_ge (X.hH k) hD1 le_rfl (by positivity : 0 ≤ η * (μ / 2)) hsrc1
    (fun y hy => by
      simp only [sub_self, mul_zero, zero_mul, sub_zero, neg_zero]
      exact mul_nonneg (Real.exp_pos _).le (hunn k y hy t₁ ⟨ht₁0.le, ht₁T.le⟩))
  -- stage 2 on `[t₂, T]`
  have hD2 := (hz.mono_left (s' := t₂) (by linarith)).sub
    ((hg.mono_left (s' := t₂) ht₁t₂.le).smul (η * (t₂ - t₁)))
  have hD2' := src_ge_of_ge (X.hH k) hD2 (M := η * (μ / 2) * (t₂ - t₁)) (G := 0)
    (by have := ht₁t₂; positivity) le_rfl (fun Y hY => by
      obtain ⟨hYΩ, hYt⟩ := hY
      have hY0T : Y ∈ Ω ×ˢ Ioo 0 T := ⟨hYΩ, by linarith [hYt.1], hYt.2⟩
      simp only [mul_zero, sub_zero, neg_zero]
      linarith [hF Y hY0T, hF0 Y hY0T]) (fun y hy => by
      have := hD1' y hy t₂ ⟨ht₁t₂.le, le_rfl⟩
      simp only [zero_add] at this ⊢
      linarith) x x.2 T ⟨ht₂T, le_rfl⟩
  simp only [zero_mul, add_zero] at hD2'
  have hgT' := hgμ x x.2
  have h1 : 0 < η * (t₂ - t₁) * (μ / 2) := by have := ht₁t₂; positivity
  have h2 : 0 < Real.exp (M * T) * u k ((x : EuclideanSpace ℝ (Fin N)), T) := by
    nlinarith [mul_le_mul_of_nonneg_left hgT' (by have := ht₁t₂; positivity :
      (0 : ℝ) ≤ η * (t₂ - t₁))]
  exact pos_of_mul_pos_right h2 (Real.exp_pos _).le

end SysContext

end ReactionDiffusionLib.LamLou.Internal.Ch03Per2

end
