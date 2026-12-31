/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch03Per.SysPicard
import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.Zero
import ReactionDiffusionLib.LamLou.Internal.Ch01KS.ODECore
import ReactionDiffusionLib.LamLou.Internal.Ch01KS.StrongMollify

/-!
# Uniqueness for the cooperative system when `N = 0` (internal)

For `N = 0` the domain is the point `ℝ⁰` and a source solution (`IsSrcSol`, zero-order
coefficient `0`) is a `W^{1,1}` solution of `u' = F` on compact subintervals of `(0, T)`.

* `dim_zero_bound`: `u(t) ≤ max (u(α)) 0 + ∫_α^β |F|` for `0 < α ≤ t ≤ β < T`
  (`Ch01KS.ode_core`, after the coordinate change `Ch01KS.eE` as in `Ch01Huska.zero_forward`).
* `IsSysSol.eqOn_dim_zero`: two solutions of the cooperative system with the same initial value
  agree (`D = max_k |u_k − v_k|` satisfies `D ≤ 2 D(α)` on `[α, α + h]`,
  `h = 1/(2 K M + 1)`, by the bound above; windows starting at `0⁺`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch03Per.dim_zero_bound`
* `ReactionDiffusionLib.LamLou.Internal.Ch03Per.IsSysSol.eqOn_dim_zero`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Per

open MeasureTheory Set Filter Topology TauCeti ReactionDiffusionLib.LamLou.Internal.Ch01KS

/-- **The basic `N = 0` estimate for source solutions.** See the module docstring. -/
theorem dim_zero_bound {T : ℝ}
    {a : EuclideanSpace ℝ (Fin 0) × ℝ → Matrix (Fin 0) (Fin 0) ℝ}
    {b p : EuclideanSpace ℝ (Fin 0) × ℝ → EuclideanSpace ℝ (Fin 0)}
    {p0 F u : EuclideanSpace ℝ (Fin 0) × ℝ → ℝ}
    (hu : IsSrcSol (univ : Set (EuclideanSpace ℝ (Fin 0))) a b p (fun _ => 0) p0 0 T F u)
    (hF : ContinuousOn F ((univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Icc 0 T))
    {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (hβ : β < T) :
    ∀ t ∈ Icc α β, u (0, t) ≤ max (u (0, α)) 0 + ∫ τ in α..β, |F (0, τ)| := by
  set Q : Set (EuclideanSpace ℝ (Fin 0) × ℝ) := univ ×ˢ Ioo α β with hQ
  have hQo : IsOpen Q := isOpen_univ.prod isOpen_Ioo
  have hQcl : closure Q = univ ×ˢ Icc α β := by
    rw [hQ, closure_prod_eq, closure_univ, closure_Ioo hαβ.ne]
  have hQc : IsCompact (closure Q) := by
    rw [hQcl]; exact (Set.subsingleton_of_subsingleton.isCompact).prod isCompact_Icc
  have hQsub : closure Q ⊆ univ ×ˢ Ioo 0 T := by
    rw [hQcl]
    exact Set.prod_mono subset_rfl fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  obtain ⟨ut, ux, uxx, hWQ, heq⟩ := hu.strong Q hQo hQc hQsub
  obtain ⟨hu1, -, -, hut, -, -, hdt⟩ := isW21pSobolev_re hWQ
  have h1 : (ENNReal.ofReal (((0 : ℕ) : ℝ) + 1)) = 1 := by simp
  rw [h1] at hu1 hut
  have hpre : eE ⁻¹' Q = Ioo α β := by
    ext τ; simp [hQ, eE_apply]
  have hQi : interior Q = Q := hQo.interior_eq
  have mpQ : MeasurePreserving eE (volume.restrict (Ioo α β)) (volume.restrict Q) := by
    have := mp_eE.restrict_preimage hQo.measurableSet; rwa [hpre] at this
  have hψw : HasWeakLineDerivOn volume ⟨Ioo α β, isOpen_Ioo⟩ (u ∘ eE) (ut ∘ eE) 1 :=
    hasWeakLineDerivOn_comp_eE (Ω := ⟨interior Q, isOpen_interior⟩)
      (by simp only [TopologicalSpace.Opens.coe_mk, hQi, hpre]) hdt
  have hψi : IntegrableOn (u ∘ eE) (Ioo α β) :=
    memLp_one_iff_integrable.mp (hu1.comp_measurePreserving mpQ)
  have hψ'i : IntegrableOn (ut ∘ eE) (Ioo α β) :=
    memLp_one_iff_integrable.mp (hut.comp_measurePreserving mpQ)
  have hFc : ContinuousOn (fun τ => F (eE τ)) (Icc α β) :=
    hF.comp eE.continuous.continuousOn fun τ hτ => by
      rw [eE_apply]; exact ⟨mem_univ _, by linarith [hτ.1], by linarith [hτ.2]⟩
  have hFi : IntegrableOn (fun τ => F (eE τ)) (Ioo α β) :=
    (hFc.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hineq : ∀ᵐ τ ∂(volume.restrict (Ioo α β)),
      (ut ∘ eE) τ - (fun _ => (0 : ℝ)) τ * (u ∘ eE) τ ≤ F (eE τ) := by
    have := mpQ.quasiMeasurePreserving.ae heq
    filter_upwards [this] with τ hτ
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, Function.comp, zero_mul]
      at hτ ⊢
    linarith
  obtain ⟨v, hvc, hae, hvb⟩ := ode_core hαβ.le le_rfl hψw hψ'i hψi (fun _ _ => le_rfl) hineq hFi
  have hψc : ContinuousOn (u ∘ eE) (Icc α β) :=
    hu.cont.comp eE.continuous.continuousOn fun τ hτ => by
      rw [eE_apply, closure_univ]; exact ⟨mem_univ _, by linarith [hτ.1], by linarith [hτ.2]⟩
  have hEq : EqOn (u ∘ eE) v (Icc α β) := by
    have h1 := Measure.eqOn_open_of_ae_eq hae isOpen_Ioo (hψc.mono Ioo_subset_Icc_self)
      (hvc.mono Ioo_subset_Icc_self)
    exact h1.of_subset_closure hψc hvc Ioo_subset_Icc_self (by rw [closure_Ioo hαβ.ne])
  intro t ht
  have key := hvb α t le_rfl ht.1 ht.2
  rw [← hEq ⟨le_rfl, hαβ.le⟩, ← hEq ht] at key
  simp only [Function.comp, eE_apply, zero_mul, Real.exp_zero, one_mul] at key
  exact key

/-- **Uniqueness for the cooperative system, `N = 0`.** See the module docstring. -/
theorem IsSysSol.eqOn_dim_zero {K : ℕ} {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M)
    {a : Fin K → EuclideanSpace ℝ (Fin 0) × ℝ → Matrix (Fin 0) (Fin 0) ℝ}
    {b p : Fin K → EuclideanSpace ℝ (Fin 0) × ℝ → EuclideanSpace ℝ (Fin 0)}
    {p0 : Fin K → EuclideanSpace ℝ (Fin 0) × ℝ → ℝ}
    {C : EuclideanSpace ℝ (Fin 0) × ℝ → Matrix (Fin K) (Fin K) ℝ}
    (hC : ContinuousOn C ((univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Icc 0 T))
    (hCb : ∀ X ∈ (univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Icc 0 T, ∀ k l, |C X k l| ≤ M)
    {u v : Fin K → EuclideanSpace ℝ (Fin 0) × ℝ → ℝ}
    (hu : IsSysSol univ a b p p0 C 0 T u) (hv : IsSysSol univ a b p p0 C 0 T v)
    (h0 : ∀ k, u k (0, 0) = v k (0, 0)) :
    ∀ k, ∀ t ∈ Icc 0 T, u k (0, t) = v k (0, t) := by
  -- the difference and its size
  set d : Fin K → EuclideanSpace ℝ (Fin 0) × ℝ → ℝ := fun k X => u k X - v k X with hd
  have hdS : IsSysSol univ a b p p0 C 0 T d := fun k =>
    ((hu k).sub (hv k)).congr_src fun X _ => by
      simp only [hd, mul_sub, Finset.sum_sub_distrib]
  have hdc : ∀ k, ContinuousOn (fun t => d k (0, t)) (Icc 0 T) := fun k =>
    (hdS k).cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun t ht => ⟨by rw [closure_univ]; exact mem_univ _, ht⟩
  set D : ℝ → ℝ := fun t => ∑ k, |d k (0, t)| with hD
  have hDc : ContinuousOn D (Icc 0 T) := continuousOn_finsetSum _ fun k _ => (hdc k).abs
  have hD0 : D 0 = 0 := by simp [hD, hd, h0]
  have hDnn : ∀ t, 0 ≤ D t := fun t => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hdD : ∀ k t, |d k (0, t)| ≤ D t := fun k t =>
    Finset.single_le_sum (f := fun k => |d k (0, t)|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ k)
  -- the source bound
  have hF : ∀ k, ∀ τ ∈ Icc 0 T, |∑ l, C (0, τ) k l * d l (0, τ)| ≤ M * D τ := by
    intro k τ hτ
    calc |∑ l, C (0, τ) k l * d l (0, τ)| ≤ ∑ l, |C (0, τ) k l * d l (0, τ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l, M * |d l (0, τ)| := Finset.sum_le_sum fun l _ => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hCb (0, τ) ⟨mem_univ _, hτ⟩ k l) (abs_nonneg _)
      _ = M * D τ := by rw [hD, Finset.mul_sum]
  have hFc : ∀ k, ContinuousOn (fun X => ∑ l, C X k l * d l X)
      ((univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Icc 0 T) := fun k =>
    continuousOn_finsetSum _ fun l _ => ((continuous_apply l).comp_continuousOn
      ((continuous_apply k).comp_continuousOn hC)).mul
      (by have := (hdS l).cont; rwa [closure_univ] at this)
  -- the local estimate `D ≤ 2 D(α)`
  set h : ℝ := 1 / (2 * (K * M) + 1) with hh
  have hh0 : 0 < h := by positivity
  have hKM : (K : ℝ) * M * h ≤ 1 / 2 := by
    rw [hh, mul_one_div, div_le_iff₀ (by positivity)]
    have : (0 : ℝ) ≤ K * M := by positivity
    linarith
  have hloc : ∀ α t, 0 < α → α ≤ t → t < T → t - α ≤ h → D t ≤ 2 * D α := by
    intro α t hα hαt htT hth
    rcases eq_or_lt_of_le hαt with heq | hlt
    · rw [← heq]; linarith [hDnn α]
    obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hαt)
      (hDc.mono (Icc_subset_Icc hα.le htT.le))
    have hk : ∀ k, |d k (0, t₀)| ≤ |d k (0, α)| + (t - α) * (M * D t₀) := by
      intro k
      have hsub : uIcc α t ⊆ Icc 0 T := by
        rw [uIcc_of_le hαt]; exact Icc_subset_Icc hα.le htT.le
      have hint : ∫ τ in α..t, |∑ l, C (0, τ) k l * d l (0, τ)| ≤ (t - α) * (M * D t₀) := by
        have h1 := intervalIntegral.integral_mono_on hαt
          (g := fun _ => M * D t₀) (f := fun τ => |∑ l, C (0, τ) k l * d l (0, τ)|)
          (ContinuousOn.intervalIntegrable ((((hFc k).comp
            (continuous_const.prodMk continuous_id).continuousOn fun τ hτ =>
              ⟨mem_univ _, hsub hτ⟩)).abs))
          (intervalIntegrable_const (μ := volume)) fun τ hτ => (hF k τ
            (Icc_subset_Icc hα.le htT.le hτ)).trans (mul_le_mul_of_nonneg_left (hmax hτ) hM)
        calc _ ≤ _ := h1
          _ = (t - α) * (M * D t₀) := by simp; ring
      have b1 := dim_zero_bound (hdS k) (hFc k) hα hlt htT t₀ ht₀
      have b2 := dim_zero_bound (((hdS k).smul (-1))) (((hFc k).const_smul (-1 : ℝ)))
        hα hlt htT t₀ ht₀
      have e : ∫ τ in α..t, |(-1) * ∑ l, C (0, τ) k l * d l (0, τ)| =
          ∫ τ in α..t, |∑ l, C (0, τ) k l * d l (0, τ)| := by
        congr 1; funext τ; rw [abs_mul]; simp
      rw [e] at b2
      rw [abs_le]
      constructor
      · have : max (-1 * d k (0, α)) 0 ≤ |d k (0, α)| :=
          max_le (by rw [neg_one_mul]; exact neg_le_abs _) (abs_nonneg _)
        linarith
      · have : max (d k (0, α)) 0 ≤ |d k (0, α)| := max_le (le_abs_self _) (abs_nonneg _)
        linarith
    have hsum : D t₀ ≤ D α + K * ((t - α) * (M * D t₀)) := by
      calc D t₀ ≤ ∑ k, (|d k (0, α)| + (t - α) * (M * D t₀)) := Finset.sum_le_sum fun k _ => hk k
        _ = D α + K * ((t - α) * (M * D t₀)) := by
          rw [Finset.sum_add_distrib]; simp [hD]
    have hsmall : (K : ℝ) * ((t - α) * (M * D t₀)) ≤ 1 / 2 * D t₀ := by
      have h1 : (K : ℝ) * ((t - α) * M) ≤ 1 / 2 := by
        calc (K : ℝ) * ((t - α) * M) ≤ K * (h * M) := by gcongr
          _ = K * M * h := by ring
          _ ≤ 1 / 2 := hKM
      nlinarith [hDnn t₀]
    have htm : D t ≤ D t₀ := hmax (⟨hαt, le_rfl⟩ : t ∈ Icc α t)
    linarith
  -- the windows
  have hstep : ∀ n : ℕ, ∀ t ∈ Ico 0 T, t ≤ n * (h / 2) → D t = 0 := by
    intro n
    induction n with
    | zero =>
      intro t ht htn
      have : t = 0 := le_antisymm (by simpa using htn) ht.1
      rw [this, hD0]
    | succ n ih =>
      intro t ht htn
      by_cases hle : t ≤ n * (h / 2)
      · exact ih t ht hle
      push Not at hle
      push_cast at htn
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        have ht0 : 0 < t := by simpa using hle
        refine le_antisymm ?_ (hDnn t)
        have : (𝓝[Ioo 0 t] (0 : ℝ)).NeBot := left_nhdsWithin_Ioo_neBot ht0
        have hlim : Tendsto (fun α => 2 * D α) (𝓝[Ioo 0 t] 0) (𝓝 (2 * D 0)) := by
          refine ((hDc 0 ⟨le_rfl, hT.le⟩).tendsto.mono_left (nhdsWithin_mono _ ?_)).const_mul 2
          exact Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2.le)
        have hb : ∀ᶠ α in 𝓝[Ioo 0 t] 0, D t ≤ 2 * D α :=
          eventually_nhdsWithin_of_forall fun α hα => hloc α t hα.1 hα.2.le ht.2 (by
            simp only [Nat.cast_zero, zero_add, one_mul] at htn
            linarith [hα.1])
        have := ge_of_tendsto hlim hb
        rw [hD0] at this
        linarith
      · have hα : 0 < (n : ℝ) * (h / 2) := by positivity
        have hDα : D (n * (h / 2)) = 0 := ih _ ⟨hα.le, by linarith [ht.2]⟩ le_rfl
        have := hloc _ t hα hle.le ht.2 (by linarith)
        rw [hDα, mul_zero] at this
        exact le_antisymm this (hDnn t)
  have hall : ∀ t ∈ Ico 0 T, D t = 0 := fun t ht => by
    obtain ⟨n, hn⟩ := exists_nat_ge (t / (h / 2))
    exact hstep n t ht (by rwa [div_le_iff₀ (by positivity)] at hn)
  have hallT : EqOn D (fun _ => 0) (Icc 0 T) :=
    EqOn.of_subset_closure hall hDc continuousOn_const Ico_subset_Icc_self
      (by rw [closure_Ico hT.ne])
  intro k t ht
  have h1 := hdD k t
  rw [hallT ht] at h1
  have h2 : d k (0, t) = 0 := abs_nonpos_iff.1 h1
  simpa [hd, sub_eq_zero] using h2

end ReactionDiffusionLib.LamLou.Internal.Ch03Per

end
