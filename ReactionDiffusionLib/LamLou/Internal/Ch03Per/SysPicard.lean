/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch03Per.ExpBound
import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.StrongAux

/-!
# Existence for the cooperative periodic-parabolic system by Picard iteration (internal)

The system (3.9) of Lam–Lou without the eigenvalue, `(u_k)_t + L_k u_k = ∑_ℓ c_{kℓ} u_ℓ`,
`B_k u_k = 0`: `IsSysSol Ω a b p p0 C s t u` says that every component `u_k` is a source solution
(`IsSrcSol`, zero-order coefficient `0`) with source `∑_ℓ c_{kℓ} u_ℓ`.

`exists_sysSol`: given a solver for the scalar zero-initial problems with continuous sources
(`exists_isSrcSol_zero`) and homogeneous solutions `h_k` (the initial values), the iteration
`u⁰ = h`, `u^{n+1}_k = h_k + Z_k[∑_ℓ c_{kℓ} u^n_ℓ]` converges uniformly on `Ω̄ × [0, T]`:
the differences `d^n = u^{n+1} − u^n` are zero-initial source solutions with sources
`∑_ℓ c_{kℓ} d^{n−1}_ℓ`, so the exponential bound `IsSrcSol.abs_le_exp` with `ω = 2 K M + 1`
(`|c_{kℓ}| ≤ M`) gives `|d^n| ≤ D 2^{−n} e^{ω t}`. The limit `u` is continuous, and comparing
`h_k + Z_k[∑_ℓ c_{kℓ} u_ℓ]` with `u^{n+1}_k` (`IsSrcSol.abs_le`) identifies it as a solution
with `u(·, 0) = h(·, 0)`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch03Per.IsSysSol`
* `ReactionDiffusionLib.LamLou.Internal.Ch03Per.IsSrcSol.congr`
* `ReactionDiffusionLib.LamLou.Internal.Ch03Per.exists_sysSol`
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Per

open MeasureTheory Set Filter Topology TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol

variable {N K : ℕ}

/-- **Solutions of the cooperative system** `(u_k)_t + L_k u_k = ∑_ℓ c_{kℓ} u_ℓ`,
`B_k u_k = 0` on `[s, t]` (components in the source class with zero-order coefficient `0`). -/
def IsSysSol (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (a : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
    (b p : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
    (p0 : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (C : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin K) (Fin K) ℝ) (s t : ℝ)
    (u : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ) : Prop :=
  ∀ k, IsSrcSol Ω (a k) (b k) (p k) (fun _ => 0) (p0 k) s t
    (fun X => ∑ l, C X k l * u l X) (u k)

/-- `|∑_ℓ c_{kℓ} v_ℓ| ≤ K M V` from `|c_{kℓ}| ≤ M`, `|v_ℓ| ≤ V`. -/
theorem abs_coupling_le {C : Matrix (Fin K) (Fin K) ℝ} {v : Fin K → ℝ} {M V : ℝ} (hM : 0 ≤ M)
    (hC : ∀ k l, |C k l| ≤ M) (hv : ∀ l, |v l| ≤ V) (k : Fin K) :
    |∑ l, C k l * v l| ≤ K * M * V := by
  calc |∑ l, C k l * v l| ≤ ∑ l, |C k l * v l| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l : Fin K, M * V := by
        refine Finset.sum_le_sum fun l _ => ?_
        rw [abs_mul]
        exact mul_le_mul (hC k l) (hv l) (abs_nonneg _) hM
    _ = K * M * V := by simp [Finset.sum_const, Finset.card_univ]; ring

variable {Ω : Set (EuclideanSpace ℝ (Fin N))}
  {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {s t : ℝ}

/-- A function equal to a source solution on `Ω̄ × [s, t]` is a source solution. -/
theorem IsSrcSol.congr (hΩ : IsOpen Ω) {F u v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu : IsSrcSol Ω a b p c p0 s t F u) (huv : ∀ X ∈ closure Ω ×ˢ Icc s t, u X = v X) :
    IsSrcSol Ω a b p c p0 s t F v := by
  obtain ⟨Du, hDc, hDd, hBc⟩ := hu.grad
  refine ⟨hu.cont.congr fun X hX => (huv X hX).symm, fun Q' h1 h2 h3 => ?_,
    ⟨Du, hDc, fun X hX => ?_, fun X hX => ?_⟩⟩
  · refine Ch02Evol.strongSol_congr_ae (hu.strong Q' h1 h2 h3) ?_
    refine (ae_restrict_mem h1.measurableSet).mono fun X hX => huv X ?_
    have := h3 (subset_closure hX)
    exact ⟨subset_closure this.1, Ioo_subset_Icc_self this.2⟩
  · refine (hDd X hX).congr_of_eventuallyEq ?_
    filter_upwards [hΩ.mem_nhds hX.1] with y hy
    exact (huv (y, X.2) ⟨subset_closure hy, Ioc_subset_Icc_self hX.2⟩).symm
  · rw [← huv X ⟨frontier_subset_closure hX.1, Ioc_subset_Icc_self hX.2⟩]
    exact hBc X hX

/-- **Existence for the cooperative system** (Picard iteration). See the module docstring. -/
theorem exists_sysSol {T lam Λ : ℝ} (hT : 0 ≤ T)
    {a : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {p0 : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {C : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin K) (Fin K) ℝ}
    (hH : ∀ k, EvolHyp Ω lam Λ 0 (a k) (b k) (p k) (fun _ => 0) (p0 k))
    (hC : ContinuousOn C (closure Ω ×ˢ Icc 0 T))
    (hZ : ∀ k (F : EuclideanSpace ℝ (Fin N) × ℝ → ℝ), ContinuousOn F (closure Ω ×ˢ Icc 0 T) →
      ∃ z, IsSrcSol Ω (a k) (b k) (p k) (fun _ => 0) (p0 k) 0 T F z ∧
        ∀ x ∈ closure Ω, z (x, 0) = 0)
    {h : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hh : ∀ k, IsSrcSol Ω (a k) (b k) (p k) (fun _ => 0) (p0 k) 0 T (fun _ => 0) (h k)) :
    ∃ u, IsSysSol Ω a b p p0 C 0 T u ∧ ∀ k, ∀ x ∈ closure Ω, u k (x, 0) = h k (x, 0) := by
  rcases isEmpty_or_nonempty (Fin K) with hK | hK
  · exact ⟨h, fun k => isEmptyElim k, fun k => isEmptyElim k⟩
  set S := closure Ω ×ˢ Icc (0 : ℝ) T with hS
  obtain ⟨k₀⟩ := hK
  have hΩo : IsOpen Ω := (hH k₀).hΩ.isOpen
  have hSc : IsCompact S := (hH k₀).hΩ.isCompact_closure.prod isCompact_Icc
  -- bounds
  have hCe : ∀ k l, ContinuousOn (fun X => C X k l) S := fun k l =>
    (continuous_apply l).comp_continuousOn ((continuous_apply k).comp_continuousOn hC)
  choose Mkl hMkl using fun k l => hSc.exists_bound_of_continuousOn (hCe k l)
  set Mc : ℝ := ∑ k, ∑ l, |Mkl k l| with hMc
  have hMc0 : 0 ≤ Mc := by positivity
  have hCb : ∀ X ∈ S, ∀ k l, |C X k l| ≤ Mc := by
    intro X hX k l
    have h0 := hMkl k l X hX
    rw [Real.norm_eq_abs] at h0
    have h1 : |C X k l| ≤ |Mkl k l| := h0.trans (le_abs_self _)
    have h2 : |Mkl k l| ≤ ∑ l', |Mkl k l'| :=
      Finset.single_le_sum (f := fun l' => |Mkl k l'|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ l)
    have h3 : ∑ l', |Mkl k l'| ≤ Mc :=
      Finset.single_le_sum (f := fun k' => ∑ l', |Mkl k' l'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ k)
    linarith
  -- the solver as a function
  have hZ' : ∀ k (F : EuclideanSpace ℝ (Fin N) × ℝ → ℝ), ∃ z : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
      ContinuousOn F S → IsSrcSol Ω (a k) (b k) (p k) (fun _ => 0) (p0 k) 0 T F z ∧
        ∀ x ∈ closure Ω, z (x, 0) = 0 := by
    intro k F
    by_cases hF : ContinuousOn F S
    · obtain ⟨z, hz⟩ := hZ k F hF
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h' => absurd h' hF⟩
  choose Z hZs using hZ'
  set src : (Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ) → Fin K →
      EuclideanSpace ℝ (Fin N) × ℝ → ℝ := fun v k X => ∑ l, C X k l * v l X with hsrc
  have hsrcc : ∀ v : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ, (∀ l, ContinuousOn (v l) S) →
      ∀ k, ContinuousOn (src v k) S := fun v hv k =>
    continuousOn_finsetSum _ fun l _ => (hCe k l).mul (hv l)
  -- the sequence
  obtain ⟨seq, hseq0, hseqS⟩ : ∃ seq : ℕ → Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
      seq 0 = h ∧ ∀ n, seq (n + 1) = fun k X => h k X + Z k (src (seq n) k) X :=
    ⟨fun n => Nat.rec h (fun _ v k X => h k X + Z k (src v k) X) n, rfl, fun _ => rfl⟩
  have hcont : ∀ n k, ContinuousOn (seq n k) S := by
    intro n
    induction n with
    | zero => intro k; rw [hseq0]; exact (hh k).cont
    | succ n ih =>
      intro k; rw [hseqS]
      exact (hh k).cont.add ((hZs k _ (hsrcc _ ih k)).1.cont)
  have hzn : ∀ n k, IsSrcSol Ω (a k) (b k) (p k) (fun _ => 0) (p0 k) 0 T (src (seq n) k)
      (Z k (src (seq n) k)) ∧ ∀ x ∈ closure Ω, Z k (src (seq n) k) (x, 0) = 0 :=
    fun n k => hZs k _ (hsrcc _ (hcont n) k)
  -- constants of the geometric bound
  choose Hk hHk using fun k => hSc.exists_bound_of_continuousOn (hh k).cont
  set H : ℝ := ∑ k, |Hk k| with hHdef
  have hH0 : 0 ≤ H := by positivity
  have hHb : ∀ k, ∀ X ∈ S, |h k X| ≤ H := by
    intro k X hX
    have h0 := hHk k X hX
    rw [Real.norm_eq_abs] at h0
    have h1 : |h k X| ≤ |Hk k| := h0.trans (le_abs_self _)
    exact h1.trans (Finset.single_le_sum (f := fun k => |Hk k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ k))
  set ω : ℝ := 2 * K * Mc + 1 with hω
  have hω0 : 0 < ω := by positivity
  have hKM : (K : ℝ) * Mc / ω ≤ 1 / 2 := by
    rw [div_le_iff₀ hω0]
    have : (0 : ℝ) ≤ K * Mc := by positivity
    nlinarith
  set D : ℝ := K * Mc * H / ω with hD
  have hD0 : 0 ≤ D := by positivity
  have hmemS : ∀ X ∈ Ω ×ˢ Ioo (0 : ℝ) T, X ∈ S := fun X hX =>
    ⟨subset_closure hX.1, Ioo_subset_Icc_self hX.2⟩
  -- the zero-initial exponential bound with `k = 0`
  have hexp : ∀ k (F z : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (G : ℝ),
      IsSrcSol Ω (a k) (b k) (p k) (fun _ => 0) (p0 k) 0 T F z →
      (∀ x ∈ closure Ω, z (x, 0) = 0) → 0 ≤ G →
      (∀ X ∈ Ω ×ˢ Ioo (0 : ℝ) T, |F X| ≤ G * Real.exp (ω * X.2)) →
      ∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) T, |z (x, t)| ≤ G / ω * Real.exp (ω * t) := by
    intro k F z G hz hz0 hG hF x hx t ht
    have := hz.abs_le_exp (hH k) hG hω0 hF hz0 x hx t ht
    simpa only [sub_zero] using this
  -- geometric decay of the differences
  have hdiff : ∀ n k, ∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) T,
      |seq (n + 1) k (x, t) - seq n k (x, t)| ≤ D * (1 / 2) ^ n * Real.exp (ω * t) := by
    intro n
    induction n with
    | zero =>
      intro k x hx t ht
      have e : seq (0 + 1) k (x, t) - seq 0 k (x, t) = Z k (src (seq 0) k) (x, t) := by
        rw [hseqS 0]
        beta_reduce
        rw [hseq0]
        ring
      rw [e, pow_zero, mul_one, hD]
      refine hexp k _ _ (K * Mc * H) (hzn 0 k).1 (hzn 0 k).2 (by positivity) (fun X hX => ?_)
        x hx t ht
      have h1 := abs_coupling_le hMc0 (hCb X (hmemS X hX)) (v := fun l => seq 0 l X)
        (fun l => by rw [hseq0]; exact hHb l X (hmemS X hX)) k
      have h2 : 1 ≤ Real.exp (ω * X.2) := Real.one_le_exp (by nlinarith [hX.2.2.le, hX.2.1])
      calc |src (seq 0) k X| ≤ K * Mc * H := h1
        _ ≤ K * Mc * H * Real.exp (ω * X.2) := le_mul_of_one_le_right (by positivity) h2
    | succ n ih =>
      intro k x hx t ht
      have hsub := (hzn (n + 1) k).1.sub (hzn n k).1
      have e : seq (n + 1 + 1) k (x, t) - seq (n + 1) k (x, t) =
          Z k (src (seq (n + 1)) k) (x, t) - Z k (src (seq n) k) (x, t) := by
        rw [hseqS (n + 1), hseqS n]
        beta_reduce
        ring
      rw [e]
      have hb := hexp k _ _ (K * Mc * (D * (1 / 2) ^ n)) hsub
        (fun y hy => by simp [(hzn (n + 1) k).2 y hy, (hzn n k).2 y hy]) (by positivity)
        (fun X hX => ?_) x hx t ht
      · calc _ ≤ K * Mc * (D * (1 / 2) ^ n) / ω * Real.exp (ω * t) := hb
          _ = (K * Mc / ω) * (D * (1 / 2) ^ n) * Real.exp (ω * t) := by ring
          _ ≤ (1 / 2) * (D * (1 / 2) ^ n) * Real.exp (ω * t) := by gcongr
          _ = D * (1 / 2) ^ (n + 1) * Real.exp (ω * t) := by ring
      · have e2 : src (seq (n + 1)) k X - src (seq n) k X =
            ∑ l, C X k l * (seq (n + 1) l X - seq n l X) := by
          simp only [hsrc, mul_sub, Finset.sum_sub_distrib]
        rw [e2]
        have hXS := hmemS X hX
        have h1 := abs_coupling_le hMc0 (hCb X hXS)
          (v := fun l => seq (n + 1) l X - seq n l X)
          (V := D * (1 / 2) ^ n * Real.exp (ω * X.2))
          (fun l => ih l X.1 hXS.1 X.2 hXS.2) k
        calc _ ≤ K * Mc * (D * (1 / 2) ^ n * Real.exp (ω * X.2)) := h1
          _ = _ := by ring
  -- uniform Cauchy property and the limit
  set E : ℝ := D * Real.exp (ω * T) with hE
  have hgeo : ∀ k, ∀ X ∈ S, ∀ n, dist (seq n k X) (seq (n + 1) k X) ≤ 2 * E / 2 / 2 ^ n := by
    intro k X hX n
    rw [dist_comm, Real.dist_eq]
    have h1 := hdiff n k X.1 hX.1 X.2 hX.2
    have h2 : Real.exp (ω * X.2) ≤ Real.exp (ω * T) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hX.2.2 hω0.le)
    calc |seq (n + 1) k X - seq n k X| ≤ D * (1 / 2) ^ n * Real.exp (ω * X.2) := h1
      _ ≤ D * (1 / 2) ^ n * Real.exp (ω * T) := by gcongr
      _ = 2 * E / 2 / 2 ^ n := by rw [hE, one_div_pow]; field_simp
  set u : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ :=
    fun k X => limUnder atTop (fun n => seq n k X) with hu
  have hlim : ∀ k, ∀ X ∈ S, Tendsto (fun n => seq n k X) atTop (𝓝 (u k X)) :=
    fun k X hX => (cauchySeq_of_le_geometric_two (hgeo k X hX)).tendsto_limUnder
  have hdist : ∀ k, ∀ X ∈ S, ∀ n, dist (seq n k X) (u k X) ≤ 2 * E / 2 ^ n :=
    fun k X hX n => dist_le_of_le_geometric_two_of_tendsto (hgeo k X hX) (hlim k X hX) n
  have hgeo0 : ∀ A : ℝ, Tendsto (fun n : ℕ => A / 2 ^ n) atTop (𝓝 0) := by
    intro A
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul A
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    rw [one_div_pow, mul_one_div]
  have hucont : ∀ k, ContinuousOn (u k) S := by
    intro k
    refine TendstoUniformlyOn.continuousOn (F := fun n => seq n k) (p := atTop) ?_
      (Eventually.frequently (Eventually.of_forall fun n => hcont n k))
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(hgeo0 (2 * E)).eventually (gt_mem_nhds hε)] with n hn X hX
    rw [dist_comm]
    exact (hdist k X hX n).trans_lt hn
  -- identification of the limit
  have hZu : ∀ k, IsSrcSol Ω (a k) (b k) (p k) (fun _ => 0) (p0 k) 0 T (src u k)
      (Z k (src u k)) ∧ ∀ x ∈ closure Ω, Z k (src u k) (x, 0) = 0 :=
    fun k => hZs k _ (hsrcc _ hucont k)
  have hw : ∀ k, IsSrcSol Ω (a k) (b k) (p k) (fun _ => 0) (p0 k) 0 T (src u k)
      (fun X => h k X + Z k (src u k) X) :=
    fun k => ((hh k).add (hZu k).1).congr_src fun X _ => zero_add _
  have heq : ∀ k, ∀ X ∈ S, h k X + Z k (src u k) X = u k X := by
    intro k X hX
    refine tendsto_nhds_unique ?_ ((hlim k X hX).comp (tendsto_add_atTop_nat 1))
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) (hgeo0 (K * Mc * (2 * E) * T))
    have hsub := (hZu k).1.sub (hzn n k).1
    have hb := hsub.abs_le (hH k) (M := 0) (G := K * Mc * (2 * E / 2 ^ n)) le_rfl (by positivity)
      (fun Y hY => ?_) (fun y hy => by simp [(hZu k).2 y hy, (hzn n k).2 y hy]) X.1 hX.1 X.2
      hX.2
    · have e : dist (((fun n => seq n k X) ∘ (fun n => n + 1)) n) (h k X + Z k (src u k) X) =
          |Z k (src u k) (X.1, X.2) - Z k (src (seq n) k) (X.1, X.2)| := by
        simp only [Function.comp_apply, hseqS, Real.dist_eq]
        rw [abs_sub_comm]; congr 1; ring
      rw [e]
      refine hb.trans ?_
      simp only [zero_mul, Real.exp_zero, one_mul, zero_add, sub_zero]
      calc K * Mc * (2 * E / 2 ^ n) * X.2 ≤ K * Mc * (2 * E / 2 ^ n) * T := by
            gcongr; exact hX.2.2
        _ = K * Mc * (2 * E) * T / 2 ^ n := by ring
    · have e2 : src u k Y - src (seq n) k Y = ∑ l, C Y k l * (u l Y - seq n l Y) := by
        simp only [hsrc, mul_sub, Finset.sum_sub_distrib]
      rw [e2]
      have hYS := hmemS Y hY
      exact abs_coupling_le hMc0 (hCb Y hYS) (fun l => by
        rw [abs_sub_comm, ← Real.dist_eq]; exact hdist l Y hYS n) k
  refine ⟨u, fun k => (hw k).congr hΩo (heq k), fun k x hx => ?_⟩
  have hx0 : (x, (0 : ℝ)) ∈ S := ⟨hx, left_mem_Icc.2 hT⟩
  rw [← heq k _ hx0, (hZu k).2 x hx, add_zero]

end ReactionDiffusionLib.LamLou.Internal.Ch03Per

end
