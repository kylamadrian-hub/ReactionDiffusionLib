/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch03Per.SysInf
public import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.Smoothing
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.CrossQ

/-!
# The period map of the system maps the closure into liftable tuples (internal)

In the context `SysContext` of Theorem 3.2.1, for every `y` in the closure `X` of
`liftSys (Linf X)` the value of the period map is liftable for every exponent:
`sysPeriod y ∈ liftSys (Linf X)` (`sysPeriodInf_mem`).

Proof: approximate `y` by `y_n ∈ liftSys (Linf X)`; the solutions `u_n` of the system on
`[0, 2T]` converge uniformly (`IsSysSol.abs_le_exp`) to some `u`; with `F = ∑_ℓ c_{kℓ} u_ℓ` and
`Z_k` the zero-initial source solution with source `F_k`, the decomposition
`u_{n,k} = h_{n,k} + z_{n,k}` (scalar homogeneous solution plus zero-initial source solution)
gives, at time `T` and in the limit, `(sysPeriod y)_k = periodOp_k (y_k) + Z_k(·, T)`. The first
term is liftable by the scalar result `Ch02Eig.periodOp_mem_liftSet`, the second by
`src_mem_liftSet`, for every `q`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch03Per.SysContext.sysPeriodInf_mem`
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Per

open MeasureTheory Set Filter Topology
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch02Eig

variable {N K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} [CompactSpace (closure Ω)]

theorem norm_sliceL_le (k : Fin K) (f : C(closure Ω × Fin K, ℝ)) : ‖sliceL k f‖ ≤ ‖f‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun _ => f.norm_coe_le_norm _

/-- The `k`-th slice as a continuous linear map. -/
def sliceCLM (k : Fin K) : C(closure Ω × Fin K, ℝ) →L[ℝ] C(closure Ω, ℝ) :=
  LinearMap.mkContinuous (sliceL k) 1 fun f => by rw [one_mul]; exact norm_sliceL_le k f

@[simp] theorem sliceCLM_apply (k : Fin K) (f : C(closure Ω × Fin K, ℝ)) :
    sliceCLM k f = sliceL k f := rfl

namespace SysContext

variable {hN : 0 < N} {T : ℝ}
  {a : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b p : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {p0 : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
  {C : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin K) (Fin K) ℝ}

/-- The slice of an element of `X` is in the closure of the liftable initial values. -/
theorem slice_mem_absSpace (X : SysContext hN Ω T a b p p0 C) (y : absSpace (liftSys X.Linf))
    (k : Fin K) {q : ℝ} (hq : (N : ℝ) + 2 < q) :
    sliceL k (y : C(closure Ω × Fin K, ℝ)) ∈ absSpace (liftSet Ω (X.β k) (X.γ k) q T) := by
  have h1 : (y : C(closure Ω × Fin K, ℝ)) ∈ closure (liftSys X.Linf : Set _) := y.2
  have h2 := map_mem_closure (sliceCLM k).continuous h1 (t := liftSet Ω (X.β k) (X.γ k) q T)
    fun f hf => (X.mem_Linf.1 (mem_liftSys.1 hf k)) q hq
  exact h2

/-- **The period map of the system maps `X` into liftable tuples.** -/
theorem sysPeriodInf_mem (X : SysContext hN Ω T a b p p0 C) (y : absSpace (liftSys X.Linf)) :
    sysPeriod (X.base X.hT) X.svInf y ∈ liftSys X.Linf := by
  have hT := X.hT
  have hT2 : 0 < 2 * T := by linarith
  set H := X.base hT with hHdef
  set H₂ := X.base hT2 with hH₂def
  set Sv₂ := X.hSv _ (2 * T) hq₀ hT2 with hSv₂
  set R : ℝ := Real.exp (K * X.M * (2 * T)) with hR
  have hR0 : 0 < R := Real.exp_pos _
  have hM := X.hM
  -- approximating sequence
  choose yn hyn using fun n : ℕ => exists_dist_absIncl_lt (liftSys X.Linf) y
    (Nat.one_div_pos_of_nat (n := n))
  have hyn2 : ∀ n, ((yn n : liftSys X.Linf) : C(closure Ω × Fin K, ℝ)) ∈
      liftSys (fun k => liftSet Ω (X.β k) (X.γ k) ((N : ℝ) + 3) (2 * T)) := fun n =>
    mem_liftSys.2 fun k => liftSet_mono (X.hS k _ T hq₀ hT).hΩ hT (by linarith)
      ((X.mem_Linf.1 (mem_liftSys.1 (yn n).2 k)) _ hq₀)
  choose u hu hu0 using fun n => liftSys_le H₂ Sv₂ (hyn2 n)
  have hdist : ∀ n, ‖(y : C(closure Ω × Fin K, ℝ)) - (yn n : C(closure Ω × Fin K, ℝ))‖ <
      1 / ((n : ℝ) + 1) := fun n => by
    have := hyn n
    rwa [dist_eq_norm] at this
  -- uniform Cauchy property
  have hcau : ∀ n m k, ∀ Y ∈ closure Ω ×ˢ Icc 0 (2 * T),
      |u n k Y - u m k Y| ≤ (1 / ((n : ℝ) + 1) + 1 / ((m : ℝ) + 1)) * R := by
    intro n m k Y hY
    have hd := (hu n).comb 1 (hu m)
    have hA : ‖((yn n : liftSys X.Linf) : C(closure Ω × Fin K, ℝ)) -
        (yn m : C(closure Ω × Fin K, ℝ))‖ ≤ 1 / ((n : ℝ) + 1) + 1 / ((m : ℝ) + 1) := by
      have h1 := hdist n
      have h2 := hdist m
      calc _ = ‖((y : C(closure Ω × Fin K, ℝ)) - (yn m : C(closure Ω × Fin K, ℝ))) -
            ((y : C(closure Ω × Fin K, ℝ)) - (yn n : C(closure Ω × Fin K, ℝ)))‖ := by
            congr 1; abel
        _ ≤ _ := norm_sub_le _ _
        _ ≤ _ := by linarith
    have h := hd.abs_le_exp H₂.hH hM (A := 1 / ((n : ℝ) + 1) + 1 / ((m : ℝ) + 1))
      (by positivity) H₂.hCb' H₂.hcoop (fun l x hx => by
      simp only [one_mul]
      rw [hu0 n (⟨x, hx⟩, l), hu0 m (⟨x, hx⟩, l)]
      refine le_trans ?_ hA
      have := ((((yn n : liftSys X.Linf) : C(closure Ω × Fin K, ℝ)) -
        (yn m : C(closure Ω × Fin K, ℝ)))).norm_coe_le_norm (⟨x, hx⟩, l)
      simpa [Real.norm_eq_abs] using this) k Y.1 hY.1 Y.2 hY.2
    simp only [one_mul, sub_zero] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [hR, Real.exp_le_exp]
    have : (0 : ℝ) ≤ K * X.M := by positivity
    nlinarith [hY.2.2]
  -- the uniform limit
  set S2 := closure Ω ×ˢ Icc (0 : ℝ) (2 * T) with hS2
  have hgeo0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hcs : ∀ k, ∀ Y ∈ S2, CauchySeq (fun n => u n k Y) := by
    intro k Y hY
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨n0, hn0⟩ := (hgeo0.eventually (gt_mem_nhds (by positivity :
      (0 : ℝ) < ε / (2 * R)))).exists_forall_of_atTop
    refine ⟨n0, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have h1 := hcau n n0 k Y hY
    have h2 := hn0 n hn
    have h3 := hn0 n0 le_rfl
    calc |u n k Y - u n0 k Y| ≤ (1 / ((n : ℝ) + 1) + 1 / ((n0 : ℝ) + 1)) * R := h1
      _ < (ε / (2 * R) + ε / (2 * R)) * R := by gcongr
      _ = ε := by field_simp; ring
  set ul : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ :=
    fun k Y => limUnder atTop (fun n => u n k Y) with hul
  have hlim : ∀ k, ∀ Y ∈ S2, Tendsto (fun n => u n k Y) atTop (𝓝 (ul k Y)) :=
    fun k Y hY => (hcs k Y hY).tendsto_limUnder
  have hbd : ∀ n k, ∀ Y ∈ S2, |u n k Y - ul k Y| ≤ 1 / ((n : ℝ) + 1) * R := by
    intro n k Y hY
    have ht2 : Tendsto (fun m : ℕ => (1 / ((n : ℝ) + 1) + 1 / ((m : ℝ) + 1)) * R) atTop
        (𝓝 (1 / ((n : ℝ) + 1) * R)) := by
      have := (hgeo0.const_add (1 / ((n : ℝ) + 1))).mul_const R
      rwa [add_zero] at this
    exact le_of_tendsto_of_tendsto' (((hlim k Y hY).const_sub (u n k Y)).abs) ht2
      fun m => hcau n m k Y hY
  have hulc : ∀ k, ContinuousOn (ul k) S2 := by
    intro k
    refine TendstoUniformlyOn.continuousOn (F := fun n => u n k) (p := atTop) ?_
      (Eventually.frequently (Eventually.of_forall fun n => (hu n k).cont))
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(hgeo0.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / R)))]
      with n hn Y hY
    rw [Real.dist_eq, abs_sub_comm]
    calc |u n k Y - ul k Y| ≤ 1 / ((n : ℝ) + 1) * R := hbd n k Y hY
      _ < ε / R * R := by gcongr
      _ = ε := by field_simp
  have hCe : ∀ k l, ContinuousOn (fun Y => C Y k l) S2 := fun k l =>
    (continuous_apply l).comp_continuousOn ((continuous_apply k).comp_continuousOn H₂.hC)
  have hF : ∀ k, ContinuousOn (fun Y => ∑ l, C Y k l * ul l Y) S2 := fun k =>
    continuousOn_finsetSum _ fun l _ => (hCe k l).mul (hulc l)
  have hZ : ∀ k, ∃ Z : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
      IsSrcSol Ω (symmT (a k)) (b k) (ptOf (X.β k)) (fun _ => 0) (p0Of (X.γ k)) 0 (2 * T)
        (fun Y => ∑ l, C Y k l * ul l Y) Z ∧ ∀ x ∈ closure Ω, Z (x, 0) = 0 := by
    intro k
    obtain ⟨G, hG0, hG⟩ := exists_abs_bound (hF k)
    obtain ⟨Kc, hKc⟩ := Sv₂.hZ k
    obtain ⟨Z, hZ, hZ0, -⟩ := hKc _ G (hF k) hG0 hG
    exact ⟨Z, hZ, hZ0⟩
  choose Z hZs hZ0 using hZ
  -- the homogeneous parts
  have hyk2 : ∀ n k, sliceL k ((yn n : liftSys X.Linf) : C(closure Ω × Fin K, ℝ)) ∈
      liftSet Ω (X.β k) (X.γ k) ((N : ℝ) + 3) (2 * T) := fun n k => mem_liftSys.1 (hyn2 n) k
  choose Kh hKh using Sv₂.hL
  choose h hh hh0 _hhol using fun n k => hKh k _ (hyk2 n k)
  -- the key identity
  have key : ∀ k (q : ℝ) (hq : (N : ℝ) + 2 < q) (x : closure Ω),
      sysPeriod H X.svInf y (x, k) = periodOp (X.hS k q T hq hT)
        ⟨sliceL k (y : C(closure Ω × Fin K, ℝ)), X.slice_mem_absSpace y k hq⟩ x +
        Z k (x, T) := by
    intro k q hq x
    have hxT : ((x : EuclideanSpace ℝ (Fin N)), T) ∈ S2 := ⟨x.2, hT.le, by linarith⟩
    -- the sequence identity
    have hseq : ∀ n, sysPeriod H X.svInf (absIncl _ (yn n)) (x, k) =
        periodOp (X.hS k q T hq hT) (absIncl _ ⟨sliceL k ((yn n : liftSys X.Linf) :
          C(closure Ω × Fin K, ℝ)), (X.mem_Linf.1 (mem_liftSys.1 (yn n).2 k)) q hq⟩) x +
        (u n k (x, T) - h n k (x, T)) := by
      intro n
      rw [sysPeriod_coe, sysPer_apply H X.svInf (yn n) ((hu n).mono_right (by linarith))
        (hu0 n), periodOp_coe, liftOp_apply (X.hS k q T hq hT) _
        ((hh n k).mono_right (by linarith)).isEvolSol (hh0 n k) x]
      ring
    have hl1 : Tendsto (fun n => sysPeriod H X.svInf (absIncl _ (yn n)) (x, k)) atTop
        (𝓝 (sysPeriod H X.svInf y (x, k))) := by
      have hc : Continuous fun w : absSpace (liftSys X.Linf) => sysPeriod H X.svInf w (x, k) :=
        (continuous_eval_const _).comp (sysPeriod H X.svInf).continuous
      refine hc.continuousAt.tendsto.comp ?_
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) hgeo0
      rw [dist_comm]; exact (hyn n).le
    have hl2 : Tendsto (fun n => periodOp (X.hS k q T hq hT) (absIncl _
        ⟨sliceL k ((yn n : liftSys X.Linf) : C(closure Ω × Fin K, ℝ)),
          (X.mem_Linf.1 (mem_liftSys.1 (yn n).2 k)) q hq⟩) x) atTop
        (𝓝 (periodOp (X.hS k q T hq hT)
          ⟨sliceL k (y : C(closure Ω × Fin K, ℝ)), X.slice_mem_absSpace y k hq⟩ x)) := by
      have hc : Continuous fun w : absSpace (liftSet Ω (X.β k) (X.γ k) q T) =>
          periodOp (X.hS k q T hq hT) w x :=
        (continuous_eval_const _).comp (periodOp (X.hS k q T hq hT)).continuous
      refine hc.continuousAt.tendsto.comp ?_
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) hgeo0
      rw [dist_eq_norm]
      change ‖sliceL k ((yn n : liftSys X.Linf) : C(closure Ω × Fin K, ℝ)) -
        sliceL k (y : C(closure Ω × Fin K, ℝ))‖ ≤ _
      rw [← map_sub]
      exact (norm_sliceL_le k _).trans (by rw [norm_sub_rev]; exact (hdist n).le)
    have hl3 : Tendsto (fun n => u n k (x, T) - h n k (x, T)) atTop (𝓝 (Z k (x, T))) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have ht0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) * (K * X.M * R * (2 * T))) atTop
          (𝓝 0) := by
        have := hgeo0.mul_const (K * X.M * R * (2 * T))
        rwa [zero_mul] at this
      refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) ht0
      have hw : IsSrcSol Ω (symmT (a k)) (b k) (ptOf (X.β k)) (fun _ => 0) (p0Of (X.γ k)) 0
          (2 * T) (fun Y => ∑ l, C Y k l * (u n l Y - ul l Y))
          (fun Y => (u n k Y - h n k Y) - Z k Y) :=
        (((hu n k).sub (hh n k)).sub (hZs k)).congr_src fun Y _ => by
          simp only [sub_zero, mul_sub, Finset.sum_sub_distrib]
      have hG : 0 ≤ K * X.M * (1 / ((n : ℝ) + 1) * R) := by positivity
      have hb := hw.abs_le (H₂.hH k) (M := 0) le_rfl hG (fun Y hY => ?_) (fun x hx => by
        rw [hZ0 k x hx, hh0 n k ⟨x, hx⟩, hu0 n (⟨x, hx⟩, k)]; simp) x x.2 T ⟨hT.le, by linarith⟩
      · rw [Real.dist_eq]
        refine hb.trans ?_
        simp only [zero_mul, Real.exp_zero, one_mul, zero_add, sub_zero]
        have h1 : (0 : ℝ) ≤ K * X.M * (1 / ((n : ℝ) + 1) * R) := hG
        nlinarith
      · have hYS : Y ∈ S2 := ⟨subset_closure hY.1, Ioo_subset_Icc_self hY.2⟩
        exact abs_coupling_le hM (H₂.hCb' Y hY) (fun l => hbd n l Y hYS) k
    exact tendsto_nhds_unique hl1 (by
      have := hl2.add hl3
      exact this.congr fun n => (hseq n).symm)
  refine mem_liftSys.2 fun k => X.mem_Linf.2 fun q hq => ?_
  obtain ⟨w, hw, hwe⟩ := src_mem_liftSet (X.hS k q T hq hT) (X.hS k q (2 * T) hq hT2)
    (X.hβper k) (X.hγper k) (hF k) (hZs k) (hZ0 k)
  have hP := periodOp_mem_liftSet (X.hS k q T hq hT) (X.hS k q (2 * T) hq hT2) (X.hβper k)
    (X.hγper k) ⟨sliceL k (y : C(closure Ω × Fin K, ℝ)), X.slice_mem_absSpace y k hq⟩
  have e : sliceL k (sysPeriod H X.svInf y) = periodOp (X.hS k q T hq hT)
      ⟨sliceL k (y : C(closure Ω × Fin K, ℝ)), X.slice_mem_absSpace y k hq⟩ + w := by
    ext x
    rw [sliceL_apply, key k q hq x, ContinuousMap.add_apply, hwe x]
  rw [e]
  exact add_mem hP hw

end SysContext

end ReactionDiffusionLib.LamLou.Internal.Ch03Per

end
