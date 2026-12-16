/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch01_Elliptic.IsW2pSobolev
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.ConstantOperator
public import ReactionDiffusionLib.Krylov.Internal.Ch02.W12pBasic
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# The Banach space `W^2_p(ℝ^d)` and the operators `L − λ` with constant coefficients

Krylov, GSM 96, Definitions 1.3.1–1.3.2 (pp. 8–9) and Theorem 4.3.8(ii) (p. 109). As for
`W^{1,2}_p` in `Internal/Ch04b/SpaceP.lean`, the space `W^2_p(ℝ^d)`, `1 ≤ p < ∞`, is realised as
the real subspace `ESub d p` of the product `L_p^{1+d+d²}` of the tuples `(u, u_x, u_xx)`
satisfying `IsW2pSobolev`; it is closed, hence complete. For a constant matrix `A` the operator
`(u, u_x, u_xx) ↦ a^{ij} u_{x^i x^j} − λu` is a bounded real-linear map `opE` into `L_p(ℝ^d)`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov.Ch04c

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

variable {d : ℕ}

/-! ### The class `C^2(ℝ^d)` -/

theorem isC2Witness_zero : IsC2Witness (0 : (Fin d → ℝ) → ℂ) 0 0 :=
  ⟨fun _ _ => hasDerivAt_const _ _, fun _ _ _ => hasDerivAt_const _ _, continuous_const,
    fun _ => continuous_const, fun _ _ => continuous_const, ⟨0, fun _ => by simp⟩,
    fun _ => ⟨0, fun _ => by simp⟩, fun _ _ => ⟨0, fun _ => by simp⟩⟩

theorem bdd_add {f g : (Fin d → ℝ) → ℂ} (hf : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C)
    (hg : ∃ C : ℝ, ∀ x, ‖g x‖ ≤ C) : ∃ C : ℝ, ∀ x, ‖(f + g) x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  exact ⟨C + D, fun x => (norm_add_le _ _).trans (add_le_add (hC x) (hD x))⟩

theorem bdd_smul {f : (Fin d → ℝ) → ℂ} (hf : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) (c : ℂ) :
    ∃ C : ℝ, ∀ x, ‖(c • f) x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨‖c‖ * C, fun x => ?_⟩
  rw [Pi.smul_apply, norm_smul]
  exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg c)

theorem isC2Witness_add {v w : (Fin d → ℝ) → ℂ} {vx wx : Fin d → (Fin d → ℝ) → ℂ}
    {vxx wxx : Fin d → Fin d → (Fin d → ℝ) → ℂ} (hv : IsC2Witness v vx vxx)
    (hw : IsC2Witness w wx wxx) : IsC2Witness (v + w) (vx + wx) (vxx + wxx) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hv
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩ := hw
  exact ⟨fun i x => (h1 i x).add (k1 i x), fun i j x => (h2 i j x).add (k2 i j x), h3.add k3,
    fun i => (h4 i).add (k4 i), fun i j => (h5 i j).add (k5 i j), bdd_add h6 k6,
    fun i => bdd_add (h7 i) (k7 i), fun i j => bdd_add (h8 i j) (k8 i j)⟩

theorem isC2Witness_const_smul {v : (Fin d → ℝ) → ℂ} {vx : Fin d → (Fin d → ℝ) → ℂ}
    {vxx : Fin d → Fin d → (Fin d → ℝ) → ℂ} (hv : IsC2Witness v vx vxx) (c : ℂ) :
    IsC2Witness (c • v) (c • vx) (c • vxx) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hv
  exact ⟨fun i x => (h1 i x).const_smul c, fun i j x => (h2 i j x).const_smul c,
    h3.const_smul c, fun i => (h4 i).const_smul c, fun i j => (h5 i j).const_smul c,
    bdd_smul h6 c, fun i => bdd_smul (h7 i) c, fun i j => bdd_smul (h8 i j) c⟩

/-! ### The space `W^2_p(ℝ^d)` -/

theorem isW2pSobolev_zero (p : ℝ≥0∞) : IsW2pSobolev p (0 : (Fin d → ℝ) → ℂ) 0 0 :=
  ⟨MemLp.zero, fun _ => MemLp.zero, fun _ _ => MemLp.zero, fun _ => 0, fun _ => 0, fun _ => 0,
    fun _ => isC2Witness_zero, fun _ => ⟨MemLp.zero, fun _ => MemLp.zero, fun _ _ => MemLp.zero⟩,
    by simp, fun _ => by simp, fun _ _ => by simp⟩

theorem isW2pSobolev_add {p : ℝ≥0∞} {u w : (Fin d → ℝ) → ℂ} {ux wx : Fin d → (Fin d → ℝ) → ℂ}
    {uxx wxx : Fin d → Fin d → (Fin d → ℝ) → ℂ} (hu : IsW2pSobolev p u ux uxx)
    (hw : IsW2pSobolev p w wx wxx) : IsW2pSobolev p (u + w) (ux + wx) (uxx + wxx) := by
  obtain ⟨hu1, hu2, hu3, v, vx, vxx, hv, hvL, hc1, hc2, hc3⟩ := hu
  obtain ⟨hw1, hw2, hw3, v', vx', vxx', hv', hvL', hd1, hd2, hd3⟩ := hw
  exact ⟨hu1.add hw1, fun i => (hu2 i).add (hw2 i), fun i j => (hu3 i j).add (hw3 i j),
    fun n => v n + v' n, fun n => vx n + vx' n, fun n => vxx n + vxx' n,
    fun n => isC2Witness_add (hv n) (hv' n),
    fun n => ⟨(hvL n).1.add (hvL' n).1, fun i => ((hvL n).2.1 i).add ((hvL' n).2.1 i),
      fun i j => ((hvL n).2.2 i j).add ((hvL' n).2.2 i j)⟩,
    tendsto_eLpNorm_add_sub_add hc1 hd1, fun i => tendsto_eLpNorm_add_sub_add (hc2 i) (hd2 i),
    fun i j => tendsto_eLpNorm_add_sub_add (hc3 i j) (hd3 i j)⟩

theorem isW2pSobolev_const_smul {p : ℝ≥0∞} {u : (Fin d → ℝ) → ℂ}
    {ux : Fin d → (Fin d → ℝ) → ℂ} {uxx : Fin d → Fin d → (Fin d → ℝ) → ℂ}
    (hu : IsW2pSobolev p u ux uxx) (c : ℂ) : IsW2pSobolev p (c • u) (c • ux) (c • uxx) := by
  obtain ⟨hu1, hu2, hu3, v, vx, vxx, hv, hvL, hc1, hc2, hc3⟩ := hu
  exact ⟨hu1.const_smul c, fun i => (hu2 i).const_smul c, fun i j => (hu3 i j).const_smul c,
    fun n => c • v n, fun n => c • vx n, fun n => c • vxx n,
    fun n => isC2Witness_const_smul (hv n) c,
    fun n => ⟨(hvL n).1.const_smul c, fun i => ((hvL n).2.1 i).const_smul c,
      fun i j => ((hvL n).2.2 i j).const_smul c⟩,
    tendsto_eLpNorm_smul_sub_smul hc1 c, fun i => tendsto_eLpNorm_smul_sub_smul (hc2 i) c,
    fun i j => tendsto_eLpNorm_smul_sub_smul (hc3 i j) c⟩

theorem isW2pSobolev_sub {p : ℝ≥0∞} {u w : (Fin d → ℝ) → ℂ} {ux wx : Fin d → (Fin d → ℝ) → ℂ}
    {uxx wxx : Fin d → Fin d → (Fin d → ℝ) → ℂ} (hu : IsW2pSobolev p u ux uxx)
    (hw : IsW2pSobolev p w wx wxx) : IsW2pSobolev p (u - w) (ux - wx) (uxx - wxx) := by
  simpa [sub_eq_add_neg] using isW2pSobolev_add hu (isW2pSobolev_const_smul hw (-1))

/-- `W^2_p(ℝ^d)` membership only depends on the a.e. classes. -/
theorem isW2pSobolev_congr_ae {p : ℝ≥0∞} {u u' : (Fin d → ℝ) → ℂ}
    {ux ux' : Fin d → (Fin d → ℝ) → ℂ} {uxx uxx' : Fin d → Fin d → (Fin d → ℝ) → ℂ}
    (hu : IsW2pSobolev p u ux uxx) (h1 : u =ᵐ[volume] u') (h2 : ∀ i, ux i =ᵐ[volume] ux' i)
    (h3 : ∀ i j, uxx i j =ᵐ[volume] uxx' i j) : IsW2pSobolev p u' ux' uxx' := by
  obtain ⟨hu1, hu2, hu3, v, vx, vxx, hv, hvL, hc1, hc2, hc3⟩ := hu
  have e : ∀ {f F F' : (Fin d → ℝ) → ℂ}, F =ᵐ[volume] F' →
      eLpNorm (f - F) p volume = eLpNorm (f - F') p volume :=
    fun h => eLpNorm_congr_ae (h.mono fun z hz => by simp [hz])
  exact ⟨hu1.ae_eq h1, fun i => (hu2 i).ae_eq (h2 i), fun i j => (hu3 i j).ae_eq (h3 i j),
    v, vx, vxx, hv, hvL, by simpa [e h1] using hc1, fun i => by simpa [e (h2 i)] using hc2 i,
    fun i j => by simpa [e (h3 i j)] using hc3 i j⟩

/-- The norm of `W^2_p(ℝ^d)` on a tuple `(u, u_x, u_xx)`. -/
noncomputable def w2pNorm (p : ℝ≥0∞) (u : (Fin d → ℝ) → ℂ) (ux : Fin d → (Fin d → ℝ) → ℂ)
    (uxx : Fin d → Fin d → (Fin d → ℝ) → ℂ) : ℝ≥0∞ :=
  eLpNorm u p volume + ∑ i, eLpNorm (ux i) p volume + ∑ i, ∑ j, eLpNorm (uxx i j) p volume

theorem le_w2pNorm {p : ℝ≥0∞} {u : (Fin d → ℝ) → ℂ} {ux : Fin d → (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → (Fin d → ℝ) → ℂ} :
    eLpNorm u p volume ≤ w2pNorm p u ux uxx ∧ (∀ i, eLpNorm (ux i) p volume ≤ w2pNorm p u ux uxx)
      ∧ ∀ i j, eLpNorm (uxx i j) p volume ≤ w2pNorm p u ux uxx := by
  refine ⟨le_add_right le_self_add, fun i => ?_, fun i j => ?_⟩
  · exact (Finset.single_le_sum (f := fun i => eLpNorm (ux i) p volume) (fun _ _ => zero_le)
      (Finset.mem_univ i)).trans (le_add_right le_add_self)
  · exact ((Finset.single_le_sum (f := fun j => eLpNorm (uxx i j) p volume) (fun _ _ => zero_le)
      (Finset.mem_univ j)).trans (Finset.single_le_sum
        (f := fun i => ∑ j, eLpNorm (uxx i j) p volume) (fun _ _ => zero_le)
        (Finset.mem_univ i))).trans le_add_self

theorem eLpNorm_sub_le_add {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (f g h : X → ℂ) :
    eLpNorm (f - h) p μ ≤ eLpNorm (f - g) p μ + eLpNorm (g - h) p μ := by
  rw [← sub_add_sub_cancel f g h]
  exact eLpNorm_add_le hp1

/-- **Closedness of `W^2_p(ℝ^d)`**: an `L_p` limit of elements of `W^2_p(ℝ^d)`, with all their
derivatives, is in `W^2_p(ℝ^d)`. -/
theorem isW2pSobolev_of_tendsto {p : ℝ≥0∞} (hp1 : 1 ≤ p) {u : (Fin d → ℝ) → ℂ}
    {ux : Fin d → (Fin d → ℝ) → ℂ} {uxx : Fin d → Fin d → (Fin d → ℝ) → ℂ}
    {un : ℕ → (Fin d → ℝ) → ℂ} {uxn : ℕ → Fin d → (Fin d → ℝ) → ℂ}
    {uxxn : ℕ → Fin d → Fin d → (Fin d → ℝ) → ℂ}
    (hn : ∀ n, IsW2pSobolev p (un n) (uxn n) (uxxn n)) (h1 : MemLp u p volume)
    (h2 : ∀ i, MemLp (ux i) p volume) (h3 : ∀ i j, MemLp (uxx i j) p volume)
    (c1 : Tendsto (fun n => eLpNorm (un n - u) p volume) atTop (𝓝 0))
    (c2 : ∀ i, Tendsto (fun n => eLpNorm (uxn n i - ux i) p volume) atTop (𝓝 0))
    (c3 : ∀ i j, Tendsto (fun n => eLpNorm (uxxn n i j - uxx i j) p volume) atTop (𝓝 0)) :
    IsW2pSobolev p u ux uxx := by
  choose _ _ _ W Wx Wxx hW hWL k1 k2 k3 using hn
  have hE : ∀ n, Tendsto (fun k => w2pNorm p (W n k - un n) (Wx n k - uxn n)
      (Wxx n k - uxxn n)) atTop (𝓝 0) := fun n => by
    have a2 : Tendsto (fun k => ∑ i, eLpNorm ((Wx n k - uxn n) i) p volume) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun i _ => k2 n i
    have a3 : Tendsto (fun k => ∑ i, ∑ j, eLpNorm ((Wxx n k - uxxn n) i j) p volume) atTop
        (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun i _ =>
        tendsto_finsetSum Finset.univ fun j _ => k3 n i j
    simpa [w2pNorm] using ((k1 n).add a2).add a3
  have hk : ∀ n, ∃ k, w2pNorm p (W n k - un n) (Wx n k - uxn n) (Wxx n k - uxxn n) ≤
      ENNReal.ofReal (1 / ((n : ℝ) + 1)) := fun n =>
    ((ENNReal.tendsto_nhds_zero.1 (hE n)) _ (by
      simp only [one_div, gt_iff_lt, ENNReal.ofReal_pos, inv_pos]; positivity)).exists
  choose k hk using hk
  have hε : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  have sq : ∀ {e c : ℕ → ℝ≥0∞}, Tendsto c atTop (𝓝 0) →
      (∀ n, e n ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) + c n) → Tendsto e atTop (𝓝 0) :=
    fun hc he => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hε.add hc) (fun _ => zero_le) he
  have L := fun n => le_w2pNorm (p := p) (u := W n (k n) - un n) (ux := Wx n (k n) - uxn n)
    (uxx := Wxx n (k n) - uxxn n)
  refine ⟨h1, h2, h3, fun n => W n (k n), fun n => Wx n (k n), fun n => Wxx n (k n),
    fun n => hW n (k n), fun n => hWL n (k n), sq c1 fun n => ?_, fun i => sq (c2 i) fun n => ?_,
    fun i j => sq (c3 i j) fun n => ?_⟩
  · exact (eLpNorm_sub_le_add hp1 _ (un n) _).trans (add_le_add_left ((L n).1.trans (hk n)) _)
  · exact (eLpNorm_sub_le_add hp1 _ (uxn n i) _).trans
      (add_le_add_left (((L n).2.1 i).trans (hk n)) _)
  · exact (eLpNorm_sub_le_add hp1 _ (uxxn n i j) _).trans
      (add_le_add_left (((L n).2.2 i j).trans (hk n)) _)

/-! ### The Banach space -/

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- `L_p(ℝ^d)`. -/
abbrev LpE (d : ℕ) (p : ℝ≥0∞) : Type := Lp ℂ p (volume : Measure (Fin d → ℝ))

/-- The product `L_p^{1+d+d²}` of the tuples `(u, u_x, u_xx)`. -/
abbrev EAmb (d : ℕ) (p : ℝ≥0∞) : Type :=
  LpE d p × (Fin d → LpE d p) × (Fin d → Fin d → LpE d p)

/-- The tuple `x = (u, u_x, u_xx)` is an element of `W^2_p(ℝ^d)` with its Sobolev derivatives. -/
def IsW2Tuple (x : EAmb d p) : Prop :=
  IsW2pSobolev p (x.1 : (Fin d → ℝ) → ℂ) (fun i => (x.2.1 i : (Fin d → ℝ) → ℂ))
    (fun i j => (x.2.2 i j : (Fin d → ℝ) → ℂ))

omit [Fact (1 ≤ p)] in
theorem coeFn_smul_realE (c : ℝ) (F : LpE d p) :
    (c : ℂ) • (F : (Fin d → ℝ) → ℂ) =ᵐ[volume] ⇑(c • F) := by
  filter_upwards [Lp.coeFn_smul c F] with z hz
  rw [hz]
  simp [Complex.real_smul]

/-- **`W^2_p(ℝ^d)`** as a real subspace of `L_p^{1+d+d²}`. -/
noncomputable def ESub (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : Submodule ℝ (EAmb d p) where
  carrier := {x | IsW2Tuple x}
  zero_mem' := isW2pSobolev_congr_ae (isW2pSobolev_zero p) (Lp.coeFn_zero _ _ _).symm
    (fun _ => (Lp.coeFn_zero _ _ _).symm) (fun _ _ => (Lp.coeFn_zero _ _ _).symm)
  add_mem' := fun {x y} hx hy => isW2pSobolev_congr_ae (isW2pSobolev_add hx hy)
    (Lp.coeFn_add x.1 y.1).symm (fun i => (Lp.coeFn_add (x.2.1 i) (y.2.1 i)).symm)
    (fun i j => (Lp.coeFn_add (x.2.2 i j) (y.2.2 i j)).symm)
  smul_mem' := fun c x hx => isW2pSobolev_congr_ae (isW2pSobolev_const_smul hx (c : ℂ))
    (coeFn_smul_realE c x.1) (fun i => coeFn_smul_realE c (x.2.1 i))
    (fun i j => coeFn_smul_realE c (x.2.2 i j))

theorem tendsto_eLpNorm_of_tendstoE {F : ℕ → LpE d p} {G : LpE d p}
    (h : Tendsto F atTop (𝓝 G)) :
    Tendsto (fun n => eLpNorm (⇑(F n) - ⇑G) p volume) atTop (𝓝 0) :=
  (Lp.tendsto_Lp_iff_tendsto_eLpNorm' F G).1 h

/-- `W^2_p(ℝ^d)` is closed in `L_p^{1+d+d²}`. -/
theorem isClosed_ESub : IsClosed (ESub d p : Set (EAmb d p)) := by
  refine isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨xs, hxs, hlim⟩ := mem_closure_iff_seq_limit.1 hx
  have c1 := tendsto_eLpNorm_of_tendstoE ((continuous_fst.tendsto x).comp hlim)
  have t2 := ((continuous_fst.comp continuous_snd).tendsto x).comp hlim
  have t3 := ((continuous_snd.comp continuous_snd).tendsto x).comp hlim
  have c2 := fun i => tendsto_eLpNorm_of_tendstoE (tendsto_pi_nhds.1 t2 i)
  have c3 := fun i j => tendsto_eLpNorm_of_tendstoE
    (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t3 i) j)
  exact isW2pSobolev_of_tendsto Fact.out (fun n => hxs n) (Lp.memLp _) (fun i => Lp.memLp _)
    (fun i j => Lp.memLp _) c1 c2 c3

theorem completeSpace_ESub : CompleteSpace (ESub d p) :=
  isClosed_ESub.completeSpace_coe

/-! ### The operator `Lu − λu` -/

/-- `a^{ij} u_{x^i x^j} − λu` for a tuple `x = (u, u_x, u_xx)`. -/
noncomputable def ellExpr (A : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) (x : EAmb d p) :
    (Fin d → ℝ) → ℂ := fun y =>
  constOp A (fun i j => (x.2.2 i j : (Fin d → ℝ) → ℂ)) y - (lam : ℂ) * (x.1 : _ → ℂ) y

omit [Fact (1 ≤ p)] in
theorem eLpNorm_le_ofReal_normE {F : LpE d p} {r : ℝ} (h : ‖F‖ ≤ r) :
    eLpNorm (F : (Fin d → ℝ) → ℂ) p volume ≤ ENNReal.ofReal r := by
  rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top F), ← Lp.norm_def]
  exact ENNReal.ofReal_le_ofReal h

/-- The operator constant. -/
noncomputable def opConst (A : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) : ℝ≥0∞ :=
  ∑ i, ∑ j, ‖(A i j : ℂ)‖ₑ + ‖(lam : ℂ)‖ₑ

theorem eLpNorm_ellExpr_le (A : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) (x : EAmb d p) :
    eLpNorm (ellExpr A lam x) p volume ≤ opConst A lam * ENNReal.ofReal ‖x‖ := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have n1 : ‖x.1‖ ≤ ‖x‖ := norm_fst_le x
  have n3 : ∀ i j, ‖x.2.2 i j‖ ≤ ‖x‖ := fun i j =>
    (norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans
      ((norm_snd_le _).trans (norm_snd_le x)))
  have e : ellExpr A lam x = (∑ i, ∑ j, (A i j : ℂ) • ⇑(x.2.2 i j)) - (lam : ℂ) • ⇑x.1 := by
    funext y
    simp [ellExpr, constOp, Finset.sum_apply]
  rw [e]
  refine (eLpNorm_sub_le hp1).trans ?_
  rw [eLpNorm_const_smul, opConst, add_mul, Finset.sum_mul]
  refine add_le_add ((eLpNorm_sum_le hp1).trans (Finset.sum_le_sum fun i _ => ?_))
    (mul_le_mul_right (eLpNorm_le_ofReal_normE n1) _)
  rw [Finset.sum_mul]
  refine (eLpNorm_sum_le hp1).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [eLpNorm_const_smul]
  exact mul_le_mul_right (eLpNorm_le_ofReal_normE (n3 i j)) _

theorem opConst_ne_top (A : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) : opConst A lam ≠ ∞ := by
  unfold opConst
  exact ENNReal.add_ne_top.2 ⟨ENNReal.sum_ne_top.2 fun i _ => ENNReal.sum_ne_top.2 fun j _ =>
    eNorm_ne_top, eNorm_ne_top⟩

theorem memLp_ellExpr (A : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) (x : EAmb d p) :
    MemLp (ellExpr A lam x) p volume := by
  exact lt_of_le_of_lt (eLpNorm_ellExpr_le A lam x)
    (ENNReal.mul_lt_top (opConst_ne_top A lam).lt_top ENNReal.ofReal_lt_top)

omit [Fact (1 ≤ p)] in
theorem ellExpr_add (A : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) (x y : EAmb d p) :
    ellExpr A lam (x + y) =ᵐ[volume] ellExpr A lam x + ellExpr A lam y := by
  have h3 := ae_all_iff.2 fun i => ae_all_iff.2 fun j => Lp.coeFn_add (x.2.2 i j) (y.2.2 i j)
  filter_upwards [Lp.coeFn_add x.1 y.1, h3] with z h1 h3
  have hm : constOp A (fun i j => ((x + y).2.2 i j : _ → ℂ)) z =
      constOp A (fun i j => (x.2.2 i j : _ → ℂ)) z +
        constOp A (fun i j => (y.2.2 i j : _ → ℂ)) z := by
    unfold constOp
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_add]
    congr 1
    exact h3 i j
  simp only [ellExpr, Pi.add_apply, hm]
  rw [show (x + y).1 = x.1 + y.1 from rfl, h1]
  simp only [Pi.add_apply]
  ring

omit [Fact (1 ≤ p)] in
theorem ellExpr_smul (A : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) (c : ℝ) (x : EAmb d p) :
    ellExpr A lam (c • x) =ᵐ[volume] (c : ℂ) • ellExpr A lam x := by
  have h3 := ae_all_iff.2 fun i => ae_all_iff.2 fun j => Lp.coeFn_smul c (x.2.2 i j)
  filter_upwards [Lp.coeFn_smul c x.1, h3] with z h1 h3
  have hm : constOp A (fun i j => ((c • x).2.2 i j : _ → ℂ)) z =
      (c : ℂ) * constOp A (fun i j => (x.2.2 i j : _ → ℂ)) z := by
    unfold constOp
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ * (⇑(c • x.2.2 i j)) z = _
    rw [h3 i j, Pi.smul_apply, Complex.real_smul]
    ring
  simp only [ellExpr, Pi.smul_apply, hm, smul_eq_mul]
  rw [show (c • x).1 = c • x.1 from rfl, h1]
  simp only [Pi.smul_apply, Complex.real_smul]
  ring

/-- **The operator `Lu − λu`** as a bounded real-linear map `L_p^{1+d+d²} → L_p`. -/
noncomputable def opLE (A : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) : EAmb d p →L[ℝ] LpE d p :=
  LinearMap.mkContinuous
    { toFun := fun x => (memLp_ellExpr A lam x).toLp _
      map_add' := fun x y => by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_ellExpr A lam (x + y)),
          Lp.coeFn_add ((memLp_ellExpr A lam x).toLp _) ((memLp_ellExpr A lam y).toLp _),
          MemLp.coeFn_toLp (memLp_ellExpr A lam x), MemLp.coeFn_toLp (memLp_ellExpr A lam y),
          ellExpr_add A lam x y] with z h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
      map_smul' := fun c x => by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_ellExpr A lam (c • x)),
          Lp.coeFn_smul c ((memLp_ellExpr A lam x).toLp _),
          MemLp.coeFn_toLp (memLp_ellExpr A lam x), ellExpr_smul A lam c x]
          with z h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, Complex.real_smul,
          smul_eq_mul] }
    (opConst A lam).toReal fun x => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_toLp]
      refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (opConst_ne_top A lam) ENNReal.ofReal_ne_top)
        (eLpNorm_ellExpr_le A lam x)).trans_eq ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _)]

theorem coeFn_opLE (A : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) (x : EAmb d p) :
    ⇑(opLE A lam x) =ᵐ[volume] ellExpr A lam x :=
  MemLp.coeFn_toLp (memLp_ellExpr A lam x)

/-- `L − λ` on `W^2_p(ℝ^d)`. -/
noncomputable def opE (A : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) : ESub d p →L[ℝ] LpE d p :=
  (opLE A lam).comp (ESub d p).subtypeL

end ReactionDiffusionLib.Krylov.Ch04c

end
