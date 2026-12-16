/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch02.SolvEst
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# The Banach space `W^{1,2}_2(ℝ^{d+1}_T)` and the operators `∂_t + L − λ`

Krylov, GSM 96, Definition 2.2.1 (p. 51): "the space provided with the norm (1) becomes a
Banach space". Here `W^{1,2}_2(ℝ^{d+1}_T)` is realised as the real subspace `W12Sub d T` of the
product `L_2^{1+1+d+d²}` of the tuples `(u, u_t, u_x, u_xx)` satisfying `IsW12pSobolev`; it is
closed (`isClosed_W12Sub`), hence complete. The product norm is equivalent to the norm (1).
The operator `(u, u_t, u_x, u_xx) ↦ u_t + a^{ij} u_{x^i x^j} − λu` is a bounded real-linear map
`opL` into `L_2(ℝ^{d+1}_T)`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

variable {d : ℕ}

/-- Closedness of `W^{1,2}_p(Ω)`: a limit in the norm (1) of elements of `W^{1,2}_2(Ω)` is in
`W^{1,2}_2(Ω)`. -/
theorem IsW12pSobolev.of_tendsto {Ω : Set (ℝ × (Fin d → ℝ))} {u ut : ℝ × (Fin d → ℝ) → ℂ}
    {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ} {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {un utn : ℕ → ℝ × (Fin d → ℝ) → ℂ} {uxn : ℕ → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxxn : ℕ → Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hn : ∀ n, IsW12pSobolev 2 Ω (un n) (utn n) (uxn n) (uxxn n))
    (h1 : MemLp u 2 (volume.restrict Ω)) (h2 : MemLp ut 2 (volume.restrict Ω))
    (h3 : ∀ i, MemLp (ux i) 2 (volume.restrict Ω))
    (h4 : ∀ i j, MemLp (uxx i j) 2 (volume.restrict Ω))
    (hlim : Tendsto (fun n => w12pNorm 2 Ω (un n - u) (utn n - ut) (uxn n - ux) (uxxn n - uxx))
      atTop (𝓝 0)) :
    IsW12pSobolev 2 Ω u ut ux uxx := by
  have hp1 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have happ := fun n => (hn n).exists_C0_seq hp1 (by norm_num)
  choose W Wt Wx Wxx hW _ hWL hWt using happ
  have hk : ∀ n, ∃ k, w12pNorm 2 Ω (W n k - un n) (Wt n k - utn n) (Wx n k - uxn n)
      (Wxx n k - uxxn n) ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := fun n =>
    ((ENNReal.tendsto_nhds_zero.1 (hWt n)) _ (by
      simp only [one_div, gt_iff_lt, ENNReal.ofReal_pos, inv_pos]; positivity)).exists
  choose k hk using hk
  set D : ℕ → ℝ≥0∞ := fun n => w12pNorm 2 Ω (W n (k n) - u) (Wt n (k n) - ut)
    (Wx n (k n) - ux) (Wxx n (k n) - uxx)
  have hε : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  have hD : Tendsto D atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hε.add hlim) (fun _ => zero_le) fun n => ?_
    exact (w12pNorm_sub_le hp1 Ω _ _ (un n) (utn n) _ _ _ (uxn n) _ _ (uxxn n) _).trans
      (add_le_add (by simpa using hk n) le_rfl)
  have sq : ∀ {e : ℕ → ℝ≥0∞}, (∀ n, e n ≤ D n) → Tendsto e atTop (𝓝 0) := fun he =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hD (fun _ => zero_le) he
  refine ⟨h1, h2, h3, h4, fun n => W n (k n), fun n => Wt n (k n), fun n => Wx n (k n),
    fun n => Wxx n (k n), fun n => hW n (k n), fun n => hWL n (k n), sq fun n => ?_,
    sq fun n => ?_, fun i => sq fun n => ?_, fun i j => sq fun n => ?_⟩
  · exact (le_w12pNorm (p := 2) (Ω := Ω) (u := W n (k n) - u) (ut := Wt n (k n) - ut)
      (ux := Wx n (k n) - ux) (uxx := Wxx n (k n) - uxx)).1
  · exact (le_w12pNorm (p := 2) (Ω := Ω) (u := W n (k n) - u) (ut := Wt n (k n) - ut)
      (ux := Wx n (k n) - ux) (uxx := Wxx n (k n) - uxx)).2.1
  · exact (le_w12pNorm (p := 2) (Ω := Ω) (u := W n (k n) - u) (ut := Wt n (k n) - ut)
      (ux := Wx n (k n) - ux) (uxx := Wxx n (k n) - uxx)).2.2.1 i
  · exact (le_w12pNorm (p := 2) (Ω := Ω) (u := W n (k n) - u) (ut := Wt n (k n) - ut)
      (ux := Wx n (k n) - ux) (uxx := Wxx n (k n) - uxx)).2.2.2 i j

variable {T : WithBot ℝ}

/-- `L_2(ℝ^{d+1}_T)`. -/
abbrev L2T (d : ℕ) (T : WithBot ℝ) : Type := Lp ℂ 2 (volume.restrict (halfSpace d T))

/-- The product `L_2^{1+1+d+d²}` of the tuples `(u, u_t, u_x, u_xx)`. -/
abbrev W12Amb (d : ℕ) (T : WithBot ℝ) : Type :=
  L2T d T × L2T d T × (Fin d → L2T d T) × (Fin d → Fin d → L2T d T)

/-- The tuple `x = (u, u_t, u_x, u_xx)` is an element of `W^{1,2}_2(ℝ^{d+1}_T)` with its Sobolev
derivatives. -/
def IsW12Tuple (x : W12Amb d T) : Prop :=
  IsW12pSobolev 2 (halfSpace d T) (x.1 : ℝ × (Fin d → ℝ) → ℂ) (x.2.1 : ℝ × (Fin d → ℝ) → ℂ)
    (fun i => (x.2.2.1 i : ℝ × (Fin d → ℝ) → ℂ)) (fun i j => (x.2.2.2 i j : ℝ × (Fin d → ℝ) → ℂ))

theorem coeFn_smul_real (c : ℝ) (F : L2T d T) :
    (c : ℂ) • (F : ℝ × (Fin d → ℝ) → ℂ) =ᵐ[volume.restrict (halfSpace d T)] ⇑(c • F) := by
  filter_upwards [Lp.coeFn_smul c F] with z hz
  rw [hz]
  simp [Complex.real_smul]

/-- **`W^{1,2}_2(ℝ^{d+1}_T)`** as a real subspace of `L_2^{1+1+d+d²}`. -/
noncomputable def W12Sub (d : ℕ) (T : WithBot ℝ) : Submodule ℝ (W12Amb d T) where
  carrier := {x | IsW12Tuple x}
  zero_mem' := (IsW12pSobolev.zero 2 _).congr_ae (Lp.coeFn_zero _ _ _).symm
    (Lp.coeFn_zero _ _ _).symm (fun _ => (Lp.coeFn_zero _ _ _).symm)
    (fun _ _ => (Lp.coeFn_zero _ _ _).symm)
  add_mem' := fun {x y} hx hy => (IsW12pSobolev.add hx hy).congr_ae
    (Lp.coeFn_add x.1 y.1).symm (Lp.coeFn_add x.2.1 y.2.1).symm
    (fun i => (Lp.coeFn_add (x.2.2.1 i) (y.2.2.1 i)).symm)
    (fun i j => (Lp.coeFn_add (x.2.2.2 i j) (y.2.2.2 i j)).symm)
  smul_mem' := fun c x hx => (IsW12pSobolev.const_smul hx (c : ℂ)).congr_ae
    (coeFn_smul_real c x.1) (coeFn_smul_real c x.2.1) (fun i => coeFn_smul_real c (x.2.2.1 i))
    (fun i j => coeFn_smul_real c (x.2.2.2 i j))

theorem tendsto_eLpNorm_of_tendsto {F : ℕ → L2T d T} {G : L2T d T}
    (h : Tendsto F atTop (𝓝 G)) :
    Tendsto (fun n => eLpNorm (⇑(F n) - ⇑G) 2 (volume.restrict (halfSpace d T))) atTop (𝓝 0) :=
  (Lp.tendsto_Lp_iff_tendsto_eLpNorm' F G).1 h

/-- `W^{1,2}_2(ℝ^{d+1}_T)` is closed in `L_2^{1+1+d+d²}`. -/
theorem isClosed_W12Sub : IsClosed (W12Sub d T : Set (W12Amb d T)) := by
  refine isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨xs, hxs, hlim⟩ := mem_closure_iff_seq_limit.1 hx
  have c1 := tendsto_eLpNorm_of_tendsto ((continuous_fst.tendsto x).comp hlim)
  have c2 := tendsto_eLpNorm_of_tendsto (((continuous_fst.comp continuous_snd).tendsto x).comp hlim)
  have t3 := ((continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto x).comp hlim
  have t4 := ((continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto x).comp hlim
  have c3 := fun i => tendsto_eLpNorm_of_tendsto (tendsto_pi_nhds.1 t3 i)
  have c4 := fun i j => tendsto_eLpNorm_of_tendsto
    (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t4 i) j)
  refine IsW12pSobolev.of_tendsto (fun n => hxs n) (Lp.memLp _) (Lp.memLp _)
    (fun i => Lp.memLp _) (fun i j => Lp.memLp _) ?_
  have := ((c1.add c2).add (tendsto_finsetSum Finset.univ fun i _ => c3 i)).add
    (tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ => c4 i j)
  simpa [w12pNorm] using this

theorem completeSpace_W12Sub : CompleteSpace (W12Sub d T) :=
  isClosed_W12Sub.completeSpace_coe

/-! ### The operator `u_t + Lu − λu` -/

/-- `u_t + a^{ij} u_{x^i x^j} − λu` for a tuple `x = (u, u_t, u_x, u_xx)`. -/
noncomputable def heatExpr (b : ℝ → Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) (x : W12Amb d T) :
    ℝ × (Fin d → ℝ) → ℂ := fun z =>
  (x.2.1 : ℝ × (Fin d → ℝ) → ℂ) z +
    modelOp b (fun i j => (x.2.2.2 i j : ℝ × (Fin d → ℝ) → ℂ)) z - (lam : ℂ) * (x.1 : _ → ℂ) z

theorem eLpNorm_le_ofReal_norm {F : L2T d T} {r : ℝ} (h : ‖F‖ ≤ r) :
    eLpNorm (F : ℝ × (Fin d → ℝ) → ℂ) 2 (volume.restrict (halfSpace d T)) ≤ ENNReal.ofReal r := by
  rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top F), ← Lp.norm_def]
  exact ENNReal.ofReal_le_ofReal h

/-- The norm (1) is bounded by the product norm. -/
theorem w12pNorm_le_norm (x : W12Amb d T) :
    w12pNorm 2 (halfSpace d T) (x.1 : ℝ × (Fin d → ℝ) → ℂ) (x.2.1 : ℝ × (Fin d → ℝ) → ℂ)
      (fun i => (x.2.2.1 i : ℝ × (Fin d → ℝ) → ℂ))
      (fun i j => (x.2.2.2 i j : ℝ × (Fin d → ℝ) → ℂ)) ≤
      (2 + d + d * d : ℝ≥0∞) * ENNReal.ofReal ‖x‖ := by
  have n1 : ‖x.1‖ ≤ ‖x‖ := norm_fst_le x
  have n2 : ‖x.2.1‖ ≤ ‖x‖ := (norm_fst_le _).trans (norm_snd_le x)
  have n3 : ∀ i, ‖x.2.2.1 i‖ ≤ ‖x‖ := fun i =>
    (norm_le_pi_norm _ i).trans ((norm_fst_le _).trans ((norm_snd_le _).trans (norm_snd_le x)))
  have n4 : ∀ i j, ‖x.2.2.2 i j‖ ≤ ‖x‖ := fun i j =>
    (norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans
      ((norm_snd_le _).trans ((norm_snd_le _).trans (norm_snd_le x))))
  unfold w12pNorm
  calc _ ≤ ENNReal.ofReal ‖x‖ + ENNReal.ofReal ‖x‖ + ∑ _i : Fin d, ENNReal.ofReal ‖x‖ +
        ∑ _i : Fin d, ∑ _j : Fin d, ENNReal.ofReal ‖x‖ := by
        gcongr with i _ i _ j _
        exacts [eLpNorm_le_ofReal_norm n1, eLpNorm_le_ofReal_norm n2,
          eLpNorm_le_ofReal_norm (n3 i), eLpNorm_le_ofReal_norm (n4 i j)]
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

variable {κ : ℝ} {b : ℝ → Matrix (Fin d) (Fin d) ℝ}

theorem memLp_heatExpr (hb : IsCh4Coeff κ b) (hκ : 0 < κ) (lam : ℝ) (x : W12Amb d T) :
    MemLp (heatExpr b lam x) 2 (volume.restrict (halfSpace d T)) := by
  refine lt_of_le_of_lt (eLpNorm_heat_le hb hκ lam (ux := fun i => (x.2.2.1 i : _ → ℂ))
    fun i j => (Lp.memLp (x.2.2.2 i j)).aestronglyMeasurable) ?_
  refine ENNReal.mul_lt_top (by finiteness) ((w12pNorm_le_norm x).trans_lt ?_)
  exact ENNReal.mul_lt_top (by finiteness) ENNReal.ofReal_lt_top

theorem heatExpr_add (lam : ℝ) (x y : W12Amb d T) :
    heatExpr b lam (x + y) =ᵐ[volume.restrict (halfSpace d T)]
      heatExpr b lam x + heatExpr b lam y := by
  have h4 := ae_all_iff.2 fun i => ae_all_iff.2 fun j => Lp.coeFn_add (x.2.2.2 i j) (y.2.2.2 i j)
  filter_upwards [Lp.coeFn_add x.1 y.1, Lp.coeFn_add x.2.1 y.2.1, h4] with z h1 h2 h4
  have hm : modelOp b (fun i j => ((x + y).2.2.2 i j : _ → ℂ)) z =
      modelOp b (fun i j => (x.2.2.2 i j : _ → ℂ)) z +
        modelOp b (fun i j => (y.2.2.2 i j : _ → ℂ)) z := by
    unfold modelOp
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_add]
    congr 1
    exact h4 i j
  simp only [heatExpr, Pi.add_apply, hm]
  rw [show (x + y).1 = x.1 + y.1 from rfl, show (x + y).2.1 = x.2.1 + y.2.1 from rfl, h1, h2]
  simp only [Pi.add_apply]
  ring

theorem heatExpr_smul (lam : ℝ) (c : ℝ) (x : W12Amb d T) :
    heatExpr b lam (c • x) =ᵐ[volume.restrict (halfSpace d T)] (c : ℂ) • heatExpr b lam x := by
  have h4 := ae_all_iff.2 fun i => ae_all_iff.2 fun j => Lp.coeFn_smul c (x.2.2.2 i j)
  filter_upwards [Lp.coeFn_smul c x.1, Lp.coeFn_smul c x.2.1, h4] with z h1 h2 h4
  have hm : modelOp b (fun i j => ((c • x).2.2.2 i j : _ → ℂ)) z =
      (c : ℂ) * modelOp b (fun i j => (x.2.2.2 i j : _ → ℂ)) z := by
    unfold modelOp
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    beta_reduce
    change _ * (⇑(c • x.2.2.2 i j)) z = _
    rw [h4 i j, Pi.smul_apply, Complex.real_smul]
    ring
  simp only [heatExpr, Pi.smul_apply, hm, smul_eq_mul]
  rw [show (c • x).1 = c • x.1 from rfl, show (c • x).2.1 = c • x.2.1 from rfl, h1, h2]
  simp only [Pi.smul_apply, Complex.real_smul]
  ring

/-- **The operator `u_t + Lu − λu`** as a bounded real-linear map `L_2^{1+1+d+d²} → L_2`. -/
noncomputable def opL (hb : IsCh4Coeff κ b) (hκ : 0 < κ) (lam : ℝ) :
    W12Amb d T →L[ℝ] L2T d T :=
  LinearMap.mkContinuous
    { toFun := fun x => (memLp_heatExpr hb hκ lam x).toLp _
      map_add' := fun x y => by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_heatExpr hb hκ lam (x + y)),
          Lp.coeFn_add ((memLp_heatExpr hb hκ lam x).toLp _)
            ((memLp_heatExpr hb hκ lam y).toLp _),
          MemLp.coeFn_toLp (memLp_heatExpr hb hκ lam x),
          MemLp.coeFn_toLp (memLp_heatExpr hb hκ lam y), heatExpr_add lam x y]
          with z h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
      map_smul' := fun c x => by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_heatExpr hb hκ lam (c • x)),
          Lp.coeFn_smul c ((memLp_heatExpr hb hκ lam x).toLp _),
          MemLp.coeFn_toLp (memLp_heatExpr hb hκ lam x), heatExpr_smul lam c x]
          with z h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, Complex.real_smul,
          smul_eq_mul] }
    ((1 + ENNReal.ofReal (κ⁻¹ * d ^ 2) + ‖(lam : ℂ)‖ₑ).toReal * (2 + d + d * d)) fun x => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_toLp]
      have hle := (eLpNorm_heat_le hb hκ lam (ux := fun i => (x.2.2.1 i : _ → ℂ))
        fun i j => (Lp.memLp (x.2.2.2 i j)).aestronglyMeasurable).trans
          (mul_le_mul_right (w12pNorm_le_norm x) _)
      refine (ENNReal.toReal_mono (by finiteness) hle).trans_eq ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _)]
      norm_cast
      ring

theorem coeFn_opL (hb : IsCh4Coeff κ b) (hκ : 0 < κ) (lam : ℝ) (x : W12Amb d T) :
    ⇑(opL hb hκ lam x) =ᵐ[volume.restrict (halfSpace d T)] heatExpr b lam x :=
  MemLp.coeFn_toLp (memLp_heatExpr hb hκ lam x)

end ReactionDiffusionLib.Krylov

end
