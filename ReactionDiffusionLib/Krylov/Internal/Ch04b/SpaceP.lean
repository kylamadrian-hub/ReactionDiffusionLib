/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch04b.Interp

/-!
# The Banach space `W^{1,2}_p(ℝ^{d+1}_T)` and the operators `L + ∂_t − λ`

Krylov, GSM 96, Definition 2.2.1 (p. 51): "the space provided with the norm (1) becomes a
Banach space". As in `Internal/Ch02/SolvSpace.lean` (the case `p = 2`), `W^{1,2}_p(ℝ^{d+1}_T)`,
`1 ≤ p < ∞`, is realised as the real subspace `WSubP d p T` of the product
`L_p^{1+1+d+d²}` of the tuples `(u, u_t, u_x, u_xx)` satisfying `IsW12pSobolev`; it is closed,
hence complete. The operator `(u, u_t, u_x, u_xx) ↦ a^{ij} u_{x^i x^j} + u_t − λu` is a bounded
real-linear map `opLP` into `L_p(ℝ^{d+1}_T)`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov.Ch04b

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

variable {d : ℕ}

/-- Closedness of `W^{1,2}_p(Ω)`, `1 ≤ p < ∞`: a limit in the norm (1) of elements of
`W^{1,2}_p(Ω)` is in `W^{1,2}_p(Ω)`. -/
theorem _root_.ReactionDiffusionLib.Krylov.IsW12pSobolev.of_tendsto_p
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ⊤)
    {Ω : Set (ℝ × (Fin d → ℝ))} {u ut : ℝ × (Fin d → ℝ) → ℂ}
    {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ} {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {un utn : ℕ → ℝ × (Fin d → ℝ) → ℂ} {uxn : ℕ → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxxn : ℕ → Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hn : ∀ n, IsW12pSobolev p Ω (un n) (utn n) (uxn n) (uxxn n))
    (h1 : MemLp u p (volume.restrict Ω)) (h2 : MemLp ut p (volume.restrict Ω))
    (h3 : ∀ i, MemLp (ux i) p (volume.restrict Ω))
    (h4 : ∀ i j, MemLp (uxx i j) p (volume.restrict Ω))
    (hlim : Tendsto (fun n => w12pNorm p Ω (un n - u) (utn n - ut) (uxn n - ux) (uxxn n - uxx))
      atTop (𝓝 0)) :
    IsW12pSobolev p Ω u ut ux uxx := by
  have happ := fun n => (hn n).exists_C0_seq hp1 hpt
  choose W Wt Wx Wxx hW _ hWL hWt using happ
  have hk : ∀ n, ∃ k, w12pNorm p Ω (W n k - un n) (Wt n k - utn n) (Wx n k - uxn n)
      (Wxx n k - uxxn n) ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := fun n =>
    ((ENNReal.tendsto_nhds_zero.1 (hWt n)) _ (by
      simp only [one_div, gt_iff_lt, ENNReal.ofReal_pos, inv_pos]; positivity)).exists
  choose k hk using hk
  set D : ℕ → ℝ≥0∞ := fun n => w12pNorm p Ω (W n (k n) - u) (Wt n (k n) - ut)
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
  · exact (le_w12pNorm (p := p) (Ω := Ω) (u := W n (k n) - u) (ut := Wt n (k n) - ut)
      (ux := Wx n (k n) - ux) (uxx := Wxx n (k n) - uxx)).1
  · exact (le_w12pNorm (p := p) (Ω := Ω) (u := W n (k n) - u) (ut := Wt n (k n) - ut)
      (ux := Wx n (k n) - ux) (uxx := Wxx n (k n) - uxx)).2.1
  · exact (le_w12pNorm (p := p) (Ω := Ω) (u := W n (k n) - u) (ut := Wt n (k n) - ut)
      (ux := Wx n (k n) - ux) (uxx := Wxx n (k n) - uxx)).2.2.1 i
  · exact (le_w12pNorm (p := p) (Ω := Ω) (u := W n (k n) - u) (ut := Wt n (k n) - ut)
      (ux := Wx n (k n) - ux) (uxx := Wxx n (k n) - uxx)).2.2.2 i j

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : WithBot ℝ}

/-- `L_p(ℝ^{d+1}_T)`. -/
abbrev LpT (d : ℕ) (p : ℝ≥0∞) (T : WithBot ℝ) : Type :=
  Lp ℂ p (volume.restrict (halfSpace d T))

/-- The product `L_p^{1+1+d+d²}` of the tuples `(u, u_t, u_x, u_xx)`. -/
abbrev WAmbP (d : ℕ) (p : ℝ≥0∞) (T : WithBot ℝ) : Type :=
  LpT d p T × LpT d p T × (Fin d → LpT d p T) × (Fin d → Fin d → LpT d p T)

/-- The tuple `x = (u, u_t, u_x, u_xx)` is an element of `W^{1,2}_p(ℝ^{d+1}_T)` with its Sobolev
derivatives. -/
def IsW12TupleP (x : WAmbP d p T) : Prop :=
  IsW12pSobolev p (halfSpace d T) (x.1 : ℝ × (Fin d → ℝ) → ℂ) (x.2.1 : ℝ × (Fin d → ℝ) → ℂ)
    (fun i => (x.2.2.1 i : ℝ × (Fin d → ℝ) → ℂ)) (fun i j => (x.2.2.2 i j : ℝ × (Fin d → ℝ) → ℂ))

omit [Fact (1 ≤ p)] in
theorem coeFn_smul_realP (c : ℝ) (F : LpT d p T) :
    (c : ℂ) • (F : ℝ × (Fin d → ℝ) → ℂ) =ᵐ[volume.restrict (halfSpace d T)] ⇑(c • F) := by
  filter_upwards [Lp.coeFn_smul c F] with z hz
  rw [hz]
  simp [Complex.real_smul]

/-- **`W^{1,2}_p(ℝ^{d+1}_T)`** as a real subspace of `L_p^{1+1+d+d²}`. -/
noncomputable def WSubP (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : WithBot ℝ) :
    Submodule ℝ (WAmbP d p T) where
  carrier := {x | IsW12TupleP x}
  zero_mem' := (IsW12pSobolev.zero p _).congr_ae (Lp.coeFn_zero _ _ _).symm
    (Lp.coeFn_zero _ _ _).symm (fun _ => (Lp.coeFn_zero _ _ _).symm)
    (fun _ _ => (Lp.coeFn_zero _ _ _).symm)
  add_mem' := fun {x y} hx hy => (IsW12pSobolev.add hx hy).congr_ae
    (Lp.coeFn_add x.1 y.1).symm (Lp.coeFn_add x.2.1 y.2.1).symm
    (fun i => (Lp.coeFn_add (x.2.2.1 i) (y.2.2.1 i)).symm)
    (fun i j => (Lp.coeFn_add (x.2.2.2 i j) (y.2.2.2 i j)).symm)
  smul_mem' := fun c x hx => (IsW12pSobolev.const_smul hx (c : ℂ)).congr_ae
    (coeFn_smul_realP c x.1) (coeFn_smul_realP c x.2.1)
    (fun i => coeFn_smul_realP c (x.2.2.1 i)) (fun i j => coeFn_smul_realP c (x.2.2.2 i j))

theorem tendsto_eLpNorm_of_tendstoP {F : ℕ → LpT d p T} {G : LpT d p T}
    (h : Tendsto F atTop (𝓝 G)) :
    Tendsto (fun n => eLpNorm (⇑(F n) - ⇑G) p (volume.restrict (halfSpace d T))) atTop (𝓝 0) :=
  (Lp.tendsto_Lp_iff_tendsto_eLpNorm' F G).1 h

/-- `W^{1,2}_p(ℝ^{d+1}_T)` is closed in `L_p^{1+1+d+d²}`, `p < ∞`. -/
theorem isClosed_WSubP (hpt : p ≠ ⊤) : IsClosed (WSubP d p T : Set (WAmbP d p T)) := by
  refine isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨xs, hxs, hlim⟩ := mem_closure_iff_seq_limit.1 hx
  have c1 := tendsto_eLpNorm_of_tendstoP ((continuous_fst.tendsto x).comp hlim)
  have c2 := tendsto_eLpNorm_of_tendstoP
    (((continuous_fst.comp continuous_snd).tendsto x).comp hlim)
  have t3 := ((continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto x).comp hlim
  have t4 := ((continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto x).comp hlim
  have c3 := fun i => tendsto_eLpNorm_of_tendstoP (tendsto_pi_nhds.1 t3 i)
  have c4 := fun i j => tendsto_eLpNorm_of_tendstoP
    (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t4 i) j)
  refine IsW12pSobolev.of_tendsto_p (Fact.out) hpt (fun n => hxs n) (Lp.memLp _) (Lp.memLp _)
    (fun i => Lp.memLp _) (fun i j => Lp.memLp _) ?_
  have := ((c1.add c2).add (tendsto_finsetSum Finset.univ fun i _ => c3 i)).add
    (tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ => c4 i j)
  simpa [w12pNorm] using this

theorem completeSpace_WSubP (hpt : p ≠ ⊤) : CompleteSpace (WSubP d p T) :=
  (isClosed_WSubP hpt).completeSpace_coe

/-! ### The operator `Lu + u_t − λu` -/

/-- `a^{ij} u_{x^i x^j} + u_t − λu` for a tuple `x = (u, u_t, u_x, u_xx)`. -/
noncomputable def heatExprP (b : ℝ → Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) (x : WAmbP d p T) :
    ℝ × (Fin d → ℝ) → ℂ := fun z =>
  modelOp b (fun i j => (x.2.2.2 i j : ℝ × (Fin d → ℝ) → ℂ)) z +
    (x.2.1 : ℝ × (Fin d → ℝ) → ℂ) z - (lam : ℂ) * (x.1 : _ → ℂ) z

omit [Fact (1 ≤ p)] in
theorem eLpNorm_le_ofReal_normP {F : LpT d p T} {r : ℝ} (h : ‖F‖ ≤ r) :
    eLpNorm (F : ℝ × (Fin d → ℝ) → ℂ) p (volume.restrict (halfSpace d T)) ≤
      ENNReal.ofReal r := by
  rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top F), ← Lp.norm_def]
  exact ENNReal.ofReal_le_ofReal h

/-- The norm (1) is bounded by the product norm. -/
theorem w12pNorm_le_normP (x : WAmbP d p T) :
    w12pNorm p (halfSpace d T) (x.1 : ℝ × (Fin d → ℝ) → ℂ) (x.2.1 : ℝ × (Fin d → ℝ) → ℂ)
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
        exacts [eLpNorm_le_ofReal_normP n1, eLpNorm_le_ofReal_normP n2,
          eLpNorm_le_ofReal_normP (n3 i), eLpNorm_le_ofReal_normP (n4 i j)]
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

variable {κ : ℝ} {b : ℝ → Matrix (Fin d) (Fin d) ℝ}

theorem eLpNorm_heatExprP_le (hb : IsCh4Coeff κ b) (hκ : 0 < κ) (lam : ℝ) (x : WAmbP d p T) :
    eLpNorm (heatExprP b lam x) p (volume.restrict (halfSpace d T)) ≤
      (1 + ENNReal.ofReal (κ⁻¹ * d ^ 2) + ‖(lam : ℂ)‖ₑ) *
        ((2 + d + d * d : ℝ≥0∞) * ENNReal.ofReal ‖x‖) :=
  (eLpNorm_heatP_le hb hκ lam Fact.out rfl (ux := fun i => (x.2.2.1 i : _ → ℂ))
    fun i j => (Lp.memLp (x.2.2.2 i j)).aestronglyMeasurable).trans
      (mul_le_mul_right (w12pNorm_le_normP x) _)

theorem memLp_heatExprP (hb : IsCh4Coeff κ b) (hκ : 0 < κ) (lam : ℝ) (x : WAmbP d p T) :
    MemLp (heatExprP b lam x) p (volume.restrict (halfSpace d T)) := by
  refine lt_of_le_of_lt (eLpNorm_heatExprP_le hb hκ lam x) ?_
  exact ENNReal.mul_lt_top (by finiteness)
    (ENNReal.mul_lt_top (by finiteness) ENNReal.ofReal_lt_top)

omit [Fact (1 ≤ p)] in
theorem heatExprP_add (lam : ℝ) (x y : WAmbP d p T) :
    heatExprP b lam (x + y) =ᵐ[volume.restrict (halfSpace d T)]
      heatExprP b lam x + heatExprP b lam y := by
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
  simp only [heatExprP, Pi.add_apply, hm]
  rw [show (x + y).1 = x.1 + y.1 from rfl, show (x + y).2.1 = x.2.1 + y.2.1 from rfl, h1, h2]
  simp only [Pi.add_apply]
  ring

omit [Fact (1 ≤ p)] in
theorem heatExprP_smul (lam : ℝ) (c : ℝ) (x : WAmbP d p T) :
    heatExprP b lam (c • x) =ᵐ[volume.restrict (halfSpace d T)]
      (c : ℂ) • heatExprP b lam x := by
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
  simp only [heatExprP, Pi.smul_apply, hm, smul_eq_mul]
  rw [show (c • x).1 = c • x.1 from rfl, show (c • x).2.1 = c • x.2.1 from rfl, h1, h2]
  simp only [Pi.smul_apply, Complex.real_smul]
  ring

/-- **The operator `Lu + u_t − λu`** as a bounded real-linear map `L_p^{1+1+d+d²} → L_p`. -/
noncomputable def opLP (hb : IsCh4Coeff κ b) (hκ : 0 < κ) (lam : ℝ) :
    WAmbP d p T →L[ℝ] LpT d p T :=
  LinearMap.mkContinuous
    { toFun := fun x => (memLp_heatExprP hb hκ lam x).toLp _
      map_add' := fun x y => by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_heatExprP hb hκ lam (x + y)),
          Lp.coeFn_add ((memLp_heatExprP hb hκ lam x).toLp _)
            ((memLp_heatExprP hb hκ lam y).toLp _),
          MemLp.coeFn_toLp (memLp_heatExprP hb hκ lam x),
          MemLp.coeFn_toLp (memLp_heatExprP hb hκ lam y), heatExprP_add lam x y]
          with z h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
      map_smul' := fun c x => by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_heatExprP hb hκ lam (c • x)),
          Lp.coeFn_smul c ((memLp_heatExprP hb hκ lam x).toLp _),
          MemLp.coeFn_toLp (memLp_heatExprP hb hκ lam x), heatExprP_smul lam c x]
          with z h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, Complex.real_smul,
          smul_eq_mul] }
    ((1 + ENNReal.ofReal (κ⁻¹ * d ^ 2) + ‖(lam : ℂ)‖ₑ).toReal * (2 + d + d * d)) fun x => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_toLp]
      refine (ENNReal.toReal_mono (by finiteness) (eLpNorm_heatExprP_le hb hκ lam x)).trans_eq ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _)]
      norm_cast
      ring

theorem coeFn_opLP (hb : IsCh4Coeff κ b) (hκ : 0 < κ) (lam : ℝ) (x : WAmbP d p T) :
    ⇑(opLP hb hκ lam x) =ᵐ[volume.restrict (halfSpace d T)] heatExprP b lam x :=
  MemLp.coeFn_toLp (memLp_heatExprP hb hκ lam x)

/-- `L + ∂_t − λ` on `W^{1,2}_p(ℝ^{d+1}_T)`. -/
noncomputable def opXP (hb : IsCh4Coeff κ b) (hκ : 0 < κ) (lam : ℝ) :
    WSubP d p T →L[ℝ] LpT d p T :=
  (opLP hb hκ lam).comp (WSubP d p T).subtypeL

end ReactionDiffusionLib.Krylov.Ch04b

end
