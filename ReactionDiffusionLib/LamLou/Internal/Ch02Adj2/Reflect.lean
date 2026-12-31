/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Adj2.PerData
public import ReactionDiffusionLib.LamLou.Internal.Ch02Freq.WeakScale
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation

/-!
# Time reflection on the cylinder (internal)

Lam–Lou, §2.2 (the adjoint periodic problem). The reflection `R(x, t) = (x, 1 − t)` maps the
cylinder `Ω × (0, 1)` onto itself and preserves Lebesgue measure. Weak line derivatives transfer
with the reflected direction (`hasWeakLineDerivOn_trefl`), so `PerData` of `u` gives `PerData` of
`u ∘ R` with time derivative `−u_t ∘ R` (`PerData.reflect`). This turns the adjoint problem
`−ψ_t − d Δψ − c ψ = λ ψ` into the forward problem with the potential `c(x, 1 − t)`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Adj2.hasWeakLineDerivOn_trefl`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Adj2.ae_trefl`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Adj2.PerData.reflect`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Adj2

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE TopologicalSpace
  ReactionDiffusionLib.LamLou.Internal.Ch02Freq ReactionDiffusionLib.LamLou.Internal.Ch02Reg
open scoped ENNReal NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

attribute [local instance] volume_isAddHaarMeasure_prod

/-- The time reflection `(x, t) ↦ (x, 1 − t)`. -/
@[expose] def trefl (X : E × ℝ) : E × ℝ := (X.1, 1 - X.2)

@[simp] theorem trefl_fst (X : E × ℝ) : (trefl X).1 = X.1 := rfl

@[simp] theorem trefl_snd (X : E × ℝ) : (trefl X).2 = 1 - X.2 := rfl

theorem continuous_trefl : Continuous (trefl (N := N)) :=
  continuous_fst.prodMk (continuous_const.sub continuous_snd)

theorem trefl_eq (X : E × ℝ) :
    trefl X = tscale (N := N) (-1) (by norm_num) X + ((0 : E), (1 : ℝ)) := by
  ext <;> simp [trefl]; ring

theorem measurePreserving_tscale_neg_one :
    MeasurePreserving (tscale (N := N) (-1) (by norm_num)) volume volume := by
  simpa using measurePreserving_tscale (N := N) (-1) (by norm_num)

theorem measurePreserving_trefl : MeasurePreserving (trefl (N := N)) volume volume := by
  have h := (measurePreserving_add_right (volume : Measure (E × ℝ)) ((0 : E), (1 : ℝ))).comp
    (measurePreserving_tscale_neg_one (N := N))
  have e : (trefl (N := N)) = (· + ((0 : E), (1 : ℝ))) ∘ tscale (N := N) (-1) (by norm_num) :=
    funext fun X => trefl_eq X
  rw [e]
  exact h

theorem preimage_trefl (Ω : Set E) (a : ℝ) :
    trefl ⁻¹' (Ω ×ˢ Ioo (1 - a) a) = Ω ×ˢ Ioo (1 - a) a := by
  ext X
  simp only [mem_preimage, mem_prod, trefl, mem_Ioo]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩

theorem preimage_trefl_cyl (Ω : Set E) : trefl ⁻¹' (Ω ×ˢ Ioo (0 : ℝ) 1) = Ω ×ˢ Ioo 0 1 := by
  simpa using preimage_trefl Ω 1

theorem mapsTo_trefl_Icc (Ω : Set E) :
    MapsTo trefl (Ω ×ˢ Icc (0 : ℝ) 1) (Ω ×ˢ Icc 0 1) := fun X hX =>
  ⟨hX.1, by simp only [trefl_snd]; linarith [hX.2.2], by simp only [trefl_snd]; linarith [hX.2.1]⟩

theorem measurePreserving_trefl_cyl (Ω : Set E) (hΩ : MeasurableSet Ω) :
    MeasurePreserving (trefl (N := N)) (volume.restrict (Ω ×ˢ Ioo 0 1))
      (volume.restrict (Ω ×ˢ Ioo 0 1)) := by
  have h := (measurePreserving_trefl (N := N)).restrict_preimage
    (hΩ.prod (measurableSet_Ioo (a := (0 : ℝ)) (b := 1)))
  rwa [preimage_trefl_cyl] at h

/-- Almost-everywhere statements on the cylinder are invariant under the reflection. -/
theorem ae_trefl {Ω : Set E} (hΩ : MeasurableSet Ω) {P : E × ℝ → Prop}
    (h : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo (0 : ℝ) 1)), P X) :
    ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo (0 : ℝ) 1)), P (trefl X) :=
  (measurePreserving_trefl_cyl Ω hΩ).quasiMeasurePreserving.ae h

theorem memLp_trefl {Ω : Set E} (hΩ : MeasurableSet Ω) {f : E × ℝ → ℝ} {q : ℝ≥0∞}
    (hf : MemLp f q (volume.restrict (Ω ×ˢ Ioo (0 : ℝ) 1))) :
    MemLp (fun X => f (trefl X)) q (volume.restrict (Ω ×ˢ Ioo (0 : ℝ) 1)) :=
  hf.comp_measurePreserving (measurePreserving_trefl_cyl Ω hΩ)

/-- **Weak line derivatives under the time reflection**, on `O = Ω × (0, 1)`. -/
theorem hasWeakLineDerivOn_trefl {Ω : Set E} (hΩo : IsOpen Ω) {O : Opens (E × ℝ)}
    (hO : (O : Set (E × ℝ)) = Ω ×ˢ Ioo 0 1) {f f' : E × ℝ → ℝ} {w : E × ℝ}
    (h : HasWeakLineDerivOn volume O f f' w) :
    HasWeakLineDerivOn volume O (fun X => f (trefl X)) (fun X => f' (trefl X)) (w.1, -w.2) := by
  let V : Opens (E × ℝ) := ⟨Ω ×ˢ Ioo (-1) 0, hΩo.prod isOpen_Ioo⟩
  have hVO : MapsTo (· + ((0 : E), (1 : ℝ))) V O := fun X hX => by
    rw [hO]
    obtain ⟨h1, h2, h3⟩ := hX
    refine ⟨by simpa using h1, ?_, ?_⟩ <;> simp <;> linarith
  have h1 := h.comp_add_right (h := ((0 : E), (1 : ℝ))) hVO
  set e := tscale (N := N) (-1) (by norm_num) with he_def
  have hOV : MapsTo e O V := fun X hX => by
    rw [hO] at hX
    obtain ⟨h1, h2, h3⟩ := hX
    refine ⟨by simpa [e] using h1, ?_, ?_⟩ <;> simp [e] <;> linarith
  have hw : e (w.1, -w.2) = w := by simp [e]
  rw [← hw] at h1
  have h2 := hasWeakLineDerivOn_comp_clmEquiv e measurePreserving_tscale_neg_one hOV h1
  have hfun : ∀ g : E × ℝ → ℝ, (fun X => g (e X + ((0 : E), (1 : ℝ)))) = fun X => g (trefl X) :=
    fun g => funext fun X => by rw [trefl_eq]
  rw [hfun f, hfun f'] at h2
  exact h2

namespace PerData

variable {Ω : Set E} {O : Opens (E × ℝ)} {u : E × ℝ → ℝ} {Du : E × ℝ → E →L[ℝ] ℝ}
  {uxx : Fin N → Fin N → E × ℝ → ℝ} {ut : E × ℝ → ℝ}

/-- **`PerData` of the time reflection** `u(x, 1 − t)`, time derivative `−u_t(x, 1 − t)`. -/
theorem reflect (h : PerData Ω O u Du uxx ut) :
    PerData Ω O (fun X => u (trefl X)) (fun X => Du (trefl X)) (fun i j X => uxx i j (trefl X))
      (fun X => -ut (trefl X)) := by
  have hK : MapsTo trefl (closure Ω ×ˢ Icc (0 : ℝ) 1) (closure Ω ×ˢ Icc 0 1) :=
    mapsTo_trefl_Icc _
  have hm := h.isOpen.measurableSet
  refine ⟨h.isOpen, h.bdd, h.hO, h.cont.comp continuous_trefl.continuousOn hK,
    h.contD.comp continuous_trefl.continuousOn hK,
    fun X hX => h.hasFDeriv (trefl X) (mapsTo_trefl_Icc Ω hX), fun i j => ?_,
    fun q hq1 hq i j => memLp_trefl hm (h.memLp_xx q hq1 hq i j), ?_,
    (memLp_trefl hm h.memLp_t).neg, fun x hx => ?_, fun x hx t ht => ?_⟩
  · have h1 := hasWeakLineDerivOn_trefl h.isOpen h.hO (h.weak_xx i j)
    simpa using h1
  · have h1 := (hasWeakLineDerivOn_trefl h.isOpen h.hO h.weak_t).smul_direction (-1)
    convert h1 using 1
    · funext X
      simp
    · simp
  · simp only [trefl, sub_zero, sub_self]
    exact (h.per x hx).symm
  · exact h.neumann x hx (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩

end PerData

end ReactionDiffusionLib.LamLou.Internal.Ch02Adj2

end
