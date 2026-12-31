/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.Lem2214Adm
public import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.GreenC1
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.WeakCalculus

/-!
# Lam–Lou, Lemma 2.2.14: the spatial integration by parts (internal)

Lam–Lou, proof of Lemma 2.2.14 (p. 46). For `u, v, ζ ∈ 𝕊₊`, `w = log(ζ/u)` and a fixed time
`t ∈ (0, 1)`, Green's identity on `Ω` (Neumann condition, `NeumannGreenC1`), applied four times
(to `Δζ` against `u v / ζ`, to `Δu` against `v` and `w v`, to `Δv` against `w u`), gives

`∫_Ω (−v Δu + (u v / ζ) Δζ − u v |∇w|² + w (v Δu − u Δv)) dx = 0` (`spatial_identity`).

The integrands of the four identities combine pointwise to the integrand above; the gradient
terms cancel identically.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Reg

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE ReactionDiffusionLib.GilbargTrudinger
open scoped NNReal ENNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- The partial derivative `D_i f = Df(·)(e_i)`. -/
@[expose] def pd (Df : E × ℝ → E →L[ℝ] ℝ) (i : Fin N) (X : E × ℝ) : ℝ :=
  Df X (EuclideanSpace.single i 1)

/-- The spatial Laplacian `Δf = ∑ᵢ D_i D_i f`. -/
@[expose] def lap (f : E × ℝ → ℝ) (X : E × ℝ) : ℝ := ∑ i, hess f i i X

/-- `w = log ζ − log u`. -/
@[expose] def wlog (u ζ : E × ℝ → ℝ) (X : E × ℝ) : ℝ := Real.log (ζ X) - Real.log (u X)

/-- The spatial integrand of Lemma 2.2.14. -/
@[expose] def spInt (u v ζ : E × ℝ → ℝ) (Du Dζ : E × ℝ → E →L[ℝ] ℝ) (X : E × ℝ) : ℝ :=
  -(v X * lap u X) + u X * v X / ζ X * lap ζ X -
    u X * v X * ∑ i, (pd Dζ i X / ζ X - pd Du i X / u X) ^ 2 +
    wlog u ζ X * (v X * lap u X - u X * lap v X)

/-- `C¹` data on `Ω̄`: `g` and its derivative `G` continuous on `Ω̄`, `G` the derivative in `Ω`. -/
structure C1Data (Ω : Set E) (g : E → ℝ) (G : E → E →L[ℝ] ℝ) : Prop where
  cont : ContinuousOn g (closure Ω)
  contD : ContinuousOn G (closure Ω)
  der : ∀ x ∈ Ω, HasFDerivAt g (G x) x

namespace C1Data

variable {Ω : Set E} {g g₁ g₂ : E → ℝ} {G G₁ G₂ : E → E →L[ℝ] ℝ}

theorem mul (h₁ : C1Data Ω g₁ G₁) (h₂ : C1Data Ω g₂ G₂) :
    C1Data Ω (fun x => g₁ x * g₂ x) (fun x => g₁ x • G₂ x + g₂ x • G₁ x) :=
  ⟨h₁.cont.mul h₂.cont, (h₁.cont.smul h₂.contD).add (h₂.cont.smul h₁.contD),
    fun x hx => (h₁.der x hx).mul (h₂.der x hx)⟩

theorem sub (h₁ : C1Data Ω g₁ G₁) (h₂ : C1Data Ω g₂ G₂) :
    C1Data Ω (fun x => g₁ x - g₂ x) (fun x => G₁ x - G₂ x) :=
  ⟨h₁.cont.sub h₂.cont, h₁.contD.sub h₂.contD, fun x hx => (h₁.der x hx).sub (h₂.der x hx)⟩

theorem inv (h : C1Data Ω g G) (hpos : ∀ x ∈ closure Ω, 0 < g x) :
    C1Data Ω (fun x => (g x)⁻¹) (fun x => (-(g x ^ 2)⁻¹) • G x) :=
  ⟨h.cont.inv₀ fun x hx => (hpos x hx).ne',
    ((h.cont.pow 2).inv₀ fun x hx => pow_ne_zero 2 (hpos x hx).ne').neg.smul h.contD,
    fun x hx => (hasDerivAt_inv (hpos x (subset_closure hx)).ne').comp_hasFDerivAt x
      (h.der x hx)⟩

theorem log (h : C1Data Ω g G) (hpos : ∀ x ∈ closure Ω, 0 < g x) :
    C1Data Ω (fun x => Real.log (g x)) (fun x => (g x)⁻¹ • G x) :=
  ⟨h.cont.log fun x hx => (hpos x hx).ne',
    (h.cont.inv₀ fun x hx => (hpos x hx).ne').smul h.contD,
    fun x hx => (h.der x hx).log (hpos x (subset_closure hx)).ne'⟩

theorem contDiffOn (h : C1Data Ω g G) (hΩo : IsOpen Ω) : ContDiffOn ℝ 1 g Ω := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hΩo]
  refine ⟨fun x hx => (h.der x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  exact contDiffOn_zero.2 ((h.contD.mono subset_closure).congr fun x hx => (h.der x hx).fderiv)

end C1Data

namespace AdmData

variable {Ω : Set E} {f ft : E × ℝ → ℝ} {Df : E × ℝ → E →L[ℝ] ℝ}

/-- A time slice of `f ∈ 𝕊₊` is `C¹` on `Ω̄`. -/
theorem c1Data (h : AdmData Ω f ft Df) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    C1Data Ω (fun y => f (y, t)) (fun y => Df (y, t)) := by
  have hmapc : MapsTo (fun y : E => (y, t)) (closure Ω) (closure Ω ×ˢ Icc (0 : ℝ) 1) :=
    fun y hy => ⟨hy, Ioo_subset_Icc_self ht⟩
  exact ⟨h.cont.comp (continuousOn_id.prodMk continuousOn_const) hmapc,
    h.contD.comp (continuousOn_id.prodMk continuousOn_const) hmapc,
    fun x hx => (h.der (x, t) ⟨hx, ht⟩).2⟩

/-- **Green's identity on a time slice**:
`∫_Ω (g Δf(·, t) + ∇g · ∇f(·, t)) = 0` for `g ∈ C¹(Ω̄)`. -/
theorem green_slice (hΩ : IsSmoothConnectedDomain Ω) (h : AdmData Ω f ft Df) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) {g : E → ℝ} {G : E → E →L[ℝ] ℝ} (hg : C1Data Ω g G) :
    ∫ x in Ω, (g x * lap f (x, t) + ∑ i, G x (EuclideanSpace.single i 1) * pd Df i (x, t)) =
      0 := by
  have hΩo : IsOpen Ω := hΩ.isOpen
  have hΩb : Bornology.IsBounded Ω := hΩ.isBounded
  have hfc := h.c1Data ht
  have hG := neumannGreenC1_of_isSmoothConnectedDomain hΩ (fun y => f (y, t)) g
    (fun i y => Df (y, t) (EuclideanSpace.single i 1)) (fun i y => G y (EuclideanSpace.single i 1))
    (fun i j y => hess f i j (y, t)) (fun q hq _ => h.slice_hasW2p hΩo hΩb ht hq.le) hfc.cont
    (fun i => hfc.contD.clm_apply continuousOn_const)
    (fun x hx => h.neumann hx (Ioo_subset_Icc_self ht)) hg.cont (hg.contDiffOn hΩo)
    (fun x hx i => by rw [(hg.der x hx).fderiv]) (fun i => hg.contD.clm_apply continuousOn_const)
  have hW := h.slice_hasW2p hΩo hΩb ht (q := 1) le_rfl
  have hfin : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hm : MemLp (fun x => ∑ i, hess f i i (x, t)) 1 (volume.restrict Ω) :=
    memLp_finsetSum _ fun i _ => hW.2.2.2.1 i i
  have hi1 : IntegrableOn (fun x => g x * lap f (x, t)) Ω :=
    memLp_one_iff_integrable.1 (PrincipalEigen.memLp_mul_of_continuousOn hΩo hΩb hm hg.cont)
  have hi2 : IntegrableOn (fun x => ∑ i, G x (EuclideanSpace.single i 1) * pd Df i (x, t)) Ω :=
    ParamDependence.integrableOn_of_continuousOn_closure hΩb
      (continuousOn_finsetSum _ fun i _ => (hg.contD.clm_apply continuousOn_const).mul
        (hfc.contD.clm_apply continuousOn_const))
  rw [integral_add hi1 hi2]
  simp only [lap, pd] at hG ⊢
  linarith

end AdmData

/-- **The spatial identity of Lemma 2.2.14** at a time `t ∈ (0, 1)`. -/
theorem spatial_identity {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω)
    {u v ζ ut vt ζt : E × ℝ → ℝ} {Du Dv Dζ : E × ℝ → E →L[ℝ] ℝ} (hu : AdmData Ω u ut Du)
    (hv : AdmData Ω v vt Dv) (hζ : AdmData Ω ζ ζt Dζ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∫ x in Ω, spInt u v ζ Du Dζ (x, t) = 0 := by
  have hcl : ∀ {f ft : E × ℝ → ℝ} {Df : E × ℝ → E →L[ℝ] ℝ}, AdmData Ω f ft Df →
      ∀ x ∈ closure Ω, 0 < f (x, t) := fun hf x hx => hf.pos _ ⟨hx, Ioo_subset_Icc_self ht⟩
  have cu := hu.c1Data ht
  have cv := hv.c1Data ht
  have cz := hζ.c1Data ht
  have cw := (cz.log (hcl hζ)).sub (cu.log (hcl hu))
  -- the four Green identities
  have G1 := hζ.green_slice hΩ ht ((cu.mul cv).mul (cz.inv (hcl hζ)))
  have G2 := hu.green_slice hΩ ht cv
  have G3 := hu.green_slice hΩ ht (cw.mul cv)
  have G4 := hv.green_slice hΩ ht (cw.mul cu)
  -- integrability of the four integrands
  have hΩo : IsOpen Ω := hΩ.isOpen
  have hΩb : Bornology.IsBounded Ω := hΩ.isBounded
  have hfin : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hlap : ∀ {f ft : E × ℝ → ℝ} {Df : E × ℝ → E →L[ℝ] ℝ}, AdmData Ω f ft Df →
      ∀ {g : E → ℝ}, ContinuousOn g (closure Ω) → IntegrableOn (fun x => g x * lap f (x, t)) Ω :=
    fun {f} {_ft} {_Df} hf {g} hg => by
      have hW := hf.slice_hasW2p hΩo hΩb ht (q := 1) le_rfl
      have hm : MemLp (fun x => ∑ i, hess f i i (x, t)) 1 (volume.restrict Ω) :=
        memLp_finsetSum _ fun i _ => hW.2.2.2.1 i i
      exact memLp_one_iff_integrable.1 (PrincipalEigen.memLp_mul_of_continuousOn hΩo hΩb hm hg)
  have hflux : ∀ {f ft : E × ℝ → ℝ} {Df : E × ℝ → E →L[ℝ] ℝ}, AdmData Ω f ft Df →
      ∀ {g : E → ℝ} {G : E → E →L[ℝ] ℝ}, C1Data Ω g G →
      IntegrableOn (fun x => g x * lap f (x, t) +
        ∑ i, G x (EuclideanSpace.single i 1) * pd Df i (x, t)) Ω :=
    fun {_f} {_ft} {_Df} hf {_g} {_G} hg => (hlap hf hg.cont).add
      (ParamDependence.integrableOn_of_continuousOn_closure hΩb
        (continuousOn_finsetSum _ fun i _ => (hg.contD.clm_apply continuousOn_const).mul
          ((hf.c1Data ht).contD.clm_apply continuousOn_const)))
  have I1 := hflux hζ ((cu.mul cv).mul (cz.inv (hcl hζ)))
  have I2 := hflux hu cv
  have I3 := hflux hu (cw.mul cv)
  have I4 := hflux hv (cw.mul cu)
  -- the pointwise identity
  have key : ∀ x ∈ Ω, spInt u v ζ Du Dζ (x, t) =
      ((u (x, t) * v (x, t) * (ζ (x, t))⁻¹) * lap ζ (x, t) +
        ∑ i, ((u (x, t) * v (x, t)) • ((-(ζ (x, t) ^ 2)⁻¹) • Dζ (x, t)) +
          (ζ (x, t))⁻¹ • (u (x, t) • Dv (x, t) + v (x, t) • Du (x, t)))
          (EuclideanSpace.single i 1) * pd Dζ i (x, t)) -
      (v (x, t) * lap u (x, t) +
        ∑ i, Dv (x, t) (EuclideanSpace.single i 1) * pd Du i (x, t)) +
      ((Real.log (ζ (x, t)) - Real.log (u (x, t))) * v (x, t) * lap u (x, t) +
        ∑ i, ((Real.log (ζ (x, t)) - Real.log (u (x, t))) • Dv (x, t) +
          v (x, t) • ((ζ (x, t))⁻¹ • Dζ (x, t) - (u (x, t))⁻¹ • Du (x, t)))
          (EuclideanSpace.single i 1) * pd Du i (x, t)) -
      ((Real.log (ζ (x, t)) - Real.log (u (x, t))) * u (x, t) * lap v (x, t) +
        ∑ i, ((Real.log (ζ (x, t)) - Real.log (u (x, t))) • Du (x, t) +
          u (x, t) • ((ζ (x, t))⁻¹ • Dζ (x, t) - (u (x, t))⁻¹ • Du (x, t)))
          (EuclideanSpace.single i 1) * pd Dv i (x, t)) := by
    intro x hx
    have hu0 := (hcl hu x (subset_closure hx)).ne'
    have hz0 := (hcl hζ x (subset_closure hx)).ne'
    set U := u (x, t)
    set V := v (x, t)
    set Z := ζ (x, t)
    set W := Real.log Z - Real.log U
    have hsum : ∑ i, (((U * V) * (-(Z ^ 2)⁻¹ * pd Dζ i (x, t)) +
        Z⁻¹ * (U * pd Dv i (x, t) + V * pd Du i (x, t))) * pd Dζ i (x, t) -
        pd Dv i (x, t) * pd Du i (x, t) +
        (W * pd Dv i (x, t) + V * (Z⁻¹ * pd Dζ i (x, t) - U⁻¹ * pd Du i (x, t))) *
          pd Du i (x, t) -
        (W * pd Du i (x, t) + U * (Z⁻¹ * pd Dζ i (x, t) - U⁻¹ * pd Du i (x, t))) *
          pd Dv i (x, t) +
        U * V * (pd Dζ i (x, t) / Z - pd Du i (x, t) / U) ^ 2) = 0 :=
      Finset.sum_eq_zero fun i _ => by field_simp; ring
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
    simp only [spInt, wlog, add_apply, sub_apply, smul_apply, smul_eq_mul, pd] at hsum ⊢
    rw [div_eq_mul_inv (U * V)]
    linear_combination -hsum
  rw [setIntegral_congr_fun hΩo.measurableSet key]
  beta_reduce at G1 G2 G3 G4 I1 I2 I3 I4
  rw [integral_sub (by exact (I1.sub I2).add I3) (by exact I4),
    integral_add (by exact I1.sub I2) (by exact I3), integral_sub (by exact I1) (by exact I2),
    G1, G2, G3, G4]
  simp

end ReactionDiffusionLib.LamLou.Internal.Ch02Reg

end
