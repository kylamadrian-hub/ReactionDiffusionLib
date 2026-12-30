/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Gen.C21
public import ReactionDiffusionLib.ParabolicEmbedding.Defs.IsW21pSobolev
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Compactly supported `C^{2,1}` functions: classical derivatives and `W^{2,1}_p`

For `θ ∈ C^{2,1}(V)` (Lam–Lou, Definition 1.1.1, encoded as `ReactionDiffusionLib.LamLou.IsC21On`)
with compact support `tsupport θ ⊆ V`:

* `IsC21On.univ_of_tsupport_subset`: `θ` is `C^{2,1}` on all of `ℝ^N × ℝ`;
* the classical derivatives `c21T θ = θ_t`, `c21X θ i = D_i θ`, `c21XX θ i j = D_j D_i θ` are
  continuous with compact support, and are derivatives along the coordinate lines at every
  point;
* `isW21pSobolev_of_isC21On`: `θ ∈ W^{2,1}_p(Q)` (Chen, Definition 1.1, `l = 2`, encoded as
  `ReactionDiffusionLib.ParabolicEmbedding.IsW21pSobolev`) for every `Q` and `p`, with weak
  derivatives the classical ones.

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Definition
  1.1.1, pp. 4–5.
* Y.-Z. Chen, *Second Order Parabolic Partial Differential Equations* (in Chinese), Peking
  University Press, 2003, Ch. 2, Definition 1.1, p. 16.
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Lim

open Filter Set Topology MeasureTheory
open ReactionDiffusionLib.LamLou.Internal.Ch01Gen

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- The classical time derivative `θ_t(x, t)`. -/
noncomputable def c21T (θ : E × ℝ → ℝ) (X : E × ℝ) : ℝ :=
  deriv (fun s => θ (X.1, s)) X.2

/-- The classical spatial derivative `D_i θ(x, t)`. -/
noncomputable def c21X (θ : E × ℝ → ℝ) (i : Fin N) (X : E × ℝ) : ℝ :=
  fderiv ℝ (fun y => θ (y, X.2)) X.1 (EuclideanSpace.single i 1)

/-- The classical second spatial derivative `D_j D_i θ(x, t)`. -/
noncomputable def c21XX (θ : E × ℝ → ℝ) (i j : Fin N) (X : E × ℝ) : ℝ :=
  fderiv ℝ (fderiv ℝ (fun y => θ (y, X.2))) X.1 (EuclideanSpace.single j 1)
    (EuclideanSpace.single i 1)

/-- `C^{2,1}` is a local property. -/
theorem isC21On_univ_of_local {θ : E × ℝ → ℝ}
    (h : ∀ X : E × ℝ, ∃ W : Set (E × ℝ), IsC21On W θ ∧ X ∈ W) : IsC21On univ θ := by
  refine ⟨isOpen_univ, ?_, fun X _ => ?_, ?_⟩
  · refine contDiffOn_univ.2 (contDiff_iff_contDiffAt.2 fun X => ?_)
    obtain ⟨W, hW, hX⟩ := h X
    exact hW.2.1.contDiffAt (hW.1.mem_nhds hX)
  · obtain ⟨W, hW, hX⟩ := h X
    exact hW.2.2.1 X hX
  · refine continuousOn_univ.2 (continuous_iff_continuousAt.2 fun X => ?_)
    obtain ⟨W, hW, hX⟩ := h X
    exact hW.2.2.2.continuousAt (hW.1.mem_nhds hX)

/-- **Extension by zero.** A `C^{2,1}(V)` function with `tsupport θ ⊆ V` is `C^{2,1}` on
`ℝ^N × ℝ`. -/
theorem IsC21On.univ_of_tsupport_subset {V : Set (E × ℝ)} {θ : E × ℝ → ℝ}
    (hθ : IsC21On V θ) (hs : tsupport θ ⊆ V) : IsC21On univ θ := by
  have hW : IsOpen (tsupport θ)ᶜ := (isClosed_tsupport θ).isOpen_compl
  have h0 : IsC21On (tsupport θ)ᶜ θ :=
    IsC21On.congr (isC21On_of_contDiffOn hW contDiffOn_const)
      (fun X hX => (image_eq_zero_of_notMem_tsupport hX).symm)
  refine isC21On_univ_of_local fun X => ?_
  by_cases hX : X ∈ tsupport θ
  · exact ⟨V, hθ, hs hX⟩
  · exact ⟨_, h0, hX⟩

section Univ

variable {θ : E × ℝ → ℝ}

theorem IsC21On.contDiff_of_univ (h : IsC21On univ θ) : ContDiff ℝ 1 θ :=
  contDiffOn_univ.1 h.2.1

/-- The time derivative is `Dθ(X)(0, 1)`. -/
theorem c21T_eq (h : IsC21On univ θ) (X : E × ℝ) :
    c21T θ X = fderiv ℝ θ X (0, 1) := by
  have hd := (IsC21On.differentiableAt h (mem_univ X)).hasFDerivAt
  have hl : HasDerivAt (fun s : ℝ => ((X.1, s) : E × ℝ)) (0, 1) X.2 :=
    (hasDerivAt_const X.2 X.1).prodMk (hasDerivAt_id X.2)
  exact (hd.comp_hasDerivAt X.2 hl).deriv

/-- The spatial derivative is `Dθ(X)(e_i, 0)`. -/
theorem c21X_eq (h : IsC21On univ θ) (i : Fin N) (X : E × ℝ) :
    c21X θ i X = fderiv ℝ θ X (EuclideanSpace.single i 1, 0) := by
  have hd := (IsC21On.differentiableAt h (mem_univ X)).hasFDerivAt
  have := (hd.comp X.1 (hasFDerivAt_slice X.2 X.1)).fderiv
  rw [c21X, show (fun y => θ (y, X.2)) = θ ∘ fun z => (z, X.2) from rfl, this]
  rfl

theorem continuous_c21T (h : IsC21On univ θ) : Continuous (c21T θ) := by
  have hc := (IsC21On.contDiff_of_univ h).continuous_fderiv one_ne_zero
  exact (hc.clm_apply continuous_const).congr fun X => (c21T_eq h X).symm

theorem continuous_c21X (h : IsC21On univ θ) (i : Fin N) : Continuous (c21X θ i) := by
  have hc := (IsC21On.contDiff_of_univ h).continuous_fderiv one_ne_zero
  exact (hc.clm_apply continuous_const).congr fun X => (c21X_eq h i X).symm

theorem continuous_c21XX (h : IsC21On univ θ) (i j : Fin N) : Continuous (c21XX θ i j) := by
  have hc := continuousOn_univ.1 h.2.2.2
  exact (hc.clm_apply continuous_const).clm_apply continuous_const

/-- `θ_t` is the derivative along time lines. -/
theorem hasDerivAt_c21T (h : IsC21On univ θ) (x : E) (t : ℝ) :
    HasDerivAt (fun s => θ (x, s)) (c21T θ (x, t)) t :=
  IsC21On.hasDerivAt_time h (X := (x, t)) (mem_univ _)

theorem hasDerivAt_line (x v : E) (s₀ : ℝ) :
    HasDerivAt (fun s : ℝ => x + s • v) v s₀ := by
  simpa using ((hasDerivAt_id' s₀).smul_const v).const_add x

/-- `D_i θ` is the derivative along the lines `s ↦ (x + s e_i, t)`. -/
theorem hasDerivAt_c21X (h : IsC21On univ θ) (i : Fin N) (x : E) (t : ℝ) (s₀ : ℝ) :
    HasDerivAt (fun s : ℝ => θ (x + s • EuclideanSpace.single i 1, t))
      (c21X θ i (x + s₀ • EuclideanSpace.single i 1, t)) s₀ := by
  have hd := (IsC21On.differentiableAt_slice h
    (X := (x + s₀ • EuclideanSpace.single i 1, t)) (mem_univ _)).hasFDerivAt
  exact hd.comp_hasDerivAt s₀ (hasDerivAt_line x _ s₀)

/-- `D_j D_i θ` is the derivative of `D_i θ` along the lines `s ↦ (x + s e_j, t)`. -/
theorem hasDerivAt_c21XX (h : IsC21On univ θ) (i j : Fin N) (x : E) (t : ℝ) (s₀ : ℝ) :
    HasDerivAt (fun s : ℝ => c21X θ i (x + s • EuclideanSpace.single j 1, t))
      (c21XX θ i j (x + s₀ • EuclideanSpace.single j 1, t)) s₀ := by
  set F : E → E →L[ℝ] ℝ := fderiv ℝ (fun y => θ (y, t)) with hF
  set v : E := EuclideanSpace.single j 1
  set w : E := EuclideanSpace.single i 1
  have hd : HasFDerivAt F (fderiv ℝ F (x + s₀ • v)) (x + s₀ • v) :=
    (IsC21On.differentiableAt_fderiv_slice h (X := (x + s₀ • v, t)) (mem_univ _)).hasFDerivAt
  have h1 : HasDerivAt (fun s : ℝ => F (x + s • v)) (fderiv ℝ F (x + s₀ • v) v) s₀ :=
    hd.comp_hasDerivAt s₀ (hasDerivAt_line x v s₀)
  have h2 : HasDerivAt (fun s : ℝ => F (x + s • v) w) (fderiv ℝ F (x + s₀ • v) v w) s₀ := by
    have h3 := h1.clm_apply (hasDerivAt_const s₀ w)
    rwa [map_zero, add_zero] at h3
  exact h2

end Univ

section Support

variable {θ : E × ℝ → ℝ} {X : E × ℝ}

/-- Off `tsupport θ`, the slice through `X` vanishes near every point close to `X.1`. -/
theorem eventually_slice_eventually_zero (hX : X ∉ tsupport θ) :
    ∀ᶠ y in 𝓝 X.1, ∀ᶠ y' in 𝓝 y, θ (y', X.2) = 0 := by
  rw [notMem_tsupport_iff_eventuallyEq] at hX
  have hc : Continuous fun y : E => ((y, X.2) : E × ℝ) := by fun_prop
  have h1 := (hc.tendsto X.1).eventually hX.eventually_nhds
  filter_upwards [h1] with y hy
  exact (hc.tendsto y).eventually hy

theorem c21T_eq_zero (hX : X ∉ tsupport θ) : c21T θ X = 0 := by
  rw [notMem_tsupport_iff_eventuallyEq] at hX
  have hc : Continuous fun s : ℝ => ((X.1, s) : E × ℝ) := by fun_prop
  have h1 : (fun s => θ (X.1, s)) =ᶠ[𝓝 X.2] fun _ => 0 := (hc.tendsto X.2).eventually hX
  simp only [c21T, h1.deriv_eq, deriv_const]

theorem c21X_eq_zero (hX : X ∉ tsupport θ) (i : Fin N) : c21X θ i X = 0 := by
  have h1 : (fun y => θ (y, X.2)) =ᶠ[𝓝 X.1] fun _ => 0 :=
    (eventually_slice_eventually_zero hX).self_of_nhds
  simp [c21X, h1.fderiv_eq]

theorem c21XX_eq_zero (hX : X ∉ tsupport θ) (i j : Fin N) : c21XX θ i j X = 0 := by
  have h1 : fderiv ℝ (fun y => θ (y, X.2)) =ᶠ[𝓝 X.1] fun _ => 0 := by
    filter_upwards [eventually_slice_eventually_zero hX] with y hy
    have hy' : (fun y' => θ (y', X.2)) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := hy
    simp [hy'.fderiv_eq]
  simp [c21XX, h1.fderiv_eq]

theorem hasCompactSupport_c21T (hc : HasCompactSupport θ) : HasCompactSupport (c21T θ) :=
  HasCompactSupport.intro hc fun _ hX => c21T_eq_zero hX

theorem hasCompactSupport_c21X (hc : HasCompactSupport θ) (i : Fin N) :
    HasCompactSupport (c21X θ i) :=
  HasCompactSupport.intro hc fun _ hX => c21X_eq_zero hX i

theorem hasCompactSupport_c21XX (hc : HasCompactSupport θ) (i j : Fin N) :
    HasCompactSupport (c21XX θ i j) :=
  HasCompactSupport.intro hc fun _ hX => c21XX_eq_zero hX i j

end Support

section Chen

variable {V : Set (E × ℝ)} {θ : E × ℝ → ℝ}

theorem memLp_ofReal_of_continuous {f : E × ℝ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (p : ℝ) (Q : Set (E × ℝ)) :
    MemLp (fun X => (f X : ℂ)) (ENNReal.ofReal p) (volume.restrict Q) :=
  ((Complex.continuous_ofReal.comp hf).memLp_of_hasCompactSupport
    (hc.comp_left Complex.ofReal_zero)).restrict Q

theorem locallyIntegrableOn_ofReal {f : E × ℝ → ℝ} (hf : Continuous f) (U : Set (E × ℝ)) :
    LocallyIntegrableOn (fun X => (f X : ℂ)) U volume :=
  (Complex.continuous_ofReal.comp hf).locallyIntegrable.locallyIntegrableOn U

/-- **A compactly supported `C^{2,1}` function is in `W^{2,1}_p(Q)`** (Chen, Definition 1.1,
`l = 2`), for every `Q` and `p`, with weak derivatives the classical derivatives. -/
theorem isW21pSobolev_of_isC21On (hθ : IsC21On V θ) (hc : HasCompactSupport θ)
    (hs : tsupport θ ⊆ V) (p : ℝ) (Q : Set (E × ℝ)) :
    ParabolicEmbedding.IsW21pSobolev p Q (fun X => (θ X : ℂ)) (fun X => (c21T θ X : ℂ))
      (fun i X => (c21X θ i X : ℂ)) (fun i j X => (c21XX θ i j X : ℂ)) := by
  have : (volume : Measure (E × ℝ)).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure E).prod (volume : Measure ℝ)).IsAddHaarMeasure
  have hU := IsC21On.univ_of_tsupport_subset hθ hs
  have hθc : Continuous θ := (IsC21On.contDiff_of_univ hU).continuous
  refine ⟨memLp_ofReal_of_continuous hθc hc p Q,
    fun i => memLp_ofReal_of_continuous (continuous_c21X hU i) (hasCompactSupport_c21X hc i) p Q,
    fun i j => memLp_ofReal_of_continuous (continuous_c21XX hU i j)
      (hasCompactSupport_c21XX hc i j) p Q,
    memLp_ofReal_of_continuous (continuous_c21T hU) (hasCompactSupport_c21T hc) p Q,
    fun i => ?_, fun i j => ?_, ?_⟩
  · refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt (locallyIntegrableOn_ofReal hθc _)
      (locallyIntegrableOn_ofReal (continuous_c21X hU i) _) fun X _ => ?_
    have h1 := (hasDerivAt_c21X hU i X.1 X.2 0).ofReal_comp
    simp only [zero_smul, add_zero] at h1
    change HasDerivAt _ _ _
    convert h1 using 2 with s
    congr 1; ext <;> simp
  · refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      (locallyIntegrableOn_ofReal (continuous_c21X hU i) _)
      (locallyIntegrableOn_ofReal (continuous_c21XX hU i j) _) fun X _ => ?_
    have h1 := (hasDerivAt_c21XX hU i j X.1 X.2 0).ofReal_comp
    simp only [zero_smul, add_zero] at h1
    change HasDerivAt _ _ _
    convert h1 using 2 with s
    congr 1; ext <;> simp
  · refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt (locallyIntegrableOn_ofReal hθc _)
      (locallyIntegrableOn_ofReal (continuous_c21T hU) _) fun X _ => ?_
    have h1 := ((hasDerivAt_c21T hU X.1 (X.2 + 0)).comp_const_add X.2 0).ofReal_comp
    simp only [add_zero] at h1
    change HasDerivAt _ _ _
    convert h1 using 2 with s
    congr 1; ext <;> simp

end Chen

end ReactionDiffusionLib.LamLou.Internal.Ch01Lim

end
