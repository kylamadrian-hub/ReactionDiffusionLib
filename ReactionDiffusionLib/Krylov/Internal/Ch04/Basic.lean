/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch02.SolvTest
public import ReactionDiffusionLib.Krylov.Internal.Ch02.Lemma2_1_1Aux
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Cylinders, derivatives along the axes, and `L`-caloric functions (Krylov, Chapter 4, §0, §2)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96, Chapter 4,
p. 93: "We recall that `B_r(x)` is the open ball in `ℝ^d` of radius `r` centered at `x`,
`B_r = B_r(0)`, `Q_r(t,x) = (t, t + r²) × B_r(x)`, `Q_r = Q_r(0,0)`." p. 102: "We call a function
`u` `L`-caloric in a domain `Ω` if `Lu + u_t = 0` in `Ω`."

* `eBall d r`: the Euclidean open ball `B_r` (the carrier `Fin d → ℝ` carries the sup norm, so
  `Metric.ball` would be a cube).
* `cylQ d r = Q_r = (0, r²) × B_r`, and the cylinders `cyl d S R = (0, S) × B_R`.
* `dd v f`: the derivative of `f` along the vector `v` of `ℝ^{d+1}`;
  `dxs ι f = D_{ι 0} ⋯ D_{ι(n-1)} f` for `ι : Fin n → Fin d`.
* `IsCal a S R w`: a smooth real function `w` with `w_t + a^{ij}(t) w_{x^i x^j} = 0` in
  `(0, S) × B_R`, in the form "for almost every `t ∈ (0, S)`, for every `x ∈ B_R`".
* Since `a` does not depend on `x`, the `x`-derivatives of `L`-caloric functions are `L`-caloric
  (`IsCal.dd`, `IsCal.dxs`).
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Set Filter Topology
open scoped ContDiff

variable {d : ℕ}

/-! ### Balls and cylinders -/

/-- **Krylov, p. 93.** The Euclidean open ball `B_r = {x ∈ ℝ^d : |x| < r}`. -/
def eBall (d : ℕ) (r : ℝ) : Set (Fin d → ℝ) := {x | Real.sqrt (∑ i, x i ^ 2) < r}

/-- **Krylov, p. 93.** `Q_r = Q_r(0,0) = (0, r²) × B_r`. -/
def cylQ (d : ℕ) (r : ℝ) : Set (ℝ × (Fin d → ℝ)) := Ioo 0 (r ^ 2) ×ˢ eBall d r

/-- The cylinder `(0, S) × B_R`. -/
def cyl (d : ℕ) (S R : ℝ) : Set (ℝ × (Fin d → ℝ)) := Ioo 0 S ×ˢ eBall d R

theorem cylQ_eq_cyl (r : ℝ) : cylQ d r = cyl d (r ^ 2) r := rfl

theorem mem_eBall_iff {r : ℝ} (hr : 0 ≤ r) {x : Fin d → ℝ} :
    x ∈ eBall d r ↔ ∑ i, x i ^ 2 < r ^ 2 := by
  exact Real.sqrt_lt (by positivity) hr

theorem isOpen_eBall (r : ℝ) : IsOpen (eBall d r) :=
  isOpen_lt (by fun_prop) continuous_const

theorem measurableSet_eBall (r : ℝ) : MeasurableSet (eBall d r) := (isOpen_eBall r).measurableSet

theorem eBall_mono {r R : ℝ} (h : r ≤ R) : eBall d r ⊆ eBall d R :=
  fun _ hx => lt_of_lt_of_le hx h

theorem isOpen_cyl (S R : ℝ) : IsOpen (cyl d S R) := isOpen_Ioo.prod (isOpen_eBall R)

theorem measurableSet_cyl (S R : ℝ) : MeasurableSet (cyl d S R) := (isOpen_cyl S R).measurableSet

theorem cyl_mono {S S' R R' : ℝ} (hS : S ≤ S') (hR : R ≤ R') : cyl d S R ⊆ cyl d S' R' :=
  prod_mono (Ioo_subset_Ioo_right hS) (eBall_mono hR)

theorem eBall_subset_closedBall (r : ℝ) : eBall d r ⊆ Metric.closedBall 0 r := by
  intro x hx
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg]
  · intro i
    have h1 : x i ^ 2 ≤ ∑ j, x j ^ 2 :=
      Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have h2 : |x i| ≤ Real.sqrt (∑ j, x j ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h1
    rw [Real.norm_eq_abs]; exact h2.trans hx.le
  · exact (Real.sqrt_nonneg _).trans (le_of_lt (by simpa [eBall] using hx))

theorem isBounded_cyl (S R : ℝ) : Bornology.IsBounded (cyl d S R) :=
  (Metric.isBounded_Ioo 0 S).prod ((Metric.isBounded_closedBall).subset
    (eBall_subset_closedBall R))

theorem volume_cyl_lt_top (S R : ℝ) : volume (cyl d S R) < ⊤ :=
  (isBounded_cyl S R).measure_lt_top

/-! ### Derivatives along vectors -/

section Deriv

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative `∂_v f(z) = f'(z) v` of `f` along `v ∈ ℝ^{d+1}`. -/
noncomputable def dd (v : ℝ × (Fin d → ℝ)) (f : ℝ × (Fin d → ℝ) → F) (z : ℝ × (Fin d → ℝ)) :
    F :=
  fderiv ℝ f z v

/-- `D^ι f = D_{ι 0} D_{ι 1} ⋯ D_{ι (n-1)} f` for `ι : Fin n → Fin d`. -/
noncomputable def dxs : {n : ℕ} → (Fin n → Fin d) → (ℝ × (Fin d → ℝ) → F) →
    ℝ × (Fin d → ℝ) → F
  | 0, _, f => f
  | _ + 1, ι, f => dd (dirX (ι 0)) (dxs (Fin.tail ι) f)

@[simp] theorem dxs_zero (ι : Fin 0 → Fin d) (f : ℝ × (Fin d → ℝ) → F) : dxs ι f = f := rfl

theorem dxs_succ {n : ℕ} (ι : Fin (n + 1) → Fin d) (f : ℝ × (Fin d → ℝ) → F) :
    dxs ι f = dd (dirX (ι 0)) (dxs (Fin.tail ι) f) := rfl

theorem contDiff_dd {f : ℝ × (Fin d → ℝ) → F} (hf : ContDiff ℝ ∞ f) (v : ℝ × (Fin d → ℝ)) :
    ContDiff ℝ ∞ (dd v f) :=
  (contDiff_infty_iff_fderiv.1 hf).2.clm_apply contDiff_const

theorem contDiff_dxs {f : ℝ × (Fin d → ℝ) → F} (hf : ContDiff ℝ ∞ f) :
    ∀ {n : ℕ} (ι : Fin n → Fin d), ContDiff ℝ ∞ (dxs ι f)
  | 0, _ => hf
  | _ + 1, ι => contDiff_dd (contDiff_dxs hf (Fin.tail ι)) _

theorem differentiable_of_smooth {f : ℝ × (Fin d → ℝ) → F} (hf : ContDiff ℝ ∞ f) :
    Differentiable ℝ f :=
  hf.differentiable (by simp)

/-- The derivative along a line: `s ↦ f(z + s v)` has derivative `∂_v f(z + s v)`. -/
theorem hasDerivAt_dd {f : ℝ × (Fin d → ℝ) → F} (hf : Differentiable ℝ f)
    (z v : ℝ × (Fin d → ℝ)) (s : ℝ) :
    HasDerivAt (fun s : ℝ => f (z + s • v)) (dd v f (z + s • v)) s := by
  have h1 : HasDerivAt (fun s : ℝ => z + s • v) v s := by
    simpa using ((hasDerivAt_id s).smul_const v).const_add z
  exact (hf _).hasFDerivAt.comp_hasDerivAt s h1

/-- Time line: `s ↦ f(s, x)` has derivative `∂_t f(s, x)`. -/
theorem hasDerivAt_dd_time {f : ℝ × (Fin d → ℝ) → F} (hf : Differentiable ℝ f)
    (x : Fin d → ℝ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => f (s, x)) (dd dirT f (s, x)) s :=
  (hf _).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_timeLine (d := d) (s, x))

/-- Second derivatives commute. -/
theorem dd_comm {f : ℝ × (Fin d → ℝ) → F} (hf : ContDiff ℝ ∞ f) (v w : ℝ × (Fin d → ℝ)) :
    dd v (dd w f) = dd w (dd v f) := by
  have h2 : Differentiable ℝ (fderiv ℝ f) :=
    (contDiff_infty_iff_fderiv.1 hf).2.differentiable (by simp)
  have key : ∀ (v w : ℝ × (Fin d → ℝ)) z, dd v (dd w f) z = fderiv ℝ (fderiv ℝ f) z v w := by
    intro v w z
    change fderiv ℝ (fun y => fderiv ℝ f y w) z v = _
    rw [fderiv_clm_apply (h2 z) (differentiableAt_const w)]
    simp
  funext z
  rw [key, key]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)) v w

theorem dd_dxs_comm {f : ℝ × (Fin d → ℝ) → F} (hf : ContDiff ℝ ∞ f) (v : ℝ × (Fin d → ℝ)) :
    ∀ {n : ℕ} (ι : Fin n → Fin d), dd v (dxs ι f) = dxs ι (dd v f)
  | 0, _ => rfl
  | _ + 1, ι => by
    rw [dxs_succ, dxs_succ, dd_comm (contDiff_dxs hf _), dd_dxs_comm hf v (Fin.tail ι)]

/-- If `f` vanishes on the line through `z` in the direction `v` near `z`, then
`∂_v f(z) = 0`. -/
theorem dd_eq_zero_of_eventually {f : ℝ × (Fin d → ℝ) → F} (hf : Differentiable ℝ f)
    {z v : ℝ × (Fin d → ℝ)} (h : (fun s : ℝ => f (z + s • v)) =ᶠ[𝓝 0] fun _ => 0) :
    dd v f z = 0 := by
  have h1 := hasDerivAt_dd hf z v 0
  simp only [zero_smul, add_zero] at h1
  exact h1.unique ((hasDerivAt_const (0 : ℝ) (0 : F)).congr_of_eventuallyEq h)

end Deriv

/-! ### `L`-caloric functions -/

/-- `w` is smooth and `L`-caloric in `(0, S) × B_R`: for almost every `t ∈ (0, S)` and every
`x ∈ B_R`, `w_t(t,x) + a^{ij}(t) w_{x^i x^j}(t,x) = 0`. -/
def IsCal (a : ℝ → Matrix (Fin d) (Fin d) ℝ) (S R : ℝ) (w : ℝ × (Fin d → ℝ) → ℝ) : Prop :=
  ContDiff ℝ ∞ w ∧ ∀ᵐ t ∂volume, t ∈ Ioo 0 S → ∀ x ∈ eBall d R,
    dd dirT w (t, x) + ∑ i, ∑ j, a t i j * dd (dirX j) (dd (dirX i) w) (t, x) = 0

namespace IsCal

variable {a : ℝ → Matrix (Fin d) (Fin d) ℝ} {S R : ℝ} {w : ℝ × (Fin d → ℝ) → ℝ}

theorem mono (hw : IsCal a S R w) {S' R' : ℝ} (hS : S' ≤ S) (hR : R' ≤ R) : IsCal a S' R' w :=
  ⟨hw.1, hw.2.mono fun _ ht hts x hx =>
    ht ⟨hts.1, hts.2.trans_le hS⟩ x (eBall_mono hR hx)⟩

/-- **The `x`-derivatives of `L`-caloric functions are `L`-caloric** (`a` does not depend on
`x`). -/
theorem dd (hw : IsCal a S R w) (k : Fin d) : IsCal a S R (dd (dirX k) w) := by
  have hs := hw.1
  refine ⟨contDiff_dd hs _, hw.2.mono fun t ht hts x hx => ?_⟩
  have hd : ∀ g : ℝ × (Fin d → ℝ) → ℝ, ContDiff ℝ ∞ g → Differentiable ℝ g :=
    fun g hg => differentiable_of_smooth hg
  -- the equation along the line through `(t, x)` in the direction `e_k`
  set E : ℝ → ℝ := fun s =>
    Krylov.dd dirT w ((t, x) + s • dirX k) + ∑ i, ∑ j,
      a t i j * Krylov.dd (dirX j) (Krylov.dd (dirX i) w) ((t, x) + s • dirX k) with hE
  have hline : HasDerivAt E (Krylov.dd (dirX k) (Krylov.dd dirT w) (t, x) + ∑ i, ∑ j,
      a t i j * Krylov.dd (dirX k) (Krylov.dd (dirX j) (Krylov.dd (dirX i) w)) (t, x)) 0 := by
    have h := (hasDerivAt_dd (hd _ (contDiff_dd hs dirT)) (t, x) (dirX k) 0).add
      (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
        HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
        (hasDerivAt_dd (hd _ (contDiff_dd (contDiff_dd hs (dirX i)) (dirX j))) (t, x)
          (dirX k) 0).const_mul (a t i j))
    simp only [zero_smul, add_zero] at h
    exact h
  have hzero : E =ᶠ[𝓝 0] fun _ => 0 := by
    have hc : Continuous fun s : ℝ => x + s • (Pi.single k 1 : Fin d → ℝ) := by fun_prop
    have hmem := (hc.tendsto 0).eventually ((isOpen_eBall R).mem_nhds (by simpa using hx))
    filter_upwards [hmem] with s hs'
    have heq : (t, x) + s • dirX k = (t, x + s • (Pi.single k 1 : Fin d → ℝ)) := by
      simp [dirX]
    simp only [hE, heq]
    exact ht hts _ hs'
  have h0 := hline.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hzero)
  rw [dd_comm hs (dirX k) dirT] at h0
  convert h0 using 3 with i _
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dd_comm (contDiff_dd hs (dirX i)) (dirX k) (dirX j), dd_comm hs (dirX k) (dirX i)]

theorem dxs (hw : IsCal a S R w) : ∀ {n : ℕ} (ι : Fin n → Fin d), IsCal a S R (dxs ι w)
  | 0, _ => hw
  | _ + 1, ι => (hw.dxs (Fin.tail ι)).dd _

end IsCal

end ReactionDiffusionLib.Krylov

end
