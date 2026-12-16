/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.MemW12p
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.IsBddContOn
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
public import Mathlib.Topology.Algebra.Monoid

/-!
# Basic API for `W^{1,2}_p(Ω)` (Krylov, Definition 2.2.1, p. 51)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Chapter 2, §2, p. 51: "As before for `u ∈ W^{r,k+2r}_p(Ω)` the Sobolev derivatives `D^α ∂_t^ρ u`
are introduced, the space provided with the norm (1) becomes a Banach space [...] Many other
properties of `W^k_p(Ω)` also translate almost literally to `W^{r,k+2r}_p(Ω)`."

This file proves the linear structure: `C^{1,2}(Ω̄)` (`IsC12BarWitness`) and `W^{1,2}_p(Ω)`
(`IsW12pSobolev`, `MemW12p`) are closed under sums and scalar multiples, with the Sobolev
derivatives adding and scaling accordingly; it defines the norm (1) of Definition 2.2.1
(`w12pNorm`); and it converts the coordinate-line derivatives of the definitions of Chapter 2 to
derivatives along the directions `(1, 0)` and `(0, e_i)` of `ℝ × ℝ^d`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Filter Topology
open scoped ENNReal

variable {d : ℕ}

/-! ### Bounded continuous functions extending to the closure -/

theorem IsBddContExtendsToClosure.zero (Ω : Set (ℝ × (Fin d → ℝ))) :
    IsBddContExtendsToClosure Ω 0 :=
  ⟨⟨0, fun _ _ => by simp⟩, continuousOn_const, 0, continuousOn_const, fun _ _ => rfl⟩

theorem IsBddContExtendsToClosure.add {Ω : Set (ℝ × (Fin d → ℝ))} {f g : ℝ × (Fin d → ℝ) → ℂ}
    (hf : IsBddContExtendsToClosure Ω f) (hg : IsBddContExtendsToClosure Ω g) :
    IsBddContExtendsToClosure Ω (f + g) := by
  obtain ⟨⟨C, hC⟩, hfc, F, hFc, hFe⟩ := hf
  obtain ⟨⟨D, hD⟩, hgc, G, hGc, hGe⟩ := hg
  refine ⟨⟨C + D, fun z hz => (norm_add_le _ _).trans (add_le_add (hC z hz) (hD z hz))⟩,
    hfc.add hgc, F + G, hFc.add hGc, fun z hz => ?_⟩
  simp [hFe hz, hGe hz]

theorem IsBddContExtendsToClosure.const_smul {Ω : Set (ℝ × (Fin d → ℝ))}
    {f : ℝ × (Fin d → ℝ) → ℂ} (hf : IsBddContExtendsToClosure Ω f) (c : ℂ) :
    IsBddContExtendsToClosure Ω (c • f) := by
  obtain ⟨⟨C, hC⟩, hfc, F, hFc, hFe⟩ := hf
  refine ⟨⟨‖c‖ * C, fun z hz => ?_⟩, hfc.const_smul c, c • F, hFc.const_smul c,
    fun z hz => ?_⟩
  · rw [Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (hC z hz) (norm_nonneg c)
  · simp [hFe hz]

/-! ### The class `C^{1,2}(Ω̄)` -/

theorem IsC12BarWitness.zero (Ω : Set (ℝ × (Fin d → ℝ))) :
    IsC12BarWitness Ω (0 : ℝ × (Fin d → ℝ) → ℂ) 0 0 0 :=
  ⟨fun _ _ => hasDerivAt_const _ _, fun _ _ _ => hasDerivAt_const _ _,
    fun _ _ _ _ => hasDerivAt_const _ _, IsBddContExtendsToClosure.zero Ω,
    IsBddContExtendsToClosure.zero Ω, fun _ => IsBddContExtendsToClosure.zero Ω,
    fun _ _ => IsBddContExtendsToClosure.zero Ω⟩

theorem IsC12BarWitness.add {Ω : Set (ℝ × (Fin d → ℝ))} {v vt w wt : ℝ × (Fin d → ℝ) → ℂ}
    {vx wx : Fin d → ℝ × (Fin d → ℝ) → ℂ} {vxx wxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hv : IsC12BarWitness Ω v vt vx vxx) (hw : IsC12BarWitness Ω w wt wx wxx) :
    IsC12BarWitness Ω (v + w) (vt + wt) (vx + wx) (vxx + wxx) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hv
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := hw
  exact ⟨fun z hz => (h1 z hz).add (k1 z hz), fun i z hz => (h2 i z hz).add (k2 i z hz),
    fun i j z hz => (h3 i j z hz).add (k3 i j z hz), h4.add k4, h5.add k5,
    fun i => (h6 i).add (k6 i), fun i j => (h7 i j).add (k7 i j)⟩

theorem IsC12BarWitness.const_smul {Ω : Set (ℝ × (Fin d → ℝ))} {v vt : ℝ × (Fin d → ℝ) → ℂ}
    {vx : Fin d → ℝ × (Fin d → ℝ) → ℂ} {vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hv : IsC12BarWitness Ω v vt vx vxx) (c : ℂ) :
    IsC12BarWitness Ω (c • v) (c • vt) (c • vx) (c • vxx) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hv
  exact ⟨fun z hz => (h1 z hz).const_smul c, fun i z hz => (h2 i z hz).const_smul c,
    fun i j z hz => (h3 i j z hz).const_smul c, h4.const_smul c, h5.const_smul c,
    fun i => (h6 i).const_smul c, fun i j => (h7 i j).const_smul c⟩

/-! ### The class `C^{1,2}(Ω)` (without the closure condition) -/

/-- **Krylov, p. 46: the class `C^{1,2}(Ω)`** (`r = 1`, `k = 0`), with the classical derivatives
as witnesses: `v`, `∂_t v = vt`, `D_i v = vx i`, `D_j D_i v = vxx i j` are bounded and continuous
in `Ω`. Unlike `IsC12BarWitness` (the class `C^{1,2}(Ω̄)`), no extension to `Ω̄` is required. -/
def IsC12Witness (Ω : Set (ℝ × (Fin d → ℝ))) (v vt : ℝ × (Fin d → ℝ) → ℂ)
    (vx : Fin d → ℝ × (Fin d → ℝ) → ℂ) (vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) : Prop :=
  (∀ z ∈ Ω, HasDerivAt (fun s : ℝ => v (s, z.2)) (vt z) z.1) ∧
  (∀ i, ∀ z ∈ Ω,
    HasDerivAt (fun s : ℝ => v (z.1, Function.update z.2 i s)) (vx i z) (z.2 i)) ∧
  (∀ i j, ∀ z ∈ Ω,
    HasDerivAt (fun s : ℝ => vx i (z.1, Function.update z.2 j s)) (vxx i j z) (z.2 j)) ∧
  IsBddContOn Ω v ∧ IsBddContOn Ω vt ∧ (∀ i, IsBddContOn Ω (vx i)) ∧
  ∀ i j, IsBddContOn Ω (vxx i j)

theorem IsBddContExtendsToClosure.isBddContOn {Ω : Set (ℝ × (Fin d → ℝ))}
    {g : ℝ × (Fin d → ℝ) → ℂ} (hg : IsBddContExtendsToClosure Ω g) : IsBddContOn Ω g :=
  ⟨hg.1, hg.2.1⟩

/-- `C^{1,2}(Ω̄) ⊆ C^{1,2}(Ω)`. -/
theorem IsC12BarWitness.isC12Witness {Ω : Set (ℝ × (Fin d → ℝ))} {v vt : ℝ × (Fin d → ℝ) → ℂ}
    {vx : Fin d → ℝ × (Fin d → ℝ) → ℂ} {vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hv : IsC12BarWitness Ω v vt vx vxx) : IsC12Witness Ω v vt vx vxx :=
  ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1.isBddContOn, hv.2.2.2.2.1.isBddContOn,
    fun i => (hv.2.2.2.2.2.1 i).isBddContOn, fun i j => (hv.2.2.2.2.2.2 i j).isBddContOn⟩

/-! ### Convergence in `L_p` of sums and multiples -/

section Tendsto

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞}

theorem tendsto_eLpNorm_add_sub_add {f g : ℕ → X → ℂ} {F G : X → ℂ}
    (hf : Tendsto (fun n => eLpNorm (f n - F) p μ) atTop (𝓝 0))
    (hg : Tendsto (fun n => eLpNorm (g n - G) p μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm ((f n + g n) - (F + G)) p μ) atTop (𝓝 0) := by
  have hup : Tendsto (fun n => ENNReal.LpAddConst p *
      (eLpNorm (f n - F) p μ + eLpNorm (g n - G) p μ)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (hf.add hg) (Or.inr (ENNReal.LpAddConst_lt_top p).ne)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun _ => bot_le)
    fun n => ?_
  rw [add_sub_add_comm]
  exact eLpNorm_add_le' p

theorem tendsto_eLpNorm_smul_sub_smul {f : ℕ → X → ℂ} {F : X → ℂ}
    (hf : Tendsto (fun n => eLpNorm (f n - F) p μ) atTop (𝓝 0)) (c : ℂ) :
    Tendsto (fun n => eLpNorm (c • f n - c • F) p μ) atTop (𝓝 0) := by
  simp_rw [← smul_sub, eLpNorm_const_smul]
  simpa using ENNReal.Tendsto.const_mul hf (Or.inr eNorm_ne_top)

end Tendsto

/-! ### The space `W^{1,2}_p(Ω)` -/

theorem IsW12pSobolev.zero (p : ℝ≥0∞) (Ω : Set (ℝ × (Fin d → ℝ))) :
    IsW12pSobolev p Ω (0 : ℝ × (Fin d → ℝ) → ℂ) 0 0 0 :=
  ⟨MemLp.zero, MemLp.zero, fun _ => MemLp.zero, fun _ _ => MemLp.zero, fun _ => 0, fun _ => 0,
    fun _ => 0, fun _ => 0, fun _ => IsC12BarWitness.zero Ω,
    fun _ => ⟨MemLp.zero, MemLp.zero, fun _ => MemLp.zero, fun _ _ => MemLp.zero⟩,
    by simp, by simp, fun _ => by simp, fun _ _ => by simp⟩

theorem IsW12pSobolev.add {p : ℝ≥0∞} {Ω : Set (ℝ × (Fin d → ℝ))}
    {u ut w wt : ℝ × (Fin d → ℝ) → ℂ} {ux wx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx wxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p Ω u ut ux uxx) (hw : IsW12pSobolev p Ω w wt wx wxx) :
    IsW12pSobolev p Ω (u + w) (ut + wt) (ux + wx) (uxx + wxx) := by
  obtain ⟨hu1, hu2, hu3, hu4, v, vt, vx, vxx, hv, hvL, hc1, hc2, hc3, hc4⟩ := hu
  obtain ⟨hw1, hw2, hw3, hw4, v', vt', vx', vxx', hv', hvL', hd1, hd2, hd3, hd4⟩ := hw
  exact ⟨hu1.add hw1, hu2.add hw2, fun i => (hu3 i).add (hw3 i),
    fun i j => (hu4 i j).add (hw4 i j), fun n => v n + v' n, fun n => vt n + vt' n,
    fun n => vx n + vx' n, fun n => vxx n + vxx' n, fun n => (hv n).add (hv' n),
    fun n => ⟨(hvL n).1.add (hvL' n).1, (hvL n).2.1.add (hvL' n).2.1,
      fun i => ((hvL n).2.2.1 i).add ((hvL' n).2.2.1 i),
      fun i j => ((hvL n).2.2.2 i j).add ((hvL' n).2.2.2 i j)⟩,
    tendsto_eLpNorm_add_sub_add hc1 hd1, tendsto_eLpNorm_add_sub_add hc2 hd2,
    fun i => tendsto_eLpNorm_add_sub_add (hc3 i) (hd3 i),
    fun i j => tendsto_eLpNorm_add_sub_add (hc4 i j) (hd4 i j)⟩

theorem IsW12pSobolev.const_smul {p : ℝ≥0∞} {Ω : Set (ℝ × (Fin d → ℝ))}
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} (hu : IsW12pSobolev p Ω u ut ux uxx) (c : ℂ) :
    IsW12pSobolev p Ω (c • u) (c • ut) (c • ux) (c • uxx) := by
  obtain ⟨hu1, hu2, hu3, hu4, v, vt, vx, vxx, hv, hvL, hc1, hc2, hc3, hc4⟩ := hu
  exact ⟨hu1.const_smul c, hu2.const_smul c, fun i => (hu3 i).const_smul c,
    fun i j => (hu4 i j).const_smul c, fun n => c • v n, fun n => c • vt n,
    fun n => c • vx n, fun n => c • vxx n, fun n => (hv n).const_smul c,
    fun n => ⟨(hvL n).1.const_smul c, (hvL n).2.1.const_smul c,
      fun i => ((hvL n).2.2.1 i).const_smul c, fun i j => ((hvL n).2.2.2 i j).const_smul c⟩,
    tendsto_eLpNorm_smul_sub_smul hc1 c, tendsto_eLpNorm_smul_sub_smul hc2 c,
    fun i => tendsto_eLpNorm_smul_sub_smul (hc3 i) c,
    fun i j => tendsto_eLpNorm_smul_sub_smul (hc4 i j) c⟩

theorem IsW12pSobolev.neg {p : ℝ≥0∞} {Ω : Set (ℝ × (Fin d → ℝ))}
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} (hu : IsW12pSobolev p Ω u ut ux uxx) :
    IsW12pSobolev p Ω (-u) (-ut) (-ux) (-uxx) := by
  simpa using hu.const_smul (-1)

theorem IsW12pSobolev.sub {p : ℝ≥0∞} {Ω : Set (ℝ × (Fin d → ℝ))}
    {u ut w wt : ℝ × (Fin d → ℝ) → ℂ} {ux wx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx wxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p Ω u ut ux uxx) (hw : IsW12pSobolev p Ω w wt wx wxx) :
    IsW12pSobolev p Ω (u - w) (ut - wt) (ux - wx) (uxx - wxx) := by
  simpa [sub_eq_add_neg] using hu.add hw.neg

theorem MemW12p.add {p : ℝ≥0∞} {Ω : Set (ℝ × (Fin d → ℝ))} {u w : ℝ × (Fin d → ℝ) → ℂ}
    (hu : MemW12p p Ω u) (hw : MemW12p p Ω w) : MemW12p p Ω (u + w) := by
  obtain ⟨ut, ux, uxx, hu⟩ := hu
  obtain ⟨wt, wx, wxx, hw⟩ := hw
  exact ⟨_, _, _, hu.add hw⟩

theorem MemW12p.const_smul {p : ℝ≥0∞} {Ω : Set (ℝ × (Fin d → ℝ))} {u : ℝ × (Fin d → ℝ) → ℂ}
    (hu : MemW12p p Ω u) (c : ℂ) : MemW12p p Ω (c • u) := by
  obtain ⟨ut, ux, uxx, hu⟩ := hu
  exact ⟨_, _, _, hu.const_smul c⟩

/-! ### The norm (1) of Definition 2.2.1 -/

/-- The norm (1) of Krylov, Definition 2.2.1 (p. 51), for `r = 1`, `k = 0`, evaluated on a tuple
`(u, u_t, u_x, u_xx)`: `‖u‖ + ‖u_t‖ + Σ_i ‖D_i u‖ + Σ_{i,j} ‖D_j D_i u‖` in `L_p(Ω)`. The
second-order terms are summed over ordered pairs `(i, j)` (an equivalent norm). -/
noncomputable def w12pNorm (p : ℝ≥0∞) (Ω : Set (ℝ × (Fin d → ℝ))) (u ut : ℝ × (Fin d → ℝ) → ℂ)
    (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ) (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) : ℝ≥0∞ :=
  eLpNorm u p (volume.restrict Ω) + eLpNorm ut p (volume.restrict Ω) +
    ∑ i, eLpNorm (ux i) p (volume.restrict Ω) +
    ∑ i, ∑ j, eLpNorm (uxx i j) p (volume.restrict Ω)

/-- The defining sequence converges to `u` in the norm (1) of Definition 2.2.1. -/
theorem IsW12pSobolev.exists_tendsto_w12pNorm {p : ℝ≥0∞} {Ω : Set (ℝ × (Fin d → ℝ))}
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} (hu : IsW12pSobolev p Ω u ut ux uxx) :
    ∃ (v vt : ℕ → ℝ × (Fin d → ℝ) → ℂ) (vx : ℕ → Fin d → ℝ × (Fin d → ℝ) → ℂ)
      (vxx : ℕ → Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ),
      (∀ n, IsC12BarWitness Ω (v n) (vt n) (vx n) (vxx n)) ∧
      Tendsto (fun n => w12pNorm p Ω (v n - u) (vt n - ut) (vx n - ux) (vxx n - uxx)) atTop
        (𝓝 0) := by
  obtain ⟨-, -, -, -, v, vt, vx, vxx, hv, -, hc1, hc2, hc3, hc4⟩ := hu
  refine ⟨v, vt, vx, vxx, hv, ?_⟩
  have h3 : Tendsto (fun n => ∑ i, eLpNorm ((vx n - ux) i) p (volume.restrict Ω)) atTop
      (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ => hc3 i
  have h4 : Tendsto (fun n => ∑ i, ∑ j, eLpNorm ((vxx n - uxx) i j) p (volume.restrict Ω))
      atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ =>
      tendsto_finsetSum Finset.univ fun j _ => hc4 i j
  simpa [w12pNorm] using ((hc1.add hc2).add h3).add h4

/-! ### Coordinate-line derivatives as derivatives along directions of `ℝ × ℝ^d` -/

/-- The time derivative `∂_t v` of `IsC12BarWitness` as a derivative along `(1, 0)`. -/
theorem hasDerivAt_dir_time {f : ℝ × (Fin d → ℝ) → ℂ} {c : ℂ} {z : ℝ × (Fin d → ℝ)}
    (h : HasDerivAt (fun s : ℝ => f (s, z.2)) c z.1) :
    HasDerivAt (fun s : ℝ => f (z + s • ((1 : ℝ), (0 : Fin d → ℝ)))) c 0 := by
  have h1 : HasDerivAt (fun s : ℝ => f (s, z.2)) c (0 + z.1) := by rwa [zero_add]
  convert h1.comp_add_const 0 z.1 using 1
  funext s
  simp only [Prod.smul_mk, smul_eq_mul, mul_one, smul_zero]
  congr 1
  ext <;> simp [add_comm]

/-- The spatial derivative `D_i v` of `IsC12BarWitness` as a derivative along `(0, e_i)`. -/
theorem hasDerivAt_dir_space {f : ℝ × (Fin d → ℝ) → ℂ} {c : ℂ} {z : ℝ × (Fin d → ℝ)} (i : Fin d)
    (h : HasDerivAt (fun s : ℝ => f (z.1, Function.update z.2 i s)) c (z.2 i)) :
    HasDerivAt (fun s : ℝ => f (z + s • ((0 : ℝ), (Pi.single i 1 : Fin d → ℝ)))) c 0 := by
  have h1 : HasDerivAt (fun s : ℝ => f (z.1, Function.update z.2 i s)) c (0 + z.2 i) := by
    rwa [zero_add]
  convert h1.comp_add_const 0 (z.2 i) using 1
  funext s
  congr 1
  ext j
  · simp
  · by_cases hj : j = i
    · subst hj; simp [add_comm]
    · simp [hj]

/-- The spatial derivative along coordinate lines on `ℝ^d` as a derivative along `e_i`. -/
theorem hasDerivAt_dir_coord {f : (Fin d → ℝ) → ℂ} {c : ℂ} {x : Fin d → ℝ} (i : Fin d)
    (h : HasDerivAt (fun s : ℝ => f (Function.update x i s)) c (x i)) :
    HasDerivAt (fun s : ℝ => f (x + s • (Pi.single i 1 : Fin d → ℝ))) c 0 := by
  have h1 : HasDerivAt (fun s : ℝ => f (Function.update x i s)) c (0 + x i) := by
    rwa [zero_add]
  convert h1.comp_add_const 0 (x i) using 1
  funext s
  congr 1
  ext j
  by_cases hj : j = i
  · subst hj; simp [add_comm]
  · simp [hj]

end ReactionDiffusionLib.Krylov

end
