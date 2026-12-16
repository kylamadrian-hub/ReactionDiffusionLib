/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch04d.Local

/-!
# Products of `W^{1,2}_p(Ω)` functions with cut-offs

Krylov, GSM 96, proof of Theorem 4.3.12 (p. 112): "take a function `ζ ∈ C_0^∞(ℝ^{d+1})` such
that `ζ(0,0) = 1` and set `ζ_n(t,x) = ζ(t/n,x/n)`. Then `uζ_n ∈ W^{1,2}_q(ℝ^{d+1}_T)`" (for
`u ∈ W^{1,2}_p(ℝ^{d+1}_T)` and `q ≤ p`).

`isW12pSobolev_mul_loc`: for `u ∈ W^{1,2}_p(Ω)`, a `C^2` function `φ` vanishing with its
derivatives outside a ball, and `1 ≤ r ≤ p < ∞`, the product `uφ` is in `W^{1,2}_r(Ω)` with the
derivatives given by the Leibniz rule. `isW12pSobolev_mul_cutoff` is the case `φ = ζ_c`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov.Ch04d

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal

variable {d : ℕ}

/-- **Leibniz rule in `W^{1,2}`, with a change of exponent.** -/
theorem isW12pSobolev_mul_loc {Ω : Set (ℝ × (Fin d → ℝ))} {p r : ℝ≥0∞} (hr1 : 1 ≤ r)
    (hrp : r ≤ p) (hpt : p ≠ ∞) {u ut : ℝ × (Fin d → ℝ) → ℂ}
    {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ} {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p Ω u ut ux uxx) {φ : ℝ × (Fin d → ℝ) → ℝ} (hφ : IsC2Bdd φ) {R : ℝ}
    (h0 : IsLoc R φ) (h1 : IsLoc R (dT φ)) (h2 : ∀ i, IsLoc R (dX φ i))
    (h3 : ∀ i j, IsLoc R (dXX φ i j)) :
    IsW12pSobolev r Ω (fun z => u z * φ z) (fun z => ut z * φ z + u z * dT φ z)
      (fun i z => ux i z * φ z + u z * dX φ i z)
      (fun i j z => uxx i j z * φ z + ux i z * dX φ j z + (ux j z * dX φ i z +
        u z * dXX φ i j z)) := by
  obtain ⟨hu1, hu2, hu3, hu4, v, vt, vx, vxx, hv, hvL, c1, c2, c3, c4⟩ := hu
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
  have M : ∀ {g : ℝ × (Fin d → ℝ) → ℂ}, MemLp g p (volume.restrict Ω) →
      ∀ {ψ : ℝ × (Fin d → ℝ) → ℝ}, IsLoc R ψ →
        MemLp (fun z => g z * ψ z) r (volume.restrict Ω) :=
    fun hg _ hψ => hψ.memLp_mul hr0 hrp hpt hg
  have T : ∀ {f : ℕ → ℝ × (Fin d → ℝ) → ℂ} {g : ℝ × (Fin d → ℝ) → ℂ},
      (∀ n, MemLp (f n) p (volume.restrict Ω)) → MemLp g p (volume.restrict Ω) →
      Tendsto (fun n => eLpNorm (f n - g) p (volume.restrict Ω)) atTop (𝓝 0) →
      ∀ {ψ : ℝ × (Fin d → ℝ) → ℝ}, IsLoc R ψ →
        Tendsto (fun n => eLpNorm ((fun z => f n z * ψ z) - fun z => g z * ψ z) r
          (volume.restrict Ω)) atTop (𝓝 0) :=
    fun hf hg h _ hψ => hψ.tendsto_mul hr0 hrp hpt (fun n => (hf n).aestronglyMeasurable)
      hg.aestronglyMeasurable h
  refine ⟨M hu1 h0, (M hu2 h0).add (M hu1 h1), fun i => (M (hu3 i) h0).add (M hu1 (h2 i)),
    fun i j => ((M (hu4 i j) h0).add (M (hu3 i) (h2 j))).add ((M (hu3 j) (h2 i)).add
      (M hu1 (h3 i j))), fun n z => v n z * φ z, fun n z => vt n z * φ z + v n z * dT φ z,
    fun n i z => vx n i z * φ z + v n z * dX φ i z,
    fun n i j z => vxx n i j z * φ z + vx n i z * dX φ j z + (vx n j z * dX φ i z +
      v n z * dXX φ i j z), fun n => (hv n).mul_smooth hφ, fun n => ?_, T (fun n => (hvL n).1)
      hu1 c1 h0, ?_, fun i => ?_, fun i j => ?_⟩
  · obtain ⟨l1, l2, l3, l4⟩ := hvL n
    exact ⟨M l1 h0, (M l2 h0).add (M l1 h1), fun i => (M (l3 i) h0).add (M l1 (h2 i)),
      fun i j => ((M (l4 i j) h0).add (M (l3 i) (h2 j))).add ((M (l3 j) (h2 i)).add
        (M l1 (h3 i j)))⟩
  · exact tendsto_eLpNorm_add_sub_add (T (fun n => (hvL n).2.1) hu2 c2 h0)
      (T (fun n => (hvL n).1) hu1 c1 h1)
  · exact tendsto_eLpNorm_add_sub_add (T (fun n => (hvL n).2.2.1 i) (hu3 i) (c3 i) h0)
      (T (fun n => (hvL n).1) hu1 c1 (h2 i))
  · exact tendsto_eLpNorm_add_sub_add (tendsto_eLpNorm_add_sub_add
      (T (fun n => (hvL n).2.2.2 i j) (hu4 i j) (c4 i j) h0)
      (T (fun n => (hvL n).2.2.1 i) (hu3 i) (c3 i) (h2 j)))
      (tendsto_eLpNorm_add_sub_add (T (fun n => (hvL n).2.2.1 j) (hu3 j) (c3 j) (h2 i))
        (T (fun n => (hvL n).1) hu1 c1 (h3 i j)))

/-- **`u ζ_c ∈ W^{1,2}_r(Ω)`** for `u ∈ W^{1,2}_p(Ω)`, `1 ≤ r ≤ p < ∞`, `c > 0`. -/
theorem isW12pSobolev_mul_cutoff {Ω : Set (ℝ × (Fin d → ℝ))} {p r : ℝ≥0∞} (hr1 : 1 ≤ r)
    (hrp : r ≤ p) (hpt : p ≠ ∞) {u ut : ℝ × (Fin d → ℝ) → ℂ}
    {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ} {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p Ω u ut ux uxx) {c : ℝ} (hc : 0 < c) :
    IsW12pSobolev r Ω (fun z => u z * cutoff c z)
      (fun z => ut z * cutoff c z + u z * dT (cutoff c) z)
      (fun i z => ux i z * cutoff c z + u z * dX (cutoff c) i z)
      (fun i j z => uxx i j z * cutoff c z + ux i z * dX (cutoff c) j z +
        (ux j z * dX (cutoff c) i z + u z * dXX (cutoff c) i j z)) := by
  obtain ⟨C, -, hC⟩ := cutoff_props (d := d)
  obtain ⟨h0, h1, h2, h3⟩ := isLoc_cutoff (d := d) hc
  exact isW12pSobolev_mul_loc hr1 hrp hpt hu (hC c hc.le).1 h0 h1 h2 h3

end ReactionDiffusionLib.Krylov.Ch04d

end
