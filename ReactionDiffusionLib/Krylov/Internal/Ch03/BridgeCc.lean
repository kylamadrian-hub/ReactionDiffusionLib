/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Support

/-!
# Real and imaginary parts of compactly supported continuous functions

`C_c(X; ℂ)` and `C_c(X; ℝ)`: the real and imaginary parts of `f ∈ C_c(X; ℂ)` lie in `C_c(X; ℝ)`,
and `g₁ + i g₂ ∈ C_c(X; ℂ)` for `g₁, g₂ ∈ C_c(X; ℝ)` (used for `𝕃 = C_c` in Krylov,
Examples 3.1.2 and 3.1.3).
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

variable {X : Type*} [TopologicalSpace X]

theorem ccRe_im {f : X → ℂ} (hf : f ∈ {f : X → ℂ | Continuous f ∧ HasCompactSupport f}) :
    (fun x => (f x).re) ∈ {g : X → ℝ | Continuous g ∧ HasCompactSupport g} ∧
      (fun x => (f x).im) ∈ {g : X → ℝ | Continuous g ∧ HasCompactSupport g} :=
  ⟨⟨Complex.continuous_re.comp hf.1, hf.2.comp_left Complex.zero_re⟩,
    ⟨Complex.continuous_im.comp hf.1, hf.2.comp_left Complex.zero_im⟩⟩

theorem cc_mk {g₁ g₂ : X → ℝ} (hg₁ : g₁ ∈ {g : X → ℝ | Continuous g ∧ HasCompactSupport g})
    (hg₂ : g₂ ∈ {g : X → ℝ | Continuous g ∧ HasCompactSupport g}) :
    (fun x => (g₁ x : ℂ) + (g₂ x : ℂ) * Complex.I) ∈
      {f : X → ℂ | Continuous f ∧ HasCompactSupport f} :=
  ⟨(Complex.continuous_ofReal.comp hg₁.1).add
      ((Complex.continuous_ofReal.comp hg₂.1).mul continuous_const),
    (hg₁.2.comp_left Complex.ofReal_zero).add
      ((hg₂.2.comp_left Complex.ofReal_zero).mul_right)⟩

end ReactionDiffusionLib.Krylov

end
