/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Order.LiminfLimsup

/-!
# The Bonsall cone spectral radius (Lam–Lou, Definition B.2.5(2),(3), p. 257)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
Definition B.2.5: "2. [...] we also define `‖f‖_K = sup{‖f(x)‖ : x ∈ K, ‖x‖ ≤ 1}`.
3. The Bonsall cone spectral radius is given by `r̃_K(f) = limsup_{n→∞} ‖fⁿ‖_K^{1/n}`. (B.3)"
Appendix C uses the same quantity `r̃_C(f)` for a map `f : C → C` on a closed cone `C ⊂ K`
(Lemma C.1.2(5): "Here `r̃_C(f)` is the Bonsall cone spectral radius given in (B.3)").

## Main definitions

* `ReactionDiffusionLib.LamLou.bonsallConeSpectralRadius`
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou

open Filter

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Definition B.2.5(2),(3)** (p. 257; used as `r̃_C(f)` in Appendix C). "we also
define `‖f‖_K = sup{‖f(x)‖ : x ∈ K, ‖x‖ ≤ 1}`. [...] The Bonsall cone spectral radius is given
by `r̃_K(f) = limsup_{n→∞} ‖fⁿ‖_K^{1/n}`. (B.3)"

Encoding.
* The cone is the parameter `C` (the book writes `K` in Appendix B and `C` in Appendix C); `fⁿ`
  is the `n`-fold composition `f^[n]`. Only the values of `f` on `C` matter when `f` maps `C`
  into `C`.
* The supremum and the `limsup` are taken in `ℝ≥0∞` (`‖·‖ₑ` is the extended norm), so the
  value is defined for every map; it is `⊤` when the suprema are unbounded. In the book's uses
  (compact, positively homogeneous maps) `‖f‖_K` is finite.
* `t ^ (1/n)` is `t ^ ((n : ℝ)⁻¹)`; the term `n = 0` does not affect the `limsup`. -/
noncomputable def bonsallConeSpectralRadius {X : Type*} [SeminormedAddCommGroup X]
    (C : Set X) (f : X → X) : ENNReal :=
  limsup (fun n : ℕ => (⨆ x ∈ C, ⨆ (_ : ‖x‖ ≤ 1), ‖f^[n] x‖ₑ) ^ ((n : ℝ)⁻¹)) atTop
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
