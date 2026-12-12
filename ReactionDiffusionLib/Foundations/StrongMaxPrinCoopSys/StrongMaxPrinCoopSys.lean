/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.StrongMaxPrinCoopSys.StrongMaxPrinScalar
public import ReactionDiffusionLib.Foundations.SharedDefs.MetzlerIrreducibleJacobian

/-!
# The strong maximum principle for weakly coupled cooperative systems

**Part (b)** (`smp_system`). Let `Z ≥ 0` (components `Z_k`, `k ∈ ι` finite) be `C^{2,1}` with

    Z_{k,t} − d_k Z_{k,yy} − c Z_{k,y} − Σ_j B_{kj}(t,y) Z_j ≥ 0,

`d_k > 0`, `B` bounded and Metzler. Then

1. `Z_k(t₀,y₀) = 0 ⇒ Z_k ≡ 0` on `(−∞,t₀] × ℝ`;
2. if moreover `B(t₀,y₀)` is irreducible and some `Z_k(t₀,y₀) = 0`, then `Z ≡ 0` on
   `(−∞,t₀] × ℝ`.

Item 2 needs irreducibility only at the touching point `(t₀, y₀)`, which is weaker than
irreducibility of `B` at every point of the region.
-/

public section

namespace ReactionDiffusionLib.MaxPrin

open Set Real Comparison

/-- A function vanishing on `(−∞, t₀]` has zero derivative at `t₀`. -/
private theorem deriv_eq_zero_of_left {f : ℝ → ℝ} {f' t₀ : ℝ} (hf : HasDerivAt f f' t₀)
    (h0 : ∀ s, s ≤ t₀ → f s = 0) : f' = 0 := by
  have h1 : HasDerivWithinAt f f' (Iic t₀) t₀ := hf.hasDerivWithinAt
  have h2 : HasDerivWithinAt f 0 (Iic t₀) t₀ :=
    (hasDerivWithinAt_const t₀ (Iic t₀) (0 : ℝ)).congr (fun s hs => h0 s hs) (h0 t₀ le_rfl)
  exact (uniqueDiffWithinAt_Iic t₀).eq_deriv _ h1 h2

/-- A function vanishing identically has zero derivative. -/
private theorem deriv_eq_zero_of_eq {f : ℝ → ℝ} {f' y : ℝ} (hf : HasDerivAt f f' y)
    (h0 : ∀ z, f z = 0) : f' = 0 := by
  have : f = fun _ => 0 := funext h0
  rw [this] at hf
  exact hf.unique (hasDerivAt_const _ _)

theorem smp_system {ι : Type*} [Fintype ι] {c Bm : ℝ} {d : ι → ℝ}
    {Z : ℝ × ℝ → ι → ℝ} {Zt Zy Zyy : ι → ℝ × ℝ → ℝ} {B : ℝ × ℝ → ι → ι → ℝ}
    (hd : ∀ k, 0 < d k) (hZ : ∀ k, HasC21 (fun p => Z p k) (Zt k) (Zy k) (Zyy k) univ)
    (hnn : ∀ p k, 0 ≤ Z p k) (hBb : ∀ p k j, |B p k j| ≤ Bm) (hM : ∀ p, IsMetzler (B p))
    (hsup : ∀ p k, 0 ≤ Zt k p - d k * Zyy k p - c * Zy k p - ∑ j, B p k j * Z p j) :
    (∀ k t₀ y₀, Z (t₀, y₀) k = 0 → ∀ t y, t ≤ t₀ → Z (t, y) k = 0) ∧
      (∀ t₀ y₀, IsIrreducible (B (t₀, y₀)) → (∃ k, Z (t₀, y₀) k = 0) →
        ∀ k t y, t ≤ t₀ → Z (t, y) k = 0) := by
  classical
  -- the off-diagonal part is nonnegative
  have hsplit : ∀ p k, B p k k * Z p k ≤ ∑ j, B p k j * Z p j := by
    intro p k
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have : 0 ≤ ∑ j ∈ Finset.univ.erase k, B p k j * Z p j :=
      Finset.sum_nonneg fun j hj =>
        mul_nonneg (hM p k j (Finset.ne_of_mem_erase hj).symm) (hnn p j)
    linarith
  have part1 : ∀ k t₀ y₀, Z (t₀, y₀) k = 0 → ∀ t y, t ≤ t₀ → Z (t, y) k = 0 := by
    intro k t₀ y₀ h0
    refine smp_scalar (c := c) (b := fun p => B p k k) (B := Bm) (hd k) (hZ k) (fun p => hnn p k)
      (fun p => hBb p k k) (fun p => ?_) h0
    have := hsup p k
    have := hsplit p k
    linarith
  refine ⟨part1, ?_⟩
  intro t₀ y₀ hirr ⟨k₀, hk₀⟩
  set p₀ : ℝ × ℝ := (t₀, y₀)
  set S : Set ι := {j | Z p₀ j = 0}
  -- every component vanishing at `p₀` has zero derivatives there
  have hzero : ∀ i ∈ S, Zt i p₀ = 0 ∧ Zy i p₀ = 0 ∧ Zyy i p₀ = 0 := by
    intro i hi
    have hv := part1 i t₀ y₀ hi
    have hline : ∀ y, Z (t₀, y) i = 0 := fun y => hv t₀ y le_rfl
    have hyv : ∀ y, Zy i (t₀, y) = 0 := fun y =>
      deriv_eq_zero_of_eq ((hZ i).hasDerivAt_x (t₀, y) trivial) hline
    refine ⟨deriv_eq_zero_of_left ((hZ i).hasDerivAt_t p₀ trivial) fun s hs => hv s y₀ hs,
      hyv y₀, deriv_eq_zero_of_eq ((hZ i).hasDerivAt_xx p₀ trivial) hyv⟩
  -- every component vanishes at `p₀`
  have hall : ∀ j, Z p₀ j = 0 := by
    by_contra hne
    push Not at hne
    obtain ⟨j₀, hj₀⟩ := hne
    obtain ⟨i, hi, j, hj, hB⟩ := hirr S ⟨k₀, hk₀⟩ ⟨j₀, hj₀⟩
    obtain ⟨ht, hy, hyy⟩ := hzero i hi
    have h1 := hsup p₀ i
    rw [ht, hy, hyy] at h1
    have hterm : ∀ l ∈ Finset.univ, 0 ≤ B p₀ i l * Z p₀ l := by
      intro l _
      by_cases hl : l = i
      · subst hl; rw [show Z p₀ l = 0 from hi, mul_zero]
      · exact mul_nonneg (hM p₀ i l (Ne.symm hl)) (hnn p₀ l)
    have hsum0 : ∑ l, B p₀ i l * Z p₀ l = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg hterm)
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg hterm).1 hsum0 j (Finset.mem_univ j)
    have hZj : Z p₀ j ≠ 0 := hj
    exact hB ((mul_eq_zero.1 hj0).resolve_right hZj)
  intro k t y ht
  exact part1 k t₀ y₀ (hall k) t y ht

end ReactionDiffusionLib.MaxPrin
