/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Cutoffs
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.PieceAssembly
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.MarginPieces
public import ReactionDiffusionLib.ParabolicOblique.Internal.Flatten.FiniteT

/-!
# Lattice families of cut-offs

A lattice family of cut-offs at every scale, with doubled boxes and bounded mixed
derivatives.

Sections, in dependency order (each keeps its own docstring, `open`s and
`variable`s):

* A lattice family of cut-offs at every scale
* The lattice family with doubled boxes
* The lattice family with doubled boxes: the mixed derivatives

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008.
-/

/-!
## A lattice family of cut-offs at every scale

Let `η_o` (`o` in a finite type `κ`) be `C²` compactly supported functions with values in
`[0, 1]` and `Σ_o η_o = 1` on `Ω̄`, and let `ϑ_j(t) = ψ(t/r − j)` be the windows of
`TimeWindow`. For `m = (j, k, o) ∈ ℤ × ℤ^d × κ` put
`φ_m(t, x) = |κ| ϑ_j(t) Π_i ϑ_{k_i}(x_i) η_o(x)` (`latCut`) with the closed box
`S_m = {|t/r − j| ≤ 1, |x_i/r − k_i| ≤ 1, x ∈ supp η_o}` (`latSupp`), a box of radius `r`
around `(r j, r k)`. Then (`hasCutFamily_lattice`), for every `r > 0`:
* each `φ_m` is `C²`, `|φ_m| ≤ |κ| 1_{S_m}`, and its derivatives are bounded by `Λ 1_{S_m}`
  with `Λ = Λ(r)` independent of `m`;
* `Σ_m |φ_m|^q ≥ 1` on `ℝ × Ω̄` (take `j = round(t/r)`, `k = round(x/r)` and `o` with
  `η_o(x) ≥ 1/|κ|`);
* `Σ_m 1_{S_m} ≤ 3 · 3^d · |κ|` (bounded overlap).
The normalisation `|κ|` and the overlap constant do not depend on `r`; only `Λ` does. This is
the family needed by `exists_estimate_of_pieces`, where the scale is chosen after the overlap
constant.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §8.4 (partitions of unity; elliptic case).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {d : ℕ}

/-! ### `C²` functions with compact support -/

/-- A `C²` function with compact support on `ℝ^{d+1}` is a bounded `C²` multiplier. -/
theorem isC2Bdd_of_hasCompactSupport {φ : ℝ × (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) : IsC2Bdd φ := by
  obtain ⟨C0, hC0⟩ := hφ.continuous.bounded_above_of_compact_support hc
  obtain ⟨C1, hC1⟩ := (hφ.continuous_fderiv (by norm_num)).bounded_above_of_compact_support
    (hc.fderiv (𝕜 := ℝ))
  have hg : ∀ i, ContDiff ℝ 1 (dX φ i) := fun i =>
    (hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hgs : ∀ i, HasCompactSupport (dX φ i) := fun i => by
    refine hc.fderiv (𝕜 := ℝ) |>.mono' fun x hx => ?_
    by_contra h
    exact hx (by simp [dX, image_eq_zero_of_notMem_tsupport h])
  have hC2 : ∀ i, ∃ C, ∀ x, ‖fderiv ℝ (dX φ i) x‖ ≤ C := fun i =>
    ((hg i).continuous_fderiv one_ne_zero).bounded_above_of_compact_support
      ((hgs i).fderiv (𝕜 := ℝ))
  refine ⟨hφ, ⟨C0, fun z => hC0 z⟩, ⟨C1 * ‖(dirT : ℝ × (Fin d → ℝ))‖, fun z => ?_⟩,
    fun i => ⟨C1 * ‖(dirX i : ℝ × (Fin d → ℝ))‖, fun z => ?_⟩, fun i j => ?_⟩
  · rw [dT, ← Real.norm_eq_abs]
    exact ((fderiv ℝ φ z).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hC1 _) (norm_nonneg _))
  · rw [dX, ← Real.norm_eq_abs]
    exact ((fderiv ℝ φ z).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hC1 _) (norm_nonneg _))
  · obtain ⟨C, hC⟩ := hC2 i
    refine ⟨C * ‖(dirX j : ℝ × (Fin d → ℝ))‖, fun z => ?_⟩
    rw [dXX, ← Real.norm_eq_abs]
    exact ((fderiv ℝ (dX φ i) z).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hC z) (norm_nonneg _))

/-- One bound for a bounded `C²` multiplier and all its derivatives. -/
theorem IsC2Bdd.exists_bound {φ : ℝ × (Fin d → ℝ) → ℝ} (hφ : IsC2Bdd φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z, |φ z| ≤ M ∧ |dT φ z| ≤ M ∧ (∀ i, |dX φ i z| ≤ M) ∧
      ∀ i k, |dXX φ i k z| ≤ M := by
  obtain ⟨-, ⟨C0, h0⟩, ⟨Ct, ht⟩, hx, hxx⟩ := hφ
  choose Cx hCx using hx
  choose Cxx hCxx using hxx
  set M := |C0| + |Ct| + ∑ i, |Cx i| + ∑ i, ∑ k, |Cxx i k|
  have s1 : ∀ i, |Cx i| ≤ ∑ i, |Cx i| := fun i =>
    Finset.single_le_sum (f := fun i => |Cx i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have s2 : ∀ i k, |Cxx i k| ≤ ∑ i, ∑ k, |Cxx i k| := fun i k =>
    (Finset.single_le_sum (f := fun k => |Cxx i k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ k)).trans (Finset.single_le_sum (f := fun i => ∑ k, |Cxx i k|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  have p1 : 0 ≤ ∑ i, |Cx i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have p2 : 0 ≤ ∑ i, ∑ k, |Cxx i k| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have a0 := abs_nonneg C0
  have at' := abs_nonneg Ct
  refine ⟨M, by positivity, fun z => ⟨?_, ?_, fun i => ?_, fun i k => ?_⟩⟩
  · linarith [h0 z, le_abs_self C0]
  · linarith [ht z, le_abs_self Ct]
  · linarith [hCx i z, le_abs_self (Cx i), s1 i]
  · linarith [hCxx i k z, le_abs_self (Cxx i k), s2 i k]

/-! ### Derivatives of products -/

theorem dX_add {A B : ℝ × (Fin d → ℝ) → ℝ} {z : ℝ × (Fin d → ℝ)}
    (hA : DifferentiableAt ℝ A z) (hB : DifferentiableAt ℝ B z) (i : Fin d) :
    dX (fun z => A z + B z) i z = dX A i z + dX B i z := by
  rw [dX, show (fun z => A z + B z) = A + B from rfl, fderiv_add hA hB]; rfl

theorem dXX_mul {A B : ℝ × (Fin d → ℝ) → ℝ} (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B)
    (i k : Fin d) (z : ℝ × (Fin d → ℝ)) :
    dXX (fun z => A z * B z) i k z = A z * dXX B i k z + dX B i z * dX A k z +
      (B z * dXX A i k z + dX A i z * dX B k z) := by
  have hA1 : Differentiable ℝ A := hA.differentiable two_ne_zero
  have hB1 : Differentiable ℝ B := hB.differentiable two_ne_zero
  have hAx : ∀ i, Differentiable ℝ (dX A i) := fun i =>
    ((hA.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
      one_ne_zero
  have hBx : ∀ i, Differentiable ℝ (dX B i) := fun i =>
    ((hB.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
      one_ne_zero
  have e : dX (fun z => A z * B z) i = fun z => A z * dX B i z + B z * dX A i z :=
    funext fun z => dX_mul (hA1 z) (hB1 z) i
  rw [dXX, e]
  change dX (fun z => A z * dX B i z + B z * dX A i z) k z = _
  calc dX (fun z => A z * dX B i z + B z * dX A i z) k z
      = dX (fun z => A z * dX B i z) k z + dX (fun z => B z * dX A i z) k z :=
        dX_add ((hA1 z).mul (hBx i z)) ((hB1 z).mul (hAx i z)) k
    _ = _ := by
        rw [dX_mul (hA1 z) (hBx i z), dX_mul (hB1 z) (hAx i z)]
        rfl

/-- **Derivative bounds of a product** of two `C²` functions with bounds `M_A`, `M_B`. -/
theorem abs_derivs_mul_le {A B : ℝ × (Fin d → ℝ) → ℝ} (hA : ContDiff ℝ 2 A)
    (hB : ContDiff ℝ 2 B) {MA MB : ℝ} (hMA : 0 ≤ MA)
    (bA : ∀ z, |A z| ≤ MA ∧ |dT A z| ≤ MA ∧ (∀ i, |dX A i z| ≤ MA) ∧
      ∀ i k, |dXX A i k z| ≤ MA)
    (bB : ∀ z, |B z| ≤ MB ∧ |dT B z| ≤ MB ∧ (∀ i, |dX B i z| ≤ MB) ∧
      ∀ i k, |dXX B i k z| ≤ MB) (z : ℝ × (Fin d → ℝ)) :
    |dT (fun z => A z * B z) z| ≤ 4 * (MA * MB) ∧
      (∀ i, |dX (fun z => A z * B z) i z| ≤ 4 * (MA * MB)) ∧
      ∀ i k, |dXX (fun z => A z * B z) i k z| ≤ 4 * (MA * MB) := by
  have hA1 : Differentiable ℝ A := hA.differentiable two_ne_zero
  have hB1 : Differentiable ℝ B := hB.differentiable two_ne_zero
  obtain ⟨a0, at', ax, axx⟩ := bA z
  obtain ⟨b0, bt, bx, bxx⟩ := bB z
  have hMB : 0 ≤ MB := (abs_nonneg _).trans b0
  have hm : 0 ≤ MA * MB := mul_nonneg hMA hMB
  have pr : ∀ x y : ℝ, |x| ≤ MA → |y| ≤ MB → |x * y| ≤ MA * MB := fun x y hx hy => by
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) hMA
  have pr' : ∀ x y : ℝ, |x| ≤ MB → |y| ≤ MA → |x * y| ≤ MA * MB := fun x y hx hy => by
    rw [abs_mul, mul_comm MA]; exact mul_le_mul hx hy (abs_nonneg _) hMB
  refine ⟨?_, fun i => ?_, fun i k => ?_⟩
  · rw [dT_mul (hA1 z) (hB1 z)]
    refine (abs_add_le _ _).trans ?_
    linarith [pr _ _ a0 bt, pr' _ _ b0 at']
  · rw [dX_mul (hA1 z) (hB1 z)]
    refine (abs_add_le _ _).trans ?_
    linarith [pr _ _ a0 (bx i), pr' _ _ b0 (ax i)]
  · rw [dXX_mul hA hB]
    have h4 : ∀ a b c e : ℝ, |a + b + (c + e)| ≤ |a| + |b| + (|c| + |e|) := fun a b c e =>
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))
    refine (h4 _ _ _ _).trans ?_
    linarith [pr _ _ a0 (bxx i k), pr' _ _ b0 (axx i k), pr' _ _ (bx i) (ax k),
      pr _ _ (ax i) (bx k)]

/-! ### The lattice bump -/

/-- The bump `ϑ_0(t) Π_i ϑ_0(x_i)` of the lattice family. -/
noncomputable def latBump (r : ℝ) (z : ℝ × (Fin d → ℝ)) : ℝ :=
  tWin r 0 z.1 * ∏ i, tWin r 0 (z.2 i)

/-- The shift `−(r j, r k)` moving the bump to the lattice point `(r j, r k)`. -/
def latShift (r : ℝ) (j : ℤ) (k : Fin d → ℤ) : ℝ × (Fin d → ℝ) :=
  (-(r * j), fun i => -(r * k i))

theorem tWin_shift {r : ℝ} (hr : r ≠ 0) (j : ℤ) (t : ℝ) :
    tWin r 0 (t + -(r * j)) = tWin r j t := by
  simp only [tWin, Int.cast_zero, sub_zero]
  congr 1
  field_simp
  ring

theorem latBump_shift {r : ℝ} (hr : r ≠ 0) (j : ℤ) (k : Fin d → ℤ) (z : ℝ × (Fin d → ℝ)) :
    latBump r (z + latShift r j k) = tWin r j z.1 * ∏ i, tWin r (k i) (z.2 i) := by
  simp only [latBump, latShift, Prod.fst_add, Prod.snd_add, Pi.add_apply, tWin_shift hr]

theorem latBump_nonneg (r : ℝ) (z : ℝ × (Fin d → ℝ)) : 0 ≤ latBump r z :=
  mul_nonneg (tWin_nonneg _ _ _) (Finset.prod_nonneg fun _ _ => tWin_nonneg _ _ _)

theorem latBump_le_one (r : ℝ) (z : ℝ × (Fin d → ℝ)) : latBump r z ≤ 1 :=
  calc latBump r z ≤ 1 * 1 :=
        mul_le_mul (tWin_le_one _ _ _)
          (Finset.prod_le_one₀ (fun _ _ => tWin_nonneg _ _ _) fun _ _ => tWin_le_one _ _ _)
          (Finset.prod_nonneg fun _ _ => tWin_nonneg _ _ _) zero_le_one
    _ = 1 := one_mul 1

theorem contDiff_latBump (r : ℝ) : ContDiff ℝ 2 (latBump (d := d) r) := by
  have h : ∀ i : Fin d, ContDiff ℝ 2 fun z : ℝ × (Fin d → ℝ) => tWin r 0 (z.2 i) := fun i => by
    have hi : ContDiff ℝ 2 fun z : ℝ × (Fin d → ℝ) => z.2 i := by fun_prop
    exact (contDiff_tWin r 0).comp hi
  exact ((contDiff_tWin r 0).comp contDiff_fst).mul (contDiff_prod fun i _ => h i)

theorem abs_lt_of_tWin_zero_ne_zero {r s : ℝ} (hr : 0 < r) (h : tWin r 0 s ≠ 0) : |s| < r := by
  have h1 := abs_lt_of_tWin_ne_zero h
  rw [Int.cast_zero, sub_zero, abs_div, abs_of_pos hr, div_lt_one hr] at h1
  exact h1

theorem hasCompactSupport_latBump {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (latBump (d := d) r) := by
  refine HasCompactSupport.intro (isCompact_closedBall 0 r) fun z hz => ?_
  by_contra h
  refine hz ?_
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
  have h1 : tWin r 0 z.1 ≠ 0 := left_ne_zero_of_mul h
  have h2 := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h)
  refine ⟨(abs_lt_of_tWin_zero_ne_zero hr h1).le, ?_⟩
  refine (pi_norm_le_iff_of_nonneg hr.le).2 fun i => ?_
  rw [Real.norm_eq_abs]
  exact (abs_lt_of_tWin_zero_ne_zero hr (h2 i (Finset.mem_univ i))).le

/-! ### The lattice family -/

section Lattice

variable {κ : Type}

/-- The lattice cut-off `φ_{j,k,o}(t, x) = c ϑ_j(t) Π_i ϑ_{k_i}(x_i) η_o(x)`. -/
noncomputable def latCut (r c : ℝ) (η : κ → EuclideanSpace ℝ (Fin d) → ℝ)
    (m : ℤ × (Fin d → ℤ) × κ) (z : ℝ × (Fin d → ℝ)) : ℝ :=
  c * latBump r (z + latShift r m.1 m.2.1) * η m.2.2 (WithLp.toLp 2 z.2)

/-- The closed box `{|t/r − j| ≤ 1, |x_i/r − k_i| ≤ 1, x ∈ supp η_o}`. -/
def latSupp (r : ℝ) (η : κ → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℤ × (Fin d → ℤ) × κ) :
    Set (ℝ × (Fin d → ℝ)) :=
  {z | |z.1 / r - m.1| ≤ 1} ∩ (⋂ i, {z | |z.2 i / r - m.2.1 i| ≤ 1}) ∩
    {z | WithLp.toLp 2 z.2 ∈ tsupport (η m.2.2)}

theorem isClosed_latSupp (r : ℝ) (η : κ → EuclideanSpace ℝ (Fin d) → ℝ)
    (m : ℤ × (Fin d → ℤ) × κ) : IsClosed (latSupp r η m) :=
  ((isClosed_le (by fun_prop) continuous_const).inter
    (isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const)).inter
    (isClosed_tsupport _ |>.preimage continuous_toLp_snd)

theorem latCut_eq_zero_of_notMem {r c : ℝ} (hr : r ≠ 0) {η : κ → EuclideanSpace ℝ (Fin d) → ℝ}
    {m : ℤ × (Fin d → ℤ) × κ} {z : ℝ × (Fin d → ℝ)} (hz : z ∉ latSupp r η m) :
    latCut r c η m z = 0 := by
  by_contra h
  unfold latCut at h
  rw [latBump_shift hr] at h
  have hη : η m.2.2 (WithLp.toLp 2 z.2) ≠ 0 := right_ne_zero_of_mul h
  have h' := left_ne_zero_of_mul h
  have hB := right_ne_zero_of_mul h'
  have ht : tWin r m.1 z.1 ≠ 0 := left_ne_zero_of_mul hB
  have hx := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hB)
  refine hz ⟨⟨(abs_lt_of_tWin_ne_zero ht).le, mem_iInter.2 fun i =>
    (abs_lt_of_tWin_ne_zero (hx i (Finset.mem_univ i))).le⟩, subset_tsupport _ hη⟩

theorem latCut_derivs_eq_zero {r c : ℝ} (hr : r ≠ 0) {η : κ → EuclideanSpace ℝ (Fin d) → ℝ}
    {m : ℤ × (Fin d → ℤ) × κ} {z : ℝ × (Fin d → ℝ)} (hz : z ∉ latSupp r η m) :
    dT (latCut r c η m) z = 0 ∧ (∀ i, dX (latCut r c η m) i z = 0) ∧
      ∀ i k, dXX (latCut r c η m) i k z = 0 := by
  have hU : IsOpen (latSupp r η m)ᶜ := (isClosed_latSupp r η m).isOpen_compl
  have h0 : ∀ z' ∈ (latSupp r η m)ᶜ, latCut r c η m z' = 0 := fun z' hz' =>
    latCut_eq_zero_of_notMem hr hz'
  have h1 : ∀ z' ∈ (latSupp r η m)ᶜ, fderiv ℝ (latCut r c η m) z' = 0 := fun z' hz' =>
    fderiv_eq_zero_of_isOpen hU h0 hz'
  refine ⟨by simp [dT, h1 z hz], fun i => by simp [dX, h1 z hz], fun i k => ?_⟩
  have h2 : ∀ z' ∈ (latSupp r η m)ᶜ, dX (latCut r c η m) i z' = 0 := fun z' hz' => by
    simp [dX, h1 z' hz']
  simp [dXX, fderiv_eq_zero_of_isOpen hU h2 hz]

/-- **Covering**: with `Σ_o η_o = 1` on `Ω̄` and `c = |κ|`, `Σ_m |φ_m|^q ≥ 1` on `ℝ × Ω̄`. -/
theorem one_le_tsum_latCut [Fintype κ] {η : κ → EuclideanSpace ℝ (Fin d) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hsum : ∀ y ∈ closure Ω, ∑ o, η o y = 1) {r : ℝ}
    (hr : r ≠ 0) {q : ℝ} (hq : 0 ≤ q) {z : ℝ × (Fin d → ℝ)}
    (hz : WithLp.toLp 2 z.2 ∈ closure Ω) :
    1 ≤ ∑' m : ℤ × (Fin d → ℤ) × κ, ‖latCut r (Fintype.card κ) η m z‖ₑ ^ q := by
  set y := WithLp.toLp 2 z.2
  have hne : (Finset.univ : Finset κ).Nonempty :=
    Finset.nonempty_of_sum_ne_zero (by rw [hsum y hz]; exact one_ne_zero)
  have hK : (0 : ℝ) < Fintype.card κ := by
    exact_mod_cast Finset.card_pos.2 hne
  obtain ⟨o, -, ho⟩ : ∃ o ∈ (Finset.univ : Finset κ), (Fintype.card κ : ℝ)⁻¹ ≤ η o y := by
    refine Finset.exists_le_of_sum_le hne ?_
    rw [hsum y hz, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hK.ne']
  set m : ℤ × (Fin d → ℤ) × κ := (round (z.1 / r), fun i => round (z.2 i / r), o)
  have h1 : 1 ≤ latCut r (Fintype.card κ) η m z := by
    simp only [latCut, m, latBump_shift hr, tWin_round, Finset.prod_const_one, mul_one]
    calc (1 : ℝ) = Fintype.card κ * (Fintype.card κ : ℝ)⁻¹ := (mul_inv_cancel₀ hK.ne').symm
      _ ≤ _ := by gcongr
  refine le_trans ?_ (le_tsum _ m)
  rw [← ENNReal.one_rpow q]
  refine ENNReal.rpow_le_rpow ?_ hq
  rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (zero_lt_one.trans_le h1)]
  simpa using ENNReal.ofReal_le_ofReal h1

open Classical in
/-- **Bounded overlap**: `Σ_m 1_{S_m}^q ≤ 3 · 3^d · |κ|` for `q > 0`. -/
theorem tsum_latSupp_le [Fintype κ] (r : ℝ) (η : κ → EuclideanSpace ℝ (Fin d) → ℝ) {q : ℝ}
    (hq : 0 < q) (z : ℝ × (Fin d → ℝ)) :
    ∑' m : ℤ × (Fin d → ℤ) × κ, ‖(latSupp r η m).indicator (1 : ℝ × (Fin d → ℝ) → ℝ) z‖ₑ ^ q
      ≤ 3 * 3 ^ d * Fintype.card κ := by
  set s := z.1 / r
  set sx : Fin d → ℝ := fun i => z.2 i / r
  set F : Finset (ℤ × (Fin d → ℤ) × κ) := Finset.Icc (⌊s⌋ - 1) (⌊s⌋ + 1) ×ˢ
    (Fintype.piFinset (fun i => Finset.Icc (⌊sx i⌋ - 1) (⌊sx i⌋ + 1)) ×ˢ Finset.univ)
  have hmem : ∀ m, z ∈ latSupp r η m → m ∈ F := fun m hm => by
    obtain ⟨⟨h1, h2⟩, -⟩ := hm
    refine Finset.mem_product.2 ⟨mem_Icc_floor_of_abs_le h1, Finset.mem_product.2
      ⟨?_, Finset.mem_univ _⟩⟩
    have h3 : ∀ i, m.2.1 i ∈ Finset.Icc (⌊sx i⌋ - 1) (⌊sx i⌋ + 1) := fun i =>
      mem_Icc_floor_of_abs_le (mem_iInter.1 h2 i)
    exact Fintype.mem_piFinset.2 h3
  have hterm : ∀ m, ‖(latSupp r η m).indicator (1 : ℝ × (Fin d → ℝ) → ℝ) z‖ₑ ^ q ≤
      if m ∈ F then 1 else 0 := fun m => by
    by_cases hz : z ∈ latSupp r η m
    · simp [hz, hmem m hz]
    · simp [hz, ENNReal.zero_rpow_of_pos hq]
  calc ∑' m, ‖(latSupp r η m).indicator (1 : ℝ × (Fin d → ℝ) → ℝ) z‖ₑ ^ q
      ≤ ∑' m : ℤ × (Fin d → ℤ) × κ, (if m ∈ F then (1 : ℝ≥0∞) else 0) :=
        tsum_le_tsum hterm
    _ = F.card := by
        rw [tsum_eq_sum (s := F) fun m hm => by simp [hm], Finset.sum_ite_mem, Finset.inter_self,
          Finset.sum_const, nsmul_eq_mul, mul_one]
    _ = 3 * 3 ^ d * Fintype.card κ := by
        have e : ∀ a : ℤ, (a + 1 + 1 - (a - 1)).toNat = 3 := fun a => by
          rw [show a + 1 + 1 - (a - 1) = 3 by ring]; rfl
        simp only [F, Finset.card_product, Int.card_Icc, Fintype.card_piFinset,
          Finset.card_univ, e, Finset.prod_const, Fintype.card_fin]
        push_cast
        ring

/-- **The lattice family at scale `r`.** For a finite family `η_o` (`C²`, compact support,
values in `[0, 1]`, `Σ_o η_o = 1` on `Ω̄`) and an admissible class containing every box of
radius `r` over some `supp η_o`, the cut-offs `latCut r |κ| η` form a family `HasCutFamily`
with normalisation `|κ|` and overlap `3 · 3^d · |κ|`, both independent of `r`. -/
theorem hasCutFamily_lattice [Fintype κ] {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {η : κ → EuclideanSpace ℝ (Fin d) → ℝ} (hη : ∀ o, ContDiff ℝ 2 (η o))
    (hc : ∀ o, HasCompactSupport (η o)) (hη01 : ∀ o y, 0 ≤ η o y ∧ η o y ≤ 1)
    (hsum : ∀ y ∈ closure Ω, ∑ o, η o y = 1) (p : ℝ≥0∞) (hp1 : 1 ≤ p)
    (hp : p ≠ ∞) {Adm : ℝ → Set (ℝ × (Fin d → ℝ)) → Prop}
    (hAdm : ∀ r S o, IsBoxOver (tsupport (η o)) r S → Adm r S) {r : ℝ} (hr : 0 < r) :
    HasCutFamily p Ω Adm (Fintype.card κ : ℝ) (3 * 3 ^ d * Fintype.card κ : ℝ≥0∞) r := by
  set c : ℝ := ((Fintype.card κ : ℕ) : ℝ) with hcdef
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have hq : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp
  -- the bump times `c` and its bounds
  set F : ℝ × (Fin d → ℝ) → ℝ := fun z => c * latBump r z
  have hF2 : ContDiff ℝ 2 F := contDiff_const.mul (contDiff_latBump r)
  have hFc : HasCompactSupport F := (hasCompactSupport_latBump hr).mul_left
  obtain ⟨MF, hMF0, hMF⟩ := IsC2Bdd.exists_bound (isC2Bdd_of_hasCompactSupport hF2 hFc)
  -- the spatial partition and its bounds
  set H : κ → ℝ × (Fin d → ℝ) → ℝ := fun o z => η o (WithLp.toLp 2 z.2)
  have hH : ∀ o, IsC2Bdd (H o) := fun o => Flatten.isC2Bdd_comp_toLp (hη o) (hc o)
  choose MH hMH0 hMH using fun o => IsC2Bdd.exists_bound (hH o)
  set M := ∑ o, MH o
  have hMHM : ∀ o, MH o ≤ M := fun o =>
    Finset.single_le_sum (f := MH) (fun o _ => hMH0 o) (Finset.mem_univ o)
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun o _ => hMH0 o
  refine ⟨ℤ × (Fin d → ℤ) × κ, inferInstance, latCut r c η, latSupp r η, 4 * (MF * M),
    by positivity, fun m => (isClosed_latSupp r η m).measurableSet, fun m => ?_, fun m => ?_,
    fun T => ?_, fun z => ?_⟩
  · -- admissibility: a box of radius `r` around `(r j, r k)` over `supp η_o`
    refine hAdm r _ m.2.2 ⟨r * m.1, fun i => r * m.2.1 i,
      (isClosed_latSupp r η m).measurableSet, fun z hz => ⟨?_, ?_, hz.2⟩⟩
    · have h := hz.1.1
      change |z.1 / r - m.1| ≤ 1 at h
      calc |z.1 - r * m.1| = r * |z.1 / r - m.1| := by
            rw [← abs_of_pos hr, ← abs_mul, abs_of_pos hr]; congr 1; field_simp
        _ ≤ r * 1 := by gcongr
        _ = r := mul_one r
    · refine (dist_pi_le_iff hr.le).2 fun i => ?_
      have h : |z.2 i / r - m.2.1 i| ≤ 1 := mem_iInter.1 hz.1.2 i
      rw [Real.dist_eq]
      calc |z.2 i - r * m.2.1 i| = r * |z.2 i / r - m.2.1 i| := by
            rw [← abs_of_pos hr, ← abs_mul, abs_of_pos hr]; congr 1; field_simp
        _ ≤ r * 1 := by gcongr
        _ = r := mul_one r
  · -- the cut-off bounds
    set v := latShift r m.1 m.2.1
    have hA2 : ContDiff ℝ 2 fun z => F (z + v) := hF2.comp (contDiff_id.add contDiff_const)
    have hB2 : ContDiff ℝ 2 (H m.2.2) := (hH m.2.2).1
    have he : latCut r c η m = fun z => F (z + v) * H m.2.2 z := rfl
    have hAc : HasCompactSupport fun z => F (z + v) :=
      hFc.comp_isClosedEmbedding (Homeomorph.addRight v).isClosedEmbedding
    have hcpt : HasCompactSupport (latCut r c η m) := by
      rw [he]; exact hAc.mul_right
    refine ⟨isC2Bdd_of_hasCompactSupport (by rw [he]; exact hA2.mul hB2) hcpt, fun z => ?_⟩
    by_cases hz : z ∈ latSupp r η m
    · have hi : (latSupp r η m).indicator (1 : ℝ × (Fin d → ℝ) → ℝ) z = 1 := by simp [hz]
      rw [hi, mul_one, mul_one]
      have bA : ∀ z, |F (z + v)| ≤ MF ∧ |dT (fun z => F (z + v)) z| ≤ MF ∧
          (∀ i, |dX (fun z => F (z + v)) i z| ≤ MF) ∧
          ∀ i k, |dXX (fun z => F (z + v)) i k z| ≤ MF := fun z => by
        rw [Flatten.dT_comp_add]
        simp only [Flatten.dX_comp_add, Flatten.dXX_comp_add]
        exact hMF (z + v)
      have bB : ∀ z, |H m.2.2 z| ≤ M ∧ |dT (H m.2.2) z| ≤ M ∧ (∀ i, |dX (H m.2.2) i z| ≤ M) ∧
          ∀ i k, |dXX (H m.2.2) i k z| ≤ M := fun z => by
        obtain ⟨h0, h1, h2, h3⟩ := hMH m.2.2 z
        exact ⟨h0.trans (hMHM _), h1.trans (hMHM _), fun i => (h2 i).trans (hMHM _),
          fun i k => (h3 i k).trans (hMHM _)⟩
      obtain ⟨d1, d2, d3⟩ := abs_derivs_mul_le hA2 hB2 hMF0 bA bB z
      refine ⟨?_, by rw [he]; exact d1, fun i => by rw [he]; exact d2 i,
        fun i k => by rw [he]; exact d3 i k⟩
      have hb := latBump_nonneg r (z + v)
      have hb1 := latBump_le_one r (z + v)
      obtain ⟨hη0, hη1⟩ := hη01 m.2.2 (WithLp.toLp 2 z.2)
      change |c * latBump r (z + v) * η m.2.2 (WithLp.toLp 2 z.2)| ≤ c
      rw [abs_mul, abs_mul, abs_of_nonneg hc0, abs_of_nonneg hb, abs_of_nonneg hη0]
      calc c * latBump r (z + v) * η m.2.2 (WithLp.toLp 2 z.2) ≤ c * 1 * 1 := by gcongr
        _ = c := by ring
    · have hi : (latSupp r η m).indicator (1 : ℝ × (Fin d → ℝ) → ℝ) z = 0 := by simp [hz]
      obtain ⟨h1, h2, h3⟩ := latCut_derivs_eq_zero (c := c) hr.ne' hz
      simp [hi, latCut_eq_zero_of_notMem hr.ne' hz, h1, h2, h3]
  · -- covering
    have hS : MeasurableSet {z : ℝ × (Fin d → ℝ) | WithLp.toLp 2 z.2 ∈ closure Ω} :=
      (isClosed_closure.preimage continuous_toLp_snd).measurableSet
    have hsub : parabolicCyl Ω T ⊆ {z : ℝ × (Fin d → ℝ) | WithLp.toLp 2 z.2 ∈ closure Ω} :=
      fun _ hz => subset_closure hz.2
    exact ae_restrict_of_ae_restrict_of_subset hsub
      (ae_restrict_of_forall_mem hS fun z hz =>
        one_le_tsum_latCut hsum hr.ne' ENNReal.toReal_nonneg hz)
  · -- overlap
    exact_mod_cast tsum_latSupp_le r η hq z

end Lattice

end ReactionDiffusionLib.ParabolicOblique.Assembly
end

/-!
## The lattice family with doubled boxes

`HasCutFamilyM p Ω Adm c₀ M₀ r` is a cut-off family at scale `r` for margin-type piece
estimates: countably many `C²` cut-offs `φ_j` with inner sets `S₀_j` and outer sets
`S_j ⊇ S₀_j`, `Adm r S₀_j S_j`, `|φ_j| ≤ c₀ 1_{S₀_j}`, derivatives bounded by `Λ 1_{S₀_j}`,
`Σ_j |φ_j|^p ≥ 1` a.e. on every `Q_T`, and overlap `Σ_j 1_{S_j} ≤ M₀` of the outer sets.

For the lattice family `φ_m = |κ| ϑ_j(t) Π_i ϑ_{k_i}(x_i) η_o(x)` at scale `ρ`
(`m = (j, k, o)`) the inner set is the closed box `latSupp ρ η m` of radius `ρ` around
`(ρ j, ρ k)` and the outer set is the closed box `latOuter ρ m` of radius `2ρ` around the same
point. A point lies in at most `5` of the time intervals `|t/ρ − j| ≤ 2` and in at most `5^d`
of the space boxes, so (`tsum_latOuter_le`) `Σ_m 1_{S_m} ≤ 5 · 5^d · |κ|`; the normalisation is
`|κ|`. Both constants are independent of `ρ` (`hasCutFamilyM_lattice`).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §8.4 (partitions of unity; elliptic case).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {d : ℕ}

/-- **A cut-off family at scale `r`, margin form**: cut-offs `φ_j` on inner sets `S₀_j`, outer
sets `S_j ⊇ S₀_j` admissible together with `S₀_j` at scale `r`, covering, and bounded overlap of
the outer sets. -/
def HasCutFamilyM (p : ℝ≥0∞) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (Adm : ℝ → Set (ℝ × (Fin d → ℝ)) → Set (ℝ × (Fin d → ℝ)) → Prop) (c₀ : ℝ) (M₀ : ℝ≥0∞)
    (r : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (φ : ι → ℝ × (Fin d → ℝ) → ℝ)
    (S₀ S : ι → Set (ℝ × (Fin d → ℝ))) (Λ : ℝ), 0 ≤ Λ ∧ (∀ j, MeasurableSet (S j)) ∧
    (∀ j, Adm r (S₀ j) (S j)) ∧ (∀ j, S₀ j ⊆ S j) ∧ (∀ j, IsCutOn (S₀ j) c₀ Λ (φ j)) ∧
    (∀ T : WithBot ℝ, ∀ᵐ z ∂(volume.restrict (parabolicCyl Ω T)),
      1 ≤ ∑' j, ‖φ j z‖ₑ ^ p.toReal) ∧
    ∀ z, ∑' j, ‖(S j).indicator (1 : ℝ × (Fin d → ℝ) → ℝ) z‖ₑ ^ p.toReal ≤ M₀

theorem abs_sub_mul_eq {r : ℝ} (hr : 0 < r) (x : ℝ) (j : ℤ) :
    |x - r * j| = r * |x / r - j| := by
  rw [← abs_of_pos hr, ← abs_mul, abs_of_pos hr]
  congr 1
  field_simp

/-- The windows `|s − j| ≤ 2` containing `s` are among `⌊s⌋ − 2, …, ⌊s⌋ + 2`. -/
theorem mem_Icc_floor_of_abs_le_two {s : ℝ} {j : ℤ} (h : |s - j| ≤ 2) :
    j ∈ Finset.Icc (⌊s⌋ - 2) (⌊s⌋ + 2) := by
  rw [abs_le] at h
  rw [Finset.mem_Icc]
  constructor
  · have : (⌊s⌋ : ℝ) - 2 ≤ j := by linarith [Int.floor_le s]
    exact_mod_cast this
  · have : (j : ℝ) < ⌊s⌋ + 3 := by linarith [Int.lt_floor_add_one s]
    have : j < ⌊s⌋ + 3 := by exact_mod_cast this
    omega

section Lattice

variable {κ : Type}

/-- The doubled box: the closed box of radius `2r` around `(r j, r k)`. -/
def latOuter (r : ℝ) (m : ℤ × (Fin d → ℤ) × κ) : Set (ℝ × (Fin d → ℝ)) :=
  closedBox (r * m.1) (fun i => r * m.2.1 i) (2 * r)

theorem latSupp_subset_closedBox {r : ℝ} (hr : 0 < r) (η : κ → EuclideanSpace ℝ (Fin d) → ℝ)
    (m : ℤ × (Fin d → ℤ) × κ) :
    latSupp r η m ⊆ closedBox (r * m.1) (fun i => r * m.2.1 i) r := by
  intro z hz
  refine ⟨?_, (dist_pi_le_iff hr.le).2 fun i => ?_⟩
  · have h : |z.1 / r - m.1| ≤ 1 := hz.1.1
    rw [abs_sub_mul_eq hr]
    simpa using mul_le_mul_of_nonneg_left h hr.le
  · have h : |z.2 i / r - m.2.1 i| ≤ 1 := mem_iInter.1 hz.1.2 i
    rw [Real.dist_eq, abs_sub_mul_eq hr]
    simpa using mul_le_mul_of_nonneg_left h hr.le

theorem latSupp_subset_latOuter {r : ℝ} (hr : 0 < r) (η : κ → EuclideanSpace ℝ (Fin d) → ℝ)
    (m : ℤ × (Fin d → ℤ) × κ) : latSupp r η m ⊆ latOuter r m := fun z hz =>
  have h := latSupp_subset_closedBox hr η m hz
  ⟨h.1.trans (by linarith), h.2.trans (by linarith)⟩

theorem isClosed_latOuter (r : ℝ) (m : ℤ × (Fin d → ℤ) × κ) : IsClosed (latOuter r m) :=
  isClosed_closedBox _ _ _

open Classical in
/-- **Bounded overlap of the doubled boxes**: `Σ_m 1_{S_m}^q ≤ 5 · 5^d · |κ|` for `q > 0`. -/
theorem tsum_latOuter_le [Fintype κ] {r : ℝ} (hr : 0 < r) {q : ℝ} (hq : 0 < q)
    (z : ℝ × (Fin d → ℝ)) :
    ∑' m : ℤ × (Fin d → ℤ) × κ, ‖(latOuter r m).indicator (1 : ℝ × (Fin d → ℝ) → ℝ) z‖ₑ ^ q
      ≤ 5 * 5 ^ d * Fintype.card κ := by
  set s := z.1 / r
  set sx : Fin d → ℝ := fun i => z.2 i / r
  set F : Finset (ℤ × (Fin d → ℤ) × κ) := Finset.Icc (⌊s⌋ - 2) (⌊s⌋ + 2) ×ˢ
    (Fintype.piFinset (fun i => Finset.Icc (⌊sx i⌋ - 2) (⌊sx i⌋ + 2)) ×ˢ Finset.univ)
  have hmem : ∀ m, z ∈ latOuter r m → m ∈ F := fun m hm => by
    obtain ⟨h1, h2⟩ := hm
    have h1' : |s - m.1| ≤ 2 := by
      refine le_of_mul_le_mul_left ?_ hr
      rw [← abs_sub_mul_eq hr]
      linarith
    refine Finset.mem_product.2 ⟨mem_Icc_floor_of_abs_le_two h1', Finset.mem_product.2
      ⟨?_, Finset.mem_univ _⟩⟩
    have h3 : ∀ i, m.2.1 i ∈ Finset.Icc (⌊sx i⌋ - 2) (⌊sx i⌋ + 2) := fun i => by
      refine mem_Icc_floor_of_abs_le_two (le_of_mul_le_mul_left ?_ hr)
      rw [← abs_sub_mul_eq hr, ← Real.dist_eq]
      linarith [dist_le_pi_dist z.2 (fun i => r * m.2.1 i) i]
    exact Fintype.mem_piFinset.2 h3
  have hterm : ∀ m, ‖(latOuter r m).indicator (1 : ℝ × (Fin d → ℝ) → ℝ) z‖ₑ ^ q ≤
      if m ∈ F then 1 else 0 := fun m => by
    by_cases hz : z ∈ latOuter r m
    · simp [hz, hmem m hz]
    · simp [hz, ENNReal.zero_rpow_of_pos hq]
  calc ∑' m, ‖(latOuter r m).indicator (1 : ℝ × (Fin d → ℝ) → ℝ) z‖ₑ ^ q
      ≤ ∑' m : ℤ × (Fin d → ℤ) × κ, (if m ∈ F then (1 : ℝ≥0∞) else 0) :=
        tsum_le_tsum hterm
    _ = F.card := by
        rw [tsum_eq_sum (s := F) fun m hm => by simp [hm], Finset.sum_ite_mem, Finset.inter_self,
          Finset.sum_const, nsmul_eq_mul, mul_one]
    _ = 5 * 5 ^ d * Fintype.card κ := by
        have e : ∀ a : ℤ, (a + 2 + 1 - (a - 2)).toNat = 5 := fun a => by
          rw [show a + 2 + 1 - (a - 2) = 5 by ring]; rfl
        simp only [F, Int.card_Icc, Finset.card_product, Fintype.card_piFinset,
          Finset.card_univ, e, Finset.prod_const, Fintype.card_fin]
        push_cast
        ring

/-- The lattice cut-offs at scale `r > 0` are cut-offs on `latSupp` with normalisation `|κ|`
and one derivative bound `Λ = Λ(r)` for all `m`. -/
theorem isCutOn_latCut [Fintype κ] {η : κ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hη : ∀ o, ContDiff ℝ 2 (η o)) (hc : ∀ o, HasCompactSupport (η o))
    (hη01 : ∀ o y, 0 ≤ η o y ∧ η o y ≤ 1) {r : ℝ} (hr : 0 < r) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ m, IsCutOn (latSupp r η m) (Fintype.card κ : ℝ)
      Λ (latCut r (Fintype.card κ) η m) := by
  set c : ℝ := ((Fintype.card κ : ℕ) : ℝ) with hcdef
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  set F : ℝ × (Fin d → ℝ) → ℝ := fun z => c * latBump r z
  have hF2 : ContDiff ℝ 2 F := contDiff_const.mul (contDiff_latBump r)
  have hFc : HasCompactSupport F := (hasCompactSupport_latBump hr).mul_left
  obtain ⟨MF, hMF0, hMF⟩ := IsC2Bdd.exists_bound (isC2Bdd_of_hasCompactSupport hF2 hFc)
  set H : κ → ℝ × (Fin d → ℝ) → ℝ := fun o z => η o (WithLp.toLp 2 z.2)
  have hH : ∀ o, IsC2Bdd (H o) := fun o => Flatten.isC2Bdd_comp_toLp (hη o) (hc o)
  choose MH hMH0 hMH using fun o => IsC2Bdd.exists_bound (hH o)
  set M := ∑ o, MH o
  have hMHM : ∀ o, MH o ≤ M := fun o =>
    Finset.single_le_sum (f := MH) (fun o _ => hMH0 o) (Finset.mem_univ o)
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun o _ => hMH0 o
  refine ⟨4 * (MF * M), by positivity, fun m => ?_⟩
  set v := latShift r m.1 m.2.1
  have hA2 : ContDiff ℝ 2 fun z => F (z + v) := hF2.comp (contDiff_id.add contDiff_const)
  have hB2 : ContDiff ℝ 2 (H m.2.2) := (hH m.2.2).1
  have he : latCut r c η m = fun z => F (z + v) * H m.2.2 z := rfl
  have hAc : HasCompactSupport fun z => F (z + v) :=
    hFc.comp_isClosedEmbedding (Homeomorph.addRight v).isClosedEmbedding
  have hcpt : HasCompactSupport (latCut r c η m) := by
    rw [he]; exact hAc.mul_right
  refine ⟨isC2Bdd_of_hasCompactSupport (by rw [he]; exact hA2.mul hB2) hcpt, fun z => ?_⟩
  by_cases hz : z ∈ latSupp r η m
  · have hi : (latSupp r η m).indicator (1 : ℝ × (Fin d → ℝ) → ℝ) z = 1 := by simp [hz]
    rw [hi, mul_one, mul_one]
    have bA : ∀ z, |F (z + v)| ≤ MF ∧ |dT (fun z => F (z + v)) z| ≤ MF ∧
        (∀ i, |dX (fun z => F (z + v)) i z| ≤ MF) ∧
        ∀ i k, |dXX (fun z => F (z + v)) i k z| ≤ MF := fun z => by
      rw [Flatten.dT_comp_add]
      simp only [Flatten.dX_comp_add, Flatten.dXX_comp_add]
      exact hMF (z + v)
    have bB : ∀ z, |H m.2.2 z| ≤ M ∧ |dT (H m.2.2) z| ≤ M ∧ (∀ i, |dX (H m.2.2) i z| ≤ M) ∧
        ∀ i k, |dXX (H m.2.2) i k z| ≤ M := fun z => by
      obtain ⟨h0, h1, h2, h3⟩ := hMH m.2.2 z
      exact ⟨h0.trans (hMHM _), h1.trans (hMHM _), fun i => (h2 i).trans (hMHM _),
        fun i k => (h3 i k).trans (hMHM _)⟩
    obtain ⟨d1, d2, d3⟩ := abs_derivs_mul_le hA2 hB2 hMF0 bA bB z
    refine ⟨?_, by rw [he]; exact d1, fun i => by rw [he]; exact d2 i,
      fun i k => by rw [he]; exact d3 i k⟩
    have hb := latBump_nonneg r (z + v)
    have hb1 := latBump_le_one r (z + v)
    obtain ⟨hη0, hη1⟩ := hη01 m.2.2 (WithLp.toLp 2 z.2)
    change |c * latBump r (z + v) * η m.2.2 (WithLp.toLp 2 z.2)| ≤ c
    rw [abs_mul, abs_mul, abs_of_nonneg hc0, abs_of_nonneg hb, abs_of_nonneg hη0]
    calc c * latBump r (z + v) * η m.2.2 (WithLp.toLp 2 z.2) ≤ c * 1 * 1 := by gcongr
      _ = c := by ring
  · have hi : (latSupp r η m).indicator (1 : ℝ × (Fin d → ℝ) → ℝ) z = 0 := by simp [hz]
    obtain ⟨h1, h2, h3⟩ := latCut_derivs_eq_zero (c := c) hr.ne' hz
    simp [hi, latCut_eq_zero_of_notMem hr.ne' hz, h1, h2, h3]

/-- **The lattice family with doubled boxes.** For a finite family `η_o` (`C²`, compact
support, values in `[0, 1]`, `Σ_o η_o = 1` on `Ω̄`), a lattice scale `ρ > 0` and an admissible
class containing every pair `(latSupp ρ η m, latOuter ρ m)` at scale `r`, the cut-offs
`latCut ρ |κ| η` form a family `HasCutFamilyM` at scale `r` with normalisation `|κ|` and
overlap `5 · 5^d · |κ|`, both independent of `ρ` and `r`. -/
theorem hasCutFamilyM_lattice [Fintype κ] {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {η : κ → EuclideanSpace ℝ (Fin d) → ℝ} (hη : ∀ o, ContDiff ℝ 2 (η o))
    (hc : ∀ o, HasCompactSupport (η o)) (hη01 : ∀ o y, 0 ≤ η o y ∧ η o y ≤ 1)
    (hsum : ∀ y ∈ closure Ω, ∑ o, η o y = 1) (p : ℝ≥0∞) (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {Adm : ℝ → Set (ℝ × (Fin d → ℝ)) → Set (ℝ × (Fin d → ℝ)) → Prop} {r ρ : ℝ}
    (hρ : 0 < ρ) (hAdm : ∀ m, Adm r (latSupp ρ η m) (latOuter ρ m)) :
    HasCutFamilyM p Ω Adm (Fintype.card κ : ℝ) (5 * 5 ^ d * Fintype.card κ : ℝ≥0∞) r := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp
  obtain ⟨Λ, hΛ, hcut⟩ := isCutOn_latCut hη hc hη01 hρ
  refine ⟨ℤ × (Fin d → ℤ) × κ, inferInstance, latCut ρ (Fintype.card κ) η, latSupp ρ η,
    latOuter ρ, Λ, hΛ, fun m => (isClosed_latOuter ρ m).measurableSet, hAdm,
    latSupp_subset_latOuter hρ η, hcut, fun T => ?_, fun z => ?_⟩
  · -- covering
    have hS : MeasurableSet {z : ℝ × (Fin d → ℝ) | WithLp.toLp 2 z.2 ∈ closure Ω} :=
      (isClosed_closure.preimage continuous_toLp_snd).measurableSet
    have hsub : parabolicCyl Ω T ⊆ {z : ℝ × (Fin d → ℝ) | WithLp.toLp 2 z.2 ∈ closure Ω} :=
      fun _ hz => subset_closure hz.2
    exact ae_restrict_of_ae_restrict_of_subset hsub
      (ae_restrict_of_forall_mem hS fun z hz =>
        one_le_tsum_latCut hsum hρ.ne' ENNReal.toReal_nonneg hz)
  · -- overlap
    exact_mod_cast tsum_latOuter_le hρ hq z

end Lattice

end ReactionDiffusionLib.ParabolicOblique.Assembly
end

/-!
## The lattice family with doubled boxes: the mixed derivatives

`HasCutFamilyMT p Ω Adm c₀ M₀ r` is the cut-off family `HasCutFamilyM` with the cut-offs in
the smaller class `IsCutOnT` (the mixed derivatives `∂_t D_i φ_j` bounded by `Λ 1_{S₀_j}`).

The lattice cut-offs `φ_m(t, x) = |κ| ϑ_j(t) Π_i ϑ_{k_i}(x_i) η_o(x)` are products of a
translate of one compactly supported `C²` bump `A` and a function `B = η_o` of `x` only, so
`∂_t D_i (A B) = D_i B ∂_t A + B ∂_t D_i A` (`dT_dX_mul`, `dT_eq_zero_of_snd`) is bounded
uniformly in `m` by a constant `Λ(ρ)` of the same order as the other derivative bounds
(`exists_dT_dX_latCut_le`, `isCutOnT_latCut`). Hence the lattice family with doubled boxes is
a family `HasCutFamilyMT` with the same normalisation `|κ|` and overlap `5 · 5^d · |κ|`
(`hasCutFamilyMT_lattice`).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §8.4 (partitions of unity; elliptic case).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {d : ℕ}

/-- **A cut-off family at scale `r`, margin form, bounded mixed derivatives**: as
`HasCutFamilyM`, with `IsCutOnT (S₀ j) c₀ Λ (φ j)`. -/
def HasCutFamilyMT (p : ℝ≥0∞) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (Adm : ℝ → Set (ℝ × (Fin d → ℝ)) → Set (ℝ × (Fin d → ℝ)) → Prop) (c₀ : ℝ) (M₀ : ℝ≥0∞)
    (r : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (φ : ι → ℝ × (Fin d → ℝ) → ℝ)
    (S₀ S : ι → Set (ℝ × (Fin d → ℝ))) (Λ : ℝ), 0 ≤ Λ ∧ (∀ j, MeasurableSet (S j)) ∧
    (∀ j, Adm r (S₀ j) (S j)) ∧ (∀ j, S₀ j ⊆ S j) ∧ (∀ j, IsCutOnT (S₀ j) c₀ Λ (φ j)) ∧
    (∀ T : WithBot ℝ, ∀ᵐ z ∂(volume.restrict (parabolicCyl Ω T)),
      1 ≤ ∑' j, ‖φ j z‖ₑ ^ p.toReal) ∧
    ∀ z, ∑' j, ‖(S j).indicator (1 : ℝ × (Fin d → ℝ) → ℝ) z‖ₑ ^ p.toReal ≤ M₀

theorem HasCutFamilyMT.toHasCutFamilyM {p : ℝ≥0∞} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Adm : ℝ → Set (ℝ × (Fin d → ℝ)) → Set (ℝ × (Fin d → ℝ)) → Prop} {c₀ : ℝ} {M₀ : ℝ≥0∞}
    {r : ℝ} (h : HasCutFamilyMT p Ω Adm c₀ M₀ r) : HasCutFamilyM p Ω Adm c₀ M₀ r := by
  obtain ⟨ι, hι, φ, S₀, S, Λ, hΛ, hSm, hAdm, hsub, hφ, hcov, hover⟩ := h
  exact ⟨ι, hι, φ, S₀, S, Λ, hΛ, hSm, hAdm, hsub, fun j => (hφ j).1, hcov, hover⟩

/-- A larger derivative bound. -/
theorem IsCutOn.mono_const {S : Set (ℝ × (Fin d → ℝ))} {c₀ Λ Λ' : ℝ}
    {φ : ℝ × (Fin d → ℝ) → ℝ} (h : IsCutOn S c₀ Λ φ) (hΛ : Λ ≤ Λ') : IsCutOn S c₀ Λ' φ := by
  have hi : ∀ z, 0 ≤ S.indicator (1 : ℝ × (Fin d → ℝ) → ℝ) z := fun z =>
    Set.indicator_nonneg (fun _ _ => zero_le_one) z
  refine ⟨h.1, fun z => ?_⟩
  obtain ⟨h0, h1, h2, h3⟩ := h.2 z
  exact ⟨h0, h1.trans (mul_le_mul_of_nonneg_right hΛ (hi z)),
    fun i => (h2 i).trans (mul_le_mul_of_nonneg_right hΛ (hi z)),
    fun i k => (h3 i k).trans (mul_le_mul_of_nonneg_right hΛ (hi z))⟩

/-- A larger derivative bound. -/
theorem IsCutOnT.mono_const {S : Set (ℝ × (Fin d → ℝ))} {c₀ Λ Λ' : ℝ}
    {φ : ℝ × (Fin d → ℝ) → ℝ} (h : IsCutOnT S c₀ Λ φ) (hΛ : Λ ≤ Λ') : IsCutOnT S c₀ Λ' φ :=
  ⟨h.1.mono_const hΛ, fun i z => (h.2 i z).trans
    (mul_le_mul_of_nonneg_right hΛ (Set.indicator_nonneg (fun _ _ => zero_le_one) z))⟩

/-! ### Mixed derivatives -/

theorem dT_add' {A B : ℝ × (Fin d → ℝ) → ℝ} {z : ℝ × (Fin d → ℝ)}
    (hA : DifferentiableAt ℝ A z) (hB : DifferentiableAt ℝ B z) :
    dT (fun z => A z + B z) z = dT A z + dT B z := by
  rw [dT, show (fun z => A z + B z) = A + B from rfl, fderiv_add hA hB]; rfl

theorem differentiable_dX_of_contDiff {A : ℝ × (Fin d → ℝ) → ℝ} (hA : ContDiff ℝ 2 A)
    (i : Fin d) : Differentiable ℝ (dX A i) :=
  ((hA.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
    one_ne_zero

/-- **The mixed derivative of a product**:
`∂_t D_i (A B) = A ∂_t D_i B + D_i B ∂_t A + (B ∂_t D_i A + D_i A ∂_t B)`. -/
theorem dT_dX_mul {A B : ℝ × (Fin d → ℝ) → ℝ} (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B)
    (i : Fin d) (z : ℝ × (Fin d → ℝ)) :
    dT (dX (fun z => A z * B z) i) z = A z * dT (dX B i) z + dX B i z * dT A z +
      (B z * dT (dX A i) z + dX A i z * dT B z) := by
  have hA1 : Differentiable ℝ A := hA.differentiable two_ne_zero
  have hB1 : Differentiable ℝ B := hB.differentiable two_ne_zero
  have hAx := differentiable_dX_of_contDiff hA i
  have hBx := differentiable_dX_of_contDiff hB i
  have e : dX (fun z => A z * B z) i = fun z => A z * dX B i z + B z * dX A i z :=
    funext fun z => dX_mul (hA1 z) (hB1 z) i
  rw [e, dT_add' (A := fun z => A z * dX B i z) (B := fun z => B z * dX A i z)
    ((hA1 z).mul (hBx z)) ((hB1 z).mul (hAx z)), dT_mul (hA1 z) (hBx z),
    dT_mul (hB1 z) (hAx z)]

theorem dT_dX_comp_add {φ : ℝ × (Fin d → ℝ) → ℝ} (w : ℝ × (Fin d → ℝ)) (i : Fin d)
    (z : ℝ × (Fin d → ℝ)) : dT (dX (fun z => φ (z + w)) i) z = dT (dX φ i) (z + w) := by
  have e : dX (fun z => φ (z + w)) i = fun z => dX φ i (z + w) :=
    funext fun z => Flatten.dX_comp_add w i z
  rw [e, Flatten.dT_comp_add]

/-- A `C²` function with compact support has bounded mixed derivatives. -/
theorem exists_abs_dT_dX_le_of_hasCompactSupport {F : ℝ × (Fin d → ℝ) → ℝ}
    (hF : ContDiff ℝ 2 F) (hc : HasCompactSupport F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i z, |dT (dX F i) z| ≤ C := by
  have hg : ∀ i, ContDiff ℝ 1 (dX F i) := fun i =>
    (hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hgs : ∀ i, HasCompactSupport (dX F i) := fun i => by
    refine hc.fderiv (𝕜 := ℝ) |>.mono' fun x hx => ?_
    by_contra h
    exact hx (by simp [dX, image_eq_zero_of_notMem_tsupport h])
  have hC2 : ∀ i, ∃ C, ∀ x, ‖fderiv ℝ (dX F i) x‖ ≤ C := fun i =>
    ((hg i).continuous_fderiv one_ne_zero).bounded_above_of_compact_support
      ((hgs i).fderiv (𝕜 := ℝ))
  choose C hC using hC2
  refine ⟨(∑ i, |C i|) * ‖(dirT : ℝ × (Fin d → ℝ))‖, by positivity, fun i z => ?_⟩
  rw [dT, ← Real.norm_eq_abs]
  refine ((fderiv ℝ (dX F i) z).le_opNorm _).trans (mul_le_mul_of_nonneg_right ?_
    (norm_nonneg _))
  exact (hC i z).trans ((le_abs_self _).trans (Finset.single_le_sum
    (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))

/-- The spatial derivatives of a function of `x` only are functions of `x` only. -/
theorem dX_eq_of_snd {B : ℝ × (Fin d → ℝ) → ℝ}
    (hind : ∀ z : ℝ × (Fin d → ℝ), B z = B (0, z.2)) (i : Fin d) (z : ℝ × (Fin d → ℝ)) :
    dX B i z = dX B i (0, z.2) := by
  set w : ℝ × (Fin d → ℝ) := (-z.1, 0)
  have hBw : (fun y => B (y + w)) = B := funext fun y => by
    rw [hind (y + w), hind y]
    simp [w]
  have h := Flatten.dX_comp_add (φ := B) w i z
  rw [hBw] at h
  rw [h]
  congr 1
  ext <;> simp [w]

section Lattice

variable {κ : Type}

/-- **The mixed derivatives of the lattice cut-offs** are bounded by `Λ₂ 1_{S_m}` with one
`Λ₂ = Λ₂(r)` for all `m`. -/
theorem exists_dT_dX_latCut_le [Finite κ] {η : κ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hη : ∀ o, ContDiff ℝ 2 (η o)) (hc : ∀ o, HasCompactSupport (η o)) {r : ℝ} (hr : 0 < r)
    (c : ℝ) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ m i z, |dT (dX (latCut r c η m) i) z| ≤
      Λ * (latSupp r η m).indicator 1 z := by
  cases nonempty_fintype κ
  set F : ℝ × (Fin d → ℝ) → ℝ := fun z => c * latBump r z
  have hF2 : ContDiff ℝ 2 F := contDiff_const.mul (contDiff_latBump r)
  have hFc : HasCompactSupport F := (hasCompactSupport_latBump hr).mul_left
  obtain ⟨MF, hMF0, hMF⟩ := IsC2Bdd.exists_bound (isC2Bdd_of_hasCompactSupport hF2 hFc)
  obtain ⟨CF, hCF0, hCF⟩ := exists_abs_dT_dX_le_of_hasCompactSupport hF2 hFc
  set H : κ → ℝ × (Fin d → ℝ) → ℝ := fun o z => η o (WithLp.toLp 2 z.2)
  have hH : ∀ o, IsC2Bdd (H o) := fun o => Flatten.isC2Bdd_comp_toLp (hη o) (hc o)
  choose MH hMH0 hMH using fun o => IsC2Bdd.exists_bound (hH o)
  set M := ∑ o, MH o
  have hMHM : ∀ o, MH o ≤ M := fun o =>
    Finset.single_le_sum (f := MH) (fun o _ => hMH0 o) (Finset.mem_univ o)
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun o _ => hMH0 o
  have hHind : ∀ o z, H o z = H o (0, z.2) := fun _ _ => rfl
  refine ⟨M * (MF + CF), by positivity, fun m i z => ?_⟩
  by_cases hz : z ∈ latSupp r η m
  · have hi : (latSupp r η m).indicator (1 : ℝ × (Fin d → ℝ) → ℝ) z = 1 := by simp [hz]
    rw [hi, mul_one]
    set v := latShift r m.1 m.2.1
    have hA2 : ContDiff ℝ 2 fun z => F (z + v) := hF2.comp (contDiff_id.add contDiff_const)
    have hB2 : ContDiff ℝ 2 (H m.2.2) := (hH m.2.2).1
    have he : latCut r c η m = fun z => F (z + v) * H m.2.2 z := rfl
    have hB1 : Differentiable ℝ (H m.2.2) := hB2.differentiable two_ne_zero
    have hBt : dT (H m.2.2) z = 0 := dT_eq_zero_of_snd hB1 (hHind m.2.2) z
    have hBxt : dT (dX (H m.2.2) i) z = 0 :=
      dT_eq_zero_of_snd (differentiable_dX_of_contDiff hB2 i)
        (fun y => dX_eq_of_snd (hHind m.2.2) i y) z
    rw [he, dT_dX_mul hA2 hB2, hBt, hBxt, Flatten.dT_comp_add, dT_dX_comp_add]
    obtain ⟨-, hFt, -, -⟩ := hMF (z + v)
    obtain ⟨hH0, -, hHx, -⟩ := hMH m.2.2 z
    have e1 : |dX (H m.2.2) i z * dT F (z + v)| ≤ M * MF := by
      rw [abs_mul]
      exact mul_le_mul ((hHx i).trans (hMHM _)) hFt (abs_nonneg _) hM0
    have e2 : |H m.2.2 z * dT (dX F i) (z + v)| ≤ M * CF := by
      rw [abs_mul]
      exact mul_le_mul (hH0.trans (hMHM _)) (hCF i _) (abs_nonneg _) hM0
    calc |F (z + v) * 0 + dX (H m.2.2) i z * dT F (z + v) +
          (H m.2.2 z * dT (dX F i) (z + v) + dX (fun z => F (z + v)) i z * 0)|
        = |dX (H m.2.2) i z * dT F (z + v) + H m.2.2 z * dT (dX F i) (z + v)| := by
          congr 1; ring
      _ ≤ M * MF + M * CF := (abs_add_le _ _).trans (add_le_add e1 e2)
      _ = M * (MF + CF) := by ring
  · have hi : (latSupp r η m).indicator (1 : ℝ × (Fin d → ℝ) → ℝ) z = 0 := by simp [hz]
    rw [hi, mul_zero]
    have hU : IsOpen (latSupp r η m)ᶜ := (isClosed_latSupp r η m).isOpen_compl
    have h1 : ∀ z' ∈ (latSupp r η m)ᶜ, fderiv ℝ (latCut r c η m) z' = 0 := fun z' hz' =>
      fderiv_eq_zero_of_isOpen hU (fun z'' hz'' => latCut_eq_zero_of_notMem hr.ne' hz'') hz'
    have h2 : ∀ z' ∈ (latSupp r η m)ᶜ, dX (latCut r c η m) i z' = 0 := fun z' hz' => by
      simp [dX, h1 z' hz']
    simp [dT, fderiv_eq_zero_of_isOpen hU h2 hz]

/-- The lattice cut-offs at scale `r > 0` are `IsCutOnT` cut-offs on `latSupp` with
normalisation `|κ|` and one derivative bound `Λ = Λ(r)` for all `m`. -/
theorem isCutOnT_latCut [Fintype κ] {η : κ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hη : ∀ o, ContDiff ℝ 2 (η o)) (hc : ∀ o, HasCompactSupport (η o))
    (hη01 : ∀ o y, 0 ≤ η o y ∧ η o y ≤ 1) {r : ℝ} (hr : 0 < r) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ m, IsCutOnT (latSupp r η m) (Fintype.card κ : ℝ)
      Λ (latCut r (Fintype.card κ) η m) := by
  obtain ⟨Λ₁, hΛ₁, h₁⟩ := isCutOn_latCut hη hc hη01 hr
  obtain ⟨Λ₂, hΛ₂, h₂⟩ := exists_dT_dX_latCut_le hη hc hr (Fintype.card κ : ℝ)
  refine ⟨max Λ₁ Λ₂, hΛ₁.trans (le_max_left _ _), fun m => ?_⟩
  exact ⟨(h₁ m).mono_const (le_max_left _ _), fun i z => (h₂ m i z).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Set.indicator_nonneg (fun _ _ => zero_le_one) z))⟩

/-- **The lattice family with doubled boxes, bounded mixed derivatives.** As
`hasCutFamilyM_lattice`: for a finite family `η_o` (`C²`, compact support, values in `[0, 1]`,
`Σ_o η_o = 1` on `Ω̄`), a lattice scale `ρ > 0` and an admissible class containing every pair
`(latSupp ρ η m, latOuter ρ m)` at scale `r`, the cut-offs `latCut ρ |κ| η` form a family
`HasCutFamilyMT` at scale `r` with normalisation `|κ|` and overlap `5 · 5^d · |κ|`. -/
theorem hasCutFamilyMT_lattice [Fintype κ] {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {η : κ → EuclideanSpace ℝ (Fin d) → ℝ} (hη : ∀ o, ContDiff ℝ 2 (η o))
    (hc : ∀ o, HasCompactSupport (η o)) (hη01 : ∀ o y, 0 ≤ η o y ∧ η o y ≤ 1)
    (hsum : ∀ y ∈ closure Ω, ∑ o, η o y = 1) (p : ℝ≥0∞) (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {Adm : ℝ → Set (ℝ × (Fin d → ℝ)) → Set (ℝ × (Fin d → ℝ)) → Prop} {r ρ : ℝ}
    (hρ : 0 < ρ) (hAdm : ∀ m, Adm r (latSupp ρ η m) (latOuter ρ m)) :
    HasCutFamilyMT p Ω Adm (Fintype.card κ : ℝ) (5 * 5 ^ d * Fintype.card κ : ℝ≥0∞) r := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp
  obtain ⟨Λ, hΛ, hcut⟩ := isCutOnT_latCut hη hc hη01 hρ
  refine ⟨ℤ × (Fin d → ℤ) × κ, inferInstance, latCut ρ (Fintype.card κ) η, latSupp ρ η,
    latOuter ρ, Λ, hΛ, fun m => (isClosed_latOuter ρ m).measurableSet, hAdm,
    latSupp_subset_latOuter hρ η, hcut, fun T => ?_, fun z => ?_⟩
  · -- covering
    have hS : MeasurableSet {z : ℝ × (Fin d → ℝ) | WithLp.toLp 2 z.2 ∈ closure Ω} :=
      (isClosed_closure.preimage continuous_toLp_snd).measurableSet
    have hsub : parabolicCyl Ω T ⊆ {z : ℝ × (Fin d → ℝ) | WithLp.toLp 2 z.2 ∈ closure Ω} :=
      fun _ hz => subset_closure hz.2
    exact ae_restrict_of_ae_restrict_of_subset hsub
      (ae_restrict_of_forall_mem hS fun z hz =>
        one_le_tsum_latCut hsum hρ.ne' ENNReal.toReal_nonneg hz)
  · -- overlap
    exact_mod_cast tsum_latOuter_le hρ hq z

end Lattice

end ReactionDiffusionLib.ParabolicOblique.Assembly
end
