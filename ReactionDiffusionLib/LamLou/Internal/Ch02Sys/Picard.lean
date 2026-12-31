/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch03Per.SysPicard

/-!
# Existence for semilinear systems with Lipschitz sources by Picard iteration (internal)

Lam–Lou §2.3. `IsLipSysSol Ω a b p p0 G s t u` says that every component `u_k` is
a source solution (`IsSrcSol`, zero-order coefficient `0`) with source `X ↦ G_k(X, u(X))`.

`exists_lipSysSol`: for sources `G_k(X, w)` jointly continuous on `Ω̄ × [0, T] × ℝ^K` and
globally Lipschitz in `w` (`|G_k(X, w) − G_k(X, w')| ≤ L V` whenever `|w_ℓ − w'_ℓ| ≤ V` for all
`ℓ`), given a solver for the scalar zero-initial problems with continuous sources and
homogeneous solutions `h_k` (the initial values), the iteration `u⁰ = h`,
`u^{n+1}_k = h_k + Z_k[G_k(·, u^n)]` converges uniformly on `Ω̄ × [0, T]`. The operator
`∂_t − a_kⁱʲ D_{ij} − b_kⁱ D_i` is fixed; the nonlinearity enters only as a source, so no
coefficient-dependent constant of the `W^{1,2}_p` theory is used. The proof is that of the
linear case `Ch03Per.exists_sysSol`, with the coupling bound replaced by the Lipschitz bound:
the differences `d^n = u^{n+1} − u^n` satisfy `|d^n| ≤ D 2^{−n} e^{ω t}`, `ω = 2 L + 1`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys.IsLipSysSol`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys.exists_lipSysSol`
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Sys

open MeasureTheory Set Filter Topology TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch03Per

variable {N K : ℕ}

/-- **Solutions of the semilinear system** `(u_k)_t − a_kⁱʲ D_{ij} u_k − b_kⁱ D_i u_k =
G_k(X, u)`, `p_k · D u_k + p⁰_k u_k = 0` on `[s, t]` (components in the source class with
zero-order coefficient `0`). -/
def IsLipSysSol (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (a : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
    (b p : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
    (p0 : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (G : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → (Fin K → ℝ) → ℝ) (s t : ℝ)
    (u : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ) : Prop :=
  ∀ k, IsSrcSol Ω (a k) (b k) (p k) (fun _ => 0) (p0 k) s t (fun X => G k X (fun l => u l X))
    (u k)

/-- Continuity of `X ↦ G(X, v(X))` from joint continuity of `G` and continuity of `v`. -/
theorem continuousOn_src {S : Set (EuclideanSpace ℝ (Fin N) × ℝ)}
    {G : EuclideanSpace ℝ (Fin N) × ℝ → (Fin K → ℝ) → ℝ}
    (hG : ContinuousOn (fun P : (EuclideanSpace ℝ (Fin N) × ℝ) × (Fin K → ℝ) => G P.1 P.2)
      (S ×ˢ univ))
    {v : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hv : ∀ l, ContinuousOn (v l) S) :
    ContinuousOn (fun X => G X (fun l => v l X)) S := by
  have hm : ContinuousOn (fun X => (X, fun l => v l X)) S :=
    continuousOn_id.prodMk (continuousOn_pi.2 hv)
  exact hG.comp hm fun X hX => ⟨hX, mem_univ _⟩

/-- **Existence for the semilinear system** (Picard iteration). See the module docstring. -/
theorem exists_lipSysSol {Ω : Set (EuclideanSpace ℝ (Fin N))} {T lam Λ L : ℝ} (hT : 0 ≤ T)
    (hL : 0 ≤ L)
    {a : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {p0 : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {G : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → (Fin K → ℝ) → ℝ}
    (hH : ∀ k, EvolHyp Ω lam Λ 0 (a k) (b k) (p k) (fun _ => 0) (p0 k))
    (hGc : ∀ k, ContinuousOn
      (fun P : (EuclideanSpace ℝ (Fin N) × ℝ) × (Fin K → ℝ) => G k P.1 P.2)
      ((closure Ω ×ˢ Icc 0 T) ×ˢ univ))
    (hGL : ∀ k, ∀ X ∈ closure Ω ×ˢ Icc 0 T, ∀ (w w' : Fin K → ℝ) (V : ℝ),
      (∀ l, |w l - w' l| ≤ V) → |G k X w - G k X w'| ≤ L * V)
    (hZ : ∀ k (F : EuclideanSpace ℝ (Fin N) × ℝ → ℝ), ContinuousOn F (closure Ω ×ˢ Icc 0 T) →
      ∃ z, IsSrcSol Ω (a k) (b k) (p k) (fun _ => 0) (p0 k) 0 T F z ∧
        ∀ x ∈ closure Ω, z (x, 0) = 0)
    {h : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hh : ∀ k, IsSrcSol Ω (a k) (b k) (p k) (fun _ => 0) (p0 k) 0 T (fun _ => 0) (h k)) :
    ∃ u, IsLipSysSol Ω a b p p0 G 0 T u ∧ ∀ k, ∀ x ∈ closure Ω, u k (x, 0) = h k (x, 0) := by
  rcases isEmpty_or_nonempty (Fin K) with hK | hK
  · exact ⟨h, fun k => isEmptyElim k, fun k => isEmptyElim k⟩
  set S := closure Ω ×ˢ Icc (0 : ℝ) T with hS
  obtain ⟨k₀⟩ := hK
  have hΩo : IsOpen Ω := (hH k₀).hΩ.isOpen
  have hSc : IsCompact S := (hH k₀).hΩ.isCompact_closure.prod isCompact_Icc
  -- the solver as a function
  have hZ' : ∀ k (F : EuclideanSpace ℝ (Fin N) × ℝ → ℝ), ∃ z : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
      ContinuousOn F S → IsSrcSol Ω (a k) (b k) (p k) (fun _ => 0) (p0 k) 0 T F z ∧
        ∀ x ∈ closure Ω, z (x, 0) = 0 := by
    intro k F
    by_cases hF : ContinuousOn F S
    · obtain ⟨z, hz⟩ := hZ k F hF
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h' => absurd h' hF⟩
  choose Z hZs using hZ'
  set src : (Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ) → Fin K →
      EuclideanSpace ℝ (Fin N) × ℝ → ℝ := fun v k X => G k X (fun l => v l X) with hsrc
  have hsrcc : ∀ v : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ, (∀ l, ContinuousOn (v l) S) →
      ∀ k, ContinuousOn (src v k) S := fun v hv k => continuousOn_src (hGc k) hv
  have hsrcL : ∀ (v v' : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (X) (V : ℝ), X ∈ S →
      (∀ l, |v l X - v' l X| ≤ V) → ∀ k, |src v k X - src v' k X| ≤ L * V :=
    fun v v' X V hX hv k => hGL k X hX _ _ V hv
  -- the sequence
  obtain ⟨seq, hseq0, hseqS⟩ : ∃ seq : ℕ → Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
      seq 0 = h ∧ ∀ n, seq (n + 1) = fun k X => h k X + Z k (src (seq n) k) X :=
    ⟨fun n => Nat.rec h (fun _ v k X => h k X + Z k (src v k) X) n, rfl, fun _ => rfl⟩
  have hcont : ∀ n k, ContinuousOn (seq n k) S := by
    intro n
    induction n with
    | zero => intro k; rw [hseq0]; exact (hh k).cont
    | succ n ih =>
      intro k; rw [hseqS]
      exact (hh k).cont.add ((hZs k _ (hsrcc _ ih k)).1.cont)
  have hzn : ∀ n k, IsSrcSol Ω (a k) (b k) (p k) (fun _ => 0) (p0 k) 0 T (src (seq n) k)
      (Z k (src (seq n) k)) ∧ ∀ x ∈ closure Ω, Z k (src (seq n) k) (x, 0) = 0 :=
    fun n k => hZs k _ (hsrcc _ (hcont n) k)
  -- constants of the geometric bound
  choose Bk hBk using fun k => hSc.exists_bound_of_continuousOn (hsrcc h (fun l => (hh l).cont) k)
  set B : ℝ := ∑ k, |Bk k| with hBdef
  have hB0 : 0 ≤ B := by positivity
  have hBb : ∀ k, ∀ X ∈ S, |src h k X| ≤ B := by
    intro k X hX
    have h0 := hBk k X hX
    rw [Real.norm_eq_abs] at h0
    have h1 : |src h k X| ≤ |Bk k| := h0.trans (le_abs_self _)
    exact h1.trans (Finset.single_le_sum (f := fun k => |Bk k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ k))
  set ω : ℝ := 2 * L + 1 with hω
  have hω0 : 0 < ω := by positivity
  have hLω : L / ω ≤ 1 / 2 := by
    rw [div_le_iff₀ hω0]
    nlinarith
  set D : ℝ := B / ω with hD
  have hD0 : 0 ≤ D := by positivity
  have hmemS : ∀ X ∈ Ω ×ˢ Ioo (0 : ℝ) T, X ∈ S := fun X hX =>
    ⟨subset_closure hX.1, Ioo_subset_Icc_self hX.2⟩
  -- the zero-initial exponential bound with `k = 0`
  have hexp : ∀ k (F z : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (G : ℝ),
      IsSrcSol Ω (a k) (b k) (p k) (fun _ => 0) (p0 k) 0 T F z →
      (∀ x ∈ closure Ω, z (x, 0) = 0) → 0 ≤ G →
      (∀ X ∈ Ω ×ˢ Ioo (0 : ℝ) T, |F X| ≤ G * Real.exp (ω * X.2)) →
      ∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) T, |z (x, t)| ≤ G / ω * Real.exp (ω * t) := by
    intro k F z G hz hz0 hG hF x hx t ht
    have := hz.abs_le_exp (hH k) hG hω0 hF hz0 x hx t ht
    simpa only [sub_zero] using this
  -- geometric decay of the differences
  have hdiff : ∀ n k, ∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) T,
      |seq (n + 1) k (x, t) - seq n k (x, t)| ≤ D * (1 / 2) ^ n * Real.exp (ω * t) := by
    intro n
    induction n with
    | zero =>
      intro k x hx t ht
      have e : seq (0 + 1) k (x, t) - seq 0 k (x, t) = Z k (src (seq 0) k) (x, t) := by
        rw [hseqS 0]
        beta_reduce
        rw [hseq0]
        ring
      rw [e, pow_zero, mul_one, hD]
      refine hexp k _ _ B (hzn 0 k).1 (hzn 0 k).2 hB0 (fun X hX => ?_) x hx t ht
      have h1 : |src (seq 0) k X| ≤ B := by rw [hseq0]; exact hBb k X (hmemS X hX)
      have h2 : 1 ≤ Real.exp (ω * X.2) := Real.one_le_exp (by nlinarith [hX.2.2.le, hX.2.1])
      calc |src (seq 0) k X| ≤ B := h1
        _ ≤ B * Real.exp (ω * X.2) := le_mul_of_one_le_right hB0 h2
    | succ n ih =>
      intro k x hx t ht
      have hsub := (hzn (n + 1) k).1.sub (hzn n k).1
      have e : seq (n + 1 + 1) k (x, t) - seq (n + 1) k (x, t) =
          Z k (src (seq (n + 1)) k) (x, t) - Z k (src (seq n) k) (x, t) := by
        rw [hseqS (n + 1), hseqS n]
        beta_reduce
        ring
      rw [e]
      have hb := hexp k _ _ (L * (D * (1 / 2) ^ n)) hsub
        (fun y hy => by simp [(hzn (n + 1) k).2 y hy, (hzn n k).2 y hy]) (by positivity)
        (fun X hX => ?_) x hx t ht
      · calc _ ≤ L * (D * (1 / 2) ^ n) / ω * Real.exp (ω * t) := hb
          _ = (L / ω) * (D * (1 / 2) ^ n) * Real.exp (ω * t) := by ring
          _ ≤ (1 / 2) * (D * (1 / 2) ^ n) * Real.exp (ω * t) := by gcongr
          _ = D * (1 / 2) ^ (n + 1) * Real.exp (ω * t) := by ring
      · have hXS := hmemS X hX
        have h1 := hsrcL (seq (n + 1)) (seq n) X (D * (1 / 2) ^ n * Real.exp (ω * X.2)) hXS
          (fun l => ih l X.1 hXS.1 X.2 hXS.2) k
        calc _ ≤ L * (D * (1 / 2) ^ n * Real.exp (ω * X.2)) := h1
          _ = _ := by ring
  -- uniform Cauchy property and the limit
  set E : ℝ := D * Real.exp (ω * T) with hE
  have hgeo : ∀ k, ∀ X ∈ S, ∀ n, dist (seq n k X) (seq (n + 1) k X) ≤ 2 * E / 2 / 2 ^ n := by
    intro k X hX n
    rw [dist_comm, Real.dist_eq]
    have h1 := hdiff n k X.1 hX.1 X.2 hX.2
    have h2 : Real.exp (ω * X.2) ≤ Real.exp (ω * T) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hX.2.2 hω0.le)
    calc |seq (n + 1) k X - seq n k X| ≤ D * (1 / 2) ^ n * Real.exp (ω * X.2) := h1
      _ ≤ D * (1 / 2) ^ n * Real.exp (ω * T) := by gcongr
      _ = 2 * E / 2 / 2 ^ n := by rw [hE, one_div_pow]; field_simp
  set u : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ :=
    fun k X => limUnder atTop (fun n => seq n k X) with hu
  have hlim : ∀ k, ∀ X ∈ S, Tendsto (fun n => seq n k X) atTop (𝓝 (u k X)) :=
    fun k X hX => (cauchySeq_of_le_geometric_two (hgeo k X hX)).tendsto_limUnder
  have hdist : ∀ k, ∀ X ∈ S, ∀ n, dist (seq n k X) (u k X) ≤ 2 * E / 2 ^ n :=
    fun k X hX n => dist_le_of_le_geometric_two_of_tendsto (hgeo k X hX) (hlim k X hX) n
  have hgeo0 : ∀ A : ℝ, Tendsto (fun n : ℕ => A / 2 ^ n) atTop (𝓝 0) := by
    intro A
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul A
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    rw [one_div_pow, mul_one_div]
  have hucont : ∀ k, ContinuousOn (u k) S := by
    intro k
    refine TendstoUniformlyOn.continuousOn (F := fun n => seq n k) (p := atTop) ?_
      (Eventually.frequently (Eventually.of_forall fun n => hcont n k))
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(hgeo0 (2 * E)).eventually (gt_mem_nhds hε)] with n hn X hX
    rw [dist_comm]
    exact (hdist k X hX n).trans_lt hn
  -- identification of the limit
  have hZu : ∀ k, IsSrcSol Ω (a k) (b k) (p k) (fun _ => 0) (p0 k) 0 T (src u k)
      (Z k (src u k)) ∧ ∀ x ∈ closure Ω, Z k (src u k) (x, 0) = 0 :=
    fun k => hZs k _ (hsrcc _ hucont k)
  have hw : ∀ k, IsSrcSol Ω (a k) (b k) (p k) (fun _ => 0) (p0 k) 0 T (src u k)
      (fun X => h k X + Z k (src u k) X) :=
    fun k => ((hh k).add (hZu k).1).congr_src fun X _ => zero_add _
  have heq : ∀ k, ∀ X ∈ S, h k X + Z k (src u k) X = u k X := by
    intro k X hX
    refine tendsto_nhds_unique ?_ ((hlim k X hX).comp (tendsto_add_atTop_nat 1))
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) (hgeo0 (L * (2 * E) * T))
    have hsub := (hZu k).1.sub (hzn n k).1
    have hb := hsub.abs_le (hH k) (M := 0) (G := L * (2 * E / 2 ^ n)) le_rfl (by positivity)
      (fun Y hY => ?_) (fun y hy => by simp [(hZu k).2 y hy, (hzn n k).2 y hy]) X.1 hX.1 X.2
      hX.2
    · have e : dist (((fun n => seq n k X) ∘ (fun n => n + 1)) n) (h k X + Z k (src u k) X) =
          |Z k (src u k) (X.1, X.2) - Z k (src (seq n) k) (X.1, X.2)| := by
        simp only [Function.comp_apply, hseqS, Real.dist_eq]
        rw [abs_sub_comm]; congr 1; ring
      rw [e]
      refine hb.trans ?_
      simp only [zero_mul, Real.exp_zero, one_mul, zero_add, sub_zero]
      calc L * (2 * E / 2 ^ n) * X.2 ≤ L * (2 * E / 2 ^ n) * T := by
            gcongr; exact hX.2.2
        _ = L * (2 * E) * T / 2 ^ n := by ring
    · have hYS := hmemS Y hY
      exact hsrcL u (seq n) Y _ hYS (fun l => by
        rw [abs_sub_comm, ← Real.dist_eq]; exact hdist l Y hYS n) k
  refine ⟨u, fun k => (hw k).congr hΩo (heq k), fun k x hx => ?_⟩
  have hx0 : (x, (0 : ℝ)) ∈ S := ⟨hx, left_mem_Icc.2 hT⟩
  rw [← heq k _ hx0, (hZu k).2 x hx, add_zero]

end ReactionDiffusionLib.LamLou.Internal.Ch02Sys

end
