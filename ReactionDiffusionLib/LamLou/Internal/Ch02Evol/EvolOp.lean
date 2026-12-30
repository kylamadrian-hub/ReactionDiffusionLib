/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.EvolClass
public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.ExtendDense

/-!
# The evolution operator on initial values and on their closure (internal)

Under `EvolHyp`, for `s ≤ t`:

* `initSet Ω a b p c p0 s t`: the initial values `u₀ ∈ C(Ω̄)` of solutions in the class
  `IsEvolSol … s t` (a submodule);
* `evolLin H hst : initSet … →ₗ[ℝ] C(Ω̄)`, `u₀ ↦ u(·, t)` (well defined by uniqueness,
  `evolLin_apply`), with `‖u(·, t)‖ ≤ e^{k (t − s)} ‖u₀‖` (`norm_evolLin_le`) and positivity
  (`evolLin_nonneg`);
* `evolExt H hst : evolSpace … →L[ℝ] C(Ω̄)`, its continuous extension to the closure
  `evolSpace = closure (initSet …)` (`evolExt_coe`, `norm_evolExt_le`, `evolExt_nonneg`);
* `evolExt_mem`: if the evolution maps initial values into `evolSpace`, so does `evolExt`.

The space `evolSpace` is the closed subspace `X` on which the period map acts; the period map is
`evolExt` with `s = 0`, `t = T`.
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Evol

open Set Filter Topology

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
  {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {s t lam Λ k : ℝ}

/-- **Initial values on `[s, t]`**: `u₀ ∈ C(Ω̄)` such that some solution in the class
`IsEvolSol Ω a b p c p0 s t` has `u(·, s) = u₀` on `Ω̄`. -/
def initSet (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
    (b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
    (c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (s t : ℝ) : Submodule ℝ C(closure Ω, ℝ) where
  carrier := {u₀ | ∃ u, IsEvolSol Ω a b p c p0 s t u ∧ ∀ x : closure Ω, u (x, s) = u₀ x}
  zero_mem' := ⟨fun _ => 0, IsEvolSol.zero, fun x => by simp⟩
  add_mem' := by
    rintro f g ⟨u, hu, hu0⟩ ⟨v, hv, hv0⟩
    exact ⟨fun X => u X + v X, hu.add hv, fun x => by simp [hu0 x, hv0 x]⟩
  smul_mem' := by
    rintro μ f ⟨u, hu, hu0⟩
    exact ⟨fun X => μ * u X, hu.smul μ, fun x => by simp [hu0 x]⟩

theorem mem_initSet {u₀ : C(closure Ω, ℝ)} :
    u₀ ∈ initSet Ω a b p c p0 s t ↔
      ∃ u, IsEvolSol Ω a b p c p0 s t u ∧ ∀ x : closure Ω, u (x, s) = u₀ x := Iff.rfl

/-- The time-`t` slice of a solution, as an element of `C(Ω̄)`. -/
def sliceAt (hst : s ≤ t) {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu : IsEvolSol Ω a b p c p0 s t u) : C(closure Ω, ℝ) :=
  ⟨fun x => u (x, t), hu.cont.comp_continuous (continuous_subtype_val.prodMk continuous_const)
    fun x => ⟨x.2, hst, le_rfl⟩⟩

@[simp] theorem sliceAt_apply (hst : s ≤ t) {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu : IsEvolSol Ω a b p c p0 s t u) (x : closure Ω) : sliceAt hst hu x = u (x, t) := rfl

/-- The value at time `t` of the (chosen) solution with initial value `u₀`. -/
def evolVal (hst : s ≤ t) (u₀ : initSet Ω a b p c p0 s t) : C(closure Ω, ℝ) :=
  sliceAt hst u₀.2.choose_spec.1

/-- `evolVal` is the time-`t` value of *any* solution with initial value `u₀`. -/
theorem evolVal_apply (H : EvolHyp Ω lam Λ k a b p c p0) (hst : s ≤ t)
    (u₀ : initSet Ω a b p c p0 s t) {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu : IsEvolSol Ω a b p c p0 s t u)
    (h0 : ∀ x : closure Ω, u (x, s) = (u₀ : C(closure Ω, ℝ)) x)
    (x : closure Ω) : evolVal hst u₀ x = u (x, t) := by
  have hc := u₀.2.choose_spec
  refine IsEvolSol.eqOn H hc.1 hu (fun y hy => ?_) x x.2 t ⟨hst, le_rfl⟩
  rw [hc.2 ⟨y, hy⟩, h0 ⟨y, hy⟩]

/-- **The evolution operator on initial values**, `u₀ ↦ u(·, t)`. -/
def evolLin (H : EvolHyp Ω lam Λ k a b p c p0) (hst : s ≤ t) :
    initSet Ω a b p c p0 s t →ₗ[ℝ] C(closure Ω, ℝ) where
  toFun := evolVal hst
  map_add' f g := by
    obtain ⟨u, hu, hu0⟩ := f.2
    obtain ⟨v, hv, hv0⟩ := g.2
    ext x
    rw [evolVal_apply H hst (f + g) (hu.add hv) (fun y => by simp [hu0 y, hv0 y]),
      ContinuousMap.add_apply, evolVal_apply H hst f hu hu0, evolVal_apply H hst g hv hv0]
  map_smul' μ f := by
    obtain ⟨u, hu, hu0⟩ := f.2
    ext x
    rw [evolVal_apply H hst (μ • f) (hu.smul μ) (fun y => by simp [hu0 y]),
      RingHom.id_apply, ContinuousMap.smul_apply, evolVal_apply H hst f hu hu0, smul_eq_mul]

theorem evolLin_apply (H : EvolHyp Ω lam Λ k a b p c p0) (hst : s ≤ t)
    (u₀ : initSet Ω a b p c p0 s t) {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu : IsEvolSol Ω a b p c p0 s t u)
    (h0 : ∀ x : closure Ω, u (x, s) = (u₀ : C(closure Ω, ℝ)) x)
    (x : closure Ω) : evolLin H hst u₀ x = u (x, t) := evolVal_apply H hst u₀ hu h0 x

/-- **Lower bound**: `u₀ ≥ −ε` (`ε ≥ 0`) ⇒ `u(·, t) ≥ −e^{k (t − s)} ε`. -/
theorem evolLin_ge (H : EvolHyp Ω lam Λ k a b p c p0) (hst : s ≤ t)
    (u₀ : initSet Ω a b p c p0 s t) {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ x, -ε ≤ (u₀ : C(closure Ω, ℝ)) x)
    (x : closure Ω) : -(Real.exp (k * (t - s)) * ε) ≤ evolLin H hst u₀ x := by
  obtain ⟨u, hu, hu0⟩ := u₀.2
  rw [evolLin_apply H hst u₀ hu hu0]
  have h1 := hu.neg.le_of_le H hε (fun y hy => by linarith [h ⟨y, hy⟩, hu0 ⟨y, hy⟩]) x x.2 t
    ⟨hst, le_rfl⟩
  linarith

/-- **Positivity**: `u₀ ≥ 0` ⇒ `u(·, t) ≥ 0`. -/
theorem evolLin_nonneg (H : EvolHyp Ω lam Λ k a b p c p0) (hst : s ≤ t)
    (u₀ : initSet Ω a b p c p0 s t) (h : ∀ x, 0 ≤ (u₀ : C(closure Ω, ℝ)) x) (x : closure Ω) :
    0 ≤ evolLin H hst u₀ x := by
  simpa using evolLin_ge H hst u₀ le_rfl (fun y => by simpa using h y) x

/-- **The space `X`**: the closure of the initial values in `C(Ω̄)`. -/
def evolSpace (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
    (b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
    (c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (s t : ℝ) [CompactSpace (closure Ω)] :
    Submodule ℝ C(closure Ω, ℝ) :=
  absSpace (initSet Ω a b p c p0 s t)

variable [CompactSpace (closure Ω)]

/-- The inclusion of the initial values into `X`. -/
def initIncl : initSet Ω a b p c p0 s t →ₗ[ℝ] evolSpace Ω a b p c p0 s t := absIncl _

@[simp] theorem coe_initIncl (u₀ : initSet Ω a b p c p0 s t) :
    ((initIncl u₀ : evolSpace Ω a b p c p0 s t) : C(closure Ω, ℝ)) = u₀ := rfl

/-- **Sup bound**: `‖u(·, t)‖ ≤ e^{k (t − s)} ‖u₀‖`. -/
theorem norm_evolLin_le (H : EvolHyp Ω lam Λ k a b p c p0) (hst : s ≤ t)
    (u₀ : initSet Ω a b p c p0 s t) :
    ‖evolLin H hst u₀‖ ≤ Real.exp (k * (t - s)) * ‖u₀‖ := by
  obtain ⟨u, hu, hu0⟩ := u₀.2
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
  rw [evolLin_apply H hst u₀ hu hu0, Real.norm_eq_abs]
  refine hu.abs_le H (norm_nonneg _) (fun y hy => ?_) x x.2 t ⟨hst, le_rfl⟩
  rw [hu0 ⟨y, hy⟩, ← Real.norm_eq_abs]
  exact (u₀ : C(closure Ω, ℝ)).norm_coe_le_norm ⟨y, hy⟩

/-- **The evolution operator on `X`** (continuous extension of `evolLin`). -/
def evolExt (H : EvolHyp Ω lam Λ k a b p c p0) (hst : s ≤ t) :
    evolSpace Ω a b p c p0 s t →L[ℝ] C(closure Ω, ℝ) :=
  absExt _ (evolLin H hst)

theorem evolExt_coe (H : EvolHyp Ω lam Λ k a b p c p0) (hst : s ≤ t)
    (u₀ : initSet Ω a b p c p0 s t) : evolExt H hst (initIncl u₀) = evolLin H hst u₀ :=
  absExt_coe (norm_evolLin_le H hst) u₀

theorem norm_evolExt_le (H : EvolHyp Ω lam Λ k a b p c p0) (hst : s ≤ t)
    (y : evolSpace Ω a b p c p0 s t) :
    ‖evolExt H hst y‖ ≤ Real.exp (k * (t - s)) * ‖y‖ :=
  norm_absExt_le (norm_evolLin_le H hst) y

/-- **Positivity on `X`**: `y ≥ 0` ⇒ `evolExt y ≥ 0`. -/
theorem evolExt_nonneg (H : EvolHyp Ω lam Λ k a b p c p0) (hst : s ≤ t)
    (y : evolSpace Ω a b p c p0 s t) (hy : ∀ x, 0 ≤ (y : C(closure Ω, ℝ)) x) (x : closure Ω) :
    0 ≤ evolExt H hst y x :=
  absExt_nonneg (Real.exp_pos _).le (norm_evolLin_le H hst)
    (fun u₀ _ hε h z => evolLin_ge H hst u₀ hε h z) y hy x

/-- If the evolution maps initial values into `X`, then `evolExt` maps `X` into `X`. -/
theorem evolExt_mem (H : EvolHyp Ω lam Λ k a b p c p0) (hst : s ≤ t)
    (hmaps : ∀ u₀ : initSet Ω a b p c p0 s t, evolLin H hst u₀ ∈ evolSpace Ω a b p c p0 s t)
    (y : evolSpace Ω a b p c p0 s t) : evolExt H hst y ∈ evolSpace Ω a b p c p0 s t :=
  absExt_mem (Real.exp_pos _).le (norm_evolLin_le H hst) hmaps y

end ReactionDiffusionLib.LamLou.Internal.Ch02Evol
