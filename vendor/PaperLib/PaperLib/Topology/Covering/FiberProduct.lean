module

public import PaperLib.Topology.Covering.DoubleCover
public import PaperLib.Topology.Covering.Section
public import TauCeti.Topology.Covering.Pullback

import PaperLib.Topology.Covering.Degree

/-!
# Fiber Products, Base Change, Induced Deck Actions, and Self-Pullback Trivializations

This module develops the topological and deck-group theory of fiber products `Function.Pullback f g`
for covering maps on top of `Mathlib.Data.Set.Prod` and `TauCeti.Topology.Covering.Pullback`,
working on canonical carriers without connectedness, finiteness, surjectivity, or separation
assumptions unless mathematically required. It establishes symmetry, identity base change, pullback
pasting, universal lifts, and the section-lift correspondence; constructs second-projection and
joint base covering maps (intersecting evenly covered neighborhoods $U_1 \cap U_2$ directly with
zero finiteness or surjectivity hypotheses) with cardinal, `@[simp]` `Set.ncard`, and degree
formulas; proves
base-change stability for `TauCeti.IsFiniteCover`, `IsDoubleCover`, `IsGloballyTrivial`, and
`TauCeti.Deck.IsRegular`; splits self-pullbacks along `Function.pullbackDiagonal g` and constructs
`IsQuotientCoveringMap.pullbackSelfHomeomorph : Z × G ≃ₜ g.PullbackSelf` via
`IsLocalHomeomorph.toHomeomorphOfBijective`; and exhibits `[Nontrivial]` circle witnesses.

## Main declarations

* `Function.Pullback.base`, `Function.Pullback.commHomeomorph`,
  `Function.Pullback.idLeftHomeomorph`, `Function.Pullback.idRightHomeomorph`,
  `Function.Pullback.pasteHomeomorph`, `Function.Pullback.lift`,
  `Function.Pullback.continuousLiftEquiv`, `Function.Pullback.sectionEquivLift`.
* `Function.Pullback.sndPreimageEquiv`, `Function.Pullback.basePreimageEquiv`,
  `IsEvenlyCovered.pullback_snd`, `IsCoveringMap.pullback_snd`, `IsEvenlyCovered.pullback_base`,
  `IsCoveringMap.pullback_base`, `IsCoveringMap.degree_pullback_fst`,
  `IsCoveringMap.degree_pullback_snd`, `IsCoveringMap.degree_pullback_base`,
  `TauCeti.IsFiniteCover.pullback_base`, `IsDoubleCover.pullback_fst`,
  `IsGloballyTrivial.pullback_fst`.
* `Function.Pullback.deckMapFst`, `Function.Pullback.deckPullbackFstHom`,
  `TauCeti.Deck.IsRegular.pullback_fst`, `IsCoveringMap.isClopen_pullbackDiagonal`,
  `IsCoveringMap.domRestrict_compl_pullbackDiagonal`,
  `IsQuotientCoveringMap.pullbackSelfHomeomorph`,
  `IsQuotientCoveringMap.isGloballyTrivial_pullbackSelf`,
  `IsDoubleCover.isGloballyTrivial_pullbackSelf`.
-/

public section

open Function Set Topology

universe u v w

/-! ### Symmetry, identity base change, pasting, and universal lifts of fiber products -/

namespace Function.Pullback

section Base

variable {X Y Z : Type*} {f : X → Y} {g : Z → Y}

/-- The common composite projection `f.Pullback g → Y` sending `w = ((x, z), h)` to `f x = g z`. -/
@[expose] def base (w : f.Pullback g) : Y := f w.fst

/-- Definitional unfolding of `Function.Pullback.base`, giving `w.base = f w.fst`. -/
@[simp, grind =] theorem base_eq_fst (w : f.Pullback g) : w.base = f w.fst := rfl

/-- Evaluating `Function.Pullback.base` at `w` also equals `g w.snd` by the pullback relation. -/
theorem base_eq_snd (w : f.Pullback g) : w.base = g w.snd := w.2

/-- `Function.Pullback.base` factors through `Pullback.fst`. -/
theorem base_eq_comp_fst (f : X → Y) (g : Z → Y) :
    (Pullback.base : f.Pullback g → Y) = f ∘ Pullback.fst := rfl

/-- `Function.Pullback.base` factors through `Pullback.snd`. -/
theorem base_eq_comp_snd (f : X → Y) (g : Z → Y) :
    (Pullback.base : f.Pullback g → Y) = g ∘ Pullback.snd := funext base_eq_snd

/-- Continuity of `Pullback.base` assuming `Continuous f` (no continuity needed on `g`). -/
@[fun_prop] theorem continuous_base [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (hf : Continuous f) : Continuous (Pullback.base : f.Pullback g → Y) :=
  hf.comp Pullback.continuous_fst

/-- Continuity of `Pullback.base` assuming `Continuous g` (no continuity needed on `f`). -/
theorem continuous_base_of_right [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (hg : Continuous g) : Continuous (Pullback.base : f.Pullback g → Y) :=
  base_eq_comp_snd f g ▸ hg.comp Pullback.continuous_snd

end Base

section Symmetry

variable {X Y Z : Type*} {f : X → Y} {g : Z → Y}

/-- Canonical symmetry bijection `f.Pullback g ≃ g.Pullback f` swapping the two factors. -/
@[expose] def commEquiv : f.Pullback g ≃ g.Pullback f where
  toFun w := ⟨(w.snd, w.fst), w.2.symm⟩
  invFun w := ⟨(w.snd, w.fst), w.2.symm⟩
  left_inv _ := Pullback.ext rfl rfl
  right_inv _ := Pullback.ext rfl rfl

/-- First projection of `commEquiv` equals the original second projection. -/
@[simp, grind =] theorem fst_commEquiv (w : f.Pullback g) : (commEquiv w).fst = w.snd := rfl
/-- Second projection of `commEquiv` equals the original first projection. -/
@[simp, grind =] theorem snd_commEquiv (w : f.Pullback g) : (commEquiv w).snd = w.fst := rfl
/-- `commEquiv` is its own inverse. -/
@[simp] theorem commEquiv_symm : (commEquiv (f := f) (g := g)).symm = commEquiv := rfl

section TopologicalSymmetry

variable [TopologicalSpace X] [TopologicalSpace Z]

/-- Canonical symmetry homeomorphism `f.Pullback g ≃ₜ g.Pullback f` swapping coordinates, requiring
neither a topology on `Y` nor continuity of `f` or `g`. -/
@[expose] def commHomeomorph : f.Pullback g ≃ₜ g.Pullback f where
  toEquiv := commEquiv
  continuous_toFun := (Pullback.continuous_snd.prodMk Pullback.continuous_fst).subtype_mk _
  continuous_invFun := (Pullback.continuous_snd.prodMk Pullback.continuous_fst).subtype_mk _

/-- Underlying equivalence of `commHomeomorph` is `commEquiv`. -/
@[simp] theorem commHomeomorph_toEquiv :
    (commHomeomorph (f := f) (g := g)).toEquiv = commEquiv := rfl
/-- First projection of `commHomeomorph` equals the original second projection. -/
@[simp, grind =] theorem fst_commHomeomorph (w : f.Pullback g) :
    (commHomeomorph w).fst = w.snd := rfl
/-- Second projection of `commHomeomorph` equals the original first projection. -/
@[simp, grind =] theorem snd_commHomeomorph (w : f.Pullback g) :
    (commHomeomorph w).snd = w.fst := rfl
/-- `commHomeomorph` is its own inverse. -/
@[simp] theorem commHomeomorph_symm :
    (commHomeomorph (f := f) (g := g)).symm = commHomeomorph := rfl
/-- Composing `Pullback.fst` with `commHomeomorph` yields `Pullback.snd`. -/
@[simp] theorem fst_comp_commHomeomorph :
    (Pullback.fst : g.Pullback f → Z) ∘ ⇑(commHomeomorph (f := f) (g := g)) = Pullback.snd := rfl
/-- Composing `Pullback.snd` with `commHomeomorph` yields `Pullback.fst`. -/
@[simp] theorem snd_comp_commHomeomorph :
    (Pullback.snd : g.Pullback f → X) ∘ ⇑(commHomeomorph (f := f) (g := g)) = Pullback.fst := rfl
/-- `commHomeomorph` commutes with the base projection `Pullback.base`. -/
@[simp] theorem base_comp_commHomeomorph :
    (Pullback.base : g.Pullback f → Y) ∘ ⇑(commHomeomorph (f := f) (g := g)) = Pullback.base :=
  funext fun w ↦ w.2.symm

end TopologicalSymmetry

end Symmetry

section IdentityBaseChange

variable {X Y Z : Type*}

/-- Bijection `(@id Y).Pullback g ≃ Z` via `Pullback.snd` and `z ↦ (g z, z)`. -/
@[expose] def idLeftEquiv (g : Z → Y) : (@id Y).Pullback g ≃ Z where
  toFun w := w.snd
  invFun z := ⟨(g z, z), rfl⟩
  left_inv w := Pullback.ext w.2.symm rfl
  right_inv _ := rfl

/-- Evaluation of `idLeftEquiv` extracts the second coordinate. -/
@[simp, grind =] theorem idLeftEquiv_apply (g : Z → Y) (w) : idLeftEquiv g w = w.snd := rfl
/-- First coordinate of `(idLeftEquiv g).symm z` is `g z`. -/
@[simp, grind =] theorem fst_idLeftEquiv_symm (g : Z → Y) (z : Z) :
    ((idLeftEquiv g).symm z).fst = g z := rfl
/-- Second coordinate of `(idLeftEquiv g).symm z` is `z`. -/
@[simp, grind =] theorem snd_idLeftEquiv_symm (g : Z → Y) (z : Z) :
    ((idLeftEquiv g).symm z).snd = z := rfl

/-- Bijection `f.Pullback (@id Y) ≃ X` via `Pullback.fst` and `x ↦ (x, f x)`. -/
@[expose] def idRightEquiv (f : X → Y) : f.Pullback (@id Y) ≃ X where
  toFun w := w.fst
  invFun x := ⟨(x, f x), rfl⟩
  left_inv w := Pullback.ext rfl w.2
  right_inv _ := rfl

/-- Evaluation of `idRightEquiv` extracts the first coordinate. -/
@[simp, grind =] theorem idRightEquiv_apply (f : X → Y) (w) : idRightEquiv f w = w.fst := rfl
/-- First coordinate of `(idRightEquiv f).symm x` is `x`. -/
@[simp, grind =] theorem fst_idRightEquiv_symm (f : X → Y) (x : X) :
    ((idRightEquiv f).symm x).fst = x := rfl
/-- Second coordinate of `(idRightEquiv f).symm x` is `f x`. -/
@[simp, grind =] theorem snd_idRightEquiv_symm (f : X → Y) (x : X) :
    ((idRightEquiv f).symm x).snd = f x := rfl

section IdLeftHomeomorph

variable [TopologicalSpace Y] [TopologicalSpace Z] (g : Z → Y) (hg : Continuous g)

/-- Homeomorphism `(@id Y).Pullback g ≃ₜ Z` for continuous `g : Z → Y` via `Pullback.snd`. -/
@[expose] def idLeftHomeomorph : (@id Y).Pullback g ≃ₜ Z where
  toEquiv := idLeftEquiv g
  continuous_toFun := Pullback.continuous_snd
  continuous_invFun := (hg.prodMk continuous_id).subtype_mk _

/-- Underlying equivalence of `idLeftHomeomorph` is `idLeftEquiv`. -/
@[simp] theorem idLeftHomeomorph_toEquiv : (idLeftHomeomorph g hg).toEquiv = idLeftEquiv g := rfl
/-- Evaluation of `idLeftHomeomorph` extracts the second coordinate. -/
@[simp, grind =] theorem idLeftHomeomorph_apply (w) : idLeftHomeomorph g hg w = w.snd := rfl
/-- First coordinate of `(idLeftHomeomorph g hg).symm z` is `g z`. -/
@[simp, grind =] theorem fst_idLeftHomeomorph_symm (z : Z) :
    ((idLeftHomeomorph g hg).symm z).fst = g z := rfl
/-- Second coordinate of `(idLeftHomeomorph g hg).symm z` is `z`. -/
@[simp, grind =] theorem snd_idLeftHomeomorph_symm (z : Z) :
    ((idLeftHomeomorph g hg).symm z).snd = z := rfl
/-- Composing `g` with `idLeftHomeomorph g hg` equals `Pullback.fst`. -/
@[simp] theorem comp_idLeftHomeomorph : g ∘ ⇑(idLeftHomeomorph g hg) = Pullback.fst :=
  funext fun w ↦ w.2.symm
/-- Composing `Pullback.fst` with `(idLeftHomeomorph g hg).symm` equals `g`. -/
@[simp] theorem fst_comp_idLeftHomeomorph_symm :
    (Pullback.fst : (@id Y).Pullback g → Y) ∘ ⇑(idLeftHomeomorph g hg).symm = g := rfl
/-- Composing `Pullback.snd` with `(idLeftHomeomorph g hg).symm` equals `id`. -/
@[simp] theorem snd_comp_idLeftHomeomorph_symm :
    (Pullback.snd : (@id Y).Pullback g → Z) ∘ ⇑(idLeftHomeomorph g hg).symm = id := rfl

end IdLeftHomeomorph

section IdRightHomeomorph

variable [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) (hf : Continuous f)

/-- Homeomorphism `f.Pullback (@id Y) ≃ₜ X` for continuous `f : X → Y` via `Pullback.fst`. -/
@[expose] def idRightHomeomorph : f.Pullback (@id Y) ≃ₜ X where
  toEquiv := idRightEquiv f
  continuous_toFun := Pullback.continuous_fst
  continuous_invFun := (continuous_id.prodMk hf).subtype_mk _

/-- Underlying equivalence of `idRightHomeomorph` is `idRightEquiv`. -/
@[simp] theorem idRightHomeomorph_toEquiv : (idRightHomeomorph f hf).toEquiv = idRightEquiv f := rfl
/-- Evaluation of `idRightHomeomorph` extracts the first coordinate. -/
@[simp, grind =] theorem idRightHomeomorph_apply (w) : idRightHomeomorph f hf w = w.fst := rfl
/-- First coordinate of `(idRightHomeomorph f hf).symm x` is `x`. -/
@[simp, grind =] theorem fst_idRightHomeomorph_symm (x : X) :
    ((idRightHomeomorph f hf).symm x).fst = x := rfl
/-- Second coordinate of `(idRightHomeomorph f hf).symm x` is `f x`. -/
@[simp, grind =] theorem snd_idRightHomeomorph_symm (x : X) :
    ((idRightHomeomorph f hf).symm x).snd = f x := rfl
/-- Composing `f` with `idRightHomeomorph f hf` equals `Pullback.snd`. -/
@[simp] theorem comp_idRightHomeomorph : f ∘ ⇑(idRightHomeomorph f hf) = Pullback.snd :=
  funext fun w ↦ w.2
/-- Composing `Pullback.snd` with `(idRightHomeomorph f hf).symm` equals `f`. -/
@[simp] theorem snd_comp_idRightHomeomorph_symm :
    (Pullback.snd : f.Pullback (@id Y) → Y) ∘ ⇑(idRightHomeomorph f hf).symm = f := rfl
/-- Composing `Pullback.fst` with `(idRightHomeomorph f hf).symm` equals `id`. -/
@[simp] theorem fst_comp_idRightHomeomorph_symm :
    (Pullback.fst : f.Pullback (@id Y) → X) ∘ ⇑(idRightHomeomorph f hf).symm = id := rfl

end IdRightHomeomorph

end IdentityBaseChange

section Pasting

variable {X Y Z W : Type*} {f : X → Y} {h : Y → W} {g : Z → W}

/-- Pullback pasting equivalence `(h ∘ f).Pullback g ≃ f.Pullback (Pullback.fst : h.Pullback g → Y)`
sending `(x, z)` to `(x, (f x, z))`. -/
@[expose] def pasteEquiv : (h ∘ f).Pullback g ≃ f.Pullback (Pullback.fst : h.Pullback g → Y) where
  toFun p := ⟨(p.fst, ⟨(f p.fst, p.snd), p.2⟩), rfl⟩
  invFun q := ⟨(q.fst, q.snd.snd), (congrArg h q.2).trans q.snd.2⟩
  left_inv _ := Pullback.ext rfl rfl
  right_inv q := Pullback.ext rfl (Pullback.ext q.2 rfl)

/-- First projection of `pasteEquiv p` equals `p.fst`. -/
@[simp, grind =] theorem fst_pasteEquiv (p : (h ∘ f).Pullback g) : (pasteEquiv p).fst = p.fst := rfl
/-- Inner first projection of `pasteEquiv p` equals `f p.fst`. -/
@[simp, grind =] theorem fst_snd_pasteEquiv (p : (h ∘ f).Pullback g) :
    (pasteEquiv p).snd.fst = f p.fst := rfl
/-- Inner second projection of `pasteEquiv p` equals `p.snd`. -/
@[simp, grind =] theorem snd_snd_pasteEquiv (p : (h ∘ f).Pullback g) :
    (pasteEquiv p).snd.snd = p.snd := rfl
/-- First projection of `pasteEquiv.symm q` equals `q.fst`. -/
@[simp, grind =] theorem fst_pasteEquiv_symm (q) :
    ((pasteEquiv (f := f) (h := h) (g := g)).symm q).fst = q.fst := rfl
/-- Second projection of `pasteEquiv.symm q` equals `q.snd.snd`. -/
@[simp, grind =] theorem snd_pasteEquiv_symm (q) :
    ((pasteEquiv (f := f) (h := h) (g := g)).symm q).snd = q.snd.snd := rfl

section PasteHomeomorph

variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] (hf : Continuous f)

/-- Pullback pasting homeomorphism `(h ∘ f).Pullback g ≃ₜ f.Pullback (Pullback.fst : h.Pullback g →
Y)` for continuous `f : X → Y` (with no topology on `W` or continuity on `h`, `g`). -/
@[expose] def pasteHomeomorph :
    (h ∘ f).Pullback g ≃ₜ f.Pullback (Pullback.fst : h.Pullback g → Y) where
  toEquiv := pasteEquiv
  continuous_toFun := (Pullback.continuous_fst.prodMk
    (((hf.comp Pullback.continuous_fst).prodMk Pullback.continuous_snd).subtype_mk _)).subtype_mk _
  continuous_invFun := (Pullback.continuous_fst.prodMk
    (Pullback.continuous_snd.comp Pullback.continuous_snd)).subtype_mk _

/-- Underlying equivalence of `pasteHomeomorph` is `pasteEquiv`. -/
@[simp] theorem pasteHomeomorph_toEquiv :
    (pasteHomeomorph (h := h) (g := g) hf).toEquiv = pasteEquiv := rfl
/-- First projection of `pasteHomeomorph hf p` equals `p.fst`. -/
@[simp, grind =] theorem fst_pasteHomeomorph (p : (h ∘ f).Pullback g) :
    (pasteHomeomorph hf p).fst = p.fst := rfl
/-- Inner first projection of `pasteHomeomorph hf p` equals `f p.fst`. -/
@[simp, grind =] theorem fst_snd_pasteHomeomorph (p : (h ∘ f).Pullback g) :
    (pasteHomeomorph hf p).snd.fst = f p.fst := rfl
/-- Inner second projection of `pasteHomeomorph hf p` equals `p.snd`. -/
@[simp, grind =] theorem snd_snd_pasteHomeomorph (p : (h ∘ f).Pullback g) :
    (pasteHomeomorph hf p).snd.snd = p.snd := rfl
/-- First projection of `(pasteHomeomorph hf).symm q` equals `q.fst`. -/
@[simp, grind =] theorem fst_pasteHomeomorph_symm (q) :
    ((pasteHomeomorph (h := h) (g := g) hf).symm q).fst = q.fst := rfl
/-- Second projection of `(pasteHomeomorph hf).symm q` equals `q.snd.snd`. -/
@[simp, grind =] theorem snd_pasteHomeomorph_symm (q) :
    ((pasteHomeomorph (h := h) (g := g) hf).symm q).snd = q.snd.snd := rfl
/-- `pasteHomeomorph` commutes with `Pullback.fst`. -/
@[simp] theorem fst_comp_pasteHomeomorph :
    (Pullback.fst : f.Pullback (Pullback.fst : h.Pullback g → Y) → X) ∘
      ⇑(pasteHomeomorph (h := h) (g := g) hf) = Pullback.fst := rfl
/-- `(pasteHomeomorph hf).symm` commutes with `Pullback.fst`. -/
@[simp] theorem fst_comp_pasteHomeomorph_symm :
    (Pullback.fst : (h ∘ f).Pullback g → X) ∘
      ⇑(pasteHomeomorph (h := h) (g := g) hf).symm = Pullback.fst := rfl

end PasteHomeomorph

end Pasting

section UniversalLift

variable {W X Y Z : Type*} {f : X → Y} {g : Z → Y}

/-- Universal cone lift `W → f.Pullback g` induced by `α : W → X`, `β : W → Z`, and
`h : ∀ w, f (α w) = g (β w)`. -/
@[expose] def lift (α : W → X) (β : W → Z) (h : ∀ w, f (α w) = g (β w)) (w : W) : f.Pullback g :=
  ⟨(α w, β w), h w⟩

/-- Definitional formula for `Function.Pullback.lift`. -/
theorem lift_def (α : W → X) (β : W → Z) (h : ∀ w, f (α w) = g (β w)) (w : W) :
    lift α β h w = ⟨(α w, β w), h w⟩ := rfl
/-- First projection of `lift α β h w` equals `α w`. -/
@[simp, grind =] theorem fst_lift (α : W → X) (β : W → Z) (h : ∀ w, f (α w) = g (β w)) (w : W) :
    (lift α β h w).fst = α w := rfl
/-- Second projection of `lift α β h w` equals `β w`. -/
@[simp, grind =] theorem snd_lift (α : W → X) (β : W → Z) (h : ∀ w, f (α w) = g (β w)) (w : W) :
    (lift α β h w).snd = β w := rfl
/-- Composing `Pullback.fst` with `lift α β h` equals `α`. -/
@[simp] theorem fst_comp_lift (α : W → X) (β : W → Z) (h : ∀ w, f (α w) = g (β w)) :
    (Pullback.fst : f.Pullback g → X) ∘ lift α β h = α := rfl
/-- Composing `Pullback.snd` with `lift α β h` equals `β`. -/
@[simp] theorem snd_comp_lift (α : W → X) (β : W → Z) (h : ∀ w, f (α w) = g (β w)) :
    (Pullback.snd : f.Pullback g → Z) ∘ lift α β h = β := rfl

/-- `Function.Pullback.lift` is continuous whenever `α` and `β` are continuous. -/
@[fun_prop] theorem continuous_lift [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Z]
    {α : W → X} {β : W → Z} (hα : Continuous α) (hβ : Continuous β)
    (h : ∀ w, f (α w) = g (β w)) : Continuous (lift α β h) :=
  (hα.prodMk hβ).subtype_mk h

section ContinuousLift

variable [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Z]

/-- Bundled continuous maps into `f.Pullback g` correspond bijectively to compatible pairs in
`C(W, X) × C(W, Z)`. -/
@[expose] def continuousLiftEquiv :
    C(W, f.Pullback g) ≃ { p : C(W, X) × C(W, Z) // ∀ w, f (p.1 w) = g (p.2 w) } where
  toFun φ := ⟨(⟨Pullback.fst ∘ φ, by fun_prop⟩, ⟨Pullback.snd ∘ φ, by fun_prop⟩), fun w ↦ (φ w).2⟩
  invFun p := ⟨lift p.1.1 p.1.2 p.2, continuous_lift p.1.1.continuous p.1.2.continuous p.2⟩
  left_inv _ := ContinuousMap.ext fun _ ↦ Pullback.ext rfl rfl
  right_inv _ := Subtype.ext <| Prod.ext (ContinuousMap.ext fun _ ↦ rfl)
    (ContinuousMap.ext fun _ ↦ rfl)

/-- First component of `continuousLiftEquiv φ` evaluated at `w`. -/
@[simp, grind =] theorem continuousLiftEquiv_apply_fst (φ : C(W, f.Pullback g)) (w : W) :
    (continuousLiftEquiv φ).1.1 w = (φ w).fst := rfl
/-- Second component of `continuousLiftEquiv φ` evaluated at `w`. -/
@[simp, grind =] theorem continuousLiftEquiv_apply_snd (φ : C(W, f.Pullback g)) (w : W) :
    (continuousLiftEquiv φ).1.2 w = (φ w).snd := rfl
/-- First projection of `continuousLiftEquiv.symm p w`. -/
@[simp, grind =] theorem fst_continuousLiftEquiv_symm_apply (p) (w : W) :
    ((continuousLiftEquiv (W := W) (f := f) (g := g)).symm p w).fst = p.1.1 w := rfl
/-- Second projection of `continuousLiftEquiv.symm p w`. -/
@[simp, grind =] theorem snd_continuousLiftEquiv_symm_apply (p) (w : W) :
    ((continuousLiftEquiv (W := W) (f := f) (g := g)).symm p w).snd = p.1.2 w := rfl

end ContinuousLift

section SectionEquivLift

variable [TopologicalSpace X] [TopologicalSpace Z]

/-- Bijection between continuous sections of `Pullback.fst : f.Pullback g → X` and continuous lifts
`l : C(X, Z)` satisfying `g ∘ l = f`. -/
@[expose] def sectionEquivLift :
    { s : C(X, f.Pullback g) // LeftInverse Pullback.fst s } ≃ { l : C(X, Z) // g ∘ l = f } where
  toFun s := ⟨⟨Pullback.snd ∘ s.1, by fun_prop⟩,
    funext fun x ↦ (s.1 x).2.symm.trans (congrArg f (s.2 x))⟩
  invFun l := ⟨⟨lift id l.1 (fun x ↦ (congr_fun l.2 x).symm),
    continuous_lift continuous_id l.1.continuous _⟩, fun _ ↦ rfl⟩
  left_inv s := Subtype.ext <| ContinuousMap.ext fun x ↦ Pullback.ext (s.2 x).symm rfl
  right_inv _ := Subtype.ext <| ContinuousMap.ext fun _ ↦ rfl

/-- Evaluation of `sectionEquivLift s` at `x`. -/
@[simp, grind =] theorem sectionEquivLift_apply_apply (s) (x : X) :
    ((sectionEquivLift (f := f) (g := g) s).1 x) = (s.1 x).snd := rfl
/-- First projection of `sectionEquivLift.symm l` at `x`. -/
@[simp, grind =] theorem fst_sectionEquivLift_symm_apply (l) (x : X) :
    (((sectionEquivLift (f := f) (g := g)).symm l).1 x).fst = x := rfl
/-- Second projection of `sectionEquivLift.symm l` at `x`. -/
@[simp, grind =] theorem snd_sectionEquivLift_symm_apply (l) (x : X) :
    (((sectionEquivLift (f := f) (g := g)).symm l).1 x).snd = l.1 x := rfl

/-- `Pullback.fst : f.Pullback g → X` admits a continuous section iff `f` lifts continuously across
`g`. -/
theorem exists_continuous_leftInverse_fst_iff :
    (∃ s : X → f.Pullback g, Continuous s ∧ LeftInverse Pullback.fst s) ↔
      ∃ l : X → Z, Continuous l ∧ g ∘ l = f :=
  ⟨fun ⟨s, hs, hinv⟩ ↦ let l := sectionEquivLift (f := f) (g := g) ⟨⟨s, hs⟩, hinv⟩
    ⟨l.1, l.1.continuous, l.2⟩,
   fun ⟨l, hl, hgl⟩ ↦ let s := (sectionEquivLift (f := f) (g := g)).symm ⟨⟨l, hl⟩, hgl⟩
    ⟨s.1, s.1.continuous, s.2⟩⟩

end SectionEquivLift

end UniversalLift

/-! ### Symmetric and joint fiber equivalences -/

section FiberEquivs

variable {X : Type u} {Y : Type v} {Z : Type w} {f : X → Y} {g : Z → Y}

/-- Canonical equivalence `(Pullback.snd : f.Pullback g → Z) ⁻¹' {z} ≃ f ⁻¹' {g z}`. -/
@[expose] def sndPreimageEquiv (z : Z) :
    (Pullback.snd : f.Pullback g → Z) ⁻¹' {z} ≃ f ⁻¹' {g z} where
  toFun w := ⟨w.1.fst, w.1.2.trans (congrArg g w.2)⟩
  invFun x := ⟨⟨(x.1, z), x.2⟩, rfl⟩
  left_inv w := Subtype.ext (Pullback.ext rfl w.2.symm)
  right_inv _ := rfl

/-- Underlying `X`-point of `sndPreimageEquiv z w`. -/
@[simp, grind =] theorem sndPreimageEquiv_apply_coe (z : Z) (w) :
    (sndPreimageEquiv (f := f) (g := g) z w : X) = w.1.fst := rfl
/-- First coordinate of `(sndPreimageEquiv z).symm x`. -/
@[simp, grind =] theorem fst_sndPreimageEquiv_symm_apply (z : Z) (x : f ⁻¹' {g z}) :
    ((sndPreimageEquiv z).symm x : f.Pullback g).fst = x := rfl
/-- Second coordinate of `(sndPreimageEquiv z).symm x`. -/
@[simp, grind =] theorem snd_sndPreimageEquiv_symm_apply (z : Z) (x : f ⁻¹' {g z}) :
    ((sndPreimageEquiv z).symm x : f.Pullback g).snd = z := rfl

/-- Canonical equivalence `(Pullback.base : f.Pullback g → Y) ⁻¹' {y} ≃ f ⁻¹' {y} × g ⁻¹' {y}`. -/
@[expose] def basePreimageEquiv (y : Y) :
    (Pullback.base : f.Pullback g → Y) ⁻¹' {y} ≃ f ⁻¹' {y} × g ⁻¹' {y} where
  toFun w := (⟨w.1.fst, w.2⟩, ⟨w.1.snd, w.1.2.symm.trans w.2⟩)
  invFun pq := ⟨⟨(pq.1.1, pq.2.1), pq.1.2.trans pq.2.2.symm⟩, pq.1.2⟩
  left_inv _ := Subtype.ext (Pullback.ext rfl rfl)
  right_inv _ := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)

/-- First coordinate of `basePreimageEquiv y w`. -/
@[simp, grind =] theorem fst_coe_basePreimageEquiv (y : Y) (w) :
    ((basePreimageEquiv (f := f) (g := g) y w).1 : X) = w.1.fst := rfl
/-- Second coordinate of `basePreimageEquiv y w`. -/
@[simp, grind =] theorem snd_coe_basePreimageEquiv (y : Y) (w) :
    ((basePreimageEquiv (f := f) (g := g) y w).2 : Z) = w.1.snd := rfl
/-- First coordinate of `(basePreimageEquiv y).symm pq`. -/
@[simp, grind =] theorem fst_basePreimageEquiv_symm (y : Y) (pq : f ⁻¹' {y} × g ⁻¹' {y}) :
    ((basePreimageEquiv y).symm pq : f.Pullback g).fst = pq.1 := rfl
/-- Second coordinate of `(basePreimageEquiv y).symm pq`. -/
@[simp, grind =] theorem snd_basePreimageEquiv_symm (y : Y) (pq : f ⁻¹' {y} × g ⁻¹' {y}) :
    ((basePreimageEquiv y).symm pq : f.Pullback g).snd = pq.2 := rfl

end FiberEquivs

end Function.Pullback

/-! ### Cardinality, covering structure, degree formulas, and covering classes under base change -/

section BaseFiberCardinals

/-- Universe-polymorphic cardinal product formula for the fiber of `Pullback.base` over `y : Y`. -/
theorem Cardinal.lift_mk_preimage_pullback_base_singleton {X : Type u} {Y : Type v} {Z : Type w}
    (f : X → Y) (g : Z → Y) (y : Y) :
    Cardinal.mk ((Pullback.base : f.Pullback g → Y) ⁻¹' {y}) =
      Cardinal.lift.{w} (Cardinal.mk (f ⁻¹' {y})) *
        Cardinal.lift.{u} (Cardinal.mk (g ⁻¹' {y})) := by
  rw [Cardinal.mk_congr (Pullback.basePreimageEquiv y), Cardinal.mk_prod]

/-- Same-universe cardinal product formula for the fiber of `Pullback.base` over `y : Y`. -/
theorem Cardinal.mk_preimage_pullback_base_singleton {X Z : Type u} {Y : Type v}
    (f : X → Y) (g : Z → Y) (y : Y) :
    Cardinal.mk ((Pullback.base : f.Pullback g → Y) ⁻¹' {y}) =
      Cardinal.mk (f ⁻¹' {y}) * Cardinal.mk (g ⁻¹' {y}) := by
  rw [Cardinal.lift_mk_preimage_pullback_base_singleton, Cardinal.lift_id, Cardinal.lift_id]

/-- Cardinality of the `Pullback.fst`-fiber over `x` equals that of the `g`-fiber over `f x`. -/
@[simp, grind =] theorem Function.Pullback.ncard_preimage_fst_singleton_fiber_product
    {X : Type u} {Y : Type v} {Z : Type w} {f : X → Y} {g : Z → Y} (x : X) :
    ((Pullback.fst : f.Pullback g → X) ⁻¹' {x}).ncard = (g ⁻¹' {f x}).ncard := by
  simp only [← Nat.card_coe_set_eq, Nat.card_congr (Pullback.fstPreimageEquiv x)]

/-- Cardinality of the `Pullback.snd`-fiber over `z` equals that of the `f`-fiber over `g z`. -/
@[simp, grind =] theorem Function.Pullback.ncard_preimage_snd_singleton
    {X : Type u} {Y : Type v} {Z : Type w} {f : X → Y} {g : Z → Y} (z : Z) :
    ((Pullback.snd : f.Pullback g → Z) ⁻¹' {z}).ncard = (f ⁻¹' {g z}).ncard := by
  simp only [← Nat.card_coe_set_eq, Nat.card_congr (Pullback.sndPreimageEquiv z)]

/-- Cardinality of the `Pullback.base`-fiber over `y` is the product of the fiber cardinalities. -/
@[simp, grind =] theorem Function.Pullback.ncard_preimage_base_singleton
    {X : Type u} {Y : Type v} {Z : Type w} {f : X → Y} {g : Z → Y} (y : Y) :
    ((Pullback.base : f.Pullback g → Y) ⁻¹' {y}).ncard =
      (f ⁻¹' {y}).ncard * (g ⁻¹' {y}).ncard := by
  simp only [← Nat.card_coe_set_eq, Nat.card_congr (Pullback.basePreimageEquiv y), Nat.card_prod]

end BaseFiberCardinals

section PullbackCoverings

variable {X : Type u} {Y : Type v} {Z : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {f : X → Y} {g : Z → Y}

/-- If `g z` is evenly covered by `f` with fiber `I` and `g` is continuous, then `z` is evenly
covered with fiber `I` by `Pullback.snd : f.Pullback g → Z`. -/
theorem IsEvenlyCovered.pullback_snd {I : Type*} [TopologicalSpace I] {z : Z} (hg : Continuous g)
    (hf : IsEvenlyCovered f (g z) I) : IsEvenlyCovered (Pullback.snd : f.Pullback g → Z) z I :=
  (hf.pullback_fst hg).comp_homeomorph Pullback.commHomeomorph

/-- Pulling `IsCoveringMap f` back along continuous `g` yields `IsCoveringMap Pullback.snd`. -/
theorem IsCoveringMap.pullback_snd (hf : IsCoveringMap f) (hg : Continuous g) :
    IsCoveringMap (Pullback.snd : f.Pullback g → Z) :=
  (hf.pullback_fst hg).comp_homeomorph Pullback.commHomeomorph

/-- Pulling `IsCoveringMapOn f s` back along continuous `g` gives `IsCoveringMapOn` on `g ⁻¹' s`. -/
theorem IsCoveringMapOn.pullback_snd {s : Set Y} (hf : IsCoveringMapOn f s) (hg : Continuous g) :
    IsCoveringMapOn (Pullback.snd : f.Pullback g → Z) (g ⁻¹' s) :=
  (hf.pullback_fst hg).comp_homeomorph Pullback.commHomeomorph

/-- If `f` is a covering map on `s` and continuous `g` lands in `s`, then `Pullback.snd` is a
covering map. -/
theorem IsCoveringMapOn.isCoveringMap_pullback_snd {s : Set Y} (hf : IsCoveringMapOn f s)
    (hg : Continuous g) (hgs : ∀ z, g z ∈ s) : IsCoveringMap (Pullback.snd : f.Pullback g → Z) :=
  fun z ↦ hf.pullback_snd hg z (hgs z)

/-- **Joint fiber-product evenly covered neighborhood.** If `y : Y` is evenly covered by `f` with
fiber `I` and by `g` with fiber `J`, then `y` is evenly covered by `Pullback.base : f.Pullback g →
Y` with discrete fiber `I × J`, intersecting $U_1 \cap U_2$ directly with zero global continuity,
surjectivity, or finiteness assumptions. -/
theorem IsEvenlyCovered.pullback_base {I J : Type*} [TopologicalSpace I] [TopologicalSpace J]
    {y : Y} (hf : IsEvenlyCovered f y I) (hg : IsEvenlyCovered g y J) :
    IsEvenlyCovered (Pullback.base : f.Pullback g → Y) y (I × J) := by
  obtain ⟨hI, U₁, hy₁, hU₁, hfU₁, H₁, hH₁⟩ := hf
  obtain ⟨hJ, U₂, hy₂, hU₂, hgU₂, H₂, hH₂⟩ := hg
  let _ := hI; let _ := hJ
  let U : Set Y := U₁ ∩ U₂
  have hfg (w : f.Pullback g) : f w.fst = g w.snd := w.2
  have hbU : IsOpen ((Pullback.base : f.Pullback g → Y) ⁻¹' U) := by
    have hpre : (Pullback.base : f.Pullback g → Y) ⁻¹' U =
        Pullback.fst ⁻¹' (f ⁻¹' U₁) ∩ Pullback.snd ⁻¹' (g ⁻¹' U₂) := by
      ext w; simp only [U, mem_preimage, mem_inter_iff, Pullback.base_eq_fst, hfg w]
    exact hpre ▸ (hfU₁.preimage Pullback.continuous_fst).inter
      (hgU₂.preimage Pullback.continuous_snd)
  let k₁ (w : (Pullback.base : f.Pullback g → Y) ⁻¹' U) : f ⁻¹' U₁ := ⟨w.1.fst, w.2.1⟩
  let k₂ (w : (Pullback.base : f.Pullback g → Y) ⁻¹' U) : g ⁻¹' U₂ :=
    ⟨w.1.snd, by change g w.1.snd ∈ U₂; rw [← hfg w.1]; exact w.2.2⟩
  have hk₁ : Continuous k₁ := by fun_prop
  have hk₂ : Continuous k₂ := by fun_prop
  let l₁ (v : U × (I × J)) : f ⁻¹' U₁ := H₁.symm (⟨v.1.1, v.1.2.1⟩, v.2.1)
  let l₂ (v : U × (I × J)) : g ⁻¹' U₂ := H₂.symm (⟨v.1.1, v.1.2.2⟩, v.2.2)
  have hl₁ : Continuous l₁ := by fun_prop
  have hl₂ : Continuous l₂ := by fun_prop
  have hfl₁ (v : U × (I × J)) : f (l₁ v).1 = v.1.1 := by
    rw [← hH₁ (l₁ v), Homeomorph.apply_symm_apply]
  have hgl₂ (v : U × (I × J)) : g (l₂ v).1 = v.1.1 := by
    rw [← hH₂ (l₂ v), Homeomorph.apply_symm_apply]
  refine ⟨inferInstance, U, ⟨hy₁, hy₂⟩, hU₁.inter hU₂, hbU,
    { toFun w := (⟨w.1.base, w.2⟩, ((H₁ (k₁ w)).2, (H₂ (k₂ w)).2))
      invFun v := ⟨⟨((l₁ v).1, (l₂ v).1), (hfl₁ v).trans (hgl₂ v).symm⟩, by
        change f (l₁ v).1 ∈ U; rw [hfl₁ v]; exact v.1.2⟩
      left_inv w := by
        have hp₁ : (⟨w.1.base, w.2.1⟩, (H₁ (k₁ w)).2) = H₁ (k₁ w) :=
          Prod.ext (Subtype.ext (hH₁ (k₁ w)).symm) rfl
        have hp₂ : (⟨w.1.base, w.2.2⟩, (H₂ (k₂ w)).2) = H₂ (k₂ w) :=
          Prod.ext (Subtype.ext ((hH₂ (k₂ w)).trans (hfg w.1).symm).symm) rfl
        exact Subtype.ext <| Pullback.ext
          (congrArg Subtype.val ((congrArg H₁.symm hp₁).trans (H₁.symm_apply_apply (k₁ w))))
          (congrArg Subtype.val ((congrArg H₂.symm hp₂).trans (H₂.symm_apply_apply (k₂ w))))
      right_inv v := Prod.ext (Subtype.ext (hfl₁ v)) <| Prod.ext
        (Prod.mk.inj (H₁.apply_symm_apply (⟨v.1.1, v.1.2.1⟩, v.2.1))).2
        (Prod.mk.inj (H₂.apply_symm_apply (⟨v.1.1, v.1.2.2⟩, v.2.2))).2
      continuous_toFun := by
        have : Continuous fun w : (Pullback.base : f.Pullback g → Y) ⁻¹' U ↦
            (⟨w.1.base, w.2⟩ : U) :=
          Continuous.subtype_mk
            ((continuous_subtype_val.comp (continuous_fst.comp (H₁.continuous.comp hk₁))).congr
              fun w ↦ hH₁ (k₁ w)) _
        fun_prop
      continuous_invFun := by fun_prop },
    fun _ ↦ rfl⟩

/-- **The fiber product of two covering maps over `Y` is a covering map over `Y`**, with zero
finiteness or surjectivity assumptions on the fibers of `f` or `g`. -/
theorem IsCoveringMap.pullback_base (hf : IsCoveringMap f) (hg : IsCoveringMap g) :
    IsCoveringMap (Pullback.base : f.Pullback g → Y) :=
  fun y ↦ ((hf y).pullback_base (hg y)).to_isEvenlyCovered_preimage

/-- Covering degree of `Pullback.fst : f.Pullback g → X` at `x : X` equals `hg.degree (f x)`
(its `simp` normal form is `Function.Pullback.ncard_preimage_fst_singleton_fiber_product` via
`degree_apply`). -/
@[grind =] theorem IsCoveringMap.degree_pullback_fst (hg : IsCoveringMap g)
    (hf : Continuous f) (x : X) : (hg.pullback_fst hf).degree x = hg.degree (f x) := by
  rw [IsCoveringMap.degree_apply, IsCoveringMap.degree_apply,
    Nat.card_congr (Pullback.fstPreimageEquiv x)]

/-- Covering degree of `Pullback.snd : f.Pullback g → Z` at `z : Z` equals `hf.degree (g z)`
(its `simp` normal form is `Function.Pullback.ncard_preimage_snd_singleton` via `degree_apply`). -/
@[grind =] theorem IsCoveringMap.degree_pullback_snd (hf : IsCoveringMap f)
    (hg : Continuous g) (z : Z) : (hf.pullback_snd hg).degree z = hf.degree (g z) := by
  rw [IsCoveringMap.degree_apply, IsCoveringMap.degree_apply,
    Nat.card_congr (Pullback.sndPreimageEquiv z)]

/-- Covering degree of `Pullback.base : f.Pullback g → Y` at `y : Y` equals
`hf.degree y * hg.degree y` (including when either fiber is empty or infinite). -/
@[grind =] theorem IsCoveringMap.degree_pullback_base (hf : IsCoveringMap f)
    (hg : IsCoveringMap g) (y : Y) :
    (hf.pullback_base hg).degree y = hf.degree y * hg.degree y := by
  rw [IsCoveringMap.degree_apply, IsCoveringMap.degree_apply, IsCoveringMap.degree_apply,
    Nat.card_congr (Pullback.basePreimageEquiv y), Nat.card_prod]

/-- Base change of `TauCeti.IsFiniteCover g` along continuous `f` via `Pullback.fst`. -/
theorem TauCeti.IsFiniteCover.pullback_fst (hg : TauCeti.IsFiniteCover g) (hf : Continuous f) :
    TauCeti.IsFiniteCover (Pullback.fst : f.Pullback g → X) where
  isCoveringMap := hg.isCoveringMap.pullback_fst hf
  surjective x := let ⟨z, hz⟩ := hg.surjective (f x); ⟨⟨(x, z), hz.symm⟩, rfl⟩
  finite_fiber x := by
    have := hg.finite_fiber (f x); exact Finite.of_equiv _ (Pullback.fstPreimageEquiv x).symm

/-- Base change of `TauCeti.IsFiniteCover f` along continuous `g` via `Pullback.snd`. -/
theorem TauCeti.IsFiniteCover.pullback_snd (hf : TauCeti.IsFiniteCover f) (hg : Continuous g) :
    TauCeti.IsFiniteCover (Pullback.snd : f.Pullback g → Z) where
  isCoveringMap := hf.isCoveringMap.pullback_snd hg
  surjective z := let ⟨x, hx⟩ := hf.surjective (g z); ⟨⟨(x, z), hx⟩, rfl⟩
  finite_fiber z := by
    have := hf.finite_fiber (g z); exact Finite.of_equiv _ (Pullback.sndPreimageEquiv z).symm

/-- The joint fiber product of two finite covers over `Y` is a finite cover over `Y`. -/
theorem TauCeti.IsFiniteCover.pullback_base (hf : TauCeti.IsFiniteCover f)
    (hg : TauCeti.IsFiniteCover g) :
    TauCeti.IsFiniteCover (Pullback.base : f.Pullback g → Y) where
  isCoveringMap := hf.isCoveringMap.pullback_base hg.isCoveringMap
  surjective y := by
    obtain ⟨x, hx⟩ := hf.surjective y; obtain ⟨z, hz⟩ := hg.surjective y
    exact ⟨⟨(x, z), hx.trans hz.symm⟩, hx⟩
  finite_fiber y := by
    have := hf.finite_fiber y; have := hg.finite_fiber y
    exact Finite.of_equiv _ (Pullback.basePreimageEquiv y).symm

/-- Base change of `IsDoubleCover g` along continuous `f` via `Pullback.fst`. -/
theorem IsDoubleCover.pullback_fst (hg : IsDoubleCover g) (hf : Continuous f) :
    IsDoubleCover (Pullback.fst : f.Pullback g → X) :=
  isDoubleCover_iff.mpr ⟨hg.isCoveringMap.pullback_fst hf, fun x ↦
    (Nat.card_congr (Pullback.fstPreimageEquiv x)).trans (hg.natCard_fiber (f x))⟩

/-- Base change of `IsDoubleCover f` along continuous `g` via `Pullback.snd`. -/
theorem IsDoubleCover.pullback_snd (hf : IsDoubleCover f) (hg : Continuous g) :
    IsDoubleCover (Pullback.snd : f.Pullback g → Z) :=
  isDoubleCover_iff.mpr ⟨hf.isCoveringMap.pullback_snd hg, fun z ↦
    (Nat.card_congr (Pullback.sndPreimageEquiv z)).trans (hf.natCard_fiber (g z))⟩

/-- Base change of `IsGloballyTrivial g` along continuous `f` via `Pullback.fst` across arbitrary
universe levels. -/
theorem IsGloballyTrivial.pullback_fst (hg : IsGloballyTrivial g) (hf : Continuous f) :
    IsGloballyTrivial (Pullback.fst : f.Pullback g → X) := by
  obtain ⟨F, tF, hd, H, hH⟩ := isGloballyTrivial_iff.mp hg
  let _ : TopologicalSpace F := tF; have _ : DiscreteTopology F := hd
  have hH_fst (z : Z) : (H z).1 = g z := congr_fun hH z
  have hinv_rel (xi : X × ULift.{u} F) : f xi.1 = g (H.symm (f xi.1, xi.2.down)) := by
    rw [← hH_fst, Homeomorph.apply_symm_apply]
  let H' : f.Pullback g ≃ₜ X × ULift.{u} F :=
    { toFun w := (w.fst, ULift.up (H w.snd).2)
      invFun xi := ⟨(xi.1, H.symm (f xi.1, xi.2.down)), hinv_rel xi⟩
      left_inv w := Pullback.ext rfl <| by
        have hpair : (f w.fst, (H w.snd).2) = H w.snd :=
          Prod.ext (w.2.trans (hH_fst w.snd).symm) rfl
        exact (congrArg H.symm hpair).trans (H.symm_apply_apply w.snd)
      right_inv xi := Prod.ext rfl <|
        congrArg ULift.up (congrArg Prod.snd (H.apply_symm_apply (f xi.1, xi.2.down)))
      continuous_toFun := by fun_prop
      continuous_invFun := (continuous_fst.prodMk (H.symm.continuous.comp
        ((hf.comp continuous_fst).prodMk
          (continuous_uliftDown.comp continuous_snd)))).subtype_mk hinv_rel }
  exact isGloballyTrivial_iff.mpr ⟨ULift.{u} F, inferInstance, inferInstance, H', rfl⟩

/-- Base change of `IsGloballyTrivial f` along continuous `g` via `Pullback.snd`. -/
theorem IsGloballyTrivial.pullback_snd (hf : IsGloballyTrivial f) (hg : Continuous g) :
    IsGloballyTrivial (Pullback.snd : f.Pullback g → Z) :=
  (hf.pullback_fst hg).comp_homeomorph Pullback.commHomeomorph

end PullbackCoverings

/-! ### Induced deck actions, regular base change, diagonal sections, and self-pullbacks -/

namespace Function.Pullback

section DeckPullback

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]

/-- Self-homeomorphism of `f.Pullback g` over `X` induced by `φ : deck g` on the second factor. -/
@[expose] def deckMapFst (f : X → Y) {g : Z → Y} (φ : deck g) : f.Pullback g ≃ₜ f.Pullback g where
  toFun w := ⟨(w.fst, (φ : Z ≃ₜ Z) w.snd), w.2.trans (deck.proj_smul φ w.snd).symm⟩
  invFun w := ⟨(w.fst, (φ⁻¹ : deck g).1 w.snd), w.2.trans (deck.proj_smul φ⁻¹ w.snd).symm⟩
  left_inv w := Pullback.ext rfl ((φ : Z ≃ₜ Z).symm_apply_apply w.snd)
  right_inv w := Pullback.ext rfl ((φ : Z ≃ₜ Z).apply_symm_apply w.snd)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- `deckMapFst f φ` acts trivially on the first coordinate. -/
@[simp, grind =] theorem fst_deckMapFst (f : X → Y) {g : Z → Y} (φ : deck g) (w) :
    (deckMapFst f φ w).fst = w.fst := rfl
/-- `deckMapFst f φ` acts by `φ` on the second coordinate. -/
@[simp, grind =] theorem snd_deckMapFst (f : X → Y) {g : Z → Y} (φ : deck g) (w) :
    (deckMapFst f φ w).snd = (φ : Z ≃ₜ Z) w.snd := rfl
/-- Inverse of `deckMapFst f φ` is `deckMapFst f φ⁻¹`. -/
@[simp, grind =] theorem deckMapFst_symm (f : X → Y) {g : Z → Y} (φ : deck g) :
    (deckMapFst f φ).symm = deckMapFst f φ⁻¹ := rfl
/-- `deckMapFst` sends the identity deck transformation to `Homeomorph.refl`. -/
@[simp] theorem deckMapFst_one (f : X → Y) (g : Z → Y) :
    deckMapFst f (1 : deck g) = Homeomorph.refl (f.Pullback g) := by ext w <;> rfl

/-- `Function.Pullback.deckMapFst` respects group multiplication in `deck g`. -/
theorem deckMapFst_mul (f : X → Y) {g : Z → Y} (φ ψ : deck g) :
    deckMapFst f (φ * ψ) = deckMapFst f φ * deckMapFst f ψ := by ext w <;> rfl
/-- `deckMapFst f φ` preserves `Pullback.fst`. -/
@[simp] theorem fst_comp_deckMapFst (f : X → Y) {g : Z → Y} (φ : deck g) :
    (Pullback.fst : f.Pullback g → X) ∘ ⇑(deckMapFst f φ) = Pullback.fst := rfl

/-- Group homomorphism `deck g →* deck (Pullback.fst : f.Pullback g → X)` via `deckMapFst`. -/
@[expose] def deckPullbackFstHom (f : X → Y) (g : Z → Y) :
    deck g →* deck (Pullback.fst : f.Pullback g → X) where
  toFun φ := ⟨deckMapFst f φ, rfl⟩
  map_one' := Subtype.ext (deckMapFst_one f g)
  map_mul' φ ψ := Subtype.ext (deckMapFst_mul f φ ψ)

/-- Underlying self-homeomorphism of `deckPullbackFstHom f g φ` is `deckMapFst f φ`. -/
@[simp, grind =] theorem coe_deckPullbackFstHom (f : X → Y) (g : Z → Y) (φ : deck g) :
    ((deckPullbackFstHom f g φ : deck (Pullback.fst : f.Pullback g → X)) :
      f.Pullback g ≃ₜ f.Pullback g) = deckMapFst f φ := rfl

/-- When `f : X → Y` is surjective, `deckPullbackFstHom f g` is injective. -/
theorem deckPullbackFstHom_injective_of_surjective {f : X → Y} (g : Z → Y) (hf : Surjective f) :
    Injective (deckPullbackFstHom f g) := fun _ _ hφψ ↦ by
  ext z; obtain ⟨x, hx⟩ := hf (g z)
  exact congrArg (fun η : deck (Pullback.fst : f.Pullback g → X) ↦
    ((η : f.Pullback g ≃ₜ f.Pullback g) ⟨(x, z), hx⟩).snd) hφψ

/-- When `g` is a covering map with preconnected `Z` and nonempty `f.Pullback g`,
`deckPullbackFstHom f g` is injective even when `f` is not surjective. -/
theorem deckPullbackFstHom_injective_of_preconnected [TopologicalSpace Y] [PreconnectedSpace Z]
    (f : X → Y) {g : Z → Y} [Nonempty (f.Pullback g)] (hg : IsCoveringMap g) :
    Injective (deckPullbackFstHom f g) := by
  obtain ⟨w₀⟩ := ‹Nonempty (f.Pullback g)›
  exact fun φ ψ hφψ ↦ TauCeti.Deck.eq_of_apply_eq hg φ ψ <| congrArg
    (fun η : deck (Pullback.fst : f.Pullback g → X) ↦
      ((η : f.Pullback g ≃ₜ f.Pullback g) w₀).snd) hφψ

end DeckPullback

end Function.Pullback

section RegularPullback

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] {f : X → Y} {g : Z → Y}

/-- `TauCeti.Deck.IsRegular` is stable under arbitrary base change along `f : X → Y`. -/
theorem TauCeti.Deck.IsRegular.pullback_fst (hg : TauCeti.Deck.IsRegular g) :
    TauCeti.Deck.IsRegular (Pullback.fst : f.Pullback g → X) := by
  rw [TauCeti.Deck.isRegular_iff_exists_apply_eq] at hg ⊢
  refine ⟨fun x ↦ let ⟨z, hz⟩ := hg.1 (f x); ⟨⟨(x, z), hz.symm⟩, rfl⟩, fun {w w'} hww' ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := hg.2 (w.2.symm.trans ((congrArg f hww').trans w'.2))
  exact ⟨Pullback.deckPullbackFstHom f g φ, Pullback.ext hww' hφ⟩

/-- Symmetric base-change stability of `TauCeti.Deck.IsRegular` along `Pullback.snd`. -/
theorem TauCeti.Deck.IsRegular.pullback_snd (hf : TauCeti.Deck.IsRegular f) :
    TauCeti.Deck.IsRegular (Pullback.snd : f.Pullback g → Z) :=
  (hf.pullback_fst (f := g)).conj Pullback.commHomeomorph.symm (fun _ ↦ rfl)

end RegularPullback

section DiagonalAndSelfPullback

/-- The diagonal map `toPullbackDiag g : Z → g.PullbackSelf` is continuous for any `g : Z → Y`. -/
@[fun_prop] theorem Function.continuous_toPullbackDiag {Z Y : Type*} [TopologicalSpace Z]
    (g : Z → Y) : Continuous (toPullbackDiag g) := (continuous_id.prodMk continuous_id).subtype_mk _

/-- `toPullbackDiag g` is a section of `Pullback.fst : g.PullbackSelf → Z`. -/
theorem Function.leftInverse_fst_toPullbackDiag {Z Y : Type*} (g : Z → Y) :
    LeftInverse (Pullback.fst : g.PullbackSelf → Z) (toPullbackDiag g) := fun _ ↦ rfl

/-- `toPullbackDiag g` is a section of `Pullback.snd : g.PullbackSelf → Z`. -/
theorem Function.leftInverse_snd_toPullbackDiag {Z Y : Type*} (g : Z → Y) :
    LeftInverse (Pullback.snd : g.PullbackSelf → Z) (toPullbackDiag g) := fun _ ↦ rfl

section CoveringDiagonal

variable {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y] {g : Z → Y}

/-- For any covering map `g : Z → Y`, `toPullbackDiag g` is an open embedding. -/
theorem IsCoveringMap.isOpenEmbedding_toPullbackDiag (hg : IsCoveringMap g) :
    IsOpenEmbedding (toPullbackDiag g) :=
  (hg.pullback_fst hg.continuous).isOpenEmbedding_of_leftInverse
    (Function.continuous_toPullbackDiag g) (Function.leftInverse_fst_toPullbackDiag g)

/-- For any covering map `g : Z → Y`, `toPullbackDiag g` is a closed embedding. -/
theorem IsCoveringMap.isClosedEmbedding_toPullbackDiag (hg : IsCoveringMap g) :
    IsClosedEmbedding (toPullbackDiag g) :=
  (hg.pullback_fst hg.continuous).isClosedEmbedding_of_leftInverse
    (Function.continuous_toPullbackDiag g) (Function.leftInverse_fst_toPullbackDiag g)

/-- For any covering map `g : Z → Y`, `Function.pullbackDiagonal g` is clopen. -/
theorem IsCoveringMap.isClopen_pullbackDiagonal (hg : IsCoveringMap g) :
    IsClopen (Function.pullbackDiagonal g) :=
  range_toPullbackDiag g ▸ (hg.pullback_fst hg.continuous).isClopen_range_of_leftInverse
    (Function.continuous_toPullbackDiag g) (Function.leftInverse_fst_toPullbackDiag g)

/-- Removing `Function.pullbackDiagonal g` from `g.PullbackSelf` leaves a covering map over `Z`. -/
theorem IsCoveringMap.domRestrict_compl_pullbackDiagonal (hg : IsCoveringMap g) :
    IsCoveringMap
      ((Function.pullbackDiagonal g)ᶜ.domRestrict (Pullback.fst : g.PullbackSelf → Z)) :=
  range_toPullbackDiag g ▸ (hg.pullback_fst hg.continuous).domRestrict_compl_range_of_leftInverse
    (Function.continuous_toPullbackDiag g) (Function.leftInverse_fst_toPullbackDiag g)

end CoveringDiagonal

namespace IsQuotientCoveringMap

section Comparison

variable {Z : Type u} {Y : Type v} {G : Type w}
  [TopologicalSpace Z] [TopologicalSpace Y] [Group G] [MulAction G Z] {g : Z → Y}

private def pullbackSelfMap (hq : IsQuotientCoveringMap g G) (p : Z × G) : g.PullbackSelf :=
  ⟨(p.1, p.2 • p.1), (hq.map_smul p.2).symm⟩

private theorem bijective_pullbackSelfMap (hq : IsQuotientCoveringMap g G) :
    Bijective (pullbackSelfMap hq) := by
  have := hq.isCancelSMul
  refine ⟨fun ⟨z₁, γ₁⟩ ⟨z₂, γ₂⟩ h ↦ ?_, fun w ↦ ?_⟩
  · have hz : z₁ = z₂ := congrArg Pullback.fst h
    subst hz
    exact Prod.ext rfl (IsCancelSMul.right_cancel γ₁ γ₂ z₁ (congrArg Pullback.snd h))
  · obtain ⟨γ, hγ⟩ := hq.apply_eq_iff_mem_orbit.mp w.2.symm
    exact ⟨(w.fst, γ), Pullback.ext rfl hγ⟩

section DiscreteGroup

variable [TopologicalSpace G] [DiscreteTopology G] (hq : IsQuotientCoveringMap g G)

private theorem continuous_pullbackSelfMap : Continuous (pullbackSelfMap hq) :=
  continuous_prod_of_discrete_right.mpr fun γ ↦
    (continuous_id.prodMk (hq.continuous_const_smul γ)).subtype_mk _

/-- **Explicit self-pullback trivialization of a quotient covering map.** For any quotient covering
map `g : Z → Y` under a discrete group `G` — with zero connectedness or separation assumptions on
`Z` or `Y` — `(z, γ) ↦ (z, γ • z)` is a homeomorphism `Z × G ≃ₜ g.PullbackSelf` over `Z`. -/
noncomputable def pullbackSelfHomeomorph : Z × G ≃ₜ g.PullbackSelf :=
  (IsLocalHomeomorph.of_comp (f := pullbackSelfMap hq) (g := (Pullback.fst : g.PullbackSelf → Z))
    (isCoveringMap_prod_fst (X := Z) (F := G)).isLocalHomeomorph
    (hq.isCoveringMap.pullback_fst hq.continuous).isLocalHomeomorph
    (continuous_pullbackSelfMap hq)).toHomeomorphOfBijective (bijective_pullbackSelfMap hq)

/-- First projection of `hq.pullbackSelfHomeomorph p` equals `p.1`. -/
@[simp, grind =] theorem fst_pullbackSelfHomeomorph (p : Z × G) :
    (hq.pullbackSelfHomeomorph p).fst = p.1 := by rfl
/-- Second projection of `hq.pullbackSelfHomeomorph p` equals `p.2 • p.1`. -/
@[simp, grind =] theorem snd_pullbackSelfHomeomorph (p : Z × G) :
    (hq.pullbackSelfHomeomorph p).snd = p.2 • p.1 := by rfl
/-- `hq.pullbackSelfHomeomorph` intertwines `Pullback.fst` with `Prod.fst`. -/
@[simp] theorem fst_comp_pullbackSelfHomeomorph :
    (Pullback.fst : g.PullbackSelf → Z) ∘ ⇑hq.pullbackSelfHomeomorph = Prod.fst := by rfl
/-- First coordinate of `hq.pullbackSelfHomeomorph.symm w` equals `w.fst`. -/
@[simp, grind =] theorem fst_pullbackSelfHomeomorph_symm (w : g.PullbackSelf) :
    (hq.pullbackSelfHomeomorph.symm w).1 = w.fst := by
  have hw := congrArg Pullback.fst (hq.pullbackSelfHomeomorph.apply_symm_apply w)
  rwa [fst_pullbackSelfHomeomorph] at hw
/-- `hq.pullbackSelfHomeomorph.symm` intertwines `Prod.fst` with `Pullback.fst`. -/
@[simp] theorem fst_comp_pullbackSelfHomeomorph_symm :
    Prod.fst ∘ ⇑hq.pullbackSelfHomeomorph.symm = (Pullback.fst : g.PullbackSelf → Z) :=
  funext hq.fst_pullbackSelfHomeomorph_symm
/-- The group coordinate of `hq.pullbackSelfHomeomorph.symm w` translates `w.fst` to `w.snd`. -/
@[simp, grind =] theorem snd_pullbackSelfHomeomorph_symm_smul (w : g.PullbackSelf) :
    (hq.pullbackSelfHomeomorph.symm w).2 • w.fst = w.snd := by
  have hw := congrArg Pullback.snd (hq.pullbackSelfHomeomorph.apply_symm_apply w)
  rwa [snd_pullbackSelfHomeomorph, fst_pullbackSelfHomeomorph_symm] at hw
/-- `hq.pullbackSelfHomeomorph` maps `(z, 1)` to the diagonal point `toPullbackDiag g z`. -/
@[simp, grind =] theorem pullbackSelfHomeomorph_one (z : Z) :
    hq.pullbackSelfHomeomorph (z, 1) = toPullbackDiag g z := Pullback.ext rfl (one_smul G z)
/-- `hq.pullbackSelfHomeomorph.symm` maps the diagonal point `toPullbackDiag g z` to `(z, 1)`. -/
@[simp, grind =] theorem pullbackSelfHomeomorph_symm_toPullbackDiag (z : Z) :
    hq.pullbackSelfHomeomorph.symm (toPullbackDiag g z) = (z, 1) :=
  hq.pullbackSelfHomeomorph.injective <| by
    rw [Homeomorph.apply_symm_apply, pullbackSelfHomeomorph_one]

end DiscreteGroup

/-- Every quotient covering map `g : Z → Y` becomes globally trivial upon self-pullback, without
requiring `[TopologicalSpace G]` from the caller and across arbitrary universes on `Z`, `Y`, `G`. -/
theorem isGloballyTrivial_pullbackSelf (hq : IsQuotientCoveringMap g G) :
    IsGloballyTrivial (Pullback.fst : g.PullbackSelf → Z) := by
  let _ : TopologicalSpace G := ⊥; have _ : DiscreteTopology G := ⟨rfl⟩
  rcases isEmpty_or_nonempty Z with hZ | ⟨⟨z₀⟩⟩
  · have : IsEmpty g.PullbackSelf := ⟨fun w ↦ isEmptyElim w.fst⟩
    have : IsEmpty (Z × PEmpty.{u + 1}) := ⟨fun p ↦ isEmptyElim p.1⟩
    exact isGloballyTrivial_iff.mpr ⟨PEmpty.{u + 1}, ⊥, ⟨rfl⟩, Homeomorph.empty,
      funext fun w ↦ isEmptyElim w.fst⟩
  · have hcov : IsCoveringMap g := hq.isCoveringMap
    let eG : G ≃ₜ g ⁻¹' {g z₀} :=
      have := (hcov (g z₀)).discreteTopology_fiber
      (hq.fiberEquivGroup (⟨z₀, rfl⟩ : g ⁻¹' {g z₀})).symm.toHomeomorphOfDiscrete
    exact isGloballyTrivial_iff.mpr ⟨g ⁻¹' {g z₀}, inferInstance,
      (hcov (g z₀)).discreteTopology_fiber,
      hq.pullbackSelfHomeomorph.symm.trans ((Homeomorph.refl Z).prodCongr eG),
      funext hq.fst_pullbackSelfHomeomorph_symm⟩

end Comparison

end IsQuotientCoveringMap

/-- Every double cover `g : Z → Y` becomes globally trivial upon self-pullback, with zero
connectedness or separation hypotheses on `Z` or `Y`. -/
theorem IsDoubleCover.isGloballyTrivial_pullbackSelf {Z Y : Type*}
    [TopologicalSpace Z] [TopologicalSpace Y] {g : Z → Y} (hg : IsDoubleCover g) :
    IsGloballyTrivial (Pullback.fst : g.PullbackSelf → Z) :=
  hg.isQuotientCoveringMap_zpowers_sheetSwap.isGloballyTrivial_pullbackSelf

end DiagonalAndSelfPullback

/-! ### Concrete circle fiber-product witnesses -/

section CircleWitnesses

namespace AddCircle

/-- Joint fiber-product finite cover of `z ↦ 2 • z` and `z ↦ 3 • z` on `AddCircle (1 : ℝ)`. -/
theorem isFiniteCover_pullback_base_two_three :
    TauCeti.IsFiniteCover (Pullback.base :
      Function.Pullback (fun z : AddCircle (1 : ℝ) ↦ (2 : ℕ) • z)
        (fun z : AddCircle (1 : ℝ) ↦ (3 : ℕ) • z) → AddCircle (1 : ℝ)) :=
  (AddCircle.isFiniteCover_nsmul 2).pullback_base (AddCircle.isFiniteCover_nsmul 3)

/-- The joint fiber-product cover of `z ↦ 2 • z` and `z ↦ 3 • z` on `AddCircle (1 : ℝ)` has
constant covering degree `6 = 2 * 3`. -/
theorem degree_pullback_base_two_three (y : AddCircle (1 : ℝ)) :
    isFiniteCover_pullback_base_two_three.isCoveringMap.degree y = 6 := by
  change ((AddCircle.isFiniteCover_nsmul 2).isCoveringMap.pullback_base
    (AddCircle.isFiniteCover_nsmul 3).isCoveringMap).degree y = 6
  rw [(AddCircle.isFiniteCover_nsmul 2).isCoveringMap.degree_pullback_base
      (AddCircle.isFiniteCover_nsmul 3).isCoveringMap,
    AddCircle.degree_nsmul, AddCircle.degree_nsmul]

/-- Pulling `z ↦ 2 • z` on `AddCircle (1 : ℝ)` back along itself yields a double cover. -/
theorem isDoubleCover_pullbackSelf_two_nsmul :
    IsDoubleCover (Pullback.fst :
      (fun z : AddCircle (1 : ℝ) ↦ (2 : ℕ) • z).PullbackSelf → AddCircle (1 : ℝ)) :=
  AddCircle.isDoubleCover_two_nsmul.pullback_fst
    AddCircle.isDoubleCover_two_nsmul.isCoveringMap.continuous

/-- The self-pullback of `z ↦ 2 • z` on `AddCircle (1 : ℝ)` is globally trivial. -/
theorem isGloballyTrivial_pullbackSelf_two_nsmul :
    IsGloballyTrivial (Pullback.fst :
      (fun z : AddCircle (1 : ℝ) ↦ (2 : ℕ) • z).PullbackSelf → AddCircle (1 : ℝ)) :=
  AddCircle.isDoubleCover_two_nsmul.isGloballyTrivial_pullbackSelf

/-- Pulling `z ↦ 2 • z` back along `@id (AddCircle (1 : ℝ))` yields a double cover. -/
theorem isDoubleCover_pullback_id_two_nsmul :
    IsDoubleCover (Pullback.fst :
      (@id (AddCircle (1 : ℝ))).Pullback (fun z : AddCircle (1 : ℝ) ↦ (2 : ℕ) • z) →
        AddCircle (1 : ℝ)) :=
  AddCircle.isDoubleCover_two_nsmul.pullback_fst continuous_id

/-- Pulling `z ↦ 2 • z` back along `@id (AddCircle (1 : ℝ))` yields a finite cover. -/
theorem isFiniteCover_pullback_id_two_nsmul :
    TauCeti.IsFiniteCover (Pullback.fst :
      (@id (AddCircle (1 : ℝ))).Pullback (fun z : AddCircle (1 : ℝ) ↦ (2 : ℕ) • z) →
        AddCircle (1 : ℝ)) :=
  isDoubleCover_pullback_id_two_nsmul.isFiniteCover

/-- Pulling `z ↦ 2 • z` back along `@id (AddCircle (1 : ℝ))` is not globally trivial. -/
theorem not_isGloballyTrivial_pullback_id_two_nsmul :
    ¬ IsGloballyTrivial (Pullback.fst :
      (@id (AddCircle (1 : ℝ))).Pullback (fun z : AddCircle (1 : ℝ) ↦ (2 : ℕ) • z) →
        AddCircle (1 : ℝ)) := fun htriv ↦
  not_isGloballyTrivial_nsmul_two_addCircle <| htriv.comp_homeomorph
    (Pullback.idLeftHomeomorph (fun z : AddCircle (1 : ℝ) ↦ (2 : ℕ) • z)
      AddCircle.isDoubleCover_two_nsmul.isCoveringMap.continuous).symm

end AddCircle

/-- Combined non-vacuity and non-tautology witness on `[Nontrivial]` carriers exhibiting degree-`6`
joint fiber products, globally trivial self-pullbacks of non-globally-trivial double covers, and
non-globally-trivial identity pullbacks. -/
theorem exists_nontrivial_pullback_covering_witnesses :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X) (f g : X → X)
      (hf : IsDoubleCover f) (hg : TauCeti.IsFiniteCover g),
      ¬ IsGloballyTrivial f ∧ Nontrivial (f.Pullback g) ∧ Nontrivial f.PullbackSelf ∧
        (∀ x : X, (hf.isFiniteCover.pullback_base hg).isCoveringMap.degree x = 6) ∧
        IsGloballyTrivial (Pullback.fst : f.PullbackSelf → X) ∧
        IsDoubleCover (Pullback.fst : (@id X).Pullback f → X) ∧
        ¬ IsGloballyTrivial (Pullback.fst : (@id X).Pullback f → X) :=
  ⟨AddCircle (1 : ℝ), inferInstance, inferInstance, fun z ↦ (2 : ℕ) • z, fun z ↦ (3 : ℕ) • z,
    AddCircle.isDoubleCover_two_nsmul, AddCircle.isFiniteCover_nsmul 3,
    not_isGloballyTrivial_nsmul_two_addCircle,
    AddCircle.isFiniteCover_pullback_base_two_three.surjective.nontrivial,
    AddCircle.isDoubleCover_pullbackSelf_two_nsmul.surjective.nontrivial,
    AddCircle.degree_pullback_base_two_three,
    AddCircle.isGloballyTrivial_pullbackSelf_two_nsmul,
    AddCircle.isDoubleCover_pullback_id_two_nsmul,
    AddCircle.not_isGloballyTrivial_pullback_id_two_nsmul⟩

end CircleWitnesses

end
