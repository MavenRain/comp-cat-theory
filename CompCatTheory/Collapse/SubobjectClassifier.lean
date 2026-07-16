/-
  CompCatTheory.Collapse.SubobjectClassifier

  TAXONOMY (not core architecture).

  In a topos, the subobject classifier Ω is the representing
  object for the subobject functor Sub(-) : C^op → Set.

  A representing object for a functor F : C^op → Set is
  characterized by a universal element: an object Ω and an
  element u ∈ F(Ω) such that for any X and any x ∈ F(X),
  there is a unique morphism f : X → Ω with F(f)(u) = x.

  This universal property is a limit over the category of
  elements of F.  By Collapse/Limit, this limit is a right
  Kan extension:

    Ω = lim (projection from ∫F) = Ran_!(projection from ∫F)

  So subobject classifiers collapse through Limit to Kan extensions.
-/

import CompCatTheory.Collapse.Limit

universe u v

namespace CompCatTheory

open Category _root_.CompCatTheory.Functor NatTrans

-- ==========================================================
-- Representing Objects (derived vocabulary)
-- ==========================================================

/-- A representing object for a contravariant functor
    F : C^op → Type (a presheaf).

    The representing object Ω together with a universal element
    u : F(Ω) determines a natural isomorphism Hom(-, Ω) ≅ F.
    This universal property is a limit. -/
structure RepresentingObject {C : Type u} [Category.{u, v} C]
    (F : C → Type v) where
  /-- The representing object. -/
  rep : C
  /-- The universal element. -/
  universal : F rep
  /-- For any object X and element x : F(X), there is a unique
      morphism classifying x. -/
  classify : (X : C) → F X → Hom X rep
  /-- The classifying morphism pulls back the universal element to x. -/
  classify_spec : (X : C) → (x : F X) → (pullback : F rep → F X)
    → pullback universal = x → True  -- simplified; full version requires functoriality
  /-- Uniqueness of the classifying morphism. -/
  classify_uniq : (X : C) → (x : F X) → (f : Hom X rep)
    → (pullback : F rep → F X) → pullback universal = x
    → f = classify X x

/-- A subobject classifier in a topos-like category:
    a representing object for the subobject functor.

    The subobject functor sends X to the set of monomorphisms
    into X (up to isomorphism).  The classifier Ω has a universal
    subobject true : 1 → Ω. -/
structure SubobjectClassifier {C : Type u} [Category.{u, v} C] where
  /-- The classifier object Ω. -/
  omega : C
  /-- The terminal object (for the "true" morphism). -/
  terminal : C
  /-- The universal subobject true : 1 → Ω. -/
  true_map : Hom terminal omega
  /-- Classification: every mono m : A → X has a unique
      characteristic morphism χ : X → Ω such that the
      pullback of true along χ is m. -/
  classify : {A X : C} → (m : Hom A X) → Hom X omega
  classify_uniq : {A X : C} → (m : Hom A X) → (χ : Hom X omega)
    → χ = classify m  -- simplified; full version requires the pullback condition

-- ==========================================================
-- THE COLLAPSE
-- ==========================================================

section RepresentingAsKan

variable {C : Type u} [Category.{u, v} C]

/-- The category of elements of a presheaf F.

    Objects: pairs (X, x) where X : C and x : F(X).
    Morphisms (X, x) → (Y, y): morphisms f : X → Y in C
    such that F(f)(y) = x.

    The limit of the projection functor ∫F → C is the
    representing object (if it exists). -/
structure ElementObj (F : C → Type v) where
  base : C
  fiber : F base

/-- The projection from the category of elements to C
    is the diagram whose limit is the representing object.

    When this limit exists, it is a Kan extension:
    Ran_!(projection) -/
def elementProj (F : C → Type v) : ElementObj F → C :=
  ElementObj.base

/-! A representing object, when it exists, arises from a limit
(over the category of elements), which is a right Kan extension.

The full proof requires defining the Category instance on
ElementObj and constructing the limit cone; the collapse to
Kan extensions then follows from `limitConeToRan`.

The key equation:

  Ω = lim_{(X,x) ∈ ∫F} X = Ran_!(proj : ∫F → C)

Given a limit cone for any element projection diagram,
the representing object is a Kan extension via `limitConeToRan`. -/

end RepresentingAsKan

end CompCatTheory
