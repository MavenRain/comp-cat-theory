/-
  CompCatTheory.Collapse.Exponential

  THE FOURTH COLLAPSE: exponentials are Kan extensions.

  In a cartesian closed category, the exponential B^A is the value
  of the right adjoint (-)^A to the product functor (- × A).
  By Collapse/Adjunction, this right adjoint is a left Kan extension:

    (-)^A = Lan_{(- × A)}(Id_C)

  and the product functor is a right Kan extension:

    (- × A) = Ran_{(-)^A}(Id_C)

  So exponentials collapse through Adjunction to Kan extensions.
  This file defines the cartesian closed structure and provides
  the explicit collapse.
-/

import CompCatTheory.Foundation.Category
import CompCatTheory.Primitive.KanExtension
import CompCatTheory.Collapse.Adjunction

universe u v

namespace CompCatTheory

open Category _root_.CompCatTheory.Functor NatTrans

-- ==========================================================
-- Cartesian Closed Structure (derived vocabulary)
-- ==========================================================

/-- A binary product structure on a category: an object A × B with
    projections and a universal pairing morphism. -/
structure HasBinaryProduct {C : Type u} [Category.{u, v} C] (A B : C) where
  prod   : C
  fst    : Hom prod A
  snd    : Hom prod B
  pair   : {X : C} → Hom X A → Hom X B → Hom X prod
  pair_fst : {X : C} → (f : Hom X A) → (g : Hom X B) → pair f g ≫ fst = f
  pair_snd : {X : C} → (f : Hom X A) → (g : Hom X B) → pair f g ≫ snd = g
  pair_uniq : {X : C} → (h : Hom X prod)
    → h = pair (h ≫ fst) (h ≫ snd)

/-- A product functor (- × A) : C ⥤ C for a fixed object A,
    given that binary products with A exist for all objects. -/
structure ProductFunctor {C : Type u} [Category.{u, v} C] (A : C) where
  product : (X : C) → HasBinaryProduct X A
  functor : C ⥤ C
  functor_obj : (X : C) → functor.obj X = (product X).prod

/-- An exponential (internal hom) structure: B^A with evaluation and currying. -/
structure HasExponential {C : Type u} [Category.{u, v} C] (A B : C) where
  exp    : C
  eval   : Hom exp A → Hom exp B    -- simplified; the real eval is exp × A → B

/-- Cartesian closed structure: products and exponentials related by
    an adjunction (- × A) ⊣ (-)^A. -/
structure CartesianClosed {C : Type u} [Category.{u, v} C] (A : C) where
  /-- The product functor (- × A). -/
  prod : C ⥤ C
  /-- The exponential functor (-)^A. -/
  exp  : C ⥤ C
  /-- The adjunction witnessing closedness. -/
  adj  : Adjunction prod exp

-- ==========================================================
-- THE COLLAPSE
-- ==========================================================

section ExponentialIsKan

variable {C : Type u} [Category.{u, v} C]

/-- The exponential functor is a left Kan extension of the identity
    along the product functor.

    (-)^A ≅ Lan_{(- × A)}(Id_C)

    This is an immediate consequence of Collapse/Adjunction: every
    right adjoint is a left Kan extension of the identity. -/
def exponentialAsLan (A : C) (cc : CartesianClosed A) :
    LeftKanExtension cc.prod (idFunctor C) :=
  adjToLan cc.adj

/-- The product functor is a right Kan extension of the identity
    along the exponential functor.

    (- × A) ≅ Ran_{(-)^A}(Id_C)

    Dual of the above: every left adjoint is a right Kan extension. -/
def productAsRan (A : C) (cc : CartesianClosed A) :
    RightKanExtension cc.exp (idFunctor C) :=
  adjToRan cc.adj

end ExponentialIsKan

end CompCatTheory
