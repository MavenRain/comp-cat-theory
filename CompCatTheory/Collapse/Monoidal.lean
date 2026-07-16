/-
  CompCatTheory.Collapse.Monoidal

  MONOIDAL CATEGORIES.

  A monoidal category equips a category C with a tensor bifunctor
  ⊗ : C × C ⥤ C, a unit object 𝟙_⊗, and natural isomorphisms
  (associator α, left unitor λ, right unitor ρ) satisfying pentagon
  and triangle coherence (Mac Lane VII.1).

  Deferred (Day convolution collapse):

  For a small monoidal category C, the presheaf category [C^op, Set]
  inherits a monoidal structure via Day convolution:
    (F ⊗_Day G)(c) = ∫^(a, b) F(a) × G(b) × Hom(c, a ⊗_C b)
  The Day convolution is itself a coend, so it collapses through
  Collapse/Coend.lean (or directly through End.lean's ColimitCocone
  form) to a Left Kan Extension.

  The full collapse theorem `MonoidalCategory C ↔ DayConvolution C`
  is left for a follow-on: it requires Set-valued coend infrastructure
  and the free monoidal category construction.  The typeclass defined
  here provides the working interface that downstream code consumes
  (OpenGamesCat for symmetric monoidal products of bidder open games).

  Convention: the tensor is taken as a bifunctor `(C × C) ⥤ C`, so
  bifunctoriality is automatic via `Functor.map_id` and `Functor.map_comp`.
-/

import CompCatTheory.Foundation.Category
import CompCatTheory.Foundation.Product

universe u v

namespace CompCatTheory

open Category _root_.CompCatTheory.Functor

/-- A monoidal category: a category equipped with a tensor bifunctor,
    a unit object, and associator and unitor isomorphisms satisfying
    pentagon and triangle coherence. -/
class MonoidalCategory (C : Type u) [Category.{u, v} C] where
  /-- Tensor product as a bifunctor `C × C ⥤ C`. -/
  tensor : (C × C) ⥤ C

  /-- Unit object for the tensor. -/
  tensorUnit : C

  /-- Associator (forward): `(X ⊗ Y) ⊗ Z → X ⊗ (Y ⊗ Z)`. -/
  associator (X Y Z : C) :
    Hom (tensor.obj (tensor.obj (X, Y), Z)) (tensor.obj (X, tensor.obj (Y, Z)))

  /-- Associator (inverse). -/
  associatorInv (X Y Z : C) :
    Hom (tensor.obj (X, tensor.obj (Y, Z))) (tensor.obj (tensor.obj (X, Y), Z))

  associator_hom_inv (X Y Z : C) :
    associator X Y Z ≫ associatorInv X Y Z
      = 𝟙 (tensor.obj (tensor.obj (X, Y), Z))

  associator_inv_hom (X Y Z : C) :
    associatorInv X Y Z ≫ associator X Y Z
      = 𝟙 (tensor.obj (X, tensor.obj (Y, Z)))

  /-- Naturality of the associator with respect to morphisms in all
      three slots. -/
  associator_naturality
    {X X' Y Y' Z Z' : C} (f : Hom X X') (g : Hom Y Y') (h : Hom Z Z') :
    tensor.map (X := (tensor.obj (X, Y), Z)) (Y := (tensor.obj (X', Y'), Z'))
        (tensor.map (X := (X, Y)) (Y := (X', Y')) (f, g), h)
      ≫ associator X' Y' Z'
    = associator X Y Z
      ≫ tensor.map (X := (X, tensor.obj (Y, Z))) (Y := (X', tensor.obj (Y', Z')))
          (f, tensor.map (X := (Y, Z)) (Y := (Y', Z')) (g, h))

  /-- Left unitor (forward): `𝟙_⊗ ⊗ X → X`. -/
  leftUnitor (X : C) : Hom (tensor.obj (tensorUnit, X)) X

  /-- Left unitor (inverse). -/
  leftUnitorInv (X : C) : Hom X (tensor.obj (tensorUnit, X))

  leftUnitor_hom_inv (X : C) :
    leftUnitor X ≫ leftUnitorInv X = 𝟙 (tensor.obj (tensorUnit, X))

  leftUnitor_inv_hom (X : C) :
    leftUnitorInv X ≫ leftUnitor X = 𝟙 X

  /-- Naturality of the left unitor. -/
  leftUnitor_naturality {X Y : C} (f : Hom X Y) :
    tensor.map (X := (tensorUnit, X)) (Y := (tensorUnit, Y))
        (𝟙 tensorUnit, f)
      ≫ leftUnitor Y
    = leftUnitor X ≫ f

  /-- Right unitor (forward): `X ⊗ 𝟙_⊗ → X`. -/
  rightUnitor (X : C) : Hom (tensor.obj (X, tensorUnit)) X

  /-- Right unitor (inverse). -/
  rightUnitorInv (X : C) : Hom X (tensor.obj (X, tensorUnit))

  rightUnitor_hom_inv (X : C) :
    rightUnitor X ≫ rightUnitorInv X = 𝟙 (tensor.obj (X, tensorUnit))

  rightUnitor_inv_hom (X : C) :
    rightUnitorInv X ≫ rightUnitor X = 𝟙 X

  /-- Naturality of the right unitor. -/
  rightUnitor_naturality {X Y : C} (f : Hom X Y) :
    tensor.map (X := (X, tensorUnit)) (Y := (Y, tensorUnit))
        (f, 𝟙 tensorUnit)
      ≫ rightUnitor Y
    = rightUnitor X ≫ f

  /-- Pentagon coherence: the two ways to reassociate
      `((W ⊗ X) ⊗ Y) ⊗ Z` into `W ⊗ (X ⊗ (Y ⊗ Z))` agree. -/
  pentagon (W X Y Z : C) :
    tensor.map (X := (tensor.obj (tensor.obj (W, X), Y), Z))
                (Y := (tensor.obj (W, tensor.obj (X, Y)), Z))
        (associator W X Y, 𝟙 Z)
      ≫ associator W (tensor.obj (X, Y)) Z
      ≫ tensor.map (X := (W, tensor.obj (tensor.obj (X, Y), Z)))
                    (Y := (W, tensor.obj (X, tensor.obj (Y, Z))))
          (𝟙 W, associator X Y Z)
    = associator (tensor.obj (W, X)) Y Z
      ≫ associator W X (tensor.obj (Y, Z))

  /-- Triangle coherence: associator + left unitor + right unitor agree
      on `(X ⊗ 𝟙_⊗) ⊗ Y` versus `X ⊗ (𝟙_⊗ ⊗ Y)`. -/
  triangle (X Y : C) :
    associator X tensorUnit Y
      ≫ tensor.map (X := (X, tensor.obj (tensorUnit, Y))) (Y := (X, Y))
          (𝟙 X, leftUnitor Y)
    = tensor.map (X := (tensor.obj (X, tensorUnit), Y)) (Y := (X, Y))
        (rightUnitor X, 𝟙 Y)

namespace MonoidalCategory

variable {C : Type u} [Category.{u, v} C] [MonoidalCategory C]

/-- Tensor product of objects: `X ⊗ Y := tensor.obj (X, Y)`. -/
@[reducible] def tensorObj (X Y : C) : C := tensor.obj (X, Y)

/-- Tensor product of morphisms: `f ⊗ g := tensor.map (f, g)`. -/
@[reducible] def tensorHom {X Y X' Y' : C}
    (f : Hom X X') (g : Hom Y Y') : Hom (tensorObj X Y) (tensorObj X' Y') :=
  tensor.map (X := (X, Y)) (Y := (X', Y')) (f, g)

scoped infixr:70 " ⊗ "  => tensorObj
scoped infixr:70 " ⊗ₕ " => tensorHom

end MonoidalCategory

end CompCatTheory
