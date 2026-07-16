/-
  CompCatTheory.Collapse.SymmetricMonoidal

  SYMMETRIC MONOIDAL CATEGORIES.

  A symmetric monoidal category is a monoidal category equipped with
  a natural isomorphism (braiding) β : X ⊗ Y → Y ⊗ X satisfying
  symmetry (β_{X,Y} ≫ β_{Y,X} = 𝟙) and a hexagon coherence relating
  the braiding to the associator (Mac Lane VII.7).

  For symmetric monoidal categories, the second hexagon axiom follows
  from the first by the symmetry condition, so only one hexagon is
  required.  Braided categories without symmetry would need both.

  Deferred (Day convolution collapse):

  When C is small symmetric monoidal, Day convolution on the presheaf
  category [C^op, Set] is itself symmetric monoidal.  The induced
  braiding on F ⊗_Day G traces back to the braiding on C through the
  coend.  Full collapse: SymmetricMonoidalCategory C ↔ symmetric Day
  convolution on [C^op, Set], left for a follow-on as a refinement of
  the Monoidal collapse.

  Downstream consumers: OpenGamesCat needs symmetric monoidal structure
  for simultaneous play (Bayesian open games as morphisms of an SMC,
  where the tensor combines players who move independently).
-/

import CompCatTheory.Foundation.Category
import CompCatTheory.Foundation.Product
import CompCatTheory.Collapse.Monoidal

universe u v

namespace CompCatTheory

open Category _root_.CompCatTheory.Functor MonoidalCategory

/-- A symmetric monoidal category: a monoidal category equipped with a
    braiding natural isomorphism satisfying symmetry and the hexagon
    coherence with the associator. -/
class SymmetricMonoidalCategory (C : Type u)
    [Category.{u, v} C] [MonoidalCategory C] where
  /-- Braiding: `X ⊗ Y → Y ⊗ X`. -/
  braiding (X Y : C) : Hom (X ⊗ Y) (Y ⊗ X)

  /-- Symmetry: the braiding is self-inverse,
      `β_{X,Y} ≫ β_{Y,X} = 𝟙 (X ⊗ Y)`. -/
  braiding_symmetry (X Y : C) :
    braiding X Y ≫ braiding Y X = 𝟙 (X ⊗ Y)

  /-- Naturality: tensoring then braiding equals braiding then
      tensoring with arguments swapped. -/
  braiding_naturality
    {X X' Y Y' : C} (f : Hom X X') (g : Hom Y Y') :
    tensor.map (X := (X, Y)) (Y := (X', Y')) (f, g) ≫ braiding X' Y'
    = braiding X Y
      ≫ tensor.map (X := (Y, X)) (Y := (Y', X')) (g, f)

  /-- Hexagon coherence: the braiding distributes over the associator.
      Both sides go from `(X ⊗ Y) ⊗ Z` to `Y ⊗ (Z ⊗ X)`. -/
  hexagon (X Y Z : C) :
    associator X Y Z
      ≫ braiding X (tensor.obj (Y, Z))
      ≫ associator Y Z X
    = tensor.map (X := (tensor.obj (X, Y), Z)) (Y := (tensor.obj (Y, X), Z))
        (braiding X Y, 𝟙 Z)
      ≫ associator Y X Z
      ≫ tensor.map (X := (Y, tensor.obj (X, Z))) (Y := (Y, tensor.obj (Z, X)))
          (𝟙 Y, braiding X Z)

namespace SymmetricMonoidalCategory

variable {C : Type u}
  [Category.{u, v} C] [MonoidalCategory C] [SymmetricMonoidalCategory C]

scoped notation:max "β[" X ", " Y "]" => SymmetricMonoidalCategory.braiding X Y

end SymmetricMonoidalCategory

end CompCatTheory
