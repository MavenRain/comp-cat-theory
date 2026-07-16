/-
  CompCatTheory.Primitive.KanExtension

  THE FIRST PRIMITIVE: Left and Right Kan Extensions.

  Every constructive computation in category theory (limits, colimits,
  adjunctions, exponentials, free algebras, ends, coends, monad algebras,
  factorizations, subobject classifiers) is a Kan extension.

  This file defines:
  - `Ran`: right Kan extension with its universal property
  - `Lan`: left Kan extension with its universal property
  - Uniqueness of the mediating morphism (witnesses that these are
    genuinely universal, not just existential)

  The Collapse/ directory will import exclusively from here (and
  Foundation/) to derive every classical categorical construction.
-/

import CompCatTheory.Foundation.Category

universe u₁ v₁ u₂ v₂ u₃ v₃

namespace CompCatTheory

open Category _root_.CompCatTheory.Functor NatTrans

/-!
## Right Kan Extension

Given functors K : J ⥤ C and F : J ⥤ D, the right Kan extension
of F along K is a functor Ran_K F : C ⥤ D equipped with a natural
transformation ε : (Ran_K F) ∘ K ⟹ F (the counit) satisfying the
universal property:

For any G : C ⥤ D with α : G ∘ K ⟹ F, there exists a unique
β : G ⟹ Ran_K F such that (whiskerRight β K) ≫ ε = α.

```
       K
  J ------→ C
  |        ↗ |
  |   ε  /   |
F |    ↙/    | Ran_K F
  |   / β    |
  ↓ /   ⇑    ↓
  D ←------- D
       G
```
-/

/-- The data of a right Kan extension: a functor plus a universal counit. -/
structure RightKanExtension
    {J : Type u₁} {C : Type u₂} {D : Type u₃}
    [Category.{u₁, v₁} J] [Category.{u₂, v₂} C] [Category.{u₃, v₃} D]
    (K : J ⥤ C) (F : J ⥤ D) where
  /-- The extended functor Ran_K F : C ⥤ D. -/
  functor : C ⥤ D
  /-- The counit ε : (Ran_K F) ∘ K ⟹ F. -/
  counit : (K ⋙ functor) ⟹ F
  /-- Existence: any cone factors through the Ran. -/
  lift : {G : C ⥤ D} → (α : (K ⋙ G) ⟹ F) → (G ⟹ functor)
  /-- The factorization condition: whiskerRight (lift α) K ≫ ε = α. -/
  fac : {G : C ⥤ D} → (α : (K ⋙ G) ⟹ F)
    → (X : J) → (whiskerRight (lift α) K).app X ≫ counit.app X = α.app X
  /-- Uniqueness: any other factorization equals lift. -/
  uniq : {G : C ⥤ D} → (α : (K ⋙ G) ⟹ F) → (β : G ⟹ functor)
    → ((X : J) → (whiskerRight β K).app X ≫ counit.app X = α.app X)
    → (Y : C) → β.app Y = (lift α).app Y

/-!
## Left Kan Extension

Dual to the right Kan extension.  Given K : J ⥤ C and F : J ⥤ D,
the left Kan extension of F along K is a functor Lan_K F : C ⥤ D
equipped with a natural transformation η : F ⟹ (Lan_K F) ∘ K
(the unit) satisfying the dual universal property.

```
       K
  J ------→ C
  |        ↗ |
  |   η  /   |
F |    ↗/    | Lan_K F
  |   / β    |
  ↓ /   ⇓    ↓
  D ←------- D
       G
```
-/

/-- The data of a left Kan extension: a functor plus a universal unit. -/
structure LeftKanExtension
    {J : Type u₁} {C : Type u₂} {D : Type u₃}
    [Category.{u₁, v₁} J] [Category.{u₂, v₂} C] [Category.{u₃, v₃} D]
    (K : J ⥤ C) (F : J ⥤ D) where
  /-- The extended functor Lan_K F : C ⥤ D. -/
  functor : C ⥤ D
  /-- The unit η : F ⟹ (Lan_K F) ∘ K. -/
  unit : F ⟹ (K ⋙ functor)
  /-- Existence: any cocone factors through the Lan. -/
  desc : {G : C ⥤ D} → (α : F ⟹ (K ⋙ G)) → (functor ⟹ G)
  /-- The factorization condition: η ≫ whiskerRight (desc α) K = α. -/
  fac : {G : C ⥤ D} → (α : F ⟹ (K ⋙ G))
    → (X : J) → unit.app X ≫ (whiskerRight (desc α) K).app X = α.app X
  /-- Uniqueness: any other factorization equals desc. -/
  uniq : {G : C ⥤ D} → (α : F ⟹ (K ⋙ G)) → (β : functor ⟹ G)
    → ((X : J) → unit.app X ≫ (whiskerRight β K).app X = α.app X)
    → (Y : C) → β.app Y = (desc α).app Y

namespace RightKanExtension

variable {J : Type u₁} {C : Type u₂} {D : Type u₃}
  [Category.{u₁, v₁} J] [Category.{u₂, v₂} C] [Category.{u₃, v₃} D]
  {K : J ⥤ C} {F : J ⥤ D}

/-- The mediating morphism from a right Kan extension is unique. -/
theorem lift_unique (R : RightKanExtension K F)
    {G : C ⥤ D} (α : (K ⋙ G) ⟹ F)
    (β₁ β₂ : G ⟹ R.functor)
    (h₁ : ∀ X, (whiskerRight β₁ K).app X ≫ R.counit.app X = α.app X)
    (h₂ : ∀ X, (whiskerRight β₂ K).app X ≫ R.counit.app X = α.app X)
    : ∀ Y, β₁.app Y = β₂.app Y :=
  fun Y => by rw [R.uniq α β₁ h₁ Y, R.uniq α β₂ h₂ Y]

end RightKanExtension

namespace LeftKanExtension

variable {J : Type u₁} {C : Type u₂} {D : Type u₃}
  [Category.{u₁, v₁} J] [Category.{u₂, v₂} C] [Category.{u₃, v₃} D]
  {K : J ⥤ C} {F : J ⥤ D}

/-- The mediating morphism from a left Kan extension is unique. -/
theorem desc_unique (L : LeftKanExtension K F)
    {G : C ⥤ D} (α : F ⟹ (K ⋙ G))
    (β₁ β₂ : L.functor ⟹ G)
    (h₁ : ∀ X, L.unit.app X ≫ (whiskerRight β₁ K).app X = α.app X)
    (h₂ : ∀ X, L.unit.app X ≫ (whiskerRight β₂ K).app X = α.app X)
    : ∀ Y, β₁.app Y = β₂.app Y :=
  fun Y => by rw [L.uniq α β₁ h₁ Y, L.uniq α β₂ h₂ Y]

end LeftKanExtension

end CompCatTheory
