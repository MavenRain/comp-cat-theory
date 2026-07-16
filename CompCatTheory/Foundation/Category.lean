/-
  CompCatTheory.Foundation.Category

  Minimal categorical scaffolding: Category, Functor, NatTrans.
  Self-contained (no Mathlib dependency) and oriented toward computation
  rather than existence proofs.

  Universe strategy: two-universe approach.
    - `u` for objects
    - `v` for morphisms
  This keeps FinSet (where |Hom| can exceed |Ob|) and large categories
  both representable without universe hacks.
-/

universe u v u₁ v₁ u₂ v₂ u₃ v₃

namespace CompCatTheory

/-- A category with objects in universe `u` and morphisms in universe `v`. -/
class Category (Obj : Type u) where
  Hom : Obj → Obj → Type v
  id  : (X : Obj) → Hom X X
  comp : {X Y Z : Obj} → Hom X Y → Hom Y Z → Hom X Z
  comp_id : {X Y : Obj} → (f : Hom X Y) → comp f (id Y) = f
  id_comp : {X Y : Obj} → (f : Hom X Y) → comp (id X) f = f
  assoc   : {W X Y Z : Obj}
    → (f : Hom W X) → (g : Hom X Y) → (h : Hom Y Z)
    → comp (comp f g) h = comp f (comp g h)

namespace Category

scoped infixr:80 " ≫ " => Category.comp
scoped notation "𝟙" => Category.id

end Category

open Category

/-- A functor between categories. -/
structure Functor (C : Type u₁) (D : Type u₂)
    [Category.{u₁, v₁} C] [Category.{u₂, v₂} D] where
  obj : C → D
  map : {X Y : C} → Hom X Y → Hom (obj X) (obj Y)
  map_id  : (X : C) → map (𝟙 X) = 𝟙 (obj X)
  map_comp : {X Y Z : C} → (f : Hom X Y) → (g : Hom Y Z)
    → map (f ≫ g) = map f ≫ map g

scoped infixr:26 " ⥤ " => Functor

namespace Functor

/-- The identity functor on a category. -/
def idFunctor (C : Type u) [Category.{u, v} C] : C ⥤ C where
  obj := fun X => X
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Composition of functors. -/
def comp {C : Type u₁} {D : Type u₂} {E : Type u₃}
    [Category.{u₁, v₁} C] [Category.{u₂, v₂} D] [Category.{u₃, v₃} E]
    (F : C ⥤ D) (G : D ⥤ E) : C ⥤ E where
  obj := fun X => G.obj (F.obj X)
  map := fun f => G.map (F.map f)
  map_id := fun X => by simp [F.map_id, G.map_id]
  map_comp := fun f g => by simp [F.map_comp, G.map_comp]

scoped infixr:80 " ⋙ " => Functor.comp

end Functor

/-- A natural transformation between parallel functors. -/
structure NatTrans {C : Type u₁} {D : Type u₂}
    [Category.{u₁, v₁} C] [Category.{u₂, v₂} D]
    (F G : C ⥤ D) where
  app : (X : C) → Hom (F.obj X) (G.obj X)
  naturality : {X Y : C} → (f : Hom X Y)
    → F.map f ≫ app Y = app X ≫ G.map f

scoped infixr:26 " ⟹ " => NatTrans

namespace NatTrans

/-- The identity natural transformation. -/
def idNat {C : Type u₁} {D : Type u₂}
    [Category.{u₁, v₁} C] [Category.{u₂, v₂} D]
    (F : C ⥤ D) : F ⟹ F where
  app := fun X => 𝟙 (F.obj X)
  naturality := fun f => by simp [comp_id, id_comp]

/-- Vertical composition of natural transformations. -/
def vcomp {C : Type u₁} {D : Type u₂}
    [Category.{u₁, v₁} C] [Category.{u₂, v₂} D]
    {F G H : C ⥤ D} (α : F ⟹ G) (β : G ⟹ H) : F ⟹ H where
  app := fun X => α.app X ≫ β.app X
  naturality := fun {X Y} f => by
    calc F.map f ≫ (α.app Y ≫ β.app Y)
        = (F.map f ≫ α.app Y) ≫ β.app Y := by rw [← assoc]
      _ = (α.app X ≫ G.map f) ≫ β.app Y := by rw [α.naturality]
      _ = α.app X ≫ (G.map f ≫ β.app Y) := by rw [assoc]
      _ = α.app X ≫ (β.app X ≫ H.map f) := by rw [β.naturality]
      _ = (α.app X ≫ β.app X) ≫ H.map f := by rw [← assoc]

open _root_.CompCatTheory.Functor in
/-- Whiskering a natural transformation on the right by a functor.
    Given α : F ⟹ G and K : E ⥤ C, produce (F ∘ K) ⟹ (G ∘ K). -/
def whiskerRight {C : Type u₁} {D : Type u₂} {E : Type u₃}
    [Category.{u₁, v₁} C] [Category.{u₂, v₂} D] [Category.{u₃, v₃} E]
    {F G : C ⥤ D} (α : F ⟹ G) (K : E ⥤ C) : (K ⋙ F) ⟹ (K ⋙ G) where
  app := fun X => α.app (K.obj X)
  naturality := fun f => α.naturality (K.map f)

open _root_.CompCatTheory.Functor in
/-- Whiskering a natural transformation on the left by a functor.
    Given α : F ⟹ G and H : D ⥤ E, produce (H ∘ F) ⟹ (H ∘ G). -/
def whiskerLeft {C : Type u₁} {D : Type u₂} {E : Type u₃}
    [Category.{u₁, v₁} C] [Category.{u₂, v₂} D] [Category.{u₃, v₃} E]
    (H : D ⥤ E) {F G : C ⥤ D} (α : F ⟹ G) : (F ⋙ H) ⟹ (G ⋙ H) where
  app := fun X => H.map (α.app X)
  naturality := fun {X Y} f => by
    show H.map (F.map f) ≫ H.map (α.app Y) = H.map (α.app X) ≫ H.map (G.map f)
    rw [← H.map_comp, ← H.map_comp, α.naturality]

end NatTrans

end CompCatTheory
