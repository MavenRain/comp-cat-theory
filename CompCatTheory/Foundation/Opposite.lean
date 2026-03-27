/-
  CompCatTheory.Foundation.Opposite

  The opposite (dual) category C^op.
  Used by Collapse/End.lean (ends require C^op × C).
-/

import CompCatTheory.Foundation.Category

universe u v

namespace CompCatTheory

open Category

/-- The opposite of a type, used to distinguish C from C^op at the type level. -/
def Op (α : Type u) : Type u := α

/-- Wrap a value into the opposite type. -/
def Op.mk {α : Type u} (a : α) : Op α := a

/-- Unwrap from the opposite type. -/
def Op.get {α : Type u} (a : Op α) : α := a

@[simp] theorem Op.get_mk {α : Type u} (a : α) : Op.get (Op.mk a) = a := rfl
@[simp] theorem Op.mk_get {α : Type u} (a : Op α) : Op.mk (Op.get a) = a := rfl

/-- The opposite category: same objects, reversed morphisms. -/
instance instCategoryOp {C : Type u} [Category.{u, v} C] : Category (Op C) where
  Hom := fun X Y => @Hom C _ (Op.get Y) (Op.get X)
  id  := fun X => @Category.id C _ (Op.get X)
  comp := fun f g => @Category.comp C _ _ _ _ g f
  comp_id := fun f => @id_comp C _ _ _ f
  id_comp := fun f => @comp_id C _ _ _ f
  assoc := fun f g h => (@assoc C _ _ _ _ _ h g f).symm

/-- The opposite functor: reverses a functor C ⥤ D to C^op ⥤ D^op. -/
def Functor.op {C : Type u₁} {D : Type u₂}
    [Category.{u₁, v₁} C] [Category.{u₂, v₂} D]
    (F : C ⥤ D) : Op C ⥤ Op D where
  obj := fun X => Op.mk (F.obj (Op.get X))
  map := fun f => F.map f
  map_id := fun X => F.map_id (Op.get X)
  map_comp := fun f g => F.map_comp g f

end CompCatTheory
