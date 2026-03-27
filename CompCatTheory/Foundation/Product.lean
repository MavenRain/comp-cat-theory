/-
  CompCatTheory.Foundation.Product

  The product of two categories C × D.
  Used by Collapse/End.lean (ends use functors C^op × C → D).
-/

import CompCatTheory.Foundation.Category

universe u₁ v₁ u₂ v₂

namespace CompCatTheory

open Category

/-- The product category C × D: objects are pairs, morphisms are pairs. -/
instance instCategoryProd {C : Type u₁} {D : Type u₂}
    [Category.{u₁, v₁} C] [Category.{u₂, v₂} D]
    : Category (C × D) where
  Hom := fun X Y => @Hom C _ X.1 Y.1 × @Hom D _ X.2 Y.2
  id  := fun X => (@Category.id C _ X.1, @Category.id D _ X.2)
  comp := fun f g => (@Category.comp C _ _ _ _ f.1 g.1, @Category.comp D _ _ _ _ f.2 g.2)
  comp_id := fun f => Prod.ext (comp_id f.1) (comp_id f.2)
  id_comp := fun f => Prod.ext (id_comp f.1) (id_comp f.2)
  assoc := fun f g h => Prod.ext (assoc f.1 g.1 h.1) (assoc f.2 g.2 h.2)

/-- First projection functor π₁ : C × D ⥤ C. -/
def Functor.fst (C : Type u₁) (D : Type u₂)
    [Category.{u₁, v₁} C] [Category.{u₂, v₂} D]
    : (C × D) ⥤ C where
  obj := fun X => X.1
  map := fun f => f.1
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Second projection functor π₂ : C × D ⥤ D. -/
def Functor.snd (C : Type u₁) (D : Type u₂)
    [Category.{u₁, v₁} C] [Category.{u₂, v₂} D]
    : (C × D) ⥤ D where
  obj := fun X => X.2
  map := fun f => f.2
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

end CompCatTheory
