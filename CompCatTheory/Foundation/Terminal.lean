/-
  CompCatTheory.Foundation.Terminal

  The terminal category 𝟭 and the functors it induces.
  Used by Collapse/Limit.lean (limits as Ran along !) and
  Collapse/Colimit.lean (colimits as Lan along !).
-/

import CompCatTheory.Foundation.Category

universe u v

namespace CompCatTheory

open Category

/-- The terminal category: one object, one morphism. -/
inductive TermCat : Type where
  | star : TermCat

instance : Category TermCat where
  Hom := fun _ _ => Unit
  id  := fun _ => ()
  comp := fun _ _ => ()
  comp_id := fun _ => rfl
  id_comp := fun _ => rfl
  assoc := fun _ _ _ => rfl

/-- All morphisms in TermCat are equal. -/
theorem TermCat.hom_unique {X Y : TermCat} (f g : Hom X Y) : f = g := by
  cases f; cases g; rfl

/-- The unique functor from any category to the terminal category. -/
def terminalFunctor (J : Type u) [Category.{u, v} J] : J ⥤ TermCat where
  obj := fun _ => .star
  map := fun _ => ()
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- A functor from the terminal category to C, selecting a single object. -/
def fromTerminal {C : Type u} [Category.{u, v} C] (X : C) : TermCat ⥤ C where
  obj := fun _ => X
  map := fun _ => 𝟙 X
  map_id := fun _ => rfl
  map_comp := fun _ _ => (comp_id (𝟙 X)).symm

/-- Any functor from TermCat maps every morphism to an identity. -/
theorem map_from_termcat {C : Type u} [Category.{u, v} C]
    (G : TermCat ⥤ C) {X Y : TermCat} (f : Hom X Y)
    : G.map f = G.map (𝟙 X) := by
  cases X; cases Y; rfl

/-- Specialization: any functor from TermCat maps star's morphisms to id. -/
theorem map_from_termcat_eq_id {C : Type u} [Category.{u, v} C]
    (G : TermCat ⥤ C) {X Y : TermCat} (f : Hom X Y)
    : G.map f = 𝟙 (G.obj X) := by
  rw [map_from_termcat G f, G.map_id]

end CompCatTheory
