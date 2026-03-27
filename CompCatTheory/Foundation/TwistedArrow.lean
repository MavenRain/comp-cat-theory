/-
  CompCatTheory.Foundation.TwistedArrow

  The twisted arrow category Tw(C) of a category C.

  Objects: morphisms f : X → Y in C
  Morphisms from (f : X → Y) to (g : X' → Y'):
    pairs (α : X' → X, β : Y → Y') such that α ≫ f ≫ β = g

  The projection functor Tw(C) → C^op × C sends (f : X → Y) to (X, Y).

  Used by Collapse/End.lean: an end ∫_c F(c,c) is the limit of the
  composite Tw(C) → C^op × C → D, collapsing through Limit to
  a right Kan extension.
-/

import CompCatTheory.Foundation.Category
import CompCatTheory.Foundation.Opposite
import CompCatTheory.Foundation.Product

universe u v

namespace CompCatTheory

open Category

/-- An object of the twisted arrow category: a morphism in C. -/
structure TwObj (C : Type u) [Category.{u, v} C] where
  src : C
  tgt : C
  arr : Hom src tgt

/-- A morphism in the twisted arrow category from (f : X → Y) to (g : X' → Y'):
    a pair (α : X' → X, β : Y → Y') making the square commute. -/
structure TwHom {C : Type u} [Category.{u, v} C] (a b : TwObj C) where
  left  : Hom b.src a.src   -- contravariant in source
  right : Hom a.tgt b.tgt   -- covariant in target
  comm  : left ≫ a.arr ≫ right = b.arr

/-- Extensionality for TwHom. -/
theorem TwHom.ext' {C : Type u} [Category.{u, v} C] {a b : TwObj C}
    {f g : TwHom a b} (hl : f.left = g.left) (hr : f.right = g.right)
    : f = g := by
  cases f; cases g; congr

/-- The twisted arrow category Tw(C). -/
instance instCategoryTw {C : Type u} [Category.{u, v} C]
    : Category (TwObj C) where
  Hom := TwHom
  id := fun a => {
    left  := 𝟙 a.src
    right := 𝟙 a.tgt
    comm  := by rw [id_comp, comp_id]
  }
  comp := fun {a _ _} (f : TwHom _ _) (g : TwHom _ _) => {
    left  := g.left ≫ f.left
    right := f.right ≫ g.right
    comm  := by
      rw [assoc, ← assoc a.arr f.right g.right,
          ← assoc f.left, f.comm, g.comm]
  }
  comp_id := fun (f : TwHom _ _) => TwHom.ext' (id_comp f.left) (comp_id f.right)
  id_comp := fun (f : TwHom _ _) => TwHom.ext' (comp_id f.left) (id_comp f.right)
  assoc := fun (f : TwHom _ _) (g : TwHom _ _) (h : TwHom _ _) =>
    TwHom.ext' (assoc h.left g.left f.left).symm (assoc f.right g.right h.right)

/-- The projection functor Tw(C) → C^op × C sending (f : X → Y) to (X, Y). -/
def twProj (C : Type u) [Category.{u, v} C] : TwObj C ⥤ (Op C × C) where
  obj := fun a => (Op.mk a.src, a.tgt)
  map := fun (f : TwHom _ _) => (f.left, f.right)
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

end CompCatTheory
