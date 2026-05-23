/-
  CompCatTheory.Collapse.Coend

  THE COEND in wedge form.

  Wedge form: a coend ∫^c F(c, c) of F : C^op × C → D is an apex object
  equipped with a family of wedge legs η c : F(c, c) → apex satisfying
  dinaturality, universal among such families.

  The Tw-cocone form in Collapse/End.lean (`coendAsLan`) computes the same
  universal object via the colimit of F ∘ twProj over the twisted arrow
  category.  This file provides the wedge-form interface.

  Deferred (follow-on PRs):

  1.  `coconeToCowedge` — restriction of a Tw-cocone to its diagonal legs.
      Forward conversion at the data level.  Dinaturality follows from
      cocone naturality at the two TwHoms (𝟙_c, h) : ⟨c,c,𝟙_c⟩ → ⟨c,c',h⟩
      and (h, 𝟙_{c'}) : ⟨c',c',𝟙_{c'}⟩ → ⟨c,c',h⟩, with both sides reducing
      to F.map (h, h) ≫ cc.leg ⟨c, c', h⟩.  The proof requires forcing the
      definitional unfolding of typeclass composition `.fst` / `.snd` in
      Op C × C, which the current default tactic stack does not handle.

  2.  `colimitCoconeToCoend` — lifting cocone universality to wedge form.
      Depends on a robust `cowedgeToConeAtTw` extending wedge legs to the
      full Tw(C) diagram.  For coends specifically this extension is not
      a canonical recovery of data (unlike for ends), so it requires either
      a cofinality argument on Δ : C → Tw(C) or apex-isomorphism transport
      from a separately-assumed ColimitCocone.

  Downstream code wanting the Kan collapse should construct a ColimitCocone
  via End.lean and use `coendAsLan` directly; the wedge-form interface here
  is for stating and consuming coends in their user-friendly shape.
-/

import CompCatTheory.Foundation.Category
import CompCatTheory.Foundation.Opposite
import CompCatTheory.Foundation.Product
import CompCatTheory.Foundation.TwistedArrow
import CompCatTheory.Collapse.Colimit
import CompCatTheory.Collapse.End

universe u v u₂ v₂

namespace CompCatTheory

open Category Functor NatTrans

-- ==========================================================
-- Cowedges (wedge form: data + universal property)
-- ==========================================================

section CowedgeDefs

variable {C : Type u} {D : Type u₂}
  [Category.{u, v} C] [Category.{u₂, v₂} D]

/-- A cowedge for F : C^op × C → D with a specified apex.

    Dinaturality: for every h : c → c', the two paths F(c', c) → apex
    agree:
      F(c', c) --F(h, 𝟙 c)--→ F(c, c) --leg c-→ apex
      F(c', c) --F(𝟙 c', h)--→ F(c', c') --leg c'-→ apex   -/
structure Cowedge (F : (Op C × C) ⥤ D) where
  apex : D
  leg : (c : C) → Hom (F.obj (Op.mk c, c)) apex
  dinaturality : {c c' : C} → (h : Hom c c') →
    F.map (X := (Op.mk c', c)) (Y := (Op.mk c, c)) (h, 𝟙 c) ≫ leg c
      = F.map (X := (Op.mk c', c)) (Y := (Op.mk c', c')) (𝟙 (Op.mk c'), h) ≫ leg c'

/-- Witness that a cowedge is universal among cowedges. -/
structure IsCoend {F : (Op C × C) ⥤ D} (w : Cowedge F) where
  desc : (s : Cowedge F) → Hom w.apex s.apex
  fac : (s : Cowedge F) → (c : C) → w.leg c ≫ desc s = s.leg c
  uniq : (s : Cowedge F) → (m : Hom w.apex s.apex)
    → ((c : C) → w.leg c ≫ m = s.leg c) → m = desc s

/-- A coend: a universal cowedge. -/
structure Coend (F : (Op C × C) ⥤ D) where
  cowedge : Cowedge F
  isCoend : IsCoend cowedge

end CowedgeDefs

end CompCatTheory
