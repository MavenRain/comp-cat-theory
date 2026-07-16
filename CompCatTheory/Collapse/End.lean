/-
  CompCatTheory.Collapse.End

  THE FIFTH COLLAPSE: ends (and coends) are Kan extensions.

  An end ∫_c F(c,c) for a functor F : C^op × C → D is the limit
  of the composite:

    Tw(C) --twProj-→ C^op × C --F-→ D

  where Tw(C) is the twisted arrow category.  By Collapse/Limit,
  this limit is a right Kan extension along the terminal functor:

    ∫_c F(c,c) = lim (F ∘ twProj) = Ran_!(F ∘ twProj)

  So ends collapse through Limit to Kan extensions.

  Dually, a coend ∫^c F(c,c) is the colimit of F ∘ twProj,
  which by Collapse/Colimit is a left Kan extension.
-/

import CompCatTheory.Foundation.Opposite
import CompCatTheory.Foundation.Product
import CompCatTheory.Foundation.TwistedArrow
import CompCatTheory.Collapse.Limit
import CompCatTheory.Collapse.Colimit

universe u v u₂ v₂

namespace CompCatTheory

open Category _root_.CompCatTheory.Functor NatTrans

-- ==========================================================
-- The End Diagram
-- ==========================================================

section EndDiagram

variable {C : Type u} {D : Type u₂}
  [Category.{u, v} C] [Category.{u₂, v₂} D]

/-- The diagram whose limit is the end: compose F with the
    twisted arrow projection.

    Tw(C) --twProj-→ C^op × C --F-→ D

    An object (f : X → Y) of Tw(C) maps to F(X, Y).
    The limit of this diagram is ∫_c F(c,c). -/
def endDiagram (F : (Op C × C) ⥤ D) : TwObj C ⥤ D :=
  twProj C ⋙ F

end EndDiagram

-- ==========================================================
-- THE COLLAPSE: End = Kan Extension (via Limit)
-- ==========================================================

section EndAsKan

variable {C : Type u} {D : Type u₂}
  [Category.{u, v} C] [Category.{u₂, v₂} D]

/-- An end is a right Kan extension along the terminal functor,
    applied to the twisted arrow diagram.

    ∫_c F(c,c) = lim (F ∘ twProj) = Ran_!(F ∘ twProj)

    This composes the two collapses: End → Limit → Kan Extension.
    Given a limit cone for the end diagram, `limitConeToRan`
    produces the right Kan extension. -/
def endAsRan (F : (Op C × C) ⥤ D)
    (lc : LimitCone (endDiagram F))
    : RightKanExtension (terminalFunctor (TwObj C)) (endDiagram F) :=
  limitConeToRan lc

/-- Dually, a coend is a left Kan extension along the terminal functor.

    ∫^c F(c,c) = colim (F ∘ twProj) = Lan_!(F ∘ twProj) -/
def coendAsLan (F : (Op C × C) ⥤ D)
    (cc : ColimitCocone (endDiagram F))
    : LeftKanExtension (terminalFunctor (TwObj C)) (endDiagram F) :=
  colimitCoconeToLan cc

end EndAsKan

end CompCatTheory
