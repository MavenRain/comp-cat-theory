/-
  CompCatTheory.Collapse.Coend

  THE COEND in wedge form.

  Wedge form: a coend ∫^c F(c, c) of F : C^op × C → D is an apex object
  equipped with a family of wedge legs η c : F(c, c) → apex satisfying
  dinaturality, universal among such families.

  The Tw-cocone form in Collapse/End.lean (`coendAsLan`) computes the same
  universal object via the colimit of F ∘ twProj over the twisted arrow
  category.  This file provides the wedge-form interface.

  Forward direction: `coconeToCowedge` restricts a Tw-cocone to its
  diagonal legs.  Dinaturality follows from cocone naturality at the
  two TwHoms (𝟙_c, h) : ⟨c,c,𝟙_c⟩ → ⟨c,c',h⟩ and (h, 𝟙_{c'}) :
  ⟨c',c',𝟙_{c'}⟩ → ⟨c,c',h⟩.  Both sides of the wedge equation reduce
  to `F.map (h, h) ≫ cc.leg ⟨c, c', h⟩` under the identity laws.

  Deferred:

  `colimitCoconeToCoend` — lifting cocone universality to wedge form.
  For coends specifically (unlike ends), the extension of wedge legs to
  the full Tw(C) diagram is not a canonical recovery of data: cocone
  legs at non-diagonal twisted-arrow objects t = (h : Z → W) cannot be
  derived from wedge legs alone because no F-morphism F(Z, W) → F(c, c)
  exists canonically for general h.  Cocone naturality only constrains
  the non-diagonal legs; it does not determine them.  Establishing the
  end-coend equivalence at the level of universal objects requires either
  a cofinality argument on Δ : C → Tw(C) or an apex-isomorphism transport
  from a separately-assumed ColimitCocone.  Downstream code wanting the
  Kan collapse should construct a ColimitCocone via End.lean and use
  `coendAsLan` directly.
-/

import CompCatTheory.Foundation.Category
import CompCatTheory.Foundation.Opposite
import CompCatTheory.Foundation.Product
import CompCatTheory.Foundation.TwistedArrow
import CompCatTheory.Collapse.Colimit
import CompCatTheory.Collapse.End

universe u v u₂ v₂

namespace CompCatTheory

open Category _root_.CompCatTheory.Functor NatTrans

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

-- ==========================================================
-- Forward direction: Tw-cocone → Cowedge
-- ==========================================================

section CoconeToCowedge

variable {C : Type u} {D : Type u₂}
  [Category.{u, v} C] [Category.{u₂, v₂} D]
  {F : (Op C × C) ⥤ D}

/-- TwHom from the identity-arrow Tw object at c into the off-diagonal
    Tw object (h : c → c').  twProj sends this to (𝟙 (Op.mk c), h). -/
private def twHomFromId (c : C) {c' : C} (h : Hom c c') :
    TwHom (⟨c, c, 𝟙 c⟩ : TwObj C) ⟨c, c', h⟩ where
  left := 𝟙 c
  right := h
  comm := by
    show 𝟙 c ≫ 𝟙 c ≫ h = h
    rw [id_comp, id_comp]

/-- TwHom from the identity-arrow Tw object at c' into the off-diagonal
    Tw object (h : c → c').  twProj sends this to (h, 𝟙 c'). -/
private def twHomToId (c' : C) {c : C} (h : Hom c c') :
    TwHom (⟨c', c', 𝟙 c'⟩ : TwObj C) ⟨c, c', h⟩ where
  left := h
  right := 𝟙 c'
  comm := by
    show h ≫ 𝟙 c' ≫ 𝟙 c' = h
    rw [comp_id, comp_id]

-- Lean 4.33 (`backward.isDefEq.respectTransparency.types`, default-on) no longer
-- reduces the product/opposite object projections `(Op.mk c', c).fst` to `Op.mk c'`
-- under `implicit` transparency, so the associativity rewrites below leave the goal
-- type-incorrect at that transparency level.  Restore the pre-4.33 behaviour for this
-- one dinaturality chase; the proof itself is unchanged.
set_option backward.isDefEq.respectTransparency.types false in
/-- A cocone on the twisted arrow diagram restricts to a cowedge by
    reading off legs at identity-arrow Tw objects.  Dinaturality follows
    from cocone naturality at `twHomFromId` and `twHomToId`, with both
    sides of the wedge equation reducing to
    `F.map (h, h) ≫ cc.leg ⟨c, c', h⟩` under the identity laws. -/
def coconeToCowedge (cc : Cocone (endDiagram F)) : Cowedge F where
  apex := cc.apex
  leg := fun c => cc.leg ⟨c, c, 𝟙 c⟩
  dinaturality := fun {c c'} h => by
    have nat1 : F.map (X := (Op.mk c, c)) (Y := (Op.mk c, c')) (𝟙 (Op.mk c), h)
                  ≫ cc.leg ⟨c, c', h⟩ = cc.leg ⟨c, c, 𝟙 c⟩ :=
      cc.naturality (twHomFromId c h)
    have nat2 : F.map (X := (Op.mk c', c')) (Y := (Op.mk c, c')) (h, 𝟙 c')
                  ≫ cc.leg ⟨c, c', h⟩ = cc.leg ⟨c', c', 𝟙 c'⟩ :=
      cc.naturality (twHomToId c' h)
    show F.map (X := (Op.mk c', c)) (Y := (Op.mk c, c)) (h, 𝟙 c) ≫ cc.leg ⟨c, c, 𝟙 c⟩
       = F.map (X := (Op.mk c', c)) (Y := (Op.mk c', c')) (𝟙 (Op.mk c'), h)
            ≫ cc.leg ⟨c', c', 𝟙 c'⟩
    rw [← nat1, ← nat2, ← assoc, ← assoc, ← F.map_comp, ← F.map_comp]
    -- Goal: F.map (LHS) ≫ cc.leg ⟨c, c', h⟩ = F.map (RHS) ≫ cc.leg ⟨c, c', h⟩
    -- where LHS = (h, 𝟙 c) ≫ (𝟙 (Op.mk c), h) and RHS = (𝟙 (Op.mk c'), h) ≫ (h, 𝟙 c')
    -- Both reduce to (h, h) under identity laws; use Prod.ext + prod_comp_fst/snd.
    apply congrArg (· ≫ cc.leg ⟨c, c', h⟩)
    apply congrArg F.map
    apply Prod.ext
    · simp only [prod_comp_fst, id_comp, comp_id]
    · simp only [prod_comp_snd, id_comp, comp_id]

end CoconeToCowedge

end CompCatTheory
