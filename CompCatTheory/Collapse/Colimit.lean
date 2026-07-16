/-
  CompCatTheory.Collapse.Colimit

  THE SECOND COLLAPSE: a colimit is a left Kan extension along
  the terminal functor ! : J ⥤ 𝟭.

  Given F : J ⥤ C, we show:

    ColimitCocone F  ≅  LeftKanExtension (terminalFunctor J) F

  Dual of Collapse/Limit.lean.
-/

import CompCatTheory.Foundation.Terminal
import CompCatTheory.Primitive.KanExtension

universe u₁ v₁ u₂ v₂

namespace CompCatTheory

open Category _root_.CompCatTheory.Functor NatTrans

-- ==========================================================
-- Cocones and Colimits (derived vocabulary)
-- ==========================================================

/-- A cocone over F : J ⥤ C with a specified apex object. -/
structure Cocone {J : Type u₁} {C : Type u₂}
    [Category.{u₁, v₁} J] [Category.{u₂, v₂} C]
    (F : J ⥤ C) where
  apex : C
  leg  : (j : J) → Hom (F.obj j) apex
  naturality : {j j' : J} → (f : Hom j j') → F.map f ≫ leg j' = leg j

/-- Witness that a cocone is a colimit (universal among cocones). -/
structure IsColimit {J : Type u₁} {C : Type u₂}
    [Category.{u₁, v₁} J] [Category.{u₂, v₂} C]
    {F : J ⥤ C} (c : Cocone F) where
  desc : (s : Cocone F) → Hom c.apex s.apex
  fac  : (s : Cocone F) → (j : J) → c.leg j ≫ desc s = s.leg j
  uniq : (s : Cocone F) → (m : Hom c.apex s.apex)
    → ((j : J) → c.leg j ≫ m = s.leg j) → m = desc s

/-- A colimit cocone: a cocone together with a proof it is universal. -/
structure ColimitCocone {J : Type u₁} {C : Type u₂}
    [Category.{u₁, v₁} J] [Category.{u₂, v₂} C]
    (F : J ⥤ C) where
  cocone    : Cocone F
  isColimit : IsColimit cocone

-- ==========================================================
-- THE COLLAPSE
-- ==========================================================

section ColimitIsLan

variable {J : Type u₁} {C : Type u₂}
  [Category.{u₁, v₁} J] [Category.{u₂, v₂} C]
  {F : J ⥤ C}

/-! ### Helpers: converting between cocones and Lan data -/

/-- Package a cocone's legs as a natural transformation from F
    to the composite (! ⋙ Δ_apex). -/
private def coconeToNatTrans (s : Cocone F) :
    F ⟹ (terminalFunctor J ⋙ fromTerminal s.apex) where
  app := fun j => s.leg j
  naturality := fun {j j'} f => by
    -- Goal: F.map f ≫ s.leg j' = s.leg j ≫ (! ⋙ Δ).map f
    -- RHS factor is defeq to 𝟙 s.apex
    show F.map f ≫ s.leg j' = s.leg j ≫ 𝟙 s.apex
    rw [comp_id]
    exact s.naturality f

/-- Build a cocone from a natural transformation α : F ⟹ (! ⋙ G). -/
private def natTransToCocone {G : TermCat ⥤ C}
    (α : F ⟹ (terminalFunctor J ⋙ G)) : Cocone F where
  apex := G.obj .star
  leg  := fun j => α.app j
  naturality := fun {j j'} f => by
    have nat := α.naturality f
    have h : (terminalFunctor J ⋙ G).map f = 𝟙 (G.obj .star) := by
      show G.map ((terminalFunctor J).map f) = _; exact G.map_id _
    show F.map f ≫ α.app j' = α.app j
    have e2 : α.app j ≫ (terminalFunctor J ⋙ G).map f = α.app j := by
      rw [h]; exact comp_id _
    exact nat.trans e2

/-! ### Direction 1: Lan → Colimit -/

/-- Extract a colimit cocone from a left Kan extension along !. -/
def lanToColimitCocone (L : LeftKanExtension (terminalFunctor J) F) :
    ColimitCocone F where
  cocone := {
    apex := L.functor.obj .star
    leg  := fun j => L.unit.app j
    naturality := fun {j j'} f => by
      have nat := L.unit.naturality f
      have h : (terminalFunctor J ⋙ L.functor).map f = 𝟙 (L.functor.obj .star) := by
        show L.functor.map ((terminalFunctor J).map f) = _; exact L.functor.map_id _
      show F.map f ≫ L.unit.app j' = L.unit.app j
      have e2 : L.unit.app j ≫ (terminalFunctor J ⋙ L.functor).map f = L.unit.app j := by
        rw [h]; exact comp_id _
      exact nat.trans e2
  }
  isColimit := {
    desc := fun s =>
      (L.desc (coconeToNatTrans s)).app .star
    fac := fun s j => by
      exact L.fac (coconeToNatTrans s) j
    uniq := fun s m hm => by
      let β : L.functor ⟹ fromTerminal s.apex := {
        app := fun X => by cases X; exact m
        naturality := fun {X Y} f => by
          cases X; cases Y
          dsimp only [fromTerminal]
          rw [comp_id, map_from_termcat_eq_id L.functor f, id_comp]
      }
      exact L.uniq (coconeToNatTrans s) β (fun j => hm j) .star
  }

/-! ### Direction 2: Colimit → Lan -/

/-- Construct a left Kan extension along ! from a colimit cocone. -/
def colimitCoconeToLan (CL : ColimitCocone F) :
    LeftKanExtension (terminalFunctor J) F where
  functor := fromTerminal CL.cocone.apex
  unit := {
    app := fun j => CL.cocone.leg j
    naturality := fun {j j'} f => by
      show F.map f ≫ CL.cocone.leg j' = CL.cocone.leg j ≫ 𝟙 CL.cocone.apex
      rw [comp_id]
      exact CL.cocone.naturality f
  }
  desc := fun {G} α => {
    app := fun X => by
      cases X
      exact CL.isColimit.desc (natTransToCocone α)
    naturality := fun {X Y} f => by
      cases X; cases Y
      dsimp only [fromTerminal]
      rw [map_from_termcat_eq_id G f]
      exact (id_comp _).trans (comp_id _).symm
  }
  fac := fun {G} α j => by
    dsimp [whiskerRight, terminalFunctor]
    exact CL.isColimit.fac (natTransToCocone α) j
  uniq := fun {G} α β hβ Y => by
    cases Y; dsimp only []
    dsimp [whiskerRight, terminalFunctor] at hβ
    exact CL.isColimit.uniq (natTransToCocone α) (β.app .star) hβ

end ColimitIsLan

end CompCatTheory
