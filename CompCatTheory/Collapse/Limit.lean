/-
  CompCatTheory.Collapse.Limit

  THE FIRST COLLAPSE: a limit is a right Kan extension along
  the terminal functor ! : J ⥤ 𝟭.

  Given F : J ⥤ C, we show:

    LimitCone F  ≅  RightKanExtension (terminalFunctor J) F

  This file defines Cone, IsLimit, LimitCone as derived vocabulary,
  then provides the two directions of the collapse:
    - ranToLimitCone : Ran → Limit
    - limitConeToRan : Limit → Ran
-/

import CompCatTheory.Foundation.Terminal
import CompCatTheory.Primitive.KanExtension

universe u₁ v₁ u₂ v₂

namespace CompCatTheory

open Category _root_.CompCatTheory.Functor NatTrans

-- ==========================================================
-- Cones and Limits (derived vocabulary)
-- ==========================================================

/-- A cone over F : J ⥤ C with a specified apex object. -/
structure Cone {J : Type u₁} {C : Type u₂}
    [Category.{u₁, v₁} J] [Category.{u₂, v₂} C]
    (F : J ⥤ C) where
  apex : C
  leg  : (j : J) → Hom apex (F.obj j)
  naturality : {j j' : J} → (f : Hom j j') → leg j ≫ F.map f = leg j'

/-- Witness that a cone is a limit (universal among cones). -/
structure IsLimit {J : Type u₁} {C : Type u₂}
    [Category.{u₁, v₁} J] [Category.{u₂, v₂} C]
    {F : J ⥤ C} (c : Cone F) where
  lift : (s : Cone F) → Hom s.apex c.apex
  fac  : (s : Cone F) → (j : J) → lift s ≫ c.leg j = s.leg j
  uniq : (s : Cone F) → (m : Hom s.apex c.apex)
    → ((j : J) → m ≫ c.leg j = s.leg j) → m = lift s

/-- A limit cone: a cone together with a proof it is universal. -/
structure LimitCone {J : Type u₁} {C : Type u₂}
    [Category.{u₁, v₁} J] [Category.{u₂, v₂} C]
    (F : J ⥤ C) where
  cone    : Cone F
  isLimit : IsLimit cone

-- ==========================================================
-- THE COLLAPSE
-- ==========================================================

section LimitIsRan

variable {J : Type u₁} {C : Type u₂}
  [Category.{u₁, v₁} J] [Category.{u₂, v₂} C]
  {F : J ⥤ C}

/-! ### Helper: packaging a cone as data for the Ran's universal property

Given a cone `s` over `F`, we build:
  - A functor `G : TermCat ⥤ C` picking out `s.apex`
  - A natural transformation `α : (terminalFunctor J ⋙ G) ⟹ F`
    whose components are the cone legs

This is the data the Ran's `lift` expects.
-/

/-- Package a cone's legs as a natural transformation from the
    composite (! ⋙ Δ_apex) to F.  The key observation is that
    (terminalFunctor J ⋙ fromTerminal X).obj j = X definitionally,
    so the cone legs have exactly the right type. -/
private def coneToNatTrans (s : Cone F) :
    (terminalFunctor J ⋙ fromTerminal s.apex) ⟹ F where
  app := fun j => s.leg j
  naturality := fun {j j'} f => by
    -- Goal: (terminalFunctor J ⋙ fromTerminal s.apex).map f ≫ s.leg j'
    --     = s.leg j ≫ F.map f
    -- LHS first factor is definitionally 𝟙 s.apex
    show 𝟙 s.apex ≫ s.leg j' = s.leg j ≫ F.map f
    rw [id_comp]
    exact (s.naturality f).symm

/-! ### Direction 1: Ran → Limit -/

/-- Extract a limit cone from a right Kan extension along !.

The apex is `(Ran_! F)(⋆)`, and the cone legs are the counit
components `ε_j : (Ran_! F)(⋆) → F(j)`.  The universal property
of the Ran directly gives the universal property of the limit. -/
def ranToLimitCone (R : RightKanExtension (terminalFunctor J) F) :
    LimitCone F where
  cone := {
    apex := R.functor.obj .star
    leg  := fun j => R.counit.app j
    naturality := fun {j j'} f => by
      have nat := R.counit.naturality f
      -- (terminalFunctor J ⋙ R.functor).map f is defeq to R.functor.map (𝟙 .star)
      change R.functor.map (𝟙 TermCat.star) ≫ R.counit.app j'
        = R.counit.app j ≫ F.map f at nat
      rw [R.functor.map_id] at nat
      exact nat.symm.trans (id_comp _)
  }
  isLimit := {
    lift := fun s =>
      (R.lift (coneToNatTrans s)).app .star
    fac := fun s j => by
      -- This is exactly R.fac applied at j, since whiskerRight
      -- evaluates at (terminalFunctor J).obj j = star.
      exact R.fac (coneToNatTrans s) j
    uniq := fun s m hm => by
      -- We must show m = (R.lift (coneToNatTrans s)).app star.
      -- Build a NatTrans β : fromTerminal s.apex ⟹ R.functor
      -- with β.app star = m, then appeal to R.uniq.
      let β : fromTerminal s.apex ⟹ R.functor := {
        app := fun X => by cases X; exact m
        naturality := fun {X Y} f => by
          cases X; cases Y
          show 𝟙 s.apex ≫ m = m ≫ R.functor.map f
          rw [id_comp, map_from_termcat_eq_id R.functor f, comp_id]
      }
      exact R.uniq (coneToNatTrans s) β (fun j => hm j) .star
  }

/-! ### Helper: unpacking a Ran's universal data into a cone -/

/-- Build a cone from a natural transformation α : (! ⋙ G) ⟹ F.
    The apex is G(⋆) and the legs are the components α_j.
    This is the inverse of `coneToNatTrans`. -/
private def natTransToCone {G : TermCat ⥤ C}
    (α : (terminalFunctor J ⋙ G) ⟹ F) : Cone F where
  apex := G.obj .star
  leg  := fun j => α.app j
  naturality := fun {j j'} f => by
    have nat := α.naturality f
    change G.map (𝟙 TermCat.star) ≫ α.app j'
      = α.app j ≫ F.map f at nat
    rw [G.map_id] at nat
    exact nat.symm.trans (id_comp _)

/-! ### Direction 2: Limit → Ran -/

/-- Construct a right Kan extension along ! from a limit cone.

The functor `Ran_! F : 𝟭 ⥤ C` picks out the limit apex.
The counit components are the cone legs.  The Ran's lift
comes from the limit's universal property. -/
def limitConeToRan (L : LimitCone F) :
    RightKanExtension (terminalFunctor J) F where
  functor := fromTerminal L.cone.apex
  counit := {
    app := fun j => L.cone.leg j
    naturality := fun {j j'} f => by
      show 𝟙 L.cone.apex ≫ L.cone.leg j' = L.cone.leg j ≫ F.map f
      rw [id_comp]
      exact (L.cone.naturality f).symm
  }
  lift := fun {G} α => {
    app := fun X => by
      cases X
      exact L.isLimit.lift (natTransToCone α)
    naturality := fun {X Y} f => by
      cases X; cases Y
      dsimp only [fromTerminal]
      rw [map_from_termcat_eq_id G f]
      exact (id_comp _).trans (comp_id _).symm
  }
  fac := fun {G} α j => by
    dsimp [whiskerRight, terminalFunctor]
    exact L.isLimit.fac (natTransToCone α) j
  uniq := fun {G} α β hβ Y => by
    cases Y; dsimp only []
    dsimp [whiskerRight, terminalFunctor] at hβ
    exact L.isLimit.uniq (natTransToCone α) (β.app .star) hβ

end LimitIsRan

end CompCatTheory
