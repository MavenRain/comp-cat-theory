/-
  CompCatTheory.Collapse.Adjunction

  THE THIRD COLLAPSE: an adjunction is a pair of Kan extensions.

  Given F : C ⥤ D and G : D ⥤ C with F ⊣ G:
    - G ≅ Lan_F(Id_C)  with the Lan unit  = adjunction unit η
    - F ≅ Ran_G(Id_D)  with the Ran counit = adjunction counit ε

  Following Riehl, Proposition 6.1.8: the right adjoint, together
  with the unit, forms a left Kan extension of the identity.
  Dually, the left adjoint with the counit forms a right Kan extension.
-/

import CompCatTheory.Foundation.Category
import CompCatTheory.Primitive.KanExtension

universe u₁ v₁ u₂ v₂

namespace CompCatTheory

open Category Functor NatTrans

-- ==========================================================
-- Adjunctions (derived vocabulary)
-- ==========================================================

/-- An adjunction F ⊣ G between categories C and D. -/
structure Adjunction {C : Type u₁} {D : Type u₂}
    [Category.{u₁, v₁} C] [Category.{u₂, v₂} D]
    (F : C ⥤ D) (G : D ⥤ C) where
  /-- The unit η : Id_C ⟹ G ∘ F. -/
  unit : idFunctor C ⟹ (F ⋙ G)
  /-- The counit ε : F ∘ G ⟹ Id_D. -/
  counit : (G ⋙ F) ⟹ idFunctor D
  /-- Triangle identity: F(η_X) ≫ ε_{F(X)} = 𝟙 (F X). -/
  triangle_left : (X : C)
    → F.map (unit.app X) ≫ counit.app (F.obj X) = 𝟙 (F.obj X)
  /-- Triangle identity: η_{G(Y)} ≫ G(ε_Y) = 𝟙 (G Y). -/
  triangle_right : (Y : D)
    → unit.app (G.obj Y) ≫ G.map (counit.app Y) = 𝟙 (G.obj Y)

-- ==========================================================
-- THE COLLAPSE
-- ==========================================================

section AdjunctionIsKan

variable {C : Type u₁} {D : Type u₂}
  [Category.{u₁, v₁} C] [Category.{u₂, v₂} D]
  {F : C ⥤ D} {G : D ⥤ C}

/-! ### G (right adjoint) = Lan_F(Id_C)

The unit η : Id_C ⟹ GF is the Lan unit.  The Lan's `desc`
constructs the mediating morphism β_Y = H(ε_Y) ∘ α_{G(Y)}.

The proof obligations (naturality, fac, uniq) are standard
diagram chases using the triangle identities and naturality
of η, ε, α, β. -/

def adjToLan (adj : Adjunction F G) :
    LeftKanExtension F (idFunctor C) where
  functor := G
  unit := adj.unit
  desc := fun {H} α => {
    app := fun Y => α.app (G.obj Y) ≫ H.map (adj.counit.app Y)
    naturality := fun {Y Y'} g => by
      dsimp [idFunctor, Functor.comp]
      -- Uses: naturality of α, naturality of ε, functoriality of H
      have natα : G.map g ≫ α.app (G.obj Y') =
          α.app (G.obj Y) ≫ H.map (F.map (G.map g)) := by
        have := α.naturality (G.map g); dsimp [idFunctor, Functor.comp] at this; exact this
      have natε : F.map (G.map g) ≫ adj.counit.app Y' = adj.counit.app Y ≫ g := by
        have := adj.counit.naturality g; dsimp [idFunctor, Functor.comp] at this; exact this
      -- Diagram chase: use natα then natε under H.map
      rw [← assoc (G.map g), natα, assoc, assoc, ← H.map_comp, natε, H.map_comp, ← assoc]
  }
  fac := fun {H} α X => by
    dsimp [whiskerRight]
    -- Goal: η_X ≫ (α.app (GFX) ≫ H.map (ε_{FX})) = α.app X
    have natα : adj.unit.app X ≫ α.app (G.obj (F.obj X))
        = α.app X ≫ H.map (F.map (adj.unit.app X)) := by
      have := α.naturality (adj.unit.app X); dsimp [idFunctor, Functor.comp] at this; exact this
    rw [← assoc, natα, assoc, ← H.map_comp, adj.triangle_left, H.map_id]
    exact comp_id _
  uniq := fun {H} α β hβ Y => by
    have hβ' : ∀ X, adj.unit.app X ≫ β.app (F.obj X) = α.app X := by
      intro X; have := hβ X; dsimp [whiskerRight] at this; exact this
    show β.app Y = α.app (G.obj Y) ≫ H.map (adj.counit.app Y)
    have natβ : G.map (adj.counit.app Y) ≫ β.app Y
        = β.app (F.obj (G.obj Y)) ≫ H.map (adj.counit.app Y) := by
      have := β.naturality (adj.counit.app Y); dsimp [idFunctor, Functor.comp] at this; exact this
    calc β.app Y
        = 𝟙 _ ≫ β.app Y := (id_comp _).symm
      _ = (adj.unit.app (G.obj Y) ≫ G.map (adj.counit.app Y)) ≫ β.app Y :=
          by rw [adj.triangle_right]
      _ = adj.unit.app (G.obj Y) ≫ (G.map (adj.counit.app Y) ≫ β.app Y) := by rw [assoc]
      _ = adj.unit.app (G.obj Y) ≫
            (β.app (F.obj (G.obj Y)) ≫ H.map (adj.counit.app Y)) := by rw [natβ]
      _ = (adj.unit.app (G.obj Y) ≫ β.app (F.obj (G.obj Y))) ≫
            H.map (adj.counit.app Y) := by rw [← assoc]
      _ = α.app (G.obj Y) ≫ H.map (adj.counit.app Y) := by rw [hβ']

/-! ### F (left adjoint) = Ran_G(Id_D)

The counit ε : FG ⟹ Id_D is the Ran counit.  The Ran's `lift`
constructs the mediating morphism β_X = α_{F(X)} ∘ H(η_X). -/

def adjToRan (adj : Adjunction F G) :
    RightKanExtension G (idFunctor D) where
  functor := F
  counit := adj.counit
  lift := fun {H} α => {
    app := fun X => H.map (adj.unit.app X) ≫ α.app (F.obj X)
    naturality := fun {X X'} f => by
      dsimp [idFunctor, Functor.comp]
      have natη : f ≫ adj.unit.app X' = adj.unit.app X ≫ G.map (F.map f) := by
        have := adj.unit.naturality f; dsimp [idFunctor, Functor.comp] at this; exact this
      have natα : H.map (G.map (F.map f)) ≫ α.app (F.obj X')
          = α.app (F.obj X) ≫ F.map f := by
        have := α.naturality (F.map f); dsimp [idFunctor, Functor.comp] at this; exact this
      rw [← assoc, ← H.map_comp, natη, H.map_comp, assoc, natα, ← assoc]
  }
  fac := fun {H} α Y => by
    dsimp [whiskerRight]
    show (H.map (adj.unit.app (G.obj Y)) ≫ α.app (F.obj (G.obj Y))) ≫ adj.counit.app Y
      = α.app Y
    have natα : H.map (G.map (adj.counit.app Y)) ≫ α.app Y
        = α.app (F.obj (G.obj Y)) ≫ adj.counit.app Y := by
      have := α.naturality (adj.counit.app Y); dsimp [idFunctor, Functor.comp] at this; exact this
    rw [assoc, ← natα, ← assoc, ← H.map_comp, adj.triangle_right]
    show H.map (𝟙 (G.obj Y)) ≫ α.app Y = α.app Y
    rw [H.map_id]; exact id_comp _
  uniq := fun {H} α β hβ X => by
    have hβ' : ∀ Y, β.app (G.obj Y) ≫ adj.counit.app Y = α.app Y := by
      intro Y; have := hβ Y; dsimp [whiskerRight] at this; exact this
    show β.app X = H.map (adj.unit.app X) ≫ α.app (F.obj X)
    have natβ : H.map (adj.unit.app X) ≫ β.app (G.obj (F.obj X))
        = β.app X ≫ F.map (adj.unit.app X) := by
      have := β.naturality (adj.unit.app X); dsimp [idFunctor, Functor.comp] at this; exact this
    calc β.app X
        = β.app X ≫ 𝟙 _ := (comp_id _).symm
      _ = β.app X ≫ (F.map (adj.unit.app X) ≫ adj.counit.app (F.obj X)) :=
          by rw [adj.triangle_left]
      _ = (β.app X ≫ F.map (adj.unit.app X)) ≫ adj.counit.app (F.obj X) := by rw [← assoc]
      _ = (H.map (adj.unit.app X) ≫ β.app (G.obj (F.obj X))) ≫
            adj.counit.app (F.obj X) := by rw [← natβ]
      _ = H.map (adj.unit.app X) ≫
            (β.app (G.obj (F.obj X)) ≫ adj.counit.app (F.obj X)) := by rw [assoc]
      _ = H.map (adj.unit.app X) ≫ α.app (F.obj X) := by rw [hβ']

end AdjunctionIsKan

end CompCatTheory
