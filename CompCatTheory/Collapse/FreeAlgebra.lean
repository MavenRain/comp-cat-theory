/-
  CompCatTheory.Collapse.FreeAlgebra

  TAXONOMY (not core architecture).

  A free construction is a left adjoint to a forgetful functor.
  By Collapse/Adjunction, every left adjoint is a right Kan extension
  and every right adjoint is a left Kan extension:

    Free = Ran_U(Id_Alg)
    U    = Lan_Free(Id_Base)

  This file defines the vocabulary (forgetful/free adjunction)
  and provides the one-line collapse.  The mathematical content
  is entirely in Collapse/Adjunction.lean.
-/

import CompCatTheory.Collapse.Adjunction

universe u₁ v₁ u₂ v₂

namespace CompCatTheory

open Category _root_.CompCatTheory.Functor NatTrans

-- ==========================================================
-- Free/Forgetful Adjunctions (derived vocabulary)
-- ==========================================================

/-- A free/forgetful adjunction: Free ⊣ U where U forgets
    structure and Free freely generates it.

    Examples:
    - Free groups ⊣ underlying set
    - Free modules ⊣ underlying abelian group
    - Free category ⊣ underlying graph -/
structure FreeForgetful {Alg : Type u₁} {Base : Type u₂}
    [Category.{u₁, v₁} Alg] [Category.{u₂, v₂} Base] where
  /-- The forgetful functor U : Alg ⥤ Base. -/
  forget : Alg ⥤ Base
  /-- The free functor Free : Base ⥤ Alg. -/
  free   : Base ⥤ Alg
  /-- The adjunction Free ⊣ U. -/
  adj    : Adjunction free forget

-- ==========================================================
-- THE COLLAPSE (one-liners)
-- ==========================================================

section FreeAsKan

variable {Alg : Type u₁} {Base : Type u₂}
  [Category.{u₁, v₁} Alg] [Category.{u₂, v₂} Base]

/-- The free functor is a right Kan extension of the identity
    along the forgetful functor.

    Free ≅ Ran_U(Id_Alg)

    `adjToRan` applied to Free ⊣ U: the left adjoint (Free)
    is Ran of Id along the right adjoint (U). -/
def freeAsRan (ff : FreeForgetful (Alg := Alg) (Base := Base)) :
    RightKanExtension ff.forget (idFunctor Alg) :=
  adjToRan ff.adj

/-- The forgetful functor is a left Kan extension of the identity
    along the free functor.

    U ≅ Lan_Free(Id_Base)

    `adjToLan` applied to Free ⊣ U: the right adjoint (U)
    is Lan of Id along the left adjoint (Free). -/
def forgetAsLan (ff : FreeForgetful (Alg := Alg) (Base := Base)) :
    LeftKanExtension ff.free (idFunctor Base) :=
  adjToLan ff.adj

end FreeAsKan

end CompCatTheory
