/-
  CompCatTheory.Collapse.MonadAlgebra

  TAXONOMY (not core architecture).

  A monad (T, η, μ) on a category C gives rise to the
  Eilenberg-Moore category C^T of T-algebras.  The forgetful
  functor U^T : C^T → C has a left adjoint F^T (the free
  T-algebra functor), forming an adjunction F^T ⊣ U^T.

  By Collapse/Adjunction:
    - U^T = Lan_{F^T}(Id_C)     (forgetful is a Lan)
    - F^T = Ran_{U^T}(Id_{C^T}) (free T-algebra is a Ran)

  This file defines the vocabulary (monads, algebras, the EM
  adjunction) and provides the collapses.  The mathematical
  content is entirely in Collapse/Adjunction.lean.
-/

import CompCatTheory.Collapse.Adjunction

universe u v

namespace CompCatTheory

open Category _root_.CompCatTheory.Functor NatTrans

-- ==========================================================
-- Monads (derived vocabulary)
-- ==========================================================

/-- A monad on a category C: an endofunctor T with unit and
    multiplication satisfying the monad laws. -/
structure Monad' {C : Type u} [Category.{u, v} C] where
  /-- The endofunctor T : C ⥤ C. -/
  T : C ⥤ C
  /-- The unit η : Id ⟹ T. -/
  eta : idFunctor C ⟹ T
  /-- The multiplication μ : T² ⟹ T. -/
  mu  : (T ⋙ T) ⟹ T
  /-- Left unit law: μ ∘ Tη = id. -/
  left_unit  : (X : C) → T.map (eta.app X) ≫ mu.app X = 𝟙 (T.obj X)
  /-- Right unit law: μ ∘ ηT = id. -/
  right_unit : (X : C) → eta.app (T.obj X) ≫ mu.app X = 𝟙 (T.obj X)
  /-- Associativity: μ ∘ Tμ = μ ∘ μT. -/
  assoc_law  : (X : C) → T.map (mu.app X) ≫ mu.app X = mu.app (T.obj X) ≫ mu.app X

/-- A T-algebra: an object X with a structure map α : TX → X
    compatible with the monad unit and multiplication. -/
structure Algebra {C : Type u} [Category.{u, v} C] (M : @Monad' C _) where
  carrier : C
  str     : Hom (M.T.obj carrier) carrier
  unit    : M.eta.app carrier ≫ str = 𝟙 carrier
  assoc   : M.mu.app carrier ≫ str = M.T.map str ≫ str

-- ==========================================================
-- The Eilenberg-Moore Adjunction
-- ==========================================================

/-- The Eilenberg-Moore adjunction axiomatized: given a monad M on C,
    there exists a category C^T and an adjunction F^T ⊣ U^T
    that resolves M. -/
structure EilenbergMooreAdj {C : Type u} [Category.{u, v} C]
    (M : @Monad' C _) where
  /-- The Eilenberg-Moore category. -/
  EMCat : Type u
  [emInst : Category.{u, v} EMCat]
  /-- The forgetful functor U^T : C^T → C. -/
  forget : @Functor EMCat C emInst _
  /-- The free T-algebra functor F^T : C → C^T. -/
  free   : @Functor C EMCat _ emInst
  /-- The adjunction F^T ⊣ U^T. -/
  adj    : @Adjunction C EMCat _ emInst free forget

-- ==========================================================
-- THE COLLAPSE (one-liners via Adjunction)
-- ==========================================================

section MonadAlgebraAsKan

variable {C : Type u} [Category.{u, v} C]

/-- The forgetful functor from the EM category is a left Kan
    extension of the identity along the free T-algebra functor.

    U^T = Lan_{F^T}(Id_C)

    The Lan functor is U^T : C^T ⥤ C, with unit = adjunction unit. -/
def emForgetAsLan (M : @Monad' C _) (em : EilenbergMooreAdj M) :
    @LeftKanExtension C em.EMCat C _ em.emInst _
      em.free (@idFunctor C _) :=
  @adjToLan C em.EMCat _ em.emInst em.free em.forget em.adj

/-- The free T-algebra functor is a right Kan extension of the
    identity along the forgetful functor.

    F^T = Ran_{U^T}(Id_{C^T})

    The Ran functor is F^T : C ⥤ C^T, with counit = adjunction counit. -/
def emFreeAsRan (M : @Monad' C _) (em : EilenbergMooreAdj M) :
    @RightKanExtension em.EMCat C em.EMCat em.emInst _ em.emInst
      em.forget (@idFunctor em.EMCat em.emInst) :=
  @adjToRan C em.EMCat _ em.emInst em.free em.forget em.adj

end MonadAlgebraAsKan

end CompCatTheory
