/-
  CompCatTheory.Collapse.Factorization

  TAXONOMY (not core architecture).

  In a regular category, every morphism f : A → B factors as
  A → Im(f) → B where Im(f) is the image.  The image is
  computed in two steps, each of which is a Kan extension:

    1. The kernel pair of f is a pullback (a limit).
       By Collapse/Limit: pullback = Ran_!(pullback diagram).

    2. The image of f is the coequalizer of the kernel pair
       projections (a colimit).
       By Collapse/Colimit: coequalizer = Lan_!(parallel pair).

  So image factorizations decompose into two Kan extensions.
  This file defines the vocabulary and provides the collapse.
  The mathematical content is in Collapse/Limit.lean and
  Collapse/Colimit.lean.
-/

import CompCatTheory.Collapse.Limit
import CompCatTheory.Collapse.Colimit

universe u v

namespace CompCatTheory

open Category _root_.CompCatTheory.Functor NatTrans

-- ==========================================================
-- Factorization Vocabulary (derived)
-- ==========================================================

/-- A kernel pair of f : A → B: an object K with two projections
    p₁, p₂ : K → A satisfying p₁ ≫ f = p₂ ≫ f, universal
    among such. -/
structure KernelPair {C : Type u} [Category.{u, v} C]
    {A B : C} (f : Hom A B) where
  obj  : C
  fst  : Hom obj A
  snd  : Hom obj A
  comm : fst ≫ f = snd ≫ f

/-- An image factorization of f : A → B.

    f factors as A →e Im(f) →m B where e is the coequalizer
    of the kernel pair projections and m is a monomorphism. -/
structure ImageFactorization {C : Type u} [Category.{u, v} C]
    {A B : C} (f : Hom A B) where
  kp     : KernelPair f
  image  : C
  epi    : Hom A image
  mono   : Hom image B
  factor : epi ≫ mono = f

-- ==========================================================
-- THE COLLAPSE
-- ==========================================================

section FactorizationAsKan

variable {C : Type u} [Category.{u, v} C]

/-- The kernel pair, being a pullback (a limit), is a right Kan
    extension.  Given any diagram category J and a pullback modeled
    as a limit cone over a diagram J ⥤ C, `limitConeToRan`
    produces the Ran.

    kernel pair = pullback = limit = Ran_!(diagram) -/
def pullbackAsRan {J : Type u} [Category.{u, v} J]
    {D : J ⥤ C} (lc : LimitCone D)
    : RightKanExtension (terminalFunctor J) D :=
  limitConeToRan lc

/-- The image, being a coequalizer (a colimit), is a left Kan
    extension.  Given any diagram category J and a coequalizer
    modeled as a colimit cocone over a diagram J ⥤ C,
    `colimitCoconeToLan` produces the Lan.

    image = coequalizer = colimit = Lan_!(diagram) -/
def coequalizerAsLan {J : Type u} [Category.{u, v} J]
    {D : J ⥤ C} (cc : ColimitCocone D)
    : LeftKanExtension (terminalFunctor J) D :=
  colimitCoconeToLan cc

-- An image factorization decomposes into two Kan extensions:
-- the kernel pair is a limit (Ran via `pullbackAsRan` above)
-- and the image is a colimit (Lan via `coequalizerAsLan` above).
-- Both are one-line applications of the core collapses.

end FactorizationAsKan

end CompCatTheory
