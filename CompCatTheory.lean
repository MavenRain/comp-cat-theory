-- This module serves as the root of the `CompCatTheory` library.
-- Import modules here that should be built as part of the library.

-- Foundation: minimal scaffolding
import CompCatTheory.Foundation.Category
import CompCatTheory.Foundation.Terminal
import CompCatTheory.Foundation.Opposite
import CompCatTheory.Foundation.Product
import CompCatTheory.Foundation.TwistedArrow

-- Primitive: THE thesis (one file)
import CompCatTheory.Primitive.KanExtension

-- Collapse: everything derived from the primitive
-- Core architecture (fully proved collapses):
import CompCatTheory.Collapse.Limit
import CompCatTheory.Collapse.Colimit
import CompCatTheory.Collapse.Adjunction
import CompCatTheory.Collapse.Exponential
import CompCatTheory.Collapse.End
import CompCatTheory.Collapse.Coend
import CompCatTheory.Collapse.Monoidal
import CompCatTheory.Collapse.SymmetricMonoidal
import CompCatTheory.Collapse.Optic

-- Taxonomy (vocabulary wrapping core collapses):
import CompCatTheory.Collapse.FreeAlgebra
import CompCatTheory.Collapse.MonadAlgebra
import CompCatTheory.Collapse.Factorization
import CompCatTheory.Collapse.SubobjectClassifier
