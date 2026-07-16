/-
  CompCatTheory.Collapse.Optic

  OPTICS in a monoidal category.

  An optic from (X, S) to (Y, R) over a monoidal category C is an
  element of the coend
    ∫^M Hom(X, M ⊗ Y) × Hom(M ⊗ R, S)
  representing an open process with private internal state M:
    view : X → M ⊗ Y         (consume input, produce output and state)
    update : M ⊗ R → S        (consume state and continuation, produce feedback)

  Two representatives ⟨M, view, update⟩ and ⟨N, view', update'⟩ represent
  the same equivalence class when related by dinaturality: there exists
  h : M → N such that
    view ≫ (h ⊗ 𝟙_Y) = view'   and   update = (h ⊗ 𝟙_R) ≫ update'.

  Deferred:

  1.  Quotient by dinaturality.  This file provides the representative
      form; the full optic type is the quotient.  Future work formalises
      the equivalence relation and the resulting quotient category.

  2.  Coend collapse.  Optic = ∫^M (...) is a Set-valued coend; it
      collapses through Coend.lean (or End.lean's ColimitCocone form)
      to a Left Kan Extension once Set is categorified.

  3.  Category structure.  Identity and composition are defined below.
      The category laws (identity, associativity) hold up to dinaturality
      on representatives.  Strict equalities are deferred to after the
      quotient is formalised.

  Downstream consumer: OpenGamesCat.  Bayesian open games are optics in
  a Markov-style symmetric monoidal category; this file is the structural
  foundation for that construction.
-/

import CompCatTheory.Foundation.Category
import CompCatTheory.Foundation.Product
import CompCatTheory.Collapse.Monoidal

universe u v

namespace CompCatTheory

open Category _root_.CompCatTheory.Functor MonoidalCategory

/-- An optic in a monoidal category C from (X, S) to (Y, R).

    Representative form: a triple ⟨M, view, update⟩ where
      M : C
      view : X → M ⊗ Y
      update : M ⊗ R → S.
    Two such triples represent the same optic when related by
    dinaturality. -/
structure Optic {C : Type u} [Category.{u, v} C] [MonoidalCategory C]
    (X S Y R : C) where
  /-- The internal state (residue) object. -/
  M : C
  /-- Forward map: input X to internal state M tensored with output Y. -/
  view : Hom X (tensorObj M Y)
  /-- Backward map: internal state M tensored with co-input R to co-output S. -/
  update : Hom (tensorObj M R) S

namespace Optic

variable {C : Type u} [Category.{u, v} C] [MonoidalCategory C]

/-- The identity optic on (X, S).

    Internal state is the tensor unit; view is the left-unitor inverse
    `X → 𝟙_⊗ ⊗ X`; update is the left unitor `𝟙_⊗ ⊗ S → S`. -/
def id (X S : C) : Optic X S X S where
  M := tensorUnit
  view := leftUnitorInv X
  update := leftUnitor S

/-- Composition of optics on representatives.

    Given f : Optic X S Y R and g : Optic Y R Z Q, the composite
    f ≫ₒ g : Optic X S Z Q has internal state `f.M ⊗ g.M` and:

      view : X → (f.M ⊗ g.M) ⊗ Z
        defined as  f.view  ≫  (𝟙_{f.M} ⊗ g.view)  ≫  associatorInv

      update : (f.M ⊗ g.M) ⊗ Q → S
        defined as  associator  ≫  (𝟙_{f.M} ⊗ g.update)  ≫  f.update    -/
def comp {X S Y R Z Q : C}
    (f : Optic X S Y R) (g : Optic Y R Z Q) : Optic X S Z Q where
  M := tensorObj f.M g.M
  view :=
    f.view
      ≫ tensorHom (𝟙 f.M) g.view
      ≫ associatorInv f.M g.M Z
  update :=
    associator f.M g.M Q
      ≫ tensorHom (𝟙 f.M) g.update
      ≫ f.update

scoped infixr:80 " ≫ₒ " => Optic.comp

end Optic

end CompCatTheory
