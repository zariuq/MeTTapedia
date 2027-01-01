module

public import Mettapedia.OSLF.Framework.ObserverDeclaredTyping

/-!
# Joint modal reconstruction for the source's declared equations

The fixed point defining the source theory is unrestricted. In particular
the presentation may have conditional or binding equations; an observer
does not enumerate their instances. This is a semantic characterization,
not an algorithm for finding representatives.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Framework.ObserverExtension.Scoped

open Mettapedia.OSLF.MeTTaIL
open Syntax Match MatchSpec Engine ContextualStep ReflectiveCanonical ReflectiveSubstitution
open ObserverReconstruction

open Substitution

namespace Mixed

variable {base : BasePremiseEvaluator} {lang : LanguageDef.Source} {cut : CollType}
  {p q : Pattern} {xs ys : List Pattern}

namespace Declared

open DerivedContexts
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.EquationSemantics (DerivedInstance AlgebraRule SortedAt)

variable {source : LanguageDef.Source} {env : RelationEnv}

open Mettapedia.GSLT.HigherOrderModal (Formula Holds Equivalent)

variable {free : FreeTypeContext} {i : Sorted.Context}
  {x y : State (At source free) i} {widths : List ℕ}

def model (base : BasePremiseEvaluator) (lang : LanguageDef.Source) (cut : CollType)
    (env : RelationEnv) (source : LanguageDef.Source) (free : FreeTypeContext) :=
  system base lang cut (theory env source) (At source free) (Sorted.access source free)

theorem characteristic (signature : Signature source)
    (coverage : Covers source lang cut widths) (frag : Fragment widths x.val) :
    ∃ φ : Formula (vocabulary Sorted.Context) (fun _ => Atom) i,
      ∀ y : State (At source free) i, Holds (model base lang cut env source free) φ y ↔
        ReferenceStep.Equivalent env source x.val.eraseBinderMetadata y.val.eraseBinderMetadata :=
  ((coverage.visible frag x.property.1).tree (signature.charts free) x.property).characteristic
    signature.inverts

theorem reconstruction (signature : Signature source)
    (coverage : Covers source lang cut widths) (frag : Fragment widths x.val) :
    ((model base lang cut env source free).Bisimilar i x y ↔
      ReferenceStep.Equivalent env source x.val.eraseBinderMetadata y.val.eraseBinderMetadata) ∧
    (Equivalent (model base lang cut env source free) i x y ↔
      ReferenceStep.Equivalent env source x.val.eraseBinderMetadata y.val.eraseBinderMetadata) := by
  have t := (coverage.visible frag x.property.1).tree (base := base) (E := theory env source)
    (signature.charts free) x.property
  exact ⟨t.bisimilar_iff signature.inverts,t.modal_iff signature.inverts⟩

theorem canonical_reconstruction (signature : Signature source)
    (coverage : Covers source lang cut widths) (frag : Fragment widths x.val)
    (left : x.val.hasCanonicalBinderMetadata = true)
    (right : y.val.hasCanonicalBinderMetadata = true) :
    (model base lang cut env source free).Bisimilar i x y ↔
      ReferenceStep.Equivalent env source x.val y.val := by
  have h := (reconstruction (base := base) (env := env) (x := x) (y := y) signature coverage frag).1
  rwa [Pattern.eraseBinderMetadata_eq_self_of_canonical left,
    Pattern.eraseBinderMetadata_eq_self_of_canonical right] at h

end Declared

end Mixed

end Mettapedia.OSLF.Framework.ObserverExtension.Scoped

