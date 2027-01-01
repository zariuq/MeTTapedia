module

public import Mettapedia.OSLF.MeTTaIL.CollectionLaws

/-! # Representation of collections with shared carriers -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource

open Mettapedia.OSLF.MeTTaIL.Syntax

/-- The parameter carrier, independently of whether its constructor label
is retained in the target representation. -/
def collectionParameterKind (rule : GrammarRule) : Option CollType :=
  match rule.params with
  | [.simple _ (.collection kind _)] => some kind
  | _ => none

/-- The normalizer selects collection laws by kind only when the language
has one constructor of that kind. Extraction must use the same boundary:
otherwise deleting a source equation would leave no law implementing it. -/
def uniqueCollectionKind (language : LanguageDef.Source) (rule : GrammarRule) : Bool :=
  match Mettapedia.OSLF.MeTTaIL.CollectionLaws.bareKind rule with
  | none => false
  | some kind =>
      (language.terms.filter fun other =>
        Mettapedia.OSLF.MeTTaIL.CollectionLaws.bareKind other == some kind).length == 1

/-- New representation protection applies to pending extraction from an
actual binary source origin. Existing algebra metadata retains its current
representation until a representation-aware law certificate is supplied. -/
def collectionAlgebraCandidate (rule : GrammarRule) (binaryLabels : List String) : Bool :=
  binaryLabels.contains rule.label && rule.algebra?.isNone

/-- A collection kind used in another constructor parameter also has a data
role. The recursive type traversal includes nested collections and binder
and arrow slots, independently of the other constructor's arity. -/
def otherCollectionParameter (language : LanguageDef.Source) (rule : GrammarRule)
    (kind : CollType) : Bool :=
  language.terms.any fun other =>
    other.label != rule.label &&
      other.params.any (fun parameter => parameter.typeExpr.mentionsCollection kind)

/-- Sharing a carrier does not identify declared operations or turn data
collections into algebra occurrences. Retain a pending binary algebra's label when another constructor exposes that
carrier as data. Existing declared profiles retain the prior shared-operation
protection. The equations of pending extraction remain
available to the ordinary equation machinery. This finite guard does not
certify reflection for arbitrary root values or free-variable types. -/
def retainSharedCollectionLabels (language : LanguageDef.Source) (binaryLabels : List String := []) : LanguageDef.Source :=
  { language with terms := language.terms.map fun rule =>
      match collectionParameterKind rule with
      | none => rule
      | some kind =>
          if language.terms.any (fun other =>
              other.label != rule.label && collectionParameterKind other == some kind) ||
              (collectionAlgebraCandidate rule binaryLabels &&
                otherCollectionParameter language rule kind) then
            { rule with collectionRepresentation := .wrapped }
          else rule }

end Mettapedia.GSLT.LanguageDef.ModuleSource
