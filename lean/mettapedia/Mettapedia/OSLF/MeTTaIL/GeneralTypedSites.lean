module

public import Mettapedia.GSLT.LanguageDef.WellSortedChecker
public import Mettapedia.OSLF.MeTTaIL.OccurrenceZipperAddress

/-!
# Operational permissions and typed occurrence data

Reduction permissions are finite authored data. They are independent of the
vocabulary used to check formulas, queries or source terms. Occurrence data
retains the actual zipper, child address, complete local binder context and
all grammar choices along the typing descent.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.GeneralTypedSites

open _root_.Mettapedia.OSLF.MeTTaIL.Syntax DerivedContexts
open Mettapedia.GSLT.LanguageDef.WellSorted

structure OperationalPermissions where
  enabled : Bool := true
  allConstructorArguments : Bool := false
  constructorArguments : List (String × Nat) := []
  underLambda : Bool := false
  underMultiLambda : Bool := false
  collectionKinds : List CollType := []
  deriving DecidableEq, Repr

def OperationalPermissions.permitsArgument (permissions : OperationalPermissions)
    (constructor : String) (index : Nat) : Bool :=
  permissions.allConstructorArguments || decide ((constructor, index) ∈ permissions.constructorArguments)

theorem permitsArgument_spec (permissions : OperationalPermissions)
    (constructor : String) (index : Nat) :
    permissions.permitsArgument constructor index = true ↔
      permissions.allConstructorArguments = true ∨
        (constructor, index) ∈ permissions.constructorArguments := by
  simp [OperationalPermissions.permitsArgument]

def OperationalPermissions.all : OperationalPermissions where
  allConstructorArguments := true
  underLambda := true
  underMultiLambda := true
  collectionKinds := [.vec, .hashBag, .hashSet]

def OperationalPermissions.rootOnly : OperationalPermissions := {}

def OperationalPermissions.stopped : OperationalPermissions := { enabled := false }

/-- Check the separately declared reduction policy on one structural path.
This grants no permission to an explicit-substitution frame. -/
def OperationalPermissions.permitsContext (permissions : OperationalPermissions) :
    OneHoleContext → Bool
  | .hole => permissions.enabled
  | .apply constructor before inner _ =>
      permissions.permitsArgument constructor before.length && permissions.permitsContext inner
  | .lambda _ inner => permissions.underLambda && permissions.permitsContext inner
  | .multiLambda _ _ inner => permissions.underMultiLambda && permissions.permitsContext inner
  | .collection kind _ inner _ rest =>
      decide (kind ∈ permissions.collectionKinds) && rest.isNone && permissions.permitsContext inner
  | .substBody _ _ | .substReplacement _ _ => false

/-- The ordinary child address represented by the existing zipper. -/
def contextAddress : OneHoleContext → List Nat
  | .hole => []
  | .apply _ before inner _ => before.length :: contextAddress inner
  | .lambda _ inner => 0 :: contextAddress inner
  | .multiLambda _ _ inner => 0 :: contextAddress inner
  | .substBody inner _ => 0 :: contextAddress inner
  | .substReplacement _ inner => 1 :: contextAddress inner
  | .collection _ before inner _ _ => before.length :: contextAddress inner

/-- Relevant typing alternatives are recorded by actual declaration position,
not resolved by the first successful declaration with a matching label. -/
inductive TypingFrame where
  | application (declaration argumentIndex : Nat)
  | lambda (domain : TypeExpr)
  | multiLambda (arity : Nat) (domain : TypeExpr)
  | directCollection (kind : CollType)
  | authoredCollection (declaration : Nat)
  deriving DecidableEq, Repr

namespace CollectionCarrier

/-- The declaration at a collection root, or the collection type itself. -/
def Declares (grammar : List GrammarRule) (kind : CollType) (type : TypeExpr)
    (frame : TypingFrame) (element : TypeExpr) : Prop :=
  match frame with
  | .directCollection actual => actual = kind ∧ type = .collection kind element
  | .authoredCollection index =>
      ∃ rule parameter, grammar[index]? = some rule ∧ type = .base rule.category ∧
        rule.bareParams = [.simple parameter (.collection kind element)]
  | _ => False

/-- Read the element type of a particular collection carrier. -/
def elementType? (grammar : List GrammarRule) (kind : CollType) (type : TypeExpr) :
    TypingFrame → Option TypeExpr
  | .directCollection actual =>
      match type with
      | .collection typed element => if actual = kind ∧ typed = kind then some element else none
      | _ => none
  | .authoredCollection index =>
      grammar[index]?.bind fun rule => bareCollectionElementType? rule kind type
  | _ => none

theorem elementType?_eq_some_iff {grammar : List GrammarRule} {kind : CollType} {type : TypeExpr}
    {frame : TypingFrame} {element : TypeExpr} :
    elementType? grammar kind type frame = some element ↔ Declares grammar kind type frame element := by
  cases frame with
  | directCollection actual =>
      cases type <;> simp [elementType?, Declares, and_assoc]
  | authoredCollection index =>
      simp only [elementType?, Declares, Option.bind_eq_some_iff, bareCollectionElementType?_eq_some_iff]
      aesop
  | application | lambda | multiLambda => simp [elementType?, Declares]

/-- Enumerate collection carriers by position in the grammar. -/
def declarations (grammar : List GrammarRule) (kind : CollType) (type : TypeExpr) :
    List (TypingFrame × TypeExpr) :=
  ((elementType? grammar kind type (.directCollection kind)).toList.map
    (TypingFrame.directCollection kind, ·)) ++
  grammar.zipIdx.filterMap fun (rule, index) =>
    (bareCollectionElementType? rule kind type).map (.authoredCollection index, ·)

theorem mem_declarations {grammar : List GrammarRule} {kind : CollType} {type : TypeExpr}
    {frame : TypingFrame} {element : TypeExpr} :
    (frame, element) ∈ declarations grammar kind type ↔ Declares grammar kind type frame element := by
  simp only [declarations, List.mem_append, List.mem_map, Option.mem_toList,
    elementType?_eq_some_iff, List.mem_filterMap, Prod.exists, Option.map_eq_some_iff,
    Prod.mk.injEq, List.mk_mem_zipIdx_iff_getElem?, bareCollectionElementType?_eq_some_iff]
  cases frame <;> simp [Declares]
  aesop

end CollectionCarrier

structure SiteData where
  address : List Nat
  context : OneHoleContext
  focus : Pattern
  focusBound : List TypeExpr
  focusType : TypeExpr
  typingFrames : List TypingFrame
  deriving DecidableEq, Repr

namespace SiteData

def here (bound : List TypeExpr) (expected : TypeExpr) (source : Pattern) : SiteData where
  address := []
  context := .hole
  focus := source
  focusBound := bound
  focusType := expected
  typingFrames := []

def wrapApplication (declaration : Nat) (constructor : String)
    (arguments : List Pattern) (index : Nat) (inner : SiteData) : SiteData :=
  { inner with
    address := index :: inner.address
    context := .apply constructor (arguments.take index) inner.context (arguments.drop (index + 1))
    typingFrames := .application declaration index :: inner.typingFrames }

def wrapLambda (binder : Option String) (domain : TypeExpr) (inner : SiteData) : SiteData :=
  { inner with
    address := 0 :: inner.address
    context := .lambda binder inner.context
    typingFrames := .lambda domain :: inner.typingFrames }

def wrapMultiLambda (arity : Nat) (binders : List String) (domain : TypeExpr)
    (inner : SiteData) : SiteData :=
  { inner with
    address := 0 :: inner.address
    context := .multiLambda arity binders inner.context
    typingFrames := .multiLambda arity domain :: inner.typingFrames }

def wrapCollection (origin : TypingFrame) (kind : CollType) (elements : List Pattern)
    (index : Nat) (inner : SiteData) : SiteData :=
  { inner with
    address := index :: inner.address
    context := .collection kind (elements.take index) inner.context (elements.drop (index + 1)) none
    typingFrames := origin :: inner.typingFrames }

end SiteData

end Mettapedia.OSLF.MeTTaIL.GeneralTypedSites
