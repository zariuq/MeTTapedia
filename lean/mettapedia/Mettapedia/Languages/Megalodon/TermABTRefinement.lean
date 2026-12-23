module

meta import MeTTailCore.Tools.ReprMatchers
public import Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
public import Mettapedia.Languages.Megalodon.MathdataKernel

/-!
# Megalodon term-variable ABT refinement

Megalodon's `Tm` syntax contains two independent de Bruijn axes: term
variables and type variables.  CeTTa's current generic ABT engine operates on
one axis at a time.  This module therefore proves the exact lowering for the
term-variable axis: term variables become ABT indices, while type-variable
indices remain rigid structural data.  `TmLam` and `TmAll` bind in their body
field; type abstraction does not bind a term variable.

The resulting carrier is signature-indexed and distinct from `Tm`.  Its
decoder rejects an incorrect field-depth declaration, and its generic shift,
unused-binder removal, and scope check commute with the Mathdata kernel
operations.  Its substitution commutes with the kernel's for a replacement
without free type variables.  In general the kernel shifts the free type
variables of the replacement below a type binder, and an operation on the
term-variable axis alone cannot do this.  `SortedABTRefinement` has both axes
and describes the substitution for every replacement.
-/

@[expose] public section

namespace Mettapedia.Languages.Megalodon.TermABTRefinement

set_option autoImplicit false

open Mettapedia.Languages.Megalodon.MathdataKernel
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT

/-- Structural heads in the term-axis physical carrier. -/
inductive Head where
  | dataName (name : String)
  | dataNat (value : Nat)
  | typeVar
  | typeProp
  | typeBase
  | typeArr
  | typeAll
  | termNamed
  | termPrim
  | termApp
  | termLam
  | termImp
  | termAll
  | termTypeApp
  | termTypeLam
  | termTypeAll
derive_exposed_repr _root_.Mettapedia.Languages.Megalodon.TermABTRefinement.Head
deriving instance DecidableEq for Head

abbrev ABT := Term Head
abbrev ABTFields := Fields Head

/-- Per-field term-binder depths.  Type binders deliberately have depth zero
in this single-axis presentation. -/
def signature : Head → List Nat
  | .dataName _ | .dataNat _ | .typeProp => []
  | .typeVar | .typeBase | .typeAll | .termNamed | .termPrim |
      .termTypeLam | .termTypeAll => [0]
  | .typeArr | .termApp | .termImp | .termTypeApp => [0, 0]
  | .termLam | .termAll => [0, 1]

private def leaf (head : Head) : ABT := .node head .nil
private def one (head : Head) (depth : Nat) (field : ABT) : ABT :=
  .node head (.cons depth field .nil)
private def two (head : Head)
    (leftDepth : Nat) (left : ABT)
    (rightDepth : Nat) (right : ABT) : ABT :=
  .node head
    (.cons leftDepth left (.cons rightDepth right .nil))

@[simp] private theorem lift_leaf (cutoff amount : Nat) (head : Head) :
    Term.lift cutoff amount (Term.node head Fields.nil : ABT) = (Term.node head Fields.nil : ABT) := by
  simp [Term.lift, Term.Fields.lift]

@[simp] private theorem instantiateAt_leaf (depth : Nat)
    (replacement : ABT) (head : Head) :
    Term.instantiateAt depth replacement (Term.node head Fields.nil : ABT) = (Term.node head Fields.nil : ABT) := by
  simp [Term.instantiateAt, Term.Fields.instantiateAt]

@[simp] private theorem dropAt_leaf (cutoff : Nat) (head : Head) :
    Term.dropAt? cutoff (Term.node head Fields.nil : ABT) = some (Term.node head Fields.nil : ABT) := by
  simp [Term.dropAt?, Term.Fields.dropAt?]

@[simp] private theorem supportedAt_leaf (depth : Nat) (head : Head) :
    Term.supportedAt depth (Term.node head Fields.nil : ABT) = true := by
  simp [Term.supportedAt, Term.Fields.supportedAt]

local notation "abtLeaf" => (fun (head : Head) => (Term.node head Fields.nil : ABT))
local notation "abtOne" => (fun (head : Head) (binders : Nat) (field : ABT) =>
  (Term.node head (Fields.cons binders field Fields.nil) : ABT))
local notation "abtTwo" => (fun (head : Head) (leftBinders : Nat) (left : ABT)
    (rightBinders : Nat) (right : ABT) =>
  (Term.node head (Fields.cons leftBinders left (Fields.cons rightBinders right Fields.nil)) : ABT))

/-- Types are structural data for the term-variable axis. -/
def encodeType : Tp → ABT
  | .var index => abtOne .typeVar 0 (abtLeaf (.dataNat index))
  | .prop => abtLeaf .typeProp
  | .base index => abtOne .typeBase 0 (abtLeaf (.dataNat index))
  | .arr domain codomain =>
      abtTwo .typeArr 0 (encodeType domain) 0 (encodeType codomain)
  | .all body => abtOne .typeAll 0 (encodeType body)

/-- Lower Mathdata terms to the single-axis, field-indexed physical carrier. -/
def encode : Tm → ABT
  | .db index => .idx index
  | .named name => abtOne .termNamed 0 (abtLeaf (.dataName name))
  | .prim index => abtOne .termPrim 0 (abtLeaf (.dataNat index))
  | .app function argument =>
      abtTwo .termApp 0 (encode function) 0 (encode argument)
  | .lam type body =>
      abtTwo .termLam 0 (encodeType type) 1 (encode body)
  | .imp domain codomain =>
      abtTwo .termImp 0 (encode domain) 0 (encode codomain)
  | .all type body =>
      abtTwo .termAll 0 (encodeType type) 1 (encode body)
  | .typeApp function type =>
      abtTwo .termTypeApp 0 (encode function) 0 (encodeType type)
  | .typeLam body => abtOne .termTypeLam 0 (encode body)
  | .typeAll body => abtOne .termTypeAll 0 (encode body)

/-- Partial inverse for rigid type subtrees. -/
def decodeType? : ABT → Option Tp
  | .node .typeVar (.cons 0 (.node (.dataNat index) .nil) .nil) =>
      some (.var index)
  | .node .typeProp .nil => some .prop
  | .node .typeBase (.cons 0 (.node (.dataNat index) .nil) .nil) =>
      some (.base index)
  | .node .typeArr
      (.cons 0 domain (.cons 0 codomain .nil)) => do
      return .arr (← decodeType? domain) (← decodeType? codomain)
  | .node .typeAll (.cons 0 body .nil) =>
      return .all (← decodeType? body)
  | _ => none

/-- Partial inverse that rejects malformed or wrongly decorated term nodes. -/
def decode? : ABT → Option Tm
  | .idx index => some (.db index)
  | .node .termNamed
      (.cons 0 (.node (.dataName name) .nil) .nil) =>
      some (.named name)
  | .node .termPrim
      (.cons 0 (.node (.dataNat index) .nil) .nil) =>
      some (.prim index)
  | .node .termApp
      (.cons 0 function (.cons 0 argument .nil)) => do
      return .app (← decode? function) (← decode? argument)
  | .node .termLam
      (.cons 0 type (.cons 1 body .nil)) => do
      return .lam (← decodeType? type) (← decode? body)
  | .node .termImp
      (.cons 0 domain (.cons 0 codomain .nil)) => do
      return .imp (← decode? domain) (← decode? codomain)
  | .node .termAll
      (.cons 0 type (.cons 1 body .nil)) => do
      return .all (← decodeType? type) (← decode? body)
  | .node .termTypeApp
      (.cons 0 function (.cons 0 type .nil)) => do
      return .typeApp (← decode? function) (← decodeType? type)
  | .node .termTypeLam (.cons 0 body .nil) =>
      return .typeLam (← decode? body)
  | .node .termTypeAll (.cons 0 body .nil) =>
      return .typeAll (← decode? body)
  | _ => none

@[simp] theorem decodeType_encodeType (type : Tp) :
    decodeType? (encodeType type) = some type := by
  induction type with
  | var index => rfl
  | prop => rfl
  | base index => rfl
  | arr domain codomain domainHypothesis codomainHypothesis =>
      simp [encodeType, decodeType?, domainHypothesis,
        codomainHypothesis]
  | all body inductionHypothesis =>
      simp [encodeType, decodeType?, inductionHypothesis]

@[simp] theorem decode_encode (term : Tm) :
    decode? (encode term) = some term := by
  induction term with
  | db index => rfl
  | named name => rfl
  | prim index => rfl
  | app function argument functionHypothesis argumentHypothesis =>
      simp [encode, decode?, functionHypothesis, argumentHypothesis]
  | lam type body bodyHypothesis =>
      simp [encode, decode?, bodyHypothesis]
  | imp domain codomain domainHypothesis codomainHypothesis =>
      simp [encode, decode?, domainHypothesis, codomainHypothesis]
  | all type body bodyHypothesis =>
      simp [encode, decode?, bodyHypothesis]
  | typeApp function type functionHypothesis =>
      simp [encode, decode?, functionHypothesis]
  | typeLam body bodyHypothesis =>
      simp [encode, decode?, bodyHypothesis]
  | typeAll body bodyHypothesis =>
      simp [encode, decode?, bodyHypothesis]

theorem encode_injective : Function.Injective encode := by
  intro left right equality
  have decoded := congrArg decode? equality
  simpa using decoded

/-! ## Signature conformance -/

@[simp] theorem encodeType_conforms (type : Tp) :
    Term.conforms signature (encodeType type) = true := by
  induction type with
  | var index => rfl
  | prop => rfl
  | base index => rfl
  | arr domain codomain domainHypothesis codomainHypothesis =>
      simp [encodeType, signature, Term.conforms, Term.Fields.conforms,
        domainHypothesis, codomainHypothesis]
  | all body inductionHypothesis =>
      simp [encodeType, signature, Term.conforms, Term.Fields.conforms,
        inductionHypothesis]

@[simp] theorem encode_conforms (term : Tm) :
    Term.conforms signature (encode term) = true := by
  induction term with
  | db index => rfl
  | named name => rfl
  | prim index => rfl
  | app function argument functionHypothesis argumentHypothesis =>
      simp [encode, signature, Term.conforms, Term.Fields.conforms,
        functionHypothesis, argumentHypothesis]
  | lam type body bodyHypothesis =>
      simp [encode, signature, Term.conforms, Term.Fields.conforms,
        bodyHypothesis]
  | imp domain codomain domainHypothesis codomainHypothesis =>
      simp [encode, signature, Term.conforms, Term.Fields.conforms,
        domainHypothesis, codomainHypothesis]
  | all type body bodyHypothesis =>
      simp [encode, signature, Term.conforms, Term.Fields.conforms,
        bodyHypothesis]
  | typeApp function type functionHypothesis =>
      simp [encode, signature, Term.conforms, Term.Fields.conforms,
        functionHypothesis]
  | typeLam body bodyHypothesis =>
      simp [encode, signature, Term.conforms, Term.Fields.conforms,
        bodyHypothesis]
  | typeAll body bodyHypothesis =>
      simp [encode, signature, Term.conforms, Term.Fields.conforms,
        bodyHypothesis]

/-! ## Shift refinement -/

@[simp] theorem lift_encodeType (cutoff amount : Nat) (type : Tp) :
    Term.lift cutoff amount (encodeType type) = encodeType type := by
  induction type with
  | var index => rfl
  | prop => rfl
  | base index => rfl
  | arr domain codomain domainHypothesis codomainHypothesis =>
      simp [encodeType, Term.lift, Term.Fields.lift,
        domainHypothesis, codomainHypothesis]
  | all body inductionHypothesis =>
      simp [encodeType, Term.lift, Term.Fields.lift,
        inductionHypothesis]

/-- Generic physical shifting computes Mathdata term shifting exactly. -/
theorem encode_shift (cutoff amount : Nat) (term : Tm) :
    encode (Tm.shift cutoff amount term) =
      Term.lift cutoff amount (encode term) := by
  induction term generalizing cutoff with
  | db index =>
      by_cases below : index < cutoff <;>
        simp [Tm.shift, encode, Term.lift, below]
  | named name =>
      simp [Tm.shift, encode, Term.lift, Term.Fields.lift]
  | prim index =>
      simp [Tm.shift, encode, Term.lift, Term.Fields.lift]
  | app function argument functionHypothesis argumentHypothesis =>
      simp [Tm.shift, encode, Term.lift, Term.Fields.lift,
        functionHypothesis, argumentHypothesis]
  | lam type body bodyHypothesis =>
      simp [Tm.shift, encode, Term.lift, Term.Fields.lift,
        bodyHypothesis, lift_encodeType]
  | imp domain codomain domainHypothesis codomainHypothesis =>
      simp [Tm.shift, encode, Term.lift, Term.Fields.lift,
        domainHypothesis, codomainHypothesis]
  | all type body bodyHypothesis =>
      simp [Tm.shift, encode, Term.lift, Term.Fields.lift,
        bodyHypothesis, lift_encodeType]
  | typeApp function type functionHypothesis =>
      simp [Tm.shift, encode, Term.lift, Term.Fields.lift,
        functionHypothesis, lift_encodeType]
  | typeLam body bodyHypothesis =>
      simp [Tm.shift, encode, Term.lift, Term.Fields.lift,
        bodyHypothesis]
  | typeAll body bodyHypothesis =>
      simp [Tm.shift, encode, Term.lift, Term.Fields.lift,
        bodyHypothesis]

/-! ## Substitution refinement -/

@[simp] theorem instantiateAt_encodeType (depth : Nat)
    (replacement : ABT) (type : Tp) :
    Term.instantiateAt depth replacement (encodeType type) =
      encodeType type := by
  induction type with
  | var index => rfl
  | prop => rfl
  | base index => rfl
  | arr domain codomain domainHypothesis codomainHypothesis =>
      simp [encodeType, Term.instantiateAt,
        Term.Fields.instantiateAt,
        domainHypothesis, codomainHypothesis]
  | all body inductionHypothesis =>
      simp [encodeType, Term.instantiateAt,
        Term.Fields.instantiateAt,
        inductionHypothesis]

/-- Generic physical substitution computes the Mathdata term substitution, for
a replacement that a shift of the type variables leaves as it is, that is,
one without free type variables. -/
theorem encode_instantiateAt (depth : Nat) {replacement : Tm}
    (closed : Tm.typeShift 0 1 replacement = replacement) (body : Tm) :
    encode (Tm.instantiateAt depth replacement body) =
      Term.instantiateAt depth (encode replacement) (encode body) := by
  induction body generalizing depth with
  | db index =>
      by_cases below : index < depth
      · simp [Tm.instantiateAt, encode, Term.instantiateAt, below]
      · by_cases equal : index = depth <;>
          simp [Tm.instantiateAt, encode, Term.instantiateAt, below, equal,
            ← encode_shift]
  | named name =>
      simp [Tm.instantiateAt, encode, Term.instantiateAt,
        Term.Fields.instantiateAt]
  | prim index =>
      simp [Tm.instantiateAt, encode, Term.instantiateAt,
        Term.Fields.instantiateAt]
  | app function argument functionHypothesis argumentHypothesis =>
      simp [Tm.instantiateAt, encode, Term.instantiateAt,
        Term.Fields.instantiateAt, functionHypothesis, argumentHypothesis]
  | lam type body bodyHypothesis =>
      simp [Tm.instantiateAt, encode, Term.instantiateAt,
        Term.Fields.instantiateAt, bodyHypothesis,
        instantiateAt_encodeType]
  | imp domain codomain domainHypothesis codomainHypothesis =>
      simp [Tm.instantiateAt, encode, Term.instantiateAt,
        Term.Fields.instantiateAt, domainHypothesis, codomainHypothesis]
  | all type body bodyHypothesis =>
      simp [Tm.instantiateAt, encode, Term.instantiateAt,
        Term.Fields.instantiateAt, bodyHypothesis,
        instantiateAt_encodeType]
  | typeApp function type functionHypothesis =>
      simp [Tm.instantiateAt, encode, Term.instantiateAt,
        Term.Fields.instantiateAt, functionHypothesis,
        instantiateAt_encodeType]
  | typeLam body bodyHypothesis =>
      simp [Tm.instantiateAt, closed, encode, Term.instantiateAt,
        Term.Fields.instantiateAt, bodyHypothesis]
  | typeAll body bodyHypothesis =>
      simp [Tm.instantiateAt, closed, encode, Term.instantiateAt,
        Term.Fields.instantiateAt, bodyHypothesis]

theorem encode_instantiate {replacement : Tm}
    (closed : Tm.typeShift 0 1 replacement = replacement) (body : Tm) :
    encode (Tm.instantiate replacement body) =
      Term.instantiate (encode replacement) (encode body) :=
  encode_instantiateAt 0 closed body

/-! ## Unused-binder refinement -/

@[simp] theorem dropAt_encodeType (cutoff : Nat) (type : Tp) :
    Term.dropAt? cutoff (encodeType type) = some (encodeType type) := by
  induction type with
  | var index => rfl
  | prop => rfl
  | base index => rfl
  | arr domain codomain domainHypothesis codomainHypothesis =>
      simp [encodeType, Term.dropAt?, Term.Fields.dropAt?,
        domainHypothesis, codomainHypothesis]
  | all body inductionHypothesis =>
      simp [encodeType, Term.dropAt?, Term.Fields.dropAt?,
        inductionHypothesis]

/-- Generic unused-binder removal computes Mathdata removal exactly. -/
theorem encode_dropAt? (cutoff : Nat) (body : Tm) :
    (Tm.dropAt? cutoff body).map encode =
      Term.dropAt? cutoff (encode body) := by
  induction body generalizing cutoff with
  | db index =>
      by_cases below : index < cutoff
      · simp [Tm.dropAt?, encode, Term.dropAt?, below]
      · by_cases equal : index = cutoff <;>
          simp [Tm.dropAt?, encode, Term.dropAt?, below, equal]
  | named name =>
      simp [Tm.dropAt?, encode, Term.dropAt?, Term.Fields.dropAt?]
  | prim index =>
      simp [Tm.dropAt?, encode, Term.dropAt?, Term.Fields.dropAt?]
  | app function argument functionHypothesis argumentHypothesis =>
      simp [Tm.dropAt?, encode, Term.dropAt?, Term.Fields.dropAt?,
        ← functionHypothesis, ← argumentHypothesis,
        Option.map_eq_bind, Option.bind_assoc]
  | lam type body bodyHypothesis =>
      simp [Tm.dropAt?, encode, Term.dropAt?, Term.Fields.dropAt?,
        dropAt_encodeType, ← bodyHypothesis,
        Option.map_eq_bind, Option.bind_assoc]
  | imp domain codomain domainHypothesis codomainHypothesis =>
      simp [Tm.dropAt?, encode, Term.dropAt?, Term.Fields.dropAt?,
        ← domainHypothesis, ← codomainHypothesis,
        Option.map_eq_bind, Option.bind_assoc]
  | all type body bodyHypothesis =>
      simp [Tm.dropAt?, encode, Term.dropAt?, Term.Fields.dropAt?,
        dropAt_encodeType, ← bodyHypothesis,
        Option.map_eq_bind, Option.bind_assoc]
  | typeApp function type functionHypothesis =>
      simp [Tm.dropAt?, encode, Term.dropAt?, Term.Fields.dropAt?,
        ← functionHypothesis, dropAt_encodeType,
        Option.map_eq_bind, Option.bind_assoc]
  | typeLam body bodyHypothesis =>
      simp [Tm.dropAt?, encode, Term.dropAt?, Term.Fields.dropAt?,
        ← bodyHypothesis, Option.map_eq_bind, Option.bind_assoc]
  | typeAll body bodyHypothesis =>
      simp [Tm.dropAt?, encode, Term.dropAt?, Term.Fields.dropAt?,
        ← bodyHypothesis, Option.map_eq_bind, Option.bind_assoc]

/-! ## Scope refinement -/

@[simp] theorem supportedAt_encodeType (depth : Nat) (type : Tp) :
    Term.supportedAt depth (encodeType type) = true := by
  induction type with
  | var index => simp [encodeType, Term.supportedAt,
      Term.Fields.supportedAt]
  | prop => simp [encodeType]
  | base index => simp [encodeType, Term.supportedAt,
      Term.Fields.supportedAt]
  | arr domain codomain domainHypothesis codomainHypothesis =>
      simp [encodeType, Term.supportedAt, Term.Fields.supportedAt,
        domainHypothesis, codomainHypothesis]
  | all body inductionHypothesis =>
      simp [encodeType, Term.supportedAt, Term.Fields.supportedAt,
        inductionHypothesis]

/-- Exact term-variable scope predicate for Mathdata terms. -/
def supportedAt (depth : Nat) : Tm → Bool
  | .db index => decide (index < depth)
  | .named _ | .prim _ => true
  | .app function argument | .imp function argument =>
      supportedAt depth function && supportedAt depth argument
  | .lam _ body | .all _ body => supportedAt (depth + 1) body
  | .typeApp function _ => supportedAt depth function
  | .typeLam body | .typeAll body => supportedAt depth body

/-- The physical scope checker recognizes exactly the Mathdata term support
predicate. -/
theorem supportedAt_encode (depth : Nat) (term : Tm) :
    Term.supportedAt depth (encode term) = supportedAt depth term := by
  induction term generalizing depth with
  | db index => rfl
  | named name => rfl
  | prim index => rfl
  | app function argument functionHypothesis argumentHypothesis =>
      simp [encode, Term.supportedAt, Term.Fields.supportedAt,
        supportedAt, functionHypothesis, argumentHypothesis]
  | lam type body bodyHypothesis =>
      simp [encode, Term.supportedAt, Term.Fields.supportedAt,
        supportedAt, bodyHypothesis]
  | imp domain codomain domainHypothesis codomainHypothesis =>
      simp [encode, Term.supportedAt, Term.Fields.supportedAt,
        supportedAt, domainHypothesis, codomainHypothesis]
  | all type body bodyHypothesis =>
      simp [encode, Term.supportedAt, Term.Fields.supportedAt,
        supportedAt, bodyHypothesis]
  | typeApp function type functionHypothesis =>
      simp [encode, Term.supportedAt, Term.Fields.supportedAt,
        supportedAt, functionHypothesis]
  | typeLam body bodyHypothesis =>
      simp [encode, Term.supportedAt, Term.Fields.supportedAt,
        supportedAt, bodyHypothesis]
  | typeAll body bodyHypothesis =>
      simp [encode, Term.supportedAt, Term.Fields.supportedAt,
        supportedAt, bodyHypothesis]

/-! ## Positive and negative canaries -/

def closedUniversal : Tm := .all .prop (.db 0)

theorem closedUniversal_supported :
    Term.supportedAt 0 (encode closedUniversal) = true := by
  rfl

def wrongUniversalDepth : ABT :=
  abtTwo .termAll 0 (encodeType .prop) 0 (.idx 0)

/-- A body field that forgets the universal binder is rejected by decoding. -/
theorem wrongUniversalDepth_rejected :
    decode? wrongUniversalDepth = none := by
  rfl

/-- The same defect is independently rejected by signature conformance. -/
theorem wrongUniversalDepth_nonconforming :
    Term.conforms signature wrongUniversalDepth = false := by
  rfl

/-- Substitution beneath a universal binder is capture-avoiding. -/
theorem universal_substitution_canary :
    Tm.instantiate (.named "witness")
        (.all .prop (.db 1)) =
      .all .prop (.named "witness") := by
  rfl

/-- For a replacement with a free type variable the two substitutions differ
below a type binder: the kernel's shifts the type variable, and the one of this
carrier leaves it where the binder captures it. -/
theorem free_type_variable_separates :
    let replacement : Tm := .lam (.var 0) (.db 0)
    encode (Tm.instantiate replacement (.typeLam (.db 0))) =
        encode (.typeLam (.lam (.var 1) (.db 0))) ∧
      Term.instantiate (encode replacement) (encode (.typeLam (.db 0))) =
        encode (.typeLam (.lam (.var 0) (.db 0))) :=
  ⟨rfl, rfl⟩

end Mettapedia.Languages.Megalodon.TermABTRefinement
