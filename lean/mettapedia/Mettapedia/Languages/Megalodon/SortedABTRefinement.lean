module

meta import MeTTailCore.Tools.ReprMatchers
meta import MeTTailCore.Tools.EnumIndex
public import Mettapedia.GSLT.LanguageDef.SortedABTSubstitution
public import Mettapedia.Languages.Megalodon.MathdataKernel
public import Mathlib.Tactic.SplitIfs

/-!
# Megalodon two-sorted ABT refinement

Megalodon terms have independent term-variable and type-variable de Bruijn
axes.  This module lowers both axes to the generic sorted ABT carrier.  Term
and type binders are retained as different field-signature entries, so their
variable axes remain distinct in the physical encoding.

The lowering has a partial inverse, exact signature conformance, and
commuting theorems for lift, substitution, unused-binder removal, and scope
checking on both axes. A term that is put for a term variable can have free
type variables, so term substitution is the simultaneous substitution of the
generic carrier, which weakens a replacement along every axis that a binder
binds (`encode_instantiateAt`). A type has no free term variables, and for type
substitution the operation on one axis suffices. These equalities concern the
Lean Mathdata operations, not the external source checker.
-/

@[expose] public section

namespace Mettapedia.Languages.Megalodon.SortedABTRefinement

set_option autoImplicit false

open Mettapedia.Languages.Megalodon.MathdataKernel
open Mettapedia.GSLT.LanguageDef.SortedSignatureIndexedABT

/-- The two independent locally bound variable families in Mathdata. -/
inductive VarSort where
  | type
  | term
derive_exposed_repr _root_.Mettapedia.Languages.Megalodon.SortedABTRefinement.VarSort
derive_enum_index _root_.Mettapedia.Languages.Megalodon.SortedABTRefinement.VarSort

/-- Structural heads in the sorted physical carrier. -/
inductive Head where
  | dataName (name : String)
  | dataNat (value : Nat)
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
derive_exposed_repr _root_.Mettapedia.Languages.Megalodon.SortedABTRefinement.Head
deriving instance DecidableEq for _root_.Mettapedia.Languages.Megalodon.SortedABTRefinement.Head

abbrev ABT := Term VarSort Head
abbrev ABTFields := Fields VarSort Head

/-- Exact per-field binder-sort signature. -/
def signature : Head → List (List VarSort)
  | .dataName _ | .dataNat _ | .typeProp => []
  | .typeBase | .termNamed | .termPrim => [[]]
  | .typeArr | .termApp | .termImp | .termTypeApp => [[], []]
  | .typeAll => [[.type]]
  | .termLam | .termAll => [[], [.term]]
  | .termTypeLam | .termTypeAll => [[.type]]

private def leaf (head : Head) : ABT := .node head .nil

private def one (head : Head) (binders : List VarSort) (field : ABT) : ABT :=
  .node head (.cons binders field .nil)

private def two (head : Head)
    (leftBinders : List VarSort) (left : ABT)
    (rightBinders : List VarSort) (right : ABT) : ABT :=
  .node head
    (.cons leftBinders left (.cons rightBinders right .nil))

@[simp] private theorem lift_leaf (target : VarSort) (cutoff amount : Nat)
    (head : Head) :
    Term.lift target cutoff amount (Term.node head Fields.nil : ABT) = (Term.node head Fields.nil : ABT) := by
  simp [Term.lift, Term.Fields.lift]

@[simp] private theorem instantiateAt_leaf (target : VarSort) (depth : Nat)
    (replacement : ABT) (head : Head) :
    Term.instantiateAt target depth replacement (Term.node head Fields.nil : ABT) = (Term.node head Fields.nil : ABT) := by
  simp [Term.instantiateAt, Term.Fields.instantiateAt]

@[simp] private theorem dropAt_leaf (target : VarSort) (cutoff : Nat)
    (head : Head) :
    Term.dropAt? target cutoff (Term.node head Fields.nil : ABT) = some (Term.node head Fields.nil : ABT) := by
  simp [Term.dropAt?, Term.Fields.dropAt?]

@[simp] private theorem supportedAt_leaf (depth : VarSort → Nat)
    (head : Head) :
    Term.supportedAt depth (Term.node head Fields.nil : ABT) = true := by
  simp [Term.supportedAt, Term.Fields.supportedAt]

/-! ## Exact lowering and decoding -/

local notation "abtLeaf" => (fun (head : Head) => (Term.node head Fields.nil : ABT))
local notation "abtOne" => (fun (head : Head) (binders : List VarSort) (field : ABT) =>
  (Term.node head (Fields.cons binders field Fields.nil) : ABT))
local notation "abtTwo" => (fun (head : Head) (leftBinders : List VarSort) (left : ABT)
    (rightBinders : List VarSort) (right : ABT) =>
  (Term.node head (Fields.cons leftBinders left (Fields.cons rightBinders right Fields.nil)) : ABT))

def encodeType : Tp → ABT
  | .var index => .idx .type index
  | .prop => abtLeaf .typeProp
  | .base index => abtOne .typeBase [] (abtLeaf (.dataNat index))
  | .arr domain codomain =>
      abtTwo .typeArr [] (encodeType domain) [] (encodeType codomain)
  | .all body => abtOne .typeAll [.type] (encodeType body)

def encode : Tm → ABT
  | .db index => .idx .term index
  | .named name => abtOne .termNamed [] (abtLeaf (.dataName name))
  | .prim index => abtOne .termPrim [] (abtLeaf (.dataNat index))
  | .app function argument =>
      abtTwo .termApp [] (encode function) [] (encode argument)
  | .lam type body =>
      abtTwo .termLam [] (encodeType type) [.term] (encode body)
  | .imp domain codomain =>
      abtTwo .termImp [] (encode domain) [] (encode codomain)
  | .all type body =>
      abtTwo .termAll [] (encodeType type) [.term] (encode body)
  | .typeApp function type =>
      abtTwo .termTypeApp [] (encode function) [] (encodeType type)
  | .typeLam body => abtOne .termTypeLam [.type] (encode body)
  | .typeAll body => abtOne .termTypeAll [.type] (encode body)

def decodeType? : ABT → Option Tp
  | .idx .type index => some (.var index)
  | .node .typeProp .nil => some .prop
  | .node .typeBase (.cons [] (.node (.dataNat index) .nil) .nil) =>
      some (.base index)
  | .node .typeArr (.cons [] domain (.cons [] codomain .nil)) => do
      return .arr (← decodeType? domain) (← decodeType? codomain)
  | .node .typeAll (.cons [.type] body .nil) =>
      return .all (← decodeType? body)
  | _ => none

def decode? : ABT → Option Tm
  | .idx .term index => some (.db index)
  | .node .termNamed
      (.cons [] (.node (.dataName name) .nil) .nil) =>
      some (.named name)
  | .node .termPrim
      (.cons [] (.node (.dataNat index) .nil) .nil) =>
      some (.prim index)
  | .node .termApp (.cons [] function (.cons [] argument .nil)) => do
      return .app (← decode? function) (← decode? argument)
  | .node .termLam
      (.cons [] type (.cons [.term] body .nil)) => do
      return .lam (← decodeType? type) (← decode? body)
  | .node .termImp (.cons [] domain (.cons [] codomain .nil)) => do
      return .imp (← decode? domain) (← decode? codomain)
  | .node .termAll
      (.cons [] type (.cons [.term] body .nil)) => do
      return .all (← decodeType? type) (← decode? body)
  | .node .termTypeApp
      (.cons [] function (.cons [] type .nil)) => do
      return .typeApp (← decode? function) (← decodeType? type)
  | .node .termTypeLam (.cons [.type] body .nil) =>
      return .typeLam (← decode? body)
  | .node .termTypeAll (.cons [.type] body .nil) =>
      return .typeAll (← decode? body)
  | _ => none

@[simp] theorem decodeType_encodeType (type : Tp) :
    decodeType? (encodeType type) = some type := by
  induction type with
  | var index => rfl
  | prop => rfl
  | base index => rfl
  | arr domain codomain domainHypothesis codomainHypothesis =>
      simp [encodeType, two, decodeType?, domainHypothesis,
        codomainHypothesis]
  | all body inductionHypothesis =>
      simp [encodeType, one, decodeType?, inductionHypothesis]

@[simp] theorem decode_encode (term : Tm) :
    decode? (encode term) = some term := by
  induction term with
  | db index => rfl
  | named name => rfl
  | prim index => rfl
  | app function argument functionHypothesis argumentHypothesis =>
      simp [encode, two, decode?, functionHypothesis, argumentHypothesis]
  | lam type body bodyHypothesis =>
      simp [encode, two, decode?, bodyHypothesis]
  | imp domain codomain domainHypothesis codomainHypothesis =>
      simp [encode, two, decode?, domainHypothesis, codomainHypothesis]
  | all type body bodyHypothesis =>
      simp [encode, two, decode?, bodyHypothesis]
  | typeApp function type functionHypothesis =>
      simp [encode, two, decode?, functionHypothesis]
  | typeLam body bodyHypothesis =>
      simp [encode, one, decode?, bodyHypothesis]
  | typeAll body bodyHypothesis =>
      simp [encode, one, decode?, bodyHypothesis]

theorem encodeType_injective : Function.Injective encodeType := by
  intro left right equality
  have decoded := congrArg decodeType? equality
  simpa using decoded

theorem encode_injective : Function.Injective encode := by
  intro left right equality
  have decoded := congrArg decode? equality
  simpa using decoded

/-! ## Exact signature conformance -/

@[simp] theorem encodeType_conforms (type : Tp) :
    Term.conforms signature (encodeType type) = true := by
  induction type with
  | var index => rfl
  | prop => rfl
  | base index => rfl
  | arr domain codomain domainHypothesis codomainHypothesis =>
      simp [encodeType, two, signature, Term.conforms,
        Term.Fields.conforms, domainHypothesis, codomainHypothesis]
  | all body inductionHypothesis =>
      simp [encodeType, one, signature, Term.conforms,
        Term.Fields.conforms, inductionHypothesis]

@[simp] theorem encode_conforms (term : Tm) :
    Term.conforms signature (encode term) = true := by
  induction term with
  | db index => rfl
  | named name => rfl
  | prim index => rfl
  | app function argument functionHypothesis argumentHypothesis =>
      simp [encode, two, signature, Term.conforms, Term.Fields.conforms,
        functionHypothesis, argumentHypothesis]
  | lam type body bodyHypothesis =>
      simp [encode, two, signature, Term.conforms, Term.Fields.conforms,
        bodyHypothesis]
  | imp domain codomain domainHypothesis codomainHypothesis =>
      simp [encode, two, signature, Term.conforms, Term.Fields.conforms,
        domainHypothesis, codomainHypothesis]
  | all type body bodyHypothesis =>
      simp [encode, two, signature, Term.conforms, Term.Fields.conforms,
        bodyHypothesis]
  | typeApp function type functionHypothesis =>
      simp [encode, two, signature, Term.conforms, Term.Fields.conforms,
        functionHypothesis]
  | typeLam body bodyHypothesis =>
      simp [encode, one, signature, Term.conforms, Term.Fields.conforms,
        bodyHypothesis]
  | typeAll body bodyHypothesis =>
      simp [encode, one, signature, Term.conforms, Term.Fields.conforms,
        bodyHypothesis]

/-! ## Both lift axes -/

@[simp] theorem termLift_encodeType (cutoff amount : Nat) (type : Tp) :
    Term.lift .term cutoff amount (encodeType type) = encodeType type := by
  induction type with
  | var index => rfl
  | prop => rfl
  | base index => rfl
  | arr domain codomain domainHypothesis codomainHypothesis =>
      simp [encodeType, two, Term.lift, Term.Fields.lift,
        domainHypothesis, codomainHypothesis]
  | all body inductionHypothesis =>
      simp [encodeType, one, Term.lift, Term.Fields.lift,
        Term.binderCount, inductionHypothesis]

theorem encodeType_shift (cutoff amount : Nat) (type : Tp) :
    encodeType (Tp.shift cutoff amount type) =
      Term.lift .type cutoff amount (encodeType type) := by
  induction type generalizing cutoff with
  | var index =>
      by_cases below : index < cutoff <;>
        simp [Tp.shift, encodeType, Term.lift, below]
  | prop => simp [Tp.shift, encodeType]
  | base index =>
      simp [Tp.shift, encodeType, one, Term.lift, Term.Fields.lift]
  | arr domain codomain domainHypothesis codomainHypothesis =>
      simp [Tp.shift, encodeType, two, Term.lift, Term.Fields.lift,
        domainHypothesis, codomainHypothesis]
  | all body bodyHypothesis =>
      simp [Tp.shift, encodeType, one, Term.lift, Term.Fields.lift,
        Term.binderCount, bodyHypothesis]

theorem encode_shift (cutoff amount : Nat) (term : Tm) :
    encode (Tm.shift cutoff amount term) =
      Term.lift .term cutoff amount (encode term) := by
  induction term generalizing cutoff with
  | db index =>
      by_cases below : index < cutoff <;>
        simp [Tm.shift, encode, Term.lift, below]
  | named name => simp [Tm.shift, encode, one, Term.lift, Term.Fields.lift]
  | prim index => simp [Tm.shift, encode, one, Term.lift, Term.Fields.lift]
  | app function argument functionHypothesis argumentHypothesis =>
      simp [Tm.shift, encode, two, Term.lift, Term.Fields.lift,
        functionHypothesis, argumentHypothesis]
  | lam type body bodyHypothesis =>
      simp [Tm.shift, encode, two, Term.lift, Term.Fields.lift,
        Term.binderCount, bodyHypothesis, termLift_encodeType]
  | imp domain codomain domainHypothesis codomainHypothesis =>
      simp [Tm.shift, encode, two, Term.lift, Term.Fields.lift,
        domainHypothesis, codomainHypothesis]
  | all type body bodyHypothesis =>
      simp [Tm.shift, encode, two, Term.lift, Term.Fields.lift,
        Term.binderCount, bodyHypothesis, termLift_encodeType]
  | typeApp function type functionHypothesis =>
      simp [Tm.shift, encode, two, Term.lift, Term.Fields.lift,
        functionHypothesis, termLift_encodeType]
  | typeLam body bodyHypothesis =>
      simp [Tm.shift, encode, one, Term.lift, Term.Fields.lift,
        Term.binderCount, bodyHypothesis]
  | typeAll body bodyHypothesis =>
      simp [Tm.shift, encode, one, Term.lift, Term.Fields.lift,
        Term.binderCount, bodyHypothesis]

theorem encode_typeShift (cutoff amount : Nat) (term : Tm) :
    encode (Tm.typeShift cutoff amount term) =
      Term.lift .type cutoff amount (encode term) := by
  induction term generalizing cutoff with
  | db index => simp [Tm.typeShift, encode, Term.lift]
  | named name =>
      simp [Tm.typeShift, encode, one, Term.lift, Term.Fields.lift]
  | prim index =>
      simp [Tm.typeShift, encode, one, Term.lift, Term.Fields.lift]
  | app function argument functionHypothesis argumentHypothesis =>
      simp [Tm.typeShift, encode, two, Term.lift, Term.Fields.lift,
        functionHypothesis, argumentHypothesis]
  | lam type body bodyHypothesis =>
      simp [Tm.typeShift, encode, two, Term.lift, Term.Fields.lift,
        bodyHypothesis, encodeType_shift]
  | imp domain codomain domainHypothesis codomainHypothesis =>
      simp [Tm.typeShift, encode, two, Term.lift, Term.Fields.lift,
        domainHypothesis, codomainHypothesis]
  | all type body bodyHypothesis =>
      simp [Tm.typeShift, encode, two, Term.lift, Term.Fields.lift,
        bodyHypothesis, encodeType_shift]
  | typeApp function type functionHypothesis =>
      simp [Tm.typeShift, encode, two, Term.lift, Term.Fields.lift,
        functionHypothesis, encodeType_shift]
  | typeLam body bodyHypothesis =>
      simp [Tm.typeShift, encode, one, Term.lift, Term.Fields.lift,
        Term.binderCount, bodyHypothesis]
  | typeAll body bodyHypothesis =>
      simp [Tm.typeShift, encode, one, Term.lift, Term.Fields.lift,
        Term.binderCount, bodyHypothesis]

/-! ## Both substitution axes -/

@[simp] theorem termInstantiateAt_encodeType (depth : Nat)
    (replacement : ABT) (type : Tp) :
    Term.instantiateAt .term depth replacement (encodeType type) =
      encodeType type := by
  induction type with
  | var index => rfl
  | prop => rfl
  | base index => rfl
  | arr domain codomain domainHypothesis codomainHypothesis =>
      simp [encodeType, two, Term.instantiateAt,
        Term.Fields.instantiateAt, domainHypothesis, codomainHypothesis]
  | all body bodyHypothesis =>
      simp [encodeType, one, Term.instantiateAt,
        Term.Fields.instantiateAt, Term.binderCount, bodyHypothesis]

theorem encodeType_instantiateAt (depth : Nat) (replacement body : Tp) :
    encodeType (Tp.instantiateAt depth replacement body) =
      Term.instantiateAt .type depth (encodeType replacement)
        (encodeType body) := by
  induction body generalizing depth with
  | var index =>
      by_cases below : index < depth
      · simp [Tp.instantiateAt, encodeType, Term.instantiateAt, below]
      · by_cases equal : index = depth <;>
          simp [Tp.instantiateAt, encodeType, Term.instantiateAt, below,
            equal, ← encodeType_shift]
  | prop => simp [Tp.instantiateAt, encodeType]
  | base index =>
      simp [Tp.instantiateAt, encodeType, one, Term.instantiateAt,
        Term.Fields.instantiateAt]
  | arr domain codomain domainHypothesis codomainHypothesis =>
      simp [Tp.instantiateAt, encodeType, two, Term.instantiateAt,
        Term.Fields.instantiateAt, domainHypothesis, codomainHypothesis]
  | all body bodyHypothesis =>
      simp [Tp.instantiateAt, encodeType, one, Term.instantiateAt,
        Term.Fields.instantiateAt, Term.binderCount, bodyHypothesis]

/-! A shift on one axis is a simultaneous renaming, and weakening below a binder is the shift on its axis. -/

private def shiftMap (axis : VarSort) (cutoff amount : Nat) : Term.Renaming VarSort :=
  fun sort index => if sort = axis then if index < cutoff then index else index + amount else index

private theorem lift_shiftMap (axis : VarSort) (binders : List VarSort) (cutoff amount : Nat) :
    Term.liftRenaming binders (shiftMap axis cutoff amount) =
      shiftMap axis (cutoff + Term.binderCount axis binders) amount := by
  funext sort index
  by_cases same : sort = axis
  · subst same
    simp only [Term.liftRenaming, Term.liftIndex, shiftMap, ↓reduceIte]
    split_ifs <;> omega
  · simp only [Term.liftRenaming, Term.liftIndex, shiftMap, same, ↓reduceIte]
    split_ifs <;> omega

mutual
private theorem rename_shift (axis : VarSort) (term : ABT) (cutoff amount : Nat) :
    Term.parallelRename (shiftMap axis cutoff amount) term = Term.lift axis cutoff amount term := by
  cases term with
  | idx sort index =>
      simp only [Term.parallelRename, shiftMap, Term.lift]
      split_ifs <;> rfl
  | node head fields =>
      exact congrArg (Term.node head) (fields_rename_shift axis fields cutoff amount)

private theorem fields_rename_shift (axis : VarSort) (fields : ABTFields) (cutoff amount : Nat) :
    Term.Fields.parallelRename (shiftMap axis cutoff amount) fields =
      Term.Fields.lift axis cutoff amount fields := by
  cases fields with
  | nil => rfl
  | cons binders term rest =>
      simp only [Term.Fields.parallelRename, Term.Fields.lift, lift_shiftMap,
        rename_shift axis, fields_rename_shift axis rest]
end

private theorem weaken_eq (axis : VarSort) : Term.weakenRenaming [axis] = shiftMap axis 0 1 := by
  funext sort index
  by_cases same : sort = axis
  · simp [Term.weakenRenaming, Term.binderCount, shiftMap, same, Nat.add_comm]
  · simp [Term.weakenRenaming, Term.binderCount, shiftMap, same, Ne.symm same]

theorem weaken_term (term : Tm) :
    Term.parallelRename (Term.weakenRenaming [VarSort.term]) (encode term) = encode (Tm.shift 0 1 term) := by
  rw [weaken_eq, rename_shift, ← encode_shift]

theorem weaken_type (term : Tm) :
    Term.parallelRename (Term.weakenRenaming [VarSort.type]) (encode term) = encode (Tm.typeShift 0 1 term) := by
  rw [weaken_eq, rename_shift, ← encode_typeShift]

private theorem shift_add (term : Tm) (cutoff first second : Nat) :
    Tm.shift cutoff first (Tm.shift cutoff second term) = Tm.shift cutoff (second + first) term := by
  induction term generalizing cutoff with
  | db index =>
      by_cases below : index < cutoff
      · simp [Tm.shift, below]
      · simp [Tm.shift, below, show ¬ index + second < cutoff by omega, Nat.add_assoc]
  | named | prim => rfl
  | app _ _ one two | imp _ _ one two => simp [Tm.shift, one, two]
  | lam _ _ ih | all _ _ ih | typeApp _ _ ih | typeLam _ ih | typeAll _ ih => simp [Tm.shift, ih]

private theorem shift_zero (term : Tm) (cutoff : Nat) : Tm.shift cutoff 0 term = term := by
  induction term generalizing cutoff <;> simp_all [Tm.shift]

/-- The simultaneous substitution that puts a term for the term variable `depth` and removes the variable. -/
def substitution (depth : Nat) (replacement : Tm) : Term.Substitution VarSort Head
  | .type, index => .idx .type index
  | .term, index => if index < depth then .idx .term index else
      if index = depth then encode (Tm.shift 0 depth replacement) else .idx .term (index - 1)

@[simp] private theorem lift_nil (σ : Term.Substitution VarSort Head) : Term.liftSubstitution [] σ = σ := by
  funext sort index
  simp [Term.liftSubstitution, Term.binderCount]

/-- Below a term binder the substitution is the one for the next term variable, -/
theorem lift_substitution_term (depth : Nat) (replacement : Tm) :
    Term.liftSubstitution [VarSort.term] (substitution depth replacement) =
      substitution (depth + 1) replacement := by
  funext sort index
  cases sort with
  | type => simp [Term.liftSubstitution, Term.binderCount, substitution, Term.parallelRename, Term.weakenRenaming]
  | term =>
      cases index with
      | zero => simp [Term.liftSubstitution, Term.binderCount, substitution]
      | succ index =>
          by_cases below : index < depth
          · simp [Term.liftSubstitution, Term.binderCount, substitution, below,
              show index + 1 < depth + 1 by omega, Term.parallelRename, Term.weakenRenaming, Nat.add_comm]
          · by_cases same : index = depth
            · subst index
              simp [Term.liftSubstitution, Term.binderCount, substitution, weaken_term, shift_add]
            · have above : ¬ index + 1 < depth + 1 := by omega
              simp [Term.liftSubstitution, Term.binderCount, substitution, below, same, above,
                Term.parallelRename, Term.weakenRenaming, show 1 + (index - 1) = index by omega]

/-- and below a type binder it is the one for the replacement with its type variables shifted. -/
theorem lift_substitution_type (depth : Nat) (replacement : Tm) :
    Term.liftSubstitution [VarSort.type] (substitution depth replacement) =
      substitution depth (Tm.typeShift 0 1 replacement) := by
  funext sort index
  cases sort with
  | type =>
      cases index <;>
        simp [Term.liftSubstitution, Term.binderCount, substitution, Term.parallelRename, Term.weakenRenaming,
          Nat.add_comm]
  | term =>
      by_cases below : index < depth
      · simp [Term.liftSubstitution, Term.binderCount, substitution, below, Term.parallelRename,
          Term.weakenRenaming]
      · by_cases same : index = depth
        · subst index
          simp [Term.liftSubstitution, Term.binderCount, substitution, weaken_type, Tm.typeShift_shift]
        · simp [Term.liftSubstitution, Term.binderCount, substitution, below, same, Term.parallelRename,
            Term.weakenRenaming]

private theorem lift_keeps_types (binders : List VarSort) (σ : Term.Substitution VarSort Head)
    (same : ∀ index, σ .type index = .idx .type index) (index : Nat) :
    Term.liftSubstitution binders σ .type index = .idx .type index := by
  by_cases below : index < Term.binderCount .type binders
  · simp [Term.liftSubstitution, below]
  · simp [Term.liftSubstitution, below, same, Term.parallelRename, Term.weakenRenaming,
      Nat.add_sub_of_le (Nat.le_of_not_gt below)]

/-- A substitution that keeps the type variables keeps every type. -/
theorem substitute_encodeType (σ : Term.Substitution VarSort Head)
    (same : ∀ index, σ .type index = .idx .type index) (type : Tp) :
    Term.parallelSubstitute σ (encodeType type) = encodeType type := by
  induction type generalizing σ with
  | var index => exact same index
  | prop | base => rfl
  | arr domain codomain one two =>
      simp only [encodeType, Term.parallelSubstitute, Term.Fields.parallelSubstitute, lift_nil, one σ same,
        two σ same]
  | all body ih =>
      simp only [encodeType, Term.parallelSubstitute, Term.Fields.parallelSubstitute,
        ih _ (lift_keeps_types [.type] σ same)]

/-- **Term substitution is the simultaneous substitution of the generic carrier**, for every replacement and
every body. -/
theorem encode_instantiateAt (depth : Nat) (replacement body : Tm) :
    encode (Tm.instantiateAt depth replacement body) =
      Term.parallelSubstitute (substitution depth replacement) (encode body) := by
  induction body generalizing depth replacement with
  | db index =>
      simp only [Tm.instantiateAt, encode, Term.parallelSubstitute, substitution]
      split_ifs <;> rfl
  | named | prim => rfl
  | app _ _ one two | imp _ _ one two =>
      simp only [Tm.instantiateAt, encode, Term.parallelSubstitute,
        Term.Fields.parallelSubstitute, lift_nil, one, two]
  | lam type _ ih | all type _ ih =>
      simp only [Tm.instantiateAt, encode, Term.parallelSubstitute, Term.Fields.parallelSubstitute, lift_nil,
        lift_substitution_term, ih, substitute_encodeType (substitution depth replacement) (fun _ => rfl) type]
  | typeApp _ type ih =>
      simp only [Tm.instantiateAt, encode, Term.parallelSubstitute, Term.Fields.parallelSubstitute, lift_nil,
        ih, substitute_encodeType (substitution depth replacement) (fun _ => rfl) type]
  | typeLam _ ih | typeAll _ ih =>
      simp only [Tm.instantiateAt, encode, Term.parallelSubstitute, Term.Fields.parallelSubstitute,
        lift_substitution_type, ih]

theorem encode_typeInstantiateAt (depth : Nat) (replacement : Tp)
    (body : Tm) :
    encode (Tm.typeInstantiateAt depth replacement body) =
      Term.instantiateAt .type depth (encodeType replacement) (encode body) := by
  induction body generalizing depth with
  | db index => simp [Tm.typeInstantiateAt, encode, Term.instantiateAt]
  | named name =>
      simp [Tm.typeInstantiateAt, encode, one, Term.instantiateAt,
        Term.Fields.instantiateAt]
  | prim index =>
      simp [Tm.typeInstantiateAt, encode, one, Term.instantiateAt,
        Term.Fields.instantiateAt]
  | app function argument functionHypothesis argumentHypothesis =>
      simp [Tm.typeInstantiateAt, encode, two, Term.instantiateAt,
        Term.Fields.instantiateAt, functionHypothesis, argumentHypothesis]
  | lam type body bodyHypothesis =>
      simp [Tm.typeInstantiateAt, encode, two, Term.instantiateAt,
        Term.Fields.instantiateAt, bodyHypothesis,
        encodeType_instantiateAt]
  | imp domain codomain domainHypothesis codomainHypothesis =>
      simp [Tm.typeInstantiateAt, encode, two, Term.instantiateAt,
        Term.Fields.instantiateAt, domainHypothesis, codomainHypothesis]
  | all type body bodyHypothesis =>
      simp [Tm.typeInstantiateAt, encode, two, Term.instantiateAt,
        Term.Fields.instantiateAt, bodyHypothesis,
        encodeType_instantiateAt]
  | typeApp function type functionHypothesis =>
      simp [Tm.typeInstantiateAt, encode, two, Term.instantiateAt,
        Term.Fields.instantiateAt, functionHypothesis,
        encodeType_instantiateAt]
  | typeLam body bodyHypothesis =>
      simp [Tm.typeInstantiateAt, encode, one, Term.instantiateAt,
        Term.Fields.instantiateAt, Term.binderCount, bodyHypothesis]
  | typeAll body bodyHypothesis =>
      simp [Tm.typeInstantiateAt, encode, one, Term.instantiateAt,
        Term.Fields.instantiateAt, Term.binderCount, bodyHypothesis]

theorem encode_instantiate (replacement body : Tm) :
    encode (Tm.instantiate replacement body) =
      Term.substituteTop .term (encode replacement) (encode body) := by
  have same : Term.topSubstitution .term (encode replacement) = substitution 0 replacement := by
    funext sort index
    cases sort <;> cases index <;> simp [Term.topSubstitution, substitution, shift_zero]
  rw [Tm.instantiate, encode_instantiateAt, Term.substituteTop, same]

theorem encode_typeInstantiate (replacement : Tp) (body : Tm) :
    encode (Tm.typeInstantiate replacement body) =
      Term.instantiate .type (encodeType replacement) (encode body) :=
  encode_typeInstantiateAt 0 replacement body

/-! ## Both unused-binder axes -/

@[simp] theorem termDropAt_encodeType (cutoff : Nat) (type : Tp) :
    Term.dropAt? .term cutoff (encodeType type) = some (encodeType type) := by
  induction type with
  | var index => rfl
  | prop => rfl
  | base index => rfl
  | arr domain codomain domainHypothesis codomainHypothesis =>
      simp [encodeType, two, Term.dropAt?, Term.Fields.dropAt?,
        domainHypothesis, codomainHypothesis]
  | all body bodyHypothesis =>
      simp [encodeType, one, Term.dropAt?, Term.Fields.dropAt?,
        Term.binderCount, bodyHypothesis]

theorem encodeType_dropAt? (cutoff : Nat) (type : Tp) :
    (Tp.dropAt? cutoff type).map encodeType =
      Term.dropAt? .type cutoff (encodeType type) := by
  induction type generalizing cutoff with
  | var index =>
      by_cases below : index < cutoff
      · simp [Tp.dropAt?, encodeType, Term.dropAt?, below]
      · by_cases equal : index = cutoff <;>
          simp [Tp.dropAt?, encodeType, Term.dropAt?, below, equal]
  | prop => simp [Tp.dropAt?, encodeType]
  | base index =>
      simp [Tp.dropAt?, encodeType, one, Term.dropAt?,
        Term.Fields.dropAt?]
  | arr domain codomain domainHypothesis codomainHypothesis =>
      simp [Tp.dropAt?, encodeType, two, Term.dropAt?,
        Term.Fields.dropAt?, ← domainHypothesis, ← codomainHypothesis,
        Option.map_eq_bind, Option.bind_assoc]
  | all body bodyHypothesis =>
      simp [Tp.dropAt?, encodeType, one, Term.dropAt?,
        Term.Fields.dropAt?, Term.binderCount, ← bodyHypothesis,
        Option.map_eq_bind, Option.bind_assoc]

theorem encode_dropAt? (cutoff : Nat) (body : Tm) :
    (Tm.dropAt? cutoff body).map encode =
      Term.dropAt? .term cutoff (encode body) := by
  induction body generalizing cutoff with
  | db index =>
      by_cases below : index < cutoff
      · simp [Tm.dropAt?, encode, Term.dropAt?, below]
      · by_cases equal : index = cutoff <;>
          simp [Tm.dropAt?, encode, Term.dropAt?, below, equal]
  | named name =>
      simp [Tm.dropAt?, encode, one, Term.dropAt?, Term.Fields.dropAt?]
  | prim index =>
      simp [Tm.dropAt?, encode, one, Term.dropAt?, Term.Fields.dropAt?]
  | app function argument functionHypothesis argumentHypothesis =>
      simp [Tm.dropAt?, encode, two, Term.dropAt?, Term.Fields.dropAt?,
        ← functionHypothesis, ← argumentHypothesis,
        Option.map_eq_bind, Option.bind_assoc]
  | lam type body bodyHypothesis =>
      simp [Tm.dropAt?, encode, two, Term.dropAt?, Term.Fields.dropAt?,
        Term.binderCount, termDropAt_encodeType, ← bodyHypothesis,
        Option.map_eq_bind, Option.bind_assoc]
  | imp domain codomain domainHypothesis codomainHypothesis =>
      simp [Tm.dropAt?, encode, two, Term.dropAt?, Term.Fields.dropAt?,
        ← domainHypothesis, ← codomainHypothesis,
        Option.map_eq_bind, Option.bind_assoc]
  | all type body bodyHypothesis =>
      simp [Tm.dropAt?, encode, two, Term.dropAt?, Term.Fields.dropAt?,
        Term.binderCount, termDropAt_encodeType, ← bodyHypothesis,
        Option.map_eq_bind, Option.bind_assoc]
  | typeApp function type functionHypothesis =>
      simp [Tm.dropAt?, encode, two, Term.dropAt?, Term.Fields.dropAt?,
        ← functionHypothesis, termDropAt_encodeType,
        Option.map_eq_bind, Option.bind_assoc]
  | typeLam body bodyHypothesis =>
      simp [Tm.dropAt?, encode, one, Term.dropAt?, Term.Fields.dropAt?,
        Term.binderCount, ← bodyHypothesis,
        Option.map_eq_bind, Option.bind_assoc]
  | typeAll body bodyHypothesis =>
      simp [Tm.dropAt?, encode, one, Term.dropAt?, Term.Fields.dropAt?,
        Term.binderCount, ← bodyHypothesis,
        Option.map_eq_bind, Option.bind_assoc]

/-- Successful removal of an unused term binder yields the exact shift
witness used by the proof-relevant eta rule. -/
theorem shift_of_dropAt?_eq_some (cutoff : Nat) {body result : Tm}
    (hypothesis : Tm.dropAt? cutoff body = some result) :
    Tm.shift cutoff 1 result = body := by
  apply encode_injective
  rw [encode_shift]
  apply Term.lift_of_dropAt?_eq_some
  rw [← encode_dropAt?]
  simp [hypothesis]

theorem encode_typeDropAt? (cutoff : Nat) (body : Tm) :
    (Tm.typeDropAt? cutoff body).map encode =
      Term.dropAt? .type cutoff (encode body) := by
  induction body generalizing cutoff with
  | db index => simp [Tm.typeDropAt?, encode, Term.dropAt?]
  | named name =>
      simp [Tm.typeDropAt?, encode, one, Term.dropAt?,
        Term.Fields.dropAt?]
  | prim index =>
      simp [Tm.typeDropAt?, encode, one, Term.dropAt?,
        Term.Fields.dropAt?]
  | app function argument functionHypothesis argumentHypothesis =>
      simp [Tm.typeDropAt?, encode, two, Term.dropAt?,
        Term.Fields.dropAt?, ← functionHypothesis, ← argumentHypothesis,
        Option.map_eq_bind, Option.bind_assoc]
  | lam type body bodyHypothesis =>
      simp [Tm.typeDropAt?, encode, two, Term.dropAt?,
        Term.Fields.dropAt?, ← encodeType_dropAt?, ← bodyHypothesis,
        Option.map_eq_bind, Option.bind_assoc]
  | imp domain codomain domainHypothesis codomainHypothesis =>
      simp [Tm.typeDropAt?, encode, two, Term.dropAt?,
        Term.Fields.dropAt?, ← domainHypothesis, ← codomainHypothesis,
        Option.map_eq_bind, Option.bind_assoc]
  | all type body bodyHypothesis =>
      simp [Tm.typeDropAt?, encode, two, Term.dropAt?,
        Term.Fields.dropAt?, ← encodeType_dropAt?, ← bodyHypothesis,
        Option.map_eq_bind, Option.bind_assoc]
  | typeApp function type functionHypothesis =>
      simp [Tm.typeDropAt?, encode, two, Term.dropAt?,
        Term.Fields.dropAt?, ← functionHypothesis, ← encodeType_dropAt?,
        Option.map_eq_bind, Option.bind_assoc]
  | typeLam body bodyHypothesis =>
      simp [Tm.typeDropAt?, encode, one, Term.dropAt?,
        Term.Fields.dropAt?, Term.binderCount, ← bodyHypothesis,
        Option.map_eq_bind, Option.bind_assoc]
  | typeAll body bodyHypothesis =>
      simp [Tm.typeDropAt?, encode, one, Term.dropAt?,
        Term.Fields.dropAt?, Term.binderCount, ← bodyHypothesis,
        Option.map_eq_bind, Option.bind_assoc]

/-- Successful removal of an unused type binder yields the exact shift
witness used by the proof-relevant type-level eta rule. -/
theorem typeShift_of_typeDropAt?_eq_some (cutoff : Nat) {body result : Tm}
    (hypothesis : Tm.typeDropAt? cutoff body = some result) :
    Tm.typeShift cutoff 1 result = body := by
  apply encode_injective
  rw [encode_typeShift]
  apply Term.lift_of_dropAt?_eq_some
  rw [← encode_typeDropAt?]
  simp [hypothesis]

/-! ## Sorted support -/

def depthOf (typeDepth termDepth : Nat) : VarSort → Nat
  | .type => typeDepth
  | .term => termDepth

@[simp] theorem enter_depthOf_type (typeDepth termDepth : Nat) :
    Term.enter (depthOf typeDepth termDepth) [.type] =
      depthOf (typeDepth + 1) termDepth := by
  funext sort
  cases sort <;> simp [Term.enter, Term.binderCount, depthOf]

@[simp] theorem enter_depthOf_term (typeDepth termDepth : Nat) :
    Term.enter (depthOf typeDepth termDepth) [.term] =
      depthOf typeDepth (termDepth + 1) := by
  funext sort
  cases sort <;> simp [Term.enter, Term.binderCount, depthOf]

def typeSupportedAt (typeDepth : Nat) : Tp → Bool
  | .var index => decide (index < typeDepth)
  | .prop | .base _ => true
  | .arr domain codomain =>
      typeSupportedAt typeDepth domain && typeSupportedAt typeDepth codomain
  | .all body => typeSupportedAt (typeDepth + 1) body

def supportedAt (typeDepth termDepth : Nat) : Tm → Bool
  | .db index => decide (index < termDepth)
  | .named _ | .prim _ => true
  | .app function argument | .imp function argument =>
      supportedAt typeDepth termDepth function &&
        supportedAt typeDepth termDepth argument
  | .lam type body | .all type body =>
      typeSupportedAt typeDepth type &&
        supportedAt typeDepth (termDepth + 1) body
  | .typeApp function type =>
      supportedAt typeDepth termDepth function &&
        typeSupportedAt typeDepth type
  | .typeLam body | .typeAll body =>
      supportedAt (typeDepth + 1) termDepth body

@[simp] theorem supportedAt_encodeType (typeDepth termDepth : Nat)
    (type : Tp) :
    Term.supportedAt (depthOf typeDepth termDepth) (encodeType type) =
      typeSupportedAt typeDepth type := by
  induction type generalizing typeDepth with
  | var index => rfl
  | prop => rfl
  | base index => rfl
  | arr domain codomain domainHypothesis codomainHypothesis =>
      simp [encodeType, two, Term.supportedAt, Term.Fields.supportedAt,
        typeSupportedAt, domainHypothesis, codomainHypothesis]
  | all body bodyHypothesis =>
      simp [encodeType, one, Term.supportedAt, Term.Fields.supportedAt,
        typeSupportedAt, bodyHypothesis]

theorem supportedAt_encode (typeDepth termDepth : Nat) (term : Tm) :
    Term.supportedAt (depthOf typeDepth termDepth) (encode term) =
      supportedAt typeDepth termDepth term := by
  induction term generalizing typeDepth termDepth with
  | db index => rfl
  | named name => rfl
  | prim index => rfl
  | app function argument functionHypothesis argumentHypothesis =>
      simp [encode, two, Term.supportedAt, Term.Fields.supportedAt,
        supportedAt, functionHypothesis, argumentHypothesis]
  | lam type body bodyHypothesis =>
      simp [encode, two, Term.supportedAt, Term.Fields.supportedAt,
        supportedAt, supportedAt_encodeType, bodyHypothesis]
  | imp domain codomain domainHypothesis codomainHypothesis =>
      simp [encode, two, Term.supportedAt, Term.Fields.supportedAt,
        supportedAt, domainHypothesis, codomainHypothesis]
  | all type body bodyHypothesis =>
      simp [encode, two, Term.supportedAt, Term.Fields.supportedAt,
        supportedAt, supportedAt_encodeType, bodyHypothesis]
  | typeApp function type functionHypothesis =>
      simp [encode, two, Term.supportedAt, Term.Fields.supportedAt,
        supportedAt, functionHypothesis, supportedAt_encodeType]
  | typeLam body bodyHypothesis =>
      simp [encode, one, Term.supportedAt, Term.Fields.supportedAt,
        supportedAt, bodyHypothesis]
  | typeAll body bodyHypothesis =>
      simp [encode, one, Term.supportedAt, Term.Fields.supportedAt,
        supportedAt, bodyHypothesis]

/-! ## Positive and negative canaries -/

def polymorphicIdentityGoal : Tm :=
  .typeAll
    (.all (.arr (.var 0) .prop)
      (.imp
        (.all (.var 0) (.app (.db 1) (.db 0)))
        (.all (.var 0) (.app (.db 1) (.db 0)))))

theorem polymorphicIdentityGoal_supported :
    Term.supportedAt (depthOf 0 0) (encode polymorphicIdentityGoal) = true := by
  rfl

def wrongTypeBinderSort : ABT :=
  abtOne .termTypeAll [.term]
    (abtTwo .termImp [] (.idx .type 0) [] (.idx .type 0))

/-- A type abstraction decorated as a term binder is rejected by decoding. -/
theorem wrongTypeBinderSort_rejected :
    decode? wrongTypeBinderSort = none := by
  rfl

/-- The same sort error is independently rejected by conformance. -/
theorem wrongTypeBinderSort_nonconforming :
    Term.conforms signature wrongTypeBinderSort = false := by
  rfl

/-- Type substitution changes the type axis without moving a term index. -/
theorem independent_axes_canary :
    Tm.typeInstantiate .prop
        (.typeLam (.app (.db 0) (.typeApp (.db 1) (.var 0)))) =
      .typeLam (.app (.db 0) (.typeApp (.db 1) (.var 0))) := by
  rfl

end Mettapedia.Languages.Megalodon.SortedABTRefinement
