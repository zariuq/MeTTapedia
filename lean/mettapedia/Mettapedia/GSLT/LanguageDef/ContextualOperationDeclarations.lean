import Mettapedia.GSLT.LanguageDef.DependentSignatures
import Mettapedia.GSLT.LanguageDef.RelativeBindingTelescope
import Mettapedia.GSLT.LanguageDef.ModuleSource.InductiveMeTTaData
import Mettapedia.GSLT.LanguageDef.Extension

/-! # Optional authored operations with dependent binding arguments

A bracketed argument declares a local telescope for that argument's
body. Each local sort can use preceding locals and earlier operation
parameters. The local names go out of scope at the end of the argument.
The operation's later parameters may use the argument as a dependent
function by applying it.

The document format reuses the `Inductives` term and binder codecs.
Documents elaborate over an existing group of families. Reading the
scopes of declarations and checking formation of their sorts are
separate stages.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ContextualOperationDeclarations

open ModuleSource.InductiveSyntax
open ModuleSource.InductiveMeTTaData
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open DependentSignatures (Scope Projections)
open RelativeBindingTelescope (Locals)
open Extension

structure Argument where
  name : String
  locals : List Binder
  result : Term
  deriving DecidableEq, Repr

structure Operation where
  name : String
  arguments : List Argument
  result : Term
  deriving DecidableEq, Repr

/-- Bind the local names in telescope order. -/
def abstractSort : List Binder → Term → Term
  | [], body => body
  | b :: rest, body => .pi b.name b.type (abstractSort rest body)

def Argument.binder (a : Argument) : Binder :=
  ⟨a.name, abstractSort a.locals a.result⟩

def Operation.declaration (op : Operation) : DependentSignatures.Declaration :=
  ⟨op.name, op.arguments.map Argument.binder, op.result⟩

def Argument.data (a : Argument) : Atom :=
  .expression [.symbol "slot", .symbol a.name, bindersData a.locals, termData a.result]

def readArgument : Atom → Option Argument
  | .expression [.symbol "slot", .symbol name, locals, result] =>
    return ⟨name, ← readBinders locals, ← readTerm result⟩
  | _ => none

@[simp] theorem readArgument_data (a : Argument) : readArgument a.data = some a := by
  cases a
  simp [Argument.data, readArgument]

def Operation.data (op : Operation) : Atom :=
  .expression [.symbol "operation", .symbol op.name, .expression (op.arguments.map Argument.data),
    termData op.result]

def readOperation : Atom → Option Operation
  | .expression [.symbol "operation", .symbol name, .expression args, result] =>
    return ⟨name, ← args.mapM readArgument, ← readTerm result⟩
  | _ => none

@[simp] theorem readOperation_data (op : Operation) : readOperation op.data = some op := by
  rcases op with ⟨name, args, result⟩
  have reads : (args.map Argument.data).mapM readArgument = some args := by
    induction args with
    | nil => rfl
    | cons a as ih => simp [ih]
  simp [Operation.data, readOperation, reads]

variable {H : Type} {n k : Nat}

/-- The body sort is indexed by the context containing exactly the
ambient parameters and the argument's declared local variables. -/
structure ResolvedArgument (H : Type) (n : Nat) where
  depth : Nat
  locals : Locals H n depth
  result : Tm H depth

def ResolvedArgument.type (a : ResolvedArgument H n) : Tm H n := a.locals.closeSort a.result

def readLocals (projections : Projections H) {k : Nat} (scope : Scope H k)
    (acc : Locals H n k) (bs : List Binder) (result : Term) : Option (ResolvedArgument H n) :=
  match bs with
  | [] => return ⟨k, acc, ← DependentSignatures.read projections scope result⟩
  | b :: rest => do
    let A ← DependentSignatures.read projections scope b.type
    readLocals projections (DependentSignatures.bind scope b.name) (.snoc acc A) rest result
termination_by structural bs

/-- Reading the bracketed argument and then abstracting its locals gives
the same sort as reading the nested dependent product. Failure also agrees. -/
theorem readLocals_close (projections : Projections H) (scope : Scope H k)
    (acc : Locals H n k) (bs : List Binder) (result : Term) :
    (readLocals projections scope acc bs result).map ResolvedArgument.type =
      (DependentSignatures.read projections scope (abstractSort bs result)).map acc.closeSort := by
  induction bs generalizing k with
  | nil =>
    cases h : DependentSignatures.read projections scope result <;>
      simp [readLocals, abstractSort, h, ResolvedArgument.type]
  | cons b rest ih =>
    simp only [readLocals, abstractSort, DependentSignatures.read]
    cases h : DependentSignatures.read projections scope b.type with
    | none => simp
    | some A =>
      change (readLocals _ (DependentSignatures.bind scope b.name) (.snoc acc A) rest result).map _ = _
      rw [ih]
      cases DependentSignatures.read projections (DependentSignatures.bind scope b.name) (abstractSort rest result)
      <;> rfl

def resolveArgument (projections : Projections H) (scope : Scope H n) (a : Argument) :
    Option (ResolvedArgument H n) :=
  readLocals projections scope .empty a.locals a.result

theorem resolveArgument_type (projections : Projections H) (scope : Scope H n) (a : Argument) :
    (resolveArgument projections scope a).map ResolvedArgument.type =
      DependentSignatures.read projections scope a.binder.type := by
  simpa [resolveArgument, Argument.binder, Locals.closeSort] using
    readLocals_close projections scope (.empty : Locals H n n) a.locals a.result

theorem resolveArgument_type_substitute {m : Nat} (projections : Projections H)
    (scope : Scope H n) (σ : Sub H n m) (a : Argument) :
    (resolveArgument projections (DependentSignatures.mapScope σ scope) a).map ResolvedArgument.type =
      (resolveArgument projections scope a).map (fun entry => subst σ entry.type) := by
  rw [resolveArgument_type, DependentSignatures.read_substitute, ← resolveArgument_type]
  exact Option.map_map _ _ _

/-- A body checked under the declared local variables abstracts to the
sort read from the authored argument in the ambient context. -/
theorem resolved_body_typed {projections : Projections H} {scope : Scope H n}
    {a : Argument} {entry : ResolvedArgument H n} (found : resolveArgument projections scope a = some entry)
    {R : Rules H} {Γ : Ctx H n} {body : Tm H entry.depth}
    (formed : Locals.Formed R Γ entry.locals entry.result)
    (checked : FormationSensitive.Typing R (entry.locals.context Γ) body entry.result) :
    ∃ sort, DependentSignatures.read projections scope a.binder.type = some sort ∧
      FormationSensitive.Typing R Γ (entry.locals.closeBody body) sort := by
  refine ⟨entry.type, ?_, Locals.closeBody_typed formed checked⟩
  rw [← resolveArgument_type, found]
  rfl

/-- An optional group of operation declarations uses the ordinary
dependent-signature reader for its names, telescopes and result sorts. -/
def profiles (globals : Scope H 0) (projections : Projections H)
    (qualify : String → Lean.Name) (families : List Family) (ops : List Operation) :=
  DependentSignatures.elaborate globals projections families (ops.map Operation.declaration) qualify

/-- A fibre contains the authored operations and evidence that their
names and scopes resolve over this group of families. -/
abbrev ResolvedGroup (globals : Scope H 0) (projections : Projections H)
    (qualify : String → Lean.Name) (families : List Family) :=
  {ops : List Operation // (profiles globals projections qualify families ops).isSome = true}

def readDocument (globals : Scope H 0) (projections : Projections H)
    (qualify : String → Lean.Name) (families : List Family) (doc : DeclarationDocument Atom) :
    Option (ResolvedGroup globals projections qualify families) := do
  let ops ← doc.values.mapM readOperation
  if h : (profiles globals projections qualify families ops).isSome then some ⟨ops,h⟩ else none

def quoteDocument (ops : List Operation) : DeclarationDocument Atom :=
  .bundle ((ops.map Operation.data).map DeclarationDocument.declaration)

theorem readDocument_quote (globals : Scope H 0) (projections : Projections H)
    (qualify : String → Lean.Name) (families : List Family)
    (group : ResolvedGroup globals projections qualify families) :
    readDocument globals projections qualify families (quoteDocument group.val) = some group := by
  rcases group with ⟨ops, accepted⟩
  have reads : (ops.map Operation.data).mapM readOperation = some ops := by
    clear accepted
    induction ops with
    | nil => rfl
    | cons op ops ih => simp [ih]
  simp only [readDocument, quoteDocument, DeclarationDocument.values_bundle_map, reads]
  simp [accepted]

def layer (globals : Scope H 0) (projections : Projections H) (qualify : String → Lean.Name) :
    CoGSLTLayer (List Family) where
  Fiber := ResolvedGroup globals projections qualify
  sourceGSLT _ := ExactDeclarationCodec.documentGSLT Atom
  elaborate := readDocument globals projections qualify
  quote _ g := quoteDocument g.val
  elaborate_quote := readDocument_quote globals projections qualify
  elaborate_equation := by
    intro families d e eq
    change d.values = e.values at eq
    simp only [readDocument, eq]
  elaborate_rewrite := by rintro _ _ _ ⟨⟩

theorem no_operations (globals : Scope H 0) (projections : Projections H)
    (qualify : String → Lean.Name) (families : List Family) :
    profiles globals projections qualify families [] =
      DependentSignatures.elaborate globals projections families [] qualify := rfl

end Mettapedia.GSLT.LanguageDef.ContextualOperationDeclarations
