module

public import Mettapedia.Languages.MM0.Formats.MMB.StreamCompleteness.Converting

/-!
# Entries read from the declarations before them

A statement of a file is checked when only the entries before it are declared. An entry is read from these in the same way
as from the whole file, if the declaration that it makes is typed over them: every term of a stream is a term of an
expression that the stream describes (`theoremDecl_restrict`, `termDecl_restrict`). The arguments of an entry load over
fewer sorts in the same way, if their own sorts are among them (`loads_restrict`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.Formats.MMB.StreamCompleteness

open Kernel
open Statements (arityOf)
open MeTTa.StreamReading (termDeclaration)

/-! ## Fewer terms -/

section Terms

variable {arity arity' : Nat → Option Nat} {signature : TermSignature} {context : Context}

/-- **A stream is read in the same way if only the terms of its expression are declared.** -/
theorem decodeExpr_restrict (same : ∀ t declaration, signature t = some declaration → arity' t = arity t)
    (arguments fuel : Nat) :
    (∀ {state : Statements.Decoding} {commands : List UnifyCmd} {e : Preterm} {after : Statements.Decoding}
      {rest : List UnifyCmd}, Statements.decodeExpr arity arguments fuel state commands = some (e, after, rest) →
      (∃ sort, Preterm.HasType signature context e [] sort) →
      Statements.decodeExpr arity' arguments fuel state commands = some (e, after, rest)) ∧
    (∀ {count : Nat} {state : Statements.Decoding} {commands : List UnifyCmd} {es : List Preterm}
      {after : Statements.Decoding} {rest : List UnifyCmd},
      Statements.decodeExprs arity arguments fuel count state commands = some (es, after, rest) →
      (∀ e ∈ es, ∃ sort, Preterm.HasType signature context e [] sort) →
      Statements.decodeExprs arity' arguments fuel count state commands = some (es, after, rest)) := by
  induction fuel with
  | zero =>
    constructor
    · intro state commands e after rest read
      cases read
    · intro count state commands es after rest read _
      cases count with
      | zero => exact read
      | succ count => cases read
  | succ fuel ih =>
    constructor
    · intro state commands e after rest read typed
      cases commands with
      | nil => cases read
      | cons command commands =>
        cases command with
        | term t | termSave t =>
          obtain ⟨n, known, read⟩ := Option.bind_eq_some_iff.mp read
          obtain ⟨⟨es, middle, others⟩, decoded, read⟩ := Option.bind_eq_some_iff.mp read
          cases read
          obtain ⟨sort, typed⟩ := typed
          rcases typed_cases typed with ⟨x, _, impossible, _⟩ | ⟨t', es', declaration, head, known', _, fits⟩
          · exact (variable_ne_application impossible.symm).elim
          · obtain ⟨rfl, rfl⟩ := application_inj head
            refine Option.bind_eq_some_iff.mpr ⟨n, (same _ _ known').trans known, Option.bind_eq_some_iff.mpr
              ⟨_, ih.2 decoded fun e member => ?_, rfl⟩⟩
            obtain ⟨_, _, fit⟩ := forall₂_mem_left fits e member
            exact ⟨_, fit.hasType⟩
        | ref index | dummy sort => exact read
        | hyp => cases read
    · intro count state commands es after rest read typed
      cases count with
      | zero => exact read
      | succ count =>
        obtain ⟨⟨e, middle, others⟩, first, read⟩ := Option.bind_eq_some_iff.mp read
        obtain ⟨⟨es, after, others⟩, later, read⟩ := Option.bind_eq_some_iff.mp read
        cases read
        exact Option.bind_eq_some_iff.mpr ⟨_, ih.1 first (typed e List.mem_cons_self), Option.bind_eq_some_iff.mpr
          ⟨_, ih.2 later fun e member => typed e (List.mem_cons_of_mem _ member), rfl⟩⟩

theorem decodeHyps_restrict (same : ∀ t declaration, signature t = some declaration → arity' t = arity t)
    (arguments : Nat) : ∀ (fuel : Nat) {state : Statements.Decoding} {commands : List UnifyCmd} {hs : List Preterm},
      Statements.decodeHyps arity arguments fuel state commands = some hs →
      (∀ h ∈ hs, ∃ sort, Preterm.HasType signature context h [] sort) →
      Statements.decodeHyps arity' arguments fuel state commands = some hs
  | 0, _, commands, _, read, _ => by
    cases commands with
    | nil => exact read
    | cons => cases read
  | fuel + 1, _, commands, _, read, typed => by
    cases commands with
    | nil => exact read
    | cons command commands =>
      cases command with
      | hyp =>
        obtain ⟨⟨h, after, others⟩, first, read⟩ := Option.bind_eq_some_iff.mp read
        dsimp only at read
        split at read
        · cases read
        · next none =>
          obtain ⟨earlier, later, read⟩ := Option.bind_eq_some_iff.mp read
          cases read
          refine Option.bind_eq_some_iff.mpr ⟨_, (decodeExpr_restrict same arguments fuel).1 first
            (typed h (List.mem_append_right _ (List.mem_singleton_self _))), ?_⟩
          dsimp only
          rw [ite_eq_right none]
          exact Option.bind_eq_some_iff.mpr ⟨_, decodeHyps_restrict same arguments fuel later
            fun h member => typed h (List.mem_append_left _ member), rfl⟩
      | _ => cases read

variable {listed fewer : List TermEntry}

/-- **A statement is read in the same way from fewer terms**, if it is typed over them. -/
theorem theoremDecl_restrict (same : ∀ t declaration, signature t = some declaration → arityOf fewer t = arityOf listed t)
    {entry : ThmEntry} {declaration : TheoremDecl} (read : Statements.theoremDecl listed entry = some declaration)
    (conclusion : ∃ sort, Preterm.HasType signature context declaration.conclusion [] sort)
    (hypotheses : ∀ h ∈ declaration.hypotheses, ∃ sort, Preterm.HasType signature context h [] sort) :
    Statements.theoremDecl fewer entry = some declaration := by
  obtain ⟨⟨e, after, others⟩, first, read⟩ := Option.bind_eq_some_iff.mp read
  dsimp only at read
  split at read
  · cases read
  · next none =>
    obtain ⟨hs, later, read⟩ := Option.bind_eq_some_iff.mp read
    cases read
    refine Option.bind_eq_some_iff.mpr ⟨_, (decodeExpr_restrict same entry.args.length _).1 first conclusion, ?_⟩
    dsimp only
    rw [ite_eq_right none]
    exact Option.bind_eq_some_iff.mpr ⟨_, decodeHyps_restrict same entry.args.length _ later hypotheses, rfl⟩

/-- **A definition is read in the same way from fewer terms**, if its body is typed over them. -/
theorem termDecl_restrict (same : ∀ t declaration, signature t = some declaration → arityOf fewer t = arityOf listed t)
    {entry : TermEntry} {declaration : TermDecl} {body : Definition.Body}
    (read : Statements.termDecl listed entry = some (declaration, some body))
    (typed : ∃ sort, Preterm.HasType signature context body.expression [] sort) :
    Statements.termDecl fewer entry = some (termDeclaration entry, some body) := by
  obtain ⟨value, state, defined, decoded, introduced⟩ := body_read read
  simp only [Statements.termDecl, defined]
  refine Option.bind_eq_some_iff.mpr ⟨_, (decodeExpr_restrict same entry.args.length _).1 decoded typed, ?_⟩
  simp [introduced, termDeclaration]

end Terms

/-! ## Fewer sorts -/

/-- **Arguments load over fewer sorts in the same way**, if their sorts are among them. -/
theorem loads_restrict {known fewer : List SortInfo}
    (less : ∀ (s : Nat) (info : SortInfo), fewer[s]? = some info → known[s]? = some info) {args : List ExprType}
    (declared : ∀ type ∈ args, ∃ info, fewer[type.sort]? = some info) (loads : (loadArgs known args).isSome) :
    (loadArgs fewer args).isSome := by
  obtain ⟨loaded, initialized⟩ := Option.isSome_iff_exists.mp loads
  refine Option.isSome_iff_exists.mpr ⟨loaded, ?_⟩
  have declared : ∀ entry ∈ args.zipIdx, ∃ info, fewer[entry.1.sort]? = some info :=
    fun entry member => declared entry.1 (List.fst_mem_of_mem_zipIdx member)
  unfold loadArgs at initialized ⊢
  generalize (⟨[], [], [], [], 0, 0⟩ : State) = state at initialized ⊢
  generalize args.zipIdx = entries at initialized declared ⊢
  induction entries generalizing state with
  | nil => exact initialized
  | cons entry entries ih =>
    obtain ⟨info, found⟩ := declared entry List.mem_cons_self
    obtain ⟨type, position⟩ := entry
    rw [List.foldlM_cons] at initialized ⊢
    obtain ⟨next, first, rest⟩ := Option.bind_eq_some_iff.mp initialized
    obtain ⟨info', found', step⟩ := Option.bind_eq_some_iff.mp first
    obtain rfl := Option.some.inj ((less _ _ found).symm.trans found')
    exact Option.bind_eq_some_iff.mpr ⟨next, Option.bind_eq_some_iff.mpr ⟨info, found, step⟩,
      ih _ rest fun entry member => declared entry (List.mem_cons_of_mem _ member)⟩

/-- The sorts of a well-formed context are declared. -/
theorem declared_sorts {signature : SortSignature} {args : List ExprType}
    (formed : Context.WellFormed signature (Statements.context args)) {type : ExprType} (member : type ∈ args) :
    ∃ info, signature type.sort = some info := by
  have each : ∀ {initial remaining : Context}, Context.Extension signature initial remaining →
      ∀ binder ∈ remaining, ∃ info, signature binder.sort = some info := by
    intro initial remaining extension
    induction extension with
    | nil => intro _ none; cases none
    | cons admitted _ ih =>
      intro binder member
      rcases List.mem_cons.mp member with rfl | later
      · cases admitted with
        | bound known _ => exact ⟨_, known⟩
        | regular known _ => exact ⟨_, known⟩
      · exact ih binder later
  obtain ⟨info, known⟩ := each formed (Statements.binder (Statements.boundPositions args) type)
    (List.mem_map_of_mem member)
  refine ⟨info, ?_⟩
  cases bound : type.bound <;> simpa [Statements.binder, bound, Binder.sort] using known

end Mettapedia.Languages.MM0.Formats.MMB.StreamCompleteness
