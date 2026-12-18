module

public import Mettapedia.Languages.MeTTa.HE.ArgumentAdmission

/-!
# The finite read support of typed HE call selection

An inferred-type request includes the bindings at the point of use,
the operand as written and the requested type. The entire ordered answer
family is retained, including the empty list. A kind cut consumes no
inferred-type request. Replaying a selected derivation preserves all its
frames or its ordered diagnostics. This is a one-way transport law. For
a relational lookup it need not exclude additional derivations.

The operator and all arguments use the actual invocation scope. Argument
execution and any effects remain outside this static selection.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed.AdmissionReads

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Type

structure Read where
  bindings : Bindings
  subject : Atom
  expected : Atom
  family : List Atom

def Valid (q : TypeLookupRel) (reads : List Read) : Prop :=
  ∀ r ∈ reads, q r.bindings r.subject r.expected r.family

theorem append {q : TypeLookupRel} {xs ys : List Read} :
    Valid q (xs ++ ys) ↔ Valid q xs ∧ Valid q ys := by
  simp [Valid, List.mem_append, or_imp, forall_and]

/-- A proof at the source gives a finite list of actual reads and a
transport for every other space with those replies. -/
def Supported (q : TypeLookupRel) (claim : Space → TypeLookupRel → Prop) : Prop :=
  ∃ reads, Valid q reads ∧ ∀ t other, Valid other reads → claim t other

variable {q : TypeLookupRel} {s : Space} {P Q R : Space → TypeLookupRel → Prop}

theorem independent (proof : ∀ t other, P t other) : Supported q P :=
  ⟨[], by simp [Valid], fun t other _ => proof t other⟩

theorem Supported.map (hp : Supported q P)
    (step : ∀ {t other}, P t other → Q t other) : Supported q Q := by
  obtain ⟨reads, valid, move⟩ := hp
  exact ⟨reads, valid, fun t other v => step (move t other v)⟩

theorem Supported.pair (hp : Supported q P) (hq : Supported q Q)
    (step : ∀ {t other}, P t other → Q t other → R t other) : Supported q R := by
  obtain ⟨xs, first, left⟩ := hp
  obtain ⟨ys, second, right⟩ := hq
  exact ⟨xs ++ ys, append.mpr ⟨first, second⟩, fun t other v =>
    step (left t other (append.mp v).1) (right t other (append.mp v).2)⟩

theorem request {b a ty ts} (read : q b a ty ts) :
    Supported q (fun _ other => other b a ty ts) := by
  refine ⟨[⟨b, a, ty, ts⟩], ?_, fun _ _ h => h _ (List.mem_singleton_self _)⟩
  simpa [Valid] using read

theorem inferred {p e a ty i fs out errs}
    (checked : ArgumentChecksRel s q p e a ty i fs out errs) :
    Supported q (fun t other => ArgumentChecksRel t other p e a ty i fs out errs) := by
  induction checked with
  | nil => exact independent fun _ _ => .nil
  | cons read matched _ ih =>
    exact (request read).pair ih fun r rest => .cons r matched rest

/-- Both admission profiles have a finite support, even when a check
of a single operand produces several frame occurrences. -/
structure Local (admission : ArgumentAdmission) : Prop where
  transport : ∀ {space lookup p e a ty i b out errs}, admission space lookup p e a ty i b out errs →
    Supported lookup (fun t other => admission t other p e a ty i b out errs)

theorem byKind : Local KindArgumentAdmissionRel := by
  constructor
  intro space lookup p e a ty i b out errs judgment
  cases judgment with
  | kind observed cut => exact independent fun _ _ => .kind observed cut
  | inferred absent checked => exact (inferred checked).map fun moved => .inferred absent moved

theorem byQuery : Local queriedArgument := by
  constructor
  intro space lookup p e a ty i b out errs judgment
  exact inferred judgment

variable {admission : ArgumentAdmission}

theorem frames (law : Local admission) {p e a ty i fs out errs}
    (checked : AdmissionFramesRel admission s q p e a ty i fs out errs) :
    Supported q (fun t other => AdmissionFramesRel admission t other p e a ty i fs out errs) := by
  induction checked with
  | nil => exact independent fun _ _ => .nil
  | cons h _ ih => exact (law.transport h).pair ih fun moved rest => .cons moved rest

theorem arguments (law : Local admission) {p e i args types fs out errs}
    (checked : AdmissionArgumentsRel admission s q p e i args types fs out errs) :
    Supported q (fun t other => AdmissionArgumentsRel admission t other p e i args types fs out errs) := by
  induction checked with
  | nil => exact independent fun _ _ => .nil
  | cons h _ ih => exact (frames law h).pair ih fun moved rest => .cons moved rest

theorem application (law : Local admission) {p e expected sig b out errs}
    (checked : AdmissionApplicationRel admission s q p e expected sig b out errs) :
    Supported q (fun t other => AdmissionApplicationRel admission t other p e expected sig b out errs) := by
  cases checked with
  | wrongArity shape arity => exact independent fun _ _ => .wrongArity shape arity
  | checked shape args ret => exact (arguments law args).map fun moved => .checked shape moved ret

theorem scan (law : Local admission) {p e expected b candidates result}
    (checked : AdmissionScanRel admission s q p e expected b candidates result) :
    Supported q (fun t other => AdmissionScanRel admission t other p e expected b candidates result) := by
  induction checked with
  | nil => exact independent fun _ _ => .nil
  | nonFunction h _ ih => exact ih.map fun rest => .nonFunction h rest
  | selected h nonempty => exact (application law h).map fun moved => .selected moved nonempty
  | rejected h _ ih => exact (application law h).pair ih fun moved rest => .rejected moved rest

theorem selection {service : ArgumentService} {lookup : CastLookup}
    {p live scope e op expected b result}
    (role : service = .historical ∨ service = kindArgumentService)
    (selected : service.selection s lookup p live scope e op expected b result) :
    let names := invocationTypeScope scope live e expected b.bindings
    ∃ reads, Valid (lookup names s) reads ∧
      ∀ t (next : CastLookup), Valid (next names t) reads →
        service.selection t next p live scope e op expected b result := by
  have move {role : ArgumentAdmission} (law : Local role)
      (source : (ArgumentService.role role).selection s lookup p live scope e op expected b result) :
      let names := invocationTypeScope scope live e expected b.bindings
      ∃ reads, Valid (lookup names s) reads ∧
        ∀ t (next : CastLookup), Valid (next names t) reads →
          (ArgumentService.role role).selection t next p live scope e op expected b result := by
    obtain ⟨cs, opRead, visited⟩ := source
    obtain ⟨xs, ok, transport⟩ := (request opRead).pair (scan law visited)
      (R := fun t other => other b.bindings op Atom.undefinedType cs ∧
        AdmissionScanRel role t other p e expected b cs result) (fun left right => ⟨left, right⟩)
    exact ⟨xs, ok, fun t next valid => ⟨cs, transport t _ valid⟩⟩
  rcases role with rfl | rfl
  · obtain ⟨xs, ok, transport⟩ := move byQuery (queried_role_selection_iff.mpr selected)
    exact ⟨xs, ok, fun t next valid => queried_role_selection_iff.mp (transport t next valid)⟩
  · exact move byKind selected

section Execution

open Mettapedia.Machines.OrderedProtocol.Completion (SuccessPriorityRel)

variable {Context World : Type} (env : WorldEnvironment Context World)
  (label : Context) (old : World) (p : Policy) (live : List Atom) (scope : List String)
  (value : Entry.Value) (expected : Atom) (frame : Frame)
  (role : env.arguments = .historical ∨ env.arguments = kindArgumentService)
  (entry : Entry.Rel p.reentry (frame.read p value).status
    (frame.read p value).erase expected .interpret)
  {ready} {op : Entry.Value} {args : List Entry.Value}
  (shape : frame.read p value = .expression ready (op :: args))

include role entry shape

/-- An exhausted operator scan without tuple fallback delivers its
diagnostics in the current world, before any argument can act. -/
theorem refused {errors selected}
    (failed : env.arguments.selection (env.view old label) env.lookup p live scope
      (frame.read p value).erase op.erase expected frame (.exhausted errors false))
    (priority : SuccessPriorityRel (fun result : Result => isErrorAtom result.1.erase)
      ((diagnosticResults errors frame).map (readResult p)) selected) :
    let names := invocationTypeScope scope live (frame.read p value).erase expected frame.bindings
    ∃ reads, Valid (env.lookup names (env.view old label)) reads ∧
      ∀ now, Valid (env.lookup names (env.view now label)) reads →
        Stateful.AtomRel env label now live scope value expected frame
          (selected.map (publishResult p (frame.read p value).erase)) now (policy := p) := by
  obtain ⟨reads, recorded, move⟩ := selection role failed
  exact ⟨reads, recorded, fun now valid =>
    .selectionFailed entry shape (move _ env.lookup valid) priority⟩

/-- Only the operator decision and incoming frames are reused. The calls,
their world transitions and their result selection belong to the new run. -/
theorem entered {signature frames}
    (chosen : env.arguments.selection (env.view old label) env.lookup p live scope
      (frame.read p value).erase op.erase expected frame (.selected signature frames)) :
    let names := invocationTypeScope scope live (frame.read p value).erase expected frame.bindings
    ∃ reads, Valid (env.lookup names (env.view old label)) reads ∧
      ∀ now, Valid (env.lookup names (env.view now label)) reads →
        ∀ raw selected after,
          Stateful.InvocationsRel env label now live scope expected signature op args frames
            raw after (policy := p) →
          SuccessPriorityRel (fun result : Result => isErrorAtom result.1.erase)
            (raw.map (readResult p)) selected →
          Stateful.AtomRel env label now live scope value expected frame
            (selected.map (publishResult p (frame.read p value).erase)) after (policy := p) := by
  obtain ⟨reads, recorded, move⟩ := selection role chosen
  exact ⟨reads, recorded, fun now valid _ _ _ calls priority =>
    .function entry shape (move _ env.lookup valid) calls priority⟩

end Execution

/-- Duplicate and negative replies are observable independently of
whether an operator still has at least one successful typing. -/
theorem duplicate_and_negative (b : Bindings) (op ty : Atom) :
    let saved : List Read := [⟨b, op, ty, [ty, ty]⟩, ⟨b, op, op, []⟩]
    op ≠ ty →
    Valid (fun _ _ expected family => family = if expected = ty then [ty, ty] else []) saved ∧
    ¬ Valid (fun _ _ expected family => family = if expected = ty then [ty] else []) saved ∧
    ¬ Valid (fun _ _ _ family => family = [ty, ty]) saved := by
  intro saved distinct
  simp [saved, Valid, distinct]

end Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed.AdmissionReads
