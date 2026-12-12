module

public import Mettapedia.Languages.MeTTa.SpaceTheory.ReachedRuleReads
public import Mettapedia.OSLF.Syntax.CommonABTBindingSignature
public import Mettapedia.OSLF.Syntax.BindingSignatureABTReadback
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualFrameUnifier
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualGuardMatching

/-!
# Opening an authored clause in its reached telescope

The surface decoder uses the existing checked binding-tree readback. A
binding form is a choice of presentation, not an interpretation of every
expression with the same spelling. A rule-local name and a caller variable
have different owners even when their printed names agree.

The head problem is the ordinary contextual equation problem. A directional
head additionally fixes the resolved caller, through its injective embedding
in the new frame. This restriction does not apply to the subsequent body.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.ReachedScopedRules

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.GSLT.LanguageDef
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Logic.LP (ScopedVar)
open ReachedRuleReads (Clause)
open ProfiledRuleReads (Binding RuleForms)

abbrev SyntaxSignature := CommonABT.Presentation.signature Atom
abbrev Telescope (names : List String) : Ctx SyntaxSignature :=
  CommonABT.Presentation.context names.length

/-- In this atom presentation a declared unary abstraction writes its
binder followed by its body. Unregistered heads remain ordinary data. -/
structure BinderForms where
  named : List String
  preserveNames : Bool

section Decode
variable {V : Type} (declare : V → MetaArity SyntaxSignature)

abbrev Physical := SignatureIndexedABT.Term (CommonABT.Head (signature SyntaxSignature declare))
abbrev Ports := SignatureIndexedABT.Fields (CommonABT.Head (signature SyntaxSignature declare))

def constructor (token : Atom) (ports : Ports declare) : Physical declare :=
  .node ⟨(), .inl (token, CommonABT.Presentation.depths ports)⟩ ports

def hole (name : V) (ports : Ports declare) : Physical declare :=
  .node ⟨(declare name).2, .inr (.mk name)⟩ ports

/-! A surface variable first tries the lexical telescope. Only an unbound
name can be a metavariable. A nonzero-arity metavariable takes an explicit
spine; the checked readback enforces its arity and the telescope at each port. -/
mutual
def lowerSurface (forms : BinderForms) (freeName : String → Option V)
    (names : List String) (atom : Atom) : Option (Physical declare) :=
  match atom with
  | .symbol _ | .grounded _ => some (constructor declare atom .nil)
  | .var name =>
      match names.findIdx? (· == name) with
      | some index => some (.idx index)
      | none => do
        let identity ← freeName name
        if (declare identity).1.isEmpty then some (hole declare identity .nil) else none
  | .expression (.symbol head :: args) =>
    if forms.named.contains head then
      match args with
      | [.var opened, body] => do
          let nested ← lowerSurface forms freeName (opened :: names) body
          let token : Atom := if forms.preserveNames then .expression [.symbol head, .var opened]
            else .expression [.symbol head]
          some (constructor declare token (.cons 1 nested .nil))
      | _ => none
    else (lowerPorts forms freeName names (.symbol head :: args)).map (constructor declare (.expression []))
  | .expression (.var call :: args) =>
    match freeName call with
    | some identity =>
      if !names.contains call && !(declare identity).1.isEmpty then
        (lowerPorts forms freeName names args).map (hole declare identity)
      else (lowerPorts forms freeName names (.var call :: args)).map (constructor declare (.expression []))
    | none => (lowerPorts forms freeName names (.var call :: args)).map (constructor declare (.expression []))
  | .expression parts => (lowerPorts forms freeName names parts).map (constructor declare (.expression []))
termination_by sizeOf atom

def lowerPorts (forms : BinderForms) (freeName : String → Option V)
    (names : List String) (atoms : List Atom) : Option (Ports declare) :=
  match atoms with
  | [] => some .nil
  | first :: rest => do
      return .cons 0 (← lowerSurface forms freeName names first) (← lowerPorts forms freeName names rest)
termination_by sizeOf atoms
end

def readAt (names : List String) (lowered : Option (Physical declare)) :
    Option (Term (signature SyntaxSignature declare) (Telescope names) ()) :=
  lowered.bind fun tree => CommonABT.read tree (Telescope names) ()

theorem readAt_exact (names : List String) (lowered : Option (Physical declare))
    (term : Term (signature SyntaxSignature declare) (Telescope names) ()) :
    readAt declare names lowered = some term ↔ lowered = some (CommonABT.lower term) := by
  simp only [readAt, Option.bind_eq_some_iff, CommonABT.read_eq_some_iff]
  exact ⟨fun ⟨_, read, rfl⟩ => read, fun read => ⟨_, read, rfl⟩⟩

def elaborate (forms : BinderForms) (freeName : String → Option V)
    (names : List String) (atom : Atom) :
    Option (Term (signature SyntaxSignature declare) (Telescope names) ()) :=
  readAt declare names (lowerSurface declare forms freeName names atom)

end Decode

section Opening
variable {S : Signature} {Local Caller Future : Type}
variable (locals : Local → MetaArity S) (caller : Caller → MetaArity S)
variable {future : Future → MetaArity S} {Γ : Ctx S} {sort : S.Srt}

open ContextualFreshening (declarations scopedDeclarations termAt)
open ContextualSelectionViews (capturedTarget)

def equations (scope : Nat) (left : Term (signature S (declarations locals caller)) Γ sort)
    (subject : Term (signature S caller) Γ sort) :=
  [(termAt locals caller scope left, instantiate (capturedTarget locals caller) subject)]

def inFrame (answer : Assignment (scopedDeclarations locals caller) future) (scope : Nat) :
    Assignment (declarations locals caller) future
  | .inl name => answer (.inl (ScopedVar.at scope name))
  | .inr name => answer (.inr name)

theorem preserves_origin (answer : Assignment (scopedDeclarations locals caller) future)
    (scope : Nat) (template : Term (signature S (declarations locals caller)) Γ sort) :
    instantiate answer (termAt locals caller scope template) =
      instantiate (inFrame locals caller answer scope) template := by
  rw [termAt, instantiate_comp]
  congr 1
  funext key
  cases key with
  | inl name => exact instantiate_generator answer (.inl (ScopedVar.at scope name))
  | inr name => exact instantiate_generator answer (.inr name)

def callerPart (answer : Assignment (scopedDeclarations locals caller) future) :
    Assignment caller future :=
  fun key => answer (.inr key)

theorem caller_exact (answer : Assignment (scopedDeclarations locals caller) future)
    (subject : Term (signature S caller) Γ sort) :
    instantiate answer (instantiate (capturedTarget locals caller) subject) =
      instantiate (callerPart locals caller answer) subject := by
  rw [instantiate_comp]
  congr 1
  funext key
  exact instantiate_generator answer (.inr key)

/-- The two sides of the head comparison are the authored schema opened
at this use, and the caller's reached subject, not a quotation of either. -/
theorem ordinary_head_exact (scope : Nat) (head : Term (signature S (declarations locals caller)) Γ sort)
    (subject : Term (signature S caller) Γ sort) (answer : Assignment (scopedDeclarations locals caller) future) :
    ContextualFrameUnifier.Models answer (equations locals caller scope head subject) ↔
      instantiate (inFrame locals caller answer scope) head =
        instantiate (callerPart locals caller answer) subject := by
  simp only [ContextualFrameUnifier.Models, equations, List.mem_singleton, forall_eq,
    preserves_origin, caller_exact]

def combine (rule : Assignment locals future) (resolved : Assignment caller future) :
    Assignment (scopedDeclarations locals caller) future
  | .inl key => rule key.name
  | .inr key => resolved key

/-- Directional application is exactly the contextual matcher over the
resolved subject. The rule cannot create a caller-side refinement merely
to fit the head. -/
theorem directional_head_exact (scope : Nat) (head : Term (signature S (declarations locals caller)) Γ sort)
    (subject : Term (signature S caller) Γ sort) :
    ContextualGuardMatching.Matches locals (generator caller) subject (.schema head) ↔
      ∃ opening : ContextualGuardMatching.Extension caller,
        ∃ rule : Assignment locals opening.declarations,
          ContextualFrameUnifier.Models (combine locals caller rule opening.assignment)
            (equations locals caller scope head subject) := by
  unfold ContextualGuardMatching.Matches
  apply exists_congr
  intro opening
  apply exists_congr
  intro rule
  rw [ordinary_head_exact]
  have localPart : inFrame locals caller (combine locals caller rule opening.assignment) scope =
      ContextualGuardMatching.instanceAssignment locals rule opening.assignment (generator caller) := by
    funext key
    cases key with
    | inl name => rfl
    | inr name => exact (instantiate_generator opening.assignment name).symm
  rw [localPart]
  rfl

theorem directional_caller_unchanged (opening : ContextualGuardMatching.Extension caller)
    (rule : Assignment locals opening.declarations) :
    callerPart locals caller (combine locals caller rule opening.assignment) = opening.assignment := rfl

theorem separate_uses (first second : Nat) (apart : first ≠ second)
    (a b : Term (signature S (declarations locals caller)) Γ sort)
    (name : ScopedVar Local) :
    ¬ (Sum.inl name ∈ support (termAt locals caller first a) ∧
      Sum.inl name ∈ support (termAt locals caller second b)) := by
  intro shared
  exact apart ((ContextualFreshening.local_scope locals caller first a name shared.1).symm.trans
    (ContextualFreshening.local_scope locals caller second b name shared.2))

end Opening

section Authored

open ContextualFreshening (declarations scopedDeclarations termAt)

variable {Local Caller : Type}
variable (locals : Local → MetaArity SyntaxSignature) (caller : Caller → MetaArity SyntaxSignature)

structure Schema (names : List String) where
  authored : Clause
  head : Term (signature SyntaxSignature (declarations locals caller)) (Telescope names) ()
  body : Term (signature SyntaxSignature (declarations locals caller)) (Telescope names) ()

def elaborateClause (forms : BinderForms) (localKey : String → Option Local)
    (names : List String) (clause : Clause) : Option (Schema locals caller names) :=
  let ids := fun name => (localKey name).map (Sum.inl : Local → Local ⊕ Caller)
  -- The caller lends a telescope, not an interpretation of the rule's free names.
  (readAt (declarations locals caller) names
    (lowerSurface (declarations locals caller) forms ids [] clause.head)).bind fun head =>
  (readAt (declarations locals caller) names
    (lowerSurface (declarations locals caller) forms ids [] clause.body)).map fun body =>
      ⟨clause, head, body⟩

def authoredRule (forms : BinderForms) (localKey : String → Option Local)
    (rules : RuleForms) (sameHead : String → String → Bool) (head : String)
    (names : List String) (atom : Atom) : Option (Schema locals caller names) :=
  (ReachedRuleReads.read? rules sameHead head atom).bind (elaborateClause locals caller forms localKey names)

theorem authoredRule_exact (forms : BinderForms) (localKey : String → Option Local)
    (rules : RuleForms) (sameHead : String → String → Bool) (head : String)
    (names : List String) (atom : Atom) (schema : Schema locals caller names) :
    authoredRule locals caller forms localKey rules sameHead head names atom = some schema ↔
      atom = schema.authored.syntax ∧
      ProfiledRuleReads.Admits rules sameHead head atom schema.authored.mode ∧
      lowerSurface (declarations locals caller) forms (fun key => (localKey key).map Sum.inl)
        [] schema.authored.head = some (CommonABT.lower schema.head) ∧
      lowerSurface (declarations locals caller) forms (fun key => (localKey key).map Sum.inl)
        [] schema.authored.body = some (CommonABT.lower schema.body) := by
  rcases schema with ⟨clause, left, right⟩
  simp only [authoredRule, elaborateClause, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    Schema.mk.injEq]
  constructor
  · rintro ⟨_, read, _, leftRead, _, rightRead, rfl, rfl, rfl⟩
    exact ⟨(ReachedRuleReads.read_exact.mp read).1, (ReachedRuleReads.read_exact.mp read).2,
      (readAt_exact ..).mp leftRead, (readAt_exact ..).mp rightRead⟩
  · rintro ⟨written, admitted, leftRead, rightRead⟩
    exact ⟨clause, ReachedRuleReads.read_exact.mpr ⟨written, admitted⟩,
      left, (readAt_exact ..).mpr leftRead, right, (readAt_exact ..).mpr rightRead, rfl, rfl, rfl⟩

/-- Mode is read from the authored occurrence. It is not dropped by
elaboration or used to forbid what the dialect normally permits in the body. -/
def Schema.applicable {names : List String} (schema : Schema locals caller names) (scope : Nat)
    (subject : Term (signature SyntaxSignature caller) (Telescope names) ()) : Prop :=
  match schema.authored.mode with
  | .unify => ContextualFrameUnifier.Solvable (equations locals caller scope schema.head subject)
  | .matchHead => ContextualGuardMatching.Matches locals (generator caller) subject (.schema schema.head)

def Schema.bodyAt {names : List String} (schema : Schema locals caller names) (scope : Nat) :
    Term (signature SyntaxSignature (scopedDeclarations locals caller)) (Telescope names) () :=
  termAt locals caller scope schema.body

theorem checked_body_at {names : List String} {Future : Type}
    {future : Future → MetaArity SyntaxSignature} (schema : Schema locals caller names)
    (scope : Nat) (answer : Assignment (scopedDeclarations locals caller) future) :
    instantiate answer (schema.bodyAt locals caller scope) =
      instantiate (inFrame locals caller answer scope) schema.body :=
  preserves_origin locals caller answer scope schema.body

/-- Evidence that the dialect may enter this authored body. Only the
operator-head comparison is constrained by the directional form. -/
inductive HeadFiring {names : List String} (schema : Schema locals caller names) (scope : Nat)
    (subject : Term (signature SyntaxSignature caller) (Telescope names) ()) where
  | ordinary {Future : Type} (declare : Future → MetaArity SyntaxSignature)
      (answer : Assignment (scopedDeclarations locals caller) declare)
      (mode : schema.authored.mode = .unify)
      (matched : ContextualFrameUnifier.Models answer (equations locals caller scope schema.head subject))
  | directional (opening : ContextualGuardMatching.Extension caller)
      (rule : Assignment locals opening.declarations)
      (mode : schema.authored.mode = .matchHead)
      (matched : ContextualFrameUnifier.Models (combine locals caller rule opening.assignment)
        (equations locals caller scope schema.head subject))

theorem head_firing_exact {names : List String} {schema : Schema locals caller names} {scope : Nat}
    {subject : Term (signature SyntaxSignature caller) (Telescope names) ()} :
    Nonempty (HeadFiring locals caller schema scope subject) ↔
      schema.applicable locals caller scope subject := by
  constructor
  · rintro ⟨entry⟩
    cases entry with
    | ordinary declare answer mode matched =>
      exact by simpa only [Schema.applicable, mode] using ContextualFrameUnifier.solvable_of_model matched
    | directional opening rule mode matched =>
      exact by
        rw [Schema.applicable, mode, directional_head_exact locals caller scope]
        exact ⟨opening, rule, matched⟩
  · intro admits
    cases mode : schema.authored.mode with
    | unify =>
      rw [Schema.applicable, mode] at admits
      obtain ⟨_, declare, answer, matched⟩ := admits
      exact ⟨.ordinary declare answer mode matched⟩
    | matchHead =>
      rw [Schema.applicable, mode, directional_head_exact locals caller scope] at admits
      obtain ⟨opening, rule, matched⟩ := admits
      exact ⟨.directional opening rule mode matched⟩

abbrev ScopedBody (names : List String) :=
  (Future : Type) × (declare : Future → MetaArity SyntaxSignature) ×
    Term (signature SyntaxSignature declare) (Telescope names) ()

def HeadFiring.body {names : List String} {schema : Schema locals caller names} {scope : Nat}
    {subject : Term (signature SyntaxSignature caller) (Telescope names) ()} :
    HeadFiring locals caller schema scope subject → ScopedBody names
  | .ordinary declare answer _ _ =>
    ⟨_, declare, instantiate answer (schema.bodyAt locals caller scope)⟩
  | .directional opening rule _ _ =>
    ⟨_, opening.declarations, instantiate (combine locals caller rule opening.assignment)
      (schema.bodyAt locals caller scope)⟩

theorem entered_body_is_scoped {names : List String} {schema : Schema locals caller names} {scope : Nat}
    {subject : Term (signature SyntaxSignature caller) (Telescope names) ()}
    (selected : HeadFiring locals caller schema scope subject) :
    (CommonABT.lower (selected.body locals caller).2.2).supportedAt (Telescope names).length = true :=
  CommonABT.lower_scoped (S := signature SyntaxSignature (selected.body locals caller).2.1)
    (selected.body locals caller).2.2

/-- Even equal declarations in the same word open different rule-local
names. A later word allocates beyond the still-occupied openings. -/
theorem separate_alternative_frames {names : List String} {count : Nat}
    (occupied : Finset Nat) {i j : Fin count} (different : i ≠ j)
    (first later : Schema locals caller names) (localName : ScopedVar Local) :
    ¬ (Sum.inl localName ∈ support (first.bodyAt locals caller (ContextualActivationScopes.scopeAt occupied i)) ∧
      Sum.inl localName ∈ support (later.bodyAt locals caller (ContextualActivationScopes.scopeAt occupied j))) :=
  separate_uses locals caller _ _
    (ContextualActivationScopes.different_ports_have_different_scopes occupied different)
    first.body later.body localName

variable {Member Entry : Type}

def elaborateChoices (forms : BinderForms) (localKey : String → Option Local) (names : List String)
    (selected : List (ReachedRuleReads.Source Member Entry × Clause)) :
    Option (List (ReachedRuleReads.Source Member Entry × Schema locals caller names)) :=
  selected.mapM fun (origin, clause) =>
    (elaborateClause locals caller forms localKey names clause).map (origin, ·)

theorem elaborateChoices_keeps_order (forms : BinderForms) (localKey : String → Option Local)
    (names : List String) (selected : List (ReachedRuleReads.Source Member Entry × Clause))
    (chosen : List (ReachedRuleReads.Source Member Entry × Schema locals caller names))
    (elaborated : elaborateChoices locals caller forms localKey names selected = some chosen) :
    chosen.map (fun (origin, schema) => (origin, schema.authored)) = selected := by
  induction selected generalizing chosen with
  | nil => cases elaborated; rfl
  | cons first later ih =>
    rcases first with ⟨origin, clause⟩
    rw [elaborateChoices, List.mapM_cons] at elaborated
    change (do
      let first ← (elaborateClause locals caller forms localKey names clause).map (origin, ·)
      let tail ← elaborateChoices locals caller forms localKey names later
      some (first :: tail)) = some chosen at elaborated
    cases head : elaborateClause locals caller forms localKey names clause with
    | none => simp [head] at elaborated
    | some schema =>
      have authored : schema.authored = clause := by
        unfold elaborateClause at head
        rw [Option.bind_eq_some_iff] at head
        obtain ⟨h, _, eq⟩ := head
        obtain ⟨b, _, emitted⟩ := Option.map_eq_some_iff.mp eq
        cases emitted
        rfl
      cases tail : elaborateChoices locals caller forms localKey names later with
      | none => simp [head, tail] at elaborated
      | some rest =>
        rw [head, tail] at elaborated
        change some ((origin, schema) :: rest) = some chosen at elaborated
        cases elaborated
        simp [authored, ih rest tail]

theorem ordered_scoped_postings (forms : BinderForms) (localKey : String → Option Local)
    (rules : RuleForms) (sameHead : String → String → Bool) (head : String)
    (names : List String) (atomOf : Entry → Atom) (view : EquationCursorEditTraces.View Member Entry)
    (chosen : List (ReachedRuleReads.Source Member Entry × Schema locals caller names))
    (accepted : elaborateChoices locals caller forms localKey names
      (ReachedRuleReads.fromPostings rules sameHead head atomOf view) = some chosen) :
    chosen.map (fun (origin, schema) => (origin, schema.authored)) =
      ReachedRuleReads.reached rules sameHead head atomOf view := by
  rw [← ReachedRuleReads.postings_exact]
  exact elaborateChoices_keeps_order locals caller forms localKey names _ chosen accepted

end Authored

namespace Controls

open ContextualFreshening (declarations scopedDeclarations)
open Atoms (Content)

abbrev zeroArity (_ : String) : MetaArity SyntaxSignature := ([], ())
def forms : BinderForms := ⟨["lambda"], false⟩
def extended : RuleForms := ⟨true, true⟩
def plain : RuleForms := ⟨false, true⟩
def byName : String → Option String := some

def atomCall (name : String) (argument : Atom) : Atom := .expression [.symbol name, argument]
def abstract (name : String) (body : Atom) : Atom := .expression [.symbol "lambda", .var name, body]

def literal {V : Type} {decl : V → MetaArity SyntaxSignature} {Γ : Ctx SyntaxSignature}
    (a : Atom) : Term (signature SyntaxSignature decl) Γ () :=
  .op (.inl (a, [])) .nil

def call {V : Type} {decl : V → MetaArity SyntaxSignature} {Γ : Ctx SyntaxSignature}
    (head : String) (operand : Term (signature SyntaxSignature decl) Γ ()) :
    Term (signature SyntaxSignature decl) Γ () :=
  .op (.inl (.expression [], [0, 0])) (.cons (literal (.symbol head)) (.cons operand .nil))

def abstraction {V : Type} {decl : V → MetaArity SyntaxSignature} {Γ : Ctx SyntaxSignature}
    (body : Term (signature SyntaxSignature decl) (() :: Γ) ()) :
    Term (signature SyntaxSignature decl) Γ () :=
  .op (.inl (.expression [.symbol "lambda"], [1])) (.cons body .nil)

def fixed (mode : Binding) : Schema zeroArity zeroArity [] :=
  ⟨⟨mode, atomCall "f" (.symbol "a"), .symbol "done"⟩,
    call "f" (literal (.symbol "a")), literal (.symbol "done")⟩

def passThrough : Schema zeroArity zeroArity [] :=
  ⟨⟨.matchHead, atomCall "f" (.var "x"), .var "x"⟩,
    call "f" (generator (declarations zeroArity zeroArity) (.inl "x")),
    generator (declarations zeroArity zeroArity) (.inl "x")⟩

def openCall : Term (signature SyntaxSignature zeroArity) [] () :=
  call "f" (generator zeroArity "u")

theorem authored_fixed_reads :
    authoredRule zeroArity zeroArity forms byName extended (· == ·) "f" []
      (fixed .unify).authored.syntax = some (fixed .unify) ∧
    authoredRule zeroArity zeroArity forms byName extended (· == ·) "f" []
      (fixed .matchHead).authored.syntax = some (fixed .matchHead) := by
  constructor <;> apply (authoredRule_exact ..).mpr <;>
    refine ⟨rfl, ?_, ?_, ?_⟩
  · exact .ordinary _ _ rfl
  · simp [forms, fixed, atomCall, lowerSurface, lowerPorts]; rfl
  · simp [fixed, lowerSurface]; rfl
  · exact .directional _ _ rfl rfl
  · simp [forms, fixed, atomCall, lowerSurface, lowerPorts]; rfl
  · simp [fixed, lowerSurface]; rfl

theorem authored_plain_profile_refuses_directional :
    authoredRule zeroArity zeroArity forms byName plain (· == ·) "f" []
      passThrough.authored.syntax = none := rfl

theorem ordinary_refines_open_caller :
    (fixed .unify).applicable zeroArity zeroArity 4 openCall := by
  let answer : Assignment (scopedDeclarations zeroArity zeroArity) zeroArity :=
    combine zeroArity zeroArity (generator zeroArity) (fun key =>
      if key = "u" then literal (.symbol "a") else generator zeroArity key)
  refine ContextualFrameUnifier.solvable_of_model (candidate := answer) ?_
  apply (ordinary_head_exact ..).mpr
  rfl

theorem directional_cannot_refine_open_caller :
    ¬ (fixed .matchHead).applicable zeroArity zeroArity 4 openCall := by
  intro reachable
  obtain ⟨opening, rule, matched⟩ :=
    (directional_head_exact zeroArity zeroArity 4 (fixed .matchHead).head openCall).mp reachable
  have compare := (ordinary_head_exact ..).mp matched
  have different : literal (decl := opening.declarations) (Γ := []) (.symbol "a") ≠
      opening.assignment "u" := by
    intro same
    have support_cast {V : Type} {decl : V → MetaArity SyntaxSignature}
        {a b : MetaArity SyntaxSignature} (h : a = b)
        (term : Term (signature SyntaxSignature decl) a.1 a.2) :
        support (castMetaBody h term) = support term := by cases h; rfl
    have privateKey : support (opening.assignment "u") = [opening.name "u"] := by
      simp only [ContextualGuardMatching.Extension.assignment, reindex, support_cast, support_generator]
    have neutral : [] = [opening.name "u"] :=
      (congrArg (fun term => support term) same).trans privateKey
    cases neutral
  apply different
  have callerImage : instantiate (callerPart zeroArity zeroArity
        (combine zeroArity zeroArity rule opening.assignment)) (generator zeroArity "u") =
      opening.assignment "u" :=
    instantiate_generator (callerPart zeroArity zeroArity
      (combine zeroArity zeroArity rule opening.assignment)) "u"
  have subject : instantiate (callerPart zeroArity zeroArity
        (combine zeroArity zeroArity rule opening.assignment)) openCall =
      call "f" (opening.assignment "u") := by
    change call "f" (instantiate (callerPart zeroArity zeroArity
      (combine zeroArity zeroArity rule opening.assignment)) (generator zeroArity "u")) = _
    rw [callerImage]
  have compare' : call "f" (Γ := []) (literal (.symbol "a")) = call "f" (opening.assignment "u") := by
    rw [subject] at compare
    exact compare
  have compared : CommonABT.lower (Γ := []) (sort := ())
        (literal (decl := opening.declarations) (.symbol "a")) =
      CommonABT.lower (opening.assignment "u") := by
    have both := congrArg (fun term => CommonABT.lower term) compare'
    simp only [call, CommonABT.lower, CommonABT.lowerArgs, SignatureIndexedABT.Term.node.injEq,
      SignatureIndexedABT.Fields.cons.injEq, and_true, true_and] at both
    exact both
  exact CommonABT.lower_injective _ _ compared

theorem directional_schema_returns_the_same_open_caller :
    let opening := ContextualGuardMatching.Extension.identity zeroArity
    let localBody : Assignment zeroArity opening.declarations := fun _ => generator zeroArity "u"
    let answer := combine zeroArity zeroArity localBody opening.assignment
    ContextualFrameUnifier.Models answer (equations zeroArity zeroArity 4 passThrough.head openCall) ∧
      instantiate answer (passThrough.bodyAt zeroArity zeroArity 4) = generator zeroArity "u" := by
  dsimp only
  refine ⟨(ordinary_head_exact ..).mpr ?_, ?_⟩
  · rfl
  · rfl

theorem a_matching_schema_is_not_the_callers_binder :
    let atom := (Content.directed (atomCall "f" (.var "x")) (.var "x")).syntax
    (authoredRule zeroArity zeroArity forms byName extended (· == ·) "f" ["x"] atom).map
      (fun result => support result.body) = some [.inl "x"] := by
  cbv

theorem lexical_shadowing_at_the_reached_site :
    lowerSurface zeroArity forms byName ["inner", "x"] (abstract "x" (.var "x")) =
      some (constructor zeroArity (.expression [.symbol "lambda"]) (.cons 1 (.idx 0) .nil)) ∧
    lowerSurface zeroArity forms byName ["inner", "x"] (abstract "y" (.var "x")) =
      some (constructor zeroArity (.expression [.symbol "lambda"]) (.cons 1 (.idx 2) .nil)) := by
  exact ⟨by cbv, by cbv⟩

def forbidsCapture : Schema zeroArity zeroArity [] :=
  ⟨⟨.matchHead, atomCall "f" (abstract "x" (.var "hole")), .symbol "done"⟩,
    call "f" (abstraction (.op (.inr (.mk (.inl "hole"))) .nil)), literal (.symbol "done")⟩

theorem capture_test_comes_from_the_written_clause :
    authoredRule zeroArity zeroArity forms byName extended (· == ·) "f" []
      forbidsCapture.authored.syntax = some forbidsCapture := by
  apply (authoredRule_exact ..).mpr
  exact ⟨rfl, .directional _ _ rfl rfl, by cbv, by cbv⟩

private theorem closed_body_cannot_be_a_bound_reference {T : Signature} {Γ : Ctx T} {s : T.Srt}
    (under : Sub T [] Γ) (body : Term T [] s) (index : Nat) :
    CommonABT.lower (Mettapedia.OSLF.Binding.bind under body) ≠ .idx index := by
  intro same
  cases body with
  | var impossible => exact nomatch impossible
  | op tag fields => cases same

theorem rigid_match_refuses_scope_escape :
    ¬ forbidsCapture.applicable zeroArity zeroArity 4
      (call "f" (abstraction (.var .zero))) := by
  let subject : Term (signature SyntaxSignature zeroArity) [] () :=
    call "f" (abstraction (.var .zero))
  intro attempted
  obtain ⟨opening, rule, matched⟩ :=
    (directional_head_exact zeroArity zeroArity 4 forbidsCapture.head subject).mp attempted
  have compare := (ordinary_head_exact ..).mp matched
  have shape := congrArg (fun term => CommonABT.lower term) compare
  simp only [forbidsCapture, subject, call, literal, abstraction, instantiate, instantiateArgs,
    inFrame, combine, CommonABT.lower, CommonABT.lowerArgs, SignatureIndexedABT.Term.node.injEq,
    SignatureIndexedABT.Fields.cons.injEq, and_true, true_and] at shape
  exact closed_body_cannot_be_a_bound_reference _ _ _ shape

abbrev unaryArity (_ : String) : MetaArity SyntaxSignature := ([()], ())

def boundSlot : Term (signature SyntaxSignature (declarations unaryArity zeroArity)) [()] () :=
  .op (.inr (.mk (.inl "capture"))) (.cons (.var .zero) .nil)

def opensBinder : Schema unaryArity zeroArity [] :=
  ⟨⟨.matchHead, atomCall "f" (abstract "x" (.expression [.var "capture", .var "x"])),
      abstract "y" (.expression [.var "capture", .var "y"])⟩,
    call "f" (abstraction boundSlot), abstraction boundSlot⟩

theorem a_declared_binder_dependency_moves_without_capture :
    authoredRule unaryArity zeroArity forms byName extended (· == ·) "f" []
      opensBinder.authored.syntax = some opensBinder ∧
      ∃ opening : HeadFiring unaryArity zeroArity opensBinder 4
        (call "f" (abstraction (.var .zero))),
        opening.body unaryArity zeroArity =
          ⟨String, zeroArity, abstraction (.var .zero)⟩ := by
  constructor
  · apply (authoredRule_exact ..).mpr
    exact ⟨rfl, .directional _ _ rfl rfl, by cbv, by cbv⟩
  · let caller := ContextualGuardMatching.Extension.identity zeroArity
    let rule : Assignment unaryArity caller.declarations := fun _ => .var .zero
    exact ⟨.directional caller rule rfl ((ordinary_head_exact ..).mpr rfl), rfl⟩

def mixed : EquationCursorEditTraces.View Unit (Nat × Atom) :=
  ⟨fun _ => [(1, (fixed .unify).authored.syntax), (2, passThrough.authored.syntax),
    (3, (fixed .unify).authored.syntax), (4, (fixed .matchHead).authored.syntax)],
    fun _ => 0, (), []⟩

theorem mixed_authored_occurrences_open_in_order :
    (elaborateChoices zeroArity zeroArity forms byName []
      (ReachedRuleReads.fromPostings extended (· == ·) "f" Prod.snd mixed)).map
        (List.map fun (origin, schema) => (origin.2.1, schema.authored.mode)) =
      some [(1, .unify), (2, .matchHead), (3, .unify), (4, .matchHead)] := by
  rw [ReachedRuleReads.postings_exact]
  decide +kernel

end Controls
end Mettapedia.Languages.MeTTa.SpaceTheory.ReachedScopedRules
