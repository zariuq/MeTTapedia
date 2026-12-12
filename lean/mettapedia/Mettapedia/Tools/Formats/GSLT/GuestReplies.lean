module

public import Mettapedia.GSLT.Compilation.PrivateCalls.Source.BetaRootCalls
public import Mettapedia.Tools.Formats.GSLT.TermGraph
public import Mettapedia.GSLT.Compilation.EvaluationLocalMeteredCalls
public import Mettapedia.GSLT.Compilation.EvaluationLocalWordBeta
public import Mettapedia.Tools.Formats.GSLT.RootJournal
public import Mettapedia.Data.List.ExceptMapM
public import Mettapedia.Data.List.OptionMapMReflection

/-! # Scope-aware readback of guest replies -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.GuestDepth

open Mettapedia.Tools.Formats.GSLT

open Lean (Json)
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.OSLF.MeTTaIL.Substitution (liftBVars liftBVarsList_eq_map lowerBVars? lowerBVars?_liftBVars)
open Control.LocalStrategy (Config Path)
open Control.LocalStrategy.Budget (Run)
open EvaluationLocalMeteredCalls (Outcome)
open EvaluationLocalWords (Program)
open EvaluationLocalWords.Beta (Names)


structure Reply where
  subject : Pattern
  history : List Pattern
  remaining : Nat
  pending : Bool
  deriving DecidableEq, Repr

abbrev Answer := List Pattern × Pattern

def Reply.answer (reply : Reply) : Answer := (reply.history, reply.subject)

structure Packet where
  replies : List Reply
  work : Nat
  closed : Bool

protected def clean (t : Pattern) : Pattern := t.eraseBinderMetadata
open Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.GuestDepth (clean)

protected def witnessKey (beta : Option Names) (w : Witness) : Option Pattern :=
  match beta with
  | none => PrivateCalls.Queries.Root.key w
  | some names => do
    let .rule _ captures [] := w | none
    let body ← captures.lookup names.body
    let argument ← captures.lookup names.arg
    return .apply "PcBeta" [clean body,clean argument]
open Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.GuestDepth (witnessKey)

protected def historyKey (p : Program) (history : List Witness) : Option (List Pattern) :=
  history.mapM (witnessKey (betaNames p))
open Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.GuestDepth (historyKey)

def answerKey (p : Program) (history : List Witness) (value : Pattern) : Option Answer :=
  (historyKey p history).map (·, clean value)

def rootReplyKey (p : Program) (reply : Witness × Pattern) : Option PrivateCalls.Queries.Root.WireAnswer :=
  match betaNames p with
  | none => PrivateCalls.Queries.Root.observeAnswer reply
  | some names => (witnessKey (some names) reply.1).map (clean reply.2, ·)

theorem answerKey_length {p history value answer} (h : answerKey p history value = some answer) :
    answer.1.length = history.length := by
  obtain ⟨keys,written,rfl⟩ := Option.map_eq_some_iff.mp h
  exact (Mettapedia.Data.List.option_mapM_forall₂ _ _ _ written).length_eq.symm

def project (p : Program) (fuel : Nat) (outcome : Outcome Pattern Witness) : Option Reply := do
  let history ← historyKey p outcome.1
  let remaining := fuel - outcome.1.length
  match outcome.2 with
  | .answer value => return ⟨clean value, history, remaining, false⟩
  | .pending redex _ => return ⟨clean redex, history, remaining, true⟩

theorem project_answer {p fuel history value answer} (h : answerKey p history value = some answer) :
    project p fuel (history, .answer value) = some ⟨answer.2, answer.1, fuel - history.length, false⟩ := by
  obtain ⟨keys,written,rfl⟩ := Option.map_eq_some_iff.mp h
  simp [project,written]

theorem projected_answer {p fuel outcome reply} (written : project p fuel outcome = some reply)
    (done_ : reply.pending = false) :
    ∃ value, outcome.2 = .answer value ∧ answerKey p outcome.1 value = some reply.answer := by
  obtain ⟨history,result⟩ := outcome
  cases encoded : historyKey p history with
  | none => simp [project,encoded] at written
  | some keys =>
    cases result with
    | answer value =>
      simp [project,encoded] at written
      subst reply
      exact ⟨value,rfl,by simp [answerKey,Reply.answer,encoded]⟩
    | pending redex candidate =>
      simp [project,encoded] at written
      subst reply
      cases done_

protected def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10) else none
open Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.GuestDepth (hexDigit)

protected def hexBytes : List Char → Option (List UInt8)
  | [] => some []
  | high :: low :: rest => do
    let value := 16 * (← hexDigit high) + (← hexDigit low)
    return value.toUInt8 :: (← Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.GuestDepth.hexBytes rest)
  | [_] => none
open Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.GuestDepth (hexBytes)

protected def freeName (text : String) : Except String String := do
  let some bytes := hexBytes text.toList | throw "invalid hexadecimal variable name in private wave"
  let some name := String.fromUTF8? ⟨bytes.toArray⟩ | throw "invalid UTF-8 variable name in private wave"
  return name
open Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.GuestDepth (freeName)

protected def graphReader : TermGraph.Reader Pattern :=
  ⟨fun label children => pure (.apply label children), fun index => pure (.bvar index)⟩
open Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.GuestDepth (graphReader)

inductive ScopeView where
  | outer
  | rigid
  | indices (depth : Nat)
  deriving DecidableEq

protected def ScopeView.ambient : ScopeView → Nat
  | .indices depth => depth
  | .outer | .rigid => 0

protected def ScopeView.free (scope : ScopeView) (name : String) : Pattern :=
  .fvar (if scope = .rigid then "free/" ++ name else name)

def ScopeView.opened (scope : ScopeView) (localDepth level : Nat) : Except String Pattern :=
  match scope with
  | .outer => .error "opened name lies outside the outer answer"
  | .rigid => .ok (.fvar ("opened/" ++ toString level))
  | .indices depth =>
    if level < depth then .ok (.bvar (localDepth + (depth - (level + 1))))
    else .error "opened level lies outside the caller's scope"

theorem ScopeView.opened_at_fresh_level (depth localDepth : Nat) :
    (ScopeView.indices (depth + 1)).opened localDepth depth = .ok (.bvar localDepth) := by
  simp [ScopeView.opened]

theorem ScopeView.opened_under_reclosure {depth level : Nat} (earlier : level < depth) (localDepth : Nat) :
    (ScopeView.indices (depth + 1)).opened localDepth level =
      (ScopeView.indices depth).opened (localDepth + 1) level := by
  have extended : level < depth + 1 := by omega
  simp only [ScopeView.opened,ite_eq_left earlier,ite_eq_left extended,Except.ok.injEq,Pattern.bvar.injEq]
  omega

protected def readTerm (constructors : Array GrammarRule) (usesBinders : Bool) (scope : ScopeView)
    (depth : Nat) (raw : Pattern) : Except String Pattern := do
  match raw with
  | .bvar index =>
    if usesBinders && index < depth then .ok (.bvar index)
    else .error "local variable lies outside its native binder"
  | .apply "PcBinder" [body] =>
    if usesBinders then (Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.GuestDepth.readTerm constructors usesBinders scope (depth + 1) body).map (.lambda none)
    else .error "unexpected binder in first-order wave"
  | .apply "PcAmbient" [.apply offset []] =>
    if usesBinders then
      match offset.toNat? with
      | some index => .ok (.bvar (depth + scope.ambient + index))
      | none => .error "invalid ambient variable index"
    else .error "unexpected ambient variable in first-order wave"
  | .apply "PcFree" [.apply bytes []] =>
    if usesBinders then (freeName bytes).map scope.free
    else .error "unexpected free variable in first-order wave"
  | .apply "PcOpened" [.apply ordinal []] =>
    if usesBinders then
      match ordinal.toNat? with
      | some id =>
        if ordinal == toString id then scope.opened depth id
        else .error "invalid opened name identity"
      | none => .error "invalid opened name identity"
    else .error "unexpected opened name in a first-order term"
  | .apply label fields =>
    let some ordinal := TermGraph.taggedOrdinal "PcCtor" label | throw s!"unexpected term label {label}"
    let some row := constructors[ordinal]? | throw s!"unknown constructor {label}"
    if row.params.length == fields.length then
      (fields.attach.mapM fun child => Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.GuestDepth.readTerm constructors usesBinders scope depth child.val).map (.apply row.label)
    else .error s!"wrong arity for {row.label}"
  | _ => throw "unexpected term in private wave"
termination_by sizeOf raw
decreasing_by
  · simp_wf
  · have smaller := List.sizeOf_lt_of_mem child.property
    simp_wf; omega
open Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.GuestDepth (readTerm)

private structure ScopeTransport (source target : ScopeView) where
  term : Nat → Pattern → Pattern
  localVar : ∀ k i, i < k → term k (.bvar i) = .bvar i
  ambientVar : ∀ k i, term k (.bvar (k + source.ambient + i)) = .bvar (k + target.ambient + i)
  freeVar : ∀ k name, term k (source.free name) = target.free name
  openedVar : ∀ k level decoded, source.opened k level = .ok decoded →
    target.opened k level = .ok (term k decoded)
  binder : ∀ k body, term k (.lambda none body) = .lambda none (term (k+1) body)
  constructorTerm : ∀ k c children, term k (.apply c children) = .apply c (children.map (term k))

private theorem mapM_translate {A B : Type} {first second : A → Except String B} (f : B → B)
    {inputs : List A} {outputs : List B} (read : inputs.mapM first = .ok outputs)
    (same : ∀ input output, first input = .ok output → second input = .ok (f output)) :
    inputs.mapM second = .ok (outputs.map f) := by
  have paired := Mettapedia.Data.List.mapM_success_forall₂ first inputs outputs read
  clear read
  induction paired with
  | nil => rfl
  | cons head _ tail =>
    simp only [List.mapM_cons,same _ _ head,bind,Except.bind,tail,pure,Except.pure,List.map_cons]

private theorem readTerm_transport {constructors : Array GrammarRule} {usesBinders : Bool}
    {source target : ScopeView} (transport : ScopeTransport source target) (depth : Nat) (raw : Pattern)
    {decoded : Pattern} (read : readTerm constructors usesBinders source depth raw = .ok decoded) :
    readTerm constructors usesBinders target depth raw = .ok (transport.term depth decoded) := by
  rw [readTerm.eq_def] at read ⊢
  split at read
  next index =>
    by_cases valid : (usesBinders && decide (index < depth)) = true
    · have inside : index < depth := of_decide_eq_true (Bool.and_eq_true_iff.mp valid).2
      obtain rfl : .bvar index = decoded := by simpa only [ite_eq_left valid,Except.ok.injEq] using read
      simp only [ite_eq_left valid,transport.localVar _ _ inside]
    · simp only [ite_eq_right valid] at read; cases read
  next body =>
    cases usesBinders
    · cases read
    · cases child : readTerm constructors true source (depth+1) body with
      | error reason => simp [child,Except.map] at read
      | ok value =>
        obtain rfl : .lambda none value = decoded := by
          simpa [child,Except.map] using read
        have transported := readTerm_transport transport (depth+1) body child
        simp [transported,Except.map,transport.binder]
  next offset =>
    cases usesBinders
    · cases read
    · cases index : offset.toNat? with
      | none => simp [index] at read
      | some value =>
        obtain rfl : .bvar (depth + source.ambient + value) = decoded := by
          simpa [index] using read
        simp [transport.ambientVar]
  next bytes =>
    cases usesBinders
    · cases read
    · cases name : freeName bytes with
      | error reason => simp [name,Except.map] at read
      | ok value =>
        obtain rfl : source.free value = decoded := by
          simpa [name,Except.map] using read
        simp [Except.map,transport.freeVar]
  next ordinal =>
    cases usesBinders
    · cases read
    · cases level : ordinal.toNat? with
      | none => simp [level] at read
      | some value =>
        by_cases canonical : (ordinal == toString value) = true
        · have localRead : source.opened depth value = .ok decoded := by
            simpa only [level,ite_true,ite_eq_left canonical] using read
          simpa only [ite_true,ite_eq_left canonical] using transport.openedVar depth value decoded localRead
        · simp only [level,ite_true,ite_eq_right canonical] at read; cases read
  next label fields _ _ _ _ =>
    cases ordinal : TermGraph.taggedOrdinal "PcCtor" label with
    | none => simp only [ordinal] at read; cases read
    | some index =>
      cases found : constructors[index]? with
      | none => simp only [ordinal,found] at read; cases read
      | some row =>
        by_cases arity : row.params.length = fields.length
        · have correct : (row.params.length == fields.length) = true := by simp [arity]
          simp only [ordinal,found,correct,ite_true] at read ⊢
          cases children : fields.attach.mapM (fun child => readTerm constructors usesBinders source depth child.val) with
          | error reason => simp [children,Except.map] at read
          | ok terms =>
            obtain rfl : .apply row.label terms = decoded := by simpa [children,Except.map] using read
            have mapped := mapM_translate (transport.term depth) children
              (fun child value got => readTerm_transport transport depth child.val got)
            simp [mapped,Except.map,transport.constructorTerm]
        · have wrong : (row.params.length == fields.length) = false := by simp [arity]
          simp [ordinal,found,wrong] at read
  next _ _ _ => cases read
termination_by sizeOf raw
decreasing_by
  all_goals subst raw
  · simp_wf
  · have smaller := List.sizeOf_lt_of_mem child.property
    simp_wf
    omega

private def scopeShift (ambient shift : Nat) :
    ScopeTransport (.indices ambient) (.indices (ambient + shift)) where
  term k := liftBVars k shift
  localVar k i inside := by simp [liftBVars,Nat.not_le.mpr inside]
  ambientVar k i := by
    have outside : k ≤ k + ambient + i := by omega
    simp only [ScopeView.ambient]
    rw [liftBVars,ite_eq_left outside,Pattern.bvar.injEq]
    omega
  freeVar _ name := by simp [ScopeView.free,liftBVars]
  openedVar k level decoded read := by
    by_cases present : level < ambient
    · obtain rfl : .bvar (k + (ambient - (level+1))) = decoded := by
        simpa [ScopeView.opened,present] using read
      have extended : level < ambient + shift := by omega
      simp only [ScopeView.opened,ite_eq_left extended,liftBVars,Nat.le_add_right,ite_true,
        Except.ok.injEq,Pattern.bvar.injEq]
      omega
    · simp [ScopeView.opened,present] at read
  binder _ _ := rfl
  constructorTerm k _ children := by
    simp only [liftBVars,liftBVarsList_eq_map]

/-- In the guest's rigid reading, an opened name is a level, an external
    index is relative to the surrounding scope, and authored free names
    have their own namespace. Local binders continue to bind by index. -/
def ScopeView.rigidify (ambient cutoff : Nat) : Pattern → Pattern
  | .bvar index =>
    if index < cutoff then .bvar index
    else if index < cutoff + ambient then .fvar ("opened/" ++ toString (ambient - (index - cutoff + 1)))
    else .bvar (index - ambient)
  | .fvar name => .fvar ("free/" ++ name)
  | .apply ctor args => .apply ctor (args.map (rigidify ambient cutoff))
  | .lambda name body => .lambda name (rigidify ambient (cutoff+1) body)
  | .multiLambda binders names body => .multiLambda binders names (rigidify ambient (cutoff+binders) body)
  | .subst body replacement => .subst (rigidify ambient (cutoff+1) body) (rigidify ambient cutoff replacement)
  | .collection kind terms tail => .collection kind (terms.map (rigidify ambient cutoff)) tail
termination_by term => sizeOf term

private def scopeRigid (ambient : Nat) : ScopeTransport (.indices ambient) .rigid where
  term := ScopeView.rigidify ambient
  localVar k i inside := by simp [ScopeView.rigidify,inside]
  ambientVar k i := by
    have outside : ¬k + ambient + i < k := by omega
    have external : ¬k + ambient + i < k + ambient := by omega
    simp only [ScopeView.rigidify,ScopeView.ambient,ite_eq_right outside,ite_eq_right external,
      Nat.add_zero,Pattern.bvar.injEq]
    omega
  freeVar _ name := by simp [ScopeView.free,ScopeView.rigidify]
  openedVar k level decoded read := by
    by_cases present : level < ambient
    · obtain rfl : .bvar (k + (ambient - (level+1))) = decoded := by
        simpa [ScopeView.opened,present] using read
      have opened : k + (ambient - (level+1)) < k + ambient := by omega
      have outside : ¬k + (ambient - (level+1)) < k := by omega
      have levelIndex : ambient - (k + (ambient - (level+1)) - k + 1) = level := by omega
      simp only [ScopeView.rigidify,ScopeView.opened,ite_eq_right outside,ite_eq_left opened,levelIndex]
    · simp [ScopeView.opened,present] at read
  binder k body := by rw [ScopeView.rigidify]
  constructorTerm k ctor children := by rw [ScopeView.rigidify]

protected def readPending (constructors : Array GrammarRule) (usesBinders : Bool) (scope : ScopeView)
    (depth : Nat) (raw : Pattern) : Except String Pattern :=
  match raw with
  | .apply "PcBinder" [body] =>
    if usesBinders then Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.GuestDepth.readPending constructors usesBinders scope (depth + 1) body else throw "unexpected scoped cut"
  | value => readTerm constructors usesBinders scope depth value
termination_by sizeOf raw
decreasing_by simp_wf
open Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.GuestDepth (readPending)

protected def premisePort : Pattern → Bool
  | .apply label _ => label == "PcPremise"
  | _ => false
open Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.GuestDepth (premisePort)

protected def readKey (constructors : Array GrammarRule) (usesBinders : Bool) (scope : ScopeView) (depth : Nat) (raw : Pattern) :
    Except String Pattern := do
  if usesBinders then
    match raw with
    | .apply label captures =>
      match TermGraph.taggedOrdinal "PcProof" label with
      | some _ =>
        (captures.attach.mapM fun field =>
          if premisePort field.val then Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.GuestDepth.readKey constructors true scope depth field.val
          else readTerm constructors true scope depth field.val).map (.apply label)
      | none =>
        match label,captures with
        | "PcBeta", [.apply "PcBinder" [body],argument] =>
          return .apply "PcBeta"
            [← readTerm constructors true scope (depth + 1) body, ← readTerm constructors true scope depth argument]
        | "PcPremise", [reply] => return .apply "PcPremise" [← Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.GuestDepth.readKey constructors true scope depth reply]
        | "PcBinder", [body] => (Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.GuestDepth.readKey constructors true scope (depth + 1) body).map (.lambda none)
        | _,_ => throw "invalid scoped proof occurrence"
    | _ => throw "invalid scoped proof occurrence"
  else
    return raw
termination_by sizeOf raw
decreasing_by
  all_goals simp_wf
  have smaller := List.sizeOf_lt_of_mem field.property
  omega
open Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.GuestDepth (readKey)

inductive Receipt where
  | empty
  | root (proof : Pattern) (rest : Receipt)
  | visit (port : String) (child rest : Receipt)
  | binder (body : Receipt)
  deriving DecidableEq, Repr

def Receipt.occurrences : Receipt → List Pattern
  | .empty => []
  | .root proof rest => proof :: rest.occurrences
  | .visit _ child rest => child.occurrences ++ rest.occurrences
  | .binder body => body.occurrences

protected def readHistory (constructors : Array GrammarRule) (usesBinders : Bool) (scope : ScopeView)
    (depth : Nat) (raw : Pattern) : Except String Receipt := do
  match raw with
  | .apply "PcEnd" [] => pure .empty
  | .apply "PcRoot" [proof,rest] =>
    return .root (← readKey constructors usesBinders scope depth proof) (← Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.GuestDepth.readHistory constructors usesBinders scope depth rest)
  | .apply "PcVisit" [.apply port [],first,rest] =>
    unless port.startsWith "PcPort" do throw "invalid private visit"
    return .visit port (← Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.GuestDepth.readHistory constructors usesBinders scope depth first) (← Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.GuestDepth.readHistory constructors usesBinders scope depth rest)
  | .apply "PcBinder" [body] =>
    unless usesBinders do throw "unexpected binder in first-order history"
    return .binder (← Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.GuestDepth.readHistory constructors usesBinders scope (depth + 1) body)
  | _ => throw "invalid private history"
termination_by sizeOf raw
decreasing_by
  all_goals simp_wf
  omega
open Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.GuestDepth (readHistory)

def readNativeGraph (dag : Json) : Except String (Json → Except String Pattern) := do
  let nodes ← TermGraph.readNodes graphReader (← dag.getArr?)
  return TermGraph.readRef graphReader nodes

def subjectAt (p : Program) (scope : ScopeView) (pending : Bool) (raw : Pattern) : Except String Pattern :=
  if pending then readPending p.presentation.terms.toArray (betaNames p).isSome scope 0 raw
  else readTerm p.presentation.terms.toArray (betaNames p).isSome scope 0 raw

/-- Read a subject enclosed by the specified number of wire binders.
The enclosing call retains the binders while its subject is decoded. -/
def subjectIn (p : Program) (scope : ScopeView) (depth : Nat) (raw : Pattern) : Except String Pattern :=
  readTerm p.presentation.terms.toArray (betaNames p).isSome scope depth raw

def modeAt (p : Program) (index : Nat) : Except String String := do
  let some row := p.catalogue[index]? | throw "native call names an unknown source strategy"
  return row.1

/-- The native return slot names a constructor and a nonempty prefix of
its word. Observers can inspect the suffix even at the terminal slot. -/
def suffixAt (p : Program) (register : String) (subject : Pattern) : Except String (String × Nat) := do
  unless register.startsWith "PcStage" do throw "suffix call has no stage identifier"
  let [m,c,i] := ((register.drop 7).toString.splitOn "_") | throw "invalid suffix register"
  let some (mode,ctor,start) := (do return (← m.toNat?,← c.toNat?,← i.toNat?))
    | throw "invalid suffix ordinals"
  unless register == s!"PcStage{mode}_{ctor}_{start}" do throw "noncanonical suffix identifier"
  let some row := p.presentation.terms[ctor]? | throw "suffix refers to an unknown constructor"
  let .apply head _ := subject | throw "suffix call has no constructor"
  unless row.label == head do throw "suffix call refers to a different constructor"
  let resolved ← modeAt p mode
  unless start > 0 && start ≤ (p.interface.word resolved subject).length do
    throw "suffix lies outside its declared word"
  return (resolved,start)

def verifyCallSort (p : Program) (register : String) (subject : Pattern) : Except String Unit := do
  let some ordinal := TermGraph.taggedOrdinal "PcSort" register | throw "evaluation entry has no sort"
  let some sort := p.presentation.types[ordinal]? | throw "evaluation entry refers to an unknown sort"
  let expected ← match subject with
    | .apply head _ =>
      let some row := p.presentation.terms.find? (·.label == head) | throw "unknown caller constructor"
      pure row.category
    | .bvar _ | .fvar _ =>
      let some names := betaNames p | throw "variable at an unscoped evaluation entry"
      let some row := p.presentation.terms.find? (·.label == names.abstraction)
        | throw "unqualified caller variable sort"
      pure row.category
    | _ => throw "evaluation entry has an unrecognized subject"
  unless sort.name == expected do throw "caller operand has a different sort"

theorem subject_shift {p : Program} {ambient : Nat} {raw decoded : Pattern}
    (read : subjectAt p (.indices ambient) false raw = .ok decoded) (shift : Nat) :
    subjectAt p (.indices (ambient + shift)) false raw = .ok (liftBVars 0 shift decoded) :=
  readTerm_transport (scopeShift ambient shift) 0 raw read

theorem subject_lower {p : Program} {outer inner : Nat} {raw wider narrower : Pattern}
    (lower : inner ≤ outer)
    (wide : subjectAt p (.indices outer) false raw = .ok wider)
    (narrow : subjectAt p (.indices inner) false raw = .ok narrower) :
    lowerBVars? 0 (outer-inner) wider = some narrower := by
  have shifted := subject_shift narrow (outer-inner)
  have depth : inner + (outer-inner) = outer := by omega
  rw [depth,wide] at shifted
  rw [Except.ok.inj shifted,lowerBVars?_liftBVars]

theorem subject_rigid {p : Program} {ambient : Nat} {raw decoded : Pattern}
    (read : subjectAt p (.indices ambient) false raw = .ok decoded) :
    subjectAt p .rigid false raw = .ok (ScopeView.rigidify ambient 0 decoded) :=
  readTerm_transport (scopeRigid ambient) 0 raw read

def historyAt (p : Program) (scope : ScopeView) (raw : Pattern) : Except String Receipt :=
  readHistory p.presentation.terms.toArray (betaNames p).isSome scope 0 raw

def proofAt (p : Program) (scope : ScopeView) (raw : Pattern) : Except String Pattern :=
  readKey p.presentation.terms.toArray (betaNames p).isSome scope 0 raw

/-- Read the payload in a declared scoped constructor language. Each
capture is a term or an abstraction over the capture's own variables. -/
def readScopedAnswer (p : Program) (scope : ScopeView) (value history : Pattern) :
    Except String (Pattern × Receipt) := do
  let constructors := p.presentation.terms.toArray
  return (← readTerm constructors true scope 0 value, ← readHistory constructors true scope 0 history)

/-- Tree reading of `tb_close` on the private-call wire. Closing an opened
level preserves other names and respects every native binder in the payload. -/
@[expose] def closeAt (level cutoff : Nat) : Pattern → Pattern
  | .bvar index => .bvar (if index < cutoff then index else index + 1)
  | .apply label fields =>
    if label = "PcOpened" ∧ fields = [.apply (toString level) []] then .bvar cutoff
    else
      let inner := if label = "PcBinder" then cutoff + 1 else cutoff
      .apply label (fields.map (closeAt level inner))
  | raw => raw
termination_by raw => sizeOf raw

private theorem closeAt_atom (level cutoff : Nat) (label : String) :
    closeAt level cutoff (.apply label []) = .apply label [] := by
  simp [closeAt]

private theorem closeAt_node (level cutoff : Nat) {label : String}
    (notOpened : label ≠ "PcOpened") (notBinder : label ≠ "PcBinder") (fields : List Pattern) :
    closeAt level cutoff (.apply label fields) = .apply label (fields.map (closeAt level cutoff)) := by
  simp only [closeAt.eq_2,notOpened,notBinder,false_and,ite_false]

private theorem closeAt_binder (level cutoff : Nat) (body : Pattern) :
    closeAt level cutoff (.apply "PcBinder" [body]) = .apply "PcBinder" [closeAt level (cutoff + 1) body] := by
  have different : "PcBinder" ≠ "PcOpened" := by decide
  simp only [closeAt.eq_2,different,false_and,ite_false,ite_true,List.map_cons,List.map_nil]

private theorem premisePort_close (level cutoff : Nat) (raw : Pattern) :
    premisePort (closeAt level cutoff raw) = premisePort raw := by
  cases raw with
  | apply label fields =>
    by_cases opened : label = "PcOpened" ∧ fields = [.apply (toString level) []]
    · rw [closeAt.eq_2,ite_eq_left opened,opened.1]; rfl
    · rw [closeAt.eq_2,ite_eq_right opened]; rfl
  | bvar index => simp [closeAt,premisePort]
  | fvar | lambda | multiLambda | subst | collection => simp [closeAt,premisePort]

private theorem mapM_attach {A B : Type} (fields : List A) (read : A → Except String B) :
    (fields.attach.mapM fun child => read child.val) = fields.mapM read := by
  rw [List.mapM_subtype (g := read) (fun _ _ => rfl), List.unattach_attach]

private theorem readTerm_ctor {constructors : Array GrammarRule} {scope : ScopeView}
    {label : String} {fields : List Pattern} {index depth : Nat} {row : GrammarRule}
    (ordinal : TermGraph.taggedOrdinal "PcCtor" label = some index)
    (found : constructors[index]? = some row) (arity : row.params.length = fields.length) :
    readTerm constructors true scope depth (.apply label fields) =
      (fields.mapM (readTerm constructors true scope depth)).map (.apply row.label) := by
  rw [readTerm.eq_def]
  split
  all_goals try (rename_i heq; cases heq)
  all_goals try (simp [TermGraph.taggedOrdinal] at ordinal; done)
  · simp only [ordinal,found,arity,beq_self_eq_true,ite_true]
    rw [mapM_attach]
  · rename_i remaining
    exact (remaining label fields rfl).elim

private theorem readTerm_close {constructors : Array GrammarRule} (outer cutoff : Nat) (raw : Pattern)
    {decoded : Pattern}
    (read : readTerm constructors true (.indices (outer + 1)) cutoff raw = .ok decoded) :
    readTerm constructors true (.indices outer) (cutoff + 1) (closeAt outer cutoff raw) = .ok decoded := by
  rw [readTerm.eq_def] at read
  split at read
  next index =>
    by_cases inside : index < cutoff
    · have kept : index < cutoff + 1 := by omega
      rw [closeAt,ite_eq_left inside,readTerm.eq_def]
      simpa only [Bool.true_and,decide_eq_true inside,decide_eq_true kept,ite_true] using read
    · simp [inside] at read
  next body =>
    cases child : readTerm constructors true (.indices (outer + 1)) (cutoff + 1) body with
    | error reason => simp [child, Except.map] at read
    | ok value =>
      have closed := readTerm_close outer (cutoff + 1) body child
      rw [closeAt_binder,readTerm.eq_def]
      simpa only [ite_true,child,closed] using read
  next offset =>
    cases index : offset.toNat? with
    | none => simp [index] at read
    | some value =>
      have same : cutoff + (outer + 1) + value = cutoff + 1 + outer + value := by omega
      rw [closeAt_node outer cutoff (by decide) (by decide),List.map_cons,List.map_nil,closeAt_atom]
      rw [readTerm.eq_def]
      simpa only [ite_true,index,ScopeView.ambient,same] using read
  next bytes =>
    rw [closeAt_node outer cutoff (by decide) (by decide),List.map_cons,List.map_nil,closeAt_atom]
    rw [readTerm.eq_def]
    exact read
  next ordinal =>
    cases parsed : ordinal.toNat? with
    | none => simp [parsed] at read
    | some level =>
      by_cases canonical : (ordinal == toString level) = true
      · have opened : (ScopeView.indices (outer + 1)).opened cutoff level = .ok decoded := by
          simpa only [ite_true,parsed,ite_eq_left canonical] using read
        by_cases current : level = outer
        · subst level
          rw [ScopeView.opened_at_fresh_level] at opened
          have inside : cutoff < cutoff + 1 := by omega
          have atom : [Pattern.apply ordinal []] = [.apply (toString outer) []] :=
            congrArg (fun name => [Pattern.apply name []]) (beq_iff_eq.mp canonical)
          simp only [closeAt.eq_2,atom,and_self,ite_true]
          rw [readTerm.eq_def]
          simpa only [Bool.true_and,decide_eq_true inside,ite_true] using opened
        · have older : level < outer := by
            by_contra! newer
            have absent : ¬ level < outer + 1 := by omega
            simp [ScopeView.opened,absent] at opened
          have different : ordinal ≠ toString outer := by
            intro same
            have sameParse := congrArg String.toNat? same
            simp [parsed] at sameParse
            exact current sameParse
          have closed := (ScopeView.opened_under_reclosure older cutoff).symm.trans opened
          have atom : [Pattern.apply ordinal []] ≠ [.apply (toString outer) []] := fun same =>
            different (Pattern.apply.inj (List.cons.inj same).1).1
          have otherTag : "PcOpened" ≠ "PcBinder" := by decide
          have notSelected : ¬("PcOpened" = "PcOpened" ∧
              [Pattern.apply ordinal []] = [.apply (toString outer) []]) := fun same => atom same.2
          have kept : closeAt outer cutoff (.apply "PcOpened" [.apply ordinal []]) =
              .apply "PcOpened" [.apply ordinal []] := by
            rw [closeAt.eq_2,ite_eq_right notSelected,ite_eq_right otherTag]
            change Pattern.apply "PcOpened" [closeAt outer cutoff (.apply ordinal [])] = _
            rw [closeAt_atom]
          rw [kept,readTerm.eq_def]
          simpa only [ite_true,parsed,ite_eq_left canonical]
            using closed
      · simp only [ite_true,parsed,ite_eq_right canonical] at read; cases read
  next label fields _ _ _ _ =>
    cases ordinal : TermGraph.taggedOrdinal "PcCtor" label with
    | none => simp only [ordinal] at read; cases read
    | some index =>
      cases found : constructors[index]? with
      | none => simp only [ordinal,found] at read; cases read
      | some row =>
        by_cases arity : row.params.length = fields.length
        · have matchArity : (row.params.length == fields.length) = true := by simp [arity]
          simp only [ordinal,found,matchArity,ite_true] at read
          have children := show
              (fields.attach.mapM fun child =>
                readTerm constructors true (.indices (outer + 1)) cutoff child.val).map (.apply row.label) =
                .ok decoded from read
          have visits : (fields.attach.mapM fun child =>
              readTerm constructors true (.indices outer) (cutoff + 1)
                (closeAt outer cutoff child.val)).map (.apply row.label) = .ok decoded := by
            cases source : fields.attach.mapM (fun child =>
                readTerm constructors true (.indices (outer + 1)) cutoff child.val) with
            | error reason => simp [source,Except.map] at children
            | ok values =>
              have mapped := mapM_translate id source
                (fun child value got => readTerm_close outer cutoff child.val got)
              simpa [mapped,source] using children
          have notBinder : label ≠ "PcBinder" := fun same => by
            subst label; simp [TermGraph.taggedOrdinal] at ordinal
          have notOpened : label ≠ "PcOpened" := fun same => by
            subst label; simp [TermGraph.taggedOrdinal] at ordinal
          rw [closeAt_node outer cutoff notOpened notBinder,
            readTerm_ctor ordinal found (by simpa using arity),List.mapM_map]
          rw [mapM_attach fields (fun child =>
            readTerm constructors true (.indices outer) (cutoff + 1) (closeAt outer cutoff child))] at visits
          exact visits
        · have wrong : (row.params.length == fields.length) = false := by simp [arity]
          simp [ordinal,found,wrong] at read
  next _ _ _ => cases read
termination_by sizeOf raw
decreasing_by
  all_goals subst raw
  · simp_wf
  · have smaller := List.sizeOf_lt_of_mem child.property
    simp_wf; omega

private theorem pair_ok {A B C : Type} {a a' : Except String A} {b b' : Except String B}
    (combine : A → B → C) {result : C}
    (left : ∀ x, a = .ok x → a' = .ok x) (right : ∀ y, b = .ok y → b' = .ok y)
    (read : (do return combine (← a) (← b)) = .ok result) :
    (do return combine (← a') (← b')) = .ok result := by
  cases a with
  | error why => cases read
  | ok x =>
    cases b with
    | error why => cases read
    | ok y => simpa only [left x rfl,right y rfl] using read

private theorem readKey_close {constructors : Array GrammarRule} (outer cutoff : Nat) (raw : Pattern)
    {decoded : Pattern}
    (read : readKey constructors true (.indices (outer + 1)) cutoff raw = .ok decoded) :
    readKey constructors true (.indices outer) (cutoff + 1) (closeAt outer cutoff raw) = .ok decoded := by
  rw [readKey.eq_def] at read
  simp only [ite_true] at read
  split at read
  next label captures =>
    cases ordinal : TermGraph.taggedOrdinal "PcProof" label with
    | none =>
      simp only [ordinal] at read
      split at read
      next body argument =>
        rw [closeAt_node outer cutoff (by decide) (by decide), List.map_cons,List.map_cons,List.map_nil,closeAt_binder,
          readKey.eq_def]
        simp only [ite_true,ordinal]
        exact pair_ok (fun b a => Pattern.apply "PcBeta" [b,a])
          (fun _ found => readTerm_close outer (cutoff + 1) body found)
          (fun _ found => readTerm_close outer cutoff argument found) read
      next reply =>
        rw [closeAt_node outer cutoff (by decide) (by decide),List.map_cons,List.map_nil,readKey.eq_def]
        simp only [ite_true,ordinal]
        cases child : readKey constructors true (.indices (outer + 1)) cutoff reply with
        | error why => simp [child,bind,Except.bind] at read
        | ok opened =>
          have closed := readKey_close outer cutoff reply child
          simpa [closed,child,bind,Except.bind,pure,Except.pure] using read
      next body =>
        rw [closeAt_binder,readKey.eq_def]
        simp only [ite_true,ordinal]
        cases child : readKey constructors true (.indices (outer + 1)) (cutoff + 1) body with
        | error why => simp [child,Except.map] at read
        | ok opened =>
          have closed := readKey_close outer (cutoff + 1) body child
          simpa [closed,child,Except.map] using read
      next _ _ _ _ _ => cases read
    | some index =>
      have notOpened : label ≠ "PcOpened" := by intro same; subst label; simp [TermGraph.taggedOrdinal] at ordinal
      have notBinder : label ≠ "PcBinder" := by intro same; subst label; simp [TermGraph.taggedOrdinal] at ordinal
      rw [closeAt_node outer cutoff notOpened notBinder, readKey.eq_def]
      simp only [ite_true,ordinal] at read ⊢
      let opened := fun field => if premisePort field then readKey constructors true (.indices (outer + 1)) cutoff field
        else readTerm constructors true (.indices (outer + 1)) cutoff field
      let closed := fun field => if premisePort field then readKey constructors true (.indices outer) (cutoff + 1) field
        else readTerm constructors true (.indices outer) (cutoff + 1) field
      change ((captures.attach.mapM fun field => opened field.val).map (.apply label)) = .ok decoded at read
      change (((captures.map (closeAt outer cutoff)).attach.mapM fun field => closed field.val).map (.apply label)) =
        .ok decoded
      rw [mapM_attach, List.mapM_map, ← mapM_attach captures]
      cases decodedPorts : captures.attach.mapM (fun field => opened field.val) with
      | error why => simp [decodedPorts,Except.map] at read
      | ok ports =>
        have transport (child : {a // a ∈ captures}) (result : Pattern) (found : opened child.val = .ok result) :
            closed (closeAt outer cutoff child.val) = .ok result := by
          by_cases port : premisePort child.val = true
          · have same := readKey_close outer cutoff child.val (by simpa [opened,port] using found)
            simpa [closed,premisePort_close,port] using same
          · have same := readTerm_close outer cutoff child.val (by simpa [opened,port] using found)
            simpa [closed,premisePort_close,port] using same
        have proof := mapM_translate id decodedPorts transport
        simpa [proof,decodedPorts,Function.comp_def] using read
  next _ _ _ => cases read
termination_by sizeOf raw
decreasing_by
  all_goals subst_vars
  all_goals simp_wf
  have smaller := List.sizeOf_lt_of_mem child.property
  omega

private theorem readHistory_close {constructors : Array GrammarRule} (outer cutoff : Nat) (raw : Pattern)
    {decoded : Receipt}
    (read : readHistory constructors true (.indices (outer + 1)) cutoff raw = .ok decoded) :
    readHistory constructors true (.indices outer) (cutoff + 1) (closeAt outer cutoff raw) = .ok decoded := by
  rw [readHistory.eq_def] at read
  split at read
  next => rw [closeAt_atom,readHistory.eq_def]; exact read
  next proof rest =>
    rw [closeAt_node outer cutoff (by decide) (by decide),List.map_cons,List.map_cons,List.map_nil,
      readHistory.eq_def]
    exact pair_ok Receipt.root (fun _ found => readKey_close outer cutoff proof found)
      (fun _ found => readHistory_close outer cutoff rest found) read
  next port first rest =>
    rw [closeAt_node outer cutoff (by decide) (by decide),List.map_cons,List.map_cons,List.map_cons,
      List.map_nil,closeAt_atom,readHistory.eq_def]
    by_cases valid : port.startsWith "PcPort" = true
    · simp [valid,pure,Except.pure,bind,Except.bind] at read ⊢
      exact pair_ok (Receipt.visit port) (fun _ found => readHistory_close outer cutoff first found)
        (fun _ found => readHistory_close outer cutoff rest found) read
    · simp [valid,pure,Except.pure,bind,Except.bind] at read
  next body =>
    rw [closeAt_binder,readHistory.eq_def]
    cases child : readHistory constructors true (.indices (outer + 1)) (cutoff + 1) body with
    | error why => simp [child,bind,Except.bind] at read
    | ok value =>
      have closed := readHistory_close outer (cutoff + 1) body child
      simpa [closed,child,pure,Except.pure,bind,Except.bind] using read
  next _ _ _ _ _ => cases read
termination_by sizeOf raw
decreasing_by
  all_goals subst raw
  all_goals simp_wf
  omega

/-- A binding return closes both the returned value and its receipts.
Readback agrees with the opened reply beneath the one additional binder. -/
theorem readScopedAnswer_close {p : Program} {outer : Nat} {rawValue rawHistory value : Pattern}
    {receipt : Receipt} (read : readScopedAnswer p (.indices (outer + 1)) rawValue rawHistory = .ok (value,receipt)) :
    readScopedAnswer p (.indices outer)
      (.apply "PcBinder" [closeAt outer 0 rawValue]) (.apply "PcBinder" [closeAt outer 0 rawHistory]) =
      .ok (.lambda none value,.binder receipt) := by
  unfold readScopedAnswer at read ⊢
  cases valueRead : readTerm p.presentation.terms.toArray true (.indices (outer + 1)) 0 rawValue with
  | error why => simp [valueRead,bind,Except.bind] at read
  | ok opened =>
    cases historyRead : readHistory p.presentation.terms.toArray true (.indices (outer + 1)) 0 rawHistory with
    | error why => simp [valueRead,historyRead,bind,Except.bind] at read
    | ok trace =>
      have same : opened = value ∧ trace = receipt := by
        simpa [valueRead,historyRead,bind,Except.bind,pure,Except.pure] using read
      obtain ⟨rfl,rfl⟩ := same
      have closedValue := readTerm_close outer 0 rawValue valueRead
      have closedHistory := readHistory_close outer 0 rawHistory historyRead
      dsimp only
      rw [readTerm.eq_def,readHistory.eq_def]
      simp [closedValue,closedHistory,bind,Except.bind,pure,Except.pure,Except.map]

/-- Reclosing the child receipt of a scoped call preserves each decoded
contraction and its position in that receipt. The new binder records
exactly where the child was evaluated. -/
theorem history_close {p : Program} {outer : Nat} {raw : Pattern} {receipt : Receipt}
    (usesBinders : (betaNames p).isSome = true)
    (read : historyAt p (.indices (outer + 1)) raw = .ok receipt) :
    historyAt p (.indices outer) (.apply "PcBinder" [closeAt outer 0 raw]) = .ok (.binder receipt) := by
  have child : readHistory p.presentation.terms.toArray true (.indices (outer + 1)) 0 raw = .ok receipt :=
    by simpa only [historyAt,usesBinders] using read
  have closed := readHistory_close outer 0 raw child
  unfold historyAt
  rw [usesBinders,readHistory.eq_def]
  simp [closed,pure,Except.pure,bind,Except.bind]

theorem subjectIn_close {p : Program} {outer depth : Nat} {raw decoded : Pattern}
    (usesBinders : (betaNames p).isSome = true)
    (read : subjectIn p (.indices (outer + 1)) depth raw = .ok decoded) :
    subjectIn p (.indices outer) (depth + 1) (closeAt outer depth raw) = .ok decoded := by
  have opened : readTerm p.presentation.terms.toArray true (.indices (outer + 1)) depth raw = .ok decoded :=
    by simpa only [subjectIn,usesBinders] using read
  simpa only [subjectIn,usesBinders] using readTerm_close outer depth raw opened

structure WireReader where
  subject : Bool → Json → Except String Pattern
  history : Json → Except String (List Pattern)
  proof : Json → Except String Pattern

/-- Inside a probe, opened binders are rigid names. Use disjoint name
spaces for their identities and for the authored free variables. -/
def readGraph (p : Program) (dag : Json) (opened : Bool := false) : Except String WireReader := do
  let read ← readNativeGraph dag
  let scope := if opened then ScopeView.rigid else .outer
  return ⟨fun pending value => do subjectAt p (if pending then .outer else scope) pending (← read value),
    fun history => do return (← historyAt p .outer (← read history)).occurrences,
    fun proof => do proofAt p scope (← read proof)⟩

def WireReader.readAnswers (reader : WireReader) (answers : Json) : Except String (List Answer) := do
  (← answers.getArr?).toList.mapM fun row => do
    let [value,history] := (← row.getArr?).toList | throw "expected an ordered private answer"
    return (← reader.history history, ← reader.subject false value)

def WireReader.readReplies (reader : WireReader) (answers : Json) : Except String (List Reply) := do
  (← answers.getArr?).toList.mapM fun row => do
    let [value,history,left,kind] := (← row.getArr?).toList | throw "expected a metered private reply"
    let pending ← match ← kind.getStr? with
      | "done" => pure false
      | "guest-pending" => pure true
      | _ => throw "unrecognized metered reply"
    return ⟨← reader.subject pending value, ← reader.history history, ← left.getNat?, pending⟩

def readWire (p : Program) (wire : Json) : Except String Packet := do
  let [status,work,answers,dag] := (← wire.getArr?).toList | throw "expected a metered private wave"
  let closed ← match ← status.getStr? with
    | "table-closed" => pure true
    | "pending" => pure false
    | _ => throw "unrecognized private wave status"
  let reader ← readGraph p dag
  return ⟨← reader.readReplies answers, ← work.getNat?, closed⟩

theorem projected_cut {p fuel outcome reply} (written : project p fuel outcome = some reply) :
    reply.pending = true ↔ ∃ redex candidate, outcome.2 = .pending redex candidate := by
  obtain ⟨history,result⟩ := outcome
  cases encoded : historyKey p history with
  | none => simp [project,encoded] at written
  | some keys =>
    cases result <;> simp [project,encoded] at written ⊢ <;> subst reply <;> simp

end Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.GuestDepth

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.Resumption

open Lean (Json)
open EvaluationLocalWords (Program)
open GuestDepth (Answer)

structure Interval where
  offset : Nat
  depth : Nat
  work : Nat
  answers : List Answer
  deriving DecidableEq, Repr

def readInterval (p : Program) (wire : Json) : Except String Interval := do
  let [.str "ordered-prefix",offset,depth,packet] := (← wire.getArr?).toList
    | throw "expected an ordered publication interval"
  let [.str "pending",work,answers,dag] := (← packet.getArr?).toList
    | throw "expected a pending ordered answer packet"
  let reader ← GuestDepth.readGraph p dag
  return ⟨← offset.getNat?, ← depth.getNat?, ← work.getNat?, ← reader.readAnswers answers⟩

end Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.Resumption
