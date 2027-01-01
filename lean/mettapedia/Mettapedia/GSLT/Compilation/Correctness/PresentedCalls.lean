module

public import Mettapedia.GSLT.Compilation.Correctness.ScopedDecisions
public import Mettapedia.OSLF.MeTTaIL.ReferenceStepTabled

/-!
# Presenting a child of a compiled rule

The caller selects a presentation at each endpoint of a child step.
The reply is already in its selected presentation. Reading it applies
the declared binder arguments directly. A relation similarly offers
presentations of the returned tuple while retaining the original
provider request.

The same compiled continuations work with a bounded exploration and a
table. Both retain an account of which child requests were made. A
question still ranging over unknown inputs prevents an absence verdict.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.PresentedCalls

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open ScopedPremiseCorrespondence
open ScopedPremiseCorrespondence.ToTransform
open Hosting.Premises.CallReturn
open Hosting.Premises.CallReturn.Enumeration (bodyAnswers traverse)
open PatternEnumeration (initial)
open scoped PatternEnumeration

abbrev Present := Pattern → List Pattern
abbrev Stepper := Pattern → List (Witness × Pattern)
abbrev Replies := Question → List Response

variable {size : Nat}

/-- All missing inputs come from one shared assignment. -/
def proposals (hints : List Pattern) (rank : Nat) (bs : Bindings) (names : List String) : List Bindings :=
  if names.isEmpty then [bs] else
    let listed := (List.sections (names.map fun _ => hints)).map (List.zip names)
    ((listed ++ initial Bindings rank).filterMap (assign? bs names)).eraseDups

def replies (image : Image size) (present : Present) (hints : List Pattern) (rank : Nat)
    (step : Stepper) : Replies
  | .inl (.step s) =>
    (present s).flatMap fun a =>
      (step a).flatMap fun e => (present e.2).map fun t => answer (e.1,t)
  | .inl (.relation name known args) => ScopedSearch.query image present name known args
  | .inr (.supply current names) => (proposals hints rank current names).map Sum.inr
  | .inr (.capture out value) => (ScopedPatterns.run out value).map Sum.inr
  | .inr (.fresh current x term) => (Inspection.fresh current x term).results.map Sum.inr

/-- None denotes the outstanding enumeration of assignments. -/
def requests (present : Present) : Question → List (Option Pattern)
  | .inl (.step s) => (present s).map some
  | .inr (.supply _ names) => if names.isEmpty then [] else [none]
  | _ => []

def asked (present : Present) (ask : Replies) : Continuation → List (Option Pattern)
  | .refuse | .yield _ | .fresh .. => []
  | .check e _ => e.elim
  | .invoke q next =>
    requests present q ++ (ask q).flatMap fun x => asked present ask (next x)

/-- A declaration contributes its actual application sites. -/
def starts (image : Image size) (s : Pattern) : List Continuation :=
  (List.finRange size).flatMap fun i =>
    let code := image.rules.get i
    (ScopedPatterns.run code.left s).map (code.start i.val)

def outputs (ask : Replies) (b : Continuation) : List (Witness × Pattern) :=
  (bodyAnswers ask b).filterMap fun
    | .inl (.reduced result) => some result
    | _ => none

def round (image : Image size) (ask : Replies) (s : Pattern) : List (Witness × Pattern) :=
  (starts image s).flatMap (outputs ask)

def needs (image : Image size) (present : Present) (ask : Replies) (s : Pattern) :=
  (starts image s).flatMap (asked present ask)

theorem outputs_iff {ask : Replies} {b : Continuation} {w : Witness} {t : Pattern} :
    (w,t) ∈ outputs ask b ↔ answer (w,t) ∈ bodyAnswers ask b := by
  constructor
  · intro m
    obtain ⟨v,h,e⟩ := List.mem_filterMap.mp m
    rcases v with (pair | tuple) | bs <;> cases e
    exact h
  · intro h
    exact List.mem_filterMap.mpr ⟨_,h,rfl⟩

theorem call {ask : Replies} {q : Question} {k : Response → Continuation} {v : Response} :
    v ∈ bodyAnswers ask (.invoke q k) ↔ ∃ r ∈ ask q, v ∈ bodyAnswers ask (k r) := by
  rw [bodyAnswers, List.mem_flatMap]

variable (env : Engine.RelationEnv) (lang : LanguageDef.Source)
variable (present : Present) (hints : List Pattern) (rank : Nat) (step : Stepper)

abbrev code := RequestInputs.translate .schematic env lang

abbrev ask := replies (code env lang) present hints rank step

theorem started {s : Pattern} {b : Continuation} :
    b ∈ starts (code env lang) s ↔
      ∃ (i : Nat) (r : RewriteRule) (initial : Bindings), lang.rewrites[i]? = some r ∧
        initial ∈ Inputs.schematic.matchLeft r s ∧ RequestInputs.enter .schematic r i initial = b := by
  constructor
  · intro m
    obtain ⟨i,_,h⟩ := List.mem_flatMap.mp m
    obtain ⟨initial,found,h⟩ := List.mem_map.mp h
    rw [code,RequestInputs.rule_at,RequestInputs.start] at h
    rw [code,RequestInputs.rule_at,RequestInputs.encode,ScopedPatterns.entry_exact] at found
    exact ⟨_,_,_,List.getElem?_eq_getElem i.isLt,found,h⟩
  · rintro ⟨i,r,initial,atSite,hit,rfl⟩
    obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp atSite
    refine List.mem_flatMap.mpr ⟨⟨i,lt⟩,List.mem_finRange _,List.mem_map.mpr ⟨initial,?_,?_⟩⟩
    · rw [code,RequestInputs.rule_at,RequestInputs.encode,ScopedPatterns.entry_exact]
      exact hit
    · rw [code,RequestInputs.rule_at,RequestInputs.start]
      rfl

theorem supplied {bs : Bindings} {s : Pattern} {r : Response}
    (h : r ∈ ask env lang present hints rank step (.inr (.supply bs (Inputs.missing bs s)))) :
    ∃ proposal known, Inputs.schematic.enter? bs s proposal = some known ∧ Sum.inr known = r := by
  rw [ask,replies] at h
  obtain ⟨known,m,rfl⟩ := List.mem_map.mp h
  unfold proposals at m
  split at m
  next empty =>
    obtain rfl := List.mem_singleton.mp m
    exact ⟨[],_,by rw [Inputs.enter?,List.isEmpty_iff.mp empty]; rfl,rfl⟩
  next =>
    obtain ⟨p,_,k⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp m)
    exact ⟨p,_,k,rfl⟩

theorem query_iff {sites : Frame} {bs : Bindings} {name : String} {args : List Pattern} {final : Bindings} :
    (∃ tuple, Sum.inl (Reply.related tuple final) ∈ ask env lang present hints rank step
      (.inl (.relation name bs (ScopedPatterns.columns (Inputs.schematic.scope sites) args)))) ↔
    final ∈ presentedQueryStep present env lang bs name args (Inputs.schematic.scope sites) := by
  simp only [ask,replies,ScopedSearch.query,code,RequestInputs.translate,ToTransform.translate,
    ScopedPatterns.provided_exact,ScopedPatterns.accept_exact,presentedQueryStep,List.mem_flatMap,
    List.mem_filterMap,Option.map_eq_some_iff,Sum.inl.injEq,Reply.related.injEq]
  constructor
  · rintro ⟨_,t,h,u,k,x,b,v,m,_,rfl⟩
    exact ⟨t,h,u,k,x,b,m⟩
  · rintro ⟨t,h,u,k,x,b,m⟩
    exact ⟨t,t,h,u,k,x,b,_,m,rfl,rfl⟩

def Valid (env : Engine.RelationEnv) (lang : LanguageDef.Source) (present : Present) (step : Stepper) : Prop :=
  ∀ s w t, (w,t) ∈ step s → StepValid env lang s w t (.presented present)

variable {v : Response} (good : Valid env lang present step)
include good

theorem step_sound {sites : Frame} {current : Bindings} {p : Premise}
    {s t : Pattern} (ends : stepEndpoints p = some (s,t))
    {next : Witness → Bindings → Continuation}
    (ran : v ∈ bodyAnswers (ask env lang present hints rank step) (RequestInputs.ask .schematic sites current p next)) :
    ∃ w final, PremiseValid env lang sites current p w final (.presented present) ∧
      v ∈ bodyAnswers (ask env lang present hints rank step) (next w final) := by
  simp only [RequestInputs.ask, ends,RequestInputs.choose,inspect] at ran
  obtain ⟨r,m,rest⟩ := call.mp ran
  obtain ⟨proposal,known,entered,rfl⟩ := supplied env lang present hints rank step (s := s) m
  change v ∈ bodyAnswers _ (RequestInputs.send .schematic sites _ s t known next) at rest
  rw [RequestInputs.send] at rest
  cases moved : Inputs.schematic.send sites known (Inputs.schematic.level sites p) s with
  | none => rw [moved] at rest; cases rest
  | some term =>
    rw [moved] at rest
    obtain ⟨resp,inner,resumed⟩ := call.mp rest
    rw [ask,replies] at inner
    obtain ⟨redex,before,child⟩ := List.mem_flatMap.mp inner
    obtain ⟨⟨w,target⟩,seen,result⟩ := List.mem_flatMap.mp child
    obtain ⟨candidate,after,rfl⟩ := List.mem_map.mp result
    change v ∈ bodyAnswers _ (onReply known _ (w,candidate) next) at resumed
    obtain ⟨reply, inspected, rest⟩ := call.mp resumed
    rw [ask,replies] at inspected
    obtain ⟨matched, found, rfl⟩ := List.mem_map.mp inspected
    simp only [ScopedPatterns.ReturnPattern.mode_ready,ScopedPatterns.reply_mode] at rest
    cases merged : Inputs.schematic.combine known matched with
    | none => rw [merged] at rest; cases rest
    | some final =>
      rw [merged] at rest
      obtain ⟨built, resolved⟩ := (ScopedInputs.solve_iff .schematic sites current (Inputs.schematic.level sites p)
        s term matched final).mp ⟨proposal, known, entered, moved, merged⟩
      rw [ScopedPatterns.reply_entered,← ScopedInputs.recover entered merged] at found
      exact ⟨_,_,.presentedStep ends built before (good _ _ _ seen) after found resolved,rest⟩

omit good

mutual
theorem premise_sound (good : Valid env lang present step) (sites : Frame) (current : Bindings) (p : Premise)
    (next : Witness → Bindings → Continuation)
    (ran : v ∈ bodyAnswers (ask env lang present hints rank step) (RequestInputs.readPort .schematic sites current p next)) :
    ∃ w final, PremiseValid env lang sites current p w final (.presented present) ∧
      v ∈ bodyAnswers (ask env lang present hints rank step) (next w final) := by
  cases p with
  | congruence _ _ | scopedStep _ => exact step_sound env lang present hints rank step good rfl ran
  | freshness c =>
    rw [RequestInputs.readPort, readCall, inspect] at ran
    obtain ⟨reply, found, rest⟩ := call.mp ran
    rw [ask,replies,fresh_exact] at found
    obtain ⟨final,checked,rfl⟩ := List.mem_map.mp found
    exact ⟨_,_,.presentedFreshness checked,rest⟩
  | relationQuery name args =>
    rw [RequestInputs.readPort] at ran
    obtain ⟨reply, found, rest⟩ := call.mp ran
    rcases reply with (_ | ⟨tuple,bs⟩) | bs <;> try contradiction
    have checked := (query_iff env lang present hints rank step (sites := sites)
      (name := name) (bs := current) (args := args) (final := bs)).mp ⟨tuple,found⟩
    exact ⟨_,_,.presentedQuery checked,rest⟩
  | forAll c x body =>
    rw [RequestInputs.readPort] at ran
    split at ran
    next kind elements selected =>
      obtain ⟨ws,ok,rest⟩ := each_sound good (Inputs.schematic.localSites sites c x body) current x body elements
        (fun proofs => next (.forAll proofs) current) ran
      exact ⟨_,_,.presentedForAll selected ok,rest⟩
    next => cases ran
termination_by (sizeOf p, 0)

theorem each_sound (good : Valid env lang present step) (sites : Frame) (current : Bindings) (x : String) (p : Premise)
    (items : List Pattern) (next : List Witness → Continuation)
    (ran : v ∈ bodyAnswers (ask env lang present hints rank step)
      (traverse (fun item more => RequestInputs.readPort .schematic sites (bindParameter current x item) p fun w _ => more w)
        items next)) :
    ∃ ws, ForAllValid env lang sites current x p items ws (.presented present) ∧
      v ∈ bodyAnswers (ask env lang present hints rank step) (next ws) := by
  cases items with
  | nil => exact ⟨[], .presentedNil, ran⟩
  | cons item tail =>
    rw [Enumeration.traverse] at ran
    obtain ⟨w,_,first,rest⟩ := premise_sound good sites (bindParameter current x item) p _ ran
    obtain ⟨ws,later,finish⟩ := each_sound good sites current x p tail (fun ps => next (w :: ps)) rest
    exact ⟨_, .presentedCons first later, finish⟩
termination_by (sizeOf p, items.length + 1)
end

include good

theorem premises_sound (sites : Frame) (current : Bindings) (ps : List Premise)
    (next : List Witness → Bindings → Continuation)
    (ran : v ∈ bodyAnswers (ask env lang present hints rank step)
      (RequestInputs.readPorts .schematic sites ps current next)) :
    ∃ ws final, PremisesValid env lang sites current ps ws final (.presented present) ∧
      v ∈ bodyAnswers (ask env lang present hints rank step) (next ws final) := by
  induction ps generalizing sites current next with
  | nil => exact ⟨_,_,.presentedNil _,ran⟩
  | cons p tail ih =>
    rw [RequestInputs.readPorts] at ran
    obtain ⟨w,bs,first,rest⟩ := premise_sound env lang present hints rank step good sites current p _ ran
    obtain ⟨_,_,later,done⟩ := ih (Inputs.schematic.next sites) bs (fun ws => next (w :: ws)) rest
    exact ⟨_,_,.presentedCons first later,done⟩

theorem round_sound :
    Valid env lang present (round (code env lang) (ask env lang present hints rank step)) := by
  intro s w t m
  obtain ⟨b,h,entry⟩ := List.mem_flatMap.mp m
  obtain ⟨i,r,bs,atSite,hit,rfl⟩ := (started env lang).mp h
  have ran := outputs_iff.mp entry
  rw [RequestInputs.enter] at ran
  obtain ⟨ws,final,checked,finish⟩ := premises_sound env lang present hints rank step good _ _ _ _ ran
  cases reduced : ruleReduct? r final .schematic with
  | none => rw [reduced] at finish; cases finish
  | some target =>
    rw [reduced,bodyAnswers,List.mem_singleton] at finish
    cases finish
    exact .presentedRule atSite hit checked reduced

#print axioms round_sound

end Mettapedia.GSLT.Compilation.Correctness.PresentedCalls
