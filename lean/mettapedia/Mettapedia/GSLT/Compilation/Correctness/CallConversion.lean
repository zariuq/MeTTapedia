module

public import Mettapedia.GSLT.Compilation.Correctness.PathsModulo
public import Mettapedia.GSLT.Compilation.Correctness.RequestInputs

/-!
# Conversion at internal calls

An inner step can choose a representative for its input. Its return
can be presented to the caller at an equivalent result, and matching a
reply can use another representative. A relation provider always sees
the arguments as issued. Only the tuple it returned admits a change
of representatives. Freshness observes the original names.

The local conversion sites require evidence. They make no assumption
that equivalent terms can be enumerated or that normalization stops.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CallConversion

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open ScopedPremiseCorrespondence
open ScopedPremiseCorrespondence.ToTransform
open Hosting.Premises.CallReturn
open CallFirings (Entry)

variable {size : Nat}
variable (T : Setoid Pattern) (image : Image size)

abbrev RequestAt := Pattern ⊕ Question
abbrev Block := Body RequestAt Response Empty

/-- Conversion evidence names both ends of a child computation. -/
structure Passage where
  input : Pattern
  redex : Pattern
  contractum : Pattern
  output : Pattern
  before : T.r input redex
  after : T.r contractum output

/-- A table read records the actual tuple and its presentation. -/
inductive Read where
  | supply (bs : Bindings) (names : List String) (known : Bindings)
      (entered : ∃ proposal, assign? bs names proposal = some known)
  | fresh (current : Bindings) (x : ScopedPatterns.NameOperand) (term : ScopedPatterns.Subject)
      (result : Bindings) (checked : result ∈ (Inspection.fresh current x term).results)
  | capture (out : ScopedPatterns.Matcher) (raw shown : Pattern)
      (same : T.r raw shown) (matched : Bindings) (found : matched ∈ ScopedPatterns.run out shown)
  | relation (name : String) (known : Bindings) (args : ScopedPatterns.Columns) (tuple shown : List Pattern)
      (found : tuple ∈ args.read (image.query name) known)
      (same : List.Forall₂ T.r tuple shown) (extra final : Bindings)
      (matched : extra ∈ ScopedPatterns.tuple known args.fields shown)
      (merged : mergeBindings known extra = some final)

variable {T image}

def Read.question : Read T image → Question
  | .supply bs names .. => .inr (.supply bs names)
  | .fresh current x term .. => .inr (.fresh current x term)
  | .capture out raw .. => .inr (.capture out raw)
  | .relation name known args .. => .inl (.relation name known args)

def Read.response : Read T image → Response
  | .supply _ _ known _ => .inr known
  | .fresh _ _ _ result _ => .inr result
  | .capture _ _ _ _ matched _ => .inr matched
  | .relation _ _ _ tuple _ _ _ _ final _ _ => .inl (.related tuple final)

/-- The history records which input match or local evidence was used. -/
inductive Evidence (T : Setoid Pattern) (image : Image size) where
  | select (index : Fin size) (matched : Nat)
  | change (p : Passage T)
  | read (d : Read T image)

inductive Site (n : Nat) where
  | root (i : Fin n)
  | child
  | read

/-- Each child request crosses the local boundary. -/
def nested : Continuation → Block
  | .yield value => .yield value
  | .invoke q next => .invoke (.inr q) fun v => nested (next v)
  | .refuse | .fresh .. => .refuse
  | .check e _ => e.elim

def acceptReturn (p : Passage T) : Response → Block
  | .inl (.reduced (w,t)) =>
    if t = p.contractum then .yield (answer (w,p.output)) else .refuse
  | _ => .refuse

variable (T image)

def entries : Site size → Entry RequestAt Response (Evidence T image)
  | .root i =>
    let code := image.rules.get i
    { Param := Input code
      request a := .inl a.1
      name a := .select i a.2.val
      body a := nested (code.start i.val (bindingsAt (code := code) a)) }
  | .child =>
    { Param := Passage T
      request p := .inr (.inl (.step p.input))
      name p := .change p
      body p := .invoke (.inl p.redex) (acceptReturn p) }
  | .read =>
    { Param := Read T image
      request r := .inr r.question
      name r := .read r
      body r := .yield r.response }

def calls := Entry.calls (entries T image)
def compile := CallFirings.program (Entry.machine (entries T image))

/-- The semantics of a body with its recursive calls left as holes. -/
def Runs (A : RequestAt → Response → Prop) (b : Block) (v : Response) : Prop :=
  (withoutFresh b).holdsIn Empty.elim A v

theorem invocation (A : RequestAt → Response → Prop) (q : RequestAt) (k : Response → Block) (v : Response) :
    Runs A (.invoke q k) v ↔ ∃ r, A q r ∧ Runs A (k r) v := Iff.rfl

theorem refusal (A : RequestAt → Response → Prop) (v : Response) :
    Runs A .refuse v ↔ False := Iff.rfl

theorem returned (A : RequestAt → Response → Prop) (x v : Response) :
    Runs A (.yield x) v ↔ x = v := Iff.rfl

theorem child_run (A : RequestAt → Response → Prop) (p : Passage T) (v : Response) :
    Runs A (.invoke (.inl p.redex) (acceptReturn p)) v ↔
      ∃ w, A (.inl p.redex) (answer (w, p.contractum)) ∧ answer (w,p.output) = v := by
  rw [invocation]
  constructor
  · rintro ⟨((_ | ⟨tuple, bs⟩) | bs), seen, finish⟩ <;> try exact False.elim finish
    rename_i pair
    obtain ⟨w,t⟩ := pair
    rw [acceptReturn] at finish
    split at finish
    · subst t
      exact ⟨w, seen, finish⟩
    · exact False.elim finish
  · rintro ⟨w, seen, rfl⟩
    exact ⟨_, seen, by simp only [answer, acceptReturn, ite_true, returned]⟩

/-- Unfolding one call of the machine. -/
theorem one (q : RequestAt) (v : Response) :
    (calls T image).leastModel q v ↔
      ∃ i, ∃ p : (entries T image i).Param,
        (entries T image i).request p = q ∧
        Runs (calls T image).leastModel ((entries T image i).body p) v := by
  exact (show (calls T image).consequence (calls T image).leastModel q v =
      (calls T image).leastModel q v by rw [Program.consequence_leastModel]) ▸ by
    change (∃ tag b, (calls T image).entry q tag b ∧ Runs (calls T image).leastModel b v) ↔ _
    constructor
    · rintro ⟨_, _, ⟨i,p,eq,rfl,rfl⟩, holds⟩
      exact ⟨i,p,eq,holds⟩
    · rintro ⟨i,p,eq,holds⟩
      exact ⟨_,_,⟨i,p,eq,rfl,rfl⟩,holds⟩

/-- The responses visible at an internal operation when the root
witnesses are given by R. -/
inductive Inner (T : Setoid Pattern) (image : Image size) (R : Pattern → Witness → Pattern → Prop) :
    Question → Response → Prop
  | observe (r : Read T image) : Inner T image R r.question r.response
  | child (p : Passage T) (w : Witness) : R p.redex w p.contractum →
      Inner T image R (.inl (.step p.input)) (answer (w,p.output))

variable (env : Engine.RelationEnv) (lang : LanguageDef.Source) (mode : Inputs)

abbrev Valid (s : Pattern) (w : Witness) (t : Pattern) :=
  Inputs.StepValid mode env lang s w t (.equational T)

def Meaning : RequestAt → Response → Prop
  | .inl s, v => ∃ w t, Valid T env lang mode s w t ∧ answer (w,t) = v
  | .inr q, v => Inner T (RequestInputs.translate mode env lang) (Valid T env lang mode) q v

theorem call_iff {R : Pattern → Witness → Pattern → Prop} (s : Pattern) (v : Response) :
    Inner T image R (.inl (.step s)) v ↔
      ∃ a b w t, T.r s a ∧ R a w b ∧ T.r b t ∧ answer (w,t) = v := by
  constructor
  · intro done
    generalize h : (Sum.inl (.step s) : Question) = q at done
    cases done with
    | child p w root =>
      have same : s = p.input := Sum.inl.inj h |> RequestFor.step.inj
      subst s
      exact ⟨_,_,_,_,p.before,root,p.after,rfl⟩
    | observe d => cases d <;> cases h
  · rintro ⟨a,b,w,t,h,ok,k,rfl⟩
    exact .child ⟨s,a,b,t,h,k⟩ w ok

theorem capture_iff {R : Pattern → Witness → Pattern → Prop} (sites : Frame) (d : Nat)
    (out val : Pattern) (known : Bindings) (v : Response) :
    Inner T image R (.inr (.capture ((ScopedPatterns.replyPattern mode sites d out).ready known) val)) v ↔
      ∃ bs, (∃ shown, T.r val shown ∧ bs ∈ mode.outputs sites d out shown (some known)) ∧ Sum.inr bs = v := by
  constructor
  · intro done
    generalize h : (Sum.inr (.capture ((ScopedPatterns.replyPattern mode sites d out).ready known) val) : Question) = q at done
    cases done with
    | child => cases h
    | observe d =>
      cases d with
      | capture _ _ t same matched found =>
        cases h
        rw [ScopedPatterns.reply_entered] at found
        exact ⟨_,⟨t,same,found⟩,rfl⟩
      | _ => cases h
  · rintro ⟨bs,⟨t,same,m⟩,rfl⟩
    rw [← ScopedPatterns.reply_entered] at m
    exact .observe (.capture _ val t same bs m)

theorem supply_iff {R : Pattern → Witness → Pattern → Prop} (bs : Bindings) (names : List String)
    (v : Response) :
    Inner T image R (.inr (.supply bs names)) v ↔
      ∃ known, (∃ proposal, assign? bs names proposal = some known) ∧ Sum.inr known = v := by
  constructor
  · intro done
    generalize h : (Sum.inr (.supply bs names) : Question) = q at done
    cases done with
    | child => cases h
    | observe d =>
      cases d <;> cases h
      rename_i known entered
      exact ⟨known, entered, rfl⟩
  · rintro ⟨known, entered, rfl⟩
    exact .observe (.supply bs names known entered)

theorem fresh_iff {R : Pattern → Witness → Pattern → Prop} (sites : Frame) (bs : Bindings) (c : FreshnessCondition)
    (v : Response) :
    Inner T (RequestInputs.translate mode env lang) R (.inr (.fresh bs (ScopedPatterns.nameOperand (mode.scope sites) c.varName)
      (ScopedPatterns.subject (mode.scope sites) c.term))) v ↔
      ∃ final ∈ Guard.observe (mode.scope sites) env lang bs (.freshness c), Sum.inr final = v := by
  rw [Guard.read_fresh, ← fresh_exact]
  constructor
  · intro done
    generalize h : (Sum.inr (.fresh bs (ScopedPatterns.nameOperand (mode.scope sites) c.varName)
      (ScopedPatterns.subject (mode.scope sites) c.term)) : Question) = q at done
    cases done with
    | child => cases h
    | observe d =>
      cases d <;> cases h
      rename_i final checked
      exact ⟨final,checked,rfl⟩
  · rintro ⟨final,checked,rfl⟩
    exact .observe (.fresh bs _ _ final checked)

theorem query_sound {R : Pattern → Witness → Pattern → Prop} (sites : Frame)
    {name : String} {bs : Bindings} {args : List Pattern} {v : Response}
    (answered : Inner T (RequestInputs.translate mode env lang) R (.inl (.relation name bs (ScopedPatterns.columns (mode.scope sites) args))) v) :
    ∃ tuple final, PresentedQuery T env lang bs name args final (mode.scope sites) ∧
      Sum.inl (Reply.related tuple final) = v := by
  generalize h : (Sum.inl (.relation name bs (ScopedPatterns.columns (mode.scope sites) args)) : Question) = q at answered
  cases answered with
  | child => cases h
  | observe d =>
    cases d with
    | relation _ _ _ tuple shown found same extra final matched merged =>
      cases h
      rw [ScopedPatterns.accept_exact] at matched
      simp only [RequestInputs.translate, ToTransform.translate, ScopedPatterns.provided_exact] at found
      exact ⟨tuple,final,⟨tuple,found,shown,same,extra,matched,merged⟩,rfl⟩
    | _ => cases h

abbrev Executes (A : RequestAt → Response → Prop) (b : Continuation) (v : Response) :=
  Runs A (nested b) v

variable {T env lang mode}
variable {v : Response}

theorem invocation_at {A : RequestAt → Response → Prop} {q : Question}
    {k : Response → Continuation} :
    Executes A (.invoke q k) v ↔ ∃ r, A (.inr q) r ∧ Executes A (k r) v := by
  rw [Executes, nested, invocation]

theorem choose_sound {bs : Bindings} {s : Pattern} {next : Bindings → Continuation}
    (ran : Executes (Meaning T env lang mode) (RequestInputs.choose mode bs s next) v) :
    ∃ proposal known, mode.enter? bs s proposal = some known ∧
      Executes (Meaning T env lang mode) (next known) v := by
  cases mode with
  | literal => exact ⟨[], bs, rfl, ran⟩
  | schematic =>
    rw [RequestInputs.choose, inspect] at ran
    obtain ⟨r,inner,rest⟩ := invocation_at.mp ran
    obtain ⟨known, ⟨proposal, entered⟩, rfl⟩ := (supply_iff T _ bs _ r).mp inner
    exact ⟨proposal, known, entered, rest⟩

theorem step_sound {sites : Frame} {current : Bindings} {p : Premise}
    {s t : Pattern} (ends : stepEndpoints p = some (s,t))
    {next : Witness → Bindings → Continuation}
    (ran : Executes (Meaning T env lang mode) (RequestInputs.ask mode sites current p next) v) :
    ∃ w final, Inputs.PremiseValid mode env lang sites current p w final (.equational T) ∧
      Executes (Meaning T env lang mode) (next w final) v := by
  simp only [RequestInputs.ask, ends] at ran
  obtain ⟨proposal, known, entered, ran⟩ := choose_sound ran
  rw [RequestInputs.send] at ran
  cases moved : mode.send sites known (mode.level sites p) s with
  | none => rw [moved] at ran; exact False.elim ran
  | some term =>
    rw [moved] at ran
    obtain ⟨resp, inner, resumed⟩ := invocation_at.mp ran
    obtain ⟨redex, target, w, candidate, before, valid, after, rfl⟩ :=
      (call_iff T (RequestInputs.translate mode env lang) term resp).mp inner
    change Executes _ (onReply known _ (w,candidate) next) _ at resumed
    obtain ⟨reply, inspected, rest⟩ := invocation_at.mp resumed
    obtain ⟨matched, found, rfl⟩ := (capture_iff T (RequestInputs.translate mode env lang)
      mode sites (mode.level sites p) t candidate known reply).mp inspected
    simp only at rest
    simp only [ScopedPatterns.ReturnPattern.mode_ready,ScopedPatterns.reply_mode] at rest
    cases merged : mode.combine known matched with
    | none => rw [merged] at rest; exact False.elim rest
    | some final =>
      rw [merged] at rest
      obtain ⟨built, resolved⟩ := (ScopedInputs.solve_iff mode sites current (mode.level sites p)
        s term matched final).mp ⟨proposal, known, entered, moved, merged⟩
      rw [← ScopedInputs.recover entered merged] at found
      exact ⟨_,_,.equationalStep ends built before valid after found resolved,rest⟩

open Hosting.Premises.CallReturn.Enumeration (traverse)

mutual
theorem premise_sound (sites : Frame) (current : Bindings) (p : Premise)
    (next : Witness → Bindings → Continuation)
    (ran : Executes (Meaning T env lang mode) (RequestInputs.readPort mode sites current p next) v) :
    ∃ w final, Inputs.PremiseValid mode env lang sites current p w final (.equational T) ∧
      Executes (Meaning T env lang mode) (next w final) v := by
  cases p with
  | congruence _ _ | scopedStep _ => exact step_sound rfl ran
  | freshness c =>
    rw [RequestInputs.readPort, readCall, inspect] at ran
    obtain ⟨reply, found, rest⟩ := invocation_at.mp ran
    obtain ⟨final, checked, rfl⟩ := (fresh_iff T env lang mode sites current c reply).mp found
    exact ⟨_,_,.equationalFreshness checked,rest⟩
  | relationQuery name args =>
    rw [RequestInputs.readPort, readCall] at ran
    obtain ⟨reply, found, rest⟩ := invocation_at.mp ran
    obtain ⟨_,_,checked,rfl⟩ := query_sound T env lang mode sites
      (name := name) (bs := current) (args := args) found
    exact ⟨_,_,.equationalQuery checked,rest⟩
  | forAll c x body =>
    rw [RequestInputs.readPort] at ran
    split at ran
    next kind elements selected =>
      obtain ⟨ws,ok,rest⟩ := each_sound (mode.localSites sites c x body) current x body elements
        (fun proofs => next (.forAll proofs) current) ran
      exact ⟨_,_,.equationalForAll selected ok,rest⟩
    next => exact False.elim ran
termination_by (sizeOf p, 0)

theorem each_sound (sites : Frame) (current : Bindings) (x : String) (p : Premise)
    (items : List Pattern) (next : List Witness → Continuation)
    (ran : Executes (Meaning T env lang mode)
      (traverse (fun item more => RequestInputs.readPort mode sites (bindParameter current x item) p fun w _ => more w)
        items next) v) :
    ∃ ws, Inputs.ForAllValid mode env lang sites current x p items ws (.equational T) ∧
      Executes (Meaning T env lang mode) (next ws) v := by
  cases items with
  | nil => exact ⟨[], .equationalNil, ran⟩
  | cons item tail =>
    rw [Enumeration.traverse] at ran
    obtain ⟨w,_,first,rest⟩ := premise_sound sites (bindParameter current x item) p _ ran
    obtain ⟨ws,later,finish⟩ := each_sound sites current x p tail (fun ps => next (w :: ps)) rest
    exact ⟨_, .equationalCons first later, finish⟩
termination_by (sizeOf p, items.length + 1)
end

theorem premises_sound (sites : Frame) (current : Bindings) (ps : List Premise)
    (next : List Witness → Bindings → Continuation)
    (ran : Executes (Meaning T env lang mode) (RequestInputs.readPorts mode sites ps current next) v) :
    ∃ ws final, Inputs.PremisesValid mode env lang sites current ps ws final (.equational T) ∧
      Executes (Meaning T env lang mode) (next ws final) v := by
  induction ps generalizing sites current next with
  | nil => exact ⟨_,_,.equationalNil _,ran⟩
  | cons p tail ih =>
    rw [RequestInputs.readPorts] at ran
    obtain ⟨w,bs,first,rest⟩ := premise_sound sites current p _ ran
    obtain ⟨_,_,later,done⟩ := ih (mode.next sites) bs (fun ws => next (w :: ws)) rest
    exact ⟨_,_,.equationalCons first later,done⟩

theorem root_sound (index : Fin lang.rewrites.length) (s : Pattern) (bs : Bindings)
    (matched : bs ∈ ScopedPatterns.run ((RequestInputs.translate mode env lang).rules.get index).left s)
    (ran : Executes (Meaning T env lang mode) (((RequestInputs.translate mode env lang).rules.get index).start index.val bs) v) :
    Meaning T env lang mode (.inl s) v := by
  rw [RequestInputs.rule_at, RequestInputs.start, RequestInputs.enter] at ran
  rw [RequestInputs.rule_at, RequestInputs.encode, ScopedPatterns.entry_exact] at matched
  obtain ⟨ws,final,checked,finish⟩ := premises_sound _ _ _ _ ran
  cases reduced : ruleReduct? (lang.rewrites.get index) final mode with
  | none => rw [reduced] at finish; exact False.elim finish
  | some target =>
    rw [reduced] at finish
    exact ⟨_,_,.equationalRule (List.getElem?_eq_getElem index.isLt) matched checked reduced,finish⟩

/-- All calls of the machine are included in the declared reading.
The candidate model is built directly from the equational derivations. -/
theorem sound (T : Setoid Pattern) (env : Engine.RelationEnv) (lang : LanguageDef.Source) (mode : Inputs) :
    (calls T (RequestInputs.translate mode env lang)).leastModel ≤ Meaning T env lang mode := by
  apply Program.leastModel_le
  rintro q v ⟨_,_,⟨idx,p,rfl,rfl,rfl⟩,ran⟩
  change Runs _ ((entries T (RequestInputs.translate mode env lang) idx).body p) v at ran
  cases idx with
  | root i =>
    exact root_sound i p.1 _ (List.get_mem _ p.2) ran
  | read =>
    change p.response = v at ran
    subst v
    exact Inner.observe _
  | child =>
    obtain ⟨w, seen, rfl⟩ := (child_run T _ p _).mp ran
    obtain ⟨proof,t,valid,eq⟩ := seen
    simp only [answer, Sum.inl.injEq, Reply.reduced.injEq, Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    exact Inner.child p _ valid

#print axioms sound

abbrev Model (T : Setoid Pattern) (env : Engine.RelationEnv) (lang : LanguageDef.Source) (mode : Inputs) :=
  (calls T (RequestInputs.translate mode env lang)).leastModel

theorem use_read {q : Question} {k : Response → Continuation}
    (d : Read T (RequestInputs.translate mode env lang)) (eq : d.question = q)
    (tail : Executes (Model T env lang mode) (k d.response) v) :
    Executes (Model T env lang mode) (.invoke q k) v := by
  apply invocation_at.mpr
  exact ⟨_, (one ..).mpr ⟨.read, d, congrArg Sum.inr eq, rfl⟩, tail⟩

theorem use_choice {bs s proposal known} {next : Bindings → Continuation}
    (entered : Inputs.enter? mode bs s proposal = some known)
    (tail : Executes (Model T env lang mode) (next known) v) :
    Executes (Model T env lang mode) (RequestInputs.choose mode bs s next) v := by
  cases mode with
  | literal =>
    cases Option.some.inj (show some bs = some known from entered)
    exact tail
  | schematic =>
    rw [RequestInputs.choose, inspect]
    exact use_read (.supply bs (Inputs.missing bs s) known ⟨proposal,entered⟩) rfl tail

theorem use_step {sites : Frame} {bs matched final : Bindings} {premise : Premise}
    {s t actual u y z : Pattern} {w : Witness}
    (endpoints : stepEndpoints premise = some (s,t))
    (input : mode.request? sites bs (mode.level sites premise) s final = some actual)
    (before : T.r actual u) (result : Model T env lang mode (.inl u) (answer (w,y)))
    (after : T.r y z) (selection : ∃ shown, T.r z shown ∧
      matched ∈ mode.outputs sites (mode.level sites premise) t shown (mode.enter? bs s final))
    (merged : mode.resolve? bs s matched final = some final) (next : Witness → Bindings → Continuation)
    (tail : Executes (Model T env lang mode) (next (.premiseStep w z matched final) final) v) :
    Executes (Model T env lang mode) (RequestInputs.ask mode sites bs premise next) v := by
  let pass : Passage T := ⟨actual,u,y,z,before,after⟩
  obtain ⟨proposal,known,entered,built,continued⟩ :=
    (ScopedInputs.solve_iff mode sites bs (mode.level sites premise) s actual matched final).mpr
      ⟨input, merged⟩
  simp only [RequestInputs.ask, endpoints]
  apply use_choice entered
  simp only [RequestInputs.send, built]
  apply invocation_at.mpr
  refine ⟨answer (w,z), (one ..).mpr ⟨.child, pass, rfl,
    (child_run T _ pass _).mpr ⟨w,result,rfl⟩⟩, ?_⟩
  change Executes _ (onReply known _ (w,z) next) _
  obtain ⟨shown,same,seen⟩ := selection
  rw [ScopedInputs.recover entered continued, ← ScopedPatterns.reply_entered] at seen
  rw [onReply, inspect]
  apply use_read (.capture _ z shown same matched seen) rfl
  simpa only [Read.response, ScopedPatterns.ReturnPattern.mode_ready, ScopedPatterns.reply_mode, continued] using tail

theorem use_root {i : Nat} {s : Pattern} {r : RewriteRule} {initial : Bindings}
    (found : lang.rewrites[i]? = some r)
    (matched : initial ∈ mode.matchLeft r s)
    (ran : Executes (Model T env lang mode) (RequestInputs.enter mode r i initial) v) :
    Model T env lang mode (.inl s) v := by
  obtain ⟨bound,rfl⟩ := List.getElem?_eq_some_iff.mp found
  let idx : Fin lang.rewrites.length := ⟨i,bound⟩
  let code := (RequestInputs.translate mode env lang).rules.get idx
  have seen : initial ∈ ScopedPatterns.run code.left s := by
    simp only [code, RequestInputs.rule_at, RequestInputs.encode, ScopedPatterns.entry_exact, List.get_eq_getElem]
    exact matched
  obtain ⟨j,atIndex⟩ := List.mem_iff_get.mp seen
  let arg : Input code := ⟨s,j⟩
  apply (one ..).mpr
  refine ⟨.root idx,arg,rfl,?_⟩
  change Executes _ (code.start i (bindingsAt (code := code) arg)) _
  have boundAt : bindingsAt (code := code) arg = initial := atIndex
  rw [boundAt]
  unfold code
  rw [RequestInputs.rule_at, RequestInputs.start]
  exact ran

/- Construct the calls of a given proof. Each recursive use is on a
child witness, a remaining list of ports, or a remaining list of members. -/
mutual
theorem complete {s t : Pattern} (w : Witness)
    (valid : Inputs.StepValid mode env lang s w t (.equational T)) :
    Model T env lang mode (.inl s) (answer (w,t)) := by
  cases valid with
  | @equationalRule _ _ _ i r initial final ws selected matched premises reduced =>
    apply use_root selected matched
    rw [RequestInputs.enter]
    apply complete_ports ws premises
    rw [reduced]
    rfl
termination_by sizeOf w

theorem complete_ports {v : Response} {sites : Frame} {initial final : Bindings} {ps : List Premise}
    (ws : List Witness) (valid : Inputs.PremisesValid mode env lang sites initial ps ws final (.equational T))
    (next : List Witness → Bindings → Continuation)
    (tail : Executes (Model T env lang mode) (next ws final) v) :
    Executes (Model T env lang mode) (RequestInputs.readPorts mode sites ps initial next) v := by
  cases valid with
  | equationalNil => exact tail
  | equationalCons head rest =>
    rw [RequestInputs.readPorts]
    apply complete_port _ head
    exact complete_ports _ rest _ tail
termination_by sizeOf ws

theorem complete_port {v : Response} {sites : Frame} {initial final : Bindings} {p : Premise}
    (w : Witness) (valid : Inputs.PremiseValid mode env lang sites initial p w final (.equational T))
    (next : Witness → Bindings → Continuation)
    (tail : Executes (Model T env lang mode) (next w final) v) :
    Executes (Model T env lang mode) (RequestInputs.readPort mode sites initial p next) v := by
  cases valid with
  | @equationalFreshness _ _ _ _ c found =>
    rw [RequestInputs.readPort, readCall, inspect]
    rw [Guard.read_fresh, ← fresh_exact] at found
    exact use_read (.fresh initial _ _ final found) rfl tail
  | @equationalQuery _ _ _ _ name args found =>
    obtain ⟨tuple, original, shown, same, extra, matched, merged⟩ := found
    rw [← ScopedPatterns.accept_exact] at matched
    rw [← ScopedPatterns.provided_exact] at original
    rw [RequestInputs.readPort, readCall]
    exact use_read (.relation name initial _ tuple shown original same extra final matched merged) rfl tail
  | equationalStep endpoints moved before child after matched merged =>
    have ran := use_step endpoints moved before (complete _ child) after matched merged next tail
    cases p <;> first | exact ran | cases endpoints
  | equationalForAll selected proofs =>
    rw [RequestInputs.readPort, selected]
    apply complete_members _ proofs
    exact tail
termination_by sizeOf w

theorem complete_members {v : Response} {sites : Frame} {initial : Bindings} {x : String} {p : Premise}
    {items : List Pattern} (ws : List Witness)
    (valid : Inputs.ForAllValid mode env lang sites initial x p items ws (.equational T))
    (next : List Witness → Continuation)
    (tail : Executes (Model T env lang mode) (next ws) v) :
    Executes (Model T env lang mode)
      (traverse (fun item more => RequestInputs.readPort mode sites (bindParameter initial x item) p fun w _ => more w)
        items next) v := by
  cases valid with
  | equationalNil => exact tail
  | equationalCons first rest =>
    rw [Enumeration.traverse]
    apply complete_port _ first
    exact complete_members _ rest _ tail
termination_by sizeOf ws
end

variable (T env lang mode)

theorem returns_iff_valid_at (s t : Pattern) (w : Witness) :
    CallFirings.Returns (compile T (RequestInputs.translate mode env lang)) (.inl s) (answer (w,t)) ↔
      Inputs.StepValid mode env lang s w t (.equational T) := by
  rw [compile, CallFirings.Entry.returns_iff, ← Program.leastModel_iff_derivable]
  constructor
  · intro run
    obtain ⟨proof,target,valid,eq⟩ := sound T env lang mode _ _ run
    simp only [answer, Sum.inl.injEq, Reply.reduced.injEq, Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    exact valid
  · exact complete w

theorem returns_iff_step_at (s t : Pattern) :
    (∃ w, CallFirings.Returns (compile T (RequestInputs.translate mode env lang)) (.inl s) (answer (w,t))) ↔
      Inputs.StepWith mode (.equational T) env lang s t :=
  exists_congr fun w => returns_iff_valid_at T env lang mode s t w

/-- The same proof object can be replayed independently when a call
uses the written endpoints. The program does not contain a search bound. -/
theorem returns_iff_checked (s t : Pattern) (w : Witness) :
    CallFirings.Returns (compile ⊥ (RequestInputs.translate mode env lang)) (.inl s) (answer (w,t)) ↔
      mode.checkStep env lang s w = some t := by
  rw [returns_iff_valid_at, Inputs.checkStep_eq_some_iff]
  exact ⟨stepValid_presentation_of_equational (fun _ _ => Iff.rfl) w,
    stepValid_equational_of_presentation _ w⟩

#print axioms returns_iff_checked

theorem returns_iff_valid (s t : Pattern) (w : Witness) :
    CallFirings.Returns (compile T (translate env lang)) (.inl s) (answer (w,t)) ↔
      Fixed.StepValid env lang s w t (.equational T) := by
  rw [← RequestInputs.fixed]
  exact returns_iff_valid_at T env lang .literal s t w

theorem returns_iff_step (s t : Pattern) :
    (∃ w, CallFirings.Returns (compile T (translate env lang)) (.inl s) (answer (w,t))) ↔
      Fixed.StepWith (.equational T) env lang s t :=
  exists_congr fun w => returns_iff_valid T env lang s t w

#print axioms returns_iff_valid_at
#print axioms returns_iff_step_at
#print axioms complete
#print axioms returns_iff_valid
#print axioms returns_iff_step

/-! ## The internal equality generated by the compiled equations -/

open PathsModulo (Library)
open Relation (ReflTransGen)

def conversion (lib : Library size) : Setoid Pattern where
  r := lib.converted
  iseqv := ⟨fun _ => .refl, PathsModulo.reverse_conversion, ReflTransGen.trans⟩

theorem conversion_eq :
    conversion (PathsModulo.compile env lang) = OnePass.equivalentSetoid env lang :=
  Setoid.ext (PathsModulo.conversion_iff env lang)

def application (lib : Library size) (s t : Pattern) : Prop :=
  ∃ w, CallFirings.Returns (compile (conversion lib) lib.image) (.inl s) (answer (w,t))

theorem application_iff (s t : Pattern) :
    application (PathsModulo.compile env lang) s t ↔
      Fixed.StepWith (.equational (OnePass.equivalentSetoid env lang)) env lang s t := by
  rw [application, conversion_eq]
  exact returns_iff_step _ env lang s t

/-- With structural laws alone the fixed-input observations retain the
same interpretation of conversion as the public relation. -/
theorem step_modulo (free : lang.equations = []) (s t : Pattern) :
    let lib := PathsModulo.compile env lang
    lib.stepWith (application lib) s t ↔
      OnePass.StepModuloWith env lang (declaredBoundaryPolicy env lang) s t := by
  rw [declaredBoundaryPolicy_structural env lang free]
  exact PathsModulo.relative_step env lang (policy := .equational (OnePass.equivalentSetoid env lang))
    (application_iff env lang) s t

/-- Paths for every presentation with the equational internal reading.
Premises of equations themselves use the literal reading. -/
theorem reachability (s t : Pattern) :
    let lib := PathsModulo.compile env lang
    let theory := PathsModulo.sourceWith env lang (.equational (OnePass.equivalentSetoid env lang))
    ReflTransGen (lib.moveWith (application lib)) s t ↔ ∃ last, theory.MultiStep s last ∧ theory.Equiv last t :=
  PathsModulo.relative_reachability env lang (policy := .equational (OnePass.equivalentSetoid env lang))
    (application_iff env lang) s t

namespace Examples

open ScopedPremiseCorrespondence.Controls (atom)

def aliasLaw : Equation := ⟨"Alias", [], [], atom "A", atom "B", none⟩
def first : RewriteRule := ⟨"First", [], [], atom "B", atom "C", none⟩
def second : RewriteRule :=
  ⟨"Second", [], [.congruence (atom "A") (atom "C")], atom "Ask", atom "Done", none⟩
def language := LanguageDef.Source.ofRows "Alias" [] [] [aliasLaw] [first, second]
def exampleProof := Witness.rule 1 [] [.premiseStep (.rule 0 [] []) (atom "C") [] []]

/-- At the premise the caller asks for A. The child can only read B. -/
theorem inner_required :
    let lib := PathsModulo.compile Engine.RelationEnv.empty language
    application lib (atom "Ask") (atom "Done") ∧
      ¬ lib.rewrite (atom "Ask") (atom "Done") := by
  let env := Engine.RelationEnv.empty
  have same : OnePass.Equivalent env language (atom "A") (atom "B") := by
    refine .rel _ _ (.inContext .hole (redex := atom "A") (contractum := atom "B") (.inl ?_))
    exact .forward (equation := aliasLaw) (initial := []) (final := []) (List.mem_singleton_self _)
      (by decide +kernel) (by decide +kernel) (.nil _)
  constructor
  · apply (application_iff env language _ _).mpr
    refine ⟨exampleProof, .equationalRule (rule := second) (final := [])
      (by decide +kernel) (by decide +kernel) (.equationalCons ?_ (.equationalNil _)) (by decide +kernel)⟩
    exact .equationalStep (source := atom "A") (target := atom "C") (by rfl)
      (by decide +kernel) same (.equationalRule (rule := first) (final := []) (target := atom "C")
        (by decide +kernel) (by decide +kernel) (.equationalNil _) (by decide +kernel))
      (.refl _) ⟨_, .refl _, by decide +kernel⟩ (by decide +kernel)
  · have bound : enough Engine.RelationEnv.empty language 1 (atom "Ask") = true := by decide +kernel
    rw [PathsModulo.rewrite_iff, step_iff_mem_of_enough bound]
    decide +kernel

end Examples

#print axioms application_iff
#print axioms step_modulo
#print axioms reachability
#print axioms Examples.inner_required

end Mettapedia.GSLT.Compilation.Correctness.CallConversion
