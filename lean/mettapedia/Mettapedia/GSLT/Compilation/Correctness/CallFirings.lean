module

public import Mettapedia.GSLT.Compilation.Hosting.Premises.LeastModel
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Core

/-!
# Ordered calls by Transform firings

A semantic frame is a nonempty family of possible assignments. Terms
are functions on assignments, substitution is reindexing and equality
is extensional. The fresh opening of a rule pairs its parameters with
the old frame. A solution must match the input atom. Reading the made
occurrence at that same solution determines the output.

The call machine uses these rules to pass higher-order continuations.
No term representation, encoding of a stack, or equality decision on
functions is needed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CallFirings

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Interface (Frames)
open RuleSyntax

/-- A nonempty assignment space prevents empty families from solving
inconsistent equations by vacuity. -/
structure Space where
  Carrier : Type
  inhabited : Nonempty Carrier

def point : Space := ⟨Unit, ⟨()⟩⟩

abbrev Reindex (a b : Space) := b.Carrier → a.Carrier
abbrev Family (X : Type) (a : Space) := a.Carrier → Option X

def families (X : Type) : Frames (Family X) Reindex where
  E := Eq
  equivalence _ := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  act σ t := t ∘ σ
  id _ := id
  comp g f := f ∘ g
  act_id _ := rfl
  act_comp _ _ _ := rfl
  preserves := by intro a b f s t h; subst t; rfl

def extend : Extensions Reindex where
  Ext _ := Space
  target {a} b := ⟨a.Carrier × b.Carrier, by
    obtain ⟨x⟩ := a.inhabited
    obtain ⟨y⟩ := b.inhabited
    exact ⟨x,y⟩⟩
  weaken _ := Prod.fst

/-- The two patterns have the same parameters. Even a parameter type
with no inhabitants can be a rule domain. Its absent parameter yields
no input atom. -/
structure Schema (X : Type) where
  Param : Type
  take : Param → X
  make : Param → X

variable {X I : Type}

def Schema.locals (s : Schema X) : Space := ⟨Option s.Param, ⟨none⟩⟩

def Schema.rule (s : Schema X) : Rule (Family X) where
  locals := s.locals
  body := ⟨[Option.map s.take], [], [], [], [Option.map s.make]⟩
  collect := []

def program (rules : I → Schema X) : Program (Family X) where
  Site := I
  rule i := (rules i).rule

def state (x : X) : State (Family X) Bool where
  frame := point
  knowledge := []
  present := {false}
  label _ _ := some x

abbrev Action (rules : I → Schema X) (x : X) :=
  Firing Bool extend (program rules) (state x).frame

def openAt (rules : I → Schema X) (x : X) (i : I) : Action rules x where
  rule := (program rules).rule i
  occurrence := (program rules).occurrence i
  ext := (rules i).locals
  opening := Prod.snd
  selection := ⟨[false], [], [true]⟩
  seen := []

def inst {rules : I → Schema X} {x : X} {i : I} (p : (rules i).Param) :
    Reindex (extend.target (openAt rules x i).ext) point := fun _ => ((), some p)

theorem openAt_fresh (rules : I → Schema X) (x : X) (i : I) :
    (openAt rules x i).Fresh (families X) (state x) := by
  intro b g h
  exact ⟨fun z => (g z, h z), fun _ _ => rfl, fun _ _ => rfl⟩

theorem inst_models {rules : I → Schema X} {x : X} {i : I} (p : (rules i).Param)
    (matchesInput : (rules i).take p = x) :
    (families X).Models (inst (x := x) p)
      ((openAt rules x i).information (families X) (state x)) := by
  intro eq member
  change eq ∈ [(fun a => a.2.map (rules i).take, fun _ => some x)] at member
  obtain rfl := List.mem_singleton.mp member
  change (fun _ : Unit => some ((rules i).take p)) = fun _ => some x
  rw [matchesInput]

theorem openAt_admits {rules : I → Schema X} {x : X} {i : I} (p : (rules i).Param)
    (matchesInput : (rules i).take p = x) :
    (RuleSyntax.step (families X) Bool extend (program rules)).Admits
      (s := state x) (openAt rules x i) := by
  rw [RuleSyntax.admits_iff]
  refine ⟨openAt_fresh rules x i, ?_, ?_, ⟨point, inst (x := x) p, inst_models p matchesInput⟩, ?_, ?_⟩
  · simp [openAt, program, Schema.rule]; exact ⟨rfl, rfl⟩
  · constructor <;> simp [state, openAt, Selection.commit]
  · intro c member
    cases member
  · intro c member
    cases member

/-- Observe an actual admission and its made atom. No opening,
selection or solution is prescribed to the observer. -/
def AtSite (P : Program (Family X)) (x : X) (i : P.Site) (y : X) : Prop :=
  ∃ (f : Firing Bool extend P (state x).frame) (σ : Reindex (extend.target f.ext) point) (made : Bool),
    f.site = i ∧ (RuleSyntax.step (families X) Bool extend P).Admits (s := state x) f ∧
    (families X).Models σ (f.information (families X) (state x)) ∧
    made ∈ f.selection.made ∧ (f.result (families X) (state x)).label made (σ ()) = some y

abbrev Fires (rules : I → Schema X) (x : X) (i : I) (y : X) :=
  AtSite (program rules) x i y

theorem fires_of_instance {rules : I → Schema X} {x y : X} {i : I}
    (p : (rules i).Param) (start : (rules i).take p = x) (finish : (rules i).make p = y) :
    Fires rules x i y := by
  refine ⟨openAt rules x i, inst (x := x) p, true, rfl, openAt_admits p start,
    inst_models p start, List.mem_singleton_self _, ?_⟩
  change some ((rules i).make p) = some y
  rw [finish]

theorem instance_of_fires {rules : I → Schema X} {x y : X} {i : I} (h : Fires rules x i y) :
    ∃ p : (rules i).Param, (rules i).take p = x ∧ (rules i).make p = y := by
  obtain ⟨f, σ, made, rfl, admitted, solved, present, out⟩ := h
  change f.Admits (families X) (state x) at admitted
  have oneTake : f.selection.taken.length = 1 := by
    rw [← admitted.1.2.2.2.1, ← f.rule_site]
    rfl
  have oneMade : f.selection.made.length = 1 := by
    rw [← admitted.1.2.2.2.2.2.1, ← f.rule_site]
    rfl
  obtain ⟨old, taken⟩ := List.length_eq_one_iff.mp oneTake
  obtain ⟨new, written⟩ := List.length_eq_one_iff.mp oneMade
  rw [written, List.mem_singleton] at present
  subst new
  rcases f with ⟨r, ⟨site, rfl⟩, ext, opening, selection, seen⟩
  let f : Action rules x := ⟨(program rules).rule site, (program rules).occurrence site, ext, opening, selection, seen⟩
  have source := f.take_solved solved (p := (families X).act opening (Option.map (rules site).take)) (o := old)
    (by change _ ∈ [_].zip selection.taken; change selection.taken = [old] at taken; rw [taken]; exact .head _)
  have target := f.result_label_made admitted.1 (o := made)
    (t := (families X).act opening (Option.map (rules site).make))
    (by change _ ∈ selection.made.zip [_]; change selection.made = [made] at written; rw [written]; exact .head _)
  change (f.result (families X) (state x)).label made (σ ()) = some y at out
  rw [target] at out
  have input : Option.map (rules site).take (opening (σ ())) = some x :=
    congrFun (show _ = _ from source) ()
  change Option.map (rules site).make (opening (σ ())) = some y at out
  cases value : opening (σ ()) with
  | none => rw [value] at input; cases input
  | some p =>
    rw [value] at input out
    exact ⟨p, Option.some.inj input, Option.some.inj out⟩

theorem fires_iff {rules : I → Schema X} {x y : X} {i : I} :
    Fires rules x i y ↔ ∃ p : (rules i).Param, (rules i).take p = x ∧ (rules i).make p = y :=
  ⟨instance_of_fires, fun ⟨p, h, k⟩ => fires_of_instance p h k⟩

#print axioms fires_iff

section Machine

open Hosting.Premises.CallReturn (Body Control Event)
open Hosting.Premises

variable {Q V R : Type}

abbrev Stack (Q V : Type) := List (CallReturn.Frame Q V Empty)
abbrev Log (Q V R : Type) := List (Event Q V Empty R)
abbrev Configuration (Q V R : Type) := CallReturn.State Q V Empty × Log Q V R

/-- A port reads the current bindings and passes its local evidence and
an extended binding environment to the remaining ports. -/
def visit {Port Env Proof : Type}
    (read : Port → Env → (Proof → Env → Body Q V Empty) → Body Q V Empty) :
    List Port → Env → (List Proof → Env → Body Q V Empty) → Body Q V Empty
  | [], current, finish => finish [] current
  | port :: rest, current, finish =>
    read port current fun proof next => visit read rest next fun tail => finish (proof :: tail)

/-- An ordered clause. A parameter identifies an initial choice.
The continuation receives the answers to the written list of ports. -/
structure Clause (Q V R : Type) where
  Param : Type
  request : Param → Q
  name : Param → R
  Env : Type
  Port : Type
  Proof : Type
  ports : List Port
  start : Param → Env
  read : Port → Env → (Proof → Env → Body Q V Empty) → Body Q V Empty
  finish : Param → List Proof → Env → Option V

def Clause.body (c : Clause Q V R) (a : c.Param) : Body Q V Empty :=
  visit c.read c.ports (c.start a) fun proofs final =>
    match c.finish a proofs final with
    | none => .refuse
    | some v => .yield v

/-- A finite read names its actual position, even for equal answers. -/
def table {Key : Type} (request : Key → Q) (entries : Key → List (R × V)) : Clause Q V R where
  Param := (k : Key) × Fin (entries k).length
  request p := request p.1
  name p := ((entries p.1).get p.2).1
  Env := V
  Port := Empty
  Proof := Empty
  ports := []
  start p := ((entries p.1).get p.2).2
  read e := e.elim
  finish _ _ result := some result

inductive Site (I : Type) where
  | enter (index : I)
  | push
  | yield
  | pop

def Move (P : Program (Family X)) (a b : X) : Prop :=
  ∃ site, AtSite P a site b

/-- A receipt retains all entries and return events of the computation. -/
def Returns (P : Program (Family (Configuration Q V R))) (q : Q) (v : V) : Prop :=
  ∃ log, Relation.ReflTransGen (Move P) (⟨.call q, []⟩, []) (⟨.returned v, []⟩, log)

/-- The machine needs an entry and a body. Ordered clauses and adapters
between calls are two ways to construct one. -/
structure Entry (Q V R : Type) where
  Param : Type
  request : Param → Q
  name : Param → R
  body : Param → Body Q V Empty

def Clause.entry (c : Clause Q V R) : Entry Q V R := ⟨c.Param, c.request, c.name, c.body⟩

namespace Entry

/-- The declarations define entries only. Pushing and resuming a
continuation have the same rules in every language. -/
def calls (clauses : I → Entry Q V R) : CallReturn.Program Q V Empty R where
  entry request label code := ∃ i, ∃ a : (clauses i).Param,
    (clauses i).request a = request ∧ (clauses i).name a = label ∧ (clauses i).body a = code
  holds := Empty.elim

/-- One entry schema for each declaration, with three fixed stack
operations. The history is newest first. -/
def machine (clauses : I → Entry Q V R) : Site I → Schema (Configuration Q V R)
  | .enter i =>
    { Param := (clauses i).Param × Stack Q V × Log Q V R
      take := fun (a, k, h) => (⟨.call ((clauses i).request a), k⟩, h)
      make := fun (a, k, h) => (⟨.run ((clauses i).body a), k⟩, .enter ((clauses i).name a) :: h) }
  | .push =>
    { Param := Q × CallReturn.Frame Q V Empty × Stack Q V × Log Q V R
      take := fun (q, f, k, h) => (⟨.run (.invoke q f), k⟩, h)
      make := fun (q, f, k, h) => (⟨.call q, f :: k⟩, .push q :: h) }
  | .yield =>
    { Param := V × Stack Q V × Log Q V R
      take := fun (v, k, h) => (⟨.run (.yield v), k⟩, h)
      make := fun (v, k, h) => (⟨.returned v, k⟩, .yield v :: h) }
  | .pop =>
    { Param := V × CallReturn.Frame Q V Empty × Stack Q V × Log Q V R
      take := fun (v, f, k, h) => (⟨.returned v, f :: k⟩, h)
      make := fun (v, f, k, h) => (⟨.run (f v), k⟩, .pop v :: h) }

abbrev Advances (clauses : I → Entry Q V R) := Move (program (machine clauses))

variable {clauses : I → Entry Q V R}

theorem instance_event (site : Site I) (a : (machine clauses site).Param) :
    let before := (machine clauses site).take a
    let after := (machine clauses site).make a
    ∃ event, after.2 = event :: before.2 ∧ CallReturn.Step (calls clauses) before.1 event after.1 := by
  cases site with
  | enter i =>
    obtain ⟨p, k, h⟩ := a
    exact ⟨_, rfl, .enter ⟨i, p, rfl, rfl, rfl⟩⟩
  | push =>
    obtain ⟨q, f, k, h⟩ := a
    exact ⟨_, rfl, .push⟩
  | yield =>
    obtain ⟨v, k, h⟩ := a
    exact ⟨_, rfl, .yield⟩
  | pop =>
    obtain ⟨v, f, k, h⟩ := a
    exact ⟨_, rfl, .pop⟩

theorem event_fires {s t : CallReturn.State Q V Empty} {event : Event Q V Empty R}
    (step : CallReturn.Step (calls clauses) s event t) (h : Log Q V R) :
    Advances clauses (s, h) (t, event :: h) := by
  cases step with
  | @enter q r b k selected =>
    obtain ⟨i, a, rfl, rfl, rfl⟩ := selected
    exact ⟨.enter i, fires_of_instance (rules := machine clauses) (i := .enter i) (a, k, h) rfl rfl⟩
  | check _ => contradiction
  | @push q f k => exact ⟨.push, fires_of_instance (rules := machine clauses) (i := .push) (q, f, k, h) rfl rfl⟩
  | @yield v k => exact ⟨.yield, fires_of_instance (rules := machine clauses) (i := .yield) (v, k, h) rfl rfl⟩
  | @pop v f k => exact ⟨.pop, fires_of_instance (rules := machine clauses) (i := .pop) (v, f, k, h) rfl rfl⟩
  | fresh enabled _ _ => cases enabled

theorem advances_iff {a b : Configuration Q V R} :
    Advances clauses a b ↔
      ∃ event, b.2 = event :: a.2 ∧ CallReturn.Step (calls clauses) a.1 event b.1 := by
  constructor
  · rintro ⟨site, fired⟩
    obtain ⟨p, rfl, rfl⟩ := instance_of_fires fired
    exact instance_event site p
  · rcases a with ⟨s,h⟩
    rcases b with ⟨t,k⟩
    rintro ⟨event, eq, step⟩
    change k = _ at eq
    subst k
    exact event_fires step h

/-- Every call walk executes over the semantic frame. The suffix of the
history is the original history, so a walk composes in a larger run. -/
theorem run_of_walk {s t : CallReturn.State Q V Empty} {log : Log Q V R}
    (walk : CallReturn.Walk (calls clauses) s log t) (history : Log Q V R) :
    Relation.ReflTransGen (Advances clauses) (s, history) (t, log.reverse ++ history) := by
  induction walk generalizing history with
  | refl => exact .refl
  | step edge _ ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact .head (event_fires edge history) (ih _)

/-- Conversely every admitted sequence reads back in order. -/
theorem walk_of_run {a b : Configuration Q V R}
    (run : Relation.ReflTransGen (Advances clauses) a b) :
    ∃ log, CallReturn.Walk (calls clauses) a.1 log b.1 ∧ b.2 = log.reverse ++ a.2 := by
  induction run with
  | refl => exact ⟨[], .refl _, rfl⟩
  | tail _ edge ih =>
    obtain ⟨log, walk, history⟩ := ih
    obtain ⟨event, written, step⟩ := advances_iff.mp edge
    refine ⟨log ++ [event], walk.append _ (.step step (.refl _)), ?_⟩
    rw [written, history, List.reverse_append, List.append_assoc]
    rfl

theorem run_iff_walk {s t : CallReturn.State Q V Empty} {log : Log Q V R} :
    Relation.ReflTransGen (Advances clauses) (s, []) (t, log.reverse) ↔
      CallReturn.Walk (calls clauses) s log t := by
  constructor
  · intro run
    obtain ⟨trace, walk, eq⟩ := walk_of_run run
    change log.reverse = trace.reverse ++ [] at eq
    rw [List.append_nil, List.reverse_inj] at eq
    exact eq.symm ▸ walk
  · intro walk
    simpa only [List.append_nil] using run_of_walk walk []

theorem returns_iff (q : Q) (v : V) :
    Returns (program (machine clauses)) q v ↔ (calls clauses).derivable q v := by
  constructor
  · rintro ⟨log, run⟩
    refine ⟨log.reverse, (CallReturn.walk_iff _).mp (run_iff_walk.mp ?_)⟩
    rwa [List.reverse_reverse]
  · rintro ⟨trace, eval⟩
    exact ⟨trace.reverse, run_iff_walk.mpr ((CallReturn.walk_iff _).mpr eval)⟩

#print axioms advances_iff
#print axioms run_iff_walk
#print axioms returns_iff

end Entry

def declarations (clauses : I → Clause Q V R) : I → Entry Q V R :=
  fun i => (clauses i).entry

abbrev calls (clauses : I → Clause Q V R) := Entry.calls (declarations clauses)
abbrev machine (clauses : I → Clause Q V R) := Entry.machine (declarations clauses)

variable {clauses : I → Clause Q V R}

theorem returns_iff (q : Q) (v : V) :
    Returns (program (machine clauses)) q v ↔ (calls clauses).derivable q v :=
  Entry.returns_iff q v

end Machine

end Mettapedia.GSLT.Compilation.Correctness.CallFirings
