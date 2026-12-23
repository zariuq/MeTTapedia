module

public import Mettapedia.GSLT.Compilation.Correctness.RuleExecution
public import Mettapedia.GSLT.Compilation.Correctness.AuthoredMotionNative
public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementSearch
public import Mettapedia.GSLT.Compilation.Correctness.DependentResponses

/-!
# Compiling positive questions about a filtered language

A map sends the question forward. The receiving stage may answer it
by any derivation admitted by its own declarations.

* `ordered_iff` identifies the compiled program for a list of typed calls.
* `Movement.at_receiver` compares the actual search with a single store
  run at fixed receiving routes. `Movement.compile_iff` compares the
  same runs with the filtered meaning of the authored declarations.
* `Channels.at_receiver` also allows the two endpoints of a question
  and the hypotheses of a sequent to come from different stages.

A search rank pays for one finite candidate. The equivalences quantify
over ranks. Failure at a particular rank cannot justify absence.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompiler

open _root_.CategoryTheory
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleExecution
open DependentJudgments

universe u

variable {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
  (X : Interface.Frames Tm Hom) (a : Obj) (prior : G)

variable (S : InferenceTheory.{0})

/-- The order and multiplicity of the requests in the store are those
of the list. Success only observes whether every call returned. -/
def ordered (claims : List S.Judgment) :=
  batch S (fun x : S.Judgment × Unit => some x.1) X a prior
    (claims.map fun goal => (([],goal),()))

theorem ordered_iff (claims : List S.Judgment) :
    ordered X a prior S claims ↔ ∀ goal ∈ claims, S.Holds goal := by
  rw [ordered,batch_iff]
  constructor
  · intro done goal member
    exact (closed S X a prior goal).mp (done _ (List.mem_map.mpr ⟨goal,member,rfl⟩))
  · intro supported job member
    obtain ⟨goal,inList,rfl⟩ := List.mem_map.mp member
    exact (closed S X a prior goal).mpr (supported goal inList)

section Programs

open Mettapedia.Computability (Rules)
open Mettapedia.Computability.PrefixEnumeration (Enumeration)

/-- Effective data at one stage. The only semantic obligation concerns
one declaration with its ordered inputs, before taking any closure. -/
structure Code where
  Label : Type
  claims : Enumeration S.Judgment
  labels : Enumeration Label
  read : Rules S.Judgment Label
  presents : Presents S read

namespace Code

variable {S : InferenceTheory.{0}} (C : Code S)

abbrev Request (S : InferenceTheory.{0}) := List S.Judgment × S.Judgment
abbrev Lines := List (S.Judgment × Option C.Label)

def proposals : Enumeration C.Lines := (C.claims.product C.labels.options).lists

variable [DecidableEq S.Judgment]

def issue (q : Request S) (rank : Nat) : Option C.Lines :=
  (C.proposals.atRank rank).filter (accepts S C.read q.1 q.2)

theorem issued (q : Request S) (w : C.Lines) :
    (∃ n, C.issue q n = some w) ↔ accepts S C.read q.1 q.2 w := by
  constructor
  · rintro ⟨_,ok⟩
    exact (Option.filter_eq_some_iff.mp ok).2
  · intro ok
    obtain ⟨n,h⟩ := C.proposals.reaches w
    exact ⟨n,Option.filter_eq_some_iff.mpr ⟨h,ok⟩⟩

theorem answers (q : Request S) :
    (∃ n w, C.issue q n = some w) ↔ proves S X a prior q.1 q.2 := by
  rw [exists_comm]
  simp only [issued,certificate S X a prior C.read C.presents]

variable {m : Nat}

def tryAll (qs : Fin m → Request S) (rank : Nat) : Bool :=
  let codes := Enumeration.finite (B := fun _ : Fin m => C.Lines) (fun _ => C.proposals)
  (codes.atRank rank).any fun w =>
    (List.finRange m).all fun i => accepts S C.read (qs i).1 (qs i).2 (w i)

theorem all_iff (qs : Fin m → Request S) :
    (∃ n, C.tryAll qs n) ↔ ∀ i, S.Derives (· ∈ (qs i).1) (qs i).2 := by
  simp only [tryAll,Enumeration.search_iff,List.all_eq_true,List.mem_finRange,forall_const]
  constructor
  · rintro ⟨w,ok⟩ i
    exact (accepts_iff S C.read C.presents ..).mp ⟨w i,ok i⟩
  · intro each
    choose w good using fun i => (accepts_iff S C.read C.presents ..).mpr (each i)
    exact ⟨w,good⟩

/-- One queue of open calls. A repeated request can return again, and
its local hypotheses do not enter another request's environment. -/
def execute (qs : Fin m → Request S) :=
  batch S (fun x : S.Judgment × Unit => some x.1) X a prior
    (List.ofFn fun i => (qs i,()))

omit [DecidableEq S.Judgment] in
theorem executes (qs : Fin m → Request S) :
    execute X a prior qs ↔ ∀ i, S.Derives (· ∈ (qs i).1) (qs i).2 := by
  simp only [execute,batch_iff,List.mem_ofFn]
  constructor
  · exact fun h i => (proves_iff S X a prior ..).mp (h _ ⟨i,rfl⟩)
  · rintro h _ ⟨i,rfl⟩
    exact (proves_iff S X a prior ..).mpr (h i)

theorem tryAll_iff (qs : Fin m → Request S) :
    (∃ n, C.tryAll qs n) ↔ execute X a prior qs := by
  rw [all_iff,executes]

variable {T : InferenceTheory.{0}} [DecidableEq T.Judgment] (B : Code T)

omit [DecidableEq S.Judgment] in
/-- A proposed translation can be tested locally by searching for
open images of the declared instances. Quantification over all source
instances need not be decidable. -/
theorem maps (f : S.Judgment → T.Judgment) :
    (∃ h : S ⟶ T, h.map = f) ↔
      ∀ x l ps, C.read x l = some ps →
        ∃ n w, B.issue (ps.map f,f x) n = some w := by
  rw [images S T B.read B.presents]
  constructor
  · intro showImage x l ps use
    obtain ⟨w,valid⟩ := showImage x ps ((C.presents _ _).mpr ⟨l,use⟩)
    obtain ⟨n,found⟩ := (B.issued (ps.map f,f x) w).mpr valid
    exact ⟨n,w,found⟩
  · intro search x ps use
    obtain ⟨l,h⟩ := (C.presents _ _).mp use
    obtain ⟨n,w,ok⟩ := search x l ps h
    exact ⟨w,(B.issued (ps.map f,f x) w).mp ⟨n,ok⟩⟩

end Code

end Programs

variable {J : Type} [SmallCategory J] [DecidableEq J] {m : Nat}
  (P : PresentedRoutes.Presentation J)

namespace Diagrams

open _root_.CategoryTheory.Limits
open InferenceTheory (ambient inject)

variable (D : J ⥤ InferenceTheory.{0}) (codes : ∀ j, Code (D.obj j))
    [deq : ∀ j, DecidableEq (D.obj j).Judgment]
    (sites : List J) (ne : sites ≠ []) (links : List Nat)
    {V : Type} (src : V → sites.toFinset)
    (claim : ∀ v, (D.obj (src v).val).Judgment)
    (hs : Fin m → List V) (goals : Fin m → V)

/-- A single route per origin serves the caller assumptions as well as
the conclusions. The target need not be one of the original stages. -/
def receive (k : J) (r : ∀ i ∈ sites.toFinset, i ⟶ k) (i : Fin m) :
    Code.Request (D.obj k) :=
  let move := fun v => (D.map (r _ (src v).property)).map (claim v)
  ((hs i).map move,move (goals i))

def search (rank : Nat) :=
  P.search sites ne links (fun k r =>
    (codes k).tryAll (receive D sites src claim hs goals k r)) rank

theorem search_iff :
    (∃ n, search P D codes sites ne links src claim hs goals n) ↔
      P.Inside sites.toFinset links ∧
        ∃ k w r, P.Certified sites.toFinset links k w r ∧
          Code.execute X a prior (receive D sites src claim hs goals k r) := by
  unfold search
  rw [P.search_iff]
  simp only [Code.tryAll_iff X a prior]

/-- Every variable, including each assumption of an open rule, can
originate at a different stage. A successful finite batch is witnessed
by a single receiver. Equality of parallel routes uses the given
index equations. The search itself reads generators and labels only. -/
theorem compile_iff (free : P.Free) (certs : P.Supported) (respects : P.Respects D)
    (inside : P.Inside sites.toFinset links) :
    let F := (P.diagram free certs D respects).F
    let atLimit := fun v => inject F (P.project.obj (src v).val) (claim v)
    (∃ n, search P D codes sites ne links src claim hs goals n) ↔
      ∀ i, (ambient F).Derives (· ∈ (hs i).map atLimit) (atLimit (goals i)) := by
  let F := (P.diagram free certs D respects).F
  have joint := FilteredSequents.simultaneous P free certs F inside src claim hs goals
  unfold search
  rw [P.search_iff,and_iff_right inside]
  simp only [Code.all_iff]
  exact joint.symm

end Diagrams

namespace Movement

open DependentJudgments.Motion.Consequences
open Stage (systems)
open Search (received)

section Maps

open AuthoredMotion.Native (Ticket children available)
open Mettapedia.Computability (Rules)

/-- A proposed instance gives a native citation and its typed calls.
The citation supplies the authority, the clause and the substitution.
Its replay determines the exact input list, including repetitions. -/
abbrev Label (T : Motion.Theory) := Ticket T × List (Fact T)

def read (T : Motion.Theory) : Rules (Fact T) (Label T) := fun x label =>
  if (children T x.val label.1).map Prod.snd = some (label.2.map Subtype.val)
  then some label.2 else none

theorem presents (T : Motion.Theory) : Presents (system T) (read T) := by
  intro x ps
  rw [show (system T).rule x ps = Use T x.val (ps.map Subtype.val) from rfl,available]
  constructor
  · rintro ⟨s,h,eq⟩
    refine ⟨(s.ticket,ps),?_⟩
    simp [read,← h,s.checked,eq]
  · rintro ⟨⟨t,ys⟩,ok⟩
    unfold read at ok
    split at ok
    · rename_i aligned
      obtain ⟨⟨addr,calls⟩,seen,eq⟩ := Option.map_eq_some_iff.mp aligned
      cases ok
      exact ⟨⟨x.val,t,addr,calls,seen⟩,rfl,eq⟩
    · contradiction

open Mettapedia.Computability.PrefixEnumeration (Enumeration)

/-- Filter a listing of data by a partial decoder. No default
inhabitant of the result type is needed, even for an empty sort. -/
def decodeAll {A B : Type} (listing : Enumeration A) (decode : A → Option B)
    (covers : ∀ b, ∃ a, decode a = some b) : Enumeration B where
  read n word := do
    let (a,rest) ← listing.read n word
    return (← decode a,rest)
  complete b := by
    obtain ⟨x,yes⟩ := covers b
    obtain ⟨word,k,seen⟩ := listing.complete x
    exact ⟨word,k,fun n enough tail => by simp [seen n enough tail,yes]⟩

abbrev Proposed (T : Motion.Theory) :=
  Σ q : Motion.Query T, Receipts q.requirements

def admit (T : Motion.Theory) (p : Proposed T) : Option (Fact T) :=
  if ok : replay T.entry _ p.2 then
    some ⟨p.1,(replay_iff T.entry _).mp ⟨p.2,ok⟩⟩
  else none

def claims (T : Motion.Theory) : Enumeration (Fact T) :=
  let all : Enumeration (Proposed T) :=
    (Motion.Listing.requests T).sigma (fun q => Listing.receipts q.requirements)
  decodeAll all (admit T) fun x => by
    obtain ⟨h,ok⟩ := (replay_iff T.entry _).mpr x.property
    exact ⟨⟨x.val,h⟩,by simp [admit,ok]⟩

def tickets (T : Motion.Theory) : Enumeration (AuthoredMotion.Native.Ticket T) :=
  let direct := Motion.Listing.tickets T
  let converted := (Motion.Listing.transports T).product direct
  (direct.sum converted).sum (Motion.Listing.requests T).lists

/-- This supplies all three effective operations from the installed
dependent declarations. No oracle for theorems or termination is used. -/
def code (T : Motion.Theory) : Code (system T) where
  Label := Label T
  claims := claims T
  labels := (tickets T).product (claims T).lists
  read := read T
  presents := presents T

/-- This tests a proposed interpretation one rule instance at a time.
An instance can be discharged by a hypothesis alone, a single rule
or any finite derivation. No source proof search occurs in this test. -/
theorem interpretation (A B : Stage) (f : A.Judgment → B.Judgment) :
    (∃ h : A ⟶ B, h.map = f) ↔
      ∀ x l ps, read A.theory x l = some ps →
        ∃ n w, (code B.theory).issue (ps.map f,f x) n = some w :=
  Code.maps (code A.theory) (code B.theory) f

theorem local_execution (A : Stage) (hs : List A.Judgment) (q : A.Judgment) :
    (∃ lines, accepts (system A.theory) (read A.theory) hs q lines) ↔
      proves (system A.theory) X a prior hs q :=
  certificate _ X a prior _ (presents A.theory) hs q

end Maps

variable (F : J ⥤ Stage) (sites : List J) (ne : sites ≠ []) (links : List Nat)
  (origin : Fin m → sites.toFinset)
  (ask : ∀ i, (F.obj (origin i).val).Judgment)

def run (k : J) (r : ∀ i ∈ sites.toFinset, i ⟶ k) :=
  ordered X a prior (systems.obj (F.obj k)) (List.ofFn (received F sites origin ask k r))

theorem run_iff (k : J) (r : ∀ i ∈ sites.toFinset, i ⟶ k) :
    run X a prior F sites origin ask k r ↔
      ∀ i, (systems.obj (F.obj k)).Holds (received F sites origin ask k r i) := by
  simp only [run,ordered_iff,List.mem_ofFn]
  exact ⟨fun h i => h _ ⟨i,rfl⟩,fun h _ ⟨i,e⟩ => e ▸ h i⟩

/-- This correspondence is local. No global condition on the other
branches of the diagram is needed to validate a returned packet. -/
theorem at_receiver (k : J) (r : ∀ i ∈ sites.toFinset, i ⟶ k) :
    (∃ n w, Search.search P F sites ne links origin ask n = some ⟨k,r,w⟩) ↔
      P.Inside sites.toFinset links ∧ (∃ word, P.Certified sites.toFinset links k word r) ∧
        run X a prior F sites origin ask k r := by
  rw [run_iff,← Stage.batch_iff]
  constructor
  · rintro ⟨n,w,hit⟩
    obtain ⟨inside,route,ok⟩ :=
      (Search.response_iff P F sites ne links origin ask k r w).mp ⟨n,hit⟩
    exact ⟨inside,route,w,ok⟩
  · rintro ⟨inside,route,w,ok⟩
    obtain ⟨n,hit⟩ := (Search.response_iff P F sites ne links origin ask k r w).mpr
      ⟨inside,route,ok⟩
    exact ⟨n,w,hit⟩

theorem compile_iff (free : P.Free) (certs : P.Supported) (respects : P.Respects F)
    (inside : P.Inside sites.toFinset links) :
    (∀ i, Holds (P.diagram free certs F respects) (P.project.obj (origin i).val) (ask i)) ↔
      ∃ k word r, P.Certified sites.toFinset links k word r ∧
        run X a prior F sites origin ask k r := by
  rw [Search.simultaneous P F sites links origin ask free certs respects inside]
  simp only [run_iff]

end Movement

namespace Channels

open DependentJudgments.Public
open Mixed (holds after position atSource)

variable {n : Nat} (F : J ⥤ View n) (support : Probe.Supports F)
  (sites : List J) (ne : sites ≠ []) (links : List Nat)
  (qs : Fin m → Probe.Question (atSource F sites.toFinset))

theorem at_receiver (k : J) (r : ∀ i ∈ sites.toFinset, i ⟶ k) :
    (∃ rank w, Probe.response P F support sites ne links qs rank = some ⟨k,r,w⟩) ↔
      P.Inside sites.toFinset links ∧ (∃ word, P.Certified sites.toFinset links k word r) ∧
        ∀ i, atStage X a prior (dynamics n) (after F k r) (qs i).ask := by
  simp only [atStage_iff]
  rw [← Probe.accepted_iff (after F k r) (fun i => support (r _ i.property)) qs]
  constructor
  · rintro ⟨rank,w,hit⟩
    obtain ⟨inside,route,ok⟩ :=
      (Probe.returns_iff P F support sites ne links qs k r w).mp ⟨rank,hit⟩
    exact ⟨inside,route,w,ok⟩
  · rintro ⟨inside,route,w,ok⟩
    obtain ⟨rank,hit⟩ := (Probe.returns_iff P F support sites ne links qs k r w).mpr
      ⟨inside,route,ok⟩
    exact ⟨rank,w,hit⟩

theorem compile_iff (free : P.Free) (certs : P.Supported) (respects : P.Respects F)
    (inside : P.Inside sites.toFinset links) :
    (∀ i, holds (P.diagram free certs F respects) (position P sites.toFinset) (qs i).ask) ↔
      ∃ k word r, P.Certified sites.toFinset links k word r ∧
        ∀ i, atStage X a prior (dynamics n) (after F k r) (qs i).ask := by
  rw [Mixed.represented P free certs F respects inside (fun i => (qs i).ask)]
  simp only [atStage_iff]

end Channels

#print axioms ordered_iff
#print axioms Code.answers
#print axioms Code.tryAll_iff
#print axioms Code.maps
#print axioms Diagrams.search_iff
#print axioms Diagrams.compile_iff
#print axioms Movement.presents
#print axioms Movement.interpretation
#print axioms Movement.local_execution
#print axioms Movement.at_receiver
#print axioms Movement.compile_iff
#print axioms Channels.at_receiver
#print axioms Channels.compile_iff

end Mettapedia.GSLT.Compilation.Correctness.IndCompiler
