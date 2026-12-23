module

public import Mettapedia.Computability.PrefixEnumeration
public import Mettapedia.GSLT.Core.BranchingTemporal
public import Mettapedia.GSLT.Compilation.Correctness.RuleExecution
meta import Mettapedia.Computability.PrefixEnumeration
meta import Mettapedia.GSLT.Core.BranchingTemporal
meta import Mettapedia.GSLT.Compilation.Correctness.RuleExecution

/-!
# Fair search through the runs of a rule program

A rule reads a request together with values for its variables. It fails
or names its premises in order. A program has one rule at each of its
sites, and it is finite if it has finitely many sites. Installing it
gives one entry per site. The machine that calls the entries is the
same for all programs.

The machine leaves two choices open: the rule, and the values of its
variables. `Program.search P x n` explores them breadth first for `n`
steps. A step either makes one local move of a run or tries one offer
for a waiting request, which stays in the queue for the next offer.

* Every enabled firing is selected after finitely many steps. Hence a
  request is derivable exactly when some number of steps answers it.
* More steps keep every answer already found.
* There is no bound on the number of steps in terms of the request, and
  an empty result after `n` steps does not show absence.

The values of the variables are listed. The answers do not depend on
the listing, only on its completeness, so any other complete way to
find the values can replace it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.RuleSearch

open Mettapedia.Computability (Rules)
open Mettapedia.Computability.PrefixEnumeration (Enumeration)
open Mettapedia.GSLT.Core.BranchingTemporal
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings
open Hosting.Premises
open CallFirings (Entry Configuration)
open _root_.Relation (ReflTransGen)

section Machine

variable {P Q Y S V : Type}

/-- The stored instances that answer a request, one after the other. -/
structure Supply (book : LiveCalls.Book P Q Y) where
  offer : Q → Nat → Option P
  fits : ∀ {q n p}, offer q n = some p → (book p).1 = q
  covers : ∀ p, ∃ n, offer (book p).1 n = some p

variable (look : LiveCalls.View Q Y S) {book : LiveCalls.Book P Q Y}
  (supply : Supply book) (final : S → Option V)

/-- A waiting request returns with the next offer. An accepted offer
opens a branch of its own, so no choice replaces another one. -/
def branches : BranchingSystem (S × Nat) V where
  emit s := final s.1
  successors s :=
    match look s.1 with
    | none => []
    | some (.inr t) => [(t,0)]
    | some (.inl (q,k)) =>
      (s.1,s.2+1) :: ((supply.offer q s.2).map fun p => (k (book p).2,0)).toList

/-- The answers found in the first `n` steps, in the order of discovery. -/
def answers (n : Nat) (s : S) : List V :=
  (run (branches look supply final) .breadthFirst n (initial [(s,0)])).events.map Emission.value

variable {look supply final}

private theorem runs_of_generated {s : S} {x : S × Nat}
    (h : Generated (branches look supply final) [(s,0)] x) :
    ReflTransGen (LiveCalls.Jump look (some book)) s x.1 := by
  induction h with
  | root mem => obtain rfl := List.mem_singleton.mp mem; exact .refl
  | @successor x y _ mem ih =>
    simp only [branches] at mem
    split at mem
    · cases mem
    · rename_i t seen
      obtain rfl := List.mem_singleton.mp mem
      exact ih.tail (.inl seen)
    · rename_i q k seen
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ih
      · obtain ⟨p,offered,rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp mem)
        exact ih.tail (.inr ⟨book,p,k,rfl,by rw [supply.fits offered]; exact seen,rfl⟩)

private theorem generated_of_runs {s t : S}
    (h : ReflTransGen (LiveCalls.Jump look (some book)) s t) :
    Generated (branches look supply final) [(s,0)] (t,0) := by
  induction h with
  | refl => exact .root List.mem_cons_self
  | @tail b c _ jump ih =>
    rcases jump with seen | ⟨_,p,k,same,seen,rfl⟩
    · exact .successor ih (by simp [branches,seen])
    · cases same
      obtain ⟨n,offered⟩ := supply.covers p
      have waiting : ∀ m, Generated (branches look supply final) [(s,0)] (b,m) := by
        intro m
        induction m with
        | zero => exact ih
        | succ m before => exact .successor before (by simp [branches,seen])
      exact .successor (waiting n) (by simp [branches,seen,offered])

/-- The search finds exactly the values at the ends of the runs. -/
theorem answers_iff (s : S) (v : V) :
    (∃ n, v ∈ answers look supply final n s) ↔
      ∃ t, ReflTransGen (LiveCalls.Jump look (some book)) s t ∧ final t = some v := by
  classical
  constructor
  · rintro ⟨n,mem⟩
    obtain ⟨event,seen,rfl⟩ := List.mem_map.mp mem
    obtain ⟨reached,value⟩ := (sound_run (branches look supply final) .breadthFirst
      (initial_sound (branches look supply final) [(s,0)]) n).2 event seen
    exact ⟨_,runs_of_generated reached,value⟩
  · rintro ⟨t,path,value⟩
    obtain ⟨n,seen⟩ := fair_emits_reachable (branches look supply final) .breadthFirst [(s,0)]
      (breadthFirst_fair _ _) (generated_of_runs path) (answer := v) value
    exact ⟨n,List.mem_map.mpr ⟨_,seen,rfl⟩⟩

variable (look supply final) in
theorem answers_grow (n k : Nat) (s : S) :
    answers look supply final n s <+: answers look supply final (n+k) s := by
  unfold answers
  rw [run_add]
  exact (events_prefix_run ..).map _

end Machine

/-- For each request and each choice of values the rule fails or names
its premises. The values of the variables are listed, possibly with
gaps and repetitions. -/
structure Rule (C : Type) where
  Vars : Type
  values : Nat → Option Vars
  complete : ∀ a, ∃ n, values n = some a
  read : Rules C Vars

/-- The part of a reader that uses the labels of one kind. -/
def Rule.part {C L V : Type} (read : Rules C L) (values : Enumeration V) (label : V → L) :
    Rule C where
  Vars := V
  values := values.atRank
  complete := values.reaches
  read x a := read x (label a)

theorem Rule.part_reads {C L V : Type} {read : Rules C L} {values : Enumeration V} {label : V → L}
    {x : C} {a : V} {ps : List C} (reads : (Rule.part read values label).read x a = some ps) :
    ∃ l, read x l = some ps := ⟨_,reads⟩

/-- A rule whose variables depend on the request. Its values are the
positions in the listing for the request. -/
def Rule.dependent {C : Type} {V : C → Type} (values : ∀ x, Nat → Option (V x))
    (read : ∀ x, V x → Option (List C)) : Rule C where
  Vars := Nat
  values := some
  complete n := ⟨n,rfl⟩
  read x n := (values x n).bind (read x)

theorem Rule.dependent_iff {C : Type} {V : C → Type} {values : ∀ x, Nat → Option (V x)}
    {read : ∀ x, V x → Option (List C)} {x : C} {ps : List C}
    (complete : ∀ v : V x, ∃ n, values x n = some v) :
    (∃ n, (Rule.dependent values read).read x n = some ps) ↔ ∃ v, read x v = some ps := by
  constructor
  · rintro ⟨n,reads⟩
    obtain ⟨v,_,reads⟩ := Option.bind_eq_some_iff.mp reads
    exact ⟨v,reads⟩
  · rintro ⟨v,reads⟩
    obtain ⟨n,here⟩ := complete v
    exact ⟨n,Option.bind_eq_some_iff.mpr ⟨v,here,reads⟩⟩

/-- One application of a rule. The premises are determined by the
request and the values. -/
structure Rule.Use {C : Type} (r : Rule C) where
  request : C
  values : r.Vars
  premises : List C
  reads : r.read request values = some premises

def Rule.use {C : Type} (r : Rule C) (x : C) (a : r.Vars) : Option r.Use :=
  match h : r.read x a with
  | none => none
  | some ps => some ⟨x,a,ps,h⟩

theorem Rule.use_request {C : Type} {r : Rule C} {x : C} {a : r.Vars} {u : r.Use}
    (h : r.use x a = some u) : u.request = x := by
  unfold Rule.use at h
  split at h
  · contradiction
  · cases h; rfl

theorem Rule.use_self {C : Type} {r : Rule C} (u : r.Use) : r.use u.request u.values = some u := by
  obtain ⟨x,a,ps,reads⟩ := u
  unfold Rule.use
  split
  · rename_i h; rw [reads] at h; contradiction
  · rename_i h; cases reads.symm.trans h; rfl

/-- A judgment holds when a rule derives it from premises that hold. -/
theorem holds_step (T : InferenceTheory.{0}) (x : T.Judgment) :
    T.Holds x ↔ ∃ ps, T.rule x ps ∧ ∀ y ∈ ps, T.Holds y := by
  constructor
  · intro proof
    cases proof with
    | hyp none => exact none.elim
    | infer rule children => exact ⟨_,rule,children⟩
  · exact fun ⟨_,rule,children⟩ => .infer rule children

structure Program (C : Type) where
  Site : Type
  sites : Nat → Option Site
  covers : ∀ i, ∃ n, sites n = some i
  rule : Site → Rule C

namespace Program

variable {C : Type}

/-- A finite program, given by the list of its rules. -/
def ofList (rules : List (Rule C)) : Program C where
  Site := Fin rules.length
  sites n := if h : n < rules.length then some ⟨n,h⟩ else none
  covers i := ⟨i.val,by simp⟩
  rule := rules.get

instance (rules : List (Rule C)) : Finite (ofList rules).Site :=
  inferInstanceAs (Finite (Fin rules.length))

variable (P : Program C)

/-- The inference relation of the program. -/
def system : InferenceTheory.{0} where
  Judgment := C
  rule x ps := ∃ (i : P.Site) (a : (P.rule i).Vars), (P.rule i).read x a = some ps

theorem ofList_rule (rules : List (Rule C)) (x : C) (ps : List C) :
    (ofList rules).system.rule x ps ↔ ∃ r ∈ rules, ∃ a, r.read x a = some ps := by
  constructor
  · rintro ⟨i,a,reads⟩
    exact ⟨_,List.get_mem rules i,a,reads⟩
  · rintro ⟨r,mem,a,reads⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
    exact ⟨i,a,reads⟩

/-- Try the site and the values that a number selects. -/
def attempt (x : C) (n : Nat) : Option (List C) :=
  (P.sites n.unpair.1).bind fun i =>
    ((P.rule i).values n.unpair.2).bind ((P.rule i).read x)

/-- The attempts give exactly the instances of the rules. A rule of
another program can therefore contain a whole program. -/
theorem attempt_iff (x : C) (ps : List C) :
    (∃ n, P.attempt x n = some ps) ↔ P.system.rule x ps := by
  constructor
  · rintro ⟨n,reads⟩
    obtain ⟨i,_,reads⟩ := Option.bind_eq_some_iff.mp reads
    obtain ⟨a,_,reads⟩ := Option.bind_eq_some_iff.mp reads
    exact ⟨i,a,reads⟩
  · rintro ⟨i,a,reads⟩
    obtain ⟨m,site⟩ := P.covers i
    obtain ⟨k,values⟩ := (P.rule i).complete a
    exact ⟨Nat.pair m k,by simp [attempt,site,values,reads]⟩

/-- The installed form of a rule calls its premises in order. The name
of an entry in the history of a run is its site. -/
def entry (i : P.Site) : Entry C Unit P.Site where
  Param := (P.rule i).Use
  request u := u.request
  name _ := i
  body u := CallReturn.require (.yield ()) (u.premises.map fun y => .reply y ())

/-- Try every site with every choice of values. -/
def supply : Supply (CallFirings.Live.library P.entry) where
  offer x n :=
    (P.sites n.unpair.1).bind fun i => ((P.rule i).values n.unpair.2).bind fun a =>
      ((P.rule i).use x a).map (Sigma.mk i)
  fits := by
    intro x n p offered
    obtain ⟨i,_,offered⟩ := Option.bind_eq_some_iff.mp offered
    obtain ⟨a,_,offered⟩ := Option.bind_eq_some_iff.mp offered
    obtain ⟨u,accepted,rfl⟩ := Option.map_eq_some_iff.mp offered
    exact Rule.use_request accepted
  covers := by
    rintro ⟨i,u⟩
    obtain ⟨m,site⟩ := P.covers i
    obtain ⟨k,values⟩ := (P.rule i).complete u.values
    refine ⟨Nat.pair m k,?_⟩
    simp only [Nat.unpair_pair,site,values,Option.bind_some]
    exact Option.map_eq_some_iff.mpr ⟨u,Rule.use_self u,rfl⟩

abbrev History := CallFirings.Log C Unit P.Site

/-- A run ends when the first call has returned. Its answer is the
history, with the rule used at each call. -/
def returned : Configuration C Unit P.Site → Option P.History
  | (⟨.returned _,[]⟩,h) => some h
  | _ => none

def start (x : C) : Configuration C Unit P.Site := (⟨.call x,[]⟩,[])

/-- The histories of the complete runs found in the first `n` steps. -/
def found (x : C) (n : Nat) : List P.History :=
  answers CallFirings.Live.inspect P.supply P.returned n (P.start x)

def search (x : C) (n : Nat) : Bool := !(P.found x n).isEmpty

theorem returned_iff (s : Configuration C Unit P.Site) (h : P.History) :
    P.returned s = some h ↔ s = (⟨.returned (),[]⟩,h) := by
  constructor
  · intro seen
    unfold returned at seen
    split at seen
    · cases seen; rfl
    · contradiction
  · rintro rfl
    rfl

/-- The histories found are those of the terminating runs of the
installed program. -/
theorem found_iff (x : C) (h : P.History) :
    (∃ n, h ∈ P.found x n) ↔
      ReflTransGen (Entry.Advances P.entry) (P.start x) (⟨.returned (),[]⟩,h) := by
  have same : LiveCalls.Jump CallFirings.Live.inspect (some (CallFirings.Live.library P.entry)) =
      Entry.Advances P.entry :=
    funext fun _ => funext fun _ => propext (CallFirings.Live.jump_iff P.entry _ _)
  rw [← same]
  refine (answers_iff _ _).trans ?_
  simp only [returned_iff,exists_eq_right]

theorem search_found (x : C) (n : Nat) : P.search x n ↔ ∃ h, h ∈ P.found x n := by
  simp [search,List.eq_nil_iff_forall_not_mem]

theorem more {x : C} {n : Nat} (k : Nat) (h : P.search x n) : P.search x (n+k) := by
  rw [search_found] at h ⊢
  obtain ⟨h,seen⟩ := h
  exact ⟨h,(answers_grow CallFirings.Live.inspect P.supply P.returned n k (P.start x)).subset seen⟩

private theorem called (R : CallReturn.Answers C Unit) (ps : List C) :
    (CallReturn.withoutFresh (CallReturn.require (.yield ())
      (ps.map fun y => .reply y ()))).holdsIn (@Empty.elim Prop) R () ↔ ∀ y ∈ ps, R y () := by
  induction ps with
  | nil => simp [CallReturn.require,CallReturn.withoutFresh,CallReturn.Body.holdsIn]
  | cons y ps ih =>
    rw [List.forall_mem_cons,← ih]
    exact ⟨fun ⟨_,known,rest⟩ => ⟨known,rest⟩,fun ⟨known,rest⟩ => ⟨(),known,rest⟩⟩

private theorem used (R : CallReturn.Answers C Unit) (x : C) :
    (Entry.calls P.entry).consequence R x () ↔
      ∃ ps, P.system.rule x ps ∧ ∀ y ∈ ps, R y () := by
  constructor
  · rintro ⟨_,_,⟨i,u,rfl,rfl,rfl⟩,holds⟩
    exact ⟨u.premises,⟨i,u.values,u.reads⟩,(called R u.premises).mp holds⟩
  · rintro ⟨ps,⟨i,a,reads⟩,all⟩
    exact ⟨_,_,⟨i,⟨x,a,ps,reads⟩,rfl,rfl,rfl⟩,(called R ps).mpr all⟩

/-- A request holds when a rule reads it and all its premises hold. -/
theorem holds_iff (x : C) :
    P.system.Holds x ↔ ∃ ps : List C, P.system.rule x ps ∧ ∀ y ∈ ps, P.system.Holds y :=
  holds_step P.system x

/-- The least model of the installed calls consists of the derivable requests. -/
theorem derivable_iff (x : C) :
    (Entry.calls P.entry).derivable x () ↔ P.system.Holds x := by
  rw [← CallReturn.Program.leastModel_iff_derivable]
  constructor
  · intro known
    refine CallReturn.Program.leastModel_le (Entry.calls P.entry)
      (answers := fun y _ => P.system.Holds y) ?_ x () known
    rintro y ⟨⟩ step
    obtain ⟨ps,rule,all⟩ := (P.used _ y).mp step
    exact .infer rule all
  · suffices ∀ y : P.system.Judgment, P.system.Derives (fun _ => False) y →
        (Entry.calls P.entry).leastModel y () from this x
    intro y proof
    induction proof with
    | hyp none => exact none.elim
    | @infer y ps rule _ ih =>
      have fixed := congrFun (congrFun
        (Entry.calls P.entry).consequence_leastModel y) ()
      exact fixed.mp ((P.used _ y).mpr ⟨ps,rule,ih⟩)

/-- A request is derivable from the rules exactly when some number of
steps of the breadth-first run answers it. -/
theorem search_iff (x : C) : (∃ n, P.search x n) ↔ P.system.Holds x := by
  rw [← derivable_iff,← Entry.returns_iff]
  simp only [search_found]
  rw [exists_comm]
  exact exists_congr fun h => P.found_iff x h

/-- The same answers are returned by the stored program of the
higher-order Transform machine, in any frame. -/
theorem executes {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Interface.Frames Tm Hom) (a : Obj) (prior : G) (x : C) :
    (∃ n, P.search x n) ↔ CallFirings.Live.Answers P.entry X a prior x () := by
  rw [search_iff,CallFirings.Live.derivable_iff,derivable_iff]

/-- A program whose instances are the rules of a theory answers what is
derivable in the theory. The arrangement of the sites and the listing of
the values do not matter. -/
theorem search_theory {rule : C → List C → Prop}
    (same : ∀ (x : C) (ps : List C), P.system.rule x ps ↔ rule x ps) (x : C) :
    (∃ n, P.search x n) ↔ (InferenceTheory.mk C rule).Holds x := by
  obtain rfl : P.system.rule = rule := funext fun x => funext fun ps => propext (same x ps)
  exact P.search_iff x

theorem search_congr (Q : Program C)
    (same : ∀ (x : C) (ps : List C), P.system.rule x ps ↔ Q.system.rule x ps) (x : C) :
    (∃ n, P.search x n) ↔ ∃ n, Q.search x n :=
  (P.search_theory same x).trans (Q.search_iff x).symm

end Program

namespace Examples

/-- A question whose first rule asks the same question again, a second
way to answer it, and a question that no rule answers. -/
inductive Question where
  | again
  | known
  | open
  deriving DecidableEq

def rule (x : Question) (premises : List Question) : Rule Question where
  Vars := Unit
  values | 0 => some () | _ => none
  complete _ := ⟨0,rfl⟩
  read y _ := if y = x then some premises else none

def circular : Program Question := .ofList [rule .again [.again]]
def answered : Program Question := .ofList [rule .again [.again],rule .again [.known],rule .known []]

/-- The circular rule comes first and never returns. The second rule is
still reached, at a step that can be computed. -/
example : answered.search .again 106 := by decide +kernel
#guard !answered.search .again 105
#guard answered.search .known 11

/-- A circular rule on its own answers nothing, for any number of steps. -/
theorem circular_silent (x : Question) (n : Nat) : ¬ circular.search x n := by
  intro found
  have proof := (circular.search_iff x).mp ⟨n,found⟩
  suffices ∀ y : circular.system.Judgment, ¬ circular.system.Derives (fun _ => False) y from
    this x proof
  intro y proof
  induction proof with
  | hyp none => exact none
  | @infer y ps step _ ih =>
    obtain ⟨r,mem,_,reads⟩ := (Program.ofList_rule _ y ps).mp step
    obtain rfl := List.mem_singleton.mp mem
    simp only [rule] at reads
    split at reads
    · cases reads
      exact ih _ List.mem_cons_self
    · contradiction

/-- An answer exists for the question that the second rule reduces to a
fact, and more steps keep it. -/
theorem again_known (k : Nat) : answered.search .again (106+k) :=
  answered.more k (by decide +kernel)

end Examples

#print axioms answers_iff
#print axioms Program.search_iff
#print axioms Program.executes

end Mettapedia.GSLT.Compilation.Correctness.RuleSearch
