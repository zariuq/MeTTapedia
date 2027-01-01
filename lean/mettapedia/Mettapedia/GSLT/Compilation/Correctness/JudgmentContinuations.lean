module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentCalls

/-!
# Judgment calls with a success continuation

An observer may want the answer but no proof tree. A single Transform
firing then replaces a goal by the ordered premises of one rule instance
and the rest of the caller's work. There is no separate return step.

We work at one assignment of the parameters of the judgments. The rule
family supplies the admissible instances, including any binding or
formation conditions. Sites may group several such instances. A run
records the sites in order to distinguish repeated uses of one premise.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentContinuations

open Mettapedia.TypeTheory.JudgmentDerivation
open JudgmentCalls (Layout Head)
open CallFirings (Schema Fires fires_iff)

inductive Job (S : Signature.{0}) (α : Type) where
  | answer (a : α)
  | goal (j : S.Judgment) (next : Job S α)

variable {S : Signature.{0}} {α : Type} (L : Layout S)

def pending : {n : Nat} → (Fin n → S.Judgment) → Job S α → Job S α
  | 0, _, k => k
  | n+1, q, k => .goal (q 0) (pending (n := n) (fun i => q i.succ) k)

/-- All children of one firing refer to the same instance and the same tail. -/
def rules (i : L.Site) : Schema (Job S α) where
  Param := {h : Head S // L.site h.2 = i} × Job S α
  take p := .goal p.1.val.1 p.2
  make p := pending (fun j => S.hypothesis p.1.val.2 (L.port p.1.val.2 j)) p.2

inductive Run : Job S α → List L.Site → Job S α → Prop where
  | nil (x) : Run x [] x
  | cons {x y z i is} : Fires (rules L) x i y → Run y is z → Run x (i :: is) z

/-- Preorder on a derivation uses the declared order of premise positions. -/
def visits {j : S.Judgment} (d : Derivation S j) : List L.Site :=
  interpret (S := S) { Carrier := fun _ => List L.Site
                       conclude := fun {_} r ds =>
                         L.site r :: (List.ofFn fun i => ds (L.port r i)).flatten } d

theorem visits_node {j : S.Judgment} (r : S.Rule j) (ds : ∀ i, Derivation S (S.hypothesis r i)) :
    visits L (.node r ds) = L.site r :: (List.ofFn fun i => visits L (ds (L.port r i))).flatten := rfl

private theorem run_pending {n : Nat} (q : Fin n → S.Judgment)
    (ds : ∀ i, Derivation S (q i)) (k z : Job S α) (tail : List L.Site)
    (each : ∀ i (next : Job S α) (rest : List L.Site), Run L next rest z →
      Run L (.goal (q i) next) (visits L (ds i) ++ rest) z)
    (after : Run L k tail z) :
    Run L (pending q k) ((List.ofFn fun i => visits L (ds i)).flatten ++ tail) z := by
  induction n with
  | zero => simpa [pending] using after
  | succ n ih =>
    rw [pending, List.ofFn_succ, List.flatten_cons, List.append_assoc]
    exact each 0 _ _ (ih (fun i => q i.succ) (fun i => ds i.succ) (fun i => each i.succ))

theorem prepend {j : S.Judgment} (d : Derivation S j) {z : Job S α}
    {k : Job S α} {tail : List L.Site} (after : Run L k tail z) :
    Run L (.goal j k) (visits L d ++ tail) z := by
  induction d generalizing k tail with
  | @node j r ds ih =>
    rw [visits_node, List.cons_append]
    refine .cons (fires_iff.mpr ⟨(⟨⟨j,r⟩,rfl⟩,k),rfl,rfl⟩) ?_
    exact run_pending L _ (fun i => ds (L.port r i)) k z tail
      (fun i _ _ => ih (L.port r i)) after

private def Explains (a : α) : Job S α → List L.Site → Prop
  | .answer b, is => b = a ∧ is = []
  | .goal j k, is => ∃ (d : Derivation S j) (rest : List L.Site), is = visits L d ++ rest ∧ Explains a k rest

private theorem split_pending {n : Nat} (q : Fin n → S.Judgment)
    {k : Job S α} {a : α} {is : List L.Site}
    (h : Explains L a (pending q k) is) :
    ∃ (ds : ∀ i, Derivation S (q i)) (rest : List L.Site),
      is = (List.ofFn fun i => visits L (ds i)).flatten ++ rest ∧ Explains L a k rest := by
  induction n generalizing is with
  | zero => exact ⟨fun i => Fin.elim0 i, is, by simp, h⟩
  | succ n ih =>
    rw [pending, Explains] at h
    obtain ⟨d, _, rfl, next⟩ := h
    obtain ⟨ds, rest, rfl, last⟩ := ih (fun i => q i.succ) next
    exact ⟨Fin.cases d ds, rest, by simp [List.ofFn_succ], last⟩

private theorem explain {x : Job S α} {a : α} {is : List L.Site}
    (h : Run L x is (.answer a)) : Explains L a x is := by
  generalize eq : Job.answer (S := S) a = z at h
  induction h with
  | nil => rw [← eq]; exact ⟨rfl,rfl⟩
  | @cons x y z i is fire _ ih =>
    obtain ⟨⟨⟨⟨j,r⟩,rfl⟩,k⟩,rfl,rfl⟩ := fires_iff.mp fire
    obtain ⟨ds, rest, rfl, last⟩ := split_pending L
      (fun j => S.hypothesis r (L.port r j)) (k := k) (ih eq)
    let children := Equiv.piCongrLeft (fun p => Derivation S (S.hypothesis r p)) (L.port r) ds
    refine ⟨.node r children, rest, ?_, last⟩
    simp [visits_node, children, Equiv.piCongrLeft_apply_apply]

/-- Exactly the visits of a proof precede the caller's remaining visits.
The continuation may itself demand further judgments. -/
theorem goal_iff (j : S.Judgment) (k : Job S α) (is : List L.Site) (a : α) :
    Run L (.goal j k) is (.answer a) ↔
      ∃ (d : Derivation S j) (rest : List L.Site), is = visits L d ++ rest ∧ Run L k rest (.answer a) := by
  have build : ∀ (x : Job S α) (trace : List L.Site), Explains L a x trace → Run L x trace (.answer a) := by
    intro x
    induction x with
    | answer b =>
      intro trace h
      rw [Explains] at h
      obtain ⟨rfl,rfl⟩ := h
      exact .nil _
    | goal q t ih =>
      intro trace h
      rw [Explains] at h
      obtain ⟨d, rest, rfl, last⟩ := h
      exact prepend L d (ih _ last)
  constructor
  · intro run
    obtain ⟨d,rest,eq,last⟩ := explain L run
    exact ⟨d,rest,eq,build k rest last⟩
  · rintro ⟨d,rest,rfl,last⟩
    exact prepend L d last

theorem answers_iff (j : S.Judgment) (a b : α) :
    (∃ is, Run L (.goal j (.answer a)) is (.answer b)) ↔
      (∃ t, JudgmentCalls.returns L j t) ∧ a = b := by
  rw [JudgmentCalls.answers_iff]
  constructor
  · rintro ⟨is,run⟩
    obtain ⟨d,rest,_,last⟩ := (goal_iff L j _ is b).mp run
    exact ⟨⟨d⟩,(explain L last).1⟩
  · rintro ⟨⟨d⟩,rfl⟩
    exact ⟨_,prepend L d (.nil _)⟩

/-- Even equal questions need two derivations, which may use the same
site. One firing cannot discharge both occurrences. -/
theorem repeated_iff (j : S.Judgment) (a : α) (is : List L.Site) :
    Run L (.goal j (.goal j (.answer a))) is (.answer a) ↔
      ∃ d e : Derivation S j, is = visits L d ++ visits L e := by
  constructor
  · intro run
    obtain ⟨d, _, rfl, second⟩ := (goal_iff L _ _ _ _).mp run
    obtain ⟨e, _, rfl, last⟩ := (goal_iff L _ _ _ _).mp second
    exact ⟨d, e, by rw [(explain L last).2, List.append_nil]⟩
  · rintro ⟨d,e,rfl⟩
    exact prepend L d (by simpa using prepend L e (Run.nil (.answer a)))

theorem repeated_needs_two (j : S.Judgment) (a : α) {is : List L.Site}
    (h : Run L (.goal j (.goal j (.answer a))) is (.answer a)) : 2 ≤ is.length := by
  obtain ⟨⟨r,ds⟩,⟨s,es⟩,rfl⟩ := (repeated_iff L j a is).mp h
  rw [List.length_append, visits_node, visits_node, List.length_cons, List.length_cons]
  omega

/-- A step enters one rule. Every child uses its own port of that
same instance and precedes the caller's original continuation. -/
theorem step_iff (j : S.Judgment) (k : Job S α) (is : List L.Site) (a : α) :
    Run L (.goal j k) is (.answer a) ↔
      ∃ (r : S.Rule j) (rest : List L.Site), is = L.site r :: rest ∧
        Run L (pending (fun i => S.hypothesis r (L.port r i)) k) rest (.answer a) := by
  constructor
  · intro run
    cases run with
    | cons fire later =>
      obtain ⟨⟨⟨⟨q,r⟩,rfl⟩,l⟩,input,rfl⟩ := fires_iff.mp fire
      obtain ⟨rfl,rfl⟩ := Job.goal.inj input
      exact ⟨r,_,rfl,later⟩
  · rintro ⟨r,rest,rfl,later⟩
    exact .cons (fires_iff.mpr ⟨⟨⟨⟨j,r⟩,rfl⟩,k⟩,rfl,rfl⟩) later

/-! ## Suspending a search between direct firings -/

theorem steps_append (first rest : List L.Site) (x z : Job S α) :
    Run L x (first ++ rest) z ↔ ∃ y, Run L x first y ∧ Run L y rest z := by
  induction first generalizing x with
  | nil =>
    constructor
    · exact fun path => ⟨_, .nil _, path⟩
    · rintro ⟨_, head, tail⟩
      cases head
      exact tail
  | cons a first ih =>
    constructor
    · intro path
      cases path with
      | cons step after =>
        obtain ⟨y, pre, post⟩ := (ih _).mp after
        exact ⟨y, .cons step pre, post⟩
    · rintro ⟨y, pre, post⟩
      cases pre with
      | cons step before => exact .cons step ((ih _).mpr ⟨y, before, post⟩)

/-- The successful observations at cost at most n, for an observer
counting individual firings. No enumeration order is assumed. -/
def Reached (n : ℕ) (x : Job S α) (a : α) : Prop :=
  ∃ trace, Run L x trace (.answer a) ∧ trace.length ≤ n

/-- A residual keeps its entire job, including the caller's tail.
Finished jobs are already accounted for in Reached. -/
def Residual (n : ℕ) (x : Job S α) (j : S.Judgment) (k : Job S α) : Prop :=
  ∃ trace, Run L x trace (.goal j k) ∧ trace.length = n

/-- Partition the budget without restarting any unfinished branch. -/
theorem resumed (n m : ℕ) (x : Job S α) (a : α) :
    Reached L (n + m) x a ↔ Reached L n x a ∨
      ∃ j k, Residual L n x j k ∧ Reached L m (.goal j k) a := by
  constructor
  · rintro ⟨trace, path, bound⟩
    by_cases short : trace.length ≤ n
    · exact .inl ⟨trace, path, short⟩
    rw [← List.take_append_drop n trace] at path
    obtain ⟨state, pre, post⟩ := (steps_append L _ _ _ _).mp path
    cases state with
    | answer b =>
      have empty := (explain L post).2
      have := congrArg List.length empty
      simp only [List.length_drop, List.length_nil] at this
      omega
    | goal j k =>
      refine .inr ⟨j, k, ⟨_, pre, ?_⟩, ⟨_, post, ?_⟩⟩
      · rw [List.length_take, Nat.min_eq_left (by omega)]
      · rw [List.length_drop]
        omega
  · rintro (⟨trace, path, bound⟩ | ⟨j,k,⟨xs,pre,cost⟩,⟨ys,post,bound⟩⟩)
    · exact ⟨trace, path, by omega⟩
    · exact ⟨_, (steps_append L xs ys x _).mpr ⟨_,pre,post⟩,
        by rw [List.length_append, cost]; omega⟩

/-- No outstanding goal at this cost means that additional credit
cannot reveal another answer. All branches at this cut matter. -/
theorem exhausted (n : ℕ) (x : Job S α) (a : α)
    (closed : ∀ j k, ¬ Residual L n x j k) :
    (∃ sites, Run L x sites (.answer a)) ↔ Reached L n x a := by
  constructor
  · rintro ⟨sites, path⟩
    have later : Reached L (n + sites.length) x a := ⟨_, path, by omega⟩
    rcases (resumed L _ _ _ _).mp later with done | ⟨j,k,more,_⟩
    · exact done
    · exact (closed j k more).elim
  · exact fun ⟨_, path, _⟩ => ⟨_, path⟩

namespace Answers

open Hosting.Premises.CallReturn

variable {Q V T R : Type} (P : Program Q V T R)

/-- An invocation supplies its actual answer to the rest of the same
body. A test remains at its written position. Name-generating branches
belong to a different presentation. -/
inductive Route : Body Q V T → V → List (Premise Q V T) → Prop where
  | yield (v : V) : Route (.yield v) v []
  | check {b v ps} (t : T) : Route b v ps → Route (.check t b) v (.test t :: ps)
  | invoke {b : V → Body Q V T} {v ps} (q : Q) (w : V) :
      Route (b w) v ps → Route (.invoke q b) v (.reply q w :: ps)

def needs (D : Q → V → Prop) : Premise Q V T → Prop
  | .reply q v => D q v
  | .test t => P.holds t
  | .all _ _ => False

theorem route_iff (D : Q → V → Prop) (b : Body Q V T) (v : V) :
    (withoutFresh b).holdsIn P.holds D v ↔
      ∃ ps, Route b v ps ∧ ∀ p ∈ ps, needs P D p := by
  induction b with
  | refuse | fresh =>
    exact ⟨False.elim, fun ⟨_,h,_⟩ => by cases h⟩
  | yield w =>
    constructor
    · rintro rfl
      exact ⟨_,.yield _,by simp⟩
    · rintro ⟨_,h,_⟩
      cases h
      rfl
  | check t b ih =>
    constructor
    · rintro ⟨ht,h⟩
      obtain ⟨ps,path,rest⟩ := ih.mp h
      exact ⟨_,.check t path, List.forall_mem_cons.mpr ⟨ht,rest⟩⟩
    · rintro ⟨_,path,ready⟩
      cases path with
      | check _ tail =>
        obtain ⟨h,hs⟩ := List.forall_mem_cons.mp ready
        exact ⟨h,ih.mpr ⟨_,tail,hs⟩⟩
  | invoke q b ih =>
    constructor
    · rintro ⟨w,ok,h⟩
      obtain ⟨ps,path,rest⟩ := (ih w).mp h
      exact ⟨_,.invoke q w path, List.forall_mem_cons.mpr ⟨ok,rest⟩⟩
    · rintro ⟨_,path,ready⟩
      cases path with
      | invoke _ w tail =>
        obtain ⟨h,hs⟩ := List.forall_mem_cons.mp ready
        exact ⟨w,h,(ih w).mpr ⟨_,tail,hs⟩⟩

inductive Rule : Premise Q V T → Type where
  | enter {q v} (r : R) (b : Body Q V T) (ps : List (Premise Q V T))
      (entry : P.entry q r b) (path : Route b v ps) : Rule (.reply q v)
  | test (t : T) (holds : P.holds t) : Rule (.test t)

def children {j} : Rule P j → List (Premise Q V T)
  | .enter _ _ ps _ _ => ps
  | .test _ _ => []

abbrev signature : Signature where
  Judgment := Premise Q V T
  Rule := Rule P
  Premise r := Fin (children P r).length
  hypothesis r := (children P r).get

abbrev layout : Layout (signature P) where
  Site := Option R
  site r := match r with
    | .enter i _ _ _ _ => some i
    | .test _ _ => none
  count r := (children P r).length
  port _ := Equiv.refl _

private theorem sound (closed : P.opensNames = false) {j}
    (h : Derivation (signature P) j) : needs P P.leastModel j := by
  induction h with
  | node r ds ih =>
    cases r with
    | test t ok => exact ok
    | enter i b ps entry path =>
      apply P.consequence_leastModel.le
      refine ⟨i,b,entry,?_⟩
      simp only [Program.scopedBody, closed, Bool.false_eq_true, ite_false]
      apply (route_iff P _ _ _).mpr
      exact ⟨ps,path,fun p hp => by obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hp; exact ih k⟩

private theorem build {D : Q → V → Prop} {q v r b}
    (entry : P.entry q r b) (enabled : (withoutFresh b).holdsIn P.holds D v)
    (sub : ∀ q v, D q v → Nonempty (Derivation (signature P) (.reply q v))) :
    ∃ (rule : Rule P (.reply q v)), (layout P).site rule = some r ∧
      ∀ i : Fin (children P rule).length, Nonempty (Derivation (signature P) ((children P rule).get i)) := by
  obtain ⟨ps,path,all⟩ := (route_iff P D b v).mp enabled
  refine ⟨.enter r b ps entry path,rfl,?_⟩
  intro i
  have item : needs P D (ps.get i) := all _ (List.get_mem ps i)
  change Nonempty (Derivation (signature P) (ps.get i))
  generalize ps.get i = j at *
  cases j with
  | reply a w => exact sub a w item
  | test t => exact ⟨.node (.test t item) fun k => Fin.elim0 k⟩
  | all => exact False.elim item

private theorem complete (closed : P.opensNames = false) :
    ∀ q v, P.leastModel q v → Nonempty (Derivation (signature P) (.reply q v)) := by
  apply P.leastModel_le (answers := fun q v => Nonempty (Derivation (signature P) (.reply q v)))
  rintro q v ⟨r,b,entry,enabled⟩
  simp only [Program.scopedBody,closed, Bool.false_eq_true, ite_false] at enabled
  obtain ⟨rule,_,ds⟩ := build P entry enabled (fun _ _ d => d)
  exact ⟨.node rule fun i => Classical.choice (ds i)⟩

/-- Direct firings return exactly the answers of the call program. The
answer may be a proof field and the caller retains its own payload. -/
theorem run_iff (closed : P.opensNames = false) (q : Q) (v : V) (x y : α) :
    (∃ is, Run (layout P) (.goal (.reply q v) (.answer x)) is (.answer y)) ↔
      (∃ tr, Evaluation P (.call q) v tr) ∧ x = y := by
  rw [answers_iff, JudgmentCalls.answers_iff]
  apply and_congr _ Iff.rfl
  exact Iff.trans ⟨fun ⟨d⟩ => sound P closed d, complete P closed q v⟩
    (P.leastModel_iff_derivable q v)

/-- The first site fixes one instance for the whole ordered body.
A call cannot combine the left premises of one entry with the right
premises of a different entry under the same label. -/
theorem first_iff (closed : P.opensNames = false) (q : Q) (v : V) (r : R) (a : α) :
    (∃ rest, Run (layout P) (.goal (.reply q v) (.answer a)) (some r :: rest) (.answer a)) ↔
      ∃ b, P.entry q r b ∧ (withoutFresh b).holdsIn P.holds P.leastModel v := by
  constructor
  · rintro ⟨rest,run⟩
    obtain ⟨⟨rule,ds⟩,tail,eq,_⟩ := (goal_iff (layout P) _ _ _ _).mp run
    cases rule with
    | enter i b ps entry path =>
      rw [visits_node, List.cons_append, List.cons.injEq] at eq
      have same : some r = some i := eq.1
      cases Option.some.inj same
      refine ⟨b,entry,(route_iff P _ _ _).mpr ⟨ps,path,?_⟩⟩
      intro p hp
      obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hp
      exact sound P closed (ds k)
  · rintro ⟨b,entry,enabled⟩
    obtain ⟨rule,site,ds⟩ := build P entry enabled (complete P closed)
    let d : Derivation (signature P) (.reply q v) := .node rule fun k => Classical.choice (ds k)
    have run := prepend (layout P) d (Run.nil (.answer a))
    unfold d at run
    rw [visits_node, site, List.append_nil] at run
    exact ⟨_,run⟩

/-- A direct call enters one body. The next job contains precisely
the selected route's requests and tests, in order, followed by the
original continuation. -/
theorem front_iff (q : Q) (v : V) (k : Job (signature P) α)
    (sites : List (Option R)) (a : α) :
    Run (layout P) (.goal (.reply q v) k) sites (.answer a) ↔
      ∃ (r : R) (b : Body Q V T) (ps : List (Premise Q V T)) (rest : List (Option R)),
        P.entry q r b ∧ Route b v ps ∧ sites = some r :: rest ∧
        Run (layout P) (pending ps.get k) rest (.answer a) := by
  refine (step_iff (layout P) (.reply q v) k sites a).trans ?_
  constructor
  · rintro ⟨rule,rest,rfl,later⟩
    cases rule with
    | enter label body ps entry path => exact ⟨label,body,ps,_,entry,path,rfl,later⟩
  · rintro ⟨r,b,ps,rest,entry,path,rfl,later⟩
    exact ⟨.enter r b ps entry path,rest,rfl,later⟩
theorem done_iff (x y : α) (sites : List (Option R)) :
    Run (layout P) (.answer x) sites (.answer y) ↔ x = y ∧ sites = [] := by
  constructor
  · intro run
    exact explain (layout P) run
  · rintro ⟨rfl,rfl⟩
    exact .nil _

#print axioms front_iff
#print axioms first_iff
#print axioms run_iff

end Answers

#print axioms repeated_needs_two
#print axioms goal_iff
#print axioms answers_iff

end Mettapedia.GSLT.Compilation.Correctness.JudgmentContinuations
