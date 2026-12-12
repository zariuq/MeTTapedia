module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.GroundAtomEffects
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.IndexedOccurrences

/-! # Finite transactional control over Transform occurrences

A plan selects reads and takes, tests absence, makes an occurrence, and
backtracks over alternatives. A row label may include its space. Supplying
the selected label to the continuation carries bindings into later goals.
A scheduler gives the occurrence order. The publication operation selects
the first *complete* answer in that order. Failed alternatives leave the
shared input intact. Occurrence receipts describe the successful path inside
the private working state. These semantics concern finite, uninterrupted
searches with an exhaustive candidate cursor.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Logic.TierZero.TransactionalControl
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.IndexedOccurrences (Occurrence label)
universe u v
variable {J : Type u} [DecidableEq J] {A : Type v}

abbrev Store (J : Type u) := Finset (Occurrence J)
abbrev Order (J : Type u) := Store J → List (Occurrence J)
def Covers (order : Order J) := ∀ s o, o ∈ order s ↔ o ∈ s

inductive Action (J : Type u) where
  | read (matchesRow : J → Bool)
  | take (matchesRow : J → Bool)
  | make (value : J)
  | absent (matchesRow : J → Bool)

def vacant (s : Store J) (j : J) : Occurrence J := ((s.image Prod.fst).sup id + 1,j)

omit [DecidableEq J] in
theorem vacant_fresh (s : Store J) (j : J) : vacant s j ∉ s := by
  intro m
  have bounded := Finset.le_sup (f := id) (Finset.mem_image_of_mem Prod.fst m)
  change (s.image Prod.fst).sup id + 1 ≤ (s.image Prod.fst).sup id at bounded
  omega

def absence (p : J → Bool) : Commit (Occurrence J) J := ⟨∅,∅,∅,[⟨p,∅⟩]⟩

/-- Each primitive uses an enabled occurrence commit. Reads and takes carry
their actual selected occurrence. Fresh output indices use a fixed allocator
within the private state; projected answers compare labels. -/
inductive Fires (s : Store J) : Action J → Option J → Store J → Prop
  | read {p o} : p (label o) = true → Enabled label s (Commit.keepOne o) →
      Fires s (.read p) (some (label o)) (fire s (Commit.keepOne (R := J) o))
  | take {p o} : p (label o) = true → Enabled label s (Commit.takeOne o) →
      Fires s (.take p) (some (label o)) (fire s (Commit.takeOne (R := J) o))
  | make {j} : Enabled label s (Commit.makeOne (vacant s j)) →
      Fires s (.make j) none (fire s (Commit.makeOne (R := J) (vacant s j)))
  | absent {p} : Enabled label s (absence p) → Fires s (.absent p) none (fire s (absence p))

def candidates (order : Order J) (s : Store J) : Action J → List (Option J × Store J)
  | .read p => ((order s).filter fun o => p (label o)).map fun o => (some (label o),s)
  | .take p => ((order s).filter fun o => p (label o)).map fun o => (some (label o),s.erase o)
  | .make j => [(none,insert (vacant s j) s)]
  | .absent p => if (order s).any (fun o => p (label o)) then [] else [(none,s)]

omit [DecidableEq J] in
private theorem read_ok (s : Store J) (o : Occurrence J) :
    Enabled label s (Commit.keepOne o) ↔ o ∈ s := by
  constructor
  · intro h; exact h.kept_subset (by simp)
  · intro m; constructor <;> simp [m]
omit [DecidableEq J] in
private theorem take_ok (s : Store J) (o : Occurrence J) :
    Enabled label s (Commit.takeOne o) ↔ o ∈ s := by
  constructor
  · intro h; exact h.taken_subset (by simp)
  · intro m; constructor <;> simp [m]
omit [DecidableEq J] in
private theorem make_ok (s : Store J) (j : J) : Enabled label s (Commit.makeOne (vacant s j)) := by
  constructor <;> simp [vacant_fresh]
omit [DecidableEq J] in
private theorem absence_ok (order : Order J) (covers : Covers order) (s : Store J) (p : J → Bool) :
    Enabled label s (absence p) ↔ (order s).any (fun o => p (label o)) = false := by
  have noHit : PredicateQuery.Holds label s (⟨p,∅⟩ : PredicateQuery (Occurrence J) J) ↔
      (order s).any (fun o => p (label o)) = false := by
    rw [List.any_eq_false]
    simp only [PredicateQuery.Holds,regionOf,Finset.filter_eq_empty_iff,Bool.not_eq_true]
    exact ⟨fun h o m => h ((covers _ _).mp m),fun h _ m => h _ ((covers _ _).mpr m)⟩
  constructor
  · exact fun h => noHit.mp (h.queries_hold _ List.mem_cons_self)
  · intro h
    refine ⟨by simp [absence],by simp [absence],by simp [absence],by simp [absence],?_⟩
    intro q m; obtain rfl := List.mem_singleton.mp m; exact noHit.mpr h

theorem candidates_iff (order : Order J) (covers : Covers order) (s : Store J)
    (op : Action J) (v : Option J) (t : Store J) :
    (v,t) ∈ candidates order s op ↔ Fires s op v t := by
  constructor
  · intro h
    cases op with
    | read p =>
      obtain ⟨o,good,eq⟩ := List.mem_map.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      obtain ⟨m,hit⟩ := List.mem_filter.mp good
      simpa [fire] using Fires.read hit ((read_ok _ _).mpr ((covers _ _).mp m))
    | take p =>
      obtain ⟨o,good,eq⟩ := List.mem_map.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      obtain ⟨m,hit⟩ := List.mem_filter.mp good
      simpa [fire,Finset.sdiff_singleton_eq_erase] using Fires.take hit ((take_ok _ _).mpr ((covers _ _).mp m))
    | make j =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
      simpa [fire] using Fires.make (make_ok s j)
    | absent p =>
      cases seen : (order s).any (fun o => p (label o)) with
      | true => simp [candidates,seen] at h
      | false =>
        simp [candidates,seen] at h
        obtain ⟨rfl,rfl⟩ := h
        simpa [fire,absence] using Fires.absent ((absence_ok order covers _ p).mpr seen)
  · intro h
    cases h with
    | @read p o hit ok =>
      apply List.mem_map.mpr
      exact ⟨o,List.mem_filter.mpr ⟨(covers _ _).mpr ((read_ok _ _).mp ok),hit⟩,by simp [fire]⟩
    | @take p o hit ok =>
      apply List.mem_map.mpr
      exact ⟨o,List.mem_filter.mpr ⟨(covers _ _).mpr ((take_ok _ _).mp ok),hit⟩,
        by simp [fire,Finset.sdiff_singleton_eq_erase]⟩
    | make => simp [candidates,fire]
    | absent ok => simp [candidates,(absence_ok order covers _ _).mp ok,absence,fire]

inductive Plan (J : Type u) (A : Type v) where
  | yield (answer : A)
  | fail
  | choose (left right : Plan J A)
  | act (op : Action J) (next : Option J → Plan J A)

/-- A successful branch as an independent, finite derivation of actual enabled commits. -/
inductive Succeeds : Plan J A → Store J → A → Store J → Prop
  | yield {a s} : Succeeds (.yield a) s a s
  | left {l r s a t} : Succeeds l s a t → Succeeds (.choose l r) s a t
  | right {l r s a t} : Succeeds r s a t → Succeeds (.choose l r) s a t
  | act {op k s v t a out} : Fires s op v t → Succeeds (k v) t a out → Succeeds (.act op k) s a out

def all (order : Order J) : Plan J A → Store J → List (A × Store J)
  | .yield a,s => [(a,s)]
  | .fail,_ => []
  | .choose l r,s => all order l s ++ all order r s
  | .act op k,s => (candidates order s op).flatMap fun (v,t) => all order (k v) t

def first (order : Order J) : Plan J A → Store J → Option (A × Store J)
  | .yield a,s => some (a,s)
  | .fail,_ => none
  | .choose l r,s => (first order l s).orElse fun _ => first order r s
  | .act op k,s => (candidates order s op).findSome? fun (v,t) => first order (k v) t

theorem all_iff (order : Order J) (covers : Covers order) (p : Plan J A) (s t : Store J) (a : A) :
    (a,t) ∈ all order p s ↔ Succeeds p s a t := by
  induction p generalizing s t a with
  | yield val => constructor
                 · intro h; obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h); exact .yield
                 · intro h; cases h; exact List.mem_singleton_self _
  | fail => constructor <;> intro h <;> cases h
  | choose l r il ir =>
    rw [all,List.mem_append,il,ir]
    exact ⟨fun h => h.elim Succeeds.left Succeeds.right,fun h => by cases h <;> simp_all⟩
  | act op k ih =>
    rw [all,List.mem_flatMap]
    constructor
    · rintro ⟨⟨v,mid⟩,enabled,rest⟩
      exact .act ((candidates_iff order covers _ _ _ _).mp enabled) ((ih _ _ _ _).mp rest)
    · intro h; cases h with
      | act f next => exact ⟨_,(candidates_iff order covers _ _ _ _).mpr f,(ih _ _ _ _).mpr next⟩

private theorem first_row {α β : Type*} (xs : List α) (f : α → List β) :
    (xs.findSome? fun x => (f x).head?) = (xs.flatMap f).head? := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.findSome?_cons,List.flatMap_cons]; cases f x <;> simp [ih]

theorem first_eq_head (order : Order J) (p : Plan J A) (s : Store J) :
    first order p s = (all order p s).head? := by
  induction p generalizing s with
  | yield | fail => rfl
  | choose l r il ir => simp only [first,all,il,ir]; cases all order l s <;> rfl
  | act op k ih =>
    rw [first,all,← first_row]
    congr 1; funext ⟨v,mid⟩; exact ih v mid

/-- The suffix of a choice belongs inside each candidate's search. -/
def bind {B : Type*} : Plan J A → (A → Plan J B) → Plan J B
  | .yield a,k => k a
  | .fail,_ => .fail
  | .choose l r,k => .choose (bind l k) (bind r k)
  | .act op next,k => .act op fun v => bind (next v) k

theorem all_bind {B : Type*} (order : Order J) (p : Plan J A) (k : A → Plan J B) (s : Store J) :
    all order (bind p k) s = (all order p s).flatMap (fun (v,t) => all order (k v) t) := by
  induction p generalizing s with
  | yield | fail => simp [bind,all]
  | choose l r il ir => simp [bind,all,il,ir]
  | act op next ih =>
    simp only [bind,all,List.flatMap_assoc]
    apply List.flatMap_congr
    rintro ⟨v,t⟩ _
    exact ih v t

theorem succeeds_bind_iff {B : Type*} (order : Order J) (covers : Covers order)
    (p : Plan J A) (k : A → Plan J B) (s out : Store J) (a : B) :
    Succeeds (bind p k) s a out ↔ ∃ x mid, Succeeds p s x mid ∧ Succeeds (k x) mid a out := by
  simp only [← all_iff order covers,all_bind,List.mem_flatMap,Prod.exists]

def publish (order : Order J) (p : Plan J A) (s : Store J) : Option A × Store J :=
  match first order p s with
  | none => (none,s)
  | some (a,t) => (some a,t)

theorem published_path (order : Order J) (covers : Covers order) {p : Plan J A} {s t : Store J} {a : A}
    (ok : publish order p s = (some a,t)) : Succeeds p s a t := by
  unfold publish at ok
  rw [first_eq_head] at ok
  cases h : all order p s with
  | nil => simp [h] at ok
  | cons head tail =>
    obtain ⟨v,world⟩ := head
    simp [h] at ok
    obtain ⟨rfl,rfl⟩ := ok
    exact (all_iff order covers _ _ _ _).mp (by rw [h]; exact List.mem_cons_self)

theorem rollback_iff (order : Order J) (covers : Covers order) (p : Plan J A) (s : Store J) :
    publish order p s = (none,s) ↔ ¬ ∃ a t, Succeeds p s a t := by
  have none_iff : all order p s = [] ↔ ¬ ∃ a t, Succeeds p s a t := by
    constructor
    · rintro empty ⟨a,t,h⟩
      have m := (all_iff order covers p s t a).mpr h
      simp [empty] at m
    · intro missing
      cases h : all order p s with
      | nil => rfl
      | cons x xs =>
        exact False.elim (missing ⟨x.1,x.2,(all_iff order covers p s x.2 x.1).mp (by
          rw [h]; exact List.mem_cons_self)⟩)
  rw [← none_iff]
  unfold publish
  rw [first_eq_head]
  cases all order p s with
  | nil => simp
  | cons x xs => obtain ⟨a,t⟩ := x; simp

/-- The shared observer gets one complete successful path or sees the input
unchanged after exhausting every branch. Receipts for abandoned prefixes do
not occur in a published history. -/
inductive Publication (p : Plan J A) (s : Store J) : Option A → Store J → Prop
  | committed {a t} : Succeeds p s a t → Publication p s (some a) t
  | exhausted : (¬ ∃ a t, Succeeds p s a t) → Publication p s none s

theorem publication (order : Order J) (covers : Covers order) (p : Plan J A) (s : Store J) :
    Publication p s (publish order p s).1 (publish order p s).2 := by
  cases h : first order p s with
  | none =>
    have eq : publish order p s = (none,s) := by simp [publish,h]
    rw [eq]; exact .exhausted ((rollback_iff order covers p s).mp eq)
  | some pair =>
    obtain ⟨a,t⟩ := pair
    have eq : publish order p s = (some a,t) := by simp [publish,h]
    rw [eq]; exact .committed (published_path order covers eq)

inductive History : List (Plan J A) → Store J → List (Option A) → Store J → Prop
  | nil {s} : History [] s [] s
  | cons {p ps s mid t a answers} :
    Publication p s a mid → History ps mid answers t → History (p :: ps) s (a :: answers) t

def serial (order : Order J) : List (Plan J A) → Store J → List (Option A) × Store J
  | [],s => ([],s)
  | p :: ps,s =>
    let (a,mid) := publish order p s
    let (answers,final) := serial order ps mid
    (a :: answers,final)

/-- Any serialization of several ordinary clients has one observable publication
per invocation, preserving the previous client's complete committed state. -/
theorem serial_history (order : Order J) (covers : Covers order) (ps : List (Plan J A)) (s : Store J) :
    History ps s (serial order ps s).1 (serial order ps s).2 := by
  induction ps generalizing s with
  | nil => exact .nil
  | cons p ps ih =>
    exact .cons (publication order covers p s) (ih _)

/-! ## Exact-row operations on the ordinary constraint-multiset step

The store observed by a caller is a bag of located labels. Concrete occurrence
addresses may differ across allocating implementations. Every ground read,
take, make and negative guard has the same enabling condition and output bag
on the occurrence machine above and on the existing Transform step.
-/

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
inductive Ground (J : Type u) where
  | read (row : J)
  | take (row : J)
  | make (row : J)
  | absent (row : J)

def Ground.op : Ground J → Action J
  | .read j => .read (fun v => decide (v = j))
  | .take j => .take (fun v => decide (v = j))
  | .make j => .make j
  | .absent j => .absent (fun v => decide (v = j))

def Ground.reply : Ground J → Option J
  | .read j | .take j => some j
  | .make _ | .absent _ => none

def Ground.row : Ground J → RuleInstance J
  | .read j => ⟨[],[j],[],[],[]⟩
  | .take j => ⟨[j],[],[],[],[]⟩
  | .make j => ⟨[],[],[],[],[j]⟩
  | .absent j => ⟨[],[],[],[.predicate .none j],[]⟩

private def Ground.ready (before : Multiset J) : Ground J → Prop
  | .read j | .take j => j ∈ before
  | .make _ => True
  | .absent j => j ∉ before

private def Ground.result (before : Multiset J) : Ground J → Multiset J
  | .read _ | .absent _ => before
  | .take j => before - {j}
  | .make j => before + {j}

omit [DecidableEq J] in
private theorem label_empty : labels (label (T := J)) ∅ = 0 := rfl
omit [DecidableEq J] in
private theorem label_one (o : Occurrence J) : labels label {o} = {label o} := rfl

private theorem eq_absent (s : Store J) (j : J) :
    Enabled label s (absence (fun x => decide (x = j))) ↔ j ∉ labels label s := by
  classical
  rw [absence_ok (fun w => w.toList) (by intro w o; simp) s, List.any_eq_false]
  simp only [Finset.mem_toList,decide_eq_true_eq,GroundAtomEffects.mem_labels,not_exists]
  exact ⟨fun h o m => h o m.1 m.2,fun h o m e => h o ⟨m,e⟩⟩

private theorem bag_iff (s : Store J) (g : Ground J) (out : Multiset J) :
    (∃ next, Fires s g.op g.reply next ∧ labels label next = out) ↔
      g.ready (labels label s) ∧ out = g.result (labels label s) := by
  constructor
  · rintro ⟨next,h,rfl⟩
    cases g with
    | read j =>
      cases h with
      | read hit ok =>
        exact ⟨(GroundAtomEffects.mem_labels _ _).mpr ⟨_,(read_ok _ _).mp ok,rfl⟩,
          by simp [Ground.result,fire]⟩
    | take j =>
      cases h with
      | take hit ok =>
        exact ⟨(GroundAtomEffects.mem_labels _ _).mpr ⟨_,(take_ok _ _).mp ok,rfl⟩,
          by simp [labels_fire ok,Ground.result,label_one,label_empty]⟩
    | make j =>
      cases h with
      | make ok => exact ⟨trivial,by rw [labels_fire ok]; simp [Ground.result,label_one,label_empty,vacant,label]⟩
    | absent j =>
      cases h with
      | absent ok => exact ⟨(eq_absent s j).mp ok,by simp [Ground.result,fire,absence]⟩
  · rintro ⟨ready,rfl⟩
    cases g with
    | read j =>
      obtain ⟨o,m,same⟩ := (GroundAtomEffects.mem_labels _ _).mp ready
      subst j
      exact ⟨_,Fires.read (p := fun v => decide (v = label o)) (by simp) ((read_ok _ _).mpr m),
        by simp [Ground.result,fire]⟩
    | take j =>
      obtain ⟨o,m,same⟩ := (GroundAtomEffects.mem_labels _ _).mp ready
      subst j
      have ok := (take_ok _ _).mpr m
      exact ⟨_,Fires.take (p := fun v => decide (v = label o)) (by simp) ok,
        by simp [labels_fire ok,Ground.result,label_one,label_empty]⟩
    | make j =>
      have ok := make_ok s j
      exact ⟨_,Fires.make ok,by rw [labels_fire ok]; simp [Ground.result,label_one,label_empty,vacant,label]⟩
    | absent j =>
      exact ⟨_,Fires.absent ((eq_absent s j).mpr ready),by simp [Ground.result,fire,absence]⟩

private theorem ground_admits (g : Ground J) (bag : Multiset J) :
    GroundAtomEffects.Admits g.row bag ↔ g.ready bag := by
  cases g with
  | read j =>
    exact ⟨fun h => by simpa [Ground.row,Ground.ready] using h.reads j List.mem_cons_self,
      fun m => ⟨by simp [Ground.row],by simpa [Ground.row,Ground.ready] using m,(by intro _ h; cases h),(by intro _ h; cases h)⟩⟩
  | take j =>
    exact ⟨fun h => by simpa [Ground.row,Ground.ready] using h.takes,
      fun m => ⟨by simpa [Ground.row,Ground.ready] using m,by simp [Ground.row],(by intro _ h; cases h),(by intro _ h; cases h)⟩⟩
  | make j =>
    exact ⟨fun _ => trivial,fun _ => ⟨by simp [Ground.row],by simp [Ground.row],
      (by intro _ h; cases h),(by intro _ h; cases h)⟩⟩
  | absent j =>
    refine ⟨fun h => h.checks (.predicate .none j) List.mem_cons_self,fun m => ?_⟩
    refine ⟨by simp [Ground.row],by simp [Ground.row],(by intro _ h; cases h),?_⟩
    intro q h; obtain rfl := List.mem_singleton.mp h; exact m

theorem ground_transform_iff (world : Configuration J (Occurrence J))
    (ok : (GroundAtomEffects.action J).Consistent world.equations) (g : Ground J) (out : Multiset J) :
    (∃ next, Fires world.present g.op g.reply next ∧ labels label next = out) ↔
    ∃ next, Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step
      (GroundAtomEffects.action J) label g.row world next ∧ labels label next.present = out := by
  rw [bag_iff,GroundAtomEffects.step_exists_iff label world g.row ok IndexedOccurrences.supply out,ground_admits]
  cases g <;> simp [GroundAtomEffects.output,Ground.row,Ground.result]

end Mettapedia.Logic.TierZero.TransactionalControl
