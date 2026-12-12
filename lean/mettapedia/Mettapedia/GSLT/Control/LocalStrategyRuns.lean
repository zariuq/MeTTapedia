module

public import Mettapedia.GSLT.Control.LocalStrategyWords

/-! # Finite complete derivations and the generated local-strategy machine

The source evaluates a field under its subsidiary and resumes the parent's
remaining instructions on the updated object. The target consists of the
actual configurations and successor list of the generated refocusing machine.
Only committing a guest candidate contributes an event to a history.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Control.LocalStrategy
open Mettapedia.Machines.Refocusing
variable {T M F E : Type}

inductive Evaluates (l : Language T M F E) : M → T → List (Item M F) → List E → T → Prop where
  | value {m t word} (selected : Offers l m t word .value) : Evaluates l m t word [] t
  | contract {m t word e v first more w a} (selected : Offers l m t word (.root first more))
      (member : (e,v) ∈ first :: more) (next : Evaluates l m v (l.word m v) w a) :
      Evaluates l m t word (e :: w) a
  | field {m t word sub x rest w v z a} (selected : Offers l m t word (.child sub x rest))
      (child : Evaluates l sub x.child (l.word sub x.child) w v)
      (remaining : Evaluates l m (x.put v) rest z a) : Evaluates l m t word (w ++ z) a

abbrev Config (T M F E : Type) (root : M) := Configuration (signature T M F E) (E × T) root
abbrev Stack (T M F E : Type) := Context (signature T M F E)

def eventAt {m : M} : Config T M F E m → List E
  | .attempt _ _ candidate => [candidate.1]
  | _ => []

inductive Path (l : Language T M F E) {m : M} : Config T M F E m → List E → Config T M F E m → Prop where
  | nil {q} : Path l q [] q
  | cons {q r v w} (edge : r ∈ ((machine l).machine m).step q) (tail : Path l r w v) :
      Path l q (eventAt q ++ w) v

theorem Path.append {l : Language T M F E} {root : M} {q r v : Config T M F E root} {w z}
    (a : Path l q w r) (b : Path l r z v) : Path l q (w ++ z) v := by
  induction a with
  | nil => exact b
  | cons edge _ ih => simpa [List.append_assoc] using Path.cons edge (ih b)

def ready (l : Language T M F E) {root m : M} (k : Stack T M F E root m)
    (t : T) (word : List (Item M F)) : Config T M F E root :=
  Configuration.dispatch k (Offer.decision m t (inspect l m t word))

theorem realize {l : Language T M F E} {m t word w v} (ev : Evaluates l m t word w v)
    {root : M} (k : Stack T M F E root m) :
    Path l (ready l k t word) w (.search (.ret v k)) := by
  induction ev generalizing root with
  | value selected =>
    simp only [ready,(inspect_iff ..).mpr selected,Offer.decision,Configuration.dispatch]
    exact .nil
  | @contract m t word e v first more w a selected member _ ih =>
    simp only [ready,(inspect_iff ..).mpr selected,Offer.decision,Configuration.dispatch]
    apply Path.cons (r := .attempt k (t,first,more) (e,v))
    · exact List.mem_map_of_mem member
    · apply Path.cons (r := .search (.eval v k)) List.mem_cons_self
      exact Path.cons (r := ready l k v (l.word m v)) List.mem_cons_self (ih k)
  | @field m t word sub x rest w v z a selected _ _ child remaining =>
    let f : (signature T M F E).Frame m sub := ⟨x.put,rest⟩
    simp only [ready,(inspect_iff ..).mpr selected,Offer.decision,Configuration.dispatch]
    have first := child (k.cons f)
    have last : Path l (.search (.ret v (k.cons f))) z (.search (.ret a k)) :=
      Path.cons (r := ready l k (x.put v) rest) List.mem_cons_self (remaining k)
    exact Path.cons (r := ready l (k.cons f) x.child (l.word sub x.child)) List.mem_cons_self (first.append last)

private inductive Continues (l : Language T M F E) {root : M} :
    {m : M} → Stack T M F E root m → T → List E → T → Prop where
  | nil {v} : Continues l (m := root) .nil v [] v
  | cons {outer inner : M} {k : Stack T M F E root outer} {f : (signature T M F E).Frame outer inner}
      {v x w z a} (resume : Evaluates l outer (f.put v) f.rest w x) (tail : Continues l k x z a) :
      Continues l (k.cons f) v (w ++ z) a

private def Finished (l : Language T M F E) {root m : M} (k : Stack T M F E root m) (t : T)
    (word : List (Item M F)) (w : List E) (a : T) :=
  ∃ x v y, Evaluates l m t word x v ∧ Continues l k v y a ∧ w = x ++ y

private def Meaning (l : Language T M F E) {root : M} : Config T M F E root → List E → T → Prop
  | .search (.eval (kind := m) t k),w,a => Finished l k t (l.word m t) w a
  | .search (.ret v k),w,a => Continues l k v w a
  | .focus (kind := m) k (_,first,more),w,a =>
    ∃ c ∈ first :: more, ∃ tail, Finished l k c.2 (l.word m c.2) tail a ∧ w = c.1 :: tail
  | .attempt (kind := m) k _ c,w,a =>
    ∃ tail, Finished l k c.2 (l.word m c.2) tail a ∧ w = c.1 :: tail
  | .blocked ..,_,_ => False

private theorem fromReady {l : Language T M F E} {root m : M} {k : Stack T M F E root m}
    {t word w a} (meaning : Meaning l (ready l k t word) w a) : Finished l k t word w a := by
  unfold ready at meaning
  cases h : inspect l m t word with
  | value =>
    rw [h] at meaning
    exact ⟨[],t,w,.value ((inspect_iff ..).mp h),meaning,rfl⟩
  | stuck | pending => rw [h] at meaning; exact False.elim meaning
  | root first more =>
    rw [h] at meaning
    obtain ⟨⟨e,u⟩,atRoot,z,⟨x,v,y,run,tail,rfl⟩,rfl⟩ := meaning
    exact ⟨e :: x,v,y,.contract ((inspect_iff ..).mp h) atRoot run,tail,rfl⟩
  | child sub p rest =>
    rw [h] at meaning
    obtain ⟨x,v,y,child,tail,rfl⟩ := meaning
    cases tail with
    | cons resume after_ =>
      exact ⟨_,_,_,.field ((inspect_iff ..).mp h) child resume,after_,by simp [List.append_assoc]⟩

private theorem before {l : Language T M F E} {root : M} {q r : Config T M F E root} {w a}
    (edge : r ∈ ((machine l).machine root).step q) (meaning : Meaning l r w a) :
    Meaning l q (eventAt q ++ w) a := by
  cases q with
  | search q =>
    cases q with
    | @eval m t k =>
      obtain rfl : r = ready l k t (l.word m t) := List.mem_singleton.mp edge
      exact fromReady meaning
    | ret v k =>
      cases k with
      | nil => cases edge
      | cons rest f =>
        obtain rfl : r = ready l rest (f.put v) f.rest := List.mem_singleton.mp edge
        obtain ⟨x,u,y,run,tail,rfl⟩ := fromReady meaning
        simpa only [Meaning,eventAt,List.nil_append] using (Continues.cons (f := f) run tail)
  | focus k redex =>
    obtain ⟨t,first,more⟩ := redex
    obtain ⟨c,hit,rfl⟩ := List.mem_map.mp edge
    obtain ⟨z,run,eq⟩ := meaning
    exact ⟨c,hit,z,run,eq⟩
  | attempt k redex c =>
    obtain rfl := List.mem_singleton.mp edge
    exact ⟨w,meaning,rfl⟩
  | blocked => cases edge

private theorem readPath {l : Language T M F E} {root : M} {q r : Config T M F E root} {w a}
    (path : Path l q w r) : Meaning l r [] a → Meaning l q w a := by
  induction path with
  | nil => exact id
  | cons edge _ ih => exact fun last => before edge (ih last)

/-- An enclosing continuation can publish only after its current subcall
has produced a value. The history splits at that return. -/
theorem subcall_required {l : Language T M F E} {root m : M} {k : Stack T M F E root m} {t a w}
    (run : Path l (.search (.eval t k)) w (.search (.ret a .nil))) :
    ∃ x v y, Evaluates l m t (l.word m t) x v ∧ w = x ++ y := by
  obtain ⟨x,v,y,work,_,eq⟩ := readPath run (show Continues l .nil a [] a from .nil)
  exact ⟨x,v,y,work,eq⟩

/-- Exact realization and readback, retaining the chosen guest events. -/
theorem machine_iff (l : Language T M F E) (m : M) (t a : T) (w : List E) :
    Path l (.search (.eval (kind := m) t .nil)) w (.search (.ret a .nil)) ↔ Evaluates l m t (l.word m t) w a := by
  constructor
  · intro run
    obtain ⟨x,v,y,done_,tail,eq⟩ := readPath run (show Continues l .nil a [] a from .nil)
    cases tail
    simpa [eq] using done_
  · intro ev
    exact Path.cons (r := ready l .nil t (l.word m t)) List.mem_cons_self (realize ev .nil)

end Mettapedia.GSLT.Control.LocalStrategy
