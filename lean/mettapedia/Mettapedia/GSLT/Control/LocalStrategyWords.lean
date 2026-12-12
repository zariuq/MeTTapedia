module

public import Mettapedia.GSLT.Control.LocalStrategySyntax
public import Mettapedia.Machines.Refocusing

/-! # Local evaluation strategies with root attempts and subsidiary strategies

A local sequence says when to inspect a child and when to try the root.
A successful root supplies its ordered guest occurrences. A completed
empty attempt advances to the following item. A pending attempt with no
known occurrence suspends at the root.

The derived traversal uses the frame stack of the refocusing machine.
A frame carries the remaining sequence and the place where its returned
child belongs. The outer strategy resumes after a subsidiary call.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Control.LocalStrategy
open Mettapedia.Machines Refocusing

structure Place (Term : Type) where
  child : Term
  put : Term → Term

structure Language (Term Mode Field Event : Type) where
  word : Mode → Term → List (Item Mode Field)
  locate : Term → Field → Option (Place Term)
  readback : ∀ {t f x}, locate t f = some x → x.put x.child = t
  hasHead : Term → String → Bool
  roots : Term → List (Event × Term)
  closed : Term → Bool
  accepts : Mode → Term → Bool

variable {T M F E : Type}

structure Frame (T M F : Type) where
  put : T → T
  rest : List (Item M F)

inductive Offer (T M F E : Type) where
  | value
  | stuck
  | pending
  | root (first : E × T) (more : List (E × T))
  | child (mode : M) (place : Place T) (rest : List (Item M F))

def test (l : Language T M F E) (t : T) (guard : HeadTest F) : Option Bool :=
  (l.locate t guard.field).map fun x => l.hasHead x.child guard.head == guard.positive

def visit (l : Language T M F E) (mode : M) (t : T) (f : F) (sub : Option M)
    (rest : List (Item M F)) : Offer T M F E :=
  match l.locate t f with
  | some x => .child (sub.getD mode) x rest
  | none => .stuck

def inspect (l : Language T M F E) (mode : M) (t : T) : List (Item M F) → Offer T M F E
  | [] => if l.accepts mode t then .value else .stuck
  | .field f subsidiary :: rest => visit l mode t f subsidiary rest
  | .guarded guard f subsidiary :: rest =>
    match test l t guard with
    | some true => visit l mode t f subsidiary rest
    | some false => inspect l mode t rest
    | none => .stuck
  | .root :: rest =>
    match l.roots t with
    | first :: more => .root first more
    | [] => if l.closed t then inspect l mode t rest else .pending

/-- Independent permission judgment for an occurrence of a local sequence. -/
inductive Offers (l : Language T M F E) (mode : M) (t : T) : List (Item M F) → Offer T M F E → Prop where
  | value (ready : l.accepts mode t = true) : Offers l mode t [] .value
  | stuck (blocked : l.accepts mode t = false) : Offers l mode t [] .stuck
  | child {f m x rest} (selected : l.locate t f = some x) :
      Offers l mode t (.field f m :: rest) (.child (m.getD mode) x rest)
  | missing {f m rest} (absent : l.locate t f = none) : Offers l mode t (.field f m :: rest) .stuck
  | guardHit {g f m x rest} (holds : test l t g = some true) (selected : l.locate t f = some x) :
      Offers l mode t (.guarded g f m :: rest) (.child (m.getD mode) x rest)
  | guardFieldMissing {g f m rest} (holds : test l t g = some true) (absent : l.locate t f = none) :
      Offers l mode t (.guarded g f m :: rest) .stuck
  | guardSkip {g f m rest out} (different : test l t g = some false) (next : Offers l mode t rest out) :
      Offers l mode t (.guarded g f m :: rest) out
  | guardMissing {g f m rest} (absent : test l t g = none) : Offers l mode t (.guarded g f m :: rest) .stuck
  | fire {e es rest} (found : l.roots t = e :: es) : Offers l mode t (.root :: rest) (.root e es)
  | wait {rest} (empty : l.roots t = []) (open_ : l.closed t = false) : Offers l mode t (.root :: rest) .pending
  | pass {rest out} (empty : l.roots t = []) (complete : l.closed t = true) (next : Offers l mode t rest out) :
      Offers l mode t (.root :: rest) out

theorem inspect_iff (l : Language T M F E) (m : M) (t : T) (word : List (Item M F)) (out : Offer T M F E) :
    inspect l m t word = out ↔ Offers l m t word out := by
  constructor
  · intro eq
    subst out
    induction word with
    | nil => cases h : l.accepts m t <;> simp only [inspect,h,ite_false,ite_true,Bool.false_eq_true] <;> constructor <;> assumption
    | cons hd rest ih =>
      cases hd with
      | field f k =>
        cases h : l.locate t f with
        | none => simpa [inspect,visit,h] using Offers.missing (m := k) (rest := rest) h
        | some x => simpa [inspect,visit,h] using Offers.child (m := k) (rest := rest) h
      | guarded g f k =>
        cases h : test l t g with
        | none => simpa [inspect,h] using Offers.guardMissing (m := k) (f := f) (rest := rest) h
        | some yes =>
          cases yes with
          | false => simpa [inspect,h] using Offers.guardSkip (m := k) (f := f) h ih
          | true =>
            cases slot : l.locate t f with
            | none => simpa [inspect,visit,h,slot] using Offers.guardFieldMissing (m := k) (rest := rest) h slot
            | some x => simpa [inspect,visit,h,slot] using Offers.guardHit (m := k) (rest := rest) h slot
      | root =>
        cases h : l.roots t with
        | cons e es => simpa [inspect,h] using Offers.fire (rest := rest) h
        | nil =>
          cases c : l.closed t with
          | false => simpa [inspect,h,c] using Offers.wait (rest := rest) h c
          | true => simpa [inspect,h,c] using Offers.pass h c ih
  · intro offered
    induction offered <;> simp_all [inspect,visit]

def signature (T M F E : Type) : Signature where
  Term := T
  Kind := M
  Frame _ _ := Frame T M F
  Value _ := T
  Redex _ := T × (E × T) × List (E × T)
  plugFrame f t := f.put t
  valueTerm := id
  redexTerm := Prod.fst

def Offer.decision (m : M) (t : T) : Offer T M F E → Decision (signature T M F E) m
  | .value => .value t
  | .stuck | .pending => .blocked t
  | .root e es => .redex (t,e,es)
  | .child sub x rest => .descend (inner := sub) x.child ⟨x.put,rest⟩

theorem reconstruct {l : Language T M F E} {m t word out} (offer : Offers l m t word out) :
    (Offer.decision m t out).reconstruct = t := by
  induction offer with
  | child selected | guardHit _ selected => exact l.readback selected
  | guardSkip _ _ ih => exact ih
  | pass _ _ _ ih => exact ih
  | _ => rfl

/-- Compile a local word to the typed inspect/resume interface. A positive
reach query can use this traversal when root enumeration is incomplete.
An exhaustiveness query additionally needs complete root frontiers. -/
def machine (l : Language T M F E) : Refocusing.BranchingStrategy (signature T M F E) (E × T) where
  inspect m t := Offer.decision m t (inspect l m t (l.word m t))
  resume {outer _inner} f t := Offer.decision outer (f.put t) (inspect l outer (f.put t) f.rest)
  inspect_correct _ _ := reconstruct ((inspect_iff ..).mp rfl)
  resume_correct _ _ := reconstruct ((inspect_iff ..).mp rfl)
  candidates r := r.2.1 :: r.2.2
  attempt _ e := [e.2]

theorem selected_occurrences (l : Language T M F E) {m t word e es}
    (offer : Offers l m t word (.root e es)) :
    inspect l m t word = .root e es ∧ (machine l).contract (kind := m) (t,e,es) = (e :: es).map Prod.snd := by
  refine ⟨(inspect_iff ..).mpr offer,?_⟩
  change (e :: es).flatMap (fun x => [x.2]) = (e :: es).map Prod.snd
  have all (xs : List (E × T)) : xs.flatMap (fun x => [x.2]) = xs.map Prod.snd := by
    induction xs with
    | nil => rfl
    | cons hd tl ih => simp [ih]
  exact all _

end Mettapedia.GSLT.Control.LocalStrategy
