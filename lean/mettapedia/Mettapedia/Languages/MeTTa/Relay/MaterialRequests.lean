module

public import Mettapedia.Languages.MeTTa.Relay.RetainedAnswers
public import Mettapedia.TypeTheory.MaterialSets.Hypersets.PresentedTags
public import Mettapedia.TypeTheory.MaterialSets.Hypersets.PresentedWTypes

/-!
# A material set of request programs and their pending questions

The constructors carry disjoint tags. In particular failure has no
positions and binary choice has two, even when the subtrees agree.
Asking a question has as many children as that question has replies.
No finiteness assumption is imposed on the reply types.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.MaterialRequests

open Mettapedia.TypeTheory.MaterialSets.Hypersets
open Mettapedia.TypeTheory.FamilyEnclosingUniverse
open Handler RetainedAnswers

variable {Q A : Type} {R : Q → Type}

abbrev Shape (Q A : Type) := A ⊕ Bool ⊕ Q

def Positions (R : Q → Type) : Shape Q A → Type
  | .inl _ | .inr (.inl false) => PEmpty
  | .inr (.inl true) => Bool
  | .inr (.inr q) => R q

abbrev Syntax (R : Q → Type) (A : Type) := WTree (Shape Q A) (Positions R)

def write : Program Q R A → Syntax R A
  | .ret a => .sup (.inl a) PEmpty.elim
  | .fail => .sup (.inr (.inl false)) PEmpty.elim
  | .choose p q => .sup (.inr (.inl true)) fun (b : Bool) => if b then write p else write q
  | .ask q k => .sup (.inr (.inr q)) fun r => write (k r)

def read : Syntax R A → Program Q R A
  | .sup (.inl a) _ => .ret a
  | .sup (.inr (.inl false)) _ => .fail
  | .sup (.inr (.inl true)) k => .choose (read (k true)) (read (k false))
  | .sup (.inr (.inr q)) k => .ask q fun r => read (k r)

theorem read_write (p : Program Q R A) : read (write p) = p := by
  induction p with
  | ret | fail => rfl
  | choose p q ip iq => exact congrArg₂ Program.choose ip iq
  | ask q k ih => exact congrArg (Program.ask q) (funext ih)

theorem write_read (t : Syntax R A) : write (read t) = t := by
  induction t with
  | sup s k ih =>
    rcases s with a | ((_ | _) | q)
    · exact congrArg (WTree.sup (Position := Positions (A := A) R) (.inl a)) (funext fun x => PEmpty.elim x)
    · exact congrArg (WTree.sup (Position := Positions (A := A) R) (.inr (.inl false))) (funext fun x => PEmpty.elim x)
    · apply congrArg (WTree.sup (Position := Positions (A := A) R) (.inr (.inl true)))
      funext x
      change Bool at x
      cases x
      · exact ih false
      · exact ih true
    · exact congrArg (WTree.sup (Position := Positions (A := A) R) (.inr (.inr q))) (funext ih)

noncomputable section

def bits : PresentedType Bool := PresentedType.bits.relabel Equiv.ulift

def positions (replies : ∀ q, PresentedType (R q)) :
    (s : Shape Q A) → PresentedType (Positions R s)
  | .inl _ | .inr (.inl false) => PresentedType.noPosition
  | .inr (.inl true) => bits
  | .inr (.inr q) => replies q

variable (questions : PresentedType Q) (replies : ∀ q, PresentedType (R q))
  (values : PresentedType A)

def programs : PresentedType (Program Q R A) :=
  (PresentedType.W.model (values.coproduct (bits.coproduct questions))
    (positions replies)).relabel ⟨read, write, write_read, read_write⟩

def branches : PresentedType (Branch Q R A) :=
  (values.coproduct (questions.sum fun q =>
    (replies q).product fun _ => programs questions replies values)).relabel {
    toFun
      | .inl a => .answer a
      | .inr ⟨q,k⟩ => .wait q k
    invFun
      | .answer a => .inl a
      | .wait q k => .inr ⟨q,k⟩
    left_inv x := by rcases x with a | ⟨q,k⟩ <;> rfl
    right_inv x := by cases x <;> rfl }

/-- Read the successor by material membership at the position of the reply,
without decoding the whole program or asking for other replies. -/
def follow (root : HSet.{0}) (q : Q) (r : R q) : HSet.{0} :=
  let labels := values.coproduct (bits.coproduct questions)
  PresentedType.W.childRow labels (positions replies) root
    (labels.value (.inr (.inr q))) ((replies q).value r)

theorem follow_ask (q : Q) (k : R q → Program Q R A) (r : R q) :
    follow questions replies values
      ((programs questions replies values).value (.ask q k)) q r =
      {(programs questions replies values).value (k r)} := by
  exact PresentedType.W.childRow_encode_sup (values.coproduct (bits.coproduct questions))
    (positions replies) (.inr (.inr q)) (fun x => write (k x)) r

theorem same_request_iff (q : Q) (k l : R q → Program Q R A) :
    (programs questions replies values).value (.ask q k) =
        (programs questions replies values).value (.ask q l) ↔
      ∀ r, k r = l r := by
  constructor
  · intro eq r
    have rows := congrArg (fun root => follow questions replies values root q r) eq
    rw [follow_ask, follow_ask] at rows
    apply (programs questions replies values).value_injective
    exact HSet.mem_singleton.mp (rows ▸ HSet.mem_singleton_self _)
  · intro eq
    rw [funext eq]

/-- Every member of the material frontier type reconstructs either a
real answer or a question with a continuation at its own reply type. -/
theorem frontier_members (x : HSet.{0}) :
    x ∈ (branches questions replies values).carrier ↔
      (∃ a, x = (branches questions replies values).value (.answer a)) ∨
      ∃ q k, x = (branches questions replies values).value (.wait q k) := by
  let m := branches questions replies values
  constructor
  · intro h
    have e : x = m.value (m.decode ⟨x,h⟩) := (m.value_decode ⟨x,h⟩).symm
    cases t : m.decode ⟨x,h⟩ with
    | answer a => exact .inl ⟨a, e.trans (congrArg m.value t)⟩
    | wait q k => exact .inr ⟨q,k,e.trans (congrArg m.value t)⟩
  · rintro (⟨a,rfl⟩ | ⟨q,k,rfl⟩) <;> exact m.value_mem _

/-- Keeping material values *with multiplicity* suffices to reflect
the full retained observation including all pending continuations. -/
theorem equal_frontiers (u v : Multiset (Branch Q R A)) :
    u.map (branches questions replies values).value =
    v.map (branches questions replies values).value ↔ u = v :=
  (Multiset.map_injective (branches questions replies values).value_injective).eq_iff

/-- The empty result type has no member. It does admit a program:
failure is a value of program type, not a value of its result type. -/
theorem empty_result :
    let e := PresentedType.noPosition.{0}
    (programs questions replies e).value .fail ∈ (programs questions replies e).carrier ∧
      ¬ ∃ x, x ∈ e.carrier := by
  intro e
  refine ⟨PresentedType.value_mem _ _, ?_⟩
  rintro ⟨x,h⟩
  exact (e.decode ⟨x,h⟩).elim

end
end Mettapedia.Languages.MeTTa.Relay.MaterialRequests
