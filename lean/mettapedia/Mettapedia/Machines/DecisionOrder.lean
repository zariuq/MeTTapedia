module

public import Mathlib.Data.List.Basic

/-!
# Adding alternatives to a search for a verdict

An attempt can yield a result or leave the question open. A client
observes only a projection of the result, for example acceptance or
refusal rather than the reason for a refusal. A relation on attempts
states when two successful results must have equal observations.

A new order preserves every earlier definite observation precisely
when it still offers every old attempt and every possible change of
winner is between attempts known to agree. The characterization
does not require distinct attempts, a fixed cost or success at
larger allowances. The converse needs only two observable values.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.DecisionOrder

variable {Q A B : Type} {old new : List Q} {ask : Q → Option A}
    {read : A → B} {agree : Q → Q → Prop} {x y : Q}

/-- The two questions could both answer. The first would be tried
before the second, including when the second is absent. -/
def leads (order : List Q) (x y : Q) :=
  ∃ front back, order = front ++ x :: back ∧ x ∉ front ∧ y ∉ front

def licensed (agree : Q → Q → Prop) (old new : List Q) :=
  old ⊆ new ∧ ∀ x y, leads old x y → leads new y x → x = y ∨ agree x y ∨ agree y x

def respects (agree : Q → Q → Prop) (ask : Q → Option A) (read : A → B) :=
  ∀ ⦃x y a b⦄, agree x y → ask x = some a → ask y = some b → read a = read b

def preserves (old new : List Q) (ask : Q → Option A) (read : A → B) :=
  ∀ ⦃a⦄, old.findSome? ask = some a → ∃ b, new.findSome? ask = some b ∧ read a = read b

theorem winner {a : A} (first : old.findSome? ask = some a) :
    ∃ x ∈ old, ask x = some a ∧ ∀ y, (ask y).isSome → leads old x y := by
  obtain ⟨front,x,back,rfl,yes,before⟩ := List.findSome?_eq_some_iff.mp first
  refine ⟨x, by simp, yes, fun y hit => ⟨front,back,rfl,?_,?_⟩⟩
  · intro h
    simp [before x h] at yes
  · intro h
    simp [before y h] at hit

theorem licensed.preserves (ok : licensed agree old new)
    (compatible : respects agree ask read) : preserves old new ask read := by
  intro a seen
  obtain ⟨x,used,hx,earlier⟩ := winner seen
  have found : (new.findSome? ask).isSome :=
    List.findSome?_isSome_iff.mpr ⟨x,ok.1 used, by simp [hx]⟩
  obtain ⟨b,next⟩ := Option.isSome_iff_exists.mp found
  obtain ⟨y,_,hy,later⟩ := winner next
  refine ⟨b,next,?_⟩
  rcases ok.2 x y (earlier y (by simp [hy])) (later x (by simp [hx])) with rfl | f | g
  · exact congrArg read (Option.some.inj (hx.symm.trans hy))
  · exact compatible f hx hy
  · exact (compatible g hy hx).symm

theorem leads.chooses (h : leads old x y) (a : A) (hit : ask x = some a)
    (elsewhere : ∀ q, q ≠ x → q ≠ y → ask q = none) : old.findSome? ask = some a := by
  obtain ⟨pre,post,eq,one,two⟩ := h
  exact List.findSome?_eq_some_iff.mpr ⟨pre,x,post,eq,hit,
    fun z hz => elsewhere z (fun e => one (e ▸ hz)) (fun e => two (e ▸ hz))⟩

/-- Two possible answers suffice to distinguish every unsound order.
Only the competing positions need be successful. -/
theorem licensed_iff :
    licensed agree old new ↔
      ∀ poll : Q → Option Bool, respects agree poll id → preserves old new poll id := by
  refine ⟨fun ok _ h => ok.preserves h, fun all => ?_⟩
  classical
  constructor
  · intro x member
    let probe (q : Q) := if q = x then some true else none
    have sound : respects agree probe id := by
      intro _ _ a b _ yes other
      simp [probe] at yes other
      exact yes.2.trans other.2.symm
    have hit : (old.findSome? probe).isSome :=
      List.findSome?_isSome_iff.mpr ⟨x,member,by simp [probe]⟩
    obtain ⟨_,first⟩ := Option.isSome_iff_exists.mp hit
    obtain ⟨_,found,_⟩ := all probe sound first
    obtain ⟨y,used,eq⟩ := List.exists_of_findSome?_eq_some found
    have same : y = x := by
      by_contra h
      simp [probe,h] at eq
    exact same ▸ used
  · intro x y first second
    by_contra bad
    push Not at bad
    obtain ⟨ne,left,right⟩ := bad
    let probe (q : Q) := if q = x then some false else if q = y then some true else none
    have rest : ∀ q, q ≠ x → q ≠ y → probe q = none :=
      fun q nx ny => by simp [probe,nx,ny]
    have support {q : Q} {v : Bool} (success : probe q = some v) : q = x ∨ q = y := by
      by_contra missing
      rw [rest q (fun e => missing (.inl e)) (fun e => missing (.inr e))] at success
      contradiction
    have sound : respects agree probe id := by
      intro i j a b edge yes other
      have same : i = j := by
        rcases support yes with rfl | rfl <;> rcases support other with rfl | rfl
        · rfl
        · exact (left edge).elim
        · exact (right edge).elim
        · rfl
      subst j
      exact Option.some.inj (yes.symm.trans other)
    have one := first.chooses false (show probe x = some false by simp [probe]) rest
    have two := second.chooses true (show probe y = some true by simp [probe,ne.symm])
      (fun q hy hx => rest q hx hy)
    obtain ⟨b,equal,read⟩ := all probe sound one
    exact Bool.false_ne_true (read.trans (Option.some.inj (equal.symm.trans two)))

end Mettapedia.Machines.DecisionOrder
