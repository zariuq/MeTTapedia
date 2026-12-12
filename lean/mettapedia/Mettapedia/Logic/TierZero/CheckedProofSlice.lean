module

public import Mettapedia.Logic.DerivationGraph

/-! # Removing unused rows from an accepted proof

The submitted mask may come from an external liveness pass. A kept row must
retain every parent, in order, and the requested root must survive. Full source
replay precedes selection, including any unused suffix. This boundary concerns
explicit edges; a format with implicit declaration effects must expose them
or independently check its reduced theory. -/

@[expose] public section
namespace Mettapedia.Logic.TierZero.CheckedProofSlice
open Mettapedia.Logic.DerivationGraph
universe u v w
variable {J : Type u} {W : Type v} {O : Type w}

abbrev Map := Array (Option Nat)

def relocate (ids : Map) : List Nat → Option (List Nat)
  | [] => some []
  | i :: ps => do return (← ids[i]?.join) :: (← relocate ids ps)

def emit (keep : Nat → Bool) (ids : Map) (next : Nat) :
    List (Node J W O) → Option (List (Node J W O) × Map)
  | [] => some ([],ids)
  | n :: ns =>
    if keep ids.size then
      (relocate ids n.parents).bind fun ps =>
        (emit keep (ids.push (some next)) (next+1) ns).bind fun (tail,finalIds) =>
          some ({n with parents := ps} :: tail,finalIds)
    else emit keep (ids.push none) next ns

structure Agrees (old new : Array J) (ids : Map) : Prop where
  width : old.size = ids.size
  finds : ∀ (i j : Nat), ids[i]? = some (some j) → ∃ x, old[i]? = some x ∧ new[j]? = some x

private theorem previous {xs : Array J} {i : Nat} {x : J} (h : xs[i]? = some x) (y : J) :
    (xs.push y)[i]? = some x := by
  have lt := (Array.getElem?_eq_some_iff.mp h).choose
  simp [Array.getElem?_push,Nat.ne_of_lt lt,h]

private theorem extend (a b : Array J) (ids : Map) (g : Agrees a b ids) (x : J) (retain : Bool) :
    Agrees (a.push x) (if retain then b.push x else b) (ids.push (if retain then some b.size else none)) := by
  constructor
  · simp [g.width]
  · intro i j h
    by_cases last : i = ids.size
    · subst i; cases retain <;> simp at h
      subst j
      exact ⟨x,by simp [← g.width],by simp⟩
    · have old : ids[i]? = some (some j) := by simpa [Array.getElem?_push,last] using h
      obtain ⟨v,left,right⟩ := g.finds i j old
      refine ⟨v,previous left x,?_⟩
      cases retain <;> simp [right,previous right x]

private theorem lookup (a b : Array J) (ids : Map) (g : Agrees a b ids) (ps : List Nat)
    {qs : List Nat} (ok : relocate ids ps = some qs) :
    lookupPremises b qs = lookupPremises a ps := by
  induction ps generalizing qs with
  | nil => cases ok; rfl
  | cons i ps ih =>
    cases h : ids[i]? with
    | none => simp [relocate,h,bind,Option.join] at ok
    | some target =>
      cases target with
      | none => simp [relocate,h,bind,Option.join] at ok
      | some j =>
        change (do let a ← ids[i]?.join; let rest ← relocate ids ps; pure (a::rest)) = some qs at ok
        obtain ⟨v,old,new⟩ := g.finds i j h
        cases tail : relocate ids ps with
        | none => simp [h,tail] at ok
        | some rest => simp [h,tail] at ok; subst qs; simp [lookupPremises,old,new,ih tail]

variable {r : List J → J → Prop} (I : Mettapedia.Logic.RuleWitness.{u,v} r)

theorem emitted (keep : Nat → Bool) (src : List (Node J I.W O)) (a b after : Array J)
    (ids : Map) (g : Agrees a b ids) (dst : List (Node J I.W O)) (finalIds : Map)
    (compiled : emit keep ids b.size src = some (dst,finalIds))
    (licensed : replayFrom I a src = some after) :
    ∃ result, replayFrom I b dst = some result ∧ Agrees after result finalIds := by
  induction src generalizing a b ids dst with
  | nil =>
    cases compiled; cases licensed
    exact ⟨b,rfl,g⟩
  | cons n rest ih =>
    obtain ⟨_,head,tail⟩ := Option.bind_eq_some_iff.mp licensed
    obtain ⟨ps,found,checked,rfl⟩ := (Node.replay_eq_some_iff ..).mp head
    cases chosen : keep ids.size with
    | false =>
      apply ih (a.push n.conclusion) b _ (by simpa using extend a b ids g n.conclusion false) dst _ tail
      simpa [emit,chosen] using compiled
    | true =>
      simp only [emit,chosen,↓reduceIte] at compiled
      obtain ⟨qs,mapped,p⟩ := Option.bind_eq_some_iff.mp compiled
      obtain ⟨⟨rows,m⟩,built,h⟩ := Option.bind_eq_some_iff.mp p
      cases h
      have agrees := extend a b ids g n.conclusion true
      obtain ⟨endCache,run,ok⟩ := ih (a.push n.conclusion) (b.push n.conclusion) _ (by simpa using agrees)
        rows (by simpa using built) tail
      have ref := (lookup a b ids g n.parents mapped).trans found
      exact ⟨endCache,by simpa [replayFrom,Node.replay,ref,checked,Option.bind] using run,ok⟩

def slice (keep : Nat → Bool) (src : List (Node J I.W O)) (root : Nat) :
    Option (List (Node J I.W O) × Nat) :=
  (replayFrom I #[] src).bind fun cache =>
    cache[root]?.bind fun _ =>
      (emit keep #[] 0 src).bind fun (rows,m) =>
        m[root]?.join.bind fun r => some (rows,r)

theorem checked (keep : Nat → Bool) (src : List (Node J I.W O)) (root : Nat) (dst : List (Node J I.W O)) (k : Nat)
    (returned : slice I keep src root = some (dst,k)) :
    ∃ full small j, replayFrom I #[] src = some full ∧ replayFrom I #[] dst = some small ∧
      full[root]? = some j ∧ small[k]? = some j := by
  unfold slice at returned
  obtain ⟨full,accepted,h⟩ := Option.bind_eq_some_iff.mp returned
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨rows,ids⟩,built,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t,slot,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  obtain ⟨small,verified,agree⟩ := emitted I keep src #[] #[] full #[] ⟨rfl,by simp⟩ dst ids built accepted
  cases ind : ids[root]? with
  | none => simp [ind] at slot
  | some addr =>
    have actual : addr = some k := by simpa [ind] using slot
    obtain ⟨j,l,r⟩ := agree.finds root k (by simpa [actual] using ind)
    exact ⟨full,small,j,accepted,verified,l,r⟩

#print axioms checked
end Mettapedia.Logic.TierZero.CheckedProofSlice
