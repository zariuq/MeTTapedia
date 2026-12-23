module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedFrameStack
public import Mettapedia.GSLT.Compilation.Correctness.DerivedIndependentPost

/-!
# Complete receiving blocks at one nested address

The executable admission test checks every intermediate event.
A successful lift can be peeled back to the exact original checked
history. This is compatible with composition of enclosing positions
and retains the original option vector of a declaration interpreter.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)
open Mettapedia.GSLT.Control

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

open Prefixes Independent

variable (ss : Context A)

def restore : List Event → Option (List Event)
  | [] => some []
  | e :: es => do
    let x ← peel ss e
    return x :: (← restore es)

theorem restore_frame (es : List Event) (ok : es.all (accepts ss)) :
    restore ss (es.map (frame ss)) = some es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨front,more⟩ := Bool.and_eq_true_iff.mp ok
    rw [List.map_cons,restore,recover ss e front,ih more]
    rfl

section

variable (test : Event → Bool) (valid : ∀ e : Firing A, test e.val → Event.program A (frame ss e.val))

theorem image_with_iff (p q : History A) : imageOf (place ss test valid) p = some q ↔
    (word p.block.val).all test ∧ word q.block.val = (word p.block.val).map (frame ss) := by
  have move := image_with ss test valid p
  constructor
  · intro step
    rw [step,Option.map_some] at move
    split at move
    · exact ⟨by assumption,Option.some.inj move⟩
    contradiction
  · rintro ⟨ok,same⟩
    rw [ite_eq_left ok,← same] at move
    obtain ⟨b,hit,eq⟩ := Option.map_eq_some_iff.mp move
    exact hit.trans (congrArg some (same_history _ _ eq))

theorem domain_with (p : History A) :
    (∃ q, imageOf (place ss test valid) p = some q) ↔ (word p.block.val).all test := by
  rw [← Option.isSome_iff_exists]
  have ok := congrArg Option.isSome (image_with ss test valid p)
  rw [Option.isSome_map] at ok
  split at ok <;> simp_all

end

theorem image_iff (p q : History A) : imageOf (action ss) p = some q ↔
    (word p.block.val).all (accepts ss) ∧ word q.block.val = (word p.block.val).map (frame ss) :=
  image_with_iff ss _ (checked ss) p q

theorem domain (p : History A) :
    (∃ q, imageOf (action ss) p = some q) ↔ (word p.block.val).all (accepts ss) :=
  domain_with ss _ (checked ss) p

theorem undo (p q : History A) (hit : imageOf (action ss) p = some q) :
    restore ss (word q.block.val) = some (word p.block.val) := by
  obtain ⟨ok,how⟩ := (image_iff ..).mp hit
  rw [how,restore_frame ss _ ok]

theorem unique (p p' q : History A) (x : imageOf (action ss) p = some q)
    (y : imageOf (action ss) p' = some q) : p = p' :=
  same_history _ _ (Option.some.inj ((undo _ _ _ x).symm.trans (undo _ _ _ y)))

theorem receipt (m : Menu f) (places : Context B) (p : History A) (is : List ℕ)
    (q : History B) :
    (is,q) ∈ Menu.issue (Menu.after m (action places)) p ↔
      ∃ h, (is,h) ∈ Menu.issue m p ∧ (word h.block.val).all (accepts places) ∧
        word q.block.val = (word h.block.val).map (frame places) := by
  simp only [Menu.receipt,image_iff]

theorem certify (m : Menu f) (places : Context B) {p : History A} {is : List ℕ}
    {q : History B} (hit : Menu.verify (Menu.after m (action places)) p is q) :
    ∃ h, Menu.verify m p is h ∧ restore places (word q.block.val) = some (word h.block.val) := by
  obtain ⟨h,old,new⟩ := (Menu.receipt ..).mp ((Menu.verify_iff ..).mp hit)
  exact ⟨h,(Menu.verify_iff ..).mpr old,undo _ _ _ new⟩

theorem same_length {p q : History A} (hit : imageOf (action ss) p = some q) :
    q.block.val.pathLength _ = p.block.val.pathLength _ := by
  have count := congrArg List.length ((image_iff ..).mp hit).2
  simp only [word,List.length_map,sites_length] at count
  exact count

theorem append (tt : Context A) (p : History A) :
    imageOf (action (ss ++ tt)) p = (imageOf (action tt) p).bind (imageOf (action ss)) := by
  have when (e : Event) : accepts (ss ++ tt) e = (accepts tt e && accepts ss (frame tt e)) := by
    induction ss with
    | nil => simp [accepts]
    | cons s ss ih => simp only [List.cons_append,accepts,ih,frame,List.foldr_append,Bool.and_assoc]
  have composed (es : List Event) :
      es.all (accepts (ss ++ tt)) =
      (es.all (accepts tt) && (es.map (frame tt)).all (accepts ss)) := by
    induction es with
    | nil => rfl
    | cons e es ih => rw [List.all_cons,when,ih,List.all_cons,List.map_cons,List.all_cons];grind
  have how (es : List Event) :
      es.map (frame (ss ++ tt)) = (es.map (frame tt)).map (frame ss) := by
    simp [frame,List.map_map,Function.comp_def,List.foldr_append]
  apply Option.ext
  intro q
  rw [image_iff,composed,how,Bool.and_eq_true,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨⟨a,b⟩,eq⟩
    obtain ⟨h,hit⟩ := (domain tt p).mpr a
    have same := ((image_iff ..).mp hit).2
    exact ⟨h,hit,(image_iff ..).mpr (by rw [same];exact ⟨b,eq⟩)⟩
  · rintro ⟨h,left,right⟩
    obtain ⟨a,same⟩ := (image_iff ..).mp left
    obtain ⟨b,eq⟩ := (image_iff ..).mp right
    rw [← same]
    exact ⟨⟨a,b⟩,eq⟩

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames
