module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedFramePhases

/-!
# Reconstruct the receiving path through each actual intermediate term

Read a fresh surrounding context from the current term and the chosen
copy's address. The next phase is fixed by the schedule. The last pass
checks adjacency and both endpoints, without searching for a redex.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)
open Mettapedia.GSLT.Control

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

namespace Origin

open Prefixes (authentic blockAt block_iff)

/-- A new position may require new proof trees for the exterior
conversions. No proof search is part of placement. -/
abbrev Evidence (B : Stage) := Context B → Event → Option Exterior

def direct (B : Stage) : Evidence B := fun _ _ => none

variable (guide : Stage.Guide B) (ns : List (List String)) (phase : List (Firing B))
    (proofs : Evidence B)

def eligible (ss : Context B) (e : Event) :=
  match proofs ss e with
  | none => accepts ss e
  | some h => verified ss (fun _ => h) e

theorem sound (ss : Context B) (e : Firing B) (ok : eligible proofs ss e.val) :
    Event.program B (frame ss e.val) := by
  unfold eligible at ok
  split at ok
  · exact checked ss e ok
  · exact certified ss _ e ok

def next (x : Pattern) (k : Step) : Option (Firing B) := do
  let e ← phase[k.2]?
  let ss ← locate guide k.1 ns x
  if ok : eligible proofs ss e.val then
    some ⟨_,sound proofs ss e ok⟩
  else none

/-- Position and phase both refer to the unmodified schedule, even
when several proof terms or resulting terms are equal. -/
def At (x : Pattern) (k : Step) (z : Event) :=
  ∃ e ss, phase[k.2]? = some e ∧ locate guide k.1 ns x = some ss ∧
    eligible proofs ss e.val ∧ z = frame ss e.val

theorem next_iff (x : Pattern) (k : Step) (z : Event) :
    (∃ h : Firing B, next guide ns phase proofs x k = some h ∧ h.val = z) ↔
      At guide ns phase proofs x k z := by
  constructor
  · rintro ⟨h,ok,rfl⟩
    obtain ⟨e,found,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨ss,current,hit⟩ := Option.bind_eq_some_iff.mp rest
    refine ⟨e,ss,found,current,?_⟩
    split at hit
    · cases hit;exact ⟨by assumption,rfl⟩
    contradiction
  · rintro ⟨e,ss,found,current,ok,rfl⟩
    refine ⟨⟨_,sound proofs ss e ok⟩,?_,rfl⟩
    simp only [next,found,bind,Option.bind_some,current,dite_eq_left ok]

def replay : Pattern → List Step → Option (List (Firing B))
  | _,[] => some []
  | x,k :: ks => do
    let h ← next guide ns phase proofs x k
    return h :: (← replay h.val.finish ks)

def Placed (k : Step) (z : Event) := At guide ns phase proofs z.start k z

theorem replay_iff (x y : Pattern) (ks : List Step) (es : List Event)
    (connected : Live.joined x y es) :
    (∃ us, replay guide ns phase proofs x ks = some us ∧ us.map Subtype.val = es) ↔
      List.Forall₂ (Placed guide ns phase proofs) ks es := by
  induction ks generalizing x es with
  | nil => cases es <;> simp [replay]
  | cons k ks ih =>
    cases es with
    | nil =>
      simp only [replay,bind,pure,Option.bind_eq_some_iff,Option.some.injEq]
      constructor
      · rintro ⟨_,⟨_,_,_,_,rfl⟩,eq⟩;contradiction
      · intro h;cases h
    | cons z zs =>
      obtain ⟨rfl,tail⟩ := connected
      rw [List.forall₂_cons]
      constructor
      · rintro ⟨_,run,eq⟩
        obtain ⟨h,hit,more⟩ := Option.bind_eq_some_iff.mp run
        obtain ⟨us,go,same⟩ := Option.bind_eq_some_iff.mp more
        cases same
        obtain ⟨rfl,ends⟩ := List.cons.inj eq
        exact ⟨(next_iff ..).mp ⟨_,hit,rfl⟩,(ih _ _ tail).mp ⟨_,go,ends⟩⟩
      · rintro ⟨one,rest⟩
        obtain ⟨h,hit,rfl⟩ := (next_iff ..).mpr one
        obtain ⟨us,go,rfl⟩ := (ih _ _ tail).mpr rest
        exact ⟨h::us,by simp only [replay,hit,bind,Option.bind_some,go];rfl,rfl⟩

def run (x y : State B) (ks : List Step) : Option (Block B x y) :=
  (replay guide ns phase proofs x ks).bind (blockAt x y)

theorem run_iff {x y : State B} (ks : List Step) (p : Block B x y) :
    run guide ns phase proofs x y ks = some p ↔
      List.Forall₂ (Placed guide ns phase proofs) ks (word p.val) := by
  refine Iff.trans ?_ (replay_iff guide ns phase proofs x y ks _ (Live.reads p.val).1)
  rw [run,Option.bind_eq_some_iff]
  exact exists_congr fun us => and_congr_right (fun _ => (block_iff us p).trans eq_comm)

end Origin

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames
