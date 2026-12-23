module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementScripts

/-!
# A key for every submitted command

An answer consists of a list of blocks. A successful empty block takes
one key and has a definite position in that list. A refusal returns no
list. Concatenation is performed only after all choices have succeeded.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Ordered.Native.Copying.Converting (Proof)

variable {A B C : Stage} {f g : Pattern → Pattern}

abbrev Ticket (X : Object) := {c : Command // c.valid X.stage}
structure Image (Y : Object) (f : Pattern → Pattern) (c : Command) where
  steps : Word
  checked : Checked Y.stage (f c.first) (f c.last) steps
  quiet : c.event = none → Silent steps

/-- The nonempty input is a single checked command. Its key is the
client's choice of evidence for its image. -/
structure Reader (X Y : Object) (κ : Type) where
  term : Pattern → Pattern
  read : (c : Ticket X) → κ → Option (Image Y term c.val)

variable {X Y Z : Object} {κ ι : Type}

namespace Reader

variable (r : Reader X Y κ)

def view : Map X Y where
  term := r.term
  sends c ys := ∃ (h : c.valid X.stage), ∃ k b, r.read ⟨c,h⟩ k = some b ∧ b.steps = ys
  source := by rintro c _ ⟨h,_⟩;exact h
  image := by rintro c _ ⟨_,_,b,_,rfl⟩;exact b.checked
  quiet := by rintro c _ ⟨_,_,b,_,rfl⟩;exact b.quiet

def replay : List (Ticket X) → List κ → Option (List Word)
  | [],[] => some []
  | c::cs,k::ks => do
    let image ← r.read c k
    return image.steps :: (← replay cs ks)
  | _,_ => none

theorem sound {xs : List (Ticket X)} {ks : List κ} {bs : List Word}
    (hit : r.replay xs ks = some bs) :
    List.Forall₂ r.view.sends (xs.map Subtype.val) bs ∧ ks.length = xs.length := by
  induction xs generalizing ks bs with
  | nil => cases ks <;> cases hit;exact ⟨.nil,rfl⟩
  | cons c cs ih =>
    cases ks with
    | nil => contradiction
    | cons k ks =>
      obtain ⟨b,one,rest⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨tail,more,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      obtain ⟨valid,count⟩ := ih more
      exact ⟨.cons ⟨c.property,k,b,one,rfl⟩ valid,congrArg Nat.succ count⟩

theorem complete {xs : List (Ticket X)} {bs : List Word}
    (yes : List.Forall₂ r.view.sends (xs.map Subtype.val) bs) :
    ∃ ks, r.replay xs ks = some bs := by
  induction xs generalizing bs with
  | nil =>
    simp only [List.map_nil] at yes
    cases yes
    exact ⟨[],rfl⟩
  | cons c cs ih =>
    rw [List.map_cons] at yes
    cases yes with
    | cons first tail =>
      obtain ⟨_,k,b,hit,rfl⟩ := first
      obtain ⟨ks,more⟩ := ih tail
      exact ⟨k::ks,Option.bind_eq_some_iff.mpr ⟨_,hit,
        Option.bind_eq_some_iff.mpr ⟨_,more,rfl⟩⟩⟩

def inputs (p : Path X.stage) : List (Ticket X) :=
  p.steps.attach.map fun c => ⟨c.val,p.checked.2 c.val c.property⟩

theorem supplied (p : Path X.stage) : (inputs (X := X) p).map Subtype.val = p.steps := by
  simp [inputs,Function.comp_def]

theorem justified {p : Path X.stage} {ks : List κ} {bs : List Word}
    (hit : r.replay (inputs p) ks = some bs) :
    r.view.along p.steps bs.flatten := by
  have yes := (r.sound hit).1
  rw [supplied] at yes
  exact (Translation.factor _ _ _).mpr ⟨_,yes,rfl⟩

def result (p : Path X.stage) (ks : List κ) : Option (Path Y.stage) :=
  (r.replay (inputs p) ks).pmap (fun bs hit =>
    ⟨_,_,bs.flatten,r.view.run p.checked (r.justified hit)⟩) (fun _ h => h)

theorem returned (p : Path X.stage) (ks : List κ) (q : Path Y.stage) :
    r.result p ks = some q ↔ q.start = r.term p.start ∧ q.finish = r.term p.finish ∧
      ∃ bs, r.replay (inputs p) ks = some bs ∧ bs.flatten = q.steps := by
  rw [result,Option.pmap_eq_some_iff]
  constructor
  · rintro ⟨bs,_,hit,rfl⟩
    exact ⟨rfl,rfl,_,hit,rfl⟩
  · rintro ⟨first,last,bs,hit,eq⟩
    exact ⟨bs,hit,hit,Path.ext first last eq.symm⟩

theorem exact (p : Path X.stage) (q : Path Y.stage) :
    (∃ ks, r.result p ks = some q) ↔ r.view.carries p q := by
  constructor
  · rintro ⟨ks,run⟩
    obtain ⟨first,last,bs,hit,same⟩ := (r.returned ..).mp run
    exact ⟨first,last,same ▸ r.justified hit⟩
  · rintro ⟨first,last,ok⟩
    obtain ⟨bs,yes,eq⟩ := (Translation.factor _ _ _).mp ok
    rw [← supplied (X := X) p] at yes
    obtain ⟨ks,hit⟩ := r.complete yes
    exact ⟨_,(r.returned ..).mpr ⟨first,last,bs,hit,eq⟩⟩

end Reader

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement
