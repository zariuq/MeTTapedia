module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementCombine
public import Mettapedia.GSLT.Compilation.Correctness.DerivedIndependentUnits

/-!
# Conservation of positive receipts

Lift a keyed block reader into the language with explicit conversion
commands. Replaying a list of the original keys emits exactly the
original firing words and creates no comparison commands.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Ordered.Native.Copying.Converting (Proof)

variable {A B C : Stage} {f g : Pattern → Pattern}

namespace Lift

open Prefixes Independent
open Independent.Reader (Sends)
open Online (Output)
open Live (word)

variable {κ : Type} {term : State A → State B} (r : Independent.Reader term κ)

def positive (e : Firing A) (b : Output term e) :
    Image ⟨B⟩ term (.fire e.val) where
  steps := (word b.val).map Command.fire
  checked := (fires ..).mpr (Live.reads b.val)
  quiet h := nomatch h

/-- A reader for nonempty blocks is unchanged on that domain.
A free-standing equation is outside this reader's language. -/
def reader : Movement.Reader ⟨A⟩ ⟨B⟩ κ where
  term := term
  read c k :=
    match c with
    | ⟨.convert ..,_⟩ => none
    | ⟨.fire e,h⟩ => (r ⟨e,h⟩ k).map (positive ⟨e,h⟩)

theorem one (x : Event) (h : Event.program A x) (k : κ) (ys : Word) :
    (∃ z, (reader r).read ⟨.fire x,h⟩ k = some z ∧ z.steps = ys) ↔
      ∃ b, r ⟨x,h⟩ k = some b ∧ (word b.val).map Command.fire = ys := by
  constructor
  · rintro ⟨z,ok,rfl⟩
    obtain ⟨b,step,eq⟩ := Option.map_eq_some_iff.mp ok
    cases eq
    exact ⟨_,step,rfl⟩
  · rintro ⟨b,step,rfl⟩
    exact ⟨_,Option.map_eq_some_iff.mpr ⟨_,step,rfl⟩,rfl⟩

def ticket (e : Firing A) : Ticket ⟨A⟩ := ⟨.fire e.val,e.property⟩

theorem printed (es : List (Firing A)) (ks : List κ) (zs : Word) :
    (∃ rows, (reader r).replay (es.map ticket) ks = some rows ∧ rows.flatten = zs) ↔
      ∃ ys, Sends r ks (es.map Subtype.val) ys ∧ ys.map Command.fire = zs := by
  induction es generalizing ks zs with
  | nil =>
    cases ks with
    | nil => simp [Movement.Reader.replay,Independent.Reader.empty,eq_comm]
    | cons k ks =>
      constructor
      · rintro ⟨_,hit,_⟩;contradiction
      · rintro ⟨_,hit,_⟩
        have := Independent.Reader.size r hit
        contradiction
  | cons e es ih =>
    cases ks with
    | nil => simp [Movement.Reader.replay,Independent.Reader.empty]
    | cons k ks =>
      constructor
      · rintro ⟨rows,hit,rfl⟩
        obtain ⟨d,written,more⟩ := Option.bind_eq_some_iff.mp hit
        obtain ⟨rs,rest,eq⟩ := Option.bind_eq_some_iff.mp more
        cases eq
        obtain ⟨b,step,how⟩ := (one r e.val e.property k _).mp ⟨_,written,rfl⟩
        obtain ⟨tail,done,whereAt⟩ := (ih ks rs.flatten).mp ⟨_,rest,rfl⟩
        exact ⟨_,(Independent.Reader.first ..).mpr ⟨e,b,_,_,step,rfl,rfl,done⟩,
          (List.map_append ..).trans (congrArg₂ List.append how whereAt)⟩
      · rintro ⟨ys,steps,rfl⟩
        obtain ⟨v,b,_,tail,hit,eq,rfl,more⟩ := (Independent.Reader.first ..).mp steps
        obtain ⟨same,rfl⟩ := List.cons.inj eq
        have selected : e = v := Subtype.ext same
        subst v
        obtain ⟨rs,rest,whereAt⟩ := (ih ks _).mpr ⟨tail,more,rfl⟩
        obtain ⟨d,hd,wordAt⟩ := (one r e.val e.property k _).mpr ⟨_,hit,rfl⟩
        exact ⟨d.steps::rs,Option.bind_eq_some_iff.mpr ⟨_,hd,
          Option.bind_eq_some_iff.mpr ⟨_,rest,rfl⟩⟩,(congrArg₂ List.append wordAt whereAt).trans
            (List.map_append ..).symm⟩

end Lift

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement
