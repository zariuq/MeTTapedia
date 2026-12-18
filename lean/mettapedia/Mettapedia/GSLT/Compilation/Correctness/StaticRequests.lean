module

public import Mettapedia.GSLT.Compilation.Correctness.ScopedPatterns

/-!
# Requests already determined by a scoped template

A successful evaluation with no values supplied cannot depend on a
subsequent assignment. This applies under binders, to collection tails
and to explicit substitution. The calculation uses the same writer
as the executable instructions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ScopedPatterns

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match

variable {α : Type}

def Writer.empty : Writer α := ⟨fun _ => none,fun _ _ => none⟩

/-- Extending a partial assignment preserves the values of all templates
that were defined. A collection rest is also an assignment site. -/
structure Writer.Extends (u v : Writer α) : Prop where
  value : ∀ i p, u.value i = some p → v.value i = some p
  rest : ∀ k i xs, u.rest k i = some xs → v.rest k i = some xs

theorem Writer.initial (v : Writer α) : Writer.Extends .empty v :=
  ⟨by intros; contradiction,by intros; contradiction⟩

namespace Writer.Extends
variable {u v : Writer α} (extends_ : u.Extends v)

include extends_ in
theorem suffix {k i xs} (ok : u.suffix k i = some xs) :
    v.suffix k i = some xs := by
  cases i with
  | none => exact ok
  | some i => exact extends_.rest k i _ ok

mutual
theorem term (keep : u.Extends v) (p : Template α) {x : Pattern} (ok : build u p = some x) :
    build v p = some x := by
  cases p with
  | unknown i => exact keep.value _ _ ok
  | bound => exact ok
  | node c fields =>
    rw [build] at ok ⊢
    obtain ⟨ys,h,rfl⟩ := Option.map_eq_some_iff.mp ok
    rw [terms keep fields h]; rfl
  | bind name t =>
    rw [build] at ok ⊢
    obtain ⟨y,h,rfl⟩ := Option.map_eq_some_iff.mp ok
    rw [term keep t h]; rfl
  | bindMany n names t =>
    rw [build] at ok ⊢
    obtain ⟨y,h,rfl⟩ := Option.map_eq_some_iff.mp ok
    rw [term keep t h]; rfl
  | openAt body arg =>
    rw [build] at ok ⊢
    obtain ⟨x,h,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨y,g,ok⟩ := Option.bind_eq_some_iff.mp ok
    rw [term keep arg h,term keep body g]
    exact ok
  | carrier k fields rest =>
    rw [build] at ok ⊢
    obtain ⟨ys,h,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨zs,g,ok⟩ := Option.bind_eq_some_iff.mp ok
    rw [terms keep fields h,keep.suffix g]
    exact ok
termination_by structural p

theorem terms (keep : u.Extends v) (ts : List (Template α)) {xs : List Pattern} (ok : buildList u ts = some xs) :
    buildList v ts = some xs := by
  cases ts with
  | nil => exact ok
  | cons p ps =>
    rw [buildList] at ok ⊢
    obtain ⟨x,h,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨ys,g,rfl⟩ := Option.map_eq_some_iff.mp rest
    rw [term keep p h,terms keep ps g]; rfl
termination_by structural ts
end
end Writer.Extends

/-- Literal subjects have their own binding convention. Schematic
requests use the two template cases. -/
def Subject.fixed : Subject → Option Pattern
  | .captured p => build .empty p
  | .scoped p => build .empty p
  | .literal _ => none

theorem Subject.unchanged {s : Subject} {x} (known : s.fixed = some x) (bs : Bindings) :
    s.offer bs = some x := by
  cases s with
  | literal => contradiction
  | captured p => exact (Writer.initial (useBindings bs)).term p known
  | «scoped» p => exact (Writer.initial (supply bs)).term p known

theorem fixed_request {f : Frame} {d : Nat} {s x y : Pattern} {before after : Bindings}
    (known : (request .schematic f d s).fixed = some x)
    (sent : Inputs.schematic.request? f before d s after = some y) : x = y := by
  obtain ⟨bs,_,made⟩ := Option.bind_eq_some_iff.mp sent
  exact Option.some.inj ((Subject.unchanged known bs).symm.trans
    ((request_exact .schematic f d s bs).trans made))

#print axioms Writer.Extends.term
#print axioms fixed_request

end Mettapedia.GSLT.Compilation.Correctness.ScopedPatterns

namespace Mettapedia.GSLT.Compilation.Correctness.RequestFormation

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep

def fixed (f : Frame) (p : Premise) : Option Pattern := do
  let pair ← stepEndpoints p
  if Inputs.schematic.level f p = 0 then
    (ScopedPatterns.request .schematic f 0 pair.1).fixed
  else none

/-- The order here is also the order of the call ports. -/
def requests : Frame → List Premise → List (Option Pattern)
  | _, [] => []
  | f,p::ps => fixed f p :: requests (Inputs.schematic.next f) ps

def inputs (r : RewriteRule) := requests (Inputs.schematic.start r) r.premises

end Mettapedia.GSLT.Compilation.Correctness.RequestFormation
