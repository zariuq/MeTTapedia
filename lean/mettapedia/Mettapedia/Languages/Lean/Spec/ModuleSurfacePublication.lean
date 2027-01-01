module

public import Mettapedia.Languages.Lean.Spec.ModuleSurface
public import Mettapedia.Languages.Lean.Spec.Versions.Opacity

/-!
# When two callers can use one imported constant

An implementation supplies exactly one record for each name. A boundary
can replace a definition, theorem or opaque constant by its statement.
It cannot turn a private constructor into a public axiom. Once both
callers have established a right to the *same* provider record, a single
bit separates the possible views of that record for reduction.

This question concerns the actual observations of a reducer. The older
rule can request the proof of a theorem even where proof irrelevance
makes the typed judgments equivalent.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.ModuleSurface.Publication

open _root_.Lean (Name DefinitionSafety)
open Lean4Lean (VLevel)

/-- The client is permitted to quote the given provider record in
exactly this form. Permission to see the name is a separate premise. -/
inductive Presents : ConstInfo → ConstInfo → Prop where
  | full (c) : Presents c c
  | definition (n u t b s) :
      Presents (.defnInfo n u t b s) (header (.defnInfo n u t b s))
  | theoremBody (n u t b) :
      Presents (.thmInfo n u t b) (header (.thmInfo n u t b))
  | opaqueBody (n u t b unsafeFlag) :
      Presents (.opaqueInfo n u t b unsafeFlag) (header (.opaqueInfo n u t b unsafeFlag))

variable {r : Revision} {c x y : ConstInfo} {E F : Env} {n : Name}
  {U : Nat} {s : DefinitionSafety} {ls ls' : List VLevel}

theorem Presents.included (p : Presents c x) : x.ShownOf c := by
  cases p with
  | full => exact .all _
  | _ => exact shown _

theorem Presents.name (p : Presents c x) : x.name = c.name := by
  cases p <;> rfl

/-- Availability of a body for a head reduction, prior to checking
universe arguments, safety and the specific reduction demand. -/
def offers (r : Revision) : ConstInfo → Bool
  | .defnInfo .. => true
  | .thmInfo .. => decide (r = .v436)
  | _ => false

/-- The record as observed by constant lookup and the revision's
reduction rule. Keep the inductive and quotient records intact. -/
def exposed (r : Revision) : ConstInfo → ConstInfo
  | c@(.opaqueInfo ..) => header c
  | c@(.thmInfo ..) => match r with
    | .v436 => c
    | .v438 => header c
  | c => c

theorem offers_exposed (r : Revision) (x : ConstInfo) :
    (exposed r x).deltaValue?.isSome = offers r x := by
  cases x <;> cases r <;> rfl

theorem exposed_rename (r : Revision) (f : Name → Name) (x : ConstInfo) :
    exposed r (x.rename f) = (exposed r x).rename f := by
  cases x <;> cases r <;> rfl

theorem offers_rename (r : Revision) (f : Name → Name) (x : ConstInfo) :
    offers r (x.rename f) = offers r x := by
  cases x <;> rfl

theorem Presents.sufficient (a : Presents c x) (b : Presents c y)
    (same : offers r x = offers r y) : exposed r x = exposed r y := by
  cases a <;> cases b <;> cases r <;> first | rfl | contradiction

/-- The key loses no information and makes no redundant distinction
among the permitted observations of one record. -/
theorem exposes_iff (a : Presents c x) (b : Presents c y) :
    exposed r x = exposed r y ↔ offers r x = offers r y := by
  constructor
  · intro h
    rw [← offers_exposed, ← offers_exposed, h]
  · exact a.sufficient b

def surface (r : Revision) (e : Env) : Env :=
  { e with lookup := fun m => (e.lookup m).map (exposed r) }

theorem typing (r : Revision) (e : Env) :
    Check.constJ (surface r e) U s n ls ls' = Check.constJ e U s n ls ls' := by
  simp only [Check.constJ, surface]
  cases e.lookup n with
  | none => rfl
  | some i =>
    cases i with
    | opaqueInfo _ _ _ _ b => cases b <;> cases r <;> rfl
    | _ => cases r <;> rfl

theorem unfold (r : Revision) (e : Env) :
    Check.deltaJ (surface r e) U s n ls = r.unfoldAt e U s n ls := by
  unfold Revision.unfoldAt Check.deltaJ surface
  cases r <;> simp only [Revision.visible, Env.hideProofs] <;> cases e.lookup n with
  | none => rfl
  | some i => cases i <;> rfl

theorem same_reads (e : E.lookup n = some x) (f : F.lookup n = some y)
    (a : Presents c x) (b : Presents c y) (same : offers r x = offers r y) :
    Check.constJ E U s n ls ls' = Check.constJ F U s n ls ls' ∧
    r.unfoldAt E U s n ls = r.unfoldAt F U s n ls := by
  rw [← typing r E, ← typing r F, ← unfold, ← unfold]
  simp only [Check.constJ, Check.deltaJ, surface, e, f, Option.map_some, a.sufficient b same]
  exact ⟨trivial, trivial⟩

end Mettapedia.Languages.Lean.Spec.ModuleSurface.Publication
