module

public import Mettapedia.Languages.Lean.Spec.NestedSpellingDemand

/-!
# Computing the spelling summary before constructing a recursor

A telescope, a list of applications and a sequence of nested family
specializations only combine observations already present at their
inputs. The exception to simple union is the annotation at the head
of a consumed domain. It can discard an argument. An outer metadata
wrapper stops that operation and remains observable.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested.Spelling

open InductDecl

namespace Term

open Lean4Lean (VLevel)

variable (a : Bool)

theorem note_level (t : Term) (ls : List VLevel) :
    (t.instL ls).noted a = t.noted a := map_clear _ _ _ (by intros; rfl) _ _

theorem note_vars (k n : Nat) : (bvarsFrom k n).any (noted a) = false := by
  induction n <;> simp [bvarsFrom, noted, *]

theorem note_args (t : Term) (xs : List Term) :
    (t.appN xs).noted a = (t.noted a || xs.any (noted a)) := by
  induction xs generalizing t <;> simp [appN, noted, *, Bool.or_assoc]

theorem note_prod (xs : List Term) (t : Term) :
    (forallTel xs t).noted a = (xs.any (noted a) || t.noted a) := by
  induction xs <;> simp [forallTel, noted, *, Bool.or_assoc]

theorem note_lam (xs : List Term) (t : Term) :
    (lamTel xs t).noted a = (xs.any (noted a) || t.noted a) := by
  induction xs <;> simp [lamTel, noted, *, Bool.or_assoc]

theorem note_liftTel (n k : Nat) (xs : List Term) :
    (liftTel n k xs).any (noted a) = xs.any (noted a) := by
  induction xs generalizing k <;> simp [liftTel, lift_clear, *]

theorem note_indep (k : Nat) (xs : List Term) :
    (indepTel k xs).any (noted a) = xs.any (noted a) := by
  induction xs generalizing k <;> simp [indepTel, lift_clear, *]

/-- Every surviving mark had an input occurrence. -/
theorem note_consume (t : Term) (empty : t.noted a = false) :
    t.consume.noted a = false := by
  induction t using consume.induct
  case case1 n ls x y yes ih | case3 n ls x yes ih =>
    rw [consume, ite_eq_left yes]
    apply ih
    simp only [noted, Bool.or_eq_false_iff] at empty
    grind
  case case2 n ls x y no | case4 n ls x no => rw [consume, ite_eq_right no]; exact empty
  case case5 t h g => rw [consume.eq_3 t h g]; exact empty

end Term

namespace Record.Plan

open Term (noted note_lam note_prod note_liftTel note_indep note_args note_vars
  note_level lift_clear)

variable (p : Plan) (a : Bool)

/-- Only a copied family reads the stored argument list at this index. -/
def noteStored (j : Nat) : Bool :=
  if (p.block.containerOf j).isSome then (p.stored j).any (noted a) else false

theorem applied_note (j k : Nat) (ctor : Option _root_.Lean.Name) (args : List Term) :
    (applied p.block p.stored j k ctor args).noted a =
      (p.noteStored a j || args.any (noted a)) := by
  unfold applied noteStored
  cases p.block.containerOf j <;> simp [note_args, noted, note_vars, lift_clear, Function.comp_def]

theorem level_note (t : Term) : (p.level t).noted a = t.noted a := note_level ..

theorem sites_note (xs : List Term) :
    (p.localTypes xs).any (noted a) = (domains xs).any (noted a) := by
  simp [localTypes, Function.comp_def, level_note]

theorem head_note (j k : Nat) : (p.head j k).noted a = false := by
  simp [head, note_args, noted, note_vars]

def noteMotive (j : Nat) : Bool :=
  (domains (p.sites.indices j)).any (noted a) || p.noteStored a j

theorem motive_note (j : Nat) : (p.motive j).noted a = p.noteMotive a j := by
  simp only [motive, noteMotive, note_prod, sites_note, noted, level_note, applied_note, note_vars]
  split <;> simp [noted]

def noteRecursive (j : Nat) (c : Constructor) (r : RecursiveField) : Bool :=
  (domains (p.sites.hypotheses j c.name r.1)).any (noted a) ||
    (p.sites.targets j c.name r.1).any (noted a)

/-- The induction hypothesis and the generated call have the same
source of marks even though their binder kinds and shifts differ. -/
theorem recursive_note (j : Nat) (c : Constructor) (call : Bool) (r : RecursiveField) :
    (p.recursive j c call r).noted a = p.noteRecursive a j c r := by
  cases call <;>
    simp [recursive, noteRecursive, note_lam, note_prod, note_liftTel, sites_note, note_args,
      noted, note_vars, lift_clear, head_note, level_note, Function.comp_def]

def noteMinor (j : Nat) (c : Constructor) : Bool :=
  (domains (p.sites.fields j c.name)).any (noted a) ||
    (recFields c.fields).any (p.noteRecursive a j c) ||
    (p.sites.result j c.name).any (noted a) || p.noteStored a j

theorem minor_note (j : Nat) (c : Constructor) :
    (p.minor j c).noted a = p.noteMinor a j c := by
  simp [minor, noteMinor, note_prod, note_liftTel, note_indep, sites_note, note_args,
    noted, note_vars, lift_clear, level_note, applied_note, recursive_note,
    Function.comp_def, Bool.or_assoc]

end Record.Plan

end Mettapedia.Languages.Lean.Spec.Nested.Spelling
