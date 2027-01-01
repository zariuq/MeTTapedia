module

public import Mettapedia.Languages.Lean.Spec.NestedSpellingRepresentativeWalk
public import Mettapedia.Languages.Lean.Spec.Versions.Recursors

/-!
# The comparison used for a public recursor

A discovery key may retain a binder's name and kind. Comparing a
generated record always forgets those labels, including on the newer
release. This leaves metadata nodes, their available contents and
the non-dependence bit of each let in their original positions.
Computation forgets those distinctions as well.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested.Spelling

open _root_.Lean (Name)
open Lean4Lean (VLevel)

namespace Term

/-- Alpha equality of records uses the label-insensitive comparison
on every release. The input medium has already determined which
metadata entries are available. -/
def alpha := compareAs .v436

theorem alpha_erase (t : Term) : t.alpha.erase = t.erase := compare_erase _ _

theorem alpha_compare (v : Revision) (t : Term) :
    (t.compareAs v).alpha = t.alpha := by
  induction t <;> simp [alpha,compareAs,retainLabel] at * <;> simp_all

theorem alpha_iff {t u : Term} :
    t.alpha = u.alpha ↔ t.erase = u.erase ∧ t.alpha.marks = u.alpha.marks := by
  constructor
  · intro h
    exact ⟨by rw [← alpha_erase t,h,alpha_erase],congrArg marks h⟩
  · rintro ⟨plain,same⟩
    exact ext (by rw [alpha_erase,alpha_erase,plain]) same

theorem compare_map (v : Revision) (levels : VLevel → VLevel) (f : Nat → Nat → Term)
    (k : Nat) (t : Term) :
    (map levels f k t).compareAs v =
      map levels (fun i j => (f i j).compareAs v) k (t.compareAs v) := by
  induction t generalizing k <;> simp [map,compareAs, *]

theorem compare_inst (v : Revision) (t a : Term) (k : Nat) :
    (t.inst a k).compareAs v = (t.compareAs v).inst (a.compareAs v) k := by
  rw [inst,compare_map,inst]
  congr 1
  funext i j
  split
  · rfl
  · split
    · exact compare_lift ..
    · rfl

theorem compare_subst (v : Revision) (t : Term) (xs : List Term) :
    (t.substArgs xs).compareAs v = (t.compareAs v).substArgs (xs.map (compareAs v)) := by
  induction xs generalizing t with
  | nil => rfl
  | cons a xs ih => rw [substArgs,ih,compare_inst,List.map_cons,substArgs,List.length_map]

theorem compare_open (v : Revision) (t : Term) (n : Nat) :
    openBody n (t.compareAs v) = (openBody n t).map (compareAs v) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    cases t <;> try rfl
    exact ih _

theorem compare_specialize (v : Revision) (ls : List VLevel) (xs : List Term) (t : Term) :
    specialize ls (xs.map (compareAs v)) (t.compareAs v) =
      (specialize ls xs t).map (compareAs v) := by
  have move : (t.instLK ls).compareAs v = (t.compareAs v).instLK ls := by
    rw [instLK,compare_map]
    rfl
  simp only [specialize,List.length_map,← move,compare_open,Option.map_map,
    Function.comp_def,compare_subst]

/-- In a recursor the family parameters are renamed to their new
universe positions. This is the ordinary level action in the public
record generator. Installed signatures use instLK at specialization. -/
def instL (t : Term) (ls : List VLevel) :=
  map (VLevel.inst ls) (fun _ i => .bvar i) 0 t

theorem erase_instL (t : Term) (ls : List VLevel) :
    (t.instL ls).erase = t.erase.instL ls := by
  suffices ∀ k, (map (VLevel.inst ls) (fun _ i => .bvar i) k t).erase =
      t.erase.instL ls from this 0
  intro k
  induction t generalizing k <;> simp [map,erase,Expr.instL, *]

theorem compare_instL (v : Revision) (t : Term) (ls : List VLevel) :
    (t.instL ls).compareAs v = (t.compareAs v).instL ls := by
  rw [instL,compare_map]
  rfl

theorem compare_appN (v : Revision) (t : Term) (args : List Term) :
    (t.appN args).compareAs v = (t.compareAs v).appN (args.map (compareAs v)) := by
  induction args generalizing t with
  | nil => rfl
  | cons a xs ih => rw [appN,ih,List.map_cons,appN,compareAs]

end Term

theorem same_read (v : Revision) (m : Medium) (us : List Name)
    (k : Nat) (e : _root_.Lean.Expr) :
    (read ⟨v,m⟩ us k e).map Term.alpha = read ⟨.v436,m⟩ us k e := by
  rw [← read_comparison v,← read_comparison .v436,Option.map_map]
  simp only [Function.comp_def,Term.alpha_compare]
  rfl

theorem key_refines (v : Revision) {a b : Key} (equal : a.compareAs v = b.compareAs v) :
    a.compareAs .v436 = b.compareAs .v436 := by
  have forget (k : Key) : (k.compareAs v).compareAs .v436 = k.compareAs .v436 := by
    have move := Term.alpha_compare v
    unfold Term.alpha at move
    simp [Key.compareAs,Function.comp_def,move]
  rw [← forget a,equal,forget]

end Mettapedia.Languages.Lean.Spec.Nested.Spelling
