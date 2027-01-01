module

public import Mettapedia.Languages.Lean.Spec.NestedSpellingRecordAnnotations
public import Mettapedia.Languages.Lean.Spec.NestedSpellingProjection

/-!
# Restoring the written prefix of a copied family

A row is identified by its ordinal in the book. Its ordinary container
can coincide with another row's container after erasure. Restoring by
ordinal keeps both prefixes, including on constructors of the copy.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested.Spelling

open _root_.Lean (Name)
open Lean4Lean (VLevel)

def Book.arguments (b : Book) (start j : Nat) : List Term :=
  if j < start then []
  else (b.entries[j-start]?.map Entry.written).getD []

theorem Book.compare_arguments (b : Book) (v : Revision) (start j : Nat) :
    (b.compareAs v).arguments start j = (b.arguments start j).map (Term.compareAs v) := by
  simp only [arguments,compareAs,List.getElem?_map]
  split
  · rfl
  · cases b.entries[j-start]? <;> rfl

/-- Only the prefix of a copied family is supplied by discovery.
The original families use the common parameter variables. -/
def Prefixes (d : InductDecl) (stored : Nat → List Term) : Prop :=
  ∀ ⦃j C⦄, d.containerOf j = some C → (stored j).map Term.erase = C.args

variable {input : Input} {E : Env} {src : InductDecl} {fuel : Nat} {b : Batch}
    {ext : Bool} {safety : _root_.Lean.DefinitionSafety} {eqL : List Equation}
    {pg : ProjGuardPolicy} {p : Expansion} {d : InductDecl}
    {stored : Nat → List Term}

theorem Realized.copy_at (done : Realized input E src fuel ext safety eqL pg p b)
    {j : Nat} {C : Container} (copy : (restore p).containerOf j = some C) :
    ∃ row, b.book.entries[j-p.originals]? = some row ∧
      row.request.container = C ∧ b.book.arguments p.originals j = row.written := by
  have inside : j < (restore p).ntypes := by
    apply Nat.lt_of_not_ge
    intro outside
    rw [InductDecl.containerOf,List.getElem?_eq_none outside] at copy
    contradiction
  rw [ntypes] at inside
  rw [container p inside] at copy
  obtain ⟨selected,read,rfl⟩ := Option.map_eq_some_iff.mp copy
  rw [Expansion.copyAt] at read
  split at read
  · contradiction
  rename_i later
  have same : p.copies.map Copy.container =
      b.book.entries.map (fun entry => entry.request.container) := by
    rw [done.copies,List.map_map]
    exact done.toPrepared.keys
  have atCopy := congrArg (fun xs => xs[j-p.originals]?) same
  simp only [List.getElem?_map,read,Option.map_some] at atCopy
  obtain ⟨entry,atRow,hit⟩ := Option.map_eq_some_iff.mp atCopy.symm
  exact ⟨entry,atRow,hit,by simp [Book.arguments,later,atRow]⟩

theorem Realized.prefixes (done : Realized input E src fuel ext safety eqL pg p b) :
    Prefixes (restore p) (b.book.arguments p.originals) := by
  intro j C copy
  obtain ⟨entry,atRow,rfl,selected⟩ := done.copy_at copy
  rw [selected,← done.toPrepared.valid.paired entry (List.mem_of_getElem? atRow)]

namespace Record

def applied (d : InductDecl) (stored : Nat → List Term) (j k : Nat)
    (ctor : Option Name) (args : List Term) : Term :=
  match d.containerOf j with
  | none => Term.appN (.const (ctor.getD (d.typeName j)) (VLevel.params d.uvars))
      (Term.bvarsFrom k d.nparams ++ args)
  | some C => Term.appN (.const (ctor.getD C.name) C.levels)
      ((stored j).map (·.liftN k) ++ args)

theorem compare_applied (v : Revision) (j k : Nat) (ctor : Option Name) (args : List Term) :
    (applied d stored j k ctor args).compareAs v =
      applied d (fun i => (stored i).map (Term.compareAs v))
        j k ctor (args.map (Term.compareAs v)) := by
  unfold applied
  cases d.containerOf j <;> simp [Term.compare_appN,Term.compareAs,Term.compare_vars,
    Term.compare_lift,Function.comp_def]

theorem erase_type (ok : Prefixes d stored) (j k : Nat) (args : List Term) :
    (applied d stored j k none args).erase = d.typeApp j k (args.map Term.erase) := by
  unfold applied InductDecl.typeApp
  cases c : d.containerOf j with
  | none => simp [Term.appN_erase,Term.erase,Term.erase_vars]
  | some C =>
    simp [← ok c,Term.appN_erase,Term.erase,Function.comp_def,Term.erase_lift]

theorem erase_ctor (ok : Prefixes d stored) (j k : Nat) (c : Constructor) (args : List Term) :
    (applied d stored j k (some c.name) args).erase = d.ctorApp j c k (args.map Term.erase) := by
  unfold applied InductDecl.ctorApp
  cases h : d.containerOf j with
  | none => simp [Term.appN_erase,Term.erase,Term.erase_vars]
  | some C =>
    simp [← ok h,Term.appN_erase,Term.erase,Function.comp_def,Term.erase_lift]

end Record
end Mettapedia.Languages.Lean.Spec.Nested.Spelling
