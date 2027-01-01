module

public import Mettapedia.Languages.Lean.Spec.FieldUniverses
public import Mettapedia.Languages.Lean.Spec.Versions.PhaseFormation

/-!
# Reconstructing a well-formed family

The choice of field universes comes from the positive field derivations
in the header context. There is no assumption of unique typing, and the
sort of a field in the input record plays no part in this construction.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.FamilyReconstruction

open Lean4Lean (VLevel)
open Expr Revision.ConstructorTelescopes
open Revision (familyJ Theory)
open ConstructorEvidence (Fields Row External)
open ConstructorFormation (Pattern Indices Direct FieldArgs Unindexed)
open FieldUniverses
open FamilyAssignment (Source)

variable {t : Theory} {d : InductDecl} {k i : Nat} {Γ : List Expr}
    {fs : List Field} {us : List VLevel} {c : Constructor} (pick : Assignment)

theorem publicTypes (d : InductDecl) :
    PublicFormation.publicTypes (group pick d) =
      (PublicFormation.publicTypes d).map (member pick) := by
  rw [PublicFormation.publicTypes,originals,PublicFormation.publicTypes,List.map_take]
  rfl

theorem same (t : Theory) (d : InductDecl) :
    FamilyAssignment.headers t (group pick d) = FamilyAssignment.headers t d := by
  rw [FamilyAssignment.headers,headers,FamilyAssignment.headers]

theorem source (src : Source t d) : Source t (group pick d) := by
  refine ⟨src.current,⟨src.members.1,?_⟩,
    (originals pick d).trans (src.ordinary.trans (arity pick d).symm),?_,?_,?_,?_⟩
  · intro old ty mem
    rw [publicTypes] at mem
    obtain ⟨x,prior,rfl⟩ := List.mem_map.mp mem
    have formed := src.members.2 old x prior
    unfold Block.TypeWF at formed ⊢
    rw [d.container_of_take prior] at formed
    rw [level]
    rw [show (member pick x).container = none from (d.container_of_take prior : x.container = none)]
    exact formed
  · intro ty mem
    rw [publicTypes] at mem
    obtain ⟨x,prior,rfl⟩ := List.mem_map.mp mem
    exact src.transparent x prior
  · intro ty mem
    obtain ⟨x,prior,rfl⟩ := List.mem_map.mp mem
    exact src.levels x prior
  · rw [headers]; exact src.fresh
  · rw [headers]; exact src.distinct

theorem domain (d : InductDecl) (k : Nat) (f : Field) (u : VLevel) :
    canonical (group pick d) k {f with level := u} = canonical d k f := by
  simp only [canonical,application]

theorem unchanged (fs : List Field) : put fs [] = fs := by cases fs <;> rfl

theorem domains_put (d : InductDecl) (k : Nat) (fs : List Field) (us : List VLevel) :
    domains (group pick d) k (put fs us) = domains d k fs := by
  induction fs generalizing k us with
  | nil => rfl
  | cons f fs ih =>
    cases us with
    | nil =>
      change domains (group pick d) k (f::fs) = _
      rw [domains,domains,domain pick d k f f.level]
      exact congrArg (_ :: ·) (by simpa only [unchanged] using ih (k+1) [])
    | cons u us => rw [put,domains,domains,domain,ih]

theorem external (d : InductDecl) (f : Field) (u : VLevel)
    (outside : External d f) : External (group pick d) {f with level := u} := by
  simpa only [External,names,arity] using outside

theorem fields (formed : Fields t d k Γ fs us) :
    Fields t (group pick d) k Γ (put fs us) us := by
  induction formed with
  | empty => exact .empty
  | next wf ty bound clear tail ih =>
    rw [put]
    exact .next wf (by rw [domain]; exact ty) (by rw [level]; exact bound)
      (external pick _ _ _ clear) (by rw [domain]; exact ih)

theorem pattern (written : Pattern d c) : Pattern (group pick d) (annotate pick c) := by
  refine ⟨written.parameters,by rw [names]; exact written.earlier,?_⟩
  simpa only [Direct,annotate,domains_put,observed Field.type (fun _ _ => rfl),
    observed Field.dom (fun _ _ => rfl)] using written.direct


theorem arguments (us : List VLevel) (typed : ConstructorFormation.Arguments t d k Γ fs) :
    ConstructorFormation.Arguments t (group pick d) k Γ (put fs us) := by
  induction fs generalizing us Γ k with
  | nil => trivial
  | cons f fs ih =>
    rw [ConstructorFormation.Arguments] at typed
    have head (u : VLevel) : FieldArgs t (group pick d) k Γ {f with level := u} := by
      simpa only [FieldArgs,indices] using! typed.1
    cases us with
    | nil =>
      rw [unchanged]
      refine ⟨head f.level,?_⟩
      simpa only [unchanged] using ih [] typed.2
    | cons u us => rw [put]; exact ⟨head u,ih us typed.2⟩

theorem indexed (typed : Indices t d i c) : Indices t (group pick d) i (annotate pick c) := by
  refine ⟨arguments pick _ typed.inside,?_⟩
  simpa only [annotate,indices,observed Field.type (fun _ _ => rfl),
    FieldUniverses.length] using! typed.result

theorem row (given : Row t d i c (pick c)) :
    Row t (group pick d) i (annotate pick c) ((annotate pick c).fields.map Field.level) := by
  have levels : (annotate pick c).fields.map Field.level = pick c := recorded given.fields.size
  rw [levels]
  refine ⟨by rw [arity]; exact given.position,fields pick given.fields,?_,?_⟩
  · rw [names]; exact given.clean
  · simpa only [annotate,domains_put,application,FieldUniverses.length,level] using! given.output

variable {P : List VLevel → Prop}

/-- Two occurrences of identical constructor data can share a choice
of field levels. Only the result typing mentions the member number.
Retain any further restriction on the levels of a row while
choosing the annotations. A later feature test may need a sharper
bound than formation alone. -/
theorem select (ts : List (Nat × Constructor))
    (rows : ∀ p ∈ ts, ∃ levels, Row t d p.1 p.2 levels ∧ P levels) :
    ∃ choice : Assignment, ∀ p ∈ ts, Row t d p.1 p.2 (choice p.2) ∧ P (choice p.2) := by
  classical
  have available : ∀ c : Constructor, ∃ levels,
      (∃ i, (i,c) ∈ ts) → Fields t d 0 d.params.reverse c.fields levels ∧ P levels := by
    intro c
    by_cases some : ∃ i, (i,c) ∈ ts
    · obtain ⟨i,mem⟩ := some
      obtain ⟨us,typed,bound⟩ := rows (i,c) mem
      exact ⟨us,fun _ => ⟨typed.fields,bound⟩⟩
    · exact ⟨[],fun there => (some there).elim⟩
  refine ⟨fun c => (available c).choose,?_⟩
  rintro ⟨i,c⟩ member
  obtain ⟨_,typed,_⟩ := rows (i,c) member
  obtain ⟨fields,bound⟩ := (available c).choose_spec ⟨i,member⟩
  exact ⟨⟨typed.position,fields,typed.clean,typed.output⟩,bound⟩


/-- The inferred block satisfies the reference formation and layout
judgments, with precisely the original type former and constructor
records. A recursor or an elimination permit needs its own proof. -/
theorem formation (src : Source t d) (nonempty : 0 < d.norig)
    (rows : ∀ p ∈ d.ctors, ∃ levels, Row (FamilyAssignment.headers t d) d p.1 p.2 levels ∧ P levels)
    (written : ∀ p ∈ d.ctors, Pattern d p.2)
    (typed : ∀ p ∈ d.ctors, Indices (FamilyAssignment.headers t d) d p.1 p.2) :
    ∃ choice : Assignment,
      (∀ p ∈ d.ctors, (choice p.2).length = p.2.fields.length ∧ P (choice p.2)) ∧
      ∀ (v : Revision) (old : InductDecl → Prop),
      Revision.Layout.Formation v (familyJ t .safe) old
        (familyJ (FamilyAssignment.headers t (group choice d)) .safe) (group choice d) ∧
      Block.LaidOut old (group choice d) := by
  obtain ⟨pick,found⟩ := select _ rows
  have src' := source pick src
  refine ⟨pick,fun p m => ⟨(found p m).1.fields.size,(found p m).2⟩,fun v old => ?_⟩
  rw [Revision.Layout.Formation.ordinary v src'.ordinary]
  apply ConstructorFormation.block src' (by rwa [originals])
  · rw [constructors,same]
    intro p mem
    obtain ⟨q,there,rfl⟩ := List.mem_map.mp mem
    exact row pick (found q there).1
  · rw [constructors]
    intro p mem
    obtain ⟨q,there,rfl⟩ := List.mem_map.mp mem
    exact pattern pick (written q there)
  · rw [constructors,same]
    intro p mem
    obtain ⟨q,there,rfl⟩ := List.mem_map.mp mem
    exact indexed pick (typed q there)

theorem ordinary (src : Source t d) (nonempty : 0 < d.norig)
    (rows : ∀ p ∈ d.ctors, ∃ levels, Row (FamilyAssignment.headers t d) d p.1 p.2 levels ∧ P levels)
    (written : ∀ p ∈ d.ctors, Pattern d p.2)
    (no : Unindexed d) :
    ∃ choice : Assignment,
      (∀ p ∈ d.ctors, (choice p.2).length = p.2.fields.length ∧ P (choice p.2)) ∧
      ∀ (v : Revision) (old : InductDecl → Prop),
      Revision.Layout.Formation v (familyJ t .safe) old
        (familyJ (FamilyAssignment.headers t (group choice d)) .safe) (group choice d) ∧
      Block.LaidOut old (group choice d) :=
  formation src nonempty rows written (fun _ m => no.row _ m)

end Mettapedia.Languages.Lean.Spec.FamilyReconstruction
