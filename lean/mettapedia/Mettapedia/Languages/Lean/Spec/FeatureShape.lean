module

public import Mettapedia.Languages.Lean.Spec.FamilyRecords

/-!
# The part of feature checking visible in an input header

Separate the structural tests from the sorts of the constructor
fields. One implication uses the inferred bounds only at fields
of a predicative family. The converse recovers both tests from a
declared block. This lets a source derivation supply the bounds
without trusting annotations on the input fields.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.FeatureShape

open Lean4Lean (VLevel)
open FieldUniverses (Assignment group member annotate)
open Features (Permitted uniform Large)

variable {d : InductDecl} {t : InductiveType} {a b : Features} {flags : List Features}
    {pick : Assignment} {ts : List InductiveType}

structure Shape (d : InductDecl) (t : InductiveType) (a : Features) : Prop where
  prop : a.impredicative = true → d.resultLevel ≈ .zero
  singleton : a.k = true → Block.kTarget d = true
  project : a.projections = true →
    t.ctors.length = 1 ∧ t.indices.length = 0 ∧ a.impredicative = false
  expand : a.eta = true → a.projections = true ∧ Block.isRecB d = false
  eliminate : a.large = true → Large d t a

def Header (d : InductDecl) (a : Features) (xs : List InductiveType) (flags : List Features) :=
  List.Forall₂ (fun t b => uniform a b = true ∧ Shape d t b) xs flags

def Bounds (d : InductDecl) (a : Features) (xs : List InductiveType) :=
  a.impredicative = false → ∀ t ∈ xs, ∀ c ∈ t.ctors, ∀ f ∈ c.fields, f.level ≤ d.resultLevel

theorem large (pick : Assignment) :
    Large (group pick d) (member pick t) a ↔ Large d t a := by
  rw [Large,Large,FieldUniverses.level]
  simp only [group,member,List.length_map]

theorem shape (pick : Assignment) :
    Shape (group pick d) (member pick t) a ↔ Shape d t a := by
  have count : (member pick t).ctors.length = t.ctors.length := List.length_map ..
  constructor
  · intro h
    exact ⟨fun p => FieldUniverses.level pick d ▸ h.prop p,
      fun k => (FamilyRecords.kTarget pick d).symm.trans (h.singleton k),
      fun p => ⟨count.symm.trans (h.project p).1,(h.project p).2⟩,
      fun e => ⟨(h.expand e).1,(FieldUniverses.recursive pick d).symm.trans (h.expand e).2⟩,
      fun e => (large pick).mp (h.eliminate e)⟩
  · intro h
    exact ⟨fun p => (FieldUniverses.level pick d).symm ▸ h.prop p,
      fun k => (FamilyRecords.kTarget pick d).trans (h.singleton k),
      fun p => ⟨count.trans (h.project p).1,(h.project p).2⟩,
      fun e => ⟨(h.expand e).1,(FieldUniverses.recursive pick d).trans (h.expand e).2⟩,
      fun e => (large pick).mpr (h.eliminate e)⟩

theorem shared (h : uniform a b = true) : a.impredicative = b.impredicative := by
  simp only [uniform,Bool.and_eq_true,beq_iff_eq] at h
  exact h.1.1

theorem combine (exactLevel : t.level ≈ d.resultLevel)
    (same : uniform a b = true) (fields : Bounds d a [t]) (input : Shape d t b) :
    Permitted d t b := by
  refine ⟨exactLevel,?_,input.prop,input.singleton,input.project,input.expand,input.eliminate⟩
  intro c hc f hf
  cases h : b.impredicative with
  | true => exact Or.inl rfl
  | false => exact Or.inr (fields ((shared same).trans h) _ List.mem_cons_self _ hc _ hf)

theorem aligned (levels : ∀ t ∈ ts, t.level ≈ d.resultLevel) :
    Features.Aligned (group pick d) a (ts.map (member pick)) flags ↔
      Header d a ts flags ∧ Bounds (group pick d) a (ts.map (member pick)) := by
  induction ts generalizing flags with
  | nil =>
    cases flags with
    | nil => exact ⟨fun _ => ⟨.nil,by intro _ _ m; cases m⟩,fun _ => .nil⟩
    | cons => exact ⟨(fun h => nomatch h),fun h => nomatch h.1⟩
  | cons t ts ih =>
    have tail := fun {flags} => ih (flags := flags) (fun _ m => levels _ (List.mem_cons_of_mem _ m))
    cases flags with
    | nil => exact ⟨(fun h => nomatch h),fun h => nomatch h.1⟩
    | cons b flags =>
      constructor
      · intro all
        cases all with
        | cons h rest =>
          have before := (tail (flags := flags)).mp rest
          have row := h.2
          refine ⟨.cons ⟨h.1,(shape pick).mp ⟨row.prop,row.singleton,row.project,row.expand,
            row.eliminate⟩⟩ before.1,?_⟩
          intro small ty hit
          rcases List.mem_cons.mp hit with rfl | later
          · intro c hc f hf
            exact (row.fields _ hc _ hf).resolve_left (by rw [← shared h.1,small]; nofun)
          · exact before.2 small ty later
      · rintro ⟨yes,low⟩
        cases yes with
        | cons h rest =>
          have present : (member pick t).level ≈ (group pick d).resultLevel := by
            rw [FieldUniverses.level]
            exact levels t List.mem_cons_self
          refine .cons ⟨h.1,combine present h.1 ?_ ((shape pick).mpr h.2)⟩
            ((tail (flags := flags)).mpr ⟨rest,fun flag z m =>
              low flag z (List.mem_cons_of_mem _ m)⟩)
          intro flag z m
          obtain rfl := List.mem_singleton.mp m
          exact low flag _ List.mem_cons_self

theorem declaration (levels : ∀ t ∈ d.types, t.level ≈ d.resultLevel) :
    Features.Declared (group pick d) (a::flags) ↔
      Header d a d.types (a::flags) ∧ Bounds (group pick d) a (group pick d).types :=
  aligned levels


theorem sufficient {J JT : Block.Judgment} {old : InductDecl → Prop}
    {v : Revision} (ordinary : d.norig = d.ntypes)
    (formed : Revision.Layout.Formation v J old JT (group pick d))
    (checks : Header d a d.types (a::flags))
    (limited : ∀ c ∈ d.ctors, (pick c.2).length = c.2.fields.length ∧
      (a.impredicative = false → ∀ u ∈ pick c.2, u ≤ d.resultLevel)) :
    Features.Declared (group pick d) (a::flags) := by
  have flat := (FieldUniverses.originals pick d).trans (ordinary.trans (FieldUniverses.arity pick d).symm)
  have wf := (Revision.Layout.Formation.ordinary v flat).mp formed
  have levels : ∀ t ∈ d.types, t.level ≈ d.resultLevel := by
    intro t inside
    have mem : member pick t ∈ (group pick d).types := List.mem_map_of_mem inside
    have eq := (wf.2.2.2.1 _ mem).2.1
    rw [FieldUniverses.level] at eq
    exact eq
  refine (declaration levels).mpr ⟨checks,?_⟩
  intro small T mem ctor here f field
  obtain ⟨ty,existsTy,rfl⟩ := List.mem_map.mp mem
  obtain ⟨c,existsCtor,rfl⟩ := List.mem_map.mp here
  obtain ⟨i,found⟩ := List.getElem?_of_mem existsTy
  have bound := limited (i,c) (InductDecl.mem_ctors.mpr ⟨ty,found,existsCtor⟩)
  have actual : f.level ∈ (annotate pick c).fields.map Field.level := List.mem_map_of_mem field
  have typed : (annotate pick c).fields.map Field.level = pick c :=
    FieldUniverses.recorded bound.1
  rw [typed] at actual
  rw [FieldUniverses.level]
  exact bound.2 small _ actual

/-- A proposition with a field in a larger universe illustrates
why checking just the terminal sort and the number of fields would
give the wrong permission. -/
theorem field_control :
    let d := FieldUniverses.witness
    let a : Features := ⟨false,false,false,false,false⟩
    Header d a d.types [a] ∧ ¬ Features.Declared d [a] := by
  intro d a
  constructor
  · exact .cons ⟨rfl,⟨by nofun,by nofun,by nofun,by nofun,by nofun⟩⟩ .nil
  · intro h
    obtain ⟨_,_,eq,valid⟩ := Features.Declared.first h
    cases eq
    have bound := valid.fields _ List.mem_cons_self _ List.mem_cons_self
    rcases bound with bad | high
    · cases bad
    · exact Nat.not_succ_le_zero _ (high [])

end Mettapedia.Languages.Lean.Spec.FeatureShape
