module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FamilySynthesis
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ArticleReplay
public import Mettapedia.Languages.Lean.Spec.FamilyRecords
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# What the declaration check requires of a generated inductive family

The library receives the supplied records. The field witnesses used in the proof of formation do not change the names, permission lookup or published equations.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level)
open FieldIndices (Scope)
open Elimination (under)
open ConstructorLookup (pos first following)
open Mettapedia.Languages.Lean

namespace FamilyAdmission

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open LeanDeclarations.Revised (Admits Builds Library)
open Spec (Revision AxiomPolicy InductDecl Features ConstInfo)
open Spec.Revision (Theory History Family addFamily signature Step Available)
open Spec.Revision.Layout (Request Formation)
open Spec.FieldUniverses (Assignment group)
open Spec.FamilyRecords (annotateRequest)
open Spec.FamilyBasis (Basis)
open Spec.Recursors (declared)
open Spec.Block (LaidOut)

variable {r : Request} {t : Theory} {α : AxiomPolicy} {lib : Library}
    {flags : List Features} {a : Features} {pick : Assignment}

/-- The separate declaration presentation asks for the recursors and
their equations before they may be used. The two answers are forced
by the input conditions. -/
theorem admissible (ok : t.Valid) :
    Admits α t (.family r) ↔ Basis α t r :=
  LeanDeclarations.Revised.family_iff.trans (Spec.FamilyBasis.exact_criterion ok).symm

theorem same_library (pick : Assignment) (t : Theory) (lib : Library) (r : Request) :
    lib.publish t (.family (annotateRequest pick r)) = lib.publish t (.family r) := by
  unfold Library.publish
  rw [Revision.Core.Event.rules,Revision.Core.Event.rules,
    Request.published,Request.published,Request.active,Request.active,
    Spec.FamilyRecords.extend,Spec.FamilyRecords.same_tags]
  rfl

theorem extend (installed : Builds α t lib) (evidence : Basis α t (annotateRequest pick r)) :
    Builds α (addFamily t r) (lib.publish t (.family r)) := by
  have yes := (admissible installed.exact_library.1.valid).mpr evidence
  have issued := installed.add yes
  rw [Revision.Core.Event.commit,Spec.FamilyRecords.published,same_library] at issued
  exact issued

/-- These comparisons concern the supplied records. None of the
obligations states that a recursor has a type, or that its equations
do. There are no earlier containers in this fragment. -/
structure Records (t : Theory) (r : Request) (a : Features) (flags : List Features) : Prop where
  safe : r.isUnsafe = false
  marked : r.explicit = some (a::flags)
  base : r.base = Spec.Revision.Layout.data r.d false
  recs : r.recs = (List.range r.d.ntypes).map ((declared a).record r.d false)
  fresh : ∀ ci ∈ r.records, t.env.lookup ci.name = none
  distinct : (r.records.map ConstInfo.name).Nodup
  reserved : ∀ ci ∈ r.records, Spec.isQuotFamily ci.name = false

theorem Records.sublist (raw : Records t r a flags) :
    (Spec.Block.typeInfos r.d false).Sublist r.records := by
  rw [Request.records,raw.base]
  exact (List.sublist_append_left _ _).trans (List.sublist_append_left _ _)

theorem Records.public_fresh (raw : Records t r a flags) :
    ∀ ci ∈ Spec.Block.typeInfos r.d false, t.env.lookup ci.name = none :=
  fun ci m => raw.fresh ci (raw.sublist.subset m)

theorem Records.public_distinct (raw : Records t r a flags) :
    ((Spec.Block.typeInfos r.d false).map ConstInfo.name).Nodup :=
  raw.distinct.sublist (raw.sublist.map ConstInfo.name)

def Formed (t : Theory) (d : InductDecl) :=
  ∀ prior : InductDecl → Prop,
    Formation .v438 (Revision.familyJ t .safe) prior
      (Revision.familyJ (Spec.FamilyAssignment.headers t d) .safe) d ∧ LaidOut prior d

theorem basis (raw : Records t r a flags) (ordinary : r.d.norig = r.d.ntypes)
    (accepted : Features.Declared (group pick r.d) (a::flags))
    (formation : Formed t (group pick r.d)) :
    Basis α t (annotateRequest pick r) := by
  have shape := Spec.FamilyRecords.revised pick a flags (r := r)
    (by rw [raw.safe]; exact raw.base) raw.marked accepted (by rw [raw.safe]; exact raw.recs)
  have flat : (group pick r.d).norig = (group pick r.d).ntypes := by
    rw [Spec.FieldUniverses.originals,Spec.FieldUniverses.arity,ordinary]
  have yes : (annotateRequest pick r).safety = .safe := by
    simp [annotateRequest,Request.safety,raw.safe]
  refine ⟨shape,Spec.FamilyBasis.inherited shape flat,?_,raw.fresh,raw.distinct,raw.reserved,?_,?_⟩
  · intro h
    exact (Bool.false_ne_true (raw.safe.symm.trans h)).elim
  · rw [yes,show (annotateRequest pick r).isUnsafe = false from raw.safe]
    exact (formation (Available t .safe)).1
  · rw [yes]
    exact (formation (Available t .safe)).2

theorem publish (installed : Builds α t lib)
    (raw : Records t r a flags) (ordinary : r.d.norig = r.d.ntypes)
    (accepted : Features.Declared (group pick r.d) (a::flags))
    (formation : Formed t (group pick r.d)) :
    Builds α (addFamily t r) (lib.publish t (.family r)) :=
  extend installed (basis raw ordinary accepted formation)

theorem changed (ok : t.Valid) (raw : Records t r a flags)
    {recs : List ConstInfo} (different : recs ≠ r.recs) (pick : Assignment) :
    ¬ Admits α t (.family {annotateRequest pick r with recs := recs}) := by
  intro admitted
  have inputs := (admissible ok).mp admitted
  obtain ⟨b,more,input,_,same⟩ := inputs.shape.2
  change r.explicit = some (b::more) at input
  cases Option.some.inj (raw.marked.symm.trans input)
  apply different
  simpa only [annotateRequest,Spec.FieldUniverses.arity,Spec.FamilyRecords.records,raw.safe,
    raw.recs] using same

end FamilyAdmission
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
