module

public import Mettapedia.GSLT.Compilation.Correctness.FormationLayers
public import Mettapedia.GSLT.Compilation.Correctness.PresentationSteps

/-!
# An authored movement and its projections

Each firing uses a finite list of applications. At each application the
declaration and collection operations determine the formation problem.
Spelling can vary at one use without changing its siblings. Selection of
a different operation, even one at the same sort, changes the operands.

For a fixed list of descriptions there is a source derivation exactly
when the compiled program has the indicated typed firing and hence the
corresponding firing on the binder projection. The same supply of proofs
serves both. Projecting the proof retains the order of its rule uses.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.SharedJudgments.Reading.ObjectProgram

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open ModuleGrammar (Files Reader)
open DependentJudgments
open ResolvedCollections (Application Visit)
open BinderProjection (witness Independent)
open AuthoredStages.RuleObservations (positions)

variable {files : Files Atom} {r : Reading files} {γ : r.Caller} {a b : Term γ.depth}
  (p : r.ObjectProgram) (q : r.Boundary γ a b)
  (env : Engine.RelationEnv) (domain : Objects.Domain) (select : Nat → Bool)
  (s : Pattern) (w : Witness) (t : Pattern)

abbrev Description := Application r.entry.literals p.reading

/-- All information entering the typed execution is constructed at the
chosen applications. Its result has intrinsic formation evidence at both
ends. The right branch of the projection square is a scoped call on the
particular instructions selected here. -/
def Realized (ds : List p.Description) : Prop :=
  ∃ (v : r.Supply γ) (vs : List p.Visit),
    ds.mapM Application.elaborate = some vs ∧
    Nonempty (Object (γ := γ) s a) ∧ Nonempty (Object (γ := γ) t b) ∧
    TypedFirings.Fires (TypedFirings.compile (v.provider env) p.sites)
      (Objects.typing r.language.entry γ.context domain p.signature)
      q.context.reverse q.input q.output s w t vs ∧
    ∃ d u,
      v.fires env (CoreReduction.comparison (p.displayed vs)) select s.eraseBinderMetadata d u ∧
      (positions d).mapM (fun i => vs[i]?) = some vs ∧
      witness (d.mapRules (TypedFirings.origin p.sites vs)) = witness w ∧
      u.AlphaEquiv t

theorem realization (service : Independent env) (ds : List p.Description) :
    p.Realized q env domain select s w t ds ↔
      ∃ data, ds.mapM Application.operands = some data ∧ p.Source q env domain s w t data := by
  constructor
  · rintro ⟨v,vs,read,⟨x⟩,⟨y⟩,step,_⟩
    refine ⟨_,(Application.elaborate_all ds vs).mp read,(p.event_iff ..).mp ?_⟩
    exact ⟨v,⟨x,w,t,y,_,vs,step,rfl⟩,rfl,rfl,rfl⟩
  · rintro ⟨data,shape,proof⟩
    obtain ⟨v,z,rfl,rfl,rfl⟩ := (p.event_iff ..).mpr proof
    obtain ⟨vs,ran,recorded⟩ := z.checked
    obtain ⟨ws,d,u,origin,fire,order,eq,result⟩ := Event.named v env select p service z
    have same : ws = vs := List.map_injective_iff.mpr ResolvedCollections.Visit.offer_injective
      (origin.trans recorded.symm)
    subst ws
    exact ⟨v,vs,(Application.elaborate_all ds vs).mpr (shape.trans (congrArg some recorded.symm)),
      ⟨z.input⟩,⟨z.output⟩,ran,d,u,fire,order,eq,result⟩

variable (R : Reader) (input : Files String)

/-- The textual statement fixes the witness, target and every operand.
It also covers a failed label lookup or a label which cannot be formed. -/
theorem authored (service : Independent env) (ds : List p.Description) :
    (∃ n tree, (tree,⟨files,r⟩) ∈ R.enumerate input SharedJudgments.choose n ∧
      r.objects = .ok p ∧ r.boundary γ a b = some q ∧
      p.Realized q env domain select s w t ds) ↔
      R.Parses input files ∧ ∃ data,
        ds.mapM Application.operands = some data ∧ p.Source q env domain s w t data := by
  rw [← r.issued,← p.realization q env domain select s w t service ds]
  exact ⟨fun ⟨n,tree,parsed,_,_,proof⟩ => ⟨⟨n,tree,parsed⟩,proof⟩,
    fun ⟨⟨n,tree,parsed⟩,proof⟩ => ⟨n,tree,parsed,r.objects_issued p,r.boundary_read γ a b q,proof⟩⟩

/-- Every derivation can be written. Existence of a surface description
adds no side condition on the well-formed source fragment. -/
theorem conservative (service : Independent env) (data : List p.Offer) :
    (∃ n tree, (tree,⟨files,r⟩) ∈ R.enumerate input SharedJudgments.choose n ∧
      r.objects = .ok p ∧ r.boundary γ a b = some q ∧
      ∃ ds : List p.Description, ds.mapM Application.operands = some data ∧
        p.Realized q env domain select s w t ds) ↔
      R.Parses input files ∧ p.Source q env domain s w t data := by
  constructor
  · rintro ⟨n,tree,parsed,po,bound,ds,read,ran⟩
    obtain ⟨parse,cs,shape,proof⟩ :=
      (p.authored q env domain select s w t R input service ds).mp ⟨n,tree,parsed,po,bound,ran⟩
    cases read.symm.trans shape
    exact ⟨parse,proof⟩
  · rintro ⟨parse,proof⟩
    obtain ⟨v,z,_,_,seen⟩ := (p.event_iff ..).mpr proof
    obtain ⟨vs,_,where_⟩ := z.checked
    have read := (Application.elaborate_all _ vs).mp (Application.read_sequence vs)
    rw [where_,seen] at read
    obtain ⟨n,tree,parsed,po,bound,ran⟩ :=
      (p.authored q env domain select s w t R input service (vs.map Application.write)).mpr
        ⟨parse,data,read,proof⟩
    exact ⟨n,tree,parsed,po,bound,_,read,ran⟩

#print axioms realization
#print axioms authored
#print axioms conservative

end Mettapedia.GSLT.Compilation.Correctness.SharedJudgments.Reading.ObjectProgram
