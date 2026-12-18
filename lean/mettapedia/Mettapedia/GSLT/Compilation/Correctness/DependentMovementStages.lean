module

public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementTheory
public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementDiscovery

/-!
# Authored stages of a dependent movement system

A stage includes the files, their parser, the selected application and
a proof of formation of every declaration. Maps translate sequents and
realize each inference from its translated premises. They may derive a
target proof by several inferences and can identify source sequents.

The positive observations of the stage coincide with both the local
proof search and the complete search from the original files.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion

open Mettapedia.GSLT.LanguageDef
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open ModuleSource
open PathPremises (Shape)

variable {ds : Signature} {n m : Nat}

namespace Consequences

open Hosting.Premises CallReturn
open _root_.CategoryTheory



open ModuleGrammar (Files Reader)
open Motion.Listing (Witness Observation)
open Mettapedia.CategoryTheory (IndDiagram)


structure Stage where
  parser : Reader
  input : Files String
  selection : Option String
  theory : Theory
  original : ∃ docs, parser.Parses input docs ∧ Provides selection theory.advice docs theory
  formed : theory.Formed

namespace Stage

abbrev Judgment (A : Stage) := Fact A.theory

/-- Check the indicated syntax tree and every declaration using a
finite record of proposed types and indexed formation evidence. -/
def verify (parser : Reader) (input : Files String) (selection : Option String)
    (tables : Advice.Tables) (p : Reader.Parse)
    (evidence : ∀ T : Theory, Option (Receipts T.declarations)) : Option Stage := do
  match checked : parser.interpret input (load selection (Advice.read tables)) p with
  | none => none
  | some T =>
    let h ← evidence T
    if ok : replay T.entry _ h then
      return ⟨parser,input,selection,T,by
        obtain ⟨docs,parsed,selected⟩ := Option.bind_eq_some_iff.mp checked
        have original := (load_iff ..).mp selected
        exact ⟨docs,(parser.fileTrees_iff ..).mp ⟨p,parsed⟩,original.1,Advice.exactly T⟩,
        T.verified.mp ⟨h,ok⟩⟩
    else none

def read (parser : Reader) (input : Files String) (selection : Option String)
    (tables : Advice.Tables) (p : Reader.Parse) (rank : Nat) : Option Stage :=
  verify parser input selection tables p fun t =>
    (DependentJudgments.Listing.receipts t.declarations).atRank rank

theorem received (parser : Reader) (input : Files String) (selection : Option String)
    (tables : Advice.Tables) (p : Reader.Parse) (T : Theory)
    (ok : parser.interpret input (load selection (Advice.read tables)) p = some T)
    (formed : T.Formed) :
    ∃ k s, read parser input selection tables p k = some s ∧ s.theory = T ∧
      s.parser = parser ∧ s.input = input ∧ s.selection = selection := by
  obtain ⟨cert,legal⟩ := T.verified.mpr formed
  obtain ⟨k,found⟩ := (DependentJudgments.Listing.receipts T.declarations).reaches cert
  refine ⟨k,?_⟩
  unfold read verify
  split
  · rename_i absent
    rw [ok] at absent
    contradiction
  · rename_i result issued
    obtain rfl := Option.some.inj (issued.symm.trans ok)
    simp only [found,bind,Option.bind_some,legal,↓reduceDIte]
    exact ⟨_,rfl,rfl,rfl,rfl,rfl⟩

/-- Every stage is recoverable from a finite table and a finite
parser certificate. Recovery changes no installed rule. -/
theorem finite_source (A : Stage) :
    ∃ (ts : Advice.Tables) (h : Advice.Installed A.theory (Advice.read ts)),
      ∃ p k s, read A.parser A.input A.selection ts p k = some s ∧
        s.theory = Advice.reread A.theory (Advice.read ts) h ∧ s.parser = A.parser ∧
        s.input = A.input ∧ s.selection = A.selection := by
  obtain ⟨ts,_,h⟩ := Advice.installed A.theory
  let T := Advice.reread A.theory (Advice.read ts) h
  obtain ⟨docs,parsed,selected⟩ := A.original
  have observed : load A.selection (Advice.read ts) docs = some T :=
    (load_iff ..).mpr ⟨selected.1,Advice.recompiled _ _ h⟩
  obtain ⟨p,seen⟩ := (A.parser.interpret_iff A.input _ T).mpr ⟨docs,parsed,observed⟩
  have well : T.Formed := T.verified.mp (A.theory.verified.mpr A.formed)
  exact ⟨ts,h,p,received _ _ _ ts _ T seen well⟩

instance : Category Stage where
  Hom A B := InferenceTheory.Translation (system A.theory) (system B.theory)
  id _ := InferenceTheory.Translation.id _
  comp f g := InferenceTheory.Translation.comp f g
  id_comp _ := InferenceTheory.Translation.ext rfl
  comp_id _ := InferenceTheory.Translation.ext rfl
  assoc _ _ _ := InferenceTheory.Translation.ext rfl

abbrev systems : Stage ⥤ InferenceTheory where
  obj A := system A.theory
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

instance faithful : systems.Faithful where
  map_injective h := h

variable (A : Stage) (x : A.Judgment)

abbrev Proof := Witness A.theory x.val

def valid (h : A.Proof x) := accept A.theory x.val h.1 h.2

theorem valid_iff : (∃ h, A.valid x h) ↔ (systems.obj A).Holds x := by
  refine Iff.trans ?_ ((replay_typed A.theory x.val).trans
    ((and_iff_right A.formed).trans (holds_iff A.theory x).symm))
  exact ⟨fun ⟨w,ok⟩ => ⟨w.1,w.2,ok⟩,fun ⟨h,p,ok⟩ => ⟨(h,p),ok⟩⟩

def issue (rank : Nat) : Option (A.Proof x) :=
  ((Listing.proofs A.theory x.val).atRank rank).filter (A.valid x)

theorem appears (h : A.Proof x) : (∃ n, A.issue x n = some h) ↔ A.valid x h := by
  constructor
  · rintro ⟨n,accepted⟩
    unfold issue at accepted
    exact (Option.filter_eq_some_iff.mp accepted).2
  · intro yes
    obtain ⟨n,found⟩ := (Listing.proofs A.theory x.val).reaches h
    exact ⟨n,by simp [issue,found,yes]⟩

theorem search_iff : (∃ n, (A.issue x n).isSome) ↔ (systems.obj A).Holds x := by
  rw [← valid_iff]
  simp only [Option.isSome_iff_exists]
  rw [exists_comm]
  exact exists_congr (appears A x)

def FromFiles :=
  ∃ (ts : Advice.Tables) (good : Advice.Installed A.theory (Advice.read ts))
    (n : Nat) (p : Reader.Parse), ∃ proof,
      (ts,Observation.mk p (Advice.reread A.theory (Advice.read ts) good) x.val proof) ∈
        Advice.observations A.selection A.parser A.input n

theorem from_files_iff : A.FromFiles x ↔ (systems.obj A).Holds x := by
  rw [FromFiles,Advice.discovery_iff,holds_iff]
  exact ⟨fun ⟨_,_,_,_,proof⟩ => proof,fun proof => by
    obtain ⟨files,parsed,selected⟩ := A.original
    exact ⟨files,parsed,selected,A.formed,proof⟩⟩

theorem proof_from_files (h : A.Proof x) (ok : A.valid x h) :
    ∃ (ts : Advice.Tables) (good : Advice.Installed A.theory (Advice.read ts))
      (n : Nat) (p : Reader.Parse),
      (ts,Advice.transfer A.theory x.val ts good p h) ∈
        Advice.observations A.selection A.parser A.input n := by
  obtain ⟨docs,parsed,selected⟩ := A.original
  obtain ⟨p,readAt⟩ := (A.parser.interpret_iff A.input
    (load A.selection A.theory.advice) A.theory).mpr
      ⟨docs,parsed,(load_iff ..).mpr selected⟩
  obtain ⟨ts,good,n,found⟩ := Advice.exact_proof A.selection A.parser A.input
    A.theory x.val p h A.theory.advice readAt ok
  exact ⟨ts,good,n,p,found⟩

end Stage

end Consequences

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion

#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Consequences.Stage.finite_source
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Consequences.Stage.from_files_iff
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Consequences.Stage.proof_from_files
