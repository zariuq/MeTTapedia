module

public import Mettapedia.GSLT.Compilation.Correctness.TypedProofDiagram
public import Mettapedia.GSLT.Compilation.Correctness.TypedProofGrowth
public import Mettapedia.GSLT.Compilation.Correctness.FiniteCones

/-!
# Reading proofs and arrows of an authored diagram

A vertex supplies a module and a list of typed, unannotated proof
requests. The source reading is shared. Each occurrence has its own
formation choice. Every simultaneous choice can be presented at a
finite rank, even when two occurrences of the very same rule
require different instantiations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots

open _root_.CategoryTheory
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.LanguageDef (LanguageDefSymbolMap mapTypeExpr mapTypeExpr_comp mapTypeExpr_id)
open LanguageDef.WellSorted (FreeTypeContext)
open ContextualReduction (Judgment)
open Control.OperatorTemplates (Action term compose applied unit)
open ReplacementInterpretations

open PresentedRoutes (ArrowEquality DiagramReader assemble assemble_iff)
open ListedRepresentatives (ranks ranks_onto)

namespace Table

open Record (Request)
open AuthoredCompilation (ReadingOf sourceSignatures)

variable (A : Stage) (rs : List Request)

def candidate (p : Request) (code : Nat) : Option (Record A) :=
  let (n,i) := code.unpair
  (p.issue A n)[i]?

theorem candidate_iff (p : Request) (out : Record A) :
    (∃ n, candidate A p n = some out) ↔ p.names out := by
  rw [← p.admitted]
  constructor
  · rintro ⟨n,h⟩
    unfold candidate at h
    cases eq : n.unpair with
    | mk d k =>
      rw [eq] at h
      exact ⟨d,List.mem_of_getElem? h⟩
  · rintro ⟨d,h⟩
    obtain ⟨i,len,ok⟩ := List.mem_iff_getElem.mp h
    exact ⟨Nat.pair d i,by simp [candidate,len,ok]⟩

def rowsAt (n : Nat) : Option (Fin rs.length → Record A) :=
  assemble fun i => candidate A (rs.get i) (ranks rs.length n i)

theorem rows_iff (rows : Fin rs.length → Record A) :
    (∃ n, rowsAt A rs n = some rows) ↔ ∀ i, (rs.get i).names (rows i) := by
  constructor
  · rintro ⟨n,h⟩ i
    exact (candidate_iff ..).mp ⟨_,(assemble_iff _ _).mp h i⟩
  · intro yes
    choose slots covered using fun i => (candidate_iff ..).mpr (yes i)
    obtain ⟨n,h⟩ := ranks_onto _ slots
    exact ⟨n,by rw [rowsAt,h];exact (assemble_iff _ _).mpr covered⟩

structure File (V : Type) where
  program : RuleObservations.File V
  requests : List Request

variable {V : Type} (f : File V)

def File.select (rank : Nat) : Option Object := do
  let (declaration,choices) := rank.unpair
  let stage ← f.program.pick declaration
  let rows ← rowsAt stage f.requests choices
  return ⟨stage,f.requests.length,rows⟩

theorem File.select_iff (out : Object) :
    (∃ n, f.select n = some out) ↔
      ∃ (stage : Stage) (level : Nat) (rows : Fin f.requests.length → Record stage),
        f.program.pick level = some stage ∧ (∀ i, (f.requests.get i).names (rows i)) ∧
        out = ⟨stage,f.requests.length,rows⟩ := by
  constructor
  · rintro ⟨n,h⟩
    unfold File.select at h
    cases eq : n.unpair with
    | mk d c =>
      rw [eq] at h
      obtain ⟨stage,found,later⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨rows,issued,ok⟩ := Option.bind_eq_some_iff.mp later
      exact ⟨stage,d,rows,found,(rows_iff ..).mp ⟨c,issued⟩,(Option.some.inj ok).symm⟩
  · rintro ⟨stage,d,rows,found,yes,rfl⟩
    obtain ⟨c,issued⟩ := (rows_iff ..).mpr yes
    exact ⟨Nat.pair d c,by simp [File.select,found,issued]⟩

theorem File.installed (out : Object) {n : Nat} (ok : f.select n = some out) :
    ReadingOf sourceSignatures .empty f.program.grammar f.program.input f.program.policy out.stage.result ∧
      ∃ d, ∀ k ≥ d, out.stage.Offered k out.stage.result ∧ ∀ i, (out.rows i).data.verify k := by
  obtain ⟨stage,d,rows,found,_,rfl⟩ := (f.select_iff out).mp ⟨_,ok⟩
  exact ⟨(f.program.picked_iff _).mp ⟨d,stage,found,rfl⟩,
    (stage.joint (fun i => (rows i).data)).mp (fun i => (rows i).valid)⟩

def reader (V : Type) : DiagramReader (File V) Specification equality := ⟨File.select,read⟩

theorem interpreted {n : Nat} (D : PresentedRoutes.Scheme n Specification)
    (files : Fin (n+1) → File V) (q : D.Reading equality) {indices w}
    (seen : D.inspectCone (reader V) files indices w = some q) :
    (∀ i, ReadingOf sourceSignatures .empty (files i).program.grammar (files i).program.input
      (files i).program.policy (q.objects i).stage.result) ∧
    ∀ i, Acts (D.arrows.get i).label.syntaxMap (q.arrows i).1.hom.pick := by
  obtain ⟨parsed,_⟩ := Option.filter_eq_some_iff.mp seen
  have observed := (D.interpret_iff (reader V) files indices q).mp parsed
  refine ⟨fun i => ((files i).installed _ (observed.1 i)).1,fun i => ?_⟩
  have used : read (q.objects (D.arrows.get i).source) (q.objects (D.arrows.get i).target)
      (D.arrows.get i).label (indices.2 i) = some (q.arrows i) := observed.2 i
  obtain ⟨positions,_,offered⟩ := Option.bind_eq_some_iff.mp used
  unfold issue at offered
  split at offered
  · rename_i pass
    rw [← Option.some.inj offered]
    exact (respects_iff _ _ _ _).mp pass
  · contradiction

#print axioms rows_iff
#print axioms File.installed
#print axioms interpreted

end Table
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots
