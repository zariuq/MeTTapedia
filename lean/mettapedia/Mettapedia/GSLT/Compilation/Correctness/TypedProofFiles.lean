module

public import Mettapedia.GSLT.Compilation.Correctness.TypedProofIndMaps

/-!
# Reading the finite fragments from their authored source

For each finite table, remove all formation choices and retain only
questions, premises and proof syntax. The ordinary row enumerator
recovers the table at one joint rank, independently of repeated rows.
The same operation writes every finite restriction of an ind-morphism
as a specification accepted by the diagram reader.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)

namespace Record

variable {A : Stage}

def submit (p : Record A) : Request :=
  Request.mk p.context p.data.question.ambient p.data.question.input p.data.question.output
    p.data.before p.data.proof p.data.after

theorem submitted (p : Record A) : p.submit.names p := by
  refine ⟨rfl,?_,rfl,rfl,rfl⟩
  change p.data.question = ⟨free p.context,p.data.question.ambient,
    p.data.question.input,p.data.question.output⟩
  rw [← p.states]

end Record

namespace Table

namespace Data

variable (T : Data)

def requests := List.ofFn (fun i => (T.rows i).submit)

theorem count : T.requests.length = T.size :=
  List.length_ofFn

def reindexed (i : Fin T.requests.length) := T.rows (Fin.cast T.count i)

theorem names (i : Fin T.requests.length) :
    (T.requests.get i).names (T.reindexed i) := by
  have which : T.requests.get i = (T.reindexed i).submit := by
    rw [List.get_eq_getElem]
    simp [requests,reindexed,Fin.cast]
  exact which.symm ▸ (T.reindexed i).submitted

theorem returns : T = ⟨T.stage,T.requests.length,T.reindexed⟩ := by
  have cast {A : Stage} {n m : Nat} (h : n = m) (r : Fin m → Record A) :
      Data.mk A m r = Data.mk A n (fun i => r (Fin.cast h i)) := by
    cases h
    rfl
  exact cast T.count T.rows

theorem enumerated : ∃ n, rowsAt T.stage T.requests n = some T.reindexed :=
  (rows_iff ..).mpr T.names

def file {V : Type} (f : RuleObservations.File V) : File V :=
  ⟨f,T.requests⟩

theorem selected_iff {V : Type} (f : RuleObservations.File V) :
    (∃ n, (T.file f).select n = some T) ↔ ∃ k, f.pick k = some T.stage := by
  rw [File.select_iff]
  constructor
  · rintro ⟨stage,k,rows,found,_,same⟩
    exact ⟨k,found.trans (congrArg (fun t : Data => some t.stage) same.symm)⟩
  · rintro ⟨k,found⟩
    exact ⟨_,k,T.reindexed,found,T.names,T.returns⟩

end Data

variable {A B : Object}

def spelling (f : A ⟶ B) (m : Interpretation) : Specification :=
  ⟨m,(List.finRange A.size).map (fun i => (value f i).val)⟩

theorem read_iff (f : A ⟶ B) (m : Interpretation) (n : Nat) :
    (∃ h : Support f, read A B (spelling f m) n = some ⟨f,h⟩) ↔ Acts m f.hom.pick := by
  have sent : (spelling f m).send A B = some (value f) :=
    ((spelling f m).sent A B _).mpr rfl
  have same : choose A B (value f) = f.hom.pick := rfl
  have passes : respects A B m (value f) ↔ Acts m f.hom.pick := by
    rw [respects_iff,same]
  unfold read
  rw [sent,Option.bind_some]
  change (∃ h : Support f, issue A B m (value f) = some ⟨f,h⟩) ↔ _
  unfold issue
  split
  · rename_i h
    exact ⟨fun _ => passes.mp h,fun _ => ⟨⟨m,passes.mp h⟩,rfl⟩⟩
  · rename_i h
    exact ⟨fun ⟨_,no⟩ => (nomatch no),fun ok => (h (passes.mpr ok)).elim⟩

/-- The selected stage is reconstructed literally, including its
provider, declaration, binder names, frame policy and syntax reading. -/
theorem parsed (A : Stage) :
    ∃ n output, Stage.explore A.provider A.grammar A.files A.pick A.reading A.select
      (fun _ => A.places) A.choices n = some output ∧ A ∈ output := by
  obtain ⟨n,batch,available,here⟩ :=
    (AuthoredCompilation.listed _ _ _ _ _ _).mpr A.issued
  refine ⟨n,?_⟩
  unfold Stage.explore
  split
  · rename_i miss
    rw [miss] at available
    contradiction
  · rename_i output done
    obtain rfl := Option.some.inj (done.symm.trans available)
    exact ⟨_,rfl,List.mem_map.mpr ⟨⟨_,here⟩,List.mem_attach _ _,rfl⟩⟩

theorem issued (T : Object) :
    ∃ d output, Stage.explore T.stage.provider T.stage.grammar T.stage.files T.stage.pick
      T.stage.reading T.stage.select (fun _ => T.stage.places) T.stage.choices d = some output ∧
        ∃ A ∈ output, ∃ (n : Nat) (rows : Fin T.requests.length → Record A),
          rowsAt A T.requests n = some rows ∧ T = ⟨A,T.requests.length,rows⟩ := by
  obtain ⟨d,out,parsed,found⟩ := parsed T.stage
  obtain ⟨n,checked⟩ := T.enumerated
  exact ⟨d,out,parsed,_,found,n,T.reindexed,checked,T.returns⟩

#print axioms Data.selected_iff
#print axioms read_iff
#print axioms issued

end Table

namespace Display

variable {A B : Family} (D : Display A) (E : Display B)

/-- A representation of the restriction to any finite source selection
is accepted as an actual arrow by the source file reader. -/
theorem readable (f : D.diagram.value ⟶ E.diagram.value) (s : Index A) :
    ∃ (t : Index B) (a : D.table s ⟶ E.table t) (m : Interpretation) (h : Table.Support a),
      IndDiagram.Represents f s t a ∧
      Table.read (D.table s) (E.table t) (Table.spelling a m) 0 = some ⟨a,h⟩ ∧
      ∀ p : (D.table s).family.Original, D.act E f (D.name s p) = E.name t (a.hom.pick p) := by
  obtain ⟨t,a,rep⟩ := IndDiagram.exists_rep f s
  obtain ⟨m,valid⟩ := a.hom.valid
  obtain ⟨h,accepted⟩ := (Table.read_iff a m 0).mpr valid
  exact ⟨t,a,m,h,rep,accepted,D.act_at E rep⟩

#print axioms readable

end Display
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots
