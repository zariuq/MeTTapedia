module

public import Mettapedia.GSLT.Compilation.Correctness.TypedProofCodes
public import Mettapedia.GSLT.Compilation.Correctness.JointSearch

/-!
# Generating every finite table from the authored files

A question gives a context, endpoint sorts and two terms. Search
the scoped rules for a witness, then reconstruct its simultaneous
formation choices. Thus a table can be read even when the caller
supplies no proof terms. Every row, including a repeated one, chooses
its readings under the same installation of the declarations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open scoped PatternEnumeration
open Mettapedia.GSLT.LanguageDef.ModuleSource (ApplicationPolicy)
open Control (FrameSet)
open ModuleGrammar (Files)
open AuthoredCompilation (Signatures sourceSignatures)
open JointDerivation.Search (witnesses witnesses_exact)
open PresentedRoutes (assemble assemble_iff)
open ListedRepresentatives (ranks ranks_onto)

abbrev Question := Context × List TypeExpr × TypeExpr × TypeExpr × Pattern × Pattern

namespace Question

def ask (q : Question) (w : Witness) : Record.Request :=
  Record.Request.mk q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 w q.2.2.2.2.2

def ofRecord {A : Stage} (r : Record A) : Question :=
  (r.context,r.data.question.ambient,r.data.question.input,r.data.question.output,
    r.data.before,r.data.after)

def proofs (A : Stage) (q : Question) (depth level : Nat) : List (Record A) :=
  (witnesses A.definition A.provider q.2.2.2.2.1 q.2.2.2.2.2 depth).flatMap
    fun w => ((ask q w).issue A level)

theorem covers {A : Stage} (r : Record A) :
    ∃ (level start : Nat), ∀ depth ≥ start, r ∈ proofs A (ofRecord r) depth level := by
  obtain ⟨level,seen⟩ := (r.submit.admitted r).mpr r.submitted
  have valid : StepValid A.provider A.definition r.data.before r.data.proof r.data.after := by
    obtain ⟨trace,_⟩ := r.valid
    exact trace.valid (fun _ => rfl)
  obtain ⟨start,found⟩ := (witnesses_exact A.definition A.provider
    r.data.before r.data.after).complete _ (stepValid_equational_of_presentation _ _ valid)
  exact ⟨level,start,fun depth le =>
    List.mem_flatMap.mpr ⟨_,found depth le,seen⟩⟩

def row (A : Stage) (rank : Nat) : Option (Record A) := do
  let (q,depth,level,i) ← (Encodable.decode rank : Option (Question × Nat × Nat × Nat))
  (proofs A q depth level)[i]?

theorem recovered {A : Stage} (r : Record A) : ∃ n, row A n = some r := by
  obtain ⟨level,d,all⟩ := covers r
  obtain ⟨i,len,here⟩ := List.mem_iff_getElem.mp (all d le_rfl)
  exact ⟨Encodable.encode (ofRecord r,d,level,i),by simp [row,len,here]⟩

def batch (A : Stage) (size rank : Nat) : Option (Fin size → Record A) :=
  assemble fun i => row A (ranks size rank i)

theorem all_rows {A : Stage} {n : Nat} (rs : Fin n → Record A) :
    ∃ k, batch A n k = some rs := by
  choose ix present using fun i => recovered (rs i)
  obtain ⟨k,same⟩ := ranks_onto n ix
  exact ⟨k,by rw [batch,same];exact (assemble_iff ..).mpr present⟩

#print axioms covers
#print axioms recovered
#print axioms all_rows

end Question

/-- Settings on the source files, without a parse, installation
or selection of occurrences. -/
structure Source where
  files : Files String
  grammar : String := ModuleGrammar.Notation.source
  policy : ApplicationPolicy := .nominal
  provider : Engine.RelationEnv := .empty
  choices : Signatures := sourceSignatures
  reading : ScopedContexts.Reading := .equational
  select : Nat → Bool := fun _ => true
  positions : LanguageDef.Source → FrameSet := ContextualReduction.compatible

namespace Source

variable (d : Source)

def reads (A : Stage) : Prop :=
  A.files = d.files ∧ A.grammar = d.grammar ∧ A.pick = d.policy ∧ A.provider = d.provider ∧
  A.choices = d.choices ∧ A.reading = d.reading ∧ A.select = d.select ∧
  A.places = d.positions A.definition

def origin (A : Stage) : Source :=
  ⟨A.files,A.grammar,A.pick,A.provider,A.choices,A.reading,A.select,fun _ => A.places⟩

theorem origin_reads (A : Stage) : (origin A).reads A :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def stage (rank : Nat) : Option Stage := do
  let (depth,index) := Nat.unpair rank
  let choices ← Stage.explore d.provider d.grammar d.files d.policy d.reading d.select
    d.positions d.choices depth
  choices[index]?

theorem stage_iff (A : Stage) :
    (∃ n, d.stage n = some A) ↔ d.reads A := by
  constructor
  · rintro ⟨k,hit⟩
    unfold stage at hit
    dsimp only at hit
    obtain ⟨xs,seen,atSlot⟩ := Option.bind_eq_some_iff.mp hit
    have mem : A ∈ xs := List.mem_of_getElem? atSlot
    unfold Stage.explore at seen
    split at seen
    · contradiction
    · obtain rfl := Option.some.inj seen
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
      exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · rintro ⟨files,syntaxEq,policy,env,choices,reading,select,places⟩
    obtain ⟨n,batch,available,here⟩ := (AuthoredCompilation.listed _ _ _ _ _ _).mpr A.issued
    have seen : ∃ xs, Stage.explore d.provider d.grammar d.files d.policy d.reading d.select
        d.positions d.choices n = some xs ∧ A ∈ xs := by
      rw [← files,← syntaxEq,← policy,← env,← choices,← reading,← select]
      unfold Stage.explore
      split
      · rename_i miss;rw [miss] at available;contradiction
      · rename_i output done
        obtain rfl := Option.some.inj (done.symm.trans available)
        refine ⟨_,rfl,List.mem_map.mpr ⟨⟨_,here⟩,List.mem_attach _ _,?_⟩⟩
        cases A
        exact congrArg (fun frame => Stage.mk _ _ _ _ _ _ _ _ _ _ _ frame) places.symm
    obtain ⟨xs,ok,h⟩ := seen
    obtain ⟨i,len,atIndex⟩ := List.mem_iff_getElem.mp h
    exact ⟨Nat.pair n i,by simp [stage,ok,len,atIndex]⟩

def table (rank : Nat) : Option Table.Object := do
  let (s,k) := rank.unpair
  let (size,rows) := k.unpair
  let A ← d.stage s
  let selected ← Question.batch A size rows
  return ⟨A,size,selected⟩

theorem table_iff (T : Table.Object) :
    (∃ n, d.table n = some T) ↔ d.reads T.stage := by
  constructor
  · rintro ⟨k,seen⟩
    unfold table at seen
    dsimp only at seen
    obtain ⟨A,issued,ok⟩ := Option.bind_eq_some_iff.mp seen
    obtain ⟨r,_,final⟩ := Option.bind_eq_some_iff.mp ok
    obtain rfl := (Option.some.inj final).symm
    exact (d.stage_iff _).mp ⟨_,issued⟩
  · intro h
    obtain ⟨n,selected⟩ := (d.stage_iff _).mpr h
    obtain ⟨k,rows⟩ := Question.all_rows T.rows
    refine ⟨Nat.pair n (Nat.pair T.size k),?_⟩
    unfold table
    rw [Nat.unpair_pair]
    dsimp only
    rw [Nat.unpair_pair]
    simp [selected,rows]
    rfl

#print axioms stage_iff
#print axioms table_iff

end Source
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots
