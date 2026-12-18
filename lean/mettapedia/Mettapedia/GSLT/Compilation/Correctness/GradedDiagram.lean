module

public import Mettapedia.GSLT.Compilation.Correctness.RuleObservations
public import Mettapedia.GSLT.Compilation.Correctness.VisitPolicies

/-!
# An executable diagram reader from authored files and map tables

The direct declaration proposer is one choice. The remaining choices
range over all submitted formations at the inferred signature.
Each arrow has to be a genuine interpretation of the selected
source and receiver and preserve the declared observations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.RuleObservations

open _root_.CategoryTheory
open Mettapedia.GSLT.LanguageDef.ModuleSource (ApplicationPolicy)
open AuthoredCompilation (ReadingOf DeclaredImage sourceSignatures infer)
open PresentedRoutes (DiagramReader Scheme)

variable {V : Type}

structure File (V : Type) where
  input : ModuleGrammar.Files String
  table : Table V
  grammar : String := ModuleGrammar.Notation.source
  policy : ApplicationPolicy := .nominal

namespace File

variable (f : File V)

def parses (depth : Nat) (mode : Nat) : Option (List Stage) :=
  if mode = 0 then
    Stage.inferred .empty f.grammar f.input f.policy .equational (fun _ => true)
      ContextualReduction.compatible depth
  else
    Stage.explore .empty f.grammar f.input f.policy .equational (fun _ => true)
      ContextualReduction.compatible sourceSignatures depth

def pick (rank : Nat) : Option Stage := do
  let (depth,index) := rank.unpair
  let (mode,ordinal) := index.unpair
  let entries ← f.parses depth mode
  entries[ordinal]?

def direct (rounds : Nat) (position : Nat := 0) := Nat.pair rounds (Nat.pair 0 position)

theorem picked_iff (t : DeclaredImage) :
    (∃ n A, f.pick n = some A ∧ A.result = t) ↔
      ReadingOf sourceSignatures .empty f.grammar f.input f.policy t := by
  constructor
  · rintro ⟨n,A,seen,rfl⟩
    unfold pick at seen
    dsimp only at seen
    obtain ⟨xs,parsed,selected⟩ := Option.bind_eq_some_iff.mp seen
    have mem : A ∈ xs := List.mem_of_getElem? selected
    unfold parses at parsed
    split at parsed
    · unfold Stage.inferred Stage.packed at parsed
      split at parsed
      · contradiction
      · rename_i batch done
        obtain rfl := Option.some.inj parsed
        obtain ⟨p,_,rfl⟩ := List.mem_map.mp mem
        have issued := (AuthoredCompilation.packed_at _ _ _ _ _ _ done _).mp p.property
        rw [Stage.retained]
        obtain ⟨k,ready⟩ := AuthoredCompilation.included issued
        obtain ⟨b,hb,hit⟩ := ready k le_rfl
        exact AuthoredCompilation.reading_of _ _ _ _ _ hb hit
    · exact (Stage.explore_iff ..).mp ⟨_,_,parsed,A,mem,rfl⟩
  · intro h
    obtain ⟨n,xs,done,A,mem,eq⟩ := (Stage.explore_iff .empty f.grammar f.input f.policy
      .equational (fun _ => true) ContextualReduction.compatible sourceSignatures t).mpr h
    obtain ⟨i,len,atSite⟩ := List.mem_iff_getElem.mp mem
    exact ⟨Nat.pair n (Nat.pair 1 i),A,by simp [pick,parses,done,len,atSite],eq⟩

def read (rank : Nat) : Option (Language V) := do
  let A ← f.pick rank
  if valid : f.table.wellPlaced A then some ⟨A,f.table,valid⟩ else none

end File

variable [DecidableEq V]

def edge (A B : Language V) (d : Structural.Table) (_ : Nat) :
    Option ((equality V).Arrow A B) :=
  match seen : d.interpret A.entry B.entry with
  | none => none
  | some f =>
    if h : agrees A.table B.table f then
      some ⟨⟨f,(agrees_iff _ _ _).mp h⟩,d.finite seen⟩
    else none

theorem edge_iff (A B : Language V) (d : Structural.Table) (n : Nat) :
    (edge A B d n).isSome ↔
      ∃ f, d.interpret A.entry B.entry = some f ∧ Preserves A.table B.table f := by
  unfold edge
  split
  · rename_i h; simp [h]
  · rename_i f h
    split <;> rename_i eq
    · exact ⟨fun _ => ⟨f,h,(agrees_iff A.table B.table f).mp eq⟩,fun _ => rfl⟩
    · simp [h,← agrees_iff,eq]

def reader (V : Type) [DecidableEq V] : DiagramReader (File V) Structural.Table (equality V) :=
  ⟨File.read,edge⟩

variable {n : Nat} (D : Scheme n Structural.Table) (files : Fin (n+1) → File V)

def direct (rounds tip : Nat) :=
  D.present (reader V) files (fun _ => File.direct rounds,fun _ => 0) tip

theorem interpreted {rounds tip : Nat} {p : D.Issued (reader V) files}
    (seen : direct D files rounds tip = some p) :
    ∃ k, D.search (reader V) files k = some p := by
  obtain ⟨k,h⟩ := D.reached (reader V) files (fun _ => File.direct rounds,fun _ => 0) tip
  exact ⟨k,h.trans seen⟩

theorem declared (p : D.Issued (reader V) files) (i : Fin (n+1)) :
    let A := p.data.objects i
    ReadingOf sourceSignatures .empty (files i).grammar (files i).input (files i).policy A.entry.result ∧
      A.table = (files i).table := by
  obtain ⟨k,h⟩ := p.spelling.1 i
  change (files i).read k = _ at h
  obtain ⟨a,choice,accepted⟩ := Option.bind_eq_some_iff.mp h
  split at accepted
  · rename_i ok
    have eq := Option.some.inj accepted
    have read := ((files i).picked_iff a.result).mp ⟨k,a,choice,rfl⟩
    dsimp only
    rw [← eq]
    exact ⟨read,rfl⟩
  · contradiction

#print axioms File.picked_iff
#print axioms edge_iff
#print axioms interpreted
#print axioms declared

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.RuleObservations
