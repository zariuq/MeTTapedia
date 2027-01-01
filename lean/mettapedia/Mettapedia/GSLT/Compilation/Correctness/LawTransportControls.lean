module

public import Mettapedia.GSLT.Compilation.Correctness.LawTransport
public import Mettapedia.GSLT.Compilation.Correctness.OccurrenceTransportControls

/-!
# A conditional equation with two calls in local scopes

Both child calls start at position zero. The receiving language adds
a constructor, moves the outer law and gives each
call a distinct rule. A provider offers B where A is required. The
declared alias is needed to justify that particular receipt.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.TypedConversion.Law.Examples

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep Engine
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType)
open TypedOccurrences.EmptySort (obj constant a b)
open TypedFirings (compile)
open ResolvedEquations (accept)
open Mettapedia.GSLT.Compilation.Correctness.TypedConversion.Splits (child aliasLaw pairEq pairTest offered otherClaim installed)

def call := Premise.scopedStep ⟨[obj],obj,a,b⟩
def gate : Equation := ⟨"Gate",[],[call,call],a,b,some ⟨[],[]⟩⟩

def first := LanguageDef.Source.ofRows "First" [.plain "T"]
  [constant "A",constant "B"] [gate,aliasLaw] [child "Use"]
def second := LanguageDef.Source.ofRows "Second" [.plain "T"]
  [constant "C",constant "A",constant "B"] [aliasLaw,gate] [child "Left",child "Right"]

def old := (TypedOccurrenceReader.read first [⟨"ok",[obj]⟩]).toOption.get (by decide +kernel)
def new := (TypedOccurrenceReader.read second [⟨"ok",[obj]⟩]).toOption.get (by decide +kernel)
def use := (ModuleReplay.accept old {position := 0}).get (by decide +kernel)
def left := (ModuleReplay.accept new {position := 0}).get (by decide +kernel)
def right := (ModuleReplay.accept new {position := 1}).get (by decide +kernel)
def oldLaw := (accept first old ⟨⟨0,by decide⟩,{},[]⟩).get (by decide +kernel)
def newLaw := (accept second new ⟨⟨1,by decide⟩,{},[]⟩).get (by decide +kernel)

def before : Bool → old.sites.Site := fun _ => use
def after : Bool → new.sites.Site := fun i => if i then right else left
def ask (i : Bool) : Tree Bool :=
  .call ⟨a,a,b,b,b⟩ (.rule i [] [.query otherClaim []]) [] []
def children := [ask false,ask true]
def receipt := ResolvedEquations.Use.Receipt.rule [] []

private theorem sameFormation {x y : Except String TypedOccurrences.Formation}
    (f : TypedOccurrences.Formation) (h : x.toOption = some f) (g : y.toOption = some f) : x = y := by
  cases x <;> cases y <;> simp [Except.toOption] at *
  grind

theorem retained : Retains oldLaw newLaw .forward := by
  constructor
  · decide +kernel
  · exact sameFormation ⟨obj,obj,[],[.call [obj] obj obj,.call [obj] obj obj]⟩
      (by decide +kernel) (by decide +kernel)

theorem issued :
    Source oldLaw .forward .all (HasType first .empty) [] a b receipt
      offered old.sites pairEq (Tree.relabelList before children) :=
  (replay oldLaw .forward .all [] a b receipt offered old.sites
    (Tree.relabelList before children) (OpenTypingSearch.typed first .empty) pairTest).sound 5
      (by decide +kernel)

theorem aligned : Aligned old.sites new.sites before after (.each children) := by
  have action (i : Bool) : Corresponds (compile .empty old.sites) (compile .empty new.sites)
      (before i) (after i) [] := by
    refine ⟨?_,?_,?_,?_,fun _ _ _ _ known => False.elim (known rfl),?_⟩
    · change ScopedPremiseCorrespondence.RequestInputs.encode .schematic (new.sites.rule (after i)) =
        ScopedPremiseCorrespondence.RequestInputs.encode .schematic (old.sites.rule (before i))
      have l : new.sites.rule left = child "Left" := by decide +kernel
      have r : new.sites.rule right = child "Right" := by decide +kernel
      have o : old.sites.rule use = child "Use" := by decide +kernel
      cases i <;> simp only [before,after,l,r,o,Bool.false_eq_true,↓reduceIte] <;> rfl
    all_goals cases i <;> decide +kernel
  intro u mem
  change u ∈ [(false,[]),(true,[])] at mem
  rcases List.mem_cons.mp mem with rfl | m
  · exact action _
  cases List.mem_singleton.mp m
  exact action _

theorem typed {Γ p c} (ok : HasType first .empty Γ p c) : HasType second .empty Γ p c :=
  ok.of_terms_subset (by
    change [constant "A",constant "B"] ⊆ [constant "C",constant "A",constant "B"]
    exact List.subset_cons_of_subset _ (List.Subset.refl _))

theorem ports (l : LanguageDef.Source) (env : RelationEnv) (U : EquationClosure.Theory) :
    (Tree.obligations children).available env l U ↔ [b] ∈ env.tuples "ok" [a] ∧ U.r b a := by
  have same : Tree.obligations children = Splits.changed.ports := rfl
  rw [same]
  exact Splits.obligations l env U

theorem original :
    Source oldLaw .forward .all (HasType first .empty) [] a b receipt
      offered old.sites (equivalentSetoid offered first) (Tree.relabelList before children) := by
  apply (support issued).2
  rw [Tree.obligations_relabel,ports]
  exact ⟨by decide +kernel,installed first (by decide +kernel)⟩

theorem moved_iff (env : RelationEnv) (U : EquationClosure.Theory) :
    Source newLaw .forward .all (HasType second .empty) [] a b receipt
      env new.sites U (Tree.relabelList after children) ↔
      [b] ∈ env.tuples "ok" [a] ∧ U.r b a :=
  (source_iff_ports retained typed aligned original).trans (ports ..)

theorem replayed :
    ∃ n, (replay newLaw .forward .all [] a b receipt offered new.sites
      (Tree.relabelList after children) (OpenTypingSearch.typed second .empty)
      (conditional offered second [a,b])).run n = true := by
  rw [replay_iff_ports _ _ retained typed aligned original,ports]
  exact ⟨by decide +kernel,installed second (by decide +kernel)⟩

theorem absent :
    ¬ Source newLaw .forward .all (HasType second .empty) [] a b receipt
      .empty new.sites (equivalentSetoid .empty second) (Tree.relabelList after children) := by
  rw [moved_iff]
  exact fun h => (by decide +kernel : [b] ∉ RelationEnv.empty.tuples "ok" [a]) h.1

theorem without_conversion :
    ¬ Source newLaw .forward .all (HasType second .empty) [] a b receipt
      offered new.sites ⊥ (Tree.relabelList after children) := by
  rw [moved_iff]
  exact fun h => (by decide : b ≠ a) h.2

#print axioms aligned
#print axioms original
#print axioms replayed
#print axioms moved_iff
#print axioms absent
#print axioms without_conversion

#print axioms issued
#print axioms retained

end Mettapedia.GSLT.Compilation.Correctness.TypedConversion.Law.Examples
