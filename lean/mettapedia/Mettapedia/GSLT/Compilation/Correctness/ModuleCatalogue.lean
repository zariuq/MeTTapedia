module

public import Mettapedia.GSLT.Compilation.Correctness.ModuleEntries
public import Mettapedia.GSLT.Parsing.ClassAwareChartCertificate
public import Mettapedia.GSLT.Parsing.ClassAwareForestCatalogueIndexed
public import Mettapedia.GSLT.Parsing.ClassAwareForestCatalogueCoverage

/-!
# Reading all alternatives from a packed parse forest

The demand chart stops when it has reached a fixed point. Its reachable
forest supplies all certificates. The catalogue expands that forest, and
replay checks each expansion independently. A completed empty catalogue
means that no reading works. An incomplete chart or a cyclic catalogue
still admits the finite-height search of `ModuleGrammar.Plan`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Parsing
open ClassAwareParserPackCertificate (Certificate)

namespace Plan

variable {G : Grammar} (p : Plan G)

def candidates (xs : Input) (rounds : Nat) : Option (List Certificate) := do
  let input := codes xs
  let table := ClassAwareChartCertificate.tables p.machine input
  let forest ← ClassAwareChartCertificate.finishAt? G.profile p.machine table input rounds ⟨[],[]⟩
  let store ← ClassAwareForestCatalogueIndexed.catalogueIndexed? forest (fun _ => true) rounds
  let roots := PackedForestCatalogue.lookup store ⟨p.machine.lexical.startSort,0,input.length⟩
  return roots.filterMap ClassAwareForestCatalogue.restore

/-- Indexing by the result sort and the forest key preserves all
certificates in order, even at a bound before saturation. -/
theorem candidates_eq (xs : Input) (rounds : Nat) :
    p.candidates xs rounds = (do
      let f ← ClassAwareChartDemand.reference? G.profile p.machine (codes xs) rounds
      let store ← ClassAwareForestCatalogue.catalogue? f (fun _ => true) rounds
      let roots := PackedForestCatalogue.lookup store ⟨p.machine.lexical.startSort,0,(codes xs).length⟩
      return roots.filterMap ClassAwareForestCatalogue.restore) := by
  simp only [candidates,ClassAwareChartCertificate.finishAt?_eq,
    ClassAwareChartCertificate.fastFinish?_eq,ClassAwareForestCatalogueIndexed.catalogueIndexed?_eq,
    ClassAwareChartDemand.reference?]

#print axioms candidates_eq

theorem candidates_complete {xs : Input} {rounds : Nat} {cs : List Certificate}
    (finished : p.candidates xs rounds = some cs)
    {c t} (checked : p.replay xs c = some t) : c ∈ cs := by
  obtain ⟨r⟩ := (p.replay_iff xs c t).mp checked
  cases h : ClassAwareChartDemand.reference? G.profile p.machine (codes xs) rounds with
  | none => simp [candidates_eq,h] at finished
  | some f =>
    cases k : ClassAwareForestCatalogue.catalogue? f (fun _ => true) rounds with
    | none => simp [candidates_eq,h,k] at finished
    | some store =>
      simp [candidates_eq,h,k] at finished
      subst cs
      have present := (ClassAwareChartDemand.reference?_complete h t r.derivation).2
      rw [r.certificate_derivation] at present
      exact ClassAwareForestCatalogue.certificate_covered f (fun _ => true) rounds store k r present (fun _ _ => rfl)

end Plan

namespace Reader

variable (R : Reader) (rounds : Nat)

def catalogue (text : String) : Option (List (Certificate × Document)) :=
  match R.scan text with
  | none => some []
  | some xs => (R.plan.candidates xs rounds).map fun cs =>
      cs.filterMap (fun c => ((R.plan.replay xs c).bind (R.decode xs)).map (c,·))

theorem catalogue_iff {text : String} {files : List (Certificate × Document)}
    (ready : R.catalogue rounds text = some files) (c : Certificate) (d : Document) :
    (c,d) ∈ files ↔ R.check text c = some d := by
  cases h : R.scan text with
  | none =>
    simp [catalogue,h] at ready
    subst files
    simp [check,h]
  | some xs =>
    rw [catalogue,h] at ready
    obtain ⟨cs,found,rfl⟩ := Option.map_eq_some_iff.mp ready
    rw [check,h]
    change _ ↔ (R.plan.replay xs c).bind (R.decode xs) = some d
    constructor
    · intro m
      obtain ⟨b,_,seen⟩ := List.mem_filterMap.mp m
      obtain ⟨a,ok,e⟩ := Option.map_eq_some_iff.mp seen
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact ok
    · intro ok
      obtain ⟨t,replayed,_⟩ := Option.bind_eq_some_iff.mp ok
      exact List.mem_filterMap.mpr ⟨c,R.plan.candidates_complete found replayed,
        Option.map_eq_some_iff.mpr ⟨_,ok,rfl⟩⟩

/-- All independent file choices, retaining a certificate for every
file only once, regardless of how often the entry refers to it. -/
def imports : Texts → Option (List (List Certificate × Library))
  | [] => some [([],[])]
  | (key,text) :: tail =>
    (R.catalogue rounds text).bind fun first =>
    (imports tail).map fun rest =>
      first.flatMap fun head =>
        rest.map fun more => (head.1 :: more.1, (key,head.2) :: more.2)

theorem imports_iff {source : Texts} {options : List (List Certificate × Library)}
    (ready : R.imports rounds source = some options) (cs : List Certificate) (docs : Library) :
    (cs,docs) ∈ options ↔ R.library source cs = some docs := by
  induction source generalizing options cs docs with
  | nil =>
    obtain rfl := Option.some.inj ready
    cases cs <;> simp [library,eq_comm]
  | cons file rest ih =>
    obtain ⟨key,text⟩ := file
    rw [imports] at ready
    obtain ⟨heads,first,next⟩ := Option.bind_eq_some_iff.mp ready
    obtain ⟨tail,more,rfl⟩ := Option.map_eq_some_iff.mp next
    constructor
    · intro m
      obtain ⟨⟨c,d⟩,head,mem⟩ := List.mem_flatMap.mp m
      obtain ⟨⟨ks,ds⟩,others,same⟩ := List.mem_map.mp mem
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
      exact Option.bind_eq_some_iff.mpr ⟨d,(R.catalogue_iff rounds first _ _).mp head,
        Option.map_eq_some_iff.mpr ⟨_,(ih more ks ds).mp others,rfl⟩⟩
    · intro checked
      cases cs with
      | nil => cases checked
      | cons c ks =>
        rw [library] at checked
        obtain ⟨d,seen,next⟩ := Option.bind_eq_some_iff.mp checked
        obtain ⟨ds,read,rfl⟩ := Option.map_eq_some_iff.mp next
        exact List.mem_flatMap.mpr ⟨(c,d),(R.catalogue_iff rounds first _ _).mpr seen,
          List.mem_map.mpr ⟨(ks,ds),(ih more ks ds).mpr read,rfl⟩⟩

def entries (input : Files String) (policy : ApplicationPolicy) : Option (List (Parse × Entry)) :=
  (R.imports rounds input.library).bind fun deps =>
  (R.catalogue rounds input.main).map fun mains =>
    deps.flatMap fun libs => mains.filterMap fun doc =>
      (Entry.choose ⟨libs.2,doc.2⟩ policy).map fun e => (⟨libs.1,doc.1⟩,e)

theorem entry_mem {input : Files String} {policy : ApplicationPolicy} {es : List (Parse × Entry)}
    (finished : R.entries rounds input policy = some es) (p : Parse) (e : Entry) :
    (p,e) ∈ es ↔ R.entry input policy p = some e := by
  rw [entries] at finished
  obtain ⟨deps,read,h⟩ := Option.bind_eq_some_iff.mp finished
  obtain ⟨mains,doneMain,rfl⟩ := Option.map_eq_some_iff.mp h
  constructor
  · intro m
    obtain ⟨⟨cs,docs⟩,keep,m⟩ := List.mem_flatMap.mp m
    obtain ⟨⟨c,d⟩,main,kept⟩ := List.mem_filterMap.mp m
    obtain ⟨E,chosen,same⟩ := Option.map_eq_some_iff.mp kept
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    have lib := (R.imports_iff rounds read cs docs).mp keep
    have root := (R.catalogue_iff rounds doneMain c d).mp main
    simp [entry,load,lib,root,chosen]
  · intro h
    obtain ⟨docs,hs,choose⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ds,d⟩ := docs
    rw [load] at hs
    obtain ⟨lib,ok,more⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨root,seen,same⟩ := Option.map_eq_some_iff.mp more
    obtain ⟨rfl,rfl⟩ := Files.mk.inj same
    exact List.mem_flatMap.mpr ⟨(p.imports,lib),(R.imports_iff rounds read _ _).mpr ok,
      List.mem_filterMap.mpr ⟨(p.main,root),(R.catalogue_iff rounds doneMain _ _).mpr seen,
        Option.map_eq_some_iff.mpr ⟨_,choose,rfl⟩⟩⟩

theorem entries_iff {input : Files String} {policy : ApplicationPolicy} {es : List (Parse × Entry)}
    (finished : R.entries rounds input policy = some es) (e : Entry) :
    (∃ p, (p,e) ∈ es) ↔ R.Selects input policy e := by
  rw [← entry_iff]
  exact exists_congr fun p => R.entry_mem rounds finished p e

end Reader

end Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar
