module

public import Mettapedia.GSLT.Compilation.Correctness.ModuleNotation
public import Mettapedia.GSLT.Compilation.IndexedDataFormationGuest

/-!
# Indexed formation from a whole textual module

The indexed-data reader inspects the actual inductive family
declarations, before any projection to ordinary rewrite rules. Its
current source profile is the two-family, closed Nat/Vec telescope.
A renamed family is allowed when all the corresponding profiles match.

Each selected parse retains its certificate. An unrecognized symbol,
a negative formation verdict and a chart that has not finished remain
distinct outcomes.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.Reader

open Mettapedia.GSLT.Parsing.ClassAwareParserPackCertificate (Certificate)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.ModuleSource.InductiveSyntax (Term)
open Mettapedia.GSLT.Compilation.IndexedDataFormation
open Mettapedia.GSLT.LanguageDef.IndexedInductive.Guest.AppendTyping

variable (R : Reader) (input : String)

def indexed (term type : Term) (rounds : Nat) : Option (List (Certificate × Option Bool)) :=
  (R.catalogue rounds input).map fun docs => docs.filterMap fun doc =>
    (install doc.2.presentation).map fun p => (doc.1,p.answer? term type)

variable {R input} {term type : Term} {rounds : Nat} {outputs : List (Certificate × Option Bool)}

theorem indexed_at (h : R.indexed input term type rounds = some outputs)
    (c : Certificate) (result : Option Bool) :
    (c,result) ∈ outputs ↔ ∃ d : Document, R.check input c = some d ∧
      ∃ p, install d.presentation = some p ∧ p.answer? term type = result := by
  obtain ⟨docs,ready,rfl⟩ := Option.map_eq_some_iff.mp h
  constructor
  · intro m
    obtain ⟨⟨k,d⟩,mem,hit⟩ := List.mem_filterMap.mp m
    obtain ⟨p,accepted,found⟩ := Option.map_eq_some_iff.mp hit
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj found
    exact ⟨d,(R.catalogue_iff rounds ready _ _).mp mem,p,accepted,rfl⟩
  · rintro ⟨d,seen,p,accepted,rfl⟩
    exact List.mem_filterMap.mpr ⟨(c,d),(R.catalogue_iff rounds ready _ _).mpr seen,
      Option.map_eq_some_iff.mpr ⟨_,accepted,rfl⟩⟩

/-- The semantic side names the telescope and the source formation
relation independently of both the chart and the six emitted rules. -/
theorem indexed_iff (h : R.indexed input term type rounds = some outputs) :
    (∃ c, (c,some true) ∈ outputs) ↔
      ∃ d : Document, R.Reads input d ∧
        ∃ n v slots,
          IndexedNatVecSource.select d.presentation = some (n,v) ∧
          telescopeNames n v = some slots ∧ slots.labels.names.Nodup ∧
          IndexedNatVecSource.check slots.scopeNames d.presentation = true ∧
          LanguageDef.DependentSignatures.declarations n ++
            LanguageDef.DependentSignatures.declarations v = slots.profiles ∧
          ∃ x a, slots.labels.read term = some x ∧ slots.labels.read type = some a ∧ Forms x a := by
  constructor
  · rintro ⟨c,m⟩
    obtain ⟨d,read,p,installed,yes⟩ := (indexed_at h c _).mp m
    have formed := (answer_iff installed term type).mp yes
    obtain ⟨n,v,l,select,role,rfl⟩ := (install_iff _ _).mp installed
    obtain ⟨s,tel,rfl,names,checked,shape⟩ := (roles_iff _ _ _ _).mp role
    exact ⟨d,(R.reads_iff _ _).mpr ⟨_,read⟩,n,v,s,select,tel,names,checked,shape,formed⟩
  · rintro ⟨d,read,n,v,s,select,tel,names,checked,shape,formed⟩
    obtain ⟨c,seen⟩ := (R.reads_iff _ _).mp read
    have installed : install d.presentation = some ⟨s.labels,program⟩ :=
      (install_iff _ _).mpr ⟨n,v,s.labels,select,
        (roles_iff _ _ _ _).mpr ⟨s,tel,rfl,names,checked,shape⟩,rfl⟩
    exact ⟨c,(indexed_at h c _).mpr
      ⟨d,seen,_,installed,(answer_iff installed _ _).mpr formed⟩⟩

theorem indexed_guest (h : R.indexed input term type rounds = some outputs)
    {c : Certificate} (m : (c,some true) ∈ outputs) :
    ∃ d : Document, ∃ p x a, R.check input c = some d ∧ install d.presentation = some p ∧
      (p.labels.read term).bind denote = some x ∧ (p.labels.read type).bind denote = some a ∧
      Selected.Typed .nil x a := by
  obtain ⟨d,read,p,installed,accepted⟩ := (indexed_at h c _).mp m
  obtain ⟨x,a,rx,ra,typed⟩ := answer_guest installed accepted
  exact ⟨d,p,x,a,read,installed,rx,ra,typed⟩

end Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.Reader
