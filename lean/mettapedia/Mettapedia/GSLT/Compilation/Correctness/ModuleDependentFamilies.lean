module

public import Mettapedia.GSLT.Compilation.Correctness.DependentData
public import Mettapedia.GSLT.Compilation.Correctness.ModuleTrees

/-!
# Dependent formation from the full grammar and imports

Check every selected declaration before asking about an individual
term. The formation witnesses include even unused declarations. Both
the enumeration of syntax trees and the completed parse forest yield
exactly the answers to the source typing question for each reading.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentFormation.Standard

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open FormationSensitiveRuleSignature (judgment)
open Mettapedia.GSLT.LanguageDef.ModuleSource.InductiveSyntax (Term)

variable (e : Entry)

def AllFormed : Prop :=
  ∀ i : (program e).Index, ∃ u, (rules e).isUniverse u ∧
    FormationSensitive.Typing (rules e) .nil ((program e).profile i).type (.head u)

/-- One certificate at each original declaration position. -/
abbrev EvidenceAt := Tower.Head × Evidence 0
abbrev EvidenceFor := (program e).Index → EvidenceAt

def checkedAll (proofs : EvidenceFor e) : Bool :=
  (List.finRange (program e).profiles.length).all fun i =>
    let (u,cert) := proofs i
    decide (Tower.IsUniverse u) && verifies e .nil ((program e).profile i).type (.head u) cert

theorem checkedAll_iff : (∃ proofs, checkedAll e proofs) ↔ AllFormed e := by
  constructor
  · rintro ⟨proofs,ok⟩ i
    obtain ⟨univ,valid⟩ := Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp ok i (List.mem_finRange _))
    have head : Tower.IsUniverse (proofs i).1 := of_decide_eq_true univ
    exact ⟨(proofs i).1,head,
      (formation _ _ |>.mp ((certificate_iff e _ _ _).mp ⟨_,valid⟩)).typing⟩
  · intro ready
    have witnesses : ∀ i : (program e).Index, ∃ d : EvidenceAt, Tower.IsUniverse d.1 ∧
        verifies e .nil ((program e).profile i).type (.head d.1) d.2 := by
      intro i
      obtain ⟨u,univ,formed⟩ := ready i
      obtain ⟨cert,accepted⟩ := (certificate_iff e .nil ((program e).profile i).type (.head u)).mpr
        ((formation _ _).mpr ⟨.nil,formed⟩)
      exact ⟨⟨u,cert⟩,univ,accepted⟩
    choose certificates checked using witnesses
    exact ⟨certificates,List.all_eq_true.mpr (fun i _ =>
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true (checked i).1,(checked i).2⟩)⟩

/-- All the displayed types and the queried term have finite evidence. -/
def Verified (t a : Term) : Prop :=
  ∃ declarations cert, checkedAll e declarations ∧ check e t a cert

def SourceTyping (t a : Term) : Prop :=
  AllFormed e ∧ ∃ x y, e.read t = some x ∧ e.read a = some y ∧
    FormationSensitive.Judgment (rules e) .nil x y

theorem verified_iff (t a : Term) : Verified e t a ↔ SourceTyping e t a := by
  have domain : Verified e t a ↔ (∃ certs, checkedAll e certs) ∧ (∃ cert, check e t a cert) :=
    ⟨fun ⟨ds,c,fd,fc⟩ => ⟨⟨ds,fd⟩,⟨c,fc⟩⟩,
      fun ⟨⟨ds,fd⟩,⟨c,fc⟩⟩ => ⟨ds,c,fd,fc⟩⟩
  rw [domain,checkedAll_iff,check_iff]
  exact and_congr_right (fun _ => exists_congr fun _ =>
    exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ => formation _ _)

theorem data_all (d : Data) : AllFormed d.entry := d.sites

end Mettapedia.GSLT.Compilation.Correctness.DependentFormation.Standard

namespace Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.Reader

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open DependentFormation (Environment Selected resolveEntry)
open DependentFormation.Standard (defaults Verified SourceTyping verified_iff)
open InductiveSyntax (Term)

variable {H : Type} (R : Reader) (input : Files String) (policy : ApplicationPolicy)

/-- All imports are read by the same grammar. The actual module entry
selects a family of dependent profiles. -/
def families (E : Environment H) (policy : ApplicationPolicy) (trees : Files Atom) :
    Option (Selected E) := do
  let docs ← readFiles trees
  resolveEntry E (presentations docs.library) docs.main.presentation policy

def Presents {E : Environment H} (e : Selected E) : Prop :=
  ∃ docs, R.Decodes input docs ∧
    DependentFormation.select (presentations docs.library) docs.main.presentation policy =
      .ok (e.name,e.value)

theorem interprets_families {E : Environment H} (e : Selected E) :
    (∃ p, R.interpret input (families E policy) p = some e) ↔ R.Presents input policy e := by
  have atTree (p : Parse) :
      R.interpret input (families E policy) p =
        (R.load input p.imports p.main).bind (fun ds =>
          resolveEntry E (presentations ds.library) ds.main.presentation policy) := by
    rw [interpret,← R.read_files,Option.bind_assoc]
    rfl
  constructor
  · rintro ⟨p,h⟩
    rw [atTree] at h
    obtain ⟨docs,parsed,selected⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨docs,(R.load_iff input docs).mpr ⟨_,_,parsed⟩,
      (DependentFormation.resolveEntry_iff _ _ _ e).mp selected⟩
  · rintro ⟨docs,parsed,selected⟩
    obtain ⟨cs,c,done⟩ := (R.load_iff input docs).mp parsed
    refine ⟨⟨cs,c⟩,?_⟩
    rw [atTree]
    exact Option.bind_eq_some_iff.mpr ⟨docs,done,(DependentFormation.resolveEntry_iff _ _ _ e).mpr selected⟩

theorem family_enumeration {E : Environment H} (e : Selected E) :
    (∃ n p, (p,e) ∈ R.enumerate input (families E policy) n) ↔ R.Presents input policy e :=
  (R.enumerate_iff input _ _).trans ((R.interpret_iff input _ _).symm.trans
    (R.interprets_families input policy e))

theorem family_forest {E : Environment H} {rounds : Nat} {outputs}
    (done : R.packed input rounds (families E policy) = some outputs) (e : Selected E) :
    (∃ p, (p,e) ∈ outputs) ↔ R.Presents input policy e :=
  (R.packed_iff input rounds done _).trans ((R.interpret_iff input _ _).symm.trans
    (R.interprets_families input policy e))

theorem dependent_formation (t a : Term) :
    (∃ e, (∃ n p, (p,e) ∈ R.enumerate input (families defaults policy) n) ∧ Verified e t a) ↔
      ∃ e, R.Presents input policy e ∧ SourceTyping e t a :=
  exists_congr fun e => and_congr (R.family_enumeration input policy e) (verified_iff e t a)

theorem dependent_forest {rounds : Nat} {outputs}
    (done : R.packed input rounds (families defaults policy) = some outputs) (t a : Term) :
    (∃ e, (∃ p, (p,e) ∈ outputs) ∧ Verified e t a) ↔
      ∃ e, R.Presents input policy e ∧ SourceTyping e t a :=
  exists_congr fun e => and_congr (R.family_forest input policy done e) (verified_iff e t a)

end Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.Reader

#print axioms Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.Reader.dependent_formation
#print axioms Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.Reader.dependent_forest
