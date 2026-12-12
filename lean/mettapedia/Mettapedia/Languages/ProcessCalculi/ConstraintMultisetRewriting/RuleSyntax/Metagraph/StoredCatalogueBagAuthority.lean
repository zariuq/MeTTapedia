module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CatalogueBagAuthority
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.StoredBagConfluenceEdits

/-! # Selected stored rules and guarded catalogue updates
Only explicitly selected code atoms contribute their literal bag
rules. The core authority checks use data premises that are independent
of the syntax used to represent those rule atoms. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CatalogueBag.Stored
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open BagConfluenceEdits.Reflected (SelectedStep decoded_step)
open Mettapedia.Logic.Relation (Confluent)
open StoredBagRules (decode)
variable {P : Type}

/-- Ordinary interpreted rule atoms are explicitly selected for the
current catalogue. A rule-shaped atom outside those lists does not
become executable. Installed edit alternatives are separate rules with
the same ordinary take/read/make interpretation. -/
def Step (sites : List (P × List Pattern)) (changes : List (Positive.Entry P Pattern))
    (s t : World P Pattern) : Prop :=
  (∃ catalogue ∈ sites, s.1=catalogue.1 ∧ t.1=catalogue.1 ∧ SelectedStep catalogue.2 s.2 t.2) ∨
    Positive.Step changes s t

def compiled (sites : List (P × List Pattern)) (changes : List (Positive.Entry P Pattern)) :=
  (sites.flatMap fun (k,body) => (body.filterMap decode).map (fun r => (⟨k,k,r⟩ : Entry P Pattern))) ++
    changes.map Positive.compile

theorem step_exact (sites : List (P × List Pattern)) (changes : List (Positive.Entry P Pattern))
    (s t : World P Pattern) : Step sites changes s t ↔ CatalogueBag.Step (compiled sites changes) s t := by
  constructor
  · rintro (⟨⟨k,body⟩,mem,here,there,run⟩|edit)
    · obtain ⟨r,rule,rest,source,target⟩ := (decoded_step ..).mp run
      exact ⟨⟨k,k,r⟩,List.mem_append_left _ (List.mem_flatMap.mpr ⟨(k,body),mem,
        List.mem_map_of_mem rule⟩),here,there,rest,source,target⟩
    · obtain ⟨e,mem,here,there,done_⟩ := (Positive.compile_exact ..).mp edit
      exact ⟨e,List.mem_append_right _ mem,here,there,done_⟩
  · rintro ⟨e,mem,here,there,rest,before,after⟩
    rcases List.mem_append.mp mem with source|edit
    · obtain ⟨⟨k,body⟩,declared,inside⟩ := List.mem_flatMap.mp source
      obtain ⟨r,rule,rfl⟩ := List.mem_map.mp inside
      exact .inl ⟨(k,body),declared,here,there,(decoded_step ..).mpr ⟨r,rule,rest,before,after⟩⟩
    · exact .inr ((Positive.compile_exact ..).mpr ⟨e,edit,here,there,rest,before,after⟩)

theorem checks [DecidableEq P] (p : P → Nat) (w : Pattern → Nat)
    (sites : List (P × List Pattern)) (changes : List (Positive.Entry P Pattern)) :
    CatalogueBag.check p w (compiled sites changes)=true ↔
      CatalogueBag.decreases p w (compiled sites changes)=true ∧ Confluent (Step sites changes) := by
  have eq : CatalogueBag.Step (compiled sites changes)=Step sites changes :=
    funext₂ (fun s t => propext (step_exact sites changes s t).symm)
  rw [CatalogueBag.check_exact,eq]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CatalogueBag.Stored
