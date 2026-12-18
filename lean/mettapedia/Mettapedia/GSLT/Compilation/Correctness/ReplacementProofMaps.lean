module

public import Mettapedia.GSLT.Compilation.Correctness.TypedProofMaps
public import Mettapedia.GSLT.Compilation.Correctness.ReplacementSearch

/-!
# Lifting a declaration exchange to the full family of typed roots

A sufficient condition is local to the rules. Every source formation
has a receiving formation with the same input, output and ordered
demands and an admissible ordering of its parameters. The receiving
annotations for all occurrences are then found together.

A formation can belong to a rule with no actual applications. Thus
the local condition is sufficient for transport of all proofs. The
exact criterion on inhabited applications is given by `full_iff`.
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

open SymbolMap (Choice reader Ticket)
open ModuleReplay (record)
open TypedFirings (visits)
open FormationChoices (authored)

variable {A B : Stage} (m : ReplacementMap A B)

def permutation : Interpretation := ⟨m.image.action,id,m.checked.rules.index⟩

def covered : Prop :=
  ∀ i : Choice A, A.entry.source.RespectsAt A.definition i.position.val i.annotations.collections →
    ∃ n j, j ∈ m.menu n i

theorem responses (ok : covered m) (a : List (Choice A)) (legal : A.entry.source.Respects (reader A) a) :
    ∃ b : List (Choice B), B.entry.source.Respects (reader B) b ∧ List.Forall₂ m.matching a b := by
  induction a with
  | nil => exact ⟨[],by simp [ModuleGrammar.Entry.Respects],.nil⟩
  | cons i xs ih =>
    obtain ⟨n,j,h⟩ := ok i (legal i List.mem_cons_self)
    obtain ⟨fits,ready⟩ := (m.menu_iff n i j).mp h
    obtain ⟨bs,kept,others⟩ := ih (fun x mem => legal x (List.mem_cons_of_mem _ mem))
    refine ⟨j :: bs,?_,.cons fits others⟩
    intro k mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact (FormationChoices.authored_iff _ _ _).mp ⟨n,ready⟩
    · exact kept k later

theorem destination (supply : Supplies m.image.action A.provider B.provider) (ok : covered m)
    (p : A.Visit) (valid : p.observed) :
    ∃ q : B.Visit, (permutation m).carries p q := by
  have move : ∃ sites, m.sends p.sites sites := by
    obtain ⟨tr,respects,same⟩ := valid
    obtain ⟨bs,kept,h⟩ := responses m ok (visits tr) respects
    exact ⟨bs.map (record (reader B)),visits tr,bs,same,rfl,kept,h⟩
  obtain ⟨sites,sent⟩ := move
  obtain ⟨q,read,verified,how,question,_⟩ := m.submitted supply p sites valid sent
  refine ⟨q,valid,verified,how,question.trans (Interpretation.question_id _).symm,?_⟩
  obtain ⟨_,_,assigned⟩ := Option.bind_eq_some_iff.mp read
  cases assigned
  exact ⟨rfl,rfl⟩

theorem lifts (supply : Supplies m.image.action A.provider B.provider) (ok : covered m) :
    ∃ a : Family.full A ⟶ Family.full B, Acts (permutation m) a.pick := by
  apply (possible ..).mpr
  intro i
  obtain ⟨q,yes⟩ := destination m supply ok i.val i.property
  obtain ⟨n,seen⟩ := Readback.annotated _ _ _ _ _ yes
  exact ⟨n,q,seen n le_rfl⟩

#print axioms responses
#print axioms lifts

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots
