import Mettapedia.GSLT.Compilation.Correctness.CertifiedJudgments

/-!
# Concrete installations, premises and refusal checks

An installation is indexed by the requested application and retains
the original derivation. The first projection of a returned stage is
checked independently of the discovery procedure.
-/

set_option autoImplicit false
set_option maxRecDepth 85000
set_option maxHeartbeats 600000

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Partitions

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open ModuleGrammar

def issued (name : String) (ok : (statement name).isSome) : ModuleAt files (request name) :=
  (first name).get (by rwa [← first_entry, Option.isSome_map] at ok)

theorem issued_eq (name : String) (ok : (statement name).isSome) :
    first name = some (issued name ok) := (Option.some_get _).symm

theorem issued_entry (name : String) (ok : (statement name).isSome) :
    statement name = some (issued name ok).entry := by
  rw [← first_entry,issued_eq name ok,Option.map_some]

theorem of_give {name : String} (ok : give name = some true) :
    (statement name).isSome := by
  unfold give at ok
  obtain ⟨_,someD,_⟩ := Option.map_eq_some_iff.mp ok
  exact Option.isSome_of_eq_some someD

def bagEntry := issued "BagEntry" (of_give bag)
def setEntry := issued "SetEntry" (of_give sets)
def vectorEntry := issued "VectorEntry" (of_give vector)
def flat := issued "Flat" flat_installed
def wrapped := issued "Wrapped" wrapped_installed
def conditional := issued "Claims" claims_installed

theorem no_relabelling {x y : String} (a : ModuleAt files (request x)) (b : ModuleAt files (request y))
    (different : x ≠ y) : a.family ≠ b.family := by
  obtain ⟨_,_,left⟩ := a.evidence.1
  obtain ⟨_,_,right⟩ := b.evidence.1
  intro same
  rw [same] at left
  exact distinct left (fun eq => different (List.cons.inj eq).1) right

def corrupt : Reader.Parse := ⟨[],.lexical 0 .any 1 1⟩

theorem corrupt_refused : Notation.reader.fileTrees files corrupt = none := by
  have refuse (r : Reader) (t : String) (xs : Input) (ok : r.scan t = some xs) :
      r.fileTrees ⟨[],t⟩ corrupt = none := by
    have h : r.plan.replay xs (.lexical 0 .any 1 1) = none := rfl
    simp [Reader.fileTrees,corrupt,Reader.trees,Reader.syntaxTree,ok,h]
  exact refuse _ _ _ scan_source

def scope (n : Nat) : RuleBindingSpec where
  dependencies := [("S",[.base "T"]),("U",[.base "T"])]
  occurrences := [⟨"S",.premise 0 0 0,[],[.bvar 0]⟩,⟨"S",.left,[0,0],[.bvar n]⟩,
    ⟨"U",.premise 0 0 1,[],[.bvar 0]⟩,⟨"U",.right,[0,0],[.bvar 0]⟩]

def bodyData (d : AuthoredCompilation.Declaration) : Option (TypedSourceContexts.Context × RuleBindingSpec) :=
  d.installation.chosen.rules[6]?.map fun r =>
    ((AuthoredFormation.RuleSite.output _ _ r).typeContext,r.arguments)

section
set_option maxHeartbeats 0
set_option maxRecDepth 85000

theorem body : (statement "BagEntry").bind bodyData =
    some ([("S",.base "T"),("U",.base "T")],scope 0) := by kernel_reflexivity

theorem wrong_index : ((statement "BagEntry").map fun d =>
    checkStep .empty d.language sourceTerm (proof 2)) = some none := by kernel_reflexivity

end

theorem wrong_scope : (statement "BagEntry").bind bodyData ≠
    some ([("S",.base "T"),("U",.base "T")],scope 1) := by
  rw [body]
  decide

theorem wrong_event (a : ModuleAt files (request "BagEntry")) (issued : first "BagEntry" = some a)
    (order : Nat → Bool) :
    ¬ ScopedContexts.fires .presentation order (a.result .empty).program
        sourceTerm (proof 2) original := by
  intro fired
  have observed := (a.firings .empty .presentation order _ _ _).mp fired
  have check := (checkStep_eq_some_iff .empty a.definition (proof 2)).mpr observed
  have bad := wrong_index
  rw [← first_entry,issued,Option.map_some,Option.map_some,Option.some.injEq] at bad
  exact nomatch bad.symm.trans check

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Partitions
