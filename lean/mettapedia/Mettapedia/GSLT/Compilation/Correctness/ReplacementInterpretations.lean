module

public import Mettapedia.GSLT.Control.OperatorTemplates
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ReplacementTyping
public import Mettapedia.OSLF.MeTTaIL.ScopedPattern

/-!
# Constructor replacements as typed operation expressions

`Image` is directly `SignatureInterpretation.ReplacementPlan` (the canonical
plan backing `DerivedSigMor`-based elaboration). Applying `planArgAction` once
to distinct formal positions produces the open operator-template expression
whose simultaneous substitution agrees with the declaration transformation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations

open Mettapedia.OSLF.MeTTaIL Syntax
open ContextSubstitution (substitute substituteList_eq_map)
open LanguageDef.ModuleSource
open LanguageDef.ModuleSource.SignatureInterpretation
open LanguageDef.ModuleSource.InterpretationAgreement
open LanguageDef.WellSorted (ArgumentsHaveTypes)
open Control.OperatorTemplates (Rule Action slots build lookup term args)

abbrev Image := ReplacementPlan

def read (old new : GrammarRule) : Option (Image old new) :=
  buildReplacementPlan old new

variable {old new : GrammarRule} (r : Image old new)

theorem read_iff : (read old new).isSome ↔ checkReplacementTyping old new :=
  Iff.rfl

theorem read_complete : read old new = some r :=
  buildReplacementPlan_complete r

def parameters (n : ℕ) := (List.range n).map Pattern.bvar

theorem parameter_scope (n : ℕ) : Pattern.isWellScopedListAt n (parameters n) := by
  rw [ScopedPattern.isWellScopedListAt_eq_true_iff]
  intro x mem
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
  exact decide_eq_true (List.mem_range.mp hi)

theorem specialize (xs : List Pattern) (n : ℕ) (len : xs.length = n) :
    (parameters n).map (substitute (slots xs)) = xs := by
  subst n
  apply List.ext_getElem (by simp [parameters])
  intro i _ hi
  simp [parameters,substitute,slots,List.getElem?_eq_getElem hi]

namespace Image

abbrev assign := planArgAction r

theorem typed (r : Image old new) : checkReplacementTyping old new = true := by
  simp [checkReplacementTyping, buildReplacementPlan_complete r]

theorem packed (unnamed : namedArguments? old new = false) :
    ∃ a s k, new.params = [.simple a (.collection k (.base s))] ∧
      r.assign = (fun xs => [.collection k xs none]) := by
  cases r with
  | permute _ _ _ _ _ hNamed _ _ _ _ _ =>
      exact absurd (unnamed.symm.trans hNamed) (by decide)
  | pack k s a _ _ _ _ hNew =>
      exact ⟨a, s, k, hNew, rfl⟩

abbrev body := Pattern.apply new.label (r.assign (parameters old.params.length))

theorem body_scoped : r.body.isWellScopedAt old.params.length := by
  rw [body,Pattern.isWellScopedAt]
  cases named : namedArguments? old new with
  | true =>
    have perm := planArgAction_named_occurrences (arguments := parameters old.params.length) r named (by simp [parameters])
    rw [ScopedPattern.isWellScopedListAt_eq_true_iff]
    exact fun x hx => (ScopedPattern.isWellScopedListAt_eq_true_iff ..).mp (parameter_scope _)
      x (perm.mem_iff.mp hx)
  | false =>
    obtain ⟨a,s,k,_,pack⟩ := r.packed named
    simp [pack,Pattern.isWellScopedAt,Pattern.isWellScopedListAt,parameter_scope]

def rule : Rule := ⟨old.label,old.params.length,r.body,r.body_scoped⟩
def action : Action := [r.rule]

theorem instantiate (xs : List Pattern) (len : xs.length = old.params.length) :
    substitute (slots xs) r.body = .apply new.label (r.assign xs) := by
  rw [body,substitute,substituteList_eq_map]
  apply congrArg (Pattern.apply new.label)
  cases named : namedArguments? old new with
  | false =>
    obtain ⟨a,s,k,_,pack⟩ := r.packed named
    simp only [pack,List.map_cons,List.map_nil,substitute,substituteList_eq_map,specialize xs _ len]
  | true =>
    rw [assign, planArgAction_named_eq r named (parameters old.params.length) (by simp [parameters]) Pattern.fvar,
      planArgAction_named_eq r named xs len Pattern.fvar, List.map_map]
    refine List.map_congr_left fun name mem => ?_
    have inside := List.idxOf_lt_length_of_mem ((namedArguments_parameter_occurrences named).mem_iff.mp mem)
    rw [List.length_map] at inside
    have here : (old.params.map paramName).idxOf name < xs.length := len.symm ▸ inside
    simp [parameters,List.getElem?_map,List.getElem?_eq_getElem here,
      List.getElem?_eq_getElem (show (old.params.map paramName).idxOf name <
        (List.range old.params.length).length by simpa using inside),substitute,slots]

theorem selects (xs : List Pattern) (len : xs.length = old.params.length) :
    build r.action old.label xs = .apply new.label (r.assign xs) := by
  have found : lookup r.action old.label xs.length = some r.rule := by
    simp [lookup,action,rule,len]
  simp only [build,found,rule,r.instantiate xs len]

theorem retains {c : String} (different : c ≠ old.label) (xs : List Pattern) :
    build r.action c xs = .apply c xs := by
  simp [build,lookup,action,rule,Ne.symm different]

theorem arguments {L : Syntax.LanguageDef.Source} {F : LanguageDef.WellSorted.FreeTypeContext}
    {Γ xs} (ok : ArgumentsHaveTypes L F Γ xs old.params) :
    build r.action old.label xs = .apply new.label (r.assign xs) ∧
    ArgumentsHaveTypes L F Γ (r.assign xs) new.params ∧ old.category = new.category :=
  ⟨r.selects xs ok.length_eq, planArgAction_typed r ok, r.category_eq⟩

end Image

#print axioms Image.instantiate
#print axioms Image.arguments

end Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations
