module

public import Mettapedia.GSLT.Compilation.EvaluationPublicCoverage
public import Mettapedia.OSLF.MeTTaIL.GeneralFirstOrderProfile

/-! # Decidable recognition of ordinary evaluator guests -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
open Mettapedia.OSLF.MeTTaIL
open Syntax
open GeneralFirstOrderProjection (FirstOrder checkFirstOrder checkFirstOrderArguments checkFirstOrder_sound)
open Control.AuthoredEvaluation (Machine deriveModule)
open LanguageDef.ModuleSource (ApplicationPolicy)

def declaredHead (l : LanguageDef.Source) : Pattern → Bool
  | .apply h _ => l.terms.any fun g => g.label == h
  | _ => false

private theorem recognized_head (l : LanguageDef.Source) (p : Pattern) :
    declaredHead l p = true ↔ ∃ g ∈ l.terms, ∃ args, p = .apply g.label args := by
  cases p <;> simp [declaredHead]
  constructor <;> rintro ⟨g,mem,h⟩ <;> exact ⟨g,mem,h.symm⟩

private theorem checked_tree {p : Pattern} : checkFirstOrder p = true ↔ FirstOrder p := by
  refine ⟨checkFirstOrder_sound,?_⟩
  intro shape
  induction shape with
  | metavariable x => simp [checkFirstOrder]
  | constructor h xs children ih =>
    rw [checkFirstOrder]
    clear children
    induction xs with
    | nil => simp [checkFirstOrderArguments]
    | cons x xs rec_ => simp [checkFirstOrderArguments,ih _ List.mem_cons_self,rec_ (fun y mem => ih y (List.mem_cons_of_mem _ mem))]

open LanguageDef.ModuleSource.ContextualApplications (Unapplied Resolved)

def ordinarySourceCheck (l : LanguageDef.Source) : Bool :=
  l.terms.all (fun g => (SortedExecution.ordinaryParams g && !LanguageDef.WellSorted.usesBareCollection? g) &&
      g.label != Pattern.evalHead) &&
    l.rewrites.all (fun r => declaredHead l r.left && r.premises.isEmpty && r.bindings.isNone &&
      checkFirstOrder r.left && checkFirstOrder r.right && (Unapplied.test r.left && Unapplied.test r.right))

/-- Exact recognition of the source fragment of the preparation theorem. -/
theorem ordinarySourceCheck_iff (l : LanguageDef.Source) :
    ordinarySourceCheck l = true ↔ OrdinarySource l ∧ FirstOrderRows l := by
  simp only [ordinarySourceCheck,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true',recognized_head,
    List.isEmpty_iff,Option.isNone_iff_eq_none,checked_tree,bne_iff_ne,Unapplied.test_iff]
  constructor
  · rintro ⟨terms,rules⟩
    refine ⟨⟨fun g h => (terms g h).1,fun r h => (rules r h).1.1.1.1.1,fun r h => ?_,
      ⟨fun g h => (terms g h).2,fun r h => ?_⟩⟩,fun r h => ?_⟩
    · obtain ⟨⟨⟨⟨_,q⟩,b⟩,lhs⟩,_⟩ := (rules r h).1
      exact ⟨q,b,lhs.binderFree⟩
    · obtain ⟨⟨⟨⟨_,b⟩,_⟩,_⟩,a,t⟩ := rules r h
      exact .implicit b a t
    · obtain ⟨⟨⟨⟨_,q⟩,_⟩,a⟩,b⟩ := (rules r h).1
      exact ⟨q,a,b⟩
  · rintro ⟨src,fo⟩
    refine ⟨fun g mem => ⟨src.ordinary g mem,src.scopes.regular g mem⟩,fun r h => ?_⟩
    obtain ⟨q,a,b⟩ := fo r h
    refine ⟨⟨⟨⟨⟨src.headed r h,q⟩,(src.direct r h).2.1⟩,a⟩,b⟩,?_⟩
    cases src.scopes.resolved r h with
    | implicit _ s t => exact ⟨s,t⟩
    | declared d _ => rw [(src.direct r h).2.1] at d; contradiction

theorem prepares_of_guest_check {lib : ModuleProgram.Library} {source : LanguageDef.ModuleSource.Module} {text root : String}
    {policy : ApplicationPolicy} {m : Machine} {guest : ModuleProgram.Entry} (supply : List String)
    (derived : deriveModule lib source text policy = .ok m) (guestRead : ModuleProgram.read lib source policy = .ok guest)
    (admission : SortedExecution.guestChecks m guest supply = true) (ordinary : ordinarySourceCheck m.language = true)
    (decl : root ∈ m.language.typeNames) : ∃ p, SortedExecution.prepare? lib source text root supply policy = some p := by
  obtain ⟨src,fo⟩ := (ordinarySourceCheck_iff _).mp ordinary
  obtain ⟨p⟩ := always_prepares supply derived guestRead admission src fo decl
  exact ⟨p,p.prepare?_self⟩

#print axioms prepares_of_guest_check
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
