module

public import Mettapedia.GSLT.Compilation.EvaluationMachineLowering
public import Mettapedia.GSLT.Control.RecursiveEvaluationSearch
public import Mettapedia.OSLF.MeTTaIL.ReferenceStepInclusion

/-! # Installing the guest step relation beside a derived evaluator

A recursive source premise reduces a guest term. Retaining the source rows
in the program gives that premise its guest steps, including steps that the
evaluation strategy keeps from the caller. The fresh evaluation constructors
name a separate set of control states. Only constructor-headed guest rewrites
are installed by this entry, preventing a generic guest pattern from matching
an arbitrary machine state. Isolation of the complete recursive derivation
in both directions is a further obligation.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.RecursiveGuestLowering
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.Control.AuthoredEvaluation
open EvaluationMachineLowering

def asksGuest (l : LanguageDef.Source) : Bool :=
  l.rewrites.any (fun r => r.premises.any LanguageClasses.asksStep)

def hasGuestHead (l : LanguageDef.Source) (r : RewriteRule) : Bool :=
  match r.left with
  | .apply c _ => l.terms.any (fun g => g.label == c)
  | _ => false

inductive Error where
  | unguardedGuestRule (name : String)
  | emission (reason : Refusal)

def unsupported (l : LanguageDef.Source) : Option RewriteRule :=
  if asksGuest l then l.rewrites.find? (fun r => !hasGuestHead l r) else none

def emit (s : RecursiveSearch.Search) : Except Error Code :=
  match unsupported s.language with
  | some bad => .error (.unguardedGuestRule bad.name)
  | none => (emitFor s.language s.spec (asksGuest s.language)).mapError .emission

theorem asksGuest_iff (l : LanguageDef.Source) :
    asksGuest l = false ↔ LanguageClasses.NoStepPremises l := by
  simp [asksGuest,LanguageClasses.NoStepPremises,List.any_eq_false]

theorem guest_head_iff (l : LanguageDef.Source) (r : RewriteRule) :
    hasGuestHead l r = true ↔ ∃ c args, r.left = .apply c args ∧ ∃ g ∈ l.terms, g.label = c := by
  cases h : r.left <;> simp [hasGuestHead,h]
  grind

/-- An eligible recursive call uses the original guest rules. Every such
rule must have a declared guest constructor at its head. With no step calls
the separate guest installation can be omitted. -/
def IsolatedHeads (l : LanguageDef.Source) : Prop :=
  ¬ LanguageClasses.NoStepPremises l →
    ∀ r ∈ l.rewrites, ∃ c args, r.left = .apply c args ∧ ∃ g ∈ l.terms, g.label = c

private theorem unsupported_iff (l : LanguageDef.Source) : unsupported l = none ↔ IsolatedHeads l := by
  unfold unsupported IsolatedHeads
  rw [← asksGuest_iff]
  cases asksGuest l <;> simp [List.find?_eq_none,guest_head_iff]

theorem coverage (s : RecursiveSearch.Search) :
    (∃ c, emit s = .ok c) ↔ IsolatedHeads s.language ∧
      BaseSlotsFor s.language s.spec ∧ LocatedRootsFor s.language := by
  rw [← unsupported_iff,← emitFor_coverage _ _ (asksGuest s.language)]
  unfold emit
  cases unsupported s.language with
  | some bad => simp
  | none => cases emitFor s.language s.spec (asksGuest s.language) <;> simp [Except.mapError]

/-- Admission of authored machine syntax, before the separate Transform
qualification. Its right side describes the source declaration, grammar
slots, result sorts and recursive premise interface without invoking a
machine generator. -/
theorem authored_coverage (lib : ModuleProgram.Library) (m : LanguageDef.ModuleSource.Module)
    (text : String) (policy : LanguageDef.ModuleSource.ApplicationPolicy) :
    (∃ search code, RecursiveSearch.readModule lib m text policy = .ok search ∧ emit search = .ok code) ↔
      ∃ l d, LanguageDef.ModuleSource.elaborate lib m policy = .ok l ∧ Written text d ∧
        RecursiveSearch.Family l d ∧ IsolatedHeads l ∧ BaseSlotsFor l d ∧ LocatedRootsFor l := by
  constructor
  · rintro ⟨search,code,read,emitted⟩
    obtain ⟨source,strategy⟩ := (RecursiveSearch.read_iff ..).mp read
    exact ⟨_,_,source,strategy,search.allowed,(coverage search).mp ⟨code,emitted⟩⟩
  · rintro ⟨l,d,read,written,family,conditions⟩
    let search : RecursiveSearch.Search := ⟨l,d,family⟩
    obtain ⟨code,ok⟩ := (coverage search).mpr conditions
    exact ⟨search,code,(RecursiveSearch.read_iff ..).mpr ⟨read,written⟩,ok⟩

/-- Every guest row is retained in order, followed by the control rows, in
the actual generated theory body. -/
theorem emitted_guest_prefix {l : LanguageDef.Source} {s : Spec} {c : Code}
    (ok : emitFor l s true = .ok c) :
    ∃ types constructors extra, c.module_.theories =
      [⟨"Evaluation",[],.extend none [.types types,.terms constructors,.equations l.equations,
        .rewrites (l.rewrites ++ extra)]⟩] := by
  cases parts : l.terms.mapM (constructorCode (layout l) s) with
  | error e => simp [emitFor,parts,bind,Except.bind] at ok
  | ok compiled =>
    cases roots : l.rewrites.zipIdx.mapM (fun (r,i) => liftRule (layout l) l r i) with
    | error e => simp [emitFor,parts,roots,bind,Except.bind] at ok
    | ok lifted =>
      simp only [emitFor,parts,roots,bind,Except.bind,pure,Except.pure,Except.ok.injEq] at ok
      cases ok
      exact ⟨_,_,_,rfl⟩

end Mettapedia.GSLT.Compilation.RecursiveGuestLowering
