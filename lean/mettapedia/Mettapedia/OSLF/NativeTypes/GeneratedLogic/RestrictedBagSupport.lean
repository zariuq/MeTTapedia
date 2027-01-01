module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.RestrictedBagNarrowing

/-!
# The support criterion for a path of rule labels

A path ending in a reaction can enclose it in exactly as many restrictions
as the path specifies if the selected parts fit under that many names.
Narrow the others onto the remainder, act, then pad with unused names.
A path ending at a congruence alone puts no upper bound on the number of
further restrictions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.RestrictedBags

open Mettapedia.OSLF.MeTTaIL
open Syntax
open Engine (RelationEnv)
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks
open Mettapedia.GSLT.LanguageDef.WellSorted

open ReferenceStep

variable {language : LanguageDef.Source} {b : Block} {carrier : GrammarRule}
    {env : RelationEnv} {s t : Pattern} {l : StepLabel} {w : Witness}
    {parts : List Pattern} {stack : List ℕ} {i n depth : ℕ}

def nest : List ℕ → StepLabel → StepLabel
  | [],l => l
  | j :: js,l => .under j (nest js l)

def Drivers (language : LanguageDef.Source) (b : Block) (stack : List ℕ) : Prop :=
  ∀ j ∈ stack, delegates language b j = true

theorem Drivers.tail {j : ℕ} (h : Drivers language b (j :: stack)) :
    Drivers language b stack := fun _ m => h _ (List.mem_cons_of_mem _ m)

theorem nest_own : (nest stack (.rule i)).isContext = false := by cases stack <;> rfl

theorem Allows.cases (ok : Allows language b i parts n l) :
    anyUnder language b l = true ∨
      ∃ stack, l = nest stack (.rule i) ∧ Drivers language b stack ∧ Fits (n + stack.length) parts := by
  induction l generalizing n with
  | any => exact .inl rfl
  | context => contradiction
  | rule j =>
    rw [Allows] at ok
    rcases ok with driver | ⟨rfl,fit⟩
    · exact .inl driver
    · exact .inr ⟨[],rfl,(fun _ m => by cases m),fit⟩
  | under j k ih =>
    rw [Allows] at ok
    rcases ih ok.2 with any | ⟨js,eq,drivers,fit⟩
    · exact .inl (Bool.and_eq_true_iff.mpr ⟨ok.1,any⟩)
    · refine .inr ⟨j::js,by rw [eq,nest],?_,?_⟩
      · intro key member
        rcases List.mem_cons.mp member with rfl | m
        · exact ok.1
        · exact drivers _ m
      · rwa [show n + (j::js).length = n+1 + js.length by simp only [List.length_cons]; omega]

theorem Drivers.lift {bs : Match.Bindings} (drivers : Drivers language b stack)
    (step : StepValid env language s (.rule i bs []) t) :
    ∃ w, StepValid env language (Prenex.restricts b stack.length s) w (Prenex.restricts b stack.length t) ∧
      (nest stack (.rule i)).admits w = true := by
  induction stack with
  | nil => exact ⟨_,step,by simp [nest,StepLabel.admits,ruleOf]⟩
  | cons j js ih =>
    obtain ⟨w,child,accepted⟩ := ih drivers.tail
    have driver := drivers j List.mem_cons_self
    simp only [delegates,Option.any_eq_true] at driver
    obtain ⟨r,found,under⟩ := driver
    obtain ⟨_,_,_,row⟩ := ScopedBags.under_checked under
    exact ⟨_,row.lift found child,by simp [nest,StepLabel.admits,ScopedBags.Delegates.above,
      premiseStepsList,premiseSteps,accepted]⟩

namespace Profile

variable (profile : Profile language b carrier)
include profile

theorem stack_step {p q : Pattern} {bs : Match.Bindings}
    (source : domain language b s = true) (target : domain language b t = true)
    (drivers : Drivers language b stack) (le : depth ≤ stack.length)
    (step : StepValid env language p (.rule i bs []) q)
    (left : IsState (Prenex.restricts b depth p)) (right : IsState (Prenex.restricts b depth q))
    (start : ObjectEquivalent env language (reading b) s (Prenex.restricts b depth p))
    (finish : ObjectEquivalent env language (reading b) (Prenex.restricts b depth q) t) :
    (referenceStructure env language (reading b)).step s (nest stack (.rule i)) t := by
  induction stack with
  | nil =>
    have zero : depth = 0 := Nat.eq_zero_of_le_zero le
    subst depth
    exact ⟨state source,state target,_,_,_,start,left,step,right,finish,
      by simp [nest,StepLabel.base,StepLabel.admits,ruleOf]⟩
  | cons j js ih =>
    by_cases enough : depth ≤ js.length
    · exact (profile.through (drivers j List.mem_cons_self) source nest_own (ih drivers.tail enough)).2
    · have eq : depth = (j::js).length := by simp only [List.length_cons] at le ⊢; omega
      subst depth
      obtain ⟨w,lifted,accepted⟩ := drivers.lift step
      exact ⟨state source,state target,_,_,_,(placed_iff nest_own).mpr start,left,lifted,right,finish,
        StepLabel.base_admits accepted⟩

theorem seen_scoped {q : Selection}
    (ok : domain language b s = true) (valid : StepValid env language s w t)
    (seen : inspect language s w = some q) : Scoped q.depth q.parts := by
  obtain ⟨typed,obj⟩ := admitted.mp ok
  obtain ⟨_,_,depth,r,rest,parts,front,record,perm,_⟩ := profile.realize typed obj valid
  cases Option.some.inj (record.symm.trans seen)
  apply Scoped.perm _ perm
  intro p mem i free
  have inside := front.members p (List.mem_append_left _ mem)
  simpa using free.lt_of_scoped inside.isWellScopedAt

theorem relabel {q : Selection}
    (ok : domain language b s = true) (valid : StepValid env language s w t)
    (seen : inspect language s w = some q) (passed : Selection.check language b q 0 l = true) :
    (referenceStructure env language (reading b)).step s l t := by
  let _ := profile.toBlockLanguage
  have accepted := (checked_iff (profile.seen_scoped ok valid seen)).mp passed
  obtain ⟨typed,obj⟩ := admitted.mp ok
  obtain ⟨formed,targetObj,n,r,rest,parts,front,record,perm,_⟩ := profile.realize typed obj valid
  have target := admitted.mpr ⟨formed,targetObj⟩
  cases Option.some.inj (record.symm.trans seen)
  rcases accepted.cases with any | ⟨stack,rfl,drivers,fit⟩
  · exact (profile.any_iff any ok).mpr
      ⟨state ok,state target,s,t,w,.refl _,state ok,valid,state target,.refl _,rfl⟩
  · have fits : Fits stack.length r.parts := by simpa using fit.perm perm.symm
    obtain ⟨d,le,p,bs,q',raw,left,right,start,finish⟩ := r.narrow (env := env) fits ok target front
    exact profile.stack_step ok target drivers le raw left right start finish

end Profile
end Mettapedia.OSLF.NativeTypes.GeneratedLogic.RestrictedBags
