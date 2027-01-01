module

public import Mettapedia.GSLT.Compilation.Correctness.ReplacementAnswerTuples

/-!
# Replay of recursive premises after a permutation

The induction follows the supplied source proof, sending each use of a
declaration to its selected destination. A quantified child may produce
its own bindings, which do not replace the outer assignment. A call
instead reconciles its answer with its request before the next premise
runs. No assumption of determinism or closedness enters the argument.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.Program

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match Engine
open LanguageDef.ModuleSource
open Control.OperatorTemplates (term)

variable {old new : GrammarRule} {r : Image old new} {l k : Syntax.LanguageDef.Source}
  (g : Program r l k) {env other : RelationEnv} (provider : Supplies r.action env other)
  {T U : Setoid Pattern} (le : Preserves r.action T U)

mutual

theorem step (provider : Supplies r.action env other)
    (le : Preserves r.action T U) {x y : Pattern} (d : Witness)
    (ok : Inputs.StepValid .schematic env l x d y (.equational T)) :
    ∃ e, Carries r.action g.index d e ∧
      Inputs.StepValid .schematic other k (term r.action x) e (term r.action y) (.equational U) := by
  cases ok with
  | @equationalRule _ _ _ i q bs final ds atRule hit valid out =>
    have good := List.all_eq_true.mp g.checked q (List.mem_of_getElem? atRule)
    obtain ⟨cs,input,a⟩ := head r g.named good hit
    rw [initial (shape good).1] at valid
    obtain ⟨es,result,children,done,after⟩ :=
      ports provider le (frames r g.named good) a _ (shape good).2.2 _ valid
    obtain ⟨xs,_,atIndex⟩ := g.lookup i q atRule
    have none := clause_bindings r good
    refine ⟨_,.rule i a children,.equationalRule (final := result) atIndex ?_ ?_ ?_⟩
    · rw [DeclarationOrder.left none]
      exact input
    · rw [DeclarationOrder.incoming none,initial none]
      exact after
    · rw [DeclarationOrder.right none]
      exact finish r g.named good done out
termination_by sizeOf d

theorem premise (provider : Supplies r.action env other)
    (le : Preserves r.action T U) {u v : Pattern} (same : Guarded.together u v)
    {bs cs out : Bindings} (a : Assignment r.action bs cs) (n : Nat)
    {p : Premise} (linear : Sites.linear p) (d : Witness)
    (ok : Inputs.PremiseValid .schematic env l (implicitFrame u n) bs p d out (.equational T)) :
    ∃ e result, Carries r.action g.index d e ∧ Assignment r.action out result ∧
      Inputs.PremiseValid .schematic other k (implicitFrame v n) cs (r.premise p) e result
        (.equational U) := by
  cases ok with
  | @equationalFreshness _ _ _ _ condition fresh =>
    obtain ⟨eq,proof⟩ := check r g.named same (p := condition) a n fresh
    subst out
    exact ⟨_,_,.base a,a,.equationalFreshness proof⟩
  | equationalQuery query =>
    obtain ⟨_,answer,h⟩ := Tables.presented r g.named same a (k := k) provider le n linear query
    exact ⟨_,_,.base answer,answer,.equationalQuery h⟩
  | equationalStep ends moved before inner after matched merged =>
    obtain ⟨actual,answerLinear⟩ := pair r linear ends
    obtain ⟨shown,equivalent,found⟩ := matched
    obtain ⟨child,shifted,executed⟩ := step provider le _ inner
    obtain ⟨received,returned,paired,done,asked,also,accepted⟩ :=
      exchange r g.named same a answerLinear moved found merged
    refine ⟨_,_,.step _ shifted paired done,done,
      .equationalStep actual ?_ (le before) executed (le after) ⟨_,le equivalent,?_⟩ accepted⟩
    · rw [← Sites.level r g.named same]
      exact asked
    · rw [← Sites.level r g.named same]
      exact also
  | @equationalForAll _ _ _ c x body kind xs ds found answers =>
    obtain ⟨u',v',n',aligned,here,there⟩ := Sites.nested r g.named same c x body linear n
    rw [here] at answers
    obtain ⟨es,paired,checked⟩ := members provider le aligned a n' (p := body) linear ds answers
    refine ⟨_,_,.all paired,a,?_⟩
    rw [Image.premise]
    refine .equationalForAll (collection a found) ?_
    rw [there]
    exact checked
termination_by sizeOf d

theorem ports (provider : Supplies r.action env other)
    (le : Preserves r.action T U) {u v : Pattern} (same : Guarded.together u v)
    {bs cs out : Bindings} (a : Assignment r.action bs cs) (n : Nat)
    {ps : List Premise} (linear : ps.all Sites.linear) (ds : List Witness)
    (ok : Inputs.PremisesValid .schematic env l (implicitFrame u n) bs ps ds out (.equational T)) :
    ∃ es result, List.Forall₂ (Carries r.action g.index) ds es ∧ Assignment r.action out result ∧
      Inputs.PremisesValid .schematic other k (implicitFrame v n) cs (ps.map r.premise) es result
        (.equational U) := by
  cases ok with
  | equationalNil => exact ⟨[],_,.nil,a,.equationalNil _⟩
  | equationalCons h t =>
    rw [List.all_cons,Bool.and_eq_true] at linear
    obtain ⟨e,mid,one,still,first⟩ := premise provider le same a n linear.1 _ h
    obtain ⟨es,result,rest,done,last⟩ := ports provider le same still n linear.2 _ t
    exact ⟨e :: es,result,.cons one rest,done,.equationalCons first last⟩
termination_by sizeOf ds

theorem members (provider : Supplies r.action env other)
    (le : Preserves r.action T U) {u v : Pattern} (same : Guarded.together u v)
    {bs cs : Bindings} (a : Assignment r.action bs cs) (n : Nat)
    {p : Premise} {x : String} {xs : List Pattern} (linear : Sites.linear p) (ds : List Witness)
    (ok : Inputs.ForAllValid .schematic env l (implicitFrame u n) bs x p xs ds (.equational T)) :
    ∃ es, List.Forall₂ (Carries r.action g.index) ds es ∧
      Inputs.ForAllValid .schematic other k (implicitFrame v n) cs x (r.premise p)
        (xs.map (term r.action)) es (.equational U) := by
  cases ok with
  | equationalNil => exact ⟨[],.nil,.equationalNil⟩
  | equationalCons h t =>
    obtain ⟨e,_,one,_,first⟩ := premise provider le same (a.shadow x _) n linear _ h
    obtain ⟨es,more,last⟩ := members provider le same a n linear _ t
    exact ⟨e :: es,.cons one more,.equationalCons first last⟩
termination_by sizeOf ds

end

include provider in
theorem raw {x y : Pattern} {d : Witness} (ok : Inputs.StepValid .schematic env l x d y) :
    ∃ e, Carries r.action g.index d e ∧
      Inputs.StepValid .schematic other k (term r.action x) e (term r.action y) := by
  have explicit := stepValid_equational_of_presentation (EquationClosure.level .schematic env l 0) d ok
  have equal : Preserves r.action (EquationClosure.level .schematic env l 0)
      (EquationClosure.level .schematic other k 0) := fun {_ _} h => congrArg (term r.action) h
  obtain ⟨e,how,valid⟩ := g.step provider equal d explicit
  exact ⟨e,how,stepValid_presentation_of_equational
    (theory := EquationClosure.level .schematic other k 0) (fun _ _ => Iff.rfl) e valid⟩

#print axioms step
#print axioms raw

end Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.Program
