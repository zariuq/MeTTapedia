module

public import Mettapedia.GSLT.Compilation.Reachability.RuleModalities
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.InterpretedLabels

/-!
# Rule modalities for interpreted matching and substitution

A rule interpretation may perform reflective substitution. Its ordinary
transition forgets which rule fired. Recover the index at the root of
the derivation before asking a question that mentions rule labels.
No premise is rerun. In particular all the premises keep the same
bindings and the same depth allowance.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Reachability.RuleModalities

open Mettapedia.OSLF.MeTTaIL
open Syntax
open Engine (RelationEnv)
open InterpretedContextualStep (RuleInterpretation StepAt)
open ContextualStep (BasePremiseEvaluator)
open Mettapedia.OSLF.NativeTypes.GeneratedLogic
open InterpretedLabels

variable {L : LanguageDef.Source} {env : RelationEnv} {q : EquationReading}
  {I : RuleInterpretation} {B : BasePremiseEvaluator} {s t : Pattern}

/-- The outer rule is present even when it needs interpreted operations. -/
theorem interpreted_step :
    (labelled env I B L q).step s .any t ↔
      ∃ i < L.rewrites.length, (labelled env I B L q).step s (.rule i) t := by
  constructor
  · rintro ⟨hs,ht,x,y,n,place,hx,path,hy,same⟩
    change StepAt I B L n x y at path
    cases path with
    | @rule fuel _ _ rule initial final member found premises result =>
      obtain ⟨i,index⟩ := List.mem_iff_getElem?.mp member
      obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp index
      exact ⟨i,bound,hs,ht,x,y,fuel+1,place,hx,
        ⟨rule,initial,final,index,found,premises,result⟩,hy,same⟩
  · rintro ⟨_,_,step⟩
    exact (any_iff env I B L q).mpr (forget_label env I B L q rfl step)

/-- The observer using a box and diamond for each interpreted rule
and the observer using only unlabelled interpreted steps agree. -/
theorem interpreted {rules : List ℕ} (allRules : ∀ i, i ∈ rules ↔ i < L.rewrites.length) :
    (labelled env I B L q).sat Env.closed (question rules t) s ↔
      (referenceStructure env L ⟨q,.interpreted I B⟩).sat Env.closed (normalForm t) s := by
  refine (expand (L := L) (fun _ _ => interpreted_step) allRules).trans ?_
  simp only [normalForm, NativeStructure.sat, any_iff]
  exact Iff.rfl

/-- Reading labels *after* erasure would certify every state as quiet.
This failure affects even a list containing all declared rules. -/
theorem erased (state : IsState s) (rules : List ℕ) :
    (referenceStructure env L ⟨q,.interpreted I B⟩).sat Env.closed (question rules s) s := by
  intro closed prefixed
  refine prefixed s (.inl ⟨⟨state.2,Relation.EqvGen.refl _⟩, ?_⟩)
  rw [boxes, NativeStructure.sat_conj]
  intro f h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  rintro _ ⟨_,_,_,_,w,_,_,valid,_,_,admit⟩
  obtain ⟨rfl,_⟩ := valid
  cases admit

end Mettapedia.GSLT.Compilation.Reachability.RuleModalities
