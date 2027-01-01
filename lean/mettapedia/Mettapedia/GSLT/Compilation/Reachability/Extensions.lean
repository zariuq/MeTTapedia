module

public import Mettapedia.GSLT.Compilation.Reachability.Steps
public import Mettapedia.OSLF.MeTTaIL.CoreLanguageDef

/-!
# Positive steps when a checked language grows

Keep constructor declarations, append rewrites, and retain every
previous answer of the relations. A proof of a step still uses the
same rule numbers, binder frames and intermediate bindings. The same
induction works for the fixed inputs of an equation's conditions and
the schematic inputs of a rewrite's conditions.

We compare the resolved presentations of the two cores. A larger
vocabulary can change the namespace used for private queries. The
readback law for `CoreLanguageDef.ofResolved` removes that choice.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Reachability

open Mettapedia.OSLF.MeTTaIL
open Syntax
open Match (Bindings)
open Engine (RelationEnv)
open ReferenceStep
open Mettapedia.OSLF.NativeTypes.GeneratedLogic
open Mettapedia.GSLT.LanguageDef.EquationSemantics
  (AlgebraRule DerivedInstance)

/-- An inclusion of the declarations used by the reference step.
Ordinal rule labels explain the prefix condition. Relations can gain
answers. In particular a previously unanswered request can be filled. -/
structure Extension (A B : CoreLanguageDef) (old new : RelationEnv) : Prop where
  terms : A.presentation.terms ⊆ B.presentation.terms
  laws : A.presentation.equations ⊆ B.presentation.equations
  rules : A.presentation.rewrites <+: B.presentation.rewrites
  replies : old ≤ new

namespace Extension

variable {A B C : CoreLanguageDef} {old new later : RelationEnv}

theorem trans (h : Extension A B old new) (k : Extension B C new later) :
    Extension A C old later :=
  ⟨List.Subset.trans h.terms k.terms, List.Subset.trans h.laws k.laws, h.rules.trans k.rules,
    fun n xs => List.Subset.trans (h.replies n xs) (k.replies n xs)⟩

variable (h : Extension A B old new) {input : Inputs}

include h in
theorem lookup {i : Nat} {r : RewriteRule} (source : A.presentation.rewrites[i]? = some r) :
    B.presentation.rewrites[i]? = some r := by
  obtain ⟨suffix, rows⟩ := h.rules
  rw [← rows, List.getElem?_append_left (List.getElem?_eq_some_iff.mp source).1]
  exact source

mutual
theorem witness (h : Extension A B old new) : ∀ (w : Witness) {x y : Pattern},
    Inputs.StepValid input old A.presentation x w y →
      Inputs.StepValid input new B.presentation x w y
  | .rule _ _ children, _, _, proof => by
    cases proof with
    | rule found matched ps reduced =>
        exact .rule (h.lookup found) matched (h.premises children ps) reduced
  | .base _, _, _, proof | .premiseStep .., _, _, proof | .forAll _, _, _, proof => by cases proof

theorem premise (h : Extension A B old new) : ∀ (w : Witness) {f : Frame} {bs next : Bindings} {p : Premise},
    Inputs.PremiseValid input old A.presentation f bs p w next →
      Inputs.PremiseValid input new B.presentation f bs p w next
  | .base _, _, _, _, _, proof => by
    cases proof with
    | base base member => exact .base base (Guard.observe_mono h.replies base member)
  | .premiseStep w .., _, _, _, _, proof => by
    cases proof with
    | step ends moved child matched merged =>
        exact .step ends moved (h.witness w child) matched merged
  | .forAll ws, _, _, _, _, proof => by
    cases proof with
    | forAll read each => exact .forAll read (h.members ws each)
  | .rule .., _, _, _, _, proof => by cases proof

theorem premises (h : Extension A B old new) : ∀ (ws : List Witness) {f : Frame} {bs next : Bindings} {ps : List Premise},
    Inputs.PremisesValid input old A.presentation f bs ps ws next →
      Inputs.PremisesValid input new B.presentation f bs ps ws next
  | [], _, _, _, _, proof => by cases proof; exact .nil _
  | w :: ws, _, _, _, _, proof => by
    cases proof with
    | cons first rest => exact .cons (h.premise w first) (h.premises ws rest)

theorem members (h : Extension A B old new) : ∀ (ws : List Witness) {f : Frame} {bs : Bindings} {x : String}
    {body : Premise} {xs : List Pattern},
    Inputs.ForAllValid input old A.presentation f bs x body xs ws →
      Inputs.ForAllValid input new B.presentation f bs x body xs ws
  | [], _, _, _, _, _, proof => by cases proof; exact .nil
  | w :: ws, _, _, _, _, _, proof => by
    cases proof with
    | cons first rest => exact .cons (h.premise w first) (h.members ws rest)
end

include h

theorem authored {s t : Pattern} (law : AuthoredEquation old A.presentation s t) :
    AuthoredEquation new B.presentation s t := by
  cases law with
  | forward member allowed matched ps =>
    exact .forward (h.laws member) allowed matched (h.premises _ ps)
  | reverse member allowed matched ps =>
    exact .reverse (h.laws member) allowed matched (h.premises _ ps)
  | declared member raw applied =>
    exact .declared (h.laws member) raw ((ScopedEquationExecution.mem_applyEquationAt_iff ..).mpr
      ((ScopedEquationExecution.mem_applyEquationAt_iff ..).mp applied))
  | premised member raw nonempty instanceOK =>
    obtain ⟨spec,captured,final,decl,admitted,scope,matched,ps,emit,closed⟩ := instanceOK
    exact .premised (h.laws member) raw nonempty
      ⟨spec,captured,final,decl,admitted,scope,matched,h.premises _ ps,emit,closed⟩

theorem algebra {r : GrammarRule} {k : CollType} {a : CollectionAlgebra}
    (law : AlgebraRule A.presentation r k a) : AlgebraRule B.presentation r k a := by
  refine ⟨h.terms law.authored,law.declared,law.selfSorted,?_⟩
  intro u present
  obtain ⟨unit,mem,rest⟩ := law.unitAuthored u present
  exact ⟨unit,h.terms mem,rest⟩

theorem structural {s t : Pattern} (law : DerivedInstance A.presentation s t) :
    DerivedInstance B.presentation s t := by
  refine DerivedInstance.map (source := A.presentation) (target := B.presentation) id
    (by simp) ?_ ?_ law
  · intro r k xs mem _ typed
    exact ⟨r,h.terms mem,by simpa using typed.of_terms_subset h.terms⟩
  · intro r k a alg
    refine ⟨r,a,h.algebra alg,fun f => f,fun u unit => ⟨u,unit,rfl⟩,by simp,?_⟩
    rintro x ⟨free,bound,typed⟩
    exact ⟨free,bound,typed.of_terms_subset h.terms⟩

theorem conversion {s t : Pattern} (eq : ObjectEquivalent old A.presentation .syntax s t) :
    ObjectEquivalent new B.presentation .syntax s t := by
  refine Relation.EqvGen.mono (r := ObjectStep old A.presentation .syntax) ?_ _ _ eq
  rintro a b ⟨ha,hb,step⟩
  refine ⟨ha,hb,?_⟩
  change EquationStep old A.presentation a b at step
  cases step with
  | inContext context gen => exact EquationStep.inContext context (gen.imp h.authored h.structural)

theorem place {s r : Pattern} {l : StepLabel} (located : Placed old A.presentation .syntax l s r) :
    Placed new B.presentation .syntax l s r := by
  induction l generalizing s with
  | context hole context label ih =>
    obtain ⟨t,eq,state,plugged,below⟩ := located
    exact ⟨t,h.conversion eq,state,plugged,ih below⟩
  | any | rule | under => exact h.conversion located

/-- All labels, including those of a premise under a binder, retain
their positive evidence in the larger native structure. -/
theorem step {s t : Pattern} {l : StepLabel}
    (before : (referenceStructure old A.presentation).step s l t) :
    (referenceStructure new B.presentation).step s l t := by
  obtain ⟨hs,ht,r,c,w,atSite,hr,valid,hc,eq,label⟩ := before
  exact ⟨hs,ht,r,c,w,h.place atSite,hr,h.witness w valid,hc,h.conversion eq,label⟩

end Extension
end Mettapedia.GSLT.Compilation.Reachability
