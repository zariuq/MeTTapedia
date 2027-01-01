module

public import Mettapedia.GSLT.Compilation.Correctness.OpenHeadMaps

/-!
# Discharging equation images by paths of target laws

The two orientations of a source equation are tested independently at
their formal parameters. A path can use more than one target equation,
or no equation when the two images are literally identical. Each
successful path works at every assignment and at every level of the
equation generator.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.HeadRule

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open EquationClosure (Theory Instance Edge level)
open ScopedEquationExecution (Orientation orientedRule)
open DerivedContexts (OneHoleContext)
open ContextSubstitution (Assignment substitute)
open Control.OperatorTemplates (Action Linear term build lift_build substitution)
open LanguageDef.EquationSemantics (DerivedInstance no_derivedInstance_of_no_derived_laws)

variable {env next : Engine.RelationEnv} {l k : Syntax.LanguageDef.Source}
  {f : Action} {x y : Pattern} {e : Equation} {d : Orientation} {T : Theory}

theorem instance_iff (h : Shape (orientedRule e d)) (n : Nat) :
    Instance .schematic env l T e d n x y ↔ run (orientedRule e d) x = some y := by
  let r := orientedRule e d
  have raw : e.bindings = none := by
    have empty := h.bindings
    cases d <;> simpa [orientedRule] using empty
  have read : EquationClosure.ordinary .schematic r.left x = Inputs.schematic.matchLeft r x := by
    simp only [Inputs.matchLeft,Inputs.equality,Inputs.leftValue,show r.bindings = none from h.bindings,
      EquationClosure.ordinary]
  have result (bs : Bindings) :
      EquationClosure.instantiate .schematic (Inputs.schematic.sitesOf r.left []) bs r.right =
        ruleReduct? r bs .schematic := by
    simp only [ruleReduct?,Inputs.sites,dependencySites,show r.bindings = none from h.bindings,
      show r.premises = [] from h.premises,List.isEmpty_nil,ite_true,EquationClosure.instantiate]
  rw [run_iff h]
  simp only [Instance,readsRaw_of_none raw,ite_true,EquationClosure.usable,true_and]
  rw [read,h.premises]
  constructor
  · rintro ⟨bs,mem,ws,final,ok,out⟩
    cases ok
    exact ⟨bs,mem,(result _).symm.trans out⟩
  · rintro ⟨bs,mem,out⟩
    exact ⟨bs,mem,[],_,.equationalNil _,(result _).trans out⟩

abbrev Letter := Nat × Orientation

def use (k : Syntax.LanguageDef.Source) (p : Letter) (x : Pattern) : Option Pattern := do
  let law ← k.equations[p.1]?
  let r := orientedRule law p.2
  guard (read r).isSome
  run r x

def path (k : Syntax.LanguageDef.Source) : List Letter → Pattern → Option Pattern
  | [],x => some x
  | a :: as,x => (use k a x).bind (path k as)

theorem legal {p : Letter} (yes : use k p x = some y) :
    ∃ law ∈ k.equations, Nonempty (Shape (orientedRule law p.2)) ∧
      run (orientedRule law p.2) x = some y := by
  obtain ⟨law,inside,ok⟩ := Option.bind_eq_some_iff.mp yes
  obtain ⟨_,accepted,out⟩ := Option.bind_eq_some_iff.mp ok
  have seen : (read (orientedRule law p.2)).isSome := by
    by_contra absent
    simp [guard,absent] at accepted
  obtain ⟨form,_⟩ := Option.isSome_iff_exists.mp seen
  exact ⟨law,List.mem_of_getElem? inside,⟨form⟩,out⟩

theorem path_instance {letters : List Letter} (yes : path k letters x = some y) (σ : Assignment) :
    (EquationClosure.generate .schematic next k T).r (substitute σ x) (substitute σ y) := by
  induction letters generalizing x with
  | nil => cases yes; exact .refl _
  | cons p ps ih =>
    obtain ⟨z,chosen,tail⟩ := Option.bind_eq_some_iff.mp yes
    obtain ⟨law,member,⟨h⟩,applied⟩ := legal chosen
    exact .trans _ (substitute σ z) _
      (.rel _ _ (.apply .hole (.inr ⟨law,member,p.2,0,(instance_iff h 0).mpr
        (natural h applied σ)⟩))) (ih tail)

def implements (f : Action) (k : Syntax.LanguageDef.Source) (r : RewriteRule) (steps : List Letter) : Bool :=
  match read r with
  | none => false
  | some h => (run r h.subject).any fun out =>
    decide (path k steps (term f h.subject) = some (term f out))

theorem discharge {steps : List Letter} (ok : implements f k (orientedRule e d) steps)
    {depth : Nat} {U : Theory} (yes : Instance .schematic env l U e d depth x y) :
    (EquationClosure.generate .schematic next k T).r (term f x) (term f y) := by
  unfold implements at ok
  split at ok
  · contradiction
  · rename_i h read
    obtain ⟨σ,u,symbolic,rfl,rfl⟩ := h.factor ((instance_iff h depth).mp yes)
    rw [symbolic,Option.any_some] at ok
    rw [substitution,substitution]
    exact path_instance (of_decide_eq_true ok) _

abbrev Routes := List (List Letter × List Letter)

def laws (f : Action) (paths : Routes) (l k : Syntax.LanguageDef.Source) :=
  decide (paths.length = l.equations.length) &&
  (List.finRange l.equations.length).all fun i =>
    (paths[i.val]?).any fun pair =>
      implements f k (orientedRule (l.equations.get i) .forward) pair.1 &&
      implements f k (orientedRule (l.equations.get i) .reverse) pair.2

theorem obligation {paths : Routes} (ok : laws f paths l k) (decl : e ∈ l.equations) (dir : Orientation) :
    ∃ steps, implements f k (orientedRule e dir) steps := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp decl
  have test := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 i (List.mem_finRange _)
  cases which : paths[i.val]? with
  | none => rw [which] at test; contradiction
  | some pair =>
    rw [which,Option.any_some] at test
    cases dir with
    | forward => exact ⟨pair.1,(Bool.and_eq_true_iff.mp test).1⟩
    | reverse => exact ⟨pair.2,(Bool.and_eq_true_iff.mp test).2⟩

#print axioms discharge
#print axioms obligation

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.HeadRule
