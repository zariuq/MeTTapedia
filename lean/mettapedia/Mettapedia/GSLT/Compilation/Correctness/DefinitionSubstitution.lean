module

public import Mettapedia.GSLT.Compilation.Correctness.AuthoredDefinitions
public import Mettapedia.OSLF.MeTTaIL.QuoteEnvironment

/-!
# Substitution into the body of a defined operation

A definition binds its distinct parameters at the root and can use
them below any number of binders. Simultaneous substitution through
the surrounding object context commutes with instantiating the body.
An explicit substitution in the body eliminates a binder, so its
case uses the substitution lemma.

The statement concerns bodies with closed collection tails. A spread
of an unknown tests for a particular carrier shape. Substituting for
a variable can change the answer to that test.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Expansion

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open ContextSubstitution (Assignment lift substitute substituteList lift_lift substitute_liftBVars
  substitute_single_eq_instantiateBVar)
open QuoteEnvironment (substitute_substitute_single)

def Rooted (site : Pattern) (bs : Bindings) :=
  ∀ x ∈ bs.map Prod.fst, captureDepth x 0 site = some 0

theorem formal (op : String) (ps : List String) {bs : Bindings}
    (names : (bs.map Prod.fst).Perm ps) :
    Rooted (Inputs.schematic.sitesOf (.apply op (ps.map .fvar)) []) bs := by
  intro x mem
  have found := names.mem_iff.mp mem
  change captureDepthList x 0 [.apply op (ps.map .fvar)] = some 0
  have hit : captureDepthList x 0 (ps.map .fvar) = some 0 := by
    clear names
    induction ps with
    | nil => cases found
    | cons h t ih =>
      by_cases same : h = x
      · simp [captureDepthList,captureDepth,same]
      · simp [captureDepthList,captureDepth,same,ih ((List.mem_cons.mp found).resolve_left (Ne.symm same))]
  simp only [captureDepthList,captureDepth,hit]

variable {sites : Pattern} {bs : Bindings}

theorem values_find (f : Pattern → Pattern) (bs : Bindings) (x : String) :
    (values f bs).find? (·.1 == x) =
      (bs.find? (·.1 == x)).map fun p => (p.1,f p.2) := by
  simp [values]

mutual

theorem substitution (root : Rooted sites bs) (σ : Assignment) (d : Nat) :
    ∀ x : Pattern, x.isWellScopedAt d → x.restFree →
      applyBindingsScoped sites (values (substitute σ) bs) d x =
        substitute (lift d σ) (applyBindingsScoped sites bs d x)
  | .bvar i,ok,_ => by
    have lt : i < d := of_decide_eq_true ok
    simp [applyBindingsScoped,substitute,lift,lt]
  | .fvar x,_,_ => by
    simp only [applyBindingsScoped,values_find]
    cases hit : bs.find? (·.1 == x) with
    | none => rfl
    | some p =>
      have key := List.find?_some hit
      simp only [beq_iff_eq] at key
      have found := root x (List.mem_map.mpr ⟨p,List.mem_of_find?_eq_some hit,key⟩)
      simp only [Option.map_some,found,Nat.sub_zero]
      simpa only [Nat.zero_add,ContextSubstitution.lift_zero] using
        (substitute_liftBVars σ p.2 0 d).symm
  | .apply op args,ok,noRest =>
    congrArg (Pattern.apply op) (substitutionList root σ d args ok noRest)
  | .lambda nm t,ok,noRest => by
    simp only [applyBindingsScoped,substitute,lift_lift,substitution root σ (d+1) t ok noRest]
  | .multiLambda n nms t,ok,noRest => by
    simp only [applyBindingsScoped,substitute,lift_lift,substitution root σ (d+n) t ok noRest]
  | .subst t u,ok,noRest => by
    obtain ⟨tOk,uOk⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨noT,noU⟩ := Bool.and_eq_true_iff.mp noRest
    simp only [applyBindingsScoped,substitution root σ (d+1) t tOk noT,
      substitution root σ d u uOk noU,← substitute_single_eq_instantiateBVar]
    rw [substitute_substitute_single,lift_lift]
  | .collection k xs tail,ok,noRest => by
    cases tail with
    | some => cases noRest
    | none =>
      simp only [Pattern.restFree,Option.isNone_none,Bool.true_and] at noRest
      simp only [applyBindingsScoped,restSplice,List.append_nil,substitute,
        substitutionList root σ d xs ok noRest]
termination_by structural x _ _ => x

theorem substitutionList (root : Rooted sites bs) (σ : Assignment) (d : Nat) :
    ∀ xs, Pattern.isWellScopedListAt d xs → Pattern.restFreeList xs →
      applyBindingsScopedList sites (values (substitute σ) bs) d xs =
        substituteList (lift d σ) (applyBindingsScopedList sites bs d xs)
  | [],_,_ => rfl
  | x :: xs,ok,noRest =>
    congrArg₂ List.cons
      (substitution root σ d x (Bool.and_eq_true_iff.mp ok).1 (Bool.and_eq_true_iff.mp noRest).1)
      (substitutionList root σ d xs (Bool.and_eq_true_iff.mp ok).2 (Bool.and_eq_true_iff.mp noRest).2)
termination_by structural xs _ _ => xs
end

/-- Substitution carries the very answer calculated by the emitted
definition. The surrounding contexts can have different lengths. -/
theorem application_substitutes (env : Engine.RelationEnv) (l : LanguageDef.Source)
    {i : Nat} {e : Equation} {op : String} {params : List String}
    (decl : l.equations[i]? = some e)
    (left : e.left = .apply op (params.map Pattern.fvar))
    (distinct : params.Nodup) (unset : e.bindings = none) (plain : e.premises = [])
    (scope : e.right.isWellScopedAt 0) (closed : e.right.restFree)
    (args : List Pattern) (length : args.length = params.length) (σ : Assignment) (d d' : Nat) :
    read env l {position := i} d' (.apply op (args.map (substitute σ))) =
      (read env l {position := i} d (.apply op args)).map (substitute σ) := by
  obtain ⟨bs,keys,one⟩ := at_head op params args distinct length
  have base := one id
  rw [List.map_id,values_id] at base
  rw [application env l decl left unset plain args d bs base,
    application env l decl left unset plain _ d' _ (one (substitute σ)),Option.map_some,left,
    substitution (formal op params keys) σ 0 _ scope closed,ContextSubstitution.lift_zero]

#print axioms application_substitutes

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Expansion
