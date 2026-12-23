module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedPrimitiveCodes
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedInferenceEnumeration

/-!
# Numerical operations for scoped argument tables

The entry at a formal includes the abstraction width. It is abstracted
before lifting into a premise. Explicit applications open the supplied
abstraction by capture-avoiding substitution in the given order.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Numeric

open Mettapedia.Computability CodeComputable
open Mettapedia.OSLF.MeTTaIL Syntax PatternCode PatternCode.CodeComputable'
open EngineCoded (instantiateBVar_computable substitute_computable stringBEq)
open EngineCoded.Schematic (mapOf bindOf)
open EngineCoded.Schematic.Uniform (mapM_option_eq lookup_eq_find)
open IncomingNames (abstractOver applyTo)
open FormationLaws.Patterns (ren use build)

variable {α β γ : Type} [Coded α] [Coded β] [Coded γ]

theorem traverse {xs : α → List β} (fn : α → β → Option γ)
    (source : CodeComputable xs) (move : CodeComputable₂ fn) :
    CodeComputable fun x => (xs x).mapM (fn x) := by
  refine (CodeComputable.ite (list_all (test := fun x y => (fn x y).isSome)
    source (option_isSome move)) (option_some (list_filterMap source move)) option_none).of_eq ?_
  intro x
  simp [mapM_option_eq]

theorem element {xs : α → List β} {n : α → Nat} (source : CodeComputable xs)
    (index : CodeComputable n) :
    CodeComputable fun x => (xs x)[n x]? := by
  refine (list_getD none (list_map (image := fun _ y => some y) source (option_some snd)) index).of_eq ?_
  intro x
  rw [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases (xs x)[n x]? <;> rfl

theorem lookup : CodeComputable fun z : Values × String => z.1.lookup z.2 :=
  (mapOf (fun _ x => x.2)
    (list_find? (test := fun (z : Values × String) x => z.2 == x.1) fst
      (stringBEq.comp (pair (snd.comp fst) (fst.comp snd)))) (snd.comp snd)).of_eq
    fun _ => (lookup_eq_find _ _).symm

theorem abstraction : CodeComputable₂ abstractOver := by
  have eq (n : Nat) (t : Pattern) :
      (List.range n).foldl (fun u _ => Pattern.lambda none u) t = abstractOver n t := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.range_succ,List.foldl_append,ih]; rfl
  exact (list_foldl (members := fun z : Nat × Pattern => List.range z.1)
    (step := fun _ t _ => Pattern.lambda none t) (list_range fst) snd
    (lambda (const none) (fst.comp snd))).of_eq fun _ => eq _ _

theorem weaken : CodeComputable₂ fun (d : Nat) (x : Pattern) => ren (· + d) x :=
  substitute_computable (assignment := fun d i => .bvar (i+d))
    (Primrec₂.natPair.to_comp.comp (Computable.const 0)
      (Primrec.nat_add.to_comp.comp Computable.snd Computable.fst))

theorem use_computable : CodeComputable fun z : Nat × Values × String =>
    use z.1 (Family.assign z.2.1) z.2.2 :=
  mapOf (fun z kv => ren (· + z.1) (abstractOver kv.1 kv.2))
    (lookup.comp snd) (weaken.comp (pair (fst.comp fst) (abstraction.comp snd)))

def openOne (f v : Pattern) : Option Pattern :=
  match f with
  | .lambda _ body => some (Substitution.instantiateBVar v body)
  | _ => none

theorem openOne_computable : CodeComputable₂ openOne := by
  refine (casesOn (pattern := fun z : Pattern × Pattern => z.1)
    (onBVar := fun _ _ => (none : Option Pattern)) (onFVar := fun _ _ => none)
    (onApply := fun _ _ _ => none)
    (onLambda := fun z _ b => some (Substitution.instantiateBVar z.2 b))
    (onMultiLambda := fun _ _ _ _ => none) (onSubst := fun _ _ _ => none)
    (onCollection := fun _ _ _ _ => none) fst option_none option_none option_none
    (option_some (instantiateBVar_computable.comp (pair (snd.comp fst) (snd.comp snd))))
    option_none option_none option_none).of_eq ?_
  rintro ⟨p,v⟩
  cases p <;> rfl

def push (acc : Option Pattern) (arg : Pattern) : Option Pattern :=
  acc.bind fun f => openOne f arg

theorem fold_open (f : Pattern) (args : List Pattern) :
    args.foldl push (some f) = applyTo f args := by
  have failed (xs : List Pattern) : xs.foldl push none = none := by
    induction xs <;> simp [push, *]
  induction args generalizing f with
  | nil => rfl
  | cons p ps ih =>
    cases f <;> simp [push,openOne,applyTo,failed,ih]

theorem applyTo_computable : CodeComputable₂ applyTo :=
  (list_foldl (members := fun z : Pattern × List Pattern => z.2)
    (step := fun _ => push) snd (option_some fst)
    (bindOf (fun z f => openOne f z.2.2) (fst.comp snd)
      (openOne_computable.comp (pair snd (snd.comp (snd.comp fst)))))).of_eq fun _ => fold_open _ _

theorem build_computable : CodeComputable₂ build := by
  have run := bindOf (option := fun z : String × List Pattern => z.2[0]?)
    (fun z f => applyTo f z.2.tail) (element snd (const 0))
    (applyTo_computable.comp (pair snd (list_tail (snd.comp fst))))
  refine (CodeComputable.ite (stringEq.comp (pair fst (const Pattern.evalHead))) run
    (CodeComputable.ite (CodeComputable.or
      (stringEq.comp (pair fst (const Pattern.zipHead)))
      (stringEq.comp (pair fst (const Pattern.mapHead)))) option_none
      (option_some (CodeComputable'.apply fst snd)))).of_eq ?_
  rintro ⟨op,xs⟩
  cases xs <;> simp [build]

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Numeric
