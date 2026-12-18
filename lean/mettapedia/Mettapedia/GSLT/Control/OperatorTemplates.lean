module

public import Mettapedia.GSLT.Control.AddressedFrames
public import Mettapedia.OSLF.MeTTaIL.QuoteEnvironment

/-!
# Operations interpreted by expressions

A template for an operation of arity n is an open expression in n
argument places. Each use simultaneously substitutes the interpreted
arguments. New binders in a template keep their local variables and
lift incoming terms. No defining equation is needed at the destination.

This action is purely syntactic. It permits copying and discarding
arguments. Preservation of particular reductions requires additional
conditions on the places at which a reduction can occur.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.OperatorTemplates

open Mettapedia.OSLF.MeTTaIL Syntax
open ContextSubstitution (Assignment lift substitute substitute_comp
  substitute_congr_of_isWellScopedAt substituteList_eq_map lift_lift)
open Substitution (openBVar liftBVars instantiateBVar)
open QuoteEnvironment (insertAt lift_insertAt liftBVars_eq_substitute)
open LanguageDef.NamedFreeContext (openNames)

structure Rule where
  symbol : String
  arity : Nat
  image : Pattern
  admitted : image.isWellScopedAt arity

/-- Read a constructor name at the boundary. The body is a pattern
whose constructors and formal operations already have their own codes. -/
def Rule.named (name : String) (arity : Nat) (image : Pattern)
    (admitted : image.isWellScopedAt arity) : Rule :=
  ⟨Pattern.literalHead name,arity,image,admitted⟩

def rule (name : String) (arity : Nat) (image : Pattern) : Option Rule :=
  if h : image.isWellScopedAt arity then some (Rule.named name arity image h) else none

theorem rule_read {name : String} {arity : Nat} {image : Pattern} {r : Rule} :
    rule name arity image = some r ↔
      r.symbol = Pattern.literalHead name ∧ r.arity = arity ∧ r.image = image := by
  constructor
  · intro seen
    unfold rule at seen
    split at seen <;> cases seen
    exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨symbol,size,body⟩
    rw [← size,← body,rule,dite_eq_left r.admitted]
    unfold Rule.named
    rw [← symbol]

#print axioms rule_read

abbrev Action := List Rule

def lookup (f : Action) (c : String) (n : Nat) :=
  f.find? fun a => a.symbol == c && a.arity == n

theorem size {f : Action} {c : String} {n : Nat} {a : Rule} (ok : lookup f c n = some a) :
    a.arity = n :=
  by
    unfold lookup at ok
    have evidence := List.find?_some ok
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp evidence).2

/-- Only indices below the arity occur in a checked template. -/
def slots (xs : List Pattern) : Assignment := fun i => xs[i]?.getD (.bvar i)

def build (f : Action) (c : String) (args : List Pattern) : Pattern :=
  match lookup f c args.length with
  | none => .apply c args
  | some a => substitute (slots args) a.image

theorem build_subst (f : Action) (c : String) (args : List Pattern) (σ : Assignment) :
    build f c (args.map (substitute σ)) = substitute σ (build f c args) := by
  simp only [build,List.length_map]
  cases found : lookup f c args.length with
  | none => simp [substitute]
  | some a =>
    rw [substitute_comp]
    apply substitute_congr_of_isWellScopedAt _ a.admitted
    intro i h
    have inside : i < args.length := by rwa [← size found]
    simp [slots,List.getElem?_eq_getElem inside]

variable (f : Action)

mutual
def term : Pattern → Pattern
  | .bvar i => .bvar i
  | .fvar x => .fvar x
  | .apply op args => build f op (arguments args)
  | .lambda name t => .lambda name (term t)
  | .multiLambda n ns t => .multiLambda n ns (term t)
  | .subst t u => .subst (term t) (term u)
  | .collection k xs rest => .collection k (arguments xs) rest
termination_by structural x => x

def arguments : List Pattern → List Pattern
  | [] => []
  | x :: xs => term x :: arguments xs
termination_by structural xs => xs
end

@[simp] theorem args (xs : List Pattern) : arguments f xs = xs.map (term f) := by
  induction xs <;> simp_all [arguments]

def Related (σ τ : Assignment) := ∀ n i, term f (lift n σ i) = lift n τ i

theorem under {σ τ} (h : Related f σ τ) (k) : Related f (lift k σ) (lift k τ) := by
  intro n i
  rw [lift_lift,lift_lift]
  exact h _ _

theorem natural (x : Pattern) {σ τ : Assignment} (h : Related f σ τ) :
    term f (substitute σ x) = substitute τ (term f x) := by
  induction x using Pattern.inductionOn generalizing σ τ with
  | hbvar i => simpa only [ContextSubstitution.lift_zero] using! h 0 i
  | hfvar => rfl
  | hlambda _ _ ih | hmultiLambda _ _ _ ih =>
    simp only [term,substitute,ih (under f h _)]
  | hsubst _ _ left right => simp only [term,substitute,left (under f h _),right h]
  | happly c xs ih =>
    simp only [term,substitute,substituteList_eq_map,args,← build_subst,List.map_map]
    exact congrArg (build f c) (List.map_congr_left fun p mem => ih p mem h)
  | hcollection k xs rest ih =>
    simp only [term,substitute,substituteList_eq_map,args,List.map_map]
    exact congrArg (fun ys => Pattern.collection k ys rest)
      (List.map_congr_left fun p mem => ih p mem h)

theorem shift (x : Pattern) (i n : Nat) :
    term f (liftBVars i n x) = liftBVars i n (term f x) := by
  rw [liftBVars_eq_substitute,liftBVars_eq_substitute]
  apply natural
  intro k j
  rw [lift_insertAt]
  unfold insertAt
  split <;> rfl

theorem substitution (σ : Assignment) (x : Pattern) :
    term f (substitute σ x) = substitute (term f ∘ σ) (term f x) := by
  apply natural
  intro n i
  unfold lift
  split
  · rfl
  · exact shift f _ 0 n

theorem application (x u : Pattern) :
    term f (instantiateBVar u x) = instantiateBVar (term f u) (term f x) := by
  rw [← ContextSubstitution.substitute_single_eq_instantiateBVar,
    ← ContextSubstitution.substitute_single_eq_instantiateBVar,substitution]
  have same : term f ∘ ContextSubstitution.single u = ContextSubstitution.single (term f u) := by
    funext j
    cases j <;> rfl
  rw [same]

/-- Opening with names need not remove a surrounding binder index. -/
def opening (d : Nat) (x : String) : Assignment :=
  fun i => if i = d then .fvar x else .bvar i

theorem lift_opening (n d : Nat) (x : String) :
    lift n (opening d x) = opening (d+n) x := by
  funext i
  by_cases lt : i < n
  · simp [lift,opening,lt,show i ≠ d+n by omega]
  · have eq : i - n = d ↔ i = d+n := by omega
    simp only [lift,opening,lt,ite_false,eq]
    split <;> simp [liftBVars,show n ≤ i by omega]

theorem open_at (d : Nat) (x : String) (t : Pattern) :
    openBVar d (.fvar x) t = substitute (opening d x) t := by
  induction t using Pattern.inductionOn generalizing d with
  | hbvar i => simp [openBVar,substitute,opening]
  | hfvar => simp only [openBVar,substitute]
  | hlambda _ _ ih | hmultiLambda _ _ _ ih => simp only [openBVar,substitute,ih,lift_opening]
  | hsubst _ _ a b => simp only [openBVar,substitute,a,b,lift_opening]
  | happly _ _ ih | hcollection _ _ _ ih =>
    simp only [openBVar,substitute,substituteList_eq_map]
    congr 1
    exact List.map_congr_left fun p mem => ih p mem _

theorem names (d : Nat) (xs : List String) (t : Pattern) :
    term f (openNames d xs t) = openNames d xs (term f t) := by
  induction xs generalizing d with
  | nil => rfl
  | cons x xs ih =>
    rw [openNames,openNames,open_at,open_at,substitution,ih]
    congr 1
    funext i
    simp only [Function.comp_apply,opening]
    split <;> rfl

#print axioms substitution
#print axioms application
#print axioms names

end Mettapedia.GSLT.Control.OperatorTemplates
