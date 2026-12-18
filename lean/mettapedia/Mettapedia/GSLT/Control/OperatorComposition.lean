module

public import Mettapedia.GSLT.Control.OperationSupport
public import Mettapedia.OSLF.MeTTaIL.ScopedPattern

/-!
# Composition of operation interpretations

Map the expression of each earlier declaration through the later
interpretation. Keep the later declarations as defaults for any
symbols and arities for which the first interpretation had no entry.
This also covers symbols introduced inside an earlier expression.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.OperatorTemplates

open Mettapedia.OSLF.MeTTaIL Syntax
variable (f g : Action)

def Rule.through (r : Rule) (g : Action) : Rule :=
  ⟨r.symbol,r.arity,term g r.image,(SyntaxAction.templates g).scopedAt r.admitted⟩

def compose : Action := f.map (·.through g) ++ g

theorem lookup_compose (c : String) (n : Nat) :
    lookup (compose f g) c n = ((lookup f c n).map (·.through g)).or (lookup g c n) := by
  simp only [lookup,compose,List.find?_append,List.find?_map]
  rfl

theorem build_compose (c : String) (xs : List Pattern) :
    build (compose f g) c (xs.map (term g)) = term g (build f c xs) := by
  simp only [build,List.length_map,lookup_compose]
  cases h : lookup f c xs.length with
  | none => rw [term,args,build,List.length_map];rfl
  | some a =>
    change ContextSubstitution.substitute (slots (xs.map (term g))) (term g a.image) = _
    rw [substitution]
    congr 1
    funext j
    simp only [slots,List.getElem?_map,Function.comp_apply]
    cases xs[j]? <;> rfl

theorem applied (x : Pattern) :
    term (compose f g) x = term g (term f x) := by
  induction x using Pattern.inductionOn with
  | hfvar | hbvar => rfl
  | hlambda _ _ ih | hmultiLambda _ _ _ ih => rw [term,term,term,ih]
  | hsubst _ _ left right => rw [term,term,term,left,right]
  | happly c xs ih =>
    rw [term,term,args,args,← build_compose,List.map_map]
    exact congrArg (build _ _) (List.map_congr_left ih)
  | hcollection _ xs _ ih =>
    simp only [term,args,List.map_map]
    exact congrArg (fun ys => Pattern.collection _ ys _) (List.map_congr_left ih)

theorem unit (x : Pattern) : term [] x = x := by
  exact congrFun (SyntaxAction.determines (SyntaxAction.templates [])
    SyntaxAction.identity (fun c n => by
      simp [genericApplication,term,Function.comp_def,build,lookup])) x

theorem assoc (h : Action) (x : Pattern) :
    term (compose (compose f g) h) x = term (compose f (compose g h)) x := by
  rw [applied,applied,applied,applied]

/-- An authored interpretation chooses constructors to replace, leaving
the operations on syntax untouched. Its images may themselves use any
of those operations. -/
def OnConstructors (a : Action) : Prop :=
  ∀ r ∈ a, ∃ name, r.symbol = Pattern.literalHead name

namespace OnConstructors

variable {f g}

theorem empty : OnConstructors [] := fun _ h => by cases h

theorem cons {name : String} {arity : Nat} {img : Pattern} {r : Rule}
    (seen : rule name arity img = some r) (tail : OnConstructors f) :
    OnConstructors (r :: f) := by
  intro u m
  rcases List.mem_cons.mp m with rfl | m
  · exact ⟨name,(rule_read.mp seen).1⟩
  · exact tail _ m

theorem chain (first : OnConstructors f) (last : OnConstructors g) :
    OnConstructors (compose f g) := by
  intro r m
  rcases List.mem_append.mp m with earlier | fallback
  · obtain ⟨u,h,rfl⟩ := List.mem_map.mp earlier
    exact first u h
  · exact last r fallback

theorem untouched (ok : OnConstructors f) {c : String}
    (reserved : ∀ s, Pattern.literalHead s ≠ c) (xs : List Pattern) :
    term f (.apply c xs) = .apply c (xs.map (term f)) := by
  have none : lookup f c xs.length = none := by
    cases hit : lookup f c xs.length with
    | none => rfl
    | some r =>
      obtain ⟨s,same⟩ := ok r (List.mem_of_find?_eq_some hit)
      have found := List.find?_some hit
      exact False.elim (reserved s (same.symm.trans (beq_iff_eq.mp (Bool.and_eq_true_iff.mp found).1)))
  rw [term,args,build,List.length_map,none]

theorem eval (ok : OnConstructors f) (x y : Pattern) :
    term f (.eval x y) = .eval (term f x) (term f y) :=
  ok.untouched (fun s => (Pattern.literalHead_ordinary s).2.2) [x,y]

theorem zip (ok : OnConstructors f) (x y : Pattern) :
    term f (.zip x y) = .zip (term f x) (term f y) :=
  ok.untouched (fun s => (Pattern.literalHead_ordinary s).1) [x,y]

theorem map (ok : OnConstructors f) (x : Pattern) (names : List String) (body : Pattern) :
    term f (.map x names body) = .map (term f x) names (term f body) := by
  unfold Pattern.map
  rw [ok.untouched (fun s => (Pattern.literalHead_ordinary s).2.1)]
  simp only [List.map_cons,List.map_nil,term]

#print axioms chain
#print axioms eval
#print axioms zip
#print axioms map

end OnConstructors

#print axioms applied
#print axioms unit
#print axioms assoc

end Mettapedia.GSLT.Control.OperatorTemplates
