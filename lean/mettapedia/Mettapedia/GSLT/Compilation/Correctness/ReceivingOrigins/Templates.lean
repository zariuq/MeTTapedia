module

public import Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins

/-!
# Receiving words of rule applications, through the rule's template

A rule application is checked first: the rule's left side, its template, must match the subject
(`Matches`): the same constructors with the same arities and binders, and a repeated pattern
variable bound to equal subterms. A template that does not match has no word (`ruleWord` is
`none`).

An application of a replaced operation in the template is a site when its image in the target is
a collection pattern of the receiving constructor (`isCollection`); a folding application that
collapses, such as `P(Tag(x), Z)`, which is `Tag(x)` in the target, is none. A site is matched
against the collection at the same address of the subject. The receiving word of the rule
application is the word of each site, in pre-order (`ruleWord`).

At a site, each template argument is a field of the collection pattern (`templateField`):
* a pattern variable is a group field when the constructor folds and a member field otherwise;
* a nested application received by the same folding constructor is a group field, whose own
  partition is the word of its own site;
* a nested application received by another folding constructor is a nested field: it can match
  one member, or nothing when it collapses to that constructor's unit;
* any other pattern, a constructor application such as `Tag(x)` or a constant such as `B()`,
  matches exactly one member: a member field. When it has a single candidate, the choice is
  forced and records nothing.

The binders crossed on the way to a site count towards the binders around its collection.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.Compilation.Correctness.CollectionSelections

/-- The subterm at a subject address, with the number of binders crossed to reach it. -/
def subtermAt : List ℕ → Pattern → Option (Pattern × ℕ)
  | [], t => some (t, 0)
  | i :: p, .apply _ xs => (xs[i]?).bind (subtermAt p)
  | 0 :: p, .lambda _ b => (subtermAt p b).map fun s => (s.1, s.2 + 1)
  | _, _ => none

/-! ## Checking the rule application -/

mutual

/-- The bindings of a first-order match of a template against a subject. -/
def bindings : Pattern → Pattern → Option (List (String × Pattern))
  | .fvar x, t => some [(x, t)]
  | .apply h ps, .apply h' ts => if h = h' then bindingsList ps ts else none
  | .lambda _ p, .lambda _ t => bindings p t
  | .bvar i, .bvar j => if i = j then some [] else none
  | .bvar _, _ => none
  | .apply _ _, _ => none
  | .lambda _ _, _ => none
  | .multiLambda _ _ _, _ => none
  | .subst _ _, _ => none
  | .collection _ _ _, _ => none
termination_by structural t => t

def bindingsList : List Pattern → List Pattern → Option (List (String × Pattern))
  | [], [] => some []
  | p :: ps, t :: ts =>
    match bindings p t, bindingsList ps ts with
    | some a, some b => some (a ++ b)
    | _, _ => none
  | [], _ :: _ => none
  | _ :: _, [] => none
termination_by structural ps => ps

end

mutual

/-- Instantiate the pattern variables of a template. -/
def instantiate (b : List (String × Pattern)) : Pattern → Pattern
  | .fvar x => (b.lookup x).getD (.fvar x)
  | .apply h xs => .apply h (instantiateList b xs)
  | .lambda n t => .lambda n (instantiate b t)
  | t => t
termination_by structural t => t

def instantiateList (b : List (String × Pattern)) : List Pattern → List Pattern
  | [] => []
  | x :: xs => instantiate b x :: instantiateList b xs
termination_by structural xs => xs

end

/-- A repeated pattern variable is bound to equal subterms, up to binder display names. -/
def consistent (b : List (String × Pattern)) : Bool :=
  b.all fun (x, s) => b.all fun (y, t) => x != y || s.eraseBinderMetadata == t.eraseBinderMetadata

/-- **The template matches the subject.** -/
def Matches (template subject : Pattern) : Bool :=
  match bindings template subject with
  | some b => consistent b
  | none => false

/-! ## Sites -/

/-- An application of a replaced operation in a template is a collection pattern in the target:
its image is a collection of its receiving constructor. -/
def isCollection (T : Table) (h : String) (t : Pattern) : Bool :=
  match T h, image T t with
  | some r, .apply l [.collection k _ none] => l == r.label && k == r.kind
  | _, _ => false

mutual

/-- The sites of a template: the addresses of its applications of replaced operations that are
collection patterns in the target, in pre-order. -/
def sites (T : Table) (here : List ℕ) : Pattern → List (List ℕ)
  | .apply h xs =>
    (if (T h).isSome ∧ xs.length = 2 ∧ isCollection T h (.apply h xs) = true then [here]
      else []) ++ sitesList T here 0 xs
  | .lambda _ b => sites T (here ++ [0]) b
  | .bvar _ => []
  | .fvar _ => []
  | .multiLambda _ _ _ => []
  | .subst _ _ => []
  | .collection _ _ _ => []
termination_by structural t => t

def sitesList (T : Table) (here : List ℕ) : ℕ → List Pattern → List (List ℕ)
  | _, [] => []
  | i, x :: xs => sites T (here ++ [i]) x ++ sitesList T here (i + 1) xs
termination_by structural _ xs => xs

end

/-- The field of a template argument at a site received by `r`. -/
def templateField (T : Table) (r : Reception) : Pattern → Field
  | .fvar _ => r.field
  | .apply h xs =>
    match T h with
    | some r' =>
      if r' = r ∧ r.folds = true ∧ xs.length = 2 then .group
      else if r'.folds = true then .nested else .member
    | none => .member
  | _ => .member

/-- **The receiving occurrence at a site**, for a subject that the template matches below
`depth` binders: the subject's arguments at the site fill the fields of the template's. -/
def siteOccurrence (T : Table) (template subject : Pattern) (depth : ℕ) (a : List ℕ) :
    Option Occurrence :=
  match subtermAt a template, subtermAt a subject with
  | some (.apply h ps, _), some (.apply h' ss, inner) =>
    if h = h' ∧ ps.length = ss.length then
      (T h).map fun r => ⟨r, depth + inner, ss, ps.map (templateField T r)⟩
    else none
  | _, _ => none

/-- **The receiving word of a checked rule application**: `none` when the template does not match
the subject, otherwise the words of the template's sites, in pre-order. -/
def ruleWord (T : Table) (template subject : Pattern) (depth : ℕ) : Option Word :=
  if Matches template subject then
    ((sites T [] template).mapM fun a =>
      (siteOccurrence T template subject depth a).map (·.word T)).map List.flatten
  else none

/-- The receiving word of a rule applied at `path` of a term. -/
def ruleWordAt (T : Table) (template term : Pattern) (path : List ℕ) : Option Word :=
  (subtermAt path term).bind fun s => ruleWord T template s.1 s.2

/-- The template of a rewrite of a language: its left side. -/
def templateOf (language : LanguageDef) (name : String) : Option Pattern :=
  (language.rewrites.find? (·.name == name)).map (·.left)

/-- A matching template with a single site: its word is the word of that site's occurrence. -/
theorem ruleWord_single (T : Table) (template subject : Pattern) (depth : ℕ) (a : List ℕ)
    (matched : Matches template subject = true)
    (one : sites T [] template = [a]) (o : Occurrence)
    (here : siteOccurrence T template subject depth a = some o) :
    ruleWord T template subject depth = some (o.word T) := by
  unfold ruleWord
  simp [matched, one, here]

/-- A template that does not match has no word. -/
theorem ruleWord_unmatched (T : Table) (template subject : Pattern) (depth : ℕ)
    (unmatched : Matches template subject = false) : ruleWord T template subject depth = none := by
  unfold ruleWord
  simp [unmatched]

end Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins
