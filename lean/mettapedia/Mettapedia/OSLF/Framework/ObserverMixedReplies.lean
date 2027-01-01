module

public import Mettapedia.OSLF.Framework.ObserverMultipleReconstruction

/-!
# One observation at a mixed raw node

Constructor answers must be delivered by the cut opening and by an actual
projection at every position. Binder answers are obtained by fresh
application and re-closing. A bag answer returns one member and the
residual, or detects that no member can be peeled.

The observation records which experiment was used. The result fields
will later be tested at their own types and binding contexts.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Framework.ObserverExtension.Scoped

open Mettapedia.OSLF.MeTTaIL
open Syntax Match MatchSpec Engine ContextualStep ReflectiveCanonical ReflectiveSubstitution
open ObserverReconstruction

open Substitution

namespace Mixed

variable {base : BasePremiseEvaluator} {lang : LanguageDef.Source} {cut : CollType}
  {p q : Pattern} {xs ys : List Pattern}

/-- A supply for homogeneous binders. Names are chosen from inside to
outside, with each new name fresh for the intermediate opened body. -/
def Supply : List String → Pattern → Prop
  | [], _ => True
  | x :: xs, t => x ∉ freeVars t ∧ Supply xs (instantiateBVar (.fvar x) t)

def names : ℕ → Pattern → List String
  | 0, _ => []
  | n+1, t =>
    let x := outside (freeVars t)
    x :: names n (instantiateBVar (.fvar x) t)

theorem names_length (n : ℕ) (t : Pattern) : (names n t).length = n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => simp [names,ih]

theorem fresh (n : ℕ) (t : Pattern) : Supply (names n t) t := by
  induction n generalizing t with
  | zero => trivial
  | succ n ih => exact ⟨outside_fresh _, ih _⟩

def arguments (ns : List String) : List Pattern := ns.reverse.map Pattern.fvar

def restore : List String → Pattern → Pattern
  | [], y => y
  | x :: xs, y => rebind x (restore xs y)

theorem restore_iff {ns : List String} (ok : Supply ns p) :
    restore ns (Many.instantiate p 0 (arguments ns)) = p := by
  induction ns generalizing p with
  | nil => rfl
  | cons x ns ih =>
    rw [restore, arguments, List.reverse_cons, List.map_append, List.map_singleton,
      Many.append_fresh]
    exact (congrArg (rebind x) (ih ok.2)).trans (rebind_fresh ok.1)

def bag (xs : List Pattern) : Pattern := .collection .hashBag xs none

/-- A position is available as ordinary data or a packed abstraction. -/
def Projectable (lang : LanguageDef.Source) (label : String) (n i : ℕ) : Prop :=
  Isolated lang (getLabel label i) (projectionRule label n i) ∨
    ∃ s : Site, s.constructor = label ∧ s.arity = n ∧ s.index = i ∧
      Isolated lang s.take s.projection

/-- A projection read using the generated context, with the packing
constructor explicit in the binder case. -/
def Delivered (base : BasePremiseEvaluator) (lang : LanguageDef.Source)
    (label : String) (args : List Pattern) (i : ℕ) (p : Pattern) : Prop :=
  (Isolated lang (getLabel label i) (projectionRule label args.length i) ∧
    Step base lang (.apply (getLabel label i) [.apply (argsLabel label) args]) p) ∨
    ∃ s : Site, s.constructor = label ∧ s.arity = args.length ∧ s.index = i ∧
      Isolated lang s.take s.projection ∧ Step base lang (s.project args) (s.store p)

theorem delivered {c : String} {i : ℕ} (ok : Projectable lang c xs.length i)
    (bound : i < xs.length) : Delivered base lang c xs i xs[i] := by
  rcases ok with clear | ⟨s,rfl,len,rfl,clear⟩
  · obtain ⟨b,h,e⟩ := projectionRule_exposes c bound (arguments := xs) rfl
    exact Or.inl ⟨clear,(isolated_iff clear rfl _ _).mpr ⟨b,h,
      (applyRuleBindings_projectionRule _ _ _ _).trans e⟩⟩
  · exact Or.inr ⟨s,rfl,len,rfl,clear,
      (Site.projection_iff clear (len.symm ▸ bound) len.symm _).mpr rfl⟩

theorem Delivered.value {c : String} {i : ℕ} (h : Delivered base lang c xs i p)
    (bound : i < xs.length) : p = xs[i] := by
  rcases h with ⟨clear,step⟩ | ⟨s,rfl,len,rfl,clear,step⟩
  · obtain ⟨b,m,e⟩ := (isolated_iff clear rfl _ _).mp step
    rw [← e, applyRuleBindings_projectionRule,
      projectionRule_delivers_of_match c bound rfl m]
  · have eq := (Site.projection_iff clear (len.symm ▸ bound) len.symm _).mp step
    simpa [Site.store] using eq

/-- A head tag includes a fresh challenge but contains no body or hidden
representative of the inspected term. -/
inductive Tag where
  | constructor (name : String) (arity : ℕ)
  | abstraction (site : Site) (key : String)
  | multiple (field : Many.Field) (keys : List String)
  | peel (sort : String)

inductive Atom where
  | bound (i : ℕ)
  | parameter (x : String)
  | emptyBag (sort : String)

inductive Seen (base : BasePremiseEvaluator) (lang : LanguageDef.Source) :
    Atom → Pattern → Prop where
  | bound (n) : Seen base lang (.bound n) (.bvar n)
  | parameter (x) : Seen base lang (.parameter x) (.fvar x)
  | empty (sort : String) (xs : List Pattern)
      (clear : Isolated lang (Bag.select sort) (Bag.rule sort))
      (terminal : ∀ y, ¬ Step base lang (Bag.request sort xs) y) :
    Seen base lang (.emptyBag sort) (bag xs)

theorem empty_iff {sort : String}
    (clear : Isolated lang (Bag.select sort) (Bag.rule sort)) :
    Seen base lang (.emptyBag sort) p ↔ p = bag [] := by
  constructor
  · intro h
    cases h with
    | empty _ xs _ terminal =>
      cases xs with
      | nil => rfl
      | cons a rest =>
        have step := (Bag.step_iff (base := base) clear (a :: rest)
          (Bag.reply sort a rest)).mpr ⟨0,by simp,rfl⟩
        exact False.elim (terminal _ step)
  · rintro rfl
    exact .empty _ _ clear fun y h => by
      obtain ⟨i,hi,_⟩ := (Bag.step_iff clear [] y).mp h
      cases hi

/-- Each observation is an experiment on the generated MeTTaIL presentation.
The recovered binder body is computed from what the application returns. -/
inductive Reply (base : BasePremiseEvaluator) (lang : LanguageDef.Source) (cut : CollType) :
    Tag → Pattern → List Pattern → Prop where
  | constructor {c : String} {n : ℕ} {p : Pattern} {xs ys : List Pattern}
      (ok : Opening lang cut c n) (head : Returns base lang cut c p xs)
      (len : ys.length = xs.length)
      (read : ∀ i (h : i < ys.length), Delivered base lang c xs i ys[i]) :
      Reply base lang cut (.constructor c n) p ys
  | abstraction {s : Site} {key : String} {display : Option String} {body out : Pattern}
      (clear : Isolated lang s.use s.application) (fresh : key ∉ freeVars body)
      (applies : Step base lang (s.invoke (s.store (.lambda display body)) (.fvar key)) out) :
      Reply base lang cut (.abstraction s key) (.lambda display body) [rebind key out]
  | multiple {f : Many.Field} {keys display : List String} {body out : Pattern}
      (clear : Isolated lang (Many.label f keys.length) (Many.application f keys.length))
      (fresh : Supply keys body)
      (applies : Step base lang (Many.invoke f keys.length
        (f.site.store (.multiLambda keys.length display body)) (arguments keys)) out) :
      Reply base lang cut (.multiple f keys) (.multiLambda keys.length display body) [restore keys out]
  | peel {sort : String} {xs ys : List Pattern} {p : Pattern}
      (clear : Isolated lang (Bag.select sort) (Bag.rule sort))
      (takes : Bag.Peels base lang sort xs p ys) :
      Reply base lang cut (.peel sort) (bag xs) [p,bag ys]

theorem read_all {c : String} (ok : Opening lang cut c xs.length)
    (clear : ∀ i, i < xs.length → Projectable lang c xs.length i) :
    Reply base lang cut (.constructor c xs.length) (.apply c xs) xs :=
  .constructor ok ((opening_iff ok _ _).mpr ⟨rfl,rfl⟩) rfl
    (fun i h => delivered (clear i h) h)

theorem fresh_one {s : Site} (clear : Isolated lang s.use s.application)
    (display : Option String) (body : Pattern) :
    Reply base lang cut (.abstraction s (outside (freeVars body))) (.lambda display body) [body] := by
  let x := outside (freeVars body)
  have read := (Site.application_iff (base := base) clear display body (.fvar x) _).mpr rfl
  have actual := Reply.abstraction (cut := cut) clear (outside_fresh _) read
  rwa [rebind_fresh (outside_fresh (freeVars body))] at actual

theorem fresh_many {f : Many.Field} {n : ℕ}
    (clear : Isolated lang (Many.label f n) (Many.application f n))
    (display : List String) (body : Pattern) :
    Reply base lang cut (.multiple f (names n body)) (.multiLambda n display body) [body] := by
  have produce (ks : List String) (h : Supply ks body) (len : ks.length = n) :
      Reply base lang cut (.multiple f ks) (.multiLambda n display body) [body] := by
    subst n
    have read := (Many.application_iff (base := base) clear display body (arguments ks)
      (by simp [arguments]) _).mpr rfl
    have actual := Reply.multiple (cut := cut) clear h read
    rwa [restore_iff h] at actual
  exact produce _ (fresh n body) (names_length n body)

end Mixed

end Mettapedia.OSLF.Framework.ObserverExtension.Scoped

