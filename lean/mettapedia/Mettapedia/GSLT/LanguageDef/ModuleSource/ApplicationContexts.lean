module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ContextualApplications
public import Mettapedia.Data.List.ExceptMapM
public import Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution
public import Mettapedia.OSLF.MeTTaIL.CoreLanguageDef

/-!
# Applications in a language and the contexts of their arguments

Every rewrite or equation retains its own declaration index. An
application at a site is checked at its operator and at each name
in its arguments. The typing pass sees all these uses. The scope of
the operator is recorded at its original source address.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.ContextualApplications

open Mettapedia.OSLF.MeTTaIL Syntax
open ScopedEquationExecution (Orientation orientedRule exchangeBindings)
open Mettapedia.Data.List (mapM_success_forall₂)

/-- Store a checked orientation in the order written by the author.
The address of each application changes sides with the pattern. -/
def asEquation (r : RewriteRule) : Orientation → Equation
  | .forward => ⟨r.name,r.typeContext,r.premises,r.left,r.right,r.bindings⟩
  | .reverse => ⟨r.name,r.typeContext,r.premises,r.right,r.left,r.bindings.map exchangeBindings⟩

theorem read_orientation (r : RewriteRule) (d : Orientation) :
    orientedRule (asEquation r d) d = r := by
  cases d
  · rfl
  · cases r.bindings <;> simp [asEquation, orientedRule, Option.map_map, Function.comp_def]

/-- An application can consume a value received earlier in the law.
Either endpoint can supply it. The law is still emitted exactly once. -/
def lowerEquation (e : Equation) : Except String Equation :=
  match lowerAt .equation (orientedRule e .forward) with
  | .ok r => .ok (asEquation r .forward)
  | .error why =>
    match lowerAt .equation (orientedRule e .reverse) with
    | .ok r => .ok (asEquation r .reverse)
    | .error other => .error (if why == other then why else why ++ " / " ++ other)

def RepresentsLaw (e d : Equation) : Prop :=
  ∃ side, Represents (orientedRule e side) (orientedRule d side)

def conflictingSubject (l : LanguageDef.Source) : Option (String × String) :=
  (l.rewrites.findSome? fun r =>
    (CoreReduction.freshnessConflict .rewrite r).map (r.name,·)).orElse fun _ =>
    l.equations.findSome? fun e =>
      (CoreReduction.freshnessConflict .equation (orientedRule e .forward)).map (e.name,·)

def language (l : LanguageDef.Source) : Except String LanguageDef.Source := do
  if let some (name,binder) := conflictingSubject l then
    throw s!"{name}: binder {binder} occurs free in its own freshness subject"
  let rs ← l.rewrites.mapM lower
  let es ← l.equations.mapM lowerEquation
  return {l with «rewrites» := rs, equations := es}

structure Preserves (source target : LanguageDef.Source) : Prop where
  types : target.types = source.types
  constructors : target.terms = source.terms
  rules : List.Forall₂ Represents source.rewrites target.rewrites
  laws : List.Forall₂ RepresentsLaw source.equations target.equations

theorem equation_represents {e d : Equation} (calculated : lowerEquation e = .ok d) :
    RepresentsLaw e d := by
  unfold lowerEquation at calculated
  split at calculated
  · rename_i r ok
    cases calculated
    exact ⟨.forward, by rw [read_orientation]; exact represents ok⟩
  · split at calculated
    · rename_i r ok
      cases calculated
      exact ⟨.reverse, by rw [read_orientation]; exact represents ok⟩
    · cases calculated

theorem preserves {source result : LanguageDef.Source} (h : language source = .ok result) :
    Preserves source result := by
  unfold language at h
  split at h
  · contradiction
  cases rs : source.rewrites.mapM lower with
  | error msg => simp [rs,bind,Except.bind] at h
  | ok qs =>
    cases es : source.equations.mapM lowerEquation with
    | error msg => simp [rs,es,bind,Except.bind] at h
    | ok fs =>
      simp only [rs,es,bind,Except.bind,pure,Except.pure,Except.ok.injEq] at h
      subst result
      refine ⟨rfl,rfl,?_,?_⟩
      · exact (mapM_success_forall₂ _ _ _ rs).imp (fun _ _ => represents)
      · exact (mapM_success_forall₂ _ _ _ es).imp (fun _ _ => equation_represents)

theorem readback_name {s r} (h : readback s = .ok r) : s.name = r.name := by
  unfold readback at h
  cases checked : DeclaredApplications.prepare s with
  | error msg => simp [checked, bind, Except.bind] at h
  | ok p =>
    simp only [checked,bind,Except.bind,pure,Except.pure,Except.ok.injEq] at h
    subst r
    rfl

theorem names {r s} (h : Represents r s) : r.name = s.name := by
  cases h with
  | unchanged => rfl
  | application _ ok => exact (readback_name ok).symm

private theorem map_labels {α : Type} {rel : α → α → Prop} (f : α → String)
    (keep : ∀ a b, rel a b → f a = f b)
    {xs ys} (same : List.Forall₂ rel xs ys) : ys.map f = xs.map f := by
  induction same with
  | nil => rfl
  | cons h _ ih => exact congrArg₂ List.cons (keep _ _ h).symm ih

theorem Preserves.sites {source target : LanguageDef.Source} (ok : Preserves source target) :
    target.rewrites.map RewriteRule.name = source.rewrites.map RewriteRule.name ∧
    target.equations.map Equation.name = source.equations.map Equation.name :=
  ⟨map_labels _ (fun _ _ h => names h) ok.rules,
    map_labels _ (fun a b h => by
      obtain ⟨dir,yes⟩ := h
      cases dir <;> exact names yes) ok.laws⟩

abbrev Scopes := List (String × List TypeExpr)

/-- Each argument contributes the names in its syntax, in order.
Repeated occurrences remain separate. -/
def visits (o : MetavariableOccurrence) := o.arguments.flatMap Pattern.freeFvarNames

def group : List MetavariableOccurrence → Scopes → Option Scopes
  | [], [] => some []
  | o :: os, head :: tail =>
    let names := visits o
    if head.1 = o.name ∧ (tail.take names.length).map Prod.fst = names then
      (group os (tail.drop names.length)).map (head :: ·)
    else none
  | _, _ => none

/-- An independent description of the partition. The original
ordered traversal is a concatenation of whole application spines. -/
inductive Partition : List MetavariableOccurrence → Scopes → Scopes → Prop
  | nil : Partition [] [] []
  | cons {o : MetavariableOccurrence} {os : List MetavariableOccurrence}
      {fields tail selected : Scopes} {scope : List TypeExpr} :
      fields.map Prod.fst = visits o →
      Partition os tail selected →
      Partition (o::os) ((o.name,scope)::(fields ++ tail)) ((o.name,scope)::selected)

theorem group_iff {os : List MetavariableOccurrence} {observed selected : Scopes} :
    group os observed = some selected ↔ Partition os observed selected := by
  constructor
  · intro h
    induction os generalizing observed selected with
    | nil =>
      cases observed with
      | nil => cases h; exact .nil
      | cons => cases h
    | cons o os ih =>
      cases observed with
      | nil => cases h
      | cons v tail =>
        obtain ⟨x,scope⟩ := v
        rw [group] at h
        dsimp only at h
        split at h
        · rename_i ok
          obtain ⟨rfl,fields⟩ := ok
          obtain ⟨out,found,eq⟩ := Option.map_eq_some_iff.mp h
          subst selected
          have joined := Partition.cons (scope := scope) fields (ih found)
          rw [List.take_append_drop] at joined
          exact joined
        · contradiction
  · intro h
    induction h with
    | nil => rfl
    | @cons o os fields tail out scope eq _ ih =>
      have len : (visits o).length = fields.length := by rw [←eq,List.length_map]
      simp [group,len,eq,ih]

#print axioms group_iff
#print axioms preserves
#print axioms Preserves.sites

end Mettapedia.GSLT.LanguageDef.ModuleSource.ContextualApplications
