module

public import Mettapedia.GSLT.Compilation.Correctness.ObjectFormationSearch

/-!
# Opening object contexts during a scoped computation

Contexts in an ordinary judgment list the nearest binder first.
Dependent telescopes extend on the right. Opening a local context
therefore reads the enclosing context first and adds the nearest binder
last. A new domain can refer to every preceding variable. Its category
is checked against the declaration, and its formation is checked
together with the object at the resulting telescope.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Objects

open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef Pattern TypeExpr)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType)
open OpenTypingSearch (Test)

abbrev Domain := {m : Nat} → Context m → TypeExpr → Option (Term m)

variable {n : Nat} (e : Entry) (Γ : Context n)

/-- An ordinary binder declaration reads in the visible vocabulary
of the application. An indexed binder can supply a domain directly. -/
def ordinary : Domain := fun Δ u =>
  let scope : Motion.Scope _ := ⟨Δ,fun _ => none,fun x => (types e x).map liftClosed⟩
  scope.sort u

abbrev Telescope := Σ n, Context n

variable (domain : Domain)

def extend : List TypeExpr → Option Telescope
  | [] => some ⟨n,Γ⟩
  | u :: us => do
    let ⟨m,Δ⟩ ← extend us
    let a ← domain Δ u
    guard (shape e a = some u)
    return ⟨m+1,.snoc Δ a⟩

inductive Opens : List TypeExpr → Telescope → Prop where
  | current : Opens [] ⟨n,Γ⟩
  | binder {m : Nat} {Δ : Context m} {a : Term m} {u us}
      (outer : Opens us ⟨m,Δ⟩) (read : domain Δ u = some a)
      (stable : shape e a = some u) : Opens (u::us) ⟨m+1,.snoc Δ a⟩

theorem extend_iff (us : List TypeExpr) (d : Telescope) :
    extend e Γ domain us = some d ↔ Opens e Γ domain us d := by
  induction us generalizing d with
  | nil =>
    constructor
    · intro h; cases h; exact .current
    · intro h; cases h; rfl
  | cons u us ih =>
    constructor
    · intro ok
      rw [extend] at ok
      obtain ⟨⟨m,Δ⟩,h,rest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨a,found,yes⟩ := Option.bind_eq_some_iff.mp rest
      simp only [guard] at yes
      split at yes
      · cases yes; exact .binder ((ih _).mp h) found (by assumption)
      · contradiction
    · intro h
      cases h with
      | binder outer read stable =>
        simp only [extend,(ih _).mpr outer,bind,Option.bind_some,read,guard,stable,ite_true]
        rfl

theorem Opens.depth {us d} (o : Opens e Γ domain us d) : d.1 = n + us.length := by
  induction o with
  | current => rfl
  | binder _ _ _ ih => simp only [List.length_cons,←Nat.add_assoc,←ih]

/-- Every subordinate call uses an extension of the very same caller.
In particular projection to an unchanged context is the identity. -/
def frame (ts : List TypeExpr) : Option Telescope := do
  let outer ← parameters e Γ
  let xs := ts.take (ts.length - outer.length)
  guard (ts = xs ++ outer.reverse)
  extend e Γ domain xs

theorem current {ts : List TypeExpr} (seen : parameters e Γ = some ts) :
    frame e Γ domain ts.reverse = some ⟨n,Γ⟩ := by
  simp [frame,seen,extend]

theorem frame_iff (ts : List TypeExpr) (d : Telescope) :
    frame e Γ domain ts = some d ↔ ∃ outer xs, parameters e Γ = some outer ∧
      ts = xs ++ outer.reverse ∧ Opens e Γ domain xs d := by
  constructor
  · intro ok
    obtain ⟨outer,seen,yes⟩ := Option.bind_eq_some_iff.mp ok
    simp only [guard] at yes
    split at yes
    · rename_i h
      exact ⟨outer,_,seen,h,(extend_iff ..).mp yes⟩
    · contradiction
  · rintro ⟨outer,xs,seen,rfl,h⟩
    simpa [frame,seen] using (extend_iff ..).mpr h

def Formable (ts : List TypeExpr) (p : Pattern) (u : TypeExpr) :=
  ∃ d : Telescope, frame e Γ domain ts = some d ∧ Inhabits e d.2 p u

theorem formable_iff {ts : List TypeExpr} (seen : parameters e Γ = some ts)
    (p : Pattern) (u : TypeExpr) :
    Formable e Γ domain ts.reverse p u ↔ Inhabits e Γ p u := by
  simp [Formable,current e Γ domain seen]

def checkAt (h : Advice) (ts : List TypeExpr) (p : Pattern) (u : TypeExpr) :
    Test (Formable e Γ domain ts p u) :=
  match found : frame e Γ domain ts with
  | none => .impossible (by rintro ⟨d,seen,_⟩; rw [found] at seen; contradiction)
  | some d => (find e d.2 p u h).via (by simp [Formable,found])

variable (l : LanguageDef)

def typing (ts : List TypeExpr) (p : Pattern) (u : TypeExpr) :=
  HasType l .empty ts p u ∧ Formable e Γ domain ts p u

def inspect (h : Advice) (ts : List TypeExpr) (p : Pattern) (u : TypeExpr) :
    Test (typing e Γ domain l ts p u) :=
  (OpenTypingSearch.typed l .empty ts p u).both (checkAt e Γ domain h ts p u)

#print axioms frame_iff
#print axioms formable_iff
#print axioms inspect

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Objects
