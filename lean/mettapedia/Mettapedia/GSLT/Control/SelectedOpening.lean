module

public import Mettapedia.GSLT.Control.FrameEnumeration
public import Mettapedia.GSLT.Control.SelectedFiring

/-!
# Enter a selected port without changing its opening names

The cofinite obligation and a concrete call use the same avoidance
set. Avoiding the entire selected tuple would rule out the very
witness whose transport is being checked.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Control.SelectedOpening

open Mettapedia.OSLF.MeTTaIL Syntax
open Substitution (freeVars)
open LanguageDef.NamedFreeContext (openNames)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions
  (Address)

variable {F : FrameSet} {root : Pattern → Pattern → Prop}
    {literals : List String} {x y : Pattern} {a : Address}

def outside (literals : List String) (x y : Pattern) :=
  literals ++ (freeVars x ++ freeVars y)

/-- One change between disjoint lists. -/
theorem apart (places : F.Equivariant) (stable : SupportedBy literals root)
    {xs ys : List String} (length : xs.length = ys.length) (left : xs.Nodup) (right : ys.Nodup)
    (fresh : ∀ s ∈ xs, s ∉ outside literals x y)
    (more : ∀ s ∈ ys, s ∉ outside literals x y)
    (distinct : ∀ s ∈ xs, s ∉ ys)
    (step : FramedAt F root (openNames 0 xs x) a (openNames 0 xs y)) :
    FramedAt F root (openNames 0 ys x) a (openNames 0 ys y) := by
  have good (s : String) (h : s ∈ xs ++ ys) :
      s ∉ literals ∧ s ∉ freeVars x ∧ s ∉ freeVars y := by
    have ok := (List.mem_append.mp h).elim (fresh s) (more s)
    simpa only [outside,List.mem_append,not_or] using ok
  exact framedAt_rename_away places stable (body := x) (body' := y) [] xs ys
    length left right distinct (by simp) (fun s m => (good s m).2)
    (fun s m => (good s m).1) step

/-- Two legal tuples may share names, including a permutation of the
very same names. A third fresh tuple permits both changes. -/
theorem reopen (places : F.Equivariant) (stable : SupportedBy literals root)
    {xs ys : List String} (length : xs.length = ys.length) (left : xs.Nodup) (right : ys.Nodup)
    (fresh : ∀ s ∈ xs, s ∉ outside literals x y)
    (more : ∀ s ∈ ys, s ∉ outside literals x y)
    (step : FramedAt F root (openNames 0 xs x) a (openNames 0 xs y)) :
    FramedAt F root (openNames 0 ys x) a (openNames 0 ys y) := by
  obtain ⟨zs,atLength,unique,clear⟩ :=
    exists_fresh_names xs.length (xs ++ (ys ++ outside literals x y))
  have ok (s : String) (m : s ∈ zs) : s ∉ xs ∧ s ∉ ys ∧ s ∉ outside literals x y := by
    simpa only [List.mem_append,not_or] using clear s m
  have bridge := apart places stable atLength.symm left unique fresh
    (fun s h => (ok s h).2.2) (fun s m h => (ok s h).1 m) step
  exact apart places stable (atLength.trans length) unique right
    (fun s h => (ok s h).2.2) more (fun s h => (ok s h).2.1) bridge

/-- The selected opening remains in the proof. Only the universally
quantified side of the port rule uses the intermediate fresh tuple. -/
theorem at_port {D : Type*} {R : Pattern → D → Pattern → Prop}
    (supported : FrameEnumeration.Supported F (enabled R) literals)
    {c : String} {args : List Pattern} {i : Nat} {b : Pattern}
    {opened : List String → Unit} {names : List String} {p : Focus D}
    (position : F.port () c args i = some opened)
    (member : args[i]? = some b)
    (binds : binderOf b = some (names.length,x))
    (distinct : names.Nodup) (fresh : ∀ s ∈ names, s ∉ outside literals x y)
    (hit : Selected F R (openNames 0 names x) a (openNames 0 names y) p) :
    Selected F R (.apply c args) (.port i :: a) (.apply c (args.set i (withBody b y)))
      (p.under names) := by
  refine Selected.port (outside literals x y) names position member binds ?_ rfl distinct fresh hit
  intro ys len unique away
  rcases supported with no | ⟨places,stable⟩
  · rw [no] at position; contradiction
  exact reopen places stable len.symm distinct unique fresh away hit.erasure

end Mettapedia.GSLT.Control.SelectedOpening
