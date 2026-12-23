module

public import Mettapedia.GSLT.Control.OpeningCriteria

/-!
# Read the selected position without choosing a new witness

The caller supplies the complete focus, including all opening tuples
and the actual contraction result. The latter is needed because a
splice into a collection can forget whether that result had a unit.
The output records the extra obligations left by non-generic ports.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Control

open Mettapedia.OSLF.MeTTaIL Syntax
open Substitution (freeVars)
open Mettapedia.GSLT.LanguageDef.NamedFreeContext (openNames)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions
  (Address Selector Take Cut Segment partOf restOf)

namespace SelectedRequests

open OpeningOrbits (Names Task Ready make)
open CollectionLaws (splice)
open scoped FrameEnumeration

abbrev Tests := Option (List Task)

def require (p : Prop) [Decidable p] : Tests := if p then some [] else none

def resolved (F : FrameSet) (root : Pattern → Pattern → Prop) (s : Tests) :=
  ∃ ts, s = some ts ∧ Ready F root ts

variable {F : FrameSet} {root : Pattern → Pattern → Prop}

theorem passes (p : Prop) [Decidable p] : resolved F root (require p) ↔ p := by
  by_cases h : p <;> simp [resolved,require,h,Ready]

theorem get {α : Type} {v : Option α} {k : α → Tests} :
    resolved F root (v.bind k) ↔ ∃ z, v = some z ∧ resolved F root (k z) := by
  cases v <;> simp [resolved]

theorem check {p : Prop} [Decidable p] {s : Tests} :
    resolved F root (if p then s else none) ↔ p ∧ resolved F root s := by
  by_cases h : p <;> simp [resolved,h]

theorem absent : ¬resolved F root none := by simp [resolved]

theorem add (extra : List Task) (s : Tests) :
    resolved F root (s.map (extra ++ ·)) ↔ Ready F root extra ∧ resolved F root s := by
  cases s <;> simp [resolved,Ready,or_imp,forall_and]

variable (F : FrameSet) (literals : Names) (first last : Pattern)

/-- An argument, a port or an element descends into the displayed
position. A group or segment instead contracts the displayed part
as a whole, with its own member mask. -/
def read : Address → Pattern → Pattern → List Names → Tests
  | [],s,t,ns => require (ns = [] ∧ s = first ∧ t = last)
  | .argument i::p,.apply c xs,t,ns => do
    let _ ← F.argument () c xs i
    let x ← xs[i]?
    let .apply _ ys := t | none
    let y ← ys[i]?
    if t = .apply c (xs.set i y) then read p x y ns else none
  | .port i::p,.apply c xs,t,names::ns => do
    let _ ← F.port () c xs i
    let b ← xs[i]?
    let head ← binderOf b
    let .apply _ ys := t | none
    let d ← ys[i]?
    let dest ← binderOf d
    if head.1 = names.length ∧ names.Nodup ∧ t = .apply c (xs.set i (withBody b dest.2)) then
      (read p (openNames 0 names head.2) (openNames 0 names dest.2) ns).map
        (make literals names head.2 p dest.2 ++ ·)
    else none
  | .consume i::p,.collection k xs rest,t,ns => do
    let _ ← F.element () k xs rest i
    let x ← xs[i]?
    let .collection _ ys _ := t | none
    let y ← ys[i]?
    if t = .collection k (xs.set i y) rest then read p x y ns else none
  | .keep i::p,.collection .hashSet xs rest,t,ns => do
    let _ ← F.element () .hashSet xs rest i
    let x ← xs[i]?
    let .collection _ (y::_) _ := t | none
    if t = .collection .hashSet (y::xs) rest then read p x y ns else none
  | [.group codes],.collection k xs rest,t,[] => do
    let pair ← F.group () k xs rest
    require (k ≠ .vec ∧ Cut (k == .hashSet) codes xs.length ∧
      packPart k pair.1 (partOf codes xs) = first ∧
      t = .collection k (splice ⟨k,pair.1⟩ last ++ restOf codes xs) rest)
  | [.segment i n],.collection .vec xs rest,t,[] => do
    let pair ← F.group () .vec xs rest
    require (Segment i n xs.length ∧ packPart .vec pair.1 ((xs.drop i).take n) = first ∧
      t = .collection .vec (xs.take i ++ splice ⟨.vec,pair.1⟩ last ++ xs.drop (i+n)) rest)
  | _,_,_,_ => none
termination_by structural p _ _ _ => p

theorem at_set {xs : List Pattern} {i : ℕ} {x : Pattern} (yes : xs[i]? = some x) (y : Pattern) :
    (xs.set i y)[i]? = some y := by
  have inside := (List.getElem?_eq_some_iff.mp yes).choose
  simp [inside]

theorem under {b x : Pattern} {n : ℕ} (yes : binderOf b = some (n,x)) (y : Pattern) :
    binderOf (withBody b y) = some (n,y) := by
  rcases binderOf_eq_some yes with ⟨_,rfl,rfl⟩|⟨_,rfl⟩ <;> rfl

end SelectedRequests

end Mettapedia.GSLT.Control
