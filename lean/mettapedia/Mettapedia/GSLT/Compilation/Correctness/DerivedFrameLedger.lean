module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedFrameOuter

/-!
# Issuing a whole path from positional equations

Check the ordered ledger against the actual boundary pairs. No search
is used to connect neighboring events. An implicit equality is literal
and costs no equation generation. A supplied proof contributes its own
generation depth, independent of the other gaps in the path.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)
open Mettapedia.GSLT.Control

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

namespace Route

open Ordered.Native.Copying.Converting (Proof Ledger check)
open Prefixes

/-- Position zero comes before the first event. Position i between
events i-1 and i is charged to the incoming event i. The final change
of representative belongs to the last event. -/
def gaps : Pattern → Pattern → List Event → List (Pattern × Pattern)
  | x,y,[] => [(x,y)]
  | x,y,e :: es => (x,e.before) :: gaps e.after y es

def fetch (i : ℕ) : Ledger → Proof × Ledger
  | [] => (.refl,[])
  | (n,h)::hs => if i = n then (h,hs) else (.refl,(n,h)::hs)

theorem read_next (A : Stage) (i : ℕ) (x y : Pattern) (ps : List (Pattern × Pattern)) (log : Ledger) :
    check A.provider A.definition i ((x,y)::ps) log ↔
      (fetch i log).1.verify A.provider A.definition (.conv x y) ∧
        check A.provider A.definition (i+1) ps (fetch i log).2 := by
  have reflexive : Proof.refl.verify A.provider A.definition (.conv x y) = decide (x = y) := by
    simp only [Proof.refl,Proof.verify,EngineCoded.Schematic.Uniform.Conversion.rules]
    split <;> simp_all [Proof.verifyList]
  cases log with
  | nil => rw [check,fetch,Bool.and_eq_true];simp only [reflexive]
  | cons h hs =>
    obtain ⟨n,h⟩ := h
    rw [check,fetch]
    split <;> simp only [Bool.and_eq_true,reflexive]

def replace (x y : Pattern) (left right : Proof) (e : Event) : Event :=
  {e with start := x, finish := y, enter := left.depth, leave := right.depth}

def install : ℕ → Ledger → Pattern → Pattern → List Event → List Event
  | _,_,_,_,[] => []
  | i,hs,x,y,[e] =>
    [replace x y (fetch i hs).1 (fetch (i+1) (fetch i hs).2).1 e]
  | i,hs,x,y,e :: d :: es =>
    replace x e.after (fetch i hs).1 .refl e ::
      install (i+1) (fetch i hs).2 e.after y (d :: es)

theorem restore (i : ℕ) (hs : Ledger) (x y : Pattern) (es : List Event) :
    (install i hs x y es).map core = es.map core := by
  induction es generalizing i hs x with
  | nil => rfl
  | cons e es ih =>
    cases es with
    | nil => rfl
    | cons d es =>
      rw [install,List.map_cons,List.map_cons,ih]
      rfl

theorem joined (i : ℕ) (hs : Ledger) (x y : Pattern) (es : List Event) (ne : es ≠ []) :
    Live.joined x y (install i hs x y es) := by
  induction es generalizing i hs x with
  | nil => contradiction
  | cons e es ih =>
    cases es with
    | nil => exact ⟨rfl,rfl⟩
    | cons d es => exact ⟨rfl,ih _ _ _ (by simp)⟩

theorem valid {e : Event} {x y : Pattern} {left right : Proof}
    (root : Event.program A (core e))
    (i : left.verify A.provider A.definition (.conv x e.before))
    (j : right.verify A.provider A.definition (.conv e.after y)) :
    Event.program A (replace x y left right e) :=
  (Event.check_iff ..).mpr ⟨Proof.exact_at _ _ _ i,((Event.check_iff ..).mp root).2.1,
    Proof.exact_at _ _ _ j⟩

theorem active (A : Stage) {i : ℕ} {hs : Ledger} {x y : Pattern} {es : List Event}
    (inside : ∀ e ∈ es, Event.program A (core e))
    (ok : check A.provider A.definition i (gaps x y es) hs) :
    ∀ e ∈ install i hs x y es, Event.program A e := by
  induction es generalizing i hs x with
  | nil => simp [install]
  | cons e es ih =>
    obtain ⟨one,rest⟩ := (read_next A i x e.before _ hs).mp ok
    have root := inside _ List.mem_cons_self
    cases es with
    | nil =>
      obtain ⟨last,_⟩ := (read_next A _ e.after y [] _).mp rest
      rw [install,List.forall_mem_singleton]
      exact valid root one last
    | cons d es =>
      rw [install,List.forall_mem_cons]
      refine ⟨valid root one ?_,ih (fun t m => inside t (List.mem_cons_of_mem _ m)) rest⟩
      simp [Proof.refl,Proof.verify,EngineCoded.Schematic.Uniform.Conversion.rules,Proof.verifyList]

end Route

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames
