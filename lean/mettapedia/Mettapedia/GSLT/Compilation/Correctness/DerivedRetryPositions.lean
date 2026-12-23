module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedRetryStage
public import Mettapedia.GSLT.Compilation.Correctness.LiveProgramInd

/-!
# A path with one extra retry

At the first input position the controller repeats a loop, and then
it acts identically. On n successive repetitions of the same event
this gives n+1 events. Any fixed substitution on that event gives
a multiple of n. The distinction holds for every n greater than one,
even though every state and every rule occurrence label is identical.

The concrete loop is read from the installed RetryProcess file.
The argument above it applies to any admitted loop, including a
contextual event under a binder.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Retry

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram LaxRelFunctor)
open Mettapedia.CategoryTheory.IndDiagram (Represents)

open Mettapedia.GSLT.Core.InteractionComposition (EventPath)

variable {A : Stage} {x : State A} (e : Firing A) (here : Edge A x x e)

def ticks : ℕ → Trace A x x
  | 0 => .nil _
  | n+1 => .cons (site := e) here (ticks n)

theorem length (n : ℕ) : (ticks e here n).pathLength _ = n := by
  induction n with
  | zero => rfl
  | succ n ih => erw [ticks,EventPath.pathLength,ih,Nat.add_comm]

def history (n : ℕ) : History A :=
  ⟨x,x,ticks e here (n+1),by rw [length]; exact Nat.zero_lt_succ _⟩

def twice (A : Stage) : Action A A id :=
  fun {r s} a h =>
    letI : DecidableEq (State A) := inferInstanceAs (DecidableEq Mettapedia.OSLF.MeTTaIL.Syntax.Pattern)
    if same : r = s then
      some (join (single (x := r) (y := r) a
        ((show (a.val.start,a.val.finish) = (r,s) from h.down).trans (Prod.ext rfl same.symm)))
        (single a h.down))
    else some (single a h.down)

def first (A : Stage) (n : ℕ) : Action A A id :=
  fun e h => if n = 0 then twice A e h else Action.identity A e h

def script (A : Stage) := Controller.scheduled (A := A) (B := A) (f := id) (first A)

theorem later (n i : ℕ) :
    (script A).walk (i+1) (ticks e here n) = some (i+1+n,ticks e here n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [ticks]
    erw [Controller.walk.eq_2]
    have used : (script A).read (i+1) e here = some (i+2,single e here.down) := by
      simp [script,Controller.scheduled,first,Action.identity]
    erw [used,Option.bind_some,ih]
    rw [show i+2+n = i+1+(n+1) by omega]
    rfl

theorem once (n : ℕ) :
    (script A).walk (0 : Nat) (ticks e here (n+1)) = some (n+1,ticks e here (n+2)) := by
  rw [ticks]
  erw [Controller.walk.eq_2]
  have used : (script A).read (0 : Nat) e here =
      some ((1 : Nat),join (single e here.down) (single e here.down)) := by
    simp [script,Controller.scheduled,first,twice]
  erw [used,Option.bind_some,later e here n 0]
  rw [show 0+1+n = n+1 by omega]
  rfl

theorem additional (n : ℕ) :
    (script A).image (history e here n) = some (history e here (n+1)) := by
  refine Option.map_eq_some_iff.mpr ⟨(n+1,(history e here (n+1)).block),?_,rfl⟩
  exact ((script A).carry_iff ..).mpr (once e here n)

theorem proportional (u : Action A A id) (b : Block A x x) (law : u e here = some b)
    (n : ℕ) (q : Trace A x x) (ok : Action.walk u (ticks e here n) = some q) :
    q.pathLength _ = b.val.pathLength _ * n := by
  induction n generalizing q with
  | zero =>
    cases ok
    rw [Nat.mul_zero]; rfl
  | succ n ih =>
    rw [ticks] at ok
    erw [Action.walk.eq_2,law,Option.bind_some] at ok
    obtain ⟨v,h,rfl⟩ := Option.map_eq_some_iff.mp ok
    rw [EventPath.pathLength_append,ih v h,Nat.mul_succ,Nat.add_comm]

theorem impossible (n : ℕ) (u : Action A A id) :
    imageOf u (history e here (n+1)) ≠ some (history e here (n+2)) := by
  intro hit
  obtain ⟨b,h,same⟩ := Option.map_eq_some_iff.mp hit
  have work := Action.carry_val u (history e here (n+1)).block
  rw [h,Option.map_some] at work
  have len := congrArg (fun p : History A => p.block.val.pathLength _) same
  change b.val.pathLength _ = (ticks e here (n+2+1)).pathLength _ at len
  rw [length] at len
  have full : Action.walk u (ticks e here (n+1+1)) = some b.val := work.symm
  have loop := full
  erw [ticks,Action.walk.eq_2] at loop
  obtain ⟨d,start,_⟩ := Option.bind_eq_some_iff.mp loop
  have count := proportional e here u d start (n+1+1) b.val full
  replace count := count.symm.trans len
  have pos := d.property
  have forced : d.val.pathLength _ ≥ 2 := by
    by_contra small
    rw [show d.val.pathLength _ = 1 by omega,Nat.one_mul] at count
    omega
  have twiceMore := Nat.mul_le_mul_right (n+1+1) forced
  omega

theorem genuine (n : ℕ) :
    let start := history pulse (x := retry) ⟨rfl⟩ (n+1)
    let stop := history pulse (x := retry) ⟨rfl⟩ (n+2)
    (controlled (X := ⟨stage .empty⟩) (Y := ⟨stage .empty⟩) (script (stage .empty))).carries
        start stop ∧
      ∀ plans : Set (Action (stage .empty) (stage .empty) id),
        ¬ (choices (X := ⟨stage .empty⟩) (Y := ⟨stage .empty⟩) id plans).carries start stop := by
  exact ⟨additional _ _ _,fun _ ⟨u,_,h⟩ => impossible _ _ _ u h⟩


open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface (Frames)

universe u

variable {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
  (X : Frames Tm Hom) (a : Obj) (prior : G)

abbrev machine : Language := ⟨stage .empty⟩

def submitted (n : ℕ) : Live.Script X a prior machine :=
  Live.encode X a prior machine (history pulse (x := retry) ⟨rfl⟩ n)

/-- Both sides here are scripts with live runs, and the relation
on the scripts is verified by reading each submitted event. -/
theorem interpreted (n : ℕ) :
    Live.translates X a prior (controlled (X := machine) (Y := machine) (script (stage .empty)))
      (submitted X a prior (n+1)) (submitted X a prior (n+2)) ∧
    ∀ plans : Set (Action (stage .empty) (stage .empty) id),
      ¬ Live.translates X a prior (choices (X := machine) (Y := machine) id plans)
        (submitted X a prior (n+1)) (submitted X a prior (n+2)) := by
  obtain ⟨yes,no⟩ := genuine n
  exact ⟨(Live.transport ..).mpr yes,fun plans h => no plans ((Live.transport ..).mp h)⟩

/-- Composition threads the control of the second interpreter through
both copies in the first block. The composed program adds two retries. -/
theorem composed (n : ℕ) :
    let u := script (stage .empty)
    Live.translates X a prior (controlled (X := machine) (Y := machine) (u.compose u))
      (submitted X a prior n) (submitted X a prior (n+2)) := by
  intro u
  apply (Live.transport ..).mpr
  change (u.compose u).image (history pulse (x := retry) ⟨rfl⟩ n) = some _
  rw [Controller.images]
  unfold u
  erw [additional,Option.bind_some,additional]

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Retry
