module

public import Mettapedia.Algebra.FocusedAccess
public import Mettapedia.GSLT.Dynamics.ContextualEffectHandlers

/-!
# Lifting an effect handler to a larger state

A lens describes which part of the state an existing service owns.
The lifted program may change that part, makes the same ordered choices
and emits the same requests through the supplied translation. The
semantic operation on results is computed independently of the program.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.ContextualEffectHandlers

open Mettapedia.Algebra.FocusedAccess
variable {S T U A I J K : Type*}

def WorldResult.frame (part : Lens T S) (emit : I → J) (whole : T)
    (w : WorldResult S A I) : WorldResult T A J :=
  ⟨w.branch, w.answer, part.put w.state whole, w.intents.map emit⟩

def Program.focus (part : Lens T S) (emit : I → J) : Program S A I → Program T A J
  | .pure a => .pure a
  | .choose p q => .choose (focus part emit p) (focus part emit q)
  | .read k => .read (fun s => focus part emit (k (part.get s)))
  | .write s p => .read fun all => .write (part.put s all) (focus part emit p)
  | .intent i p => .intent (emit i) (focus part emit p)

variable (part : Lens T S) (emit : I → J)

theorem run_focus (p : Program S A I) (s : T) (b : BranchTrace) :
    runWorldsAt (p.focus part emit) s b =
      (runWorldsAt p (part.get s) b).map (WorldResult.frame part emit s) := by
  induction p generalizing s b with
  | pure a =>
    simp [Program.focus, runWorldsAt, WorldResult.frame, part.put_get]
  | choose p q ip iq =>
    simp only [Program.focus, runWorldsAt, ip, iq, List.map_append]
  | read k ih =>
    rw [Program.focus, runWorldsAt, runWorldsAt, ih]
  | write x p ih =>
    simp only [Program.focus, runWorldsAt, ih, part.get_put]
    apply List.map_congr_left
    intro w _
    simp [WorldResult.frame, part.put_put]
  | intent i p ih =>
    simp only [Program.focus, runWorldsAt, ih, List.map_map]
    rfl

theorem focus_bind {B : Type*} (p : Program S A I) (k : A → Program S B I) :
    (p.bind k).focus part emit = (p.focus part emit).bind (fun x => (k x).focus part emit) := by
  induction p <;> simp [Program.focus, Program.bind, *]

theorem frame_comp (whole : Lens U T) (out : J → K) (s : U) (x : WorldResult S A I) :
    WorldResult.frame whole out s (x.frame part emit (whole.get s)) =
      x.frame (whole.comp part) (out ∘ emit) s := by
  simp only [WorldResult.frame, Lens.comp, List.map_map]

theorem focus_twice (whole : Lens U T) (out : J → K) (s : U) (b : BranchTrace) (p : Program S A I) :
    runWorldsAt ((p.focus part emit).focus whole out) s b =
      runWorldsAt (p.focus (whole.comp part) (out ∘ emit)) s b := by
  simp only [run_focus, List.map_map, Function.comp_def, frame_comp]
  rfl

theorem frame_injective (faithful : Function.Injective emit) (s : T) :
    Function.Injective (WorldResult.frame (A := A) part emit s) := by
  rintro ⟨p,x,a,i⟩ ⟨q,y,b,j⟩ eq
  have state := congrArg (fun w => part.get w.state) eq
  simp only [WorldResult.frame, part.get_put] at state
  simp only [WorldResult.frame, WorldResult.mk.injEq] at eq
  obtain ⟨rfl,rfl,_,intents⟩ := eq
  have := List.map_injective_iff.mpr faithful intents
  subst j
  subst b
  rfl

theorem focus_iff (faithful : Function.Injective emit) (s : T) (b : BranchTrace)
    (p q : Program S A I) :
    runWorldsAt (p.focus part emit) s b = runWorldsAt (q.focus part emit) s b ↔
      runWorldsAt p (part.get s) b = runWorldsAt q (part.get s) b := by
  rw [run_focus, run_focus, (List.map_injective_iff.mpr (frame_injective part emit faithful s)).eq_iff]

theorem unchanged {V : Type*} (other : Lens T V) (separate : part.Independent other)
    (s : T) (b : BranchTrace) (p : Program S A I)
    (w : WorldResult T A J) (hw : w ∈ runWorldsAt (p.focus part emit) s b) :
    other.get w.state = other.get s := by
  rw [run_focus] at hw
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hw
  exact separate.get_right_put_left _ _

/-- Conversely even a one-event program forces faithful translation
if equality of every observed pair of runs is to reflect. -/
theorem reflects_iff (s : T) (b : BranchTrace) (a : A) :
    (∀ p q : Program S A I,
      runWorldsAt (p.focus part emit) s b = runWorldsAt (q.focus part emit) s b →
      runWorldsAt p (part.get s) b = runWorldsAt q (part.get s) b) ↔
      Function.Injective emit := by
  constructor
  · intro reverse i j same
    have eq := reverse (.intent i (.pure a)) (.intent j (.pure a))
      (by simp only [Program.focus, same])
    simpa [runWorldsAt] using eq
  · exact fun h p q => (focus_iff part emit h s b p q).mp

namespace Slots

def left : Lens (S × T) S where
  get := Prod.fst
  put a w := (a, w.2)
  get_put _ _ := rfl
  put_get _ := rfl
  put_put _ _ _ := rfl

def right : Lens (S × T) T where
  get := Prod.snd
  put a w := (w.1,a)
  get_put _ _ := rfl
  put_get _ := rfl
  put_put _ _ _ := rfl

theorem separate : (left (S := S) (T := T)).Independent right :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem observable_write :
    let p : Program Bool Bool Bool := .write true (.intent false (.read .pure))
    runWorldsAt (p.focus left not) (false,7) [] = [⟨[],true,(true,7),[true]⟩] := rfl

theorem merged_events :
    let f := fun _ : Bool => false
    ¬ ∀ p q : Program Bool Bool Bool,
      runWorldsAt (p.focus left f) (false,7) [] = runWorldsAt (q.focus left f) (false,7) [] →
        runWorldsAt p false [] = runWorldsAt q false [] := by
  intro f h
  have wrong := (reflects_iff left f (false,7) [] true).mp h
  cases (show false = true from wrong rfl)

end Slots

end Mettapedia.GSLT.Dynamics.ContextualEffectHandlers
