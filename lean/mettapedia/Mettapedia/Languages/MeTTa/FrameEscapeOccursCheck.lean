module

public import Mettapedia.Languages.MeTTa.FreshFrameOccursCheck
public import Mathlib.Logic.Relation
public import Mathlib.Logic.Function.Basic

/-!
# Escape flags: a constant-time occurs check at activation frames

Binding a variable to a value needs an occurs check: the value must not reach the
variable through the bindings (`FreshFrameOccursCheck.Reaches`), or the bindings stop
being acyclic.  The variables of an activation frame are fresh when the frame opens, and
while no bound value mentions the frame, a value that avoids the frame reaches none of its
variables (`FreshFrameOccursCheck.occurs_check_vacuous`).

This file keeps that premise as one flag per frame, set as soon as a bound value may
mention the frame: a clear flag is a promise that none does (`EscapeSound`).  A clear flag
and a value that avoids the frame then answer the occurs check for every variable of the
frame in constant time (`unreachable_of_unescaped`); neither acyclicity nor the variable
being unbound is needed.  Binding such a variable keeps the bindings acyclic and the
frame's flag clear (`bind_unescaped`).

Each binding sets the flags of the frames its value mentions (`EscapeSound.bind`);
removing a binding keeps the flags (`EscapeSound.unbind`); a frame opens with a clear flag
when no bound value mentions it (`EscapeSound.openFrame`), which holds for an epoch not
yet handed out (`frameFresh_of_epochsBelow`); and a flag set needlessly is still sound
(`EscapeSound.mono`).

A binding logs, beside the variable's previous binding, the previous value of every flag
it sets.  Rolling back pops the records made since the checkpoint and gives back the
bindings and the flags at the checkpoint (`Logged.rollback_restores`), so the flags are
sound again (`Logged.escapeSound_rollback`), and a frame whose flag was set after the
checkpoint regains the constant-time check.

The controls: an outer binding `q := (h x)` lets a value that avoids the frame of `x`
reach `x`, so the frame's flag must be set; a value that mentions the frame reaches its
variable directly; a rollback that cleared flags instead of restoring them would deny a
path that exists; restoring clears again a flag set after the checkpoint.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.FrameEscapeOccursCheck

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.SubstitutionAlgebra (Var Subst vars)
open Mettapedia.Languages.MeTTa.FreshFrameOccursCheck

/-! ## Frames and escape flags -/

section Flags

variable (epochOf : Var → Option ℕ)

/-- The variables of the frame at epoch `e`. -/
def frameAt (e : ℕ) : Var → Prop := fun v => epochOf v = some e

/-- Whether a term mentions a variable of the frame at epoch `e`. -/
def mentions (t : Atom) (e : ℕ) : Bool := (vars t).any fun v => epochOf v == some e

theorem avoids_of_mentions_false {t : Atom} {e : ℕ} (h : mentions epochOf t e = false) :
    Avoids (frameAt epochOf e) t := by
  intro v hv hfv
  have := List.any_eq_false.mp h v hv
  simp [frameAt] at hfv
  simp [hfv] at this

theorem mentions_of_mem {t : Atom} {v : Var} {e : ℕ} (hv : v ∈ vars t)
    (he : epochOf v = some e) : mentions epochOf t e = true :=
  List.any_eq_true.mpr ⟨v, hv, by simp [he]⟩

/-- Bindings, and one escape flag per epoch. -/
structure EscapeStore where
  σ : Subst
  escaped : ℕ → Bool

/-- **Escape soundness.** A clear flag promises that no bound value, inside or outside
the frame, mentions a variable of the frame. -/
def EscapeSound (S : EscapeStore) : Prop :=
  ∀ e, S.escaped e = false → FrameFresh (frameAt epochOf e) S.σ

/-- **The occurs check in constant time.** A variable of a frame whose flag is clear is not
reachable from a value that avoids the frame.  Neither acyclicity nor the variable being
unbound is needed. -/
theorem unreachable_of_unescaped {S : EscapeStore} (sound : EscapeSound epochOf S) {e : ℕ}
    (clear : S.escaped e = false) {target : Var} (owned : epochOf target = some e)
    {t : Atom} (avoids : mentions epochOf t e = false) : ¬ Reaches S.σ t target :=
  occurs_check_vacuous (sound e clear) (avoids_of_mentions_false epochOf avoids) owned

namespace EscapeStore

/-- Bind `x` to `t`, setting the flag of every frame `t` mentions. -/
def bind (S : EscapeStore) (x : Var) (t : Atom) : EscapeStore :=
  ⟨FreshFrameOccursCheck.bind S.σ x t, fun e => S.escaped e || mentions epochOf t e⟩

/-- Remove the binding of `x`; the flags stay. -/
def unbind (S : EscapeStore) (x : Var) : EscapeStore :=
  ⟨fun y => if y = x then none else S.σ y, S.escaped⟩

/-- Open the frame at epoch `e`, clearing its flag. -/
def openFrame (S : EscapeStore) (e : ℕ) : EscapeStore :=
  ⟨S.σ, Function.update S.escaped e false⟩

end EscapeStore

namespace EscapeSound

variable {epochOf} {S : EscapeStore}

theorem bind (sound : EscapeSound epochOf S) (x : Var) (t : Atom) :
    EscapeSound epochOf (S.bind epochOf x t) := by
  intro e clear
  simp only [EscapeStore.bind, Bool.or_eq_false_iff] at clear
  exact bind_preserves_frameFresh (sound e clear.1) x (avoids_of_mentions_false epochOf clear.2)

theorem unbind (sound : EscapeSound epochOf S) (x : Var) :
    EscapeSound epochOf (S.unbind x) := by
  intro e clear y u hy
  simp only [EscapeStore.unbind] at hy
  split at hy
  · cases hy
  · exact sound e clear y u hy

/-- Opening a frame no bound value mentions keeps the flags sound. -/
theorem openFrame (sound : EscapeSound epochOf S) {e : ℕ}
    (fresh : FrameFresh (frameAt epochOf e) S.σ) : EscapeSound epochOf (S.openFrame e) := by
  intro e' clear
  by_cases h : e' = e
  · subst h; exact fresh
  · simp only [EscapeStore.openFrame, Function.update_of_ne h] at clear
    exact sound e' clear

/-- Flags may be set needlessly: setting more flags keeps them sound. -/
theorem mono (sound : EscapeSound epochOf S) {escaped : ℕ → Bool}
    (more : ∀ e, S.escaped e = true → escaped e = true) :
    EscapeSound epochOf ⟨S.σ, escaped⟩ := by
  intro e clear
  have clear' : escaped e = false := clear
  cases h : S.escaped e
  · exact sound e h
  · rw [more e h] at clear'; cases clear'

end EscapeSound

/-- Binding a variable of a frame whose flag is clear to a value that avoids the frame
keeps the bindings acyclic, with no traversal; it keeps the flags sound, and the frame's
flag clear. -/
theorem bind_unescaped {S : EscapeStore} (acyclic : Acyclic S.σ)
    (sound : EscapeSound epochOf S) {e : ℕ} (clear : S.escaped e = false) {target : Var}
    (owned : epochOf target = some e) {t : Atom} (avoids : mentions epochOf t e = false) :
    Acyclic (S.bind epochOf target t).σ ∧ EscapeSound epochOf (S.bind epochOf target t) ∧
      (S.bind epochOf target t).escaped e = false :=
  ⟨bind_acyclic_of_not_reaches acyclic (unreachable_of_unescaped epochOf sound clear owned avoids),
    sound.bind target t, by simp [EscapeStore.bind, clear, avoids]⟩

/-- Every variable a bound value mentions belongs to an epoch below `next`, or to none. -/
def EpochsBelow (σ : Subst) (next : ℕ) : Prop :=
  ∀ x u, σ x = some u → ∀ v ∈ vars u, ∀ e, epochOf v = some e → e < next

/-- A frame at an epoch not yet handed out is mentioned by no bound value. -/
theorem frameFresh_of_epochsBelow {σ : Subst} {next : ℕ} (h : EpochsBelow epochOf σ next) :
    FrameFresh (frameAt epochOf next) σ :=
  fun x u hx v hv hfv => Nat.lt_irrefl _ (h x u hx v hv next hfv)

end Flags

/-! ## Rollback restores the flags

Each change is logged with the record that undoes it: a variable's previous binding, or a
frame's previous flag.  A binding logs the flag of every frame whose flag it sets.
Popped newest first, the records made since a checkpoint give back the bindings and the
flags at the checkpoint, so the flags are sound again. -/

/-- A record of the undo log. -/
inductive Undo
  | binding (x : Var) (previous : Option Atom)
  | flag (e : ℕ) (previous : Bool)

namespace EscapeStore

def undo (S : EscapeStore) : Undo → EscapeStore
  | .binding x o => ⟨fun y => if y = x then o else S.σ y, S.escaped⟩
  | .flag e b => ⟨S.σ, Function.update S.escaped e b⟩

/-- Undo records, newest first. -/
def undoAll (S : EscapeStore) (log : List Undo) : EscapeStore := log.foldl undo S

theorem undoAll_append (S : EscapeStore) (rs rs' : List Undo) :
    S.undoAll (rs ++ rs') = (S.undoAll rs).undoAll rs' := by
  simp [undoAll, List.foldl_append]

/-- Restoring a list of flags to clear. -/
theorem undoAll_clear (S : EscapeStore) (es : List ℕ) :
    S.undoAll (es.map fun e => Undo.flag e false) =
      ⟨S.σ, fun e => if e ∈ es then false else S.escaped e⟩ := by
  induction es generalizing S with
  | nil => simp [undoAll]
  | cons e es ih =>
    simp only [List.map_cons, undoAll, List.foldl_cons] at ih ⊢
    rw [ih]
    simp only [undo, mk.injEq, true_and]
    funext e'
    by_cases h : e' = e
    · subst h; simp
    · simp [List.mem_cons, h]

end EscapeStore

/-- A store with its undo log, newest record first. -/
structure Logged where
  store : EscapeStore
  log : List Undo

namespace Logged

variable (epochOf : Var → Option ℕ)

/-- The epochs whose flags binding `t` sets: those it mentions whose flags are clear. -/
def flips (S : EscapeStore) (t : Atom) : List ℕ :=
  ((vars t).filterMap epochOf).filter fun e => !S.escaped e

def bind (L : Logged) (x : Var) (t : Atom) : Logged :=
  ⟨L.store.bind epochOf x t,
    (flips epochOf L.store t).map (fun e => Undo.flag e false) ++
      Undo.binding x (L.store.σ x) :: L.log⟩

def unbind (L : Logged) (x : Var) : Logged :=
  ⟨L.store.unbind x, Undo.binding x (L.store.σ x) :: L.log⟩

def openFrame (L : Logged) (e : ℕ) : Logged :=
  ⟨L.store.openFrame e, Undo.flag e (L.store.escaped e) :: L.log⟩

/-- Roll back to the checkpoint taken when the log had `n` records. -/
def rollback (L : Logged) (n : ℕ) : Logged :=
  ⟨L.store.undoAll (L.log.take (L.log.length - n)), L.log.drop (L.log.length - n)⟩

/-- One logged operation. -/
inductive Step : Logged → Logged → Prop
  | bind (L : Logged) (x : Var) (t : Atom) : Step L (L.bind epochOf x t)
  | unbind (L : Logged) (x : Var) : Step L (L.unbind x)
  | openFrame (L : Logged) (e : ℕ) : Step L (L.openFrame e)

theorem undo_binding (S : EscapeStore) (x : Var) (t : Atom) :
    (S.bind epochOf x t).undoAll
        ((flips epochOf S t).map (fun e => Undo.flag e false) ++ [Undo.binding x (S.σ x)]) =
      S := by
  rw [EscapeStore.undoAll_append, EscapeStore.undoAll_clear]
  obtain ⟨σ, escaped⟩ := S
  simp only [EscapeStore.undoAll, List.foldl_cons, List.foldl_nil, EscapeStore.undo,
    EscapeStore.bind, EscapeStore.mk.injEq]
  constructor
  · funext y
    by_cases h : y = x
    · subst h; simp
    · simp [h, FreshFrameOccursCheck.bind]
  · funext e
    by_cases hf : e ∈ flips epochOf ⟨σ, escaped⟩ t
    · simp only [hf, ite_true]
      simp only [flips, List.mem_filter] at hf
      simpa using hf.2.symm
    · simp only [hf, ite_false]
      cases he : escaped e
      · simp only [Bool.false_or]
        cases hm : mentions epochOf t e
        · rfl
        · exfalso
          obtain ⟨v, hv, hve⟩ := List.any_eq_true.mp hm
          refine hf (List.mem_filter.mpr ⟨List.mem_filterMap.mpr ⟨v, hv, ?_⟩, by simp [he]⟩)
          simpa using hve
      · rfl

/-- A logged operation pushes records that undo it. -/
theorem Step.undoes {L L' : Logged} (hs : Step epochOf L L') :
    ∃ rs, L'.log = rs ++ L.log ∧ L'.store.undoAll rs = L.store := by
  cases hs with
  | bind x t =>
    refine ⟨_ ++ [Undo.binding x (L.store.σ x)], by simp [Logged.bind], undo_binding epochOf _ x t⟩
  | unbind x =>
    refine ⟨[Undo.binding x (L.store.σ x)], rfl, ?_⟩
    obtain ⟨⟨σ, escaped⟩, log⟩ := L
    simp only [Logged.unbind, EscapeStore.undoAll, List.foldl_cons, List.foldl_nil,
      EscapeStore.undo, EscapeStore.unbind, EscapeStore.mk.injEq, and_true]
    funext y
    by_cases h : y = x
    · subst h; simp
    · simp [h]
  | openFrame e =>
    refine ⟨[Undo.flag e (L.store.escaped e)], rfl, ?_⟩
    obtain ⟨⟨σ, escaped⟩, log⟩ := L
    simp only [Logged.openFrame, EscapeStore.undoAll, List.foldl_cons, List.foldl_nil,
      EscapeStore.undo, EscapeStore.openFrame, EscapeStore.mk.injEq, true_and]
    rw [Function.update_idem, Function.update_eq_self]

/-- **Rollback restores the bindings and the flags.** After any history of logged
operations, rolling back to a checkpoint gives back the store and the log at the
checkpoint. -/
theorem rollback_restores {L L' : Logged} (hist : Relation.ReflTransGen (Step epochOf) L L') :
    L'.rollback L.log.length = L := by
  have claim : ∃ rs, L'.log = rs ++ L.log ∧ L'.store.undoAll rs = L.store := by
    induction hist with
    | refl => exact ⟨[], rfl, rfl⟩
    | tail _ step ih =>
      obtain ⟨rs, hlog, hundo⟩ := ih
      obtain ⟨rs', hlog', hundo'⟩ := step.undoes
      exact ⟨rs' ++ rs, by rw [hlog', hlog, List.append_assoc], by
        rw [EscapeStore.undoAll_append, hundo', hundo]⟩
  obtain ⟨rs, hlog, hundo⟩ := claim
  have hlen : L'.log.length - L.log.length = rs.length := by
    rw [hlog, List.length_append, Nat.add_sub_cancel]
  obtain ⟨store, log⟩ := L
  simp only [rollback, hlen, Logged.mk.injEq]
  simp only at hlog hundo
  rw [hlog, List.take_left' rfl, List.drop_left' rfl]
  exact ⟨hundo, rfl⟩

/-- Escape soundness holds again after rolling back to a checkpoint at which it held. -/
theorem escapeSound_rollback {L L' : Logged} (sound : EscapeSound epochOf L.store)
    (hist : Relation.ReflTransGen (Step epochOf) L L') :
    EscapeSound epochOf (L'.rollback L.log.length).store := by
  rw [rollback_restores epochOf hist]
  exact sound

end Logged

/-! ## Controls -/

namespace Controls

/-- `x` is the one variable of the frame at epoch `0`. -/
def epochX : Var → Option ℕ := fun v => if v = "x" then some 0 else none

theorem epochX_x : epochX "x" = some 0 := rfl

theorem mentions_cycleValue : mentions epochX cycleValue 0 = true := by decide

/-- The empty store with the frame at epoch `0` open. -/
def start : EscapeStore := ⟨fun _ => none, fun _ => false⟩

theorem start_sound : EscapeSound epochX start := fun _ _ _ _ h => by cases h

/-- **An escaped frame.** After the outer write `q := (h x)` the frame's flag is set, as it
must be: `x` is reachable from `q`, which avoids the frame.  A store that made the write
without setting the flag would claim the opposite. -/
theorem escaped_frame_control :
    (start.bind epochX "q" cycleValue).escaped 0 = true ∧
      mentions epochX (.var "q") 0 = false ∧
      Reaches (start.bind epochX "q" cycleValue).σ (.var "q") "x" ∧
      ¬ EscapeSound epochX ⟨(start.bind epochX "q" cycleValue).σ, fun _ => false⟩ := by
  have reach : Reaches (start.bind epochX "q" cycleValue).σ (.var "q") "x" :=
    .through (by decide) (bind_self _ _ _) (.here (by decide))
  refine ⟨by decide, by decide, reach, fun sound => ?_⟩
  exact unreachable_of_unescaped epochX sound rfl epochX_x (by decide) reach

/-- **A value mentioning the frame.** `(g x)` reaches `x` in the empty store, whose flags
are all clear: the value must avoid the frame. -/
theorem mentioning_value_control :
    start.escaped 0 = false ∧ mentions epochX (.expression [.symbol "g", .var "x"]) 0 = true ∧
      Reaches start.σ (.expression [.symbol "g", .var "x"]) "x" :=
  ⟨rfl, by decide, .here (by decide)⟩

/-- The outer write `q := (h x)` made before a checkpoint. -/
def escapedBefore : Logged := Logged.bind epochX ⟨start, []⟩ "q" cycleValue

/-- After the checkpoint, the unrelated binding `y := leaf`. -/
def afterCheckpoint : Logged := Logged.bind epochX escapedBefore "y" (.symbol "leaf")

/-- **Rollback must restore flags, not clear them.** The frame escaped before the
checkpoint.  Rolling back restores its flag, set; a rollback that cleared the flag would
be unsound, letting the constant-time check deny the path `q → (h x)`. -/
theorem clearing_rollback_control :
    (afterCheckpoint.rollback escapedBefore.log.length).store.escaped 0 = true ∧
      ¬ EscapeSound epochX
        ⟨(afterCheckpoint.rollback escapedBefore.log.length).store.σ, fun _ => false⟩ := by
  have back : afterCheckpoint.rollback escapedBefore.log.length = escapedBefore :=
    Logged.rollback_restores epochX (.single (.bind escapedBefore "y" _))
  rw [back]
  refine ⟨by decide, fun sound => ?_⟩
  exact unreachable_of_unescaped epochX sound rfl epochX_x (t := .var "q") (by decide)
    (.through (by decide) (bind_self _ _ _) (.here (by decide)))

/-- The write `q := (h x)` made after a checkpoint taken in the start state. -/
def escapedAfter : Logged := Logged.bind epochX ⟨start, []⟩ "q" cycleValue

/-- **Restoring regains the constant-time check.** The write after the checkpoint sets
the frame's flag; rolling back clears it again together with the binding, and the flags
are sound.  Keeping the flag set would also be sound, only less precise. -/
theorem restoring_rollback_control :
    escapedAfter.store.escaped 0 = true ∧
      (escapedAfter.rollback 0).store.escaped 0 = false ∧
      EscapeSound epochX (escapedAfter.rollback 0).store ∧
      EscapeSound epochX ⟨(escapedAfter.rollback 0).store.σ, fun _ => true⟩ := by
  have back : escapedAfter.rollback 0 = ⟨start, []⟩ :=
    Logged.rollback_restores epochX (L := ⟨start, []⟩) (.single (.bind _ "q" _))
  rw [back]
  exact ⟨by decide, rfl, start_sound, start_sound.mono fun _ _ => rfl⟩

/-- **Positive control.** In the start state the frame at epoch `0` is unescaped, so
binding `x := (k q)`, a value avoiding the frame, keeps the bindings acyclic with no
traversal, and leaves the frame unescaped. -/
theorem unescaped_bind_control :
    Acyclic (start.bind epochX "x" (.expression [.symbol "k", .var "q"])).σ ∧
      (start.bind epochX "x" (.expression [.symbol "k", .var "q"])).escaped 0 = false :=
  let r := bind_unescaped epochX (S := start) (fun _ _ h => by cases h) start_sound rfl
    epochX_x (t := .expression [.symbol "k", .var "q"]) (by decide)
  ⟨r.1, r.2.2⟩

end Controls

end Mettapedia.Languages.MeTTa.FrameEscapeOccursCheck
