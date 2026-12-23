module

public import Mettapedia.Languages.MeTTa.FreshFrameOccursCheck
public import Mettapedia.Machines.MarkedUndoLog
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

Each flag is a scoped summary of its frame (`FreshFrameOccursCheck.ScopedCovers`) that
holds all of the frame or none, so the laws of the flags are the laws of scoped summaries.
Each binding sets the flags of the frames its value mentions (`EscapeSound.bind`);
removing a binding keeps the flags (`EscapeSound.unbind`); a frame opens with a clear flag
when no bound value mentions it (`EscapeSound.openFrame`), which holds for an epoch not
yet handed out (`frameFresh_of_epochsBelow`); and a flag set needlessly is still sound
(`EscapeSound.mono`).

A binding logs, beside the variable's previous binding, the previous value of every flag
it sets.  Rolling back pops the records made since the checkpoint and gives back the
bindings and the flags at the checkpoint (`Logged.rollback_restores`), so the flags are
sound again (`Logged.escapeSound_rollback`), and a frame whose flag was set after the
checkpoint regains the constant-time check.  The log is a logged store of `MarkedUndoLog`
whose records are `Undo`, keyed by a variable or an epoch (`EscapeStore.undo_keyed`): rolling
back is that rollback, and the restoring law is that law, since every operation pushes the
records that undo it (`Logged.Step.undoes`); it holds across inner rollbacks and early resets.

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
open Mettapedia.Logic.Relation.StoreDependencies (expand expand_spec)
open Mettapedia.Machines.MarkedUndoLog.Logged (NestedStep)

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

/-- **Escape soundness.** Each frame's flag is a scoped summary of the frame that holds all
of it or none: a clear flag promises that no bound value, inside or outside the frame,
mentions a variable of the frame. -/
def EscapeSound (S : EscapeStore) : Prop :=
  ∀ e, ScopedCovers (frameAt epochOf e) (fun _ => S.escaped e = true) S.σ

/-- **The occurs check in constant time.** A variable of a frame whose flag is clear is not
reachable from a value that avoids the frame.  Neither acyclicity nor the variable being
unbound is needed. -/
theorem unreachable_of_unescaped {S : EscapeStore} (sound : EscapeSound epochOf S) {e : ℕ}
    (clear : S.escaped e = false) {target : Var} (owned : epochOf target = some e)
    {t : Atom} (avoids : mentions epochOf t e = false) : ¬ Reaches S.σ t target :=
  (sound e).not_reaches owned (by simp [clear]) fun member => by
    rw [mentions_of_mem epochOf member owned] at avoids
    cases avoids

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

/-- A clear flag makes its frame fresh. -/
theorem frameFresh (sound : EscapeSound epochOf S) {e : ℕ} (clear : S.escaped e = false) :
    FrameFresh (frameAt epochOf e) S.σ :=
  (sound e).mono fun _ set => by simp [clear] at set

theorem bind (sound : EscapeSound epochOf S) (x : Var) (t : Atom) :
    EscapeSound epochOf (S.bind epochOf x t) := fun e =>
  (scopedCovers_bind_iff ((sound e).mono fun _ set => by simp [EscapeStore.bind, set]) x t).mpr
    fun v member inFrame => by simp [EscapeStore.bind, mentions_of_mem epochOf member inFrame]

theorem unbind (sound : EscapeSound epochOf S) (x : Var) :
    EscapeSound epochOf (S.unbind x) := fun e =>
  (sound e).of_sub fun y u hy => by
    simp only [EscapeStore.unbind] at hy
    split at hy
    · cases hy
    · exact hy

/-- Opening a frame no bound value mentions keeps the flags sound. -/
theorem openFrame (sound : EscapeSound epochOf S) {e : ℕ}
    (fresh : FrameFresh (frameAt epochOf e) S.σ) : EscapeSound epochOf (S.openFrame e) := by
  intro e'
  by_cases h : e' = e
  · subst h
    exact fresh.mono fun _ impossible => False.elim impossible
  · exact (sound e').mono fun _ set => by
      simpa [EscapeStore.openFrame, Function.update_of_ne h] using set

/-- Flags may be set needlessly: setting more flags keeps them sound. -/
theorem mono (sound : EscapeSound epochOf S) {escaped : ℕ → Bool}
    (more : ∀ e, S.escaped e = true → escaped e = true) :
    EscapeSound epochOf ⟨S.σ, escaped⟩ :=
  fun e => (sound e).mono fun _ => more e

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

/-! ## A joint test for cycles and escape flags

When the short expansion finishes, its visited variables answer two separate
questions. Encountering the target prevents the binding. Encountering a frame
with a clear flag may require publication of a new escape, even when the
binding itself is legal. -/

theorem mem_expand_iff {σ : Subst} {t : Atom} {fuel : ℕ} {seen : List Var}
    (done : expand (Image := fun _ => Atom) vars σ fuel (vars t) = some seen) (x : Var) :
    x ∈ seen ↔ Reaches σ t x := by
  obtain ⟨_, contains, closed, least⟩ := expand_spec done
  exact ⟨least _ (outClosed_reaches σ t) (fun _ h => .here h) x,
    reaches_mem_of_outClosed closed (fun _ h => contains h)⟩

/-- On an acyclic store with sound flags a completed expansion decides exactly
when the binding is acyclic and every escape flag can stay as it was.
An indirect visit to a frame already witnesses an earlier escape. -/
theorem expand_bind_iff {S : EscapeStore} (acyclic : Acyclic S.σ)
    (sound : EscapeSound epochOf S) (x : Var) {t : Atom} {fuel : ℕ} {seen : List Var}
    (done : expand (Image := fun _ => Atom) vars S.σ fuel (vars t) = some seen) :
    Acyclic (S.bind epochOf x t).σ ∧ (S.bind epochOf x t).escaped = S.escaped ↔
      x ∉ seen ∧ ∀ v ∈ seen, ∀ e, epochOf v = some e → S.escaped e = true := by
  change Acyclic (FreshFrameOccursCheck.bind S.σ x t) ∧ _ ↔ _
  rw [bind_acyclic_iff acyclic, ← mem_expand_iff done]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro same v visit e owned
    cases flag : S.escaped e with
    | true => rfl
    | false =>
      have absent : mentions epochOf t e = false := by
        simpa [EscapeStore.bind, flag] using congrFun same e
      exact False.elim (unreachable_of_unescaped epochOf sound flag owned absent
        ((mem_expand_iff done v).mp visit))
  · intro covered
    funext e
    change (S.escaped e || mentions epochOf t e) = S.escaped e
    cases mention : mentions epochOf t e with
    | false => simp
    | true =>
      obtain ⟨v, hv, he⟩ := List.any_eq_true.mp mention
      have flag := covered v ((mem_expand_iff done v).mpr (.here hv)) e (by simpa using he)
      simp [flag]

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

/-- The key a record restores: its variable, or the epoch of its frame. -/
def Undo.key : Undo → Var ⊕ ℕ
  | .binding x _ => .inl x
  | .flag e _ => .inr e

namespace EscapeStore

/-- The store at a key: the binding of a variable, or the flag of an epoch. -/
def get (S : EscapeStore) : (k : Var ⊕ ℕ) → Sum.elim (fun _ => Option Atom) (fun _ => Bool) k
  | .inl x => S.σ x
  | .inr e => S.escaped e

theorem get_injective : Function.Injective get := fun ⟨_, _⟩ ⟨_, _⟩ same => by
  rw [mk.injEq]
  exact ⟨funext fun x => congrFun same (.inl x), funext fun e => congrFun same (.inr e)⟩

def undo : Undo → EscapeStore → EscapeStore
  | .binding x o, S => ⟨fun y => if y = x then o else S.σ y, S.escaped⟩
  | .flag e b, S => ⟨S.σ, Function.update S.escaped e b⟩

/-- Undoing a record gives its key the saved value and leaves the other keys alone. -/
theorem undo_keyed : Machines.MarkedUndoLog.KeyedUndo get Undo.key undo where
  of_ne r _ k ne := by cases r <;> cases k <;> simp_all [undo, get, Undo.key]
  at_key r _ _ := by cases r <;> simp [undo, get, Undo.key]

end EscapeStore

/-- A store with its undo log, oldest record first: a logged store of `MarkedUndoLog`. -/
abbrev Logged := Machines.MarkedUndoLog.Logged EscapeStore Undo

namespace Logged

variable (epochOf : Var → Option ℕ)

/-- The epochs whose flags binding `t` sets: those it mentions whose flags are clear. -/
def flips (S : EscapeStore) (t : Atom) : List ℕ :=
  ((vars t).filterMap epochOf).filter fun e => !S.escaped e

def bind (L : Logged) (x : Var) (t : Atom) : Logged :=
  ⟨L.store.bind epochOf x t,
    L.log ++ Undo.binding x (L.store.σ x) ::
      (flips epochOf L.store t).map (fun e => Undo.flag e false)⟩

def unbind (L : Logged) (x : Var) : Logged :=
  ⟨L.store.unbind x, L.log ++ [Undo.binding x (L.store.σ x)]⟩

def openFrame (L : Logged) (e : ℕ) : Logged :=
  ⟨L.store.openFrame e, L.log ++ [Undo.flag e (L.store.escaped e)]⟩

/-- Roll back to the checkpoint taken when the log had `n` records. -/
abbrev rollback (L : Logged) (n : ℕ) : Logged :=
  Machines.MarkedUndoLog.Logged.rollback EscapeStore.undo L n

/-- One logged operation. -/
inductive Step : Logged → Logged → Prop
  | bind (L : Logged) (x : Var) (t : Atom) : Step L (L.bind epochOf x t)
  | unbind (L : Logged) (x : Var) : Step L (L.unbind x)
  | openFrame (L : Logged) (e : ℕ) : Step L (L.openFrame e)

/-- A logged operation pushes records that undo it: each saves the value it replaces. -/
theorem Step.undoes {L L' : Logged} (hs : Step epochOf L L') :
    Machines.MarkedUndoLog.Logged.Undoes EscapeStore.undo L L' := by
  cases hs with
  | bind x t =>
      refine EscapeStore.undo_keyed.undoes_write EscapeStore.get_injective ?_ fun k others => ?_
      · refine List.forall_mem_cons.2 ⟨by simp [EscapeStore.undo, EscapeStore.get, Undo.key],
          List.forall_mem_map.2 fun e flip => ?_⟩
        simpa [EscapeStore.undo, EscapeStore.get, Undo.key, flips] using (List.mem_filter.1 flip).2
      · rcases k with y | e
        · have other : y ≠ x := fun same => others _ List.mem_cons_self (by subst same; rfl)
          simp [EscapeStore.get, EscapeStore.bind, FreshFrameOccursCheck.bind, other]
        · have notFlip : e ∉ flips epochOf L.store t := fun flip =>
            others _ (List.mem_cons_of_mem _ (List.mem_map_of_mem flip)) rfl
          simpa [EscapeStore.get, EscapeStore.bind, flips, mentions] using notFlip
  | unbind x | openFrame e =>
      refine EscapeStore.undo_keyed.undoes_write EscapeStore.get_injective (by
        simp [EscapeStore.undo, EscapeStore.get, Undo.key]) fun k others => ?_
      rcases k with y | e <;> simp_all [EscapeStore.get, EscapeStore.unbind, EscapeStore.openFrame,
        Undo.key, eq_comm]

/-- **Rollback restores the bindings and the flags.** After any history since a checkpoint of
logged operations, inner rollbacks and early resets above it, rolling back to the checkpoint
gives back the store and the log there. -/
theorem rollback_restores {L L' : Logged}
    (hist : Relation.ReflTransGen (NestedStep Undo.key EscapeStore.undo L.log.length) L L') :
    L'.rollback L.log.length = L :=
  NestedStep.rollback_restores EscapeStore.undo_keyed.toLocalUndo EscapeStore.get_injective hist

/-- Escape soundness holds again after rolling back to a checkpoint at which it held. -/
theorem escapeSound_rollback {L L' : Logged} (sound : EscapeSound epochOf L.store)
    (hist : Relation.ReflTransGen (NestedStep Undo.key EscapeStore.undo L.log.length) L L') :
    EscapeSound epochOf (L'.rollback L.log.length).store := by
  rw [rollback_restores hist]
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

theorem start_sound : EscapeSound epochX start := fun _ _ _ bound => by cases bound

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
    Logged.rollback_restores (.single (.push (Logged.Step.undoes epochX (.bind _ "y" _))))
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
    Logged.rollback_restores (L := ⟨start, []⟩)
      (.single (.push (Logged.Step.undoes epochX (.bind _ "q" _))))
  rw [back]
  exact ⟨by decide, rfl, start_sound, start_sound.mono fun _ _ => rfl⟩

/-- **Inner backtracking.**  After the checkpoint, `q := (h x)`, a mark, `y := leaf` and a
rollback to that mark: rolling back to the checkpoint still gives back the start state. -/
theorem nested_rollback_control :
    ((escapedAfter.bind epochX "y" (.symbol "leaf")).rollback 2).rollback 0 = ⟨start, []⟩ :=
  Logged.rollback_restores (L := ⟨start, []⟩) (.tail (.tail
    (.single (.push (Logged.Step.undoes epochX (.bind _ "q" _))))
    (.push (Logged.Step.undoes epochX (.bind _ "y" _)))) (.rollback _ 2 (by decide)))

/-- **Positive control.** In the start state the frame at epoch `0` is unescaped, so
binding `x := (k q)`, a value avoiding the frame, keeps the bindings acyclic with no
traversal, and leaves the frame unescaped. -/
theorem unescaped_bind_control :
    Acyclic (start.bind epochX "x" (.expression [.symbol "k", .var "q"])).σ ∧
      (start.bind epochX "x" (.expression [.symbol "k", .var "q"])).escaped 0 = false :=
  let r := bind_unescaped epochX (S := start) (fun _ _ h => by cases h) start_sound rfl
    epochX_x (t := .expression [.symbol "k", .var "q"]) (by decide)
  ⟨r.1, r.2.2⟩

/-- With one step left the occurrence of x behind q is still pending.
A complete walk finds it. A different target can use the same expansion
and needs no new escape flag. -/
theorem expansion_control :
    let S := start.bind epochX "q" cycleValue
    expand (Image := fun _ => Atom) vars S.σ 1 ["q"] = none ∧
    expand (Image := fun _ => Atom) vars S.σ 2 ["q"] = some ["q", "x"] ∧
    ¬ Acyclic (S.bind epochX "x" (.var "q")).σ ∧
    Acyclic (S.bind epochX "z" (.var "q")).σ ∧
    (S.bind epochX "z" (.var "q")).escaped = S.escaped := by
  let S := start.bind epochX "q" cycleValue
  have safe : Acyclic S.σ := bind_acyclic_of_not_reaches empty_acyclic
    (not_reaches_empty (by decide))
  have done : expand (Image := fun _ => Atom) vars S.σ 2 (vars (.var "q")) =
      some ["q", "x"] := by decide
  refine ⟨by decide, done, not_acyclic_bind_of_reaches
    ((mem_expand_iff done "x").mp (by decide)), ?_⟩
  apply (expand_bind_iff epochX safe (start_sound.bind _ _) "z" done).mpr
  refine ⟨by decide, ?_⟩
  intro v hv e he
  simp at hv
  rcases hv with rfl | rfl
  · simp [epochX] at he
  · simp [epochX] at he
    subst e
    decide

/-- Reaching only unbound variables proves acyclicity but need not leave
the flags unchanged. -/
theorem expansion_new_escape :
    expand (Image := fun _ => Atom) vars start.σ 1 (vars cycleValue) = some ["x"] ∧
    "q" ∉ ["x"] ∧ (start.bind epochX "q" cycleValue).escaped ≠ start.escaped :=
  ⟨by decide, by decide, fun h =>
    (by decide : (start.bind epochX "q" cycleValue).escaped 0 ≠ start.escaped 0) (congrFun h 0)⟩

end Controls

#print axioms expand_spec
#print axioms mem_expand_iff
#print axioms expand_bind_iff
#print axioms Controls.expansion_control
#print axioms Controls.expansion_new_escape
#print axioms unreachable_of_unescaped
#print axioms EscapeSound.frameFresh
#print axioms EscapeSound.bind
#print axioms EscapeSound.unbind
#print axioms EscapeSound.openFrame
#print axioms EscapeSound.mono
#print axioms Logged.rollback_restores

end Mettapedia.Languages.MeTTa.FrameEscapeOccursCheck
