module

public import Mettapedia.GSLT.Compilation.BottomUp.CursorViews

/-!
# Negative and positive controls for consuming a cursor

The failure after an item can be observed by a collector but is never
demanded by a first-success observer. Equal output payloads do not license
erasing a row, moving the winning row or recycling a position as its name.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.Cursor.Controls

open AnswerSearch AnswerSearch.Search AnswerSearch.PortUse
open Mettapedia.Machines.Cursor Mettapedia.Machines.Cursor.Polling

/-- After one wait and one answer the next poll observes invalidation. -/
def source : Pull Nat Nat
  | 0 => (.progress,1)
  | 1 => (.item 7,2)
  | n => (.failed .invalidated,n)

theorem wins : Reads source .first 0 2 [7] .cut 2 :=
  .progress rfl (.first rfl)

theorem stale : Reads source .all 0 3 [7] (.failed .invalidated) 2 :=
  .progress rfl (.item rfl (.fault rfl))

theorem early_winner :
    once (answers source 0) (.done [7]) ∧ ∀ b, ¬ ends (answers source 0) b :=
  ⟨one.mpr ⟨2,2,wins⟩,no_false_absence stale⟩

/-- Probe once, then resume after the wait. Only the two actual
polls are charged. The third scheduler inspection performs the return. -/
theorem resumed_hit :
    resume (provider source) (client Nat .first) (fun _ _ => 1) 2
      (Polling.start source .first 1 0) = result source .first 2 [7] .cut 2 :=
  (resumed_iff ..).mpr ⟨by decide,wins⟩

def waiting : Pull Unit Bool := fun _ => (.progress,())

theorem not_empty : ¬ answers waiting () (.done []) := by
  intro h
  obtain ⟨n,t,hit⟩ := absence.mp h
  exact forever_progress (fun _ => ⟨(),rfl⟩) (n+1) hit

def keep (_ : Nat) := true

theorem bag_only :
    Preserves (answers (Snapshot.scan keep) [1,2])
      (answers (Snapshot.scan keep) [2,1]) .bag ∧
    ¬ Preserves (answers (Snapshot.scan keep) [1,2])
      (answers (Snapshot.scan keep) [2,1]) .first := by
  constructor
  · exact (bag_iff (Snapshot.live keep) (Snapshot.live keep)).mpr (List.Perm.swap ..)
  · intro h
    have e := (first_iff (Snapshot.live keep) (Snapshot.live keep)).mp h
    cases e

theorem first_only :
    Preserves (answers (Snapshot.scan keep) [1,2,2])
      (answers (Snapshot.scan keep) [1,2]) .first ∧
    ¬ Preserves (answers (Snapshot.scan keep) [1,2,2])
      (answers (Snapshot.scan keep) [1,2]) .bag := by
  constructor
  · exact (first_iff (Snapshot.live keep) (Snapshot.live keep)).mpr rfl
  · intro h
    have e := ((bag_iff (Snapshot.live keep) (Snapshot.live keep)).mp h).length_eq
    cases e

abbrev Row := Nat × Bool

def captured : Array Row := #[(31,false),(61,true),(82,true)]

def published : Array Row := #[(15,true),(31,false),(61,true),(82,true)]

theorem changing_capture :
    let openAt := fun a => answers (ArrayPoll.poll Prod.snd) (FilteredSnapshot.start (a : Array Row))
    ¬ Preserves (openAt captured) (openAt published) .first := by
  intro openAt h
  have e := (first_iff (ArrayPoll.live _) (ArrayPoll.live _)).mp h
  cases e

theorem skip_before_match :
    Reads (Snapshot.scan Prod.snd) .first captured.toList 2 [(61,true)] .cut [(82,true)] ∧
    Reads (Snapshot.scan Prod.snd) .all captured.toList 4
      [(61,true),(82,true)] .exhausted [] :=
  ⟨.progress rfl (.first rfl),Snapshot.all Prod.snd captured.toList⟩

theorem dropping_one_hit :
    ¬ (∀ ys : List Row, (ys.filter (fun r => r.1 == 61)).filter Prod.snd =
                         ys.filter Prod.snd) := by
  intro h
  have bad := (Snapshot.select_iff ..).mp h (82,true) rfl
  cases bad

end Mettapedia.GSLT.Compilation.BottomUp.Cursor.Controls
