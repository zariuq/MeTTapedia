module

public import Mettapedia.Languages.Lean.Spec.Versions.HeadSupport
public import Mettapedia.Languages.Lean.Spec.Versions.HeadRepairControls

/-!
# Checked revisions and collisions

The alias and its target occupy two lanes. The unrelated event has its
own lane in one representation and collides in another. Both lead to
the same answer and retained length. A replacement needs the first
read again only for validation. Its second read changes the result.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.HeadSupportControls

open _root_.Lean (Name)
open Mettapedia.Machines SupportWord
open ReuseControls RepairControls

def splitLane (n : Name) : Fin 64 :=
  if nameEqB n `Alias then 0 else if nameEqB n `Leaf then 1 else 2

def crowded : Lane Name := fun _ => 0
def extension := [entry `Other changed]

def clear (lane : Lane Name) :=
  separated (Head.cached lane old 0 .safe 9 start).word
    (Head.writes lane old.revision extension)

def check (lane : Lane Name) :=
  Head.service.machine.refresh (Head.byName lane) (Head.symbol extra 0 .safe) 3 start
    (Head.writes lane old.revision extension) (Head.cached lane old 0 .safe 9 start)

theorem collision :
    clear splitLane = true ∧ clear crowded = false ∧
    (check splitLane).2 = 3 ∧ (check crowded).2 = 3 ∧
    (check splitLane).1.reply = (check crowded).1.reply := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  have E (lane : Lane Name) : (check lane).1.reply = Head.observe extra 0 .safe 3 start := by
    unfold check extra extension
    rw [Head.after_events lane old 0 .safe [entry `Other changed] 9 3 start,Head.cached,
      AdaptiveSlice.Machine.prepare_reply]
    rfl
  exact (E splitLane).trans (E crowded).symm

def replaced (lane : Lane Name) :=
  Head.service.machine.refresh (Head.byName lane) (Head.symbol edit 0 .safe) 3 start
    (Head.writes lane Theory.empty.revision (definitions original) |||
      Head.writes lane Theory.empty.revision (definitions changed))
    (Head.cached lane old 0 .safe 9 start)

theorem replacement (lane : Lane Name) :
    (replaced lane).2 = 1 ∧ Head.status 3 (replaced lane).1.reply.answer = .ok changed := by
  unfold replaced edit old
  rw [Head.after_replacement lane Theory.empty 0 .safe (definitions original)
    (definitions changed) 9 3 start]
  constructor
  · exact edit_cut.1
  · rw [Head.cached,AdaptiveSlice.Machine.prepare_reply]
    exact after

/-- An empty update summary would silently reuse a refusal after
installing the missing declaration. The real event summary prevents it. -/
theorem missed_installation :
    let missing := Head.cached crowded Theory.empty 0 .safe 3 start
    let dirty := Head.writes crowded Theory.empty.revision (definitions original)
    let query := Head.service.machine.refresh (Head.byName crowded) (Head.symbol old 0 .safe) 3 start
    Head.status 3 (query 0 missing).1.reply.answer = .no ∧
    ¬ Changes (Head.byName crowded) (Head.symbol Theory.empty 0 .safe)
        (Head.symbol old 0 .safe) 0 ∧
    (query dirty missing).2 = 0 ∧
    Head.status 3 (query dirty missing).1.reply.answer = .ok original := by
  dsimp only
  refine ⟨rfl,?_,by decide +kernel,?_⟩
  · intro unsound
    have pr := unsound (`Alias,[]) (by decide +kernel)
    simp at pr
  · exact (Head.after_events_answer crowded Theory.empty 0 .safe
      (definitions original) 3 3 start).trans before

end Mettapedia.Languages.Lean.Spec.Revision.HeadSupportControls
