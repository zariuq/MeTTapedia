module

public import Mettapedia.GSLT.Dynamics.StoreReachability

/-!
# Changing a recursive effect summary

For one effect bit a head is a seed when some local row directly
has the effect. Draw an edge from a callee to each caller. The bit
propagates from the seeds along these reverse edges. Reachability
already gives the least solution, even for recursive groups.

An edit can change the seeds and the incoming edges of the heads
being edited. For additions there is a local test for keeping the
entire old answer. After deletions a cycle may support a stale bit
forever if one merely checks the local equations. Recompute the
affected part from direct seeds and incoming facts from outside.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.Growing

namespace Effects

open Mettapedia.GSLT.Dynamics.StoreReachability (Store Reach)

variable {H : Type} {old now : Store H} {changed : H → Prop} {x : H}

/-- The changed heads are the ones whose own rows may have changed.
Their callers can be affected without being in this initial set. -/
structure Edit (old now : Store H) (changed : H → Prop) : Prop where
  localFact : ∀ i, ¬changed i → (old.root i ↔ now.root i)
  uses : ∀ i, ¬changed i → ∀ j, (old.pointsTo j i ↔ now.pointsTo j i)

structure Adds (old now : Store H) : Prop where
  localFact : ∀ i, old.root i → now.root i
  uses : ∀ i j, old.pointsTo i j → now.pointsTo i j

def affected (g : Store H) (changed : H → Prop) : H → Prop :=
  Reach {g with root := changed}

theorem Edit.reverse (e : Edit old now changed) : Edit now old changed :=
  ⟨fun i h => (e.localFact i h).symm,fun i h j => (e.uses i h j).symm⟩

/-- Either adjacency list gives the same reverse closure. Edges
entering a changed head are irrelevant to reaching that head. -/
theorem Edit.propagate (e : Edit old now changed) (hit : affected old changed x) :
    affected now changed x := by
  induction hit with
  | root seed => exact .root seed
  | @step i j prior edge ih =>
    by_cases dirty : changed j
    · exact .root dirty
    · exact .step ih ((e.uses j dirty i).mp edge)

theorem Edit.same_region (e : Edit old now changed) :
    affected old changed = affected now changed :=
  funext fun _ => propext ⟨e.propagate,e.reverse.propagate⟩

theorem Edit.stays (e : Edit old now changed) (here : Reach old x)
    (clean : ¬ affected old changed x) : Reach now x := by
  induction here with
  | @root i seed => exact .root ((e.localFact i (fun h => clean (.root h))).mp seed)
  | @step i j _ edge ih =>
    exact .step (ih fun h => clean (.step h edge))
      ((e.uses j (fun h => clean (.root h)) i).mp edge)

theorem Edit.outside (e : Edit old now changed) (clean : ¬ affected old changed x) :
    Reach now x ↔ Reach old x :=
  ⟨fun h => e.reverse.stays h (by rwa [← e.same_region]),fun h => e.stays h clean⟩

/-- A new local fact or an edge carrying an existing bit is the
only possible first departure from the old propagation. -/
def SafeAdds (old now : Store H) (changed : H → Prop) :=
  ∀ i, changed i →
    (now.root i → Reach old i) ∧ (∀ j, now.pointsTo j i → Reach old j → Reach old i)

theorem adds_iff (e : Edit old now changed) (add : Adds old now) :
    Reach now = Reach old ↔ SafeAdds old now changed := by
  constructor
  · intro same i _
    rw [← same]
    exact ⟨.root,fun j edge h => .step h edge⟩
  · intro good
    funext x
    apply propext
    constructor
    · intro h
      induction h with
      | @root i seed =>
        by_cases edited : changed i
        · exact (good i edited).1 seed
        · exact .root ((e.localFact i edited).mpr seed)
      | @step j i _ edge ih =>
        by_cases edited : changed i
        · exact (good i edited).2 _ edge ih
        · exact .step ih ((e.uses i edited j).mpr edge)
    · intro h
      exact Reach.map id add.localFact add.uses h

/-- Rebuild inside the reverse closure, starting from the new local
facts and the old answers at the unchanged boundary. -/
def repair (old now : Store H) (changed : H → Prop) : Store H where
  root i := affected old changed i ∧ (now.root i ∨
    ∃ j, ¬ affected old changed j ∧ Reach old j ∧ now.pointsTo j i)
  pointsTo j i := affected old changed j ∧ affected old changed i ∧ now.pointsTo j i

theorem repaired (e : Edit old now changed) :
    Reach (repair old now changed) x ↔ affected old changed x ∧ Reach now x := by
  constructor
  · intro h
    induction h with
    | @root i seed =>
      obtain ⟨inside,direct|⟨j,clean,held,edge⟩⟩ := seed
      · exact ⟨inside,.root direct⟩
      · exact ⟨inside,.step (e.stays held clean) edge⟩
    | step _ edge ih => exact ⟨edge.2.1,.step ih.2 edge.2.2⟩
  · rintro ⟨inside,h⟩
    induction h with
    | root seed => exact .root ⟨inside,.inl seed⟩
    | @step j i prev edge ih =>
      by_cases fromHere : affected old changed j
      · exact .step (ih fromHere) ⟨fromHere,inside,edge⟩
      · exact .root ⟨inside,.inr ⟨j,fromHere,(e.outside fromHere).mp prev,edge⟩⟩

theorem restore (e : Edit old now changed) :
    Reach now x ↔ Reach (repair old now changed) x ∨
      (¬ affected old changed x ∧ Reach old x) := by
  rw [repaired e]
  by_cases inside : affected old changed x
  · simp [inside]
  · simp [inside,e.outside inside]

end Effects

end Mettapedia.GSLT.Compilation.BottomUp.Growing
