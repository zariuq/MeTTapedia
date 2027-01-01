module

public import Mettapedia.Languages.Lean.Spec.Versions.EvidenceTransport

/-!
# Reads satisfied by a block itself

The bodies of a mutual declaration are checked with all its names
already in scope. Recording those names as prerequisites in the old
environment would make a correct recursive definition unusable.

A name lookup is supplied by the block when its name occurs there.
A projection permission, an eta permission and an equation are
separate observations. This operation adds no such permission.
The equations seen after installation agree with the prior ones
in an admitted history. The converse uses the fact that every
registered equation in that history is already enabled.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.Evidence

open _root_.Lean (Name DefinitionSafety)
open Theory

variable {t u : Theory} {s : DefinitionSafety} {cs : List ConstInfo}
    {facts : List Need} {d : Need} {n : Name}

/-- An ordinary declaration block supplies these observations itself. -/
def supplied (cs : List ConstInfo) : Need → Bool
  | .signature n .. | .declaration n .. => cs.any fun c => nameEqB c.name n
  | .project _ | .eta _ | .equation _ => false

private theorem declared_here :
    (cs.any fun c => nameEqB c.name n) = true ↔ n ∈ cs.map ConstInfo.name := by
  simp [List.any_eq_true, nameEqB_iff]

def external (cs : List ConstInfo) (facts : List Need) : List Need :=
  facts.filter fun d => !supplied cs d

theorem mem_external : d ∈ external cs facts ↔ d ∈ facts ∧ supplied cs d = false := by
  simp [external]

private theorem earlier (away : n ∉ cs.map ConstInfo.name) :
    (t.append cs).visible.lookup n = t.visible.lookup n := by
  have found := Env.lookup_foldl_extend_of_not_mem (E := t.env) away
  simp only [Theory.visible, Theory.append]
  cases t.revision <;> simp only [Revision.visible, Env.hideProofs, found]

private theorem local_read (profile : SameProfile t u)
    (distinct : (cs.map ConstInfo.name).Nodup) (here : n ∈ cs.map ConstInfo.name) :
    (t.append cs).visible.lookup n = (u.append cs).visible.lookup n := by
  obtain ⟨ci, m, rfl⟩ := List.mem_map.mp here
  have ht := Env.lookup_foldl_extend_of_mem (E := t.env) distinct m
  have hu := Env.lookup_foldl_extend_of_mem (E := u.env) distinct m
  simp only [Theory.visible, Theory.append, profile.revision]
  cases u.revision <;> simp only [Revision.visible, Env.hideProofs, ht, hu]

/-- An internal observation transfers without any premise about
the old lookup at its name. -/
theorem supplied_iff (profile : SameProfile t u)
    (distinct : (cs.map ConstInfo.name).Nodup) (here : supplied cs d = true) :
    Holds (t.append cs) s d ↔ Holds (u.append cs) s d := by
  cases d <;> simp only [supplied, declared_here] at here
  case signature | declaration => simp only [Holds, local_read profile distinct here]
  all_goals contradiction

/-- Looking only at the earlier table suffices for the external part.
The hypothesis on equations is needed only for reads of equations. -/
theorem external_before (active : ∀ ⦃o df⦄, t.registered o df → t.enabled df o)
    (seen : Matches (t.append cs) s facts) : Matches t s (external cs facts) := by
  intro item mem
  obtain ⟨read, outside⟩ := mem_external.mp mem
  have yes := seen _ read
  cases item with
  | signature n | declaration n =>
    have away : n ∉ cs.map ConstInfo.name := by
      intro present
      rw [supplied, declared_here.mpr present] at outside
      contradiction
    simpa only [Holds, earlier away] using yes
  | project | eta => exact yes
  | equation =>
    obtain ⟨o, rule, _⟩ := yes
    exact ⟨o, rule, active rule⟩

/-- The receiving theory need not validate any reference to the block
itself. It must still be able to install the block. -/
theorem after_of_external (seen : Matches (t.append cs) s facts)
    (profile : SameProfile t u) (distinct : (cs.map ConstInfo.name).Nodup)
    (more : Grows u (u.append cs)) (haveAll : Matches u s (external cs facts)) :
    Matches (u.append cs) s facts := by
  intro item read
  cases h : supplied cs item with
  | true => exact (supplied_iff profile distinct h).mp (seen _ read)
  | false => exact preserved more haveAll _ (mem_external.mpr ⟨read, h⟩)

/-- Exact validation of a known list of observations after an edit.
The conclusion is about preserving this list. Other derivations
may work when this one loses an observation. -/
theorem after_iff (seen : Matches (t.append cs) s facts) (profile : SameProfile t u)
    (valid : Valid u) (distinct : (cs.map ConstInfo.name).Nodup)
    (free : ∀ ci ∈ cs, u.env.lookup ci.name = none) :
    Matches (u.append cs) s facts ↔ Matches u s (external cs facts) :=
  ⟨external_before valid.active,
    after_of_external seen profile distinct (grows_append free distinct)⟩

theorem Supports.before_block {P : Theory → Prop}
    (checked : Supports (t.append cs) s P) (valid : Valid t)
    (distinct : (cs.map ConstInfo.name).Nodup) :
    Supports t s (fun u => (∀ ci ∈ cs, u.env.lookup ci.name = none) → P (u.append cs)) := by
  obtain ⟨facts, seen, go⟩ := checked
  exact ⟨external cs facts, external_before valid.active seen, fun u profile reads free =>
    go _ ⟨profile.revision, profile.projection⟩
      (after_of_external seen profile distinct (grows_append free distinct) reads)⟩

end Mettapedia.Languages.Lean.Spec.Revision.Evidence
