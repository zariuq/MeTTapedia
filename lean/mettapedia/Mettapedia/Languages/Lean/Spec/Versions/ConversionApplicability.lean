module

public import Mettapedia.Languages.Lean.Spec.ResReuse
public import Mettapedia.Languages.Lean.Spec.Versions.EntryControls

/-!
# Applicability of three conversion consumers

A successful-value consumer erases the difference between exhaustion and
refusal. Exact replay preserves all three outcomes. Proof reuse instead
transports a typed judgement through a validated finite interface.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision

open Check
open Mettapedia.GSLT.Dynamics.ObservationQualified.Applicability (available)
open Mettapedia.GSLT.Dynamics.ObservationQualified.Applicability.Reuse

namespace Conversion

open Res.Budget Evidence

variable {t u : Theory} {eqL : List Equation} {q : Query}

theorem search_mem : ask t eqL q ∈ searches Unit := by
  intro i j le
  by_cases out : ask t eqL q i = .out
  · exact .inl out
  · exact .inr (final le out).symm

/-- Look only at the saved result and two allowances. A guard miss
computes the requested search. -/
def consult (guard : Nat → Nat → Res Unit → Bool) (n : Nat) (r : Res Unit)
    (t : Theory) (eqL : List Equation) (q : Query) (m : Nat) :=
  if guard n m r then r else ask t eqL q m

theorem consult_exact (profile : SameProfile t u) (seen : t.visible = u.visible) (n m : Nat) :
    consult exactGuard n (ask t eqL q n) u eqL q m = ask u eqL q m := by
  unfold consult
  rw [same_search profile seen]
  split
  · rename_i keep
    exact ((exact_iff ..).mpr keep (Set.mem_univ _) _ search_mem rfl).symm
  · rfl

theorem consult_value (profile : SameProfile t u) (seen : t.visible = u.visible) (n m : Nat) :
    (consult valueGuard n (ask t eqL q n) u eqL q m).toOption =
      (ask u eqL q m).toOption := by
  unfold consult
  rw [same_search profile seen]
  split
  · rename_i keep
    exact ((value_iff ..).mpr keep (Set.mem_univ _) _ search_mem rfl).symm
  · rfl

end Conversion

namespace Store

/-- The table completeness proof is erased. Its presence is essential
when validating a saved equation against an enumerable table. -/
structure World where
  theory : Theory
  laws : List Equation
  complete : Core.Complete theory laws

def recorded (w : World) (q : Request) : Prop := ∃ e : Entry q, e.usable w.theory w.laws

def judgement (w : World) (q : Request) := Fact w.theory q

theorem proof_applicable (cases : Set World) (asked : Set Request) :
    hits Request ∈ available (run recorded judgement) judgement
      (observe (fun _ => Prop) asked) cases := by
  rw [accept_iff]
  rintro w _ q _ ⟨entry, valid⟩
  exact Entry.sound w.complete valid

/-- A positive lookup that was validated before a genuine extension can
be retained. A previously failed lookup is left to the current world. -/
theorem reuse_across_growth :
    hits Request ∈ available
      (run (fun p : World × World => recorded p.1) (fun p => recorded p.2))
      (fun p => recorded p.2) (observe (fun _ => Prop) Set.univ)
      {p | Grows p.1.theory p.2.theory} := by
  rw [accept_iff]
  rintro ⟨u,v⟩ more q _ ⟨entry, valid⟩
  exact ⟨entry,Entry.survives u.complete v.complete more valid⟩

end Store

namespace ConversionControls

open EntryControls ReuseControls Res.Budget

def askLeaf : Conversion.Query := ⟨0,.safe,[],leaf,leaf,kind⟩

/-- Refusal at sixteen and exhaustion at zero are distinct. If a
consumer only sees successes, either supplies the same observation. -/
theorem refusal_observers :
    let prior := Conversion.ask Theory.empty [] askLeaf 16
    let fresh := Conversion.ask Theory.empty [] askLeaf 0
    prior = .no ∧ fresh = .out ∧ exactGuard 16 0 prior = false ∧
      valueGuard 16 0 prior = true ∧ prior.toOption = fresh.toOption := by
  have a : Conversion.ask Theory.empty [] askLeaf 16 = .no := no_is_not_permanent.1
  have b : Conversion.ask Theory.empty [] askLeaf 0 = .out := by rw [Conversion.ask_eq]; rfl
  exact ⟨a,b,by rw [a]; rfl,by rw [a]; rfl,by rw [a,b]; rfl⟩

theorem change_of_world :
    let prior := Conversion.ask Theory.empty [] askLeaf 16
    let fresh := Conversion.ask old [] askLeaf 16
    exactGuard 16 16 prior = true ∧ valueGuard 16 16 prior = true ∧
      prior.toOption ≠ fresh.toOption := by
  have a : Conversion.ask Theory.empty [] askLeaf 16 = .no := no_is_not_permanent.1
  have b : Conversion.ask old [] askLeaf 16 = .ok () := no_is_not_permanent.2
  simp only [a,b]
  exact ⟨rfl,rfl,by nofun⟩

/-- Reusing the checked theorem says nothing about whether a particular
invocation has enough fuel to find it. -/
theorem checked_but_exhausted :
    Store.Fact edit query ∧ Conversion.ask edit [] askLeaf 0 = .out ∧
      Conversion.ask edit [] askLeaf 16 = .ok () := by
  refine ⟨replay_after_edit,?_,?_⟩ <;> rw [Conversion.ask_eq] <;> rfl

end ConversionControls

end Mettapedia.Languages.Lean.Spec.Revision
