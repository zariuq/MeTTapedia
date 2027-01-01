module

public import Mettapedia.Languages.Lean.Spec.Versions.OrderedReplay

/-!
# A finite reuse test for declarations in source order

The first pass compares the retained observations with the receiving
library. It can miss a newly available derivation and is never a
refusal test. After a hit only the policy and the insertion points
remain. These are tested on the successive prefixes without repeating
inference or conversion.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.Publication

open Check Evidence Theory Independent
open _root_.Lean (Name DefinitionSafety)

variable {p q : AxiomPolicy} {t u : Theory} {b : Publication} {bs : List Publication}

private theorem axiom_test (p : AxiomPolicy) (n : Name) (marked : Bool) :
    axiomAllowedB p n marked = true ↔ axiomAllowed p n marked := by
  refine ⟨axiomAllowed_of_B, ?_⟩
  rintro ⟨name, modeOk, present⟩
  rw [axiomAllowedB, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true]
  refine ⟨⟨(isQuotFamily_eq n).symm.trans name, ?_⟩, ?_⟩
  · cases marked
    · exact .inl rfl
    · exact .inr (modeOk rfl)
  · split
    · rfl
    · next wl eq =>
      rw [eq] at present
      exact List.any_eq_true.mpr ⟨n, present, nameEqB_iff.mpr rfl⟩

def allows (p : AxiomPolicy) (t : Theory) : ConstInfo → Bool
  | .axiomInfo n U A risk =>
    axiomAllowedB p n risk && (p.allowedAxioms.isNone || Core.canonicalB t.revision t.env n U A)
  | .defnInfo n _ _ _ s => !quotNameB n && decide (s ≠ .unsafe) && safetyAllowedB p s
  | .thmInfo n .. => !quotNameB n
  | .opaqueInfo n _ _ _ risk => !quotNameB n && (!risk || p.allowUnsafe)
  | _ => false

private theorem allows_iff (p : AxiomPolicy) (t : Theory) (c : ConstInfo) :
    allows p t c = true ↔ allowed p t c := by
  cases c with
  | axiomInfo =>
    simp only [allows, allowed, Bool.and_eq_true, axiom_test, Bool.or_eq_true, Core.canonicalB_iff]
    cases p.allowedAxioms <;> simp
  | defnInfo _ _ _ _ s =>
    cases s <;> simp [allows, allowed, isQuotFamily_eq, safetyAllowedB]
  | opaqueInfo _ _ _ _ risk =>
    cases risk <;> simp [allows, allowed, isQuotFamily_eq]
  | thmInfo => simp [allows, allowed, isQuotFamily_eq]
  | _ => simp [allows, allowed]

def test (p : AxiomPolicy) (t : Theory) : Publication → Bool
  | .one c => (t.env.lookup c.name).isNone && allows p t c
  | .block n s ds =>
    safetyAllowedB p s && (mutualInfos n s ds).all fun c => (t.env.lookup c.name).isNone

theorem test_iff : test p t b = true ↔ Available p t b := by
  cases b with
  | one => simp [test, Available, allows_iff, Option.isNone_iff_eq_none]
  | block n s ds =>
    rw [test, Available, Bool.and_eq_true, List.all_eq_true]
    constructor
    · rintro ⟨safe, fresh⟩
      exact ⟨(safetyAllowed_of_B safe).1, (safetyAllowed_of_B safe).2,
        fun c m => Option.isNone_iff_eq_none.mp (fresh c m)⟩
    · rintro ⟨yes, can, free⟩
      refine ⟨?_, fun c m => Option.isNone_iff_eq_none.mpr (free c m)⟩
      cases s with
      | «unsafe» => exact yes rfl
      | «partial» => exact can rfl
      | safe => rfl

def checkNames (p : AxiomPolicy) (t : Theory) : List Publication → Bool
  | [] => true
  | b :: rest => test p t b && checkNames p (Core.insert t b.records) rest

theorem checkNames_iff :
    checkNames p t bs = true ↔ Across (Available p) t bs := by
  induction bs generalizing t with
  | nil => exact ⟨fun _ => .empty _, fun _ => rfl⟩
  | cons b rest ih => rw [checkNames, Bool.and_eq_true, test_iff, ih, Core.insert_eq, across_iff]

/-- A match is required before either decision is conclusive. The
negative conclusion excludes this precise sequence of publications
with these rules. It makes no claim that some theorem is false. -/
theorem decisions (prior : History p t) (done : Across (Checked p) t bs)
    {eqL : List Equation} (complete : Core.Complete t eqL) :
    ∃ facts, recheck t eqL facts = true ∧
      ∀ u es, SameProfile t u → Core.Complete u es → recheck u es facts = true →
        ∀ q, (checkNames q u bs = true ↔ Across (Checked q) u bs) ∧
          (checkNames q u bs = false ↔ ¬Across (Checked q) u bs) ∧
          (History q u → checkNames q u bs = true → History q (install u bs)) := by
  obtain ⟨facts, seen, again⟩ := Across.replay prior done complete
  refine ⟨facts, seen, ?_⟩
  intro u es profile table accept q
  obtain ⟨exactly, valid⟩ := again u es profile table accept q
  have yes := (checkNames_iff (p := q) (t := u) (bs := bs)).trans exactly.symm
  exact ⟨yes, by rw [← yes, Bool.not_eq_true], fun h ok => valid h (checkNames_iff.mp ok)⟩

end Mettapedia.Languages.Lean.Spec.Revision.Publication
