module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Scan
public import Mettapedia.GSLT.Coordination.ConsensusNumbers.Universality

/-!
# Deriving atomic publication for an executable region

A caller specifies a site and arguments. Only the body addressed by
this operation runs. The result distinguishes outside the fragment,
failure and success. The last case returns the computed change, so the
client can inspect the precise occurrences that moved.

Linearizability and wait-freedom below are in the abstract shared-object
model. An object operation is total in that model. It does not imply a
time bound on a foreign evaluator or termination of repeated search.
-/
@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Atomic

open Interface (Frames)
open Mettapedia.GSLT.Coordination.ConsensusNumbers
open Universal

variable {Obj O Q A J : Type} {Tm : Obj → Type} {Hom : Obj → Obj → Type}
  {Ops : Obj → Type → Type → Type 1} [DecidableEq O]
  (X : Frames Tm Hom) (L : Language Ops Tm Hom O Q A)

structure Region (L : Language Ops Tm Hom O Q A) (J : Type) where
  site : (s : Snapshot Tm O Q) → J → L.Site s
  known : {a : Obj} → ∀ {U V}, Ops a U V → Bool
  compute : (s : Snapshot Tm O Q) → Machine (Ops s.frame)
  agrees : ∀ (s : Snapshot Tm O Q) {U V} (op : Ops s.frame U V), known op = true →
    ∀ x y, compute s op x = some y ↔ L.meaning s op x y

inductive Reply (Tm : Obj → Type) (Hom : Obj → Obj → Type) (O Q : Type) where
  | outside
  | refused
  | committed (a : Obj) (p : Change Tm Hom O Q a)

variable {L} (R : Region L J) (s : Snapshot Tm O Q)

def inRegion (j : J) := (L.lookup s (R.site s j)).code.accepts R.known

instance legalDecidable (p : Change Tm Hom O Q s.frame) : Decidable (p.Legal s) := by
  unfold Change.Legal
  infer_instance

def call (input : J × A) : Snapshot Tm O Q × Reply Tm Hom O Q :=
  let r := L.lookup s (R.site s input.1)
  if inRegion R s input.1 then
    match (r.code.run (R.compute s) (r.capture,input.2)).1 with
    | none => (s,.refused)
    | some p => if p.Legal s then (publish X s p,.committed s.frame p) else (s,.refused)
  else (s,.outside)

theorem exact_call (j : J) (a : A) (p : Change Tm Hom O Q s.frame) (t : Snapshot Tm O Q) :
    let r := L.lookup s (R.site s j)
    call X R s (j,a) = (t,.committed s.frame p) ↔
      inRegion R s j = true ∧ r.code.Yields (L.meaning s) (r.capture,a) p ∧
        p.Legal s ∧ publish X s p = t := by
  intro r
  by_cases ok : inRegion R s j = true
  · have yes := Body.correct (L.meaning s) (R.compute s) R.known (R.agrees s)
      r.code ok (r.capture,a) p
    rw [← yes]
    change (if inRegion R s j then match (r.code.run (R.compute s) (r.capture,a)).1 with
      | none => (s,Reply.refused)
      | some q => if q.Legal s then (publish X s q,.committed s.frame q) else (s,.refused)
      else (s,.outside)) = _ ↔ _
    rw [ite_eq_left ok]
    cases (r.code.run (R.compute s) (r.capture,a)).1 with
    | none => simp
    | some q =>
      by_cases good : q.Legal s
      · simp [good,ok]
        aesop
      · simp [good,ok]
        rintro rfl
        simp [good]
  · simp [call,ok]

theorem complete (covers : Function.Surjective (R.site s))
    (ok : ∀ j, inRegion R s j = true) (t : Snapshot Tm O Q) :
    (∃ j a p, call X R s (j,a) = (t,.committed s.frame p)) ↔ (L.execution X).Moves s t := by
  rw [moves]
  constructor
  · rintro ⟨j,a,p,h⟩
    exact ⟨_,a,p,((exact_call ..).mp h).2⟩
  · rintro ⟨i,a,p,y⟩
    obtain ⟨j,rfl⟩ := covers i
    exact ⟨j,a,p,(exact_call ..).mpr ⟨ok _,y⟩⟩

def service : DetObject :=
  ⟨Snapshot Tm O Q,J × A,Reply Tm Hom O Q,call X R⟩

/-- Only per-slot consensus and announcement registers are required.
The second base uses match and insertions with an atomic absence test. -/
theorem implementations [DecidableEq A] [DecidableEq J] (n : ℕ) :
    Implements (consensusBase n (J × A)).toObject (service X R) s n ∧
    Implements (noTakeSpace (Code n (J × A))).toObject (service X R) s n :=
  ⟨consensus_universal (service X R) s n,
    noTakeSteps_universal (n := n) (service X R) s (id : Code n (J × A) → _) Function.injective_id⟩

namespace Aggregate

open Worlds.Packages (extend)
variable {V : Type} [LinearOrder V] [AddCommMonoid V]
  (external : V → V → Prop) (cut : V) (q w : Q)

def region : Region (Collect.language (O := O) X external cut q w) Unit where
  site _ _ := PUnit.unit
  known := Collect.known
  compute x := Collect.machine x X
  agrees x := Collect.implements x X external

theorem on_program (x y : Snapshot (Collect.Data Tm O V) O Q) :
    (∃ j a p, call (extend X _) (region X external cut q w) x (j,a) = (y,.committed x.frame p)) ↔
      ((Collect.language X external cut q w).execution (extend X _)).Moves x y := by
  apply complete
  · rintro ⟨⟩; exact ⟨(),rfl⟩
  · intro j; rfl

end Aggregate
end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Atomic
