module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedFrameHistory
public import Mettapedia.GSLT.Compilation.Correctness.OrderedConversionExact

/-!
# Exterior conversions at a nested position

A selected step can have two actual, nontrivial changes of representative.
Keep their levels, their orientation and their position relative to
the selected rule. The certificates are checked against the *enclosing*
terms. Their existence is exact when the selected body can be placed.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)
open Mettapedia.GSLT.Control

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

open Ordered.Native.Copying.Converting (Proof)
open Prefixes Independent

/-- The selected step alone, omitting only the two exterior conversions. -/
def core (e : Event) : Event :=
  {e with start := e.before,finish := e.after,enter := 0,leave := 0}

theorem core_valid (e : Firing A) : Event.program A (core e.val) :=
  (Event.check_iff ..).mpr ⟨rfl,((Event.check_iff ..).mp e.property).2.1,rfl⟩

theorem core_frame (ss : Context A) (e : Event) : core (frame ss e) = frame ss (core e) := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    change core (s.frame (frame ss e)) = s.frame (frame ss (core e))
    rw [← ih]
    cases s <;> rfl

structure Exterior where
  enter : Proof
  leave : Proof

namespace Exterior

variable (A : Stage) (e : Event) (proofs : Exterior)

def check : Bool :=
  proofs.enter.checkAt A.provider A.definition e.enter (.conv e.start e.before) &&
  proofs.leave.checkAt A.provider A.definition e.leave (.conv e.after e.finish)

theorem read (ok : check A e proofs) :
    (conversion A e.enter).r e.start e.before ∧ (conversion A e.leave).r e.after e.finish := by
  obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨Proof.checkAt_sound _ _ first,Proof.checkAt_sound _ _ last⟩

theorem available :
    (∃ h, check A e h) ↔
      (conversion A e.enter).r e.start e.before ∧ (conversion A e.leave).r e.after e.finish := by
  refine ⟨fun ⟨_,h⟩ => read _ _ _ h,?_⟩
  rintro ⟨first,last⟩
  obtain ⟨p,hp⟩ := (Proof.checkAt_iff A.provider A.definition e.enter (.conv e.start e.before)).mpr first
  obtain ⟨q,hq⟩ := (Proof.checkAt_iff A.provider A.definition e.leave (.conv e.after e.finish)).mpr last
  exact ⟨⟨p,q⟩,Bool.and_eq_true_iff.mpr ⟨hp,hq⟩⟩

theorem attach (active : Event.program A (core e)) (ok : check A e proofs) :
    Event.program A e := by
  obtain ⟨first,last⟩ := read A e proofs ok
  exact (Event.check_iff ..).mpr ⟨first,((Event.check_iff ..).mp active).2.1,last⟩

end Exterior

/-- If the selected body lifts, then requiring checked evidence at the
recorded levels is both necessary and sufficient. The equation proofs
may have to change at the new positions. -/
theorem exterior_iff (ss : Context A) (e : Firing A) (ok : accepts ss (core e.val)) :
    (∃ h, Exterior.check A (frame ss e.val) h) ↔ Event.program A (frame ss e.val) := by
  constructor
  · rintro ⟨h,yes⟩
    exact Exterior.attach A _ h ((core_frame ss _).symm ▸
      checked ss ⟨_,core_valid e⟩ ok) yes
  · intro step
    obtain ⟨a,_,b⟩ := (Event.check_iff ..).mp step
    exact (Exterior.available ..).mpr ⟨a,b⟩

def verified (ss : Context A) (cert : Event → Exterior) (e : Event) : Bool :=
  accepts ss (core e) && Exterior.check A (frame ss e) (cert e)

theorem certified (ss : Context A) (cert : Event → Exterior) (e : Firing A)
    (ok : verified ss cert e.val) : Event.program A (frame ss e.val) := by
  obtain ⟨yes,done⟩ := Bool.and_eq_true_iff.mp ok
  exact (exterior_iff ss e yes).mp ⟨_,done⟩

def by_evidence (ss : Context A) (cert : Event → Exterior) : Action A A (wrap ss) :=
  place ss _ (certified ss cert)

theorem evidence_image (ss : Context A) (cert : Event → Exterior) (p q : History A) :
    imageOf (by_evidence ss cert) p = some q ↔
      (∀ e ∈ word p.block.val, accepts ss (core e) ∧ Exterior.check A (frame ss e) (cert e)) ∧
        word q.block.val = (word p.block.val).map (frame ss) := by
  refine (image_with_iff ss _ (certified ss cert) p q).trans ?_
  simp only [List.all_eq_true,verified,Bool.and_eq_true]

theorem evidence_iff (ss : Context A) (p q : History A) :
    (∃ cert, imageOf (by_evidence ss cert) p = some q) ↔
      (∀ e ∈ word p.block.val, accepts ss (core e)) ∧
        word q.block.val = (word p.block.val).map (frame ss) := by
  constructor
  · rintro ⟨cert,ok⟩
    obtain ⟨each,out⟩ := (evidence_image ..).mp ok
    exact ⟨fun e h => (each e h).1,out⟩
  · rintro ⟨valid,same⟩
    have can (e : Event) : ∃ h, e ∈ word p.block.val → Exterior.check A (frame ss e) h := by
      classical
      by_cases mem : e ∈ word p.block.val
      · have prog := (Live.reads q.block.val).2 (frame ss e)
          (same.symm ▸ (List.mem_map_of_mem mem : frame ss e ∈ (word p.block.val).map (frame ss)))
        obtain ⟨x,h⟩ := (exterior_iff ss ⟨e,(Live.reads p.block.val).2 e mem⟩ (valid e mem)).mpr prog
        exact ⟨x,fun _ => h⟩
      exact ⟨⟨.refl,.refl⟩,fun h => (mem h).elim⟩
    choose cert check using can
    exact ⟨cert,(evidence_image ..).mpr ⟨fun e h => ⟨valid e h,check e h⟩,same⟩⟩

theorem receipt_with_conversions (m : Menu f) (ss : Context B) (p : History A) (is : List ℕ)
    (q : History B) :
    (∃ cert, (is,q) ∈ Menu.issue (Menu.after m (by_evidence ss cert)) p) ↔
      ∃ h, (is,h) ∈ Menu.issue m p ∧ (∀ e ∈ word h.block.val, accepts ss (core e)) ∧
        word q.block.val = (word h.block.val).map (frame ss) := by
  simp only [Menu.receipt]
  rw [exists_comm]
  exact exists_congr fun h => by rw [exists_and_left,evidence_iff]

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames
