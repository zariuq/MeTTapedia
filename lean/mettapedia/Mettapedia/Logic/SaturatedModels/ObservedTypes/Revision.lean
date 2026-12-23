module

public import Mettapedia.Logic.SaturatedModels.ObservedTypes.Plans

/-! # Revising a finite observation

An old observation need not determine the new one. Test this on one
occupied fibre, using *joint* source rows. Marginal coverage is insufficient.
The two representatives returned on failure defeat every possible decoder
that sees only the old state. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.ObservedTypes

open Mettapedia.Logic.LP
open Mettapedia.Logic.LP.FirstOrderBridge
open Mettapedia.Logic.LP.FirstOrderRewriting
open Mettapedia.Logic.SaturatedModels.Regular

namespace Revision

variable {X M N : Type*}

inductive Verdict (X N : Type*)
  | outside
  | recover (answer : N)
  | lost (left right : X)
  deriving DecidableEq

def change [DecidableEq M] [DecidableEq N] (old : X → M) (new : X → N)
    (rows : List X) (m : M) : Verdict X N :=
  let fibre := rows.filter fun x => old x == m
  match fibre with
  | [] => .outside
  | x :: rest =>
    match rest.find? fun y => new y != new x with
    | none => .recover (new x)
    | some y => .lost x y

def Valid (old : X → M) (new : X → N) (m : M) : Verdict X N → Prop
  | .outside => ∀ x, old x ≠ m
  | .recover n => (∃ x, old x = m) ∧ ∀ x, old x = m → new x = n
  | .lost x y => old x = m ∧ old y = m ∧ new x ≠ new y

def Joint (old : X → M) (new : X → N) (rows : List X) : Prop :=
  ∀ x, ∃ y ∈ rows, old y = old x ∧ new y = new x

theorem change_valid [DecidableEq M] [DecidableEq N]
    {old : X → M} {new : X → N} {rows : List X} (h : Joint old new rows) (m : M) :
    Valid old new m (change old new rows m) := by
  let fibre := rows.filter fun x => old x == m
  have sound : ∀ x ∈ fibre, old x = m := by
    intro x hx
    exact eq_of_beq (List.mem_filter.mp hx).2
  have cover : ∀ x, old x = m → ∃ y ∈ fibre, new y = new x := by
    intro x hx
    obtain ⟨y, hy, ho, hn⟩ := h x
    exact ⟨y, List.mem_filter.mpr ⟨hy, beq_iff_eq.mpr (ho.trans hx)⟩, hn⟩
  unfold change
  dsimp only
  generalize he : rows.filter (fun x => old x == m) = xs
  change fibre = xs at he
  rw [← he]
  generalize hf : fibre = xs
  cases xs with
  | nil =>
    intro x hx
    obtain ⟨y, hy, _⟩ := cover x hx
    simp [hf] at hy
  | cons x rest =>
    rw [hf] at sound cover
    have hx := sound x List.mem_cons_self
    simp only
    split
    · rename_i hn
      refine ⟨⟨x, hx⟩, fun t ht => ?_⟩
      obtain ⟨y, hy, hy'⟩ := cover t ht
      rw [← hy']
      rcases List.mem_cons.mp hy with rfl | hy
      · rfl
      · simpa using List.find?_eq_none.mp hn y hy
    · rename_i y hy
      refine ⟨hx, sound y (List.mem_cons_of_mem _ (List.mem_of_find?_eq_some hy)), ?_⟩
      exact Ne.symm (by simpa using List.find?_some hy)

theorem lost_refutes {old : X → M} {new : X → N} {m : M} {x y : X}
    (h : Valid old new m (.lost x y)) :
    ¬ ∃ decode : M → N, ∀ t, old t = m → decode m = new t := by
  rintro ⟨decode, ok⟩
  exact h.2.2 ((ok x h.1).symm.trans (ok y h.2.1))

universe u v w

theorem joint_closed {σ : LPSignature.{u,u,v,u}} {Q : Type w} {A : DTA σ Q}
    {rows : List (GroundTerm σ)} (h : Closed A rows) (old : Q → M) (new : Q → N) :
    Joint (old ∘ A.evalGround) (new ∘ A.evalGround) rows := by
  intro t
  obtain ⟨r, hr, he⟩ := h.covers t
  exact ⟨r, hr, congrArg old he, congrArg new he⟩

end Revision

namespace Plans

def basis : List Plan := [done, ask, act, both act ask]

theorem basis_closed : Closed see basis := by
  have all : ∀ q : Bool × Bool, q ∈ basis.map see.evalGround := by decide +kernel
  exact closed_of_states (fun _ => all _) (fun _ _ _ => all _)

open Revision

theorem asks_revision :
    Valid (keep.kind ∘ see.evalGround) (Asks ∘ see.evalGround) 2
      (.lost act (both act ask)) ∧
    Valid (keep.kind ∘ see.evalGround) (Asks ∘ see.evalGround) 1 (.recover true) := by
  have v := change_valid (joint_closed basis_closed keep.kind Asks)
  exact ⟨v 2, v 1⟩

theorem cannot_recover :
    ¬ ∃ decode : Fin 3 → Bool, ∀ t : Plan, keep.kind (see.evalGround t) = 2 →
        decode 2 = Asks (see.evalGround t) :=
  lost_refutes asks_revision.1

/-- An installation which has asked first can hand the job to its
successor. Otherwise the two run concurrently. -/
def handoffBody : Body sig (Bool × Bool) Empty 2 :=
  .test Asks 0 (.app .next ![.part 0, .part 1]) (.app .both ![.part 0, .part 1])

def handoff (x y : Plan) : Plan :=
  handoffBody.run see ![x, y] Empty.elim

theorem handoff_eval (x y : Plan) :
    see.evalGround (handoff x y) =
      handoffBody.see see ![see.evalGround x, see.evalGround y] Empty.elim := by
  unfold handoff
  rw [Body.see_run]
  have args : (fun i : Fin 2 => see.evalGround (![x, y] i)) =
      ![see.evalGround x, see.evalGround y] := by funext i; fin_cases i <;> rfl
  rw [args]
  exact congrArg (handoffBody.see see ![see.evalGround x, see.evalGround y])
    (funext fun p : Empty => p.elim)

theorem diagonal_safe (x : Plan) (ok : Consented (see.evalGround x)) :
    Consented (see.evalGround (handoff x x)) := by
  rw [handoff_eval]
  have all : ∀ q : Bool × Bool, Consented q →
      Consented (handoffBody.see see ![q, q] Empty.elim) := by decide +kernel
  exact all _ ok

/-- Each projection of the diagonal contains every plan. Replacing the
joint relation by the product of those two projections changes the answer. -/
theorem marginal_control :
    let shared : Set (Plan × Plan) := Set.range fun x => (x,x)
    let independent : Set (Plan × Plan) := Set.univ
    Prod.fst '' shared = Prod.fst '' independent ∧
    Prod.snd '' shared = Prod.snd '' independent ∧
    (∀ pair ∈ shared, Consented (see.evalGround pair.1) →
        Consented (see.evalGround (handoff pair.1 pair.2))) ∧
    ¬ (∀ pair ∈ independent, Consented (see.evalGround pair.1) →
        Consented (see.evalGround (handoff pair.1 pair.2))) := by
  dsimp only
  refine ⟨Set.Subset.antisymm (Set.image_mono (Set.subset_univ _)) ?_,
          Set.Subset.antisymm (Set.image_mono (Set.subset_univ _)) ?_, ?_, ?_⟩
  · exact fun x _ => ⟨(x,x), ⟨x,rfl⟩, rfl⟩
  · exact fun x _ => ⟨(x,x), ⟨x,rfl⟩, rfl⟩
  · rintro _ ⟨x,rfl⟩
    exact diagonal_safe x
  · intro h
    exact (by decide : ¬ Consented (see.evalGround (handoff done act))) (h (done, act) trivial rfl)

#print axioms marginal_control
end Plans

#print axioms Revision.change_valid
#print axioms Plans.asks_revision
#print axioms Plans.cannot_recover
end Mettapedia.Logic.SaturatedModels.ObservedTypes
