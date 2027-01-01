module

public import Mettapedia.Machines.TIsa.EquationCompiler.Slices

/-!
# Paid snapshots of an equation

A client sees the cost of each visit. A paused frame can be resumed
repeatedly but cannot be inspected. Returning to the source language
starts the original call again. The failed turn can have very different
local arguments. We characterize when an old snapshot can stand for a
revised program under these observations.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.PaidSnapshots

open Mettapedia.Machines.TIsa.EquationCompiler

variable {X V : Type} {n : Nat}

inductive View (X V : Type) where
  | answer (value : V)
  | paused
  | restart (original : X → V)

abbrev Message (X V : Type) := Nat × View X V

def reveal (original : X → V) (r : Report X V) : Message X V :=
  (r.spent, match r.stop with
    | .answer v => .answer v
    | .pause _ => .paused
    | .returnToSource _ => .restart original)

def visits (original : X → V) (f : Equation X V) :
    (X → V) → List Nat → List (Message X V)
  | _, [] => []
  | s, k :: ks =>
      let r := calls f k s
      reveal original r :: match r.stop with
        | .pause t => visits original f t ks
        | _ => []

/-- A caller may use a different placement and different scratch
values at every visit. Charge only the turns used in that visit. -/
def launched (original : Fin n → V) (b : Body V (Fin n)) :
    (Fin n → V) → List (Slice n V) → List (Message (Fin n) V)
  | _, [] => []
  | s, k :: ks =>
      let r := k.launch b s
      reveal original r :: match r.stop with
        | .pause t => launched original b t ks
        | _ => []

theorem launch_trace (b : Body V (Fin n)) (valid : b.Valid)
    (original s : Fin n → V) (slices : List (Slice n V)) :
    launched original b s slices =
      visits original b.eval s (slices.map Slice.budget) := by
  induction slices generalizing s with
  | nil => rfl
  | cons k ks ih =>
    rw [launched,List.map_cons,visits,Slice.correct k b valid]
    cases (calls b.eval k.budget s).stop <;> simp [ih]

variable {f g : Equation X V} {s t u v : X → V} {k : Nat}

theorem split (paused : (calls f k s).stop = .pause t) (more : Nat) :
    calls f (k + more) s = (calls f more t).charge k := by
  rw [← grants,resume,paused,pause_spends_all paused]

/-- The state in the failed turn is a witness about evaluation. The
client receives the initial arguments even on a late handoff. -/
theorem late_handoff (origin : X → V)
    (back : (calls f k s).stop = .returnToSource t) :
    reveal origin (calls f k s) = ((calls f k s).spent, .restart origin) ∧
    ∃ j, j+1 = (calls f k s).spent ∧ (calls f j s).stop = .pause t ∧ f t = .elsewhere := by
  obtain ⟨pos,again,last⟩ := recover back
  exact ⟨by simp [reveal,back],_,Nat.sub_add_cancel pos,by rw [again],last⟩

/-- Single-visit agreement includes the possibility of stopping early. -/
def Same (origin : X → V) (f : Equation X V) (s : X → V)
    (g : Equation X V) (t : X → V) : Prop :=
  ∀ a, reveal origin (calls f a s) = reveal origin (calls g a t)

theorem charge_iff (origin : X → V) (a : Nat) (r q : Report X V) :
    reveal origin (r.charge a) = reveal origin (q.charge a) ↔
      reveal origin r = reveal origin q := by
  simp [reveal,Report.charge]

theorem pause_iff (origin : X → V) (r : Report X V) :
    (reveal origin r).2 = .paused ↔ ∃ x, r.stop = .pause x := by
  rcases r with ⟨spent,answer|args|args⟩ <;> simp [reveal]

theorem after_pause {origin : X → V} (same : Same origin f s g t)
    (left : (calls f k s).stop = .pause u) :
    ∃ v, (calls g k t).stop = .pause v ∧ Same origin f u g v := by
  obtain ⟨v,right⟩ := (pause_iff origin (calls g k t)).mp (by
    rw [← same k]
    exact (pause_iff origin _).mpr ⟨_,left⟩)
  refine ⟨v,right,fun a => (charge_iff origin k _ _).mp ?_⟩
  rw [← split left,← split right]
  exact same _

/-- Agreement on every single allowance is sufficient for any number
of visits, including a zero allowance and any choice of resume points. -/
theorem traces_iff (origin : X → V) :
    (∀ qs, visits origin f s qs = visits origin g t qs) ↔ Same origin f s g t := by
  constructor
  · intro all a
    have eq := all [a]
    rw [visits,visits] at eq
    exact (List.cons.inj eq).1
  · intro agree qs
    induction qs generalizing s t with
    | nil => rfl
    | cons a rest ih =>
      rw [visits,visits]
      refine congrArg₂ List.cons (agree a) ?_
      by_cases paused : ∃ x, (calls f a s).stop = .pause x
      · obtain ⟨x,h⟩ := paused
        obtain ⟨y,h',next⟩ := after_pause agree h
        rw [h,h']
        exact ih next
      · have other : ¬∃ y, (calls g a t).stop = .pause y := by
          rw [← pause_iff origin, ← agree a, pause_iff]
          exact paused
        cases hl : (calls f a s).stop <;> cases hr : (calls g a t).stop <;>
          first | rfl | exact False.elim (paused ⟨_,hl⟩) | exact False.elim (other ⟨_,hr⟩)

/-- Each branch can use its own grants. No credit from the first
continuation is credited to the other. -/
theorem fork (b : Body V (Fin n)) (valid : b.Valid) (start saved : Fin n → V)
    (initial : List (Slice n V))
    (paused : (initial.foldl (more b) ⟨0,.pause start⟩).stop = .pause saved)
    (left right : List (Slice n V)) :
    let a := (initial.map Slice.budget).sum
    let standalone := fun (qs : List (Slice n V)) =>
      (qs.foldl (more b) ⟨0,.pause saved⟩).charge a
    (standalone left, standalone right) =
      (calls b.eval (a + (left.map Slice.budget).sum) start,
       calls b.eval (a + (right.map Slice.budget).sum) start) := by
  rw [runs b valid] at paused
  dsimp only
  rw [runs b valid,runs b valid,split paused,split paused]

/-- With the old image fixed, a family of revised equations is safe
at the cut when it has a possible member, and every member gives the
same visible answer at every total allowance extending this cut. -/
def Reusable (law : Set (Equation X V)) (f : Equation X V) (s : X → V) (a : Nat) :=
  law.Nonempty ∧ ∀ g ∈ law, ∀ extra,
    reveal s (calls f (a + extra) s) = reveal s (calls g (a + extra) s)

theorem reuse_iff (law : Set (Equation X V)) (paused : (calls f k s).stop = .pause t) :
    Reusable law f s k ↔ law.Nonempty ∧
      ∀ g ∈ law, ∃ u, (calls g k s).stop = .pause u ∧
        ∀ qs, visits s f t qs = visits s g u qs := by
  constructor
  · rintro ⟨possible,all⟩
    refine ⟨possible, fun g hg => ?_⟩
    have h := all g hg 0
    rw [Nat.add_zero] at h
    obtain ⟨u,other⟩ := (pause_iff s (calls g k s)).mp (by
      rw [← h]
      exact (pause_iff s _).mpr ⟨_,paused⟩)
    refine ⟨u,other,(traces_iff s).mpr (fun a => ?_)⟩
    have eq := all g hg a
    rw [split paused,split other,charge_iff] at eq
    exact eq
  · rintro ⟨possible,unchanged⟩
    refine ⟨possible,fun g hg a => ?_⟩
    obtain ⟨u,other,runs⟩ := unchanged g hg
    rw [split paused,split other,charge_iff]
    exact (traces_iff s).mp runs a

/-- During model finding, restricting a safe family is safe precisely
when a member remains. -/
theorem restrict {old new : Set (Equation X V)} (ok : Reusable old f s k)
    (refines : new ⊆ old) : Reusable new f s k ↔ new.Nonempty :=
  ⟨fun h => h.1, fun h => ⟨h,fun j hj => ok.2 j (refines hj)⟩⟩

namespace Examples

abbrev Args := Fin 1 → Nat
def cell (n : Nat) : Args := fun _ => n

/-- Save an implementation-specific nonzero token in the single slot.
The next turn reports a fixed result. -/
def two (token value : Nat) : Equation (Fin 1) Nat :=
  fun a => if a 0 = 0 then .again (cell token) else .answer value

theorem private_token (n : Nat) (positive : n ≠ 0) (v k : Nat) :
    reveal (cell 0) (calls (two n v) k (cell 0)) =
      match k with
      | 0 => (0,.paused)
      | 1 => (1,.paused)
      | _+2 => (2,.answer v) := by
  match k with
  | 0 | 1 => simp [reveal,calls,two,cell,Report.charge]
  | k+2 =>
    rw [calls]
    simp only [two,cell,ite_true]
    rw [calls]
    simp [reveal,Report.charge,two,cell,positive]

/-- Equality of private frames is stronger than the observation.
These two images remain interchangeable across every sequence of grants. -/
theorem different_frames :
    (calls (two 1 7) 1 (cell 0)).stop ≠ (calls (two 2 7) 1 (cell 0)).stop ∧
    ∀ ks, visits (cell 0) (two 1 7) (cell 0) ks =
      visits (cell 0) (two 2 7) (cell 0) ks := by
  constructor
  · intro eq
    have same : cell 1 = cell 2 := Stop.pause.inj eq
    exact (by decide : (1 : Nat) ≠ 2) (congrFun same 0)
  · apply (traces_iff _).mpr
    intro k
    rw [private_token _ (by decide),private_token _ (by decide)]

/-- Holding the entire paused state fixed still does not license a
change in the meaning of the next turn. -/
theorem changed_helper :
    calls (two 1 7) 1 (cell 0) = calls (two 1 8) 1 (cell 0) ∧
    ¬ Reusable {two 1 7, two 1 8} (two 1 7) (cell 0) 1 := by
  refine ⟨by simp [calls,two,cell,Report.charge],fun valid => ?_⟩
  have wrong := valid.2 (two 1 8) (Or.inr rfl) 1
  simp [calls,two,cell,Report.charge,reveal] at wrong

end Examples

end Mettapedia.Languages.MeTTa.Relay.PaidSnapshots
