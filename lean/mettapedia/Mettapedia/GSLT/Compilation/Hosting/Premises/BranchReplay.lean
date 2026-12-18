module

public import Mettapedia.GSLT.Compilation.Hosting.Premises.OrderedProposals
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.SearchPolicy

/-!
# Checked calls for addressed alternatives

Each alternative is a particular occurrence in a search space.
An answer returns immediately. A transition calls its child and
returns the child's result. The reader looks up each occurrence
again, with the caller still on the stack. The certificate writer
retains the entire address, including repeated positions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Premises.BranchReplay

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search (Space Policy)
open CallReturn ReturnReplay

variable {Q V : Type} (S : Space Q V)

def command : V ⊕ Q → Body Q V Empty
  | .inl v => .yield v
  | .inr q => .invoke q .yield

def program : Program Q V Empty Nat where
  entry q i b := ∃ child, (S.unfold q)[i]? = some child ∧ command child = b
  holds := Empty.elim

def record (v : V) (q : Q) : List Nat → List (Move Q V Nat)
  | [] => []
  | i :: tail =>
    match (S.unfold q)[i]? with
    | none => []
    | some (.inl _) => if tail.isEmpty then [.enter i,.yield v] else []
    | some (.inr child) =>
      .enter i :: .push child :: (record v child tail ++ [.pop v,.yield v])

variable [DecidableEq Q]

def reader : Reader (program S) Nat where
  clause q i := (S.unfold q)[i]?.map fun child => (i,command child)
  entered := by
    intro q ticket i b h
    obtain ⟨child,found,same⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    exact ⟨child,found,rfl⟩
  test := Empty.elim
  checked := by intro test; cases test
  sameRequest q r := decide (q = r)
  transport := by
    intro q r v same proof
    exact (of_decide_eq_true same).symm ▸ proof

variable [DecidableEq V] {q : Q} {v : V} {w : List Nat}

theorem submitted (h : S.item (.inr q) w = some (.inl v)) :
    let ms := record S v q w
    ms.filterMap Move.entry? = w ∧
    ∀ stack, replay (reader S) #[] (fun _ _ => 1) ms ⟨.call q,stack⟩ =
      some (⟨.returned v,stack⟩,ms.length) := by
  induction w generalizing q with
  | nil => simp at h
  | cons i tail ih =>
    rw [Space.item_inr_cons] at h
    obtain ⟨child,found,here⟩ := Option.bind_eq_some_iff.mp h
    cases child with
    | inl a =>
      cases tail with
      | cons => simp at here
      | nil =>
        obtain rfl : a = v := by simpa using here
        simp [record,found,Move.entry?,replay,step,reader,command]
    | inr child =>
      obtain ⟨entries,run⟩ := ih here
      simp only [record,found]
      constructor
      · simp [List.filterMap_cons,Move.entry?,entries]
      · intro stack
        simp only [replay,replay_append]
        unfold reader command at run
        simp [step,reader,found,run,Nat.add_comm,command]

omit [DecidableEq Q] [DecidableEq V] in
theorem empty : Results.Valid (program S) #[] := by
  intro i q v h
  simp at h

/-- The issued calls have exactly the answers at finite addresses.
Different addresses may carry the same value. -/
theorem answers_iff (q : Q) (v : V) :
    (program S).leastModel q v ↔ ∃ path, S.item (.inr q) path = some (.inl v) := by
  constructor
  · let answers := fun (x : Q) (y : V) => ∃ path, S.item (.inr x) path = some (.inl y)
    suffices (program S).leastModel ≤ answers from this q v
    apply Program.leastModel_le
    rintro x y ⟨i,_,⟨child,found,rfl⟩,holds⟩
    cases child with
    | inl result =>
      change result = y at holds
      exact ⟨[i],by simp [Space.item_inr_cons,found,holds]⟩
    | inr sub =>
      change ∃ z, answers sub z ∧ z = y at holds
      obtain ⟨z,⟨path,yes⟩,rfl⟩ := holds
      exact ⟨i :: path,by simp [Space.item_inr_cons,found,yes]⟩
  · rintro ⟨path,yes⟩
    obtain ⟨_,ran⟩ := submitted S yes
    obtain ⟨log,walk⟩ := replay_sound (reader S) (empty S) _ (ran [])
    exact ((program S).leastModel_iff_derivable q v).mpr ⟨log,(walk_iff _).mp walk⟩

/-- Prune the available positions at every call, keeping their
original numbers in the selected initial segment. -/
def initial (width : Nat) : Space Q V where
  unfold q := (S.unfold q).take width

omit [DecidableEq V] in
theorem initial_restricts (width : Nat) :
    Restriction (reader S) (reader (initial S width)) (fun i => decide (i < width)) := by
  refine ⟨?_,rfl,rfl⟩
  intro x i
  simp only [reader,initial,List.getElem?_take,decide_eq_true_eq]
  split <;> rfl

/-- A pruned answer has an unrestricted replay at the same address
and unit charge for every instruction. -/
theorem initial_answer (width : Nat) (h : (program (initial S width)).leastModel q v) :
    ∃ ms, (ms.filterMap Move.entry?).all (fun i => decide (i < width)) ∧
      publish (Reason := Empty) (reader S) #[] (fun _ _ => 1) q (fun _ => true) (.ok ms) =
        .checked v ms ms.length := by
  obtain ⟨path,found⟩ := (answers_iff _ _ _).mp h
  let ms := record (initial S width) v q path
  have result := ((initial_restricts S width).checked_iff #[] (fun _ _ => 1)
    q (fun _ => true) (offer := .ok ms) (Reason := Empty)).mp
      ((checked_iff ..).mpr ⟨rfl,rfl,(submitted _ found).2 []⟩)
  exact ⟨ms,result.2,result.1⟩

theorem initial_le (width : Nat) :
    (program (initial S width)).leastModel ≤ (program S).leastModel := by
  intro x y h
  obtain ⟨_,_,accepted⟩ := initial_answer S width h
  exact published_answer _ _ _ _ _ (empty S) accepted

#print axioms submitted
#print axioms answers_iff
#print axioms initial_answer
#print axioms initial_le

end Mettapedia.GSLT.Compilation.Hosting.Premises.BranchReplay
