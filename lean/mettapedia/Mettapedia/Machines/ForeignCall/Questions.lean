module

public import Mettapedia.Machines.ForeignCall.Restart

/-!
# Reads that must still hold when an evaluator restarts

A closed foreign operation can inspect a cell and compute its next
question from the value seen. Overwriting a cell discharges dependence
on its *earlier* content for subsequent reads. Reports and writes are
visible effects. Read values influence the branches followed, so the
read set of the selected branch is retained even on a silent return.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ForeignCall.Questions

variable {K D E A B : Type} [DecidableEq K]

abbrev Store (K D : Type) := K → D

inductive Effect (K D E : Type) where
  | write (k : K) (value : D)
  | report (event : E)
  deriving DecidableEq

def update : Effect K D E → Store K D → Store K D
  | .report _, w => w
  | .write k v, w => Function.update w k v

def applyAll (w : Store K D) (xs : List (Effect K D E)) :=
  OwnedPullDriver.interpret update xs w

inductive Script (K D E A : Type) where
  | done (answer : A)
  | observe (k : K) (next : D → Script K D E A)
  | action (effect : Effect K D E) (next : Script K D E A)

namespace Script

/-- The state used by each continuation includes all earlier writes. -/
def play (w : Store K D) : Script K D E A → List (Effect K D E) × A
  | .done a => ([],a)
  | .observe k next => play w (next (w k))
  | .action e next =>
    let result := play (update e w) next
    (e :: result.1,result.2)

def reads (w : Store K D) : Script K D E A → Finset K
  | .done _ => ∅
  | .observe k next => insert k (reads w (next (w k)))
  | .action (.report _) next => reads w next
  | .action (.write k v) next => (reads (Function.update w k v) next).erase k

def Agree (w u : Store K D) (s : Finset K) : Prop := ∀ k ∈ s, w k = u k

theorem depends (p : Script K D E A) (w u : Store K D)
    (same : Agree w u (p.reads w)) : p.play w = p.play u ∧ p.reads w = p.reads u := by
  induction p generalizing w u with
  | done => exact ⟨rfl,rfl⟩
  | observe k next ih =>
    rw [reads] at same
    have first := same k (Finset.mem_insert_self ..)
    have more := ih (w k) w u (fun i hi => same i (Finset.mem_insert_of_mem hi))
    simp only [play,reads,← first,more.1,more.2,and_self]
  | action e next ih =>
    cases e with
    | report x =>
      obtain ⟨ans,keys⟩ := ih w u same
      simp only [play,reads,update,ans,keys,and_self]
    | write k x =>
      have localEq : Agree (Function.update w k x) (Function.update u k x)
          (reads (Function.update w k x) next) := by
        intro i read
        by_cases hit : i = k
        · subst i
          simp
        · rw [Function.update_of_ne hit, Function.update_of_ne hit]
          rw [reads] at same
          exact same i (Finset.mem_erase.mpr ⟨hit,read⟩)
      obtain ⟨ans,keys⟩ := ih _ _ localEq
      simp only [play,reads,update,ans,keys,and_self]

/-- Sequence records the two returned values in named positions and
keeps the trace in actual execution order. -/
def sequence (p : Script K D E A) (q : Script K D E B) (w : Store K D) :=
  let a := p.play w
  let b := q.play (applyAll w a.1)
  (a.2,b.2,a.1 ++ b.1,applyAll w (a.1 ++ b.1))

def touches (xs : List (Effect K D E)) : Finset K :=
  (xs.filterMap fun e => match e with | .write k _ => some k | .report _ => none).toFinset

theorem outside (xs : List (Effect K D E)) (w : Store K D) {k : K}
    (away : k ∉ touches xs) : applyAll w xs k = w k := by
  induction xs generalizing w with
  | nil => rfl
  | cons e xs ih =>
    cases e with
    | report => exact ih w away
    | write key value =>
      simp [touches] at away
      exact (ih (Function.update w key value) (by simpa [touches] using away.2)).trans (Function.update_of_ne away.1 ..)

/-- Swapping a silent computation past an effect is invisible when
none of the cells it queried was overwritten. No condition on
unvisited branches is needed. -/
theorem move_pure (p : Script K D E A) (q : Script K D E B) (w : Store K D)
    (pureAt : (p.play w).1 = [])
    (safe : Disjoint (p.reads w) (touches (q.play w).1)) :
    sequence p q w =
      let (b,a,xs,u) := sequence q p w
      (a,b,xs,u) := by
  have stable := (depends p w (applyAll w (q.play w).1)
    (fun k seen => (outside _ w (Finset.disjoint_left.mp safe seen)).symm)).1
  have nil : applyAll (E := E) w [] = w := rfl
  simp [sequence,pureAt,nil,← stable]

end Script

variable {V Q : Type}

abbrev Library (K D E V Q : Type) := Q → Script K D E (Reply V Q (Effect K D E))

def host (library : Library K D E V Q) : Host V Q (Store K D) (Effect K D E) :=
  fun q w =>
    let result := (library q).play w
    ⟨applyAll w result.1, result.1, result.2⟩

namespace Controls

def increment : Script ℕ ℕ Bool ℕ :=
  .observe 0 fun n => .action (.write 0 (n+1)) (.done n)

def sample : Script ℕ ℕ Bool ℕ := .observe 0 .done

theorem dependent :
    (sample.sequence increment (fun _ => 0)).1 = 0 ∧
    (increment.sequence sample (fun _ => 0)).2.1 = 1 := by decide

theorem covered :
    let p : Script ℕ ℕ Bool ℕ := .action (.write 0 7) sample
    p.reads (fun _ => 1) = ∅ ∧ (p.play (fun _ => 6)).2 = 7 := by decide

theorem two_reports :
    let p : Script ℕ ℕ Bool ℕ := .action (.report false) (.done 0)
    let q : Script ℕ ℕ Bool ℕ := .action (.report true) (.done 0)
    (p.sequence q (fun _ => 0)).2.2.1 ≠ (q.sequence p (fun _ => 0)).2.2.1 := by decide

end Controls
end Mettapedia.Machines.ForeignCall.Questions
