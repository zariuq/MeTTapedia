module

public import Mettapedia.Machines.ReadOnlyQuerySupport
public import Mettapedia.Machines.RejectingPrefixes

/-!
# The cost of stopping at the first uncertain guard

Each inspection either passes, refutes the branch, or requests ordinary
execution. In the last case a later mismatch cannot decide the outcome.
An earlier test might bind an open field, wake a constraint or raise an
exception. A failed branch can be eliminated when reached, even if a
caller has already observed its retry.

An independent inspection may take all three values. On this interface
every adaptive reader computing the exact decision needs the whole
prefix up to and including the first unsuccessful inspection. A single
forward pass attains this bound. A binary interface of total tests has a
different lower bound. The cost here is inspection count, excluding the
work done inside a test.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.GuardInspections

open ReadOnlyQuery RejectingPrefixes
open ScopedCommit (Success Failure eval)

inductive Verdict where
  | pass
  | refuse
  | owner
  deriving DecidableEq

variable {K S W R : Type}

def decideAt (row : K → Verdict) : List K → Verdict
  | [] => .pass
  | k :: ks => if row k = .pass then decideAt row ks else row k

def footprint (row : K → Verdict) : List K → List K
  | [] => []
  | k :: ks => k :: if row k = .pass then footprint row ks else []

def inspect : List K → Program K Verdict Verdict
  | [] => .pure .pass
  | k :: ks => .read k fun answer => if answer = .pass then inspect ks else .pure answer

theorem correct (row : K → Verdict) (ks : List K) :
    (run row (inspect ks)).answer = decideAt row ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    by_cases h : row k = .pass <;> simp [run, inspect, h, ih, decideAt]

theorem reads (row : K → Verdict) (ks : List K) :
    (run row (inspect ks)).reads.map Prod.fst = footprint row ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    by_cases h : row k = .pass <;> simp [run, inspect, h, ih, footprint]

theorem read_sublist (row : K → Verdict) (ks : List K) :
    (footprint row ks).Sublist ks := by
  induction ks with
  | nil => exact .slnil
  | cons k ks ih =>
    rw [footprint]
    apply List.Sublist.cons_cons
    split
    · exact ih
    · exact List.nil_sublist _

theorem separates [DecidableEq K] (row : K → Verdict) (ks : List K) (k : K)
    (hit : k ∈ footprint row ks) :
    ∃ answer, decideAt (Function.update row k answer) ks ≠ decideAt row ks := by
  induction ks with
  | nil => simp [footprint] at hit
  | cons j js ih =>
    by_cases eq : j = k
    · subst j
      by_cases last : decideAt row (k :: js) = .refuse
      · exact ⟨.owner, by rw [last]; simp [decideAt]⟩
      · refine ⟨.refuse, ?_⟩
        rw [decideAt, Function.update_self, ite_eq_right (by decide)]
        exact Ne.symm last
    · have good : row j = .pass := by
        by_contra no
        simp [footprint, no, Ne.symm eq] at hit
      obtain ⟨other, changed⟩ := ih (by simpa [footprint, good, Ne.symm eq] using hit)
      exact ⟨other, by simpa [decideAt, Function.update_of_ne eq, good] using changed⟩

/-- Even a program which adaptively chooses future addresses cannot skip
a required observation. Repeated addresses need only be read once. -/
theorem mandatory [DecidableEq K] (ks : List K) (q : Program K Verdict Verdict)
    (right : ∀ row, (run row q).answer = decideAt row ks) (row : K → Verdict) :
    footprint row ks ⊆ (run row q).reads.map Prod.fst := by
  intro k hit
  obtain ⟨v, changed⟩ := separates row ks k hit
  exact must_read_changed (fun cells => decideAt cells ks) q right row k v changed

theorem minimum [DecidableEq K] (ks : List K) (distinct : ks.Nodup)
    (q : Program K Verdict Verdict)
    (right : ∀ row, (run row q).answer = decideAt row ks) (row : K → Verdict) :
    (run row (inspect ks)).reads.length ≤ (run row q).reads.length := by
  have required := (distinct.sublist (read_sublist row ks)).length_le_of_subset (mandatory ks q right row)
  have size := congrArg List.length (reads row ks)
  rw [List.length_map] at size required
  exact size.trans_le required

/-- The conservative reading of a guard on the fixed input. Only a
singleton with the same projection permits the next inspection. -/
def view [DecidableEq S] (s : S) (p : Probe S) : Verdict :=
  match p.inspect s with
  | some [] => .refuse
  | some [t] => if t = s then .pass else .owner
  | _ => .owner

theorem rejection [DecidableEq S] (s : S) (ps : List (Probe S))
    (no : decideAt (view s) ps = .refuse) : rejects ps s = true := by
  induction ps with
  | nil => simp [decideAt] at no
  | cons p ps ih =>
    cases seen : p.inspect s with
    | none => simp [decideAt, view, seen] at no
    | some xs =>
      cases xs with
      | nil => simp [rejects, seen]
      | cons x tail =>
        cases tail with
        | cons => simp [decideAt, view, seen] at no
        | nil =>
          by_cases eq : x = s
          · subst x
            have later := ih (by simpa [decideAt, view, seen] using no)
            simp [rejects, seen, later]
          · simp [decideAt, view, seen, eq] at no

theorem resume [DecidableEq S] (c : Clause S W) (s : S)
    (success : Success S W R) (failure saved : Failure W R) (world : W)
    (no : (run (view s) (inspect c.tests)).answer = .refuse) :
    eval c.original s success failure saved world = failure world := by
  rw [correct] at no
  exact rejected_continuation c s success failure saved world (rejection s c.tests no)

/-- A later failure cannot discharge an earlier obligation. -/
theorem cannot_skip_owner :
    let row : Bool → Verdict := fun k => if k then .owner else .refuse
    decideAt row [true,false] = .owner ∧ decideAt row [false,true] = .refuse := by
  decide

/-- An interface exposing the three decisions cannot encode the result
in a single bit, even for one key. -/
theorem one_bit_fails (encode : Verdict → Bool) (decode : Bool → Verdict) :
    ¬ ∀ v, decode (encode v) = v := by
  intro correct
  have inj := Function.LeftInverse.injective (show Function.LeftInverse decode encode from correct)
  have a : encode .pass ≠ encode .refuse := inj.ne (by decide)
  have b : encode .pass ≠ encode .owner := inj.ne (by decide)
  have c : encode .owner ≠ encode .refuse := inj.ne (by decide)
  revert a b c
  cases encode .pass <;> cases encode .refuse <;> cases encode .owner <;> decide

/-- With total tests alone an adaptive reader can skip the first
address on some inputs. The result is the ordinary ordered conjunction. -/
theorem total_tests_differ :
    ∃ q : Program Bool Bool Bool,
      (∀ s, (run s q).answer = (s true && s false)) ∧
        (run (fun _ => false) q).reads = [(false, false)] := by
  refine ⟨.read false (fun b => if b then .read true .pure else .pure false), ?_, rfl⟩
  intro s
  cases h : s false <;> simp [run, h]

end Mettapedia.Machines.GuardInspections
