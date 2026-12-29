module

public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaLiveOnTheStep

/-!
# Widths of callable rules in a profile

For one symbol, ordinary and directional rules occupy separate occurrence
lists. The admission policy selects the lists that define a callable.
Only the existence of smaller, equal and larger widths is observed here.
Answers and their multiplicities still come from the original occurrences.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.AdmittedRuleArities

open PeTTaLiveOnTheStep.ReachedControlAuthority

structure Widths where
  smaller : Bool
  exact : Bool
  larger : Bool
  deriving DecidableEq

def merge (x y : Widths) : Widths :=
  ⟨x.smaller || y.smaller, x.exact || y.exact, x.larger || y.larger⟩

def scan (n : Nat) : List Nat → Widths
  | [] => ⟨false,false,false⟩
  | x :: xs => merge ⟨decide (x < n), x == n, decide (n < x)⟩ (scan n xs)

theorem answers (n : Nat) (xs : List Nat) :
    ((scan n xs).smaller = true ↔ ∃ x ∈ xs, x < n) ∧
    ((scan n xs).exact = true ↔ n ∈ xs) ∧
    ((scan n xs).larger = true ↔ ∃ x ∈ xs, n < x) := by
  induction xs with
  | nil => simp [scan]
  | cons x xs ih =>
    simp [scan,merge,ih.1,ih.2.1,ih.2.2,eq_comm (a := x) (b := n)]

theorem combine (n : Nat) (xs ys : List Nat) :
    scan n (xs ++ ys) = merge (scan n xs) (scan n ys) := by
  induction xs with
  | nil => simp [scan,merge]
  | cons x xs ih => simp [scan,ih,merge,Bool.or_assoc]

def installed (t : Theory) (p : Profile) (n : Nat) : Widths :=
  if p.seeDirectional then merge (scan n t.ordinary) (scan n t.directional)
  else scan n t.ordinary

theorem installed_exact (t : Theory) (p : Profile) (n : Nat) :
    (installed t p n).exact = true ↔
      n ∈ t.ordinary ∨ p.seeDirectional = true ∧ n ∈ t.directional := by
  cases h : p.seeDirectional <;> simp [installed,merge,h,(answers n _).2.1]

/-- Alias normalization is a separate reason to consult authored rules. -/
def dispatch (t : Theory) (p : Profile) (n : Nat) : Mode :=
  if (installed t p n).exact || (p.seeAliases && t.aliasRead) then
    if p.authoredOwns then .authored else if p.appendAllowed then .appendAuthored else .intrinsic
  else .intrinsic

theorem same_mode (t : Theory) (p : Profile) (n : Nat) :
    dispatch t p n = referenceMode t p n := by
  have eq : (installed t p n).exact =
      (t.ordinary.contains n || (p.seeDirectional && t.directional.contains n)) := by
    apply Bool.eq_iff_iff.mpr
    simp [installed_exact]
  unfold dispatch referenceMode
  rw [eq]
  cases t.ordinary.contains n || (p.seeDirectional && t.directional.contains n) ||
      (p.seeAliases && t.aliasRead) <;> simp

theorem profile_matters :
    let t : Theory := ⟨[],[2],false,false⟩
    let p : Profile := ⟨false,false,false,true⟩
    dispatch t p 2 = .intrinsic ∧ dispatch t {p with seeDirectional := true} 2 = .authored := by
  decide

theorem same_head_other_width :
    let t : Theory := ⟨[1],[3],false,false⟩
    installed t ⟨true,false,false,true⟩ 2 = ⟨true,false,true⟩ := by decide

theorem duplicates_survive_one_removal :
    let t : Theory := ⟨[],[2,2],false,false⟩
    let p : Profile := ⟨true,false,false,true⟩
    (installed {t with directional := t.directional.tail} p 2).exact = true ∧
    (installed {t with directional := t.directional.tail.tail} p 2).exact = false := by decide

end Mettapedia.Languages.MeTTa.SpaceTheory.AdmittedRuleArities
