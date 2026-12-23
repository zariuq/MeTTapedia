module

public import Mettapedia.Languages.Lean.Spec.ResReuse
public import Mettapedia.Languages.Lean.Spec.Versions.ProductEvidence

/-!
# Changing the width of application evidence

A single exposed product prefix can be checked in smaller nodes, each
with a bound on the number of arguments. A reader may run out of nodes
before reaching a bad premise. An observer of failure and exhaustion
can therefore require more than an observer of successful types.

The allowance here counts nodes of this prefix. It charges neither
premise search nor any other operation of a checker.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.HeadMachine.Products.Admission

open Check Expr Demand
open Mettapedia.GSLT.Dynamics.ObservationQualified.Applicability (available)
open Mettapedia.GSLT.Dynamics.ObservationQualified.Applicability.Reuse (observe observeAs)

variable {T S R : Expr} {xs ys : Inputs}

/-- Substitution can expose another product after the visible ones. -/
theorem width_inst (B a : Expr) (k : Nat) : width B ≤ width (B.inst a k) := by
  induction B generalizing k with
  | forallE A B _ ih => rw [width,inst,width]; exact Nat.add_le_add_left (ih _) _
  | _ => exact Nat.zero_le _

theorem residual (checked : Applies T xs S) : width T ≤ xs.length + width S := by
  induction checked with
  | nil => simp
  | @step A B a rest S _ ih =>
    have := width_inst B a 0
    rw [width,List.length_cons]
    omega

private theorem replays : replay T #[] xs = some S ↔ xs.length ≤ width T ∧ Applies T xs S := by
  simp only [replay_iff,instantiate_eq,List.reverse_nil,substAll_nil,liftN_zero]

/-- The suffix is checked against the actual type delivered by the
prefix, including all dependencies on earlier arguments. -/
theorem split_replay (fits : (xs ++ ys).length ≤ width T) :
    replay T #[] (xs ++ ys) = (replay T #[] xs).bind fun S => replay S #[] ys := by
  rw [List.length_append] at fits
  apply Option.ext
  intro R
  rw [Option.bind_eq_some_iff,replays,split_inputs,List.length_append]
  constructor
  · rintro ⟨_,S,first,last⟩
    have := residual first
    exact ⟨S,replays.mpr ⟨by omega,first⟩,replays.mpr ⟨by omega,last⟩⟩
  · rintro ⟨S,first,last⟩
    exact ⟨fits,S,(replays.mp first).2,(replays.mp last).2⟩

/-- Each node consumes the next arguments up to its width. With no
space left a nonempty suffix cannot be classified. -/
def read (limit : Nat) : Nat → Expr → Inputs → Res Expr
  | 0,T,xs => if xs.isEmpty then .ok T else .out
  | n+1,T,xs =>
    if xs.isEmpty then .ok T else
      match replay T #[] (xs.take limit) with
      | none => .no
      | some S => read limit n S (xs.drop limit)

def cut (size : Nat) (T : Expr) (xs : Inputs) : Res Expr :=
  match replay T #[] (xs.take size) with
  | none => .no
  | some S => if xs.length ≤ size then .ok S else .out

private theorem empty (T : Expr) : replay T #[] [] = some T :=
  replays.mpr ⟨Nat.zero_le _,.nil⟩

theorem read_eq (limit n : Nat) (fits : xs.length ≤ width T) :
    read limit n T xs = cut (limit * n) T xs := by
  induction n generalizing T xs with
  | zero =>
    cases xs <;> simp [read,cut,empty]
  | succ n ih =>
    rw [read,Nat.mul_succ,Nat.add_comm,cut]
    split
    · rename_i done
      obtain rfl := List.isEmpty_iff.mp done
      simp [empty]
    · have bounded : (xs.take limit ++ (xs.drop limit).take (limit * n)).length ≤ width T := by
        rw [← List.take_add]
        exact (List.length_take_le' ..).trans fits
      rw [List.take_add,split_replay bounded]
      cases first : replay T #[] (xs.take limit) with
      | none => rfl
      | some S =>
        have left := residual (replays.mp first).2
        have rest : (xs.drop limit).length ≤ width S := by
          rw [List.length_drop]
          have := List.length_take_le limit xs
          omega
        simp only [ih rest,cut,List.length_drop,Option.bind_some]
        have enough : xs.length - limit ≤ limit * n ↔ xs.length ≤ limit + limit * n := by omega
        simp only [enough]

def Settled (size : Nat) (T : Expr) (xs : Inputs) : Prop :=
  xs.length ≤ size ∨ replay T #[] (xs.take size) = none

instance (size : Nat) (T : Expr) (xs : Inputs) : Decidable (Settled size T xs) := by
  unfold Settled
  exact inferInstance

private theorem failed_prefix {size : Nat} (fits : xs.length ≤ width T)
    (failed : replay T #[] (xs.take size) = none) : replay T #[] xs = none := by
  have bounded : (xs.take size ++ xs.drop size).length ≤ width T := by simpa
  have both := split_replay bounded
  rw [failed,List.take_append_drop] at both
  exact both

/-- An early bad argument settles the result without requiring room
for the rest of the prefix. -/
theorem outcome (limit n : Nat) (fits : xs.length ≤ width T) :
    read limit n T xs =
      if Settled (limit * n) T xs then Res.ofOption (replay T #[] xs) else .out := by
  rw [read_eq limit n fits]
  unfold cut
  by_cases all : xs.length ≤ limit * n
  · rw [ite_eq_left (show Settled (limit * n) T xs from Or.inl all),List.take_of_length_le all]
    cases replay T #[] xs <;> simp [Res.ofOption,all]
  · cases e : replay T #[] (xs.take (limit * n)) with
    | none => rw [ite_eq_left (show Settled (limit * n) T xs from Or.inr e),failed_prefix fits e]; rfl
    | some S => simp [Settled,all,e]

theorem exact_at (a b n : Nat) (fits : xs.length ≤ width T) :
    read a n T xs = read b n T xs ↔
      (Settled (a * n) T xs ↔ Settled (b * n) T xs) := by
  rw [outcome a n fits,outcome b n fits]
  have final : Res.ofOption (replay T #[] xs) ≠ .out := by
    cases replay T #[] xs <;> simp [Res.ofOption]
  by_cases left : Settled (a * n) T xs <;> by_cases right : Settled (b * n) T xs <;>
    simp [left,right,final,Ne.symm final]

theorem accepts (limit n : Nat) (fits : xs.length ≤ width T) :
    read limit n T xs = .ok R ↔ xs.length ≤ limit * n ∧ Applies T xs R := by
  rw [read_eq limit n fits]
  unfold cut
  by_cases all : xs.length ≤ limit * n
  · rw [List.take_of_length_le all]
    have eq : Applies T xs R ↔ replay T #[] xs = some R := by simp [replays,fits]
    rw [eq]
    cases replay T #[] xs <;> simp [all]
  · cases replay T #[] (xs.take (limit * n)) <;> simp [all]

/-- A checked issuance already supplies the visibility condition. It
can be replayed as narrower nodes exactly when they have room for all
its arguments. A shortfall is exhaustion, never a new type error. -/
theorem reblock {old : Nat} {f x : Expr} (issued : issue old f T xs x R)
    (limit n : Nat) :
    read limit n T xs = if xs.length ≤ limit * n then .ok R else .out := by
  obtain ⟨_,_,_,fits,legal⟩ := issue_iff.mp issued
  have final := replays.mpr ⟨fits,legal⟩
  have fresh : replay T #[] (xs.take (limit * n)) ≠ none := by
    intro failed
    rw [failed_prefix fits failed] at final
    contradiction
  rw [outcome limit n fits,final]
  simp [Settled,fresh,Res.ofOption]

theorem value_at (a b n : Nat) (fits : xs.length ≤ width T) :
    (read a n T xs).toOption = (read b n T xs).toOption ↔
      (∀ R, Applies T xs R → (xs.length ≤ a * n ↔ xs.length ≤ b * n)) := by
  have yes (r : Res Expr) (S : Expr) : r.toOption = some S ↔ r = .ok S := by
    cases r <;> simp [Res.toOption]
  constructor
  · intro same S ok
    have eq := congrArg (· = some S) same
    simpa [yes,accepts a n fits,accepts b n fits,ok] using eq
  · intro h
    apply Option.ext
    intro S
    rw [yes,yes,accepts a n fits,accepts b n fits]
    exact ⟨fun p => ⟨(h S p.2).mp p.1,p.2⟩,fun p => ⟨(h S p.2).mpr p.1,p.2⟩⟩

/-- A plan changes the node format while receiving the same typed
arguments. Additional products exposed by instantiation start a new
request. -/
structure Prefix where
  type : Expr
  inputs : Inputs
  visible : inputs.length ≤ width type

def execute (limit : Nat) (x : Prefix) (n : Nat) := read limit n x.type x.inputs

theorem plans (possible : Set Prefix) (asked : Set Nat) (a b : Nat) :
    a ∈ available execute (execute b) (observe (fun _ : Nat => Res Expr) asked) possible ↔
      ∀ x ∈ possible, ∀ n ∈ asked,
        Settled (a * n) x.type x.inputs ↔ Settled (b * n) x.type x.inputs := by
  constructor
  · exact fun valid x hx n hn => (exact_at a b n x.visible).mp (valid hx ⟨n,hn⟩)
  · exact fun eq x hx n => (exact_at a b n.val x.visible).mpr (eq x hx n.val n.property)

theorem value_plans (possible : Set Prefix) (asked : Set Nat) (a b : Nat) :
    a ∈ available execute (execute b)
      (observeAs (Reply := fun _ : Nat => Res Expr) (View := fun _ => Option Expr)
        (fun _ => Res.toOption) asked) possible ↔
      ∀ x ∈ possible, ∀ n ∈ asked, ∀ R, Applies x.type x.inputs R →
        (x.inputs.length ≤ a * n ↔ x.inputs.length ≤ b * n) := by
  constructor
  · exact fun valid x hx n hn => (value_at a b n x.visible).mp (valid hx ⟨n,hn⟩)
  · exact fun eq x hx n => (value_at a b n.val x.visible).mpr (eq x hx n.val n.property)

/-- A mismatch stays a mismatch at any longer prefix. -/
theorem Settled.more {i j : Nat} (done : Settled i T xs) (le : i ≤ j)
    (fits : xs.length ≤ width T) : Settled j T xs := by
  rcases done with complete | failed
  · exact Or.inl (complete.trans le)
  · apply Or.inr
    apply failed_prefix (size := i) ((List.length_take_le' j xs).trans fits)
    simpa only [List.take_take,Nat.min_eq_left le] using failed

open Res.Budget (searches exactGuard valueGuard exact_iff value_iff)

theorem by_capacity (x : Prefix) : (fun k => cut k x.type x.inputs) ∈ searches Expr := by
  have eq (k : Nat) : cut k x.type x.inputs =
      if Settled k x.type x.inputs then Res.ofOption (replay x.type #[] x.inputs) else .out := by
    simpa only [read_eq k 1 x.visible,Nat.mul_one] using outcome k 1 x.visible
  intro i j le
  dsimp only
  rw [eq,eq]
  by_cases done : Settled i x.type x.inputs
  · exact Or.inr (by rw [ite_eq_left done,ite_eq_left (done.more le x.visible)])
  · exact Or.inl (ite_eq_right done)

/-- A saved answer can be checked against a new node width and a new
allowance without opening the prefix again. These guards use only the
two capacities and the saved outcome. -/
theorem reuse (x : Prefix) {a b i j : Nat}
    (keep : exactGuard (a*i) (b*j) (execute a x i)) :
    execute a x i = execute b x j := by
  simp only [execute,read_eq _ _ x.visible] at keep ⊢
  exact ((exact_iff ..).mpr keep (Set.mem_univ _) _ (by_capacity x) rfl).symm

theorem reuse_value (x : Prefix) {a b i j : Nat}
    (keep : valueGuard (a*i) (b*j) (execute a x i)) :
    (execute a x i).toOption = (execute b x j).toOption := by
  simp only [execute,read_eq _ _ x.visible] at keep ⊢
  exact ((value_iff ..).mpr keep (Set.mem_univ _) _ (by_capacity x) rfl).symm

namespace Controls

def prop := Expr.sort .zero
def type0 := Expr.sort (.succ .zero)
def arrows := Expr.forallE type0 (.forallE type0 (.forallE type0 (.bvar 2)))
def good : Inputs := [(prop,type0),(prop,type0),(prop,type0)]
def bad : Inputs := [(prop,type0),(prop,type0),(prop,prop)]

theorem completed :
    read 3 1 arrows good = .ok prop ∧ read 1 3 arrows good = .ok prop ∧
    read 2 1 arrows good = .out := by
  exact ⟨rfl,rfl,rfl⟩

theorem late_mismatch :
    read 3 1 arrows bad = .no ∧ read 2 1 arrows bad = .out ∧
    (read 3 1 arrows bad).toOption = (read 2 1 arrows bad).toOption ∧
    exactGuard 3 2 (read 3 1 arrows bad) = false ∧
    valueGuard 3 2 (read 3 1 arrows bad) = true := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Controls

end Mettapedia.Languages.Lean.Spec.HeadMachine.Products.Admission

