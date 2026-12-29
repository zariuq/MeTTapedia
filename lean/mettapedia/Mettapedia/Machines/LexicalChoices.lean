module

public import Mettapedia.Machines.ParameterizedBodyEntry

/-!
# Reading alternatives in the caller's lexical scope

A direct visit supplies no bindings. It can publish closed values and
free names, but a reference to a lexical slot needs the ordinary reader.
The test for direct traversal must finish before the first visit if a
visitor may perform effects. The carrier of those effects is arbitrary.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.LexicalChoices

open ParameterizedBodyEntry

variable {N V W : Type} [DecidableEq N]

abbrev Item (N V : Type) := Sum N V

def read (env : N → Option V) : Item N V → Item N V
  | .inr v => .inr v
  | .inl n => match env n with
    | none => .inl n
    | some v => .inr v

def ready (env : N → Option V) : Item N V → Bool
  | .inr _ => true
  | .inl n => (env n).isNone

def visit (emit : W → Item N V → W) (env : N → Option V) (w : W)
    (xs : List (Item N V)) :=
  xs.foldl (fun s v => emit s (read env v)) w

omit [DecidableEq N] in
theorem direct_exact (emit : W → Item N V → W) (env : N → Option V)
    (xs : List (Item N V)) (w : W) (ok : xs.all (ready env)) :
    xs.foldl emit w = visit emit env w xs := by
  induction xs generalizing w with
  | nil => rfl
  | cons x xs ih =>
    rw [List.all_cons, Bool.and_eq_true] at ok
    obtain ⟨this, rest⟩ := ok
    have same : read env x = x := by
      cases x with
      | inr _ => rfl
      | inl n =>
        have h : env n = none := by simpa [ready] using this
        simp [read, h]
    unfold visit at *
    simp only [List.foldl_cons, same, ih _ rest]

def dispatch (emit : W → Item N V → W) (names : List N) (values : List V) (locals : Nat)
    (xs : List (Item N V)) (w : W) :=
  let slots := target names values locals
  if xs.all (ready slots) then xs.foldl emit w else visit emit slots w xs

theorem dispatch_exact (emit : W → Item N V → W) (names : List N) (values : List V)
    (locals : Nat) (xs : List (Item N V)) (w : W)
    (aligned : names.length = values.length) :
    dispatch emit names values locals xs w = visit emit (source names values) w xs := by
  have eq := funext (source_target_read names values locals aligned)
  rw [eq]
  unfold dispatch
  dsimp only
  split
  · exact direct_exact _ _ _ _ (by assumption)
  · rfl

def publish (xs : List (Item Nat Nat)) (x : Item Nat Nat) := xs ++ [x]

theorem repeat_bound_and_free :
    dispatch publish [1] [7] 2 [.inl 1, .inl 2, .inl 1] [] =
      [.inr 7, .inl 2, .inr 7] := by decide

theorem dropping_scope_changes_answers :
    let xs : List (Item Nat Nat) := [.inl 1, .inl 1]
    xs.foldl publish [] ≠ visit publish (source [1] [7]) [] xs := by decide

theorem emitting_before_decline_repeats_a_value :
    let xs : List (Item Nat Nat) := [.inr 0, .inl 1]
    let env := source [1] [7]
    visit publish env (publish [] (.inr 0)) xs ≠ visit publish env [] xs := by decide

end Mettapedia.Machines.LexicalChoices
