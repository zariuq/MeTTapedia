module

public import Mettapedia.Languages.MeTTa.Relay.SearchEquations

/-!
# From scoped equations to requests

At a given depth a scanner can propose a question instead of computing
its answer. Only the scanner's interpretation is an obligation on the
client. Ordinary producers supply a list of positions, and recursive
clauses build the tree of requests. The comparison below concerns
ordered answers. It does not identify a call tree with a list or claim
that unfolding and the materialized list have the same cost.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.ScopedSearch

open Kind Handler RequestPaths

variable {Q A : Type} {R : Q → Type} {s : Kind} {xs : List Kind}

/-- Turn a finite page into a choice spine. No two positions coalesce. -/
def choices : List A → Program Q R A
  | [] => .fail
  | a :: as => .choose (.ret a) (choices as)

/-- A single matching method introduces no extra choice. -/
def alternatives : List (Program Q R A) → Program Q R A
  | [] => .fail
  | [p] => p
  | p :: q :: ps => .choose p (alternatives (q :: ps))

theorem execute_choices (m : Menu R) (as : List A) : execute m (choices as) = as := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [choices, execute, ih, List.singleton_append]

theorem execute_alternatives (m : Menu R) (ps : List (Program Q R A)) :
    execute m (alternatives ps) = (ps.flatMap (table m)).map Prod.snd := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases ps with
    | nil => simp only [alternatives, execute_table, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
    | cons q qs =>
      rw [alternatives, execute, ih, execute_table]
      simp only [List.flatMap_cons, List.map_append]

/-- At which calls may a client replace computation by a request? -/
abbrev Probe (R : Q → Type) :=
  Nat → String → Int → Int → List Int → Option (Program Q R Bool)

variable (source : Source) (order : Order) (cut : Methods List) (probe : Probe R)

/-- An unselected scanner or a call below the cut remains an ordinary
computation. A call to a loop uses the scoped evaluator, including
the pattern of each clause and any intervening let. -/
def stage : Nat → Methods (Program Q R)
  | 0, _, _, name, args => choices (cut name args)
  | d+1, _, _, .unary name, args =>
      choices (unfoldCalls source order cut (d+1) (.unary name) args)
  | d+1, _, _, .scan name, (q,i,rows,_) =>
      match probe (d+1) name q i rows with
      | some p => p
      | none => choices (invoke₃ (unfoldCalls source order cut (d+1)) (.scan name) q i rows)
  | d+1, _, _, .loop name t, args =>
      alternatives (emit (stage d) order (source (.loop name t)) args)

def Agrees (m : Menu R) : Prop :=
  ∀ (d : Nat) (name : String) (q i : Int) (rows : List Int) (p : Program Q R Bool),
    probe d name q i rows = some p →
    execute m p = invoke₃ (unfoldCalls source order cut d) (.scan name) q i rows

/-- At every cut, projecting the table of request histories yields
the same list as ordinary evaluation. This includes duplicate replies. -/
theorem stage_order (m : Menu R) (law : Agrees source order cut probe m) (depth : Nat) :
    ∀ {xs s} (name : Name xs s) (args : Inputs xs),
      execute m (stage source order cut probe depth name args) =
        unfoldCalls source order cut depth name args := by
  induction depth with
  | zero =>
    intro xs s name args
    rw [stage, execute_choices, unfoldCalls]
  | succ d ih =>
    intro xs s op args
    cases op with
    | unary name => rw [stage, execute_choices]
    | scan name =>
      rcases args with ⟨q,i,rows,_⟩
      rw [stage]
      split
      · exact law _ _ _ _ _ _ (by assumption)
      · exact execute_choices m _
    | loop name =>
      rw [stage, execute_alternatives]
      exact ordered_calls m _ (unfoldCalls source order cut d) ih order (source (.loop name _)) args

end Mettapedia.Languages.MeTTa.Relay.ScopedSearch

