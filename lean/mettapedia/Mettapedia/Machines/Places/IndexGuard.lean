module

public import Mettapedia.Machines.Places.IndexDispatch

/-!
# Moving the call test across a successful domain comparison

Before opening a domain it can be expensive to tell whether any one
of its arguments will leave a call in the result. Inspect the declared
type of the variable instead. Lifting never creates a call. A successful
comparison identifies the two call flags, even when it works modulo
the spelling equations of sorts.

A failed comparison authorizes nothing, so the two tests need only
agree on the pairs the comparison actually accepts. No bound on the
size of the supplied row is needed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.SortSpelling.Index

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Delayed.BindingTrees ImageAgreement

variable {N State : Type}

theorem call_balance {a b : Tree N} (eq : SortSpelling.Same a b) :
    hasCall a = hasCall b := by
  rw [← form_calls,eq.exact,form_calls]

theorem move_test {raw t : Tree N} {args : List (Tree N)} {i : Nat}
    (eq : SortSpelling.Same (Term.lift 0 (i+1) raw) (fill args 0 t)) :
    (!hasCall raw) = quiet args 0 t := by
  apply Bool.eq_iff_iff.mpr
  rw [quiet_iff,← call_balance eq,lift_calls]
  simp

abbrev Compare (N : Type) := Canonical.Place N → Canonical.Place N → Bool

/-- Two implementations differing only in the source of the call test. -/
def fromDeclaration (agree : Compare N) (units : Nat) (q : Question N) : Option Nat :=
  match units, q.context[q.index]? with
  | n+1, some raw =>
    if !hasCall raw && agree (weakened q.index raw) (domain q.args q.template)
    then some n else none
  | _, _ => none

def fromArguments (agree : Compare N) (units : Nat) (q : Question N) : Option Nat :=
  match units, q.context[q.index]? with
  | n+1, some raw =>
    if quiet q.args 0 q.template && agree (weakened q.index raw) (domain q.args q.template)
    then some n else none
  | _, _ => none

/-- Exact criterion for a partial comparison, which can itself inspect
only a subdomain of all possible images. -/
theorem move_iff (agree : Compare N) :
    fromDeclaration agree = fromArguments agree ↔
      ∀ (i : Nat) (raw t : Tree N) (args : List (Tree N)),
        agree (weakened i raw) (domain args t) = true →
          (!hasCall raw) = quiet args 0 t := by
  constructor
  · intro equality i raw t args hit
    let q : Question N := ⟨List.replicate (i+1) raw,i,args,t⟩
    have test := congrFun (congrFun equality 1) q
    simp [q,fromDeclaration,fromArguments,hit] at test
    cases a : hasCall raw <;> cases b : quiet args 0 t <;> simp_all
  · intro guard
    funext units q
    unfold fromDeclaration fromArguments
    cases units with
    | zero => rfl
    | succ n =>
      cases h : q.context[q.index]? with
      | none => rfl
      | some raw =>
        cases hit : agree (weakened q.index raw) (domain q.args q.template) with
        | false => simp [hit]
        | true => simp [hit,guard _ _ _ _ hit]

theorem move (agree : Compare N)
    (correct : ∀ ⦃x y⦄, agree x y = true → SortSpelling.Same (Images.read x) (Images.read y)) :
    fromDeclaration agree = fromArguments agree :=
  (move_iff agree).mpr fun _ _ _ _ hit => move_test (correct hit)

variable [DecidableEq N]

theorem literal (cache : History (Canonical.Place N) State)
    (safe : cache.hits ⊆ Images.machine.earlyRegion) (limit units : Nat) (q : Question N) :
    fromDeclaration (Images.machine.attempt cache limit limit) units q =
      direct cache limit q.context q.index q.args q.template units := by
  rw [move _ (fun _ _ ok => (form_iff ..).mp (congrArg form (Images.machine.attempt_sound cache safe ok)))]
  rfl

variable (cache : History (Canonical.Request N) State)
  (safe : cache.hits ⊆ Canonical.machine.earlyRegion)

def spelling (limit : Nat) : Compare N :=
  fun x y => Canonical.machine.attempt cache limit limit (true,x) (true,y)

include safe

theorem canonical (limit units : Nat) (q : Question N) :
    fromDeclaration (spelling cache limit) units q = Question.attempt cache limit units q := by
  rw [move (spelling cache limit) (fun _ _ ok => (Canonical.compares cache safe _ _).mp ⟨limit,ok⟩)]
  rfl

theorem largest_positive (units k : Nat) (q : Question N) :
    (∃ limit, fromDeclaration (spelling cache limit) units q = some k) ↔ q.uniform units k := by
  simp only [canonical cache safe,Question.greatest cache safe]

end Mettapedia.Machines.SortSpelling.Index
