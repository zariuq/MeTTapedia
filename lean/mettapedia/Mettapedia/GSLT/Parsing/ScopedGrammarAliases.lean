module

public import Mettapedia.GSLT.Parsing.ScopedGrammarExecution

/-!
# Grouping consecutive aliases

An installation of several names for one bucket can reserve its
priority once. Separate installations increment the count repeatedly.
These paths have the same visible result after every continuation,
including a sequence of scope exits. Repeated names are allowed.
The first diagnostic is also preserved.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Parsing.ScopedGrammar.Aliases

variable {N P : Type}

def single (x : N) (d : Declaration N P) : Declaration N P :=
  {d with name := x, aliases := []}

def prepend (x : N) (d : Declaration N P) : Declaration N P :=
  {d with name := x, aliases := d.names}

def separate (d : Declaration N P) :=
  d.names.map fun x => Event.add (single x d)

private def veto (g : Limits) (t : Source N P) : Option (Reservation N) → Option (Fault N)
  | none => none
  | some (slot,c) =>
    if slot.2 = 0 ∨ g.bound ≤ slot.2 then some (.outOfRange slot.2)
    else if g.nonrightOnly slot.2 ∧ c ≠ .nonright then some (.reserved slot.2)
    else ((t.levels slot).check c).map (Fault.occupied slot.2)

private theorem test (g : Limits) (t : Source N P) (d : Declaration N P) :
    sourceError g t d = (veto g t d.claim).orElse (fun _ => nameError t d) := by
  unfold sourceError
  cases d.claim with
  | none => rfl
  | some pair =>
    obtain ⟨slot,c⟩ := pair
    simp only [veto]
    split_ifs <;> first | rfl | cases (t.levels slot).check c <;> rfl

theorem self_compatible (f : Flags) (c : Class) : (f.add c).check c = f.check c := by
  cases c <;> rfl

theorem repeated (f : Flags) (c : Class) : (f.add c).add c = f.add c := by
  cases c <;> rfl

theorem self_name (b : Bucket P) : incompatible b.form (some b) = false := by
  obtain ⟨form,_⟩ := b
  cases form with
  | binder => rfl
  | operator op => cases op <;> rfl

theorem first_error (t : Source N P) (x : N) (d : Declaration N P) :
    nameError t (prepend x d) = (nameError t (single x d)).orElse (fun _ => nameError t d) := by
  simp only [nameError,Declaration.names,Declaration.key,prepend,single,List.find?_cons]
  cases incompatible d.bucket.form
    (t.entries ⟨d.category,d.bucket.form.phase,some x⟩) <;> rfl

variable [DecidableEq N]

private theorem same_level (g : Limits) (t : Source N P) (x : N) (d : Declaration N P) :
    veto g (sourceWrite t (single x d)) d.claim = veto g t d.claim := by
  have claim : (single x d).claim = d.claim := rfl
  simp only [sourceWrite,claim]
  cases d.claim with
  | none => rfl
  | some pair =>
    obtain ⟨slot,c⟩ := pair
    simp only [veto,ite_true,self_compatible]

theorem same_names {t : Source N P} {x : N} {d : Declaration N P}
    (free : nameError t (single x d) = none) :
    nameError (sourceWrite t (single x d)) d = nameError t d := by
  have yes : incompatible d.bucket.form (t.entries (d.key x)) = false :=
    nameError_none.mp free x List.mem_cons_self
  have same (y : N) :
      incompatible d.bucket.form ((sourceWrite t (single x d)).entries (d.key y)) =
        incompatible d.bucket.form (t.entries (d.key y)) := by
    by_cases h : y = x
    · subst y
      simp only [sourceWrite,changes_iff,single,Declaration.keys,Declaration.names,
        Declaration.key,List.map_cons,List.map_nil,List.mem_singleton,ite_true,self_name]
      exact yes.symm
    · simp [sourceWrite,changes_iff,single,Declaration.keys,Declaration.names,Declaration.key,h]
  unfold nameError
  rw [funext same]

theorem writes (t : Source N P) (x : N) (d : Declaration N P) :
    sourceWrite (sourceWrite t (single x d)) d = sourceWrite t (prepend x d) := by
  have one : (single x d).keys = [d.key x] := rfl
  have more : (prepend x d).keys = d.key x :: d.keys := rfl
  have first : (single x d).claim = d.claim := rfl
  have both : (prepend x d).claim = d.claim := rfl
  simp only [sourceWrite,Tables.mk.injEq,first,both]
  constructor
  · funext k
    simp only [changes_iff,one,more,List.mem_cons]
    by_cases h : k ∈ d.keys <;> by_cases q : k = d.key x <;> simp [h,q,single,prepend]
  · funext k
    cases d.claim with
    | none => rfl
    | some pair =>
      obtain ⟨slot,c⟩ := pair
      by_cases h : k = slot <;> simp [h,repeated]

private theorem next (g : Limits) (s : Snapshot N P) (d : Declaration N P)
    (more : List (Event N P)) :
    reference g s (.add d :: more) =
      match sourceError g s.current d with
      | none => reference g (s.add d) more
      | some e => .error e := by
  rw [reference,execute,Snapshot.next]
  cases sourceError g s.current d <;> rfl

theorem join (g : Limits) (s : Snapshot N P) (x : N) (d : Declaration N P)
    (more : List (Event N P)) :
    reference g s (.add (prepend x d) :: more) =
      reference g s (.add (single x d) :: .add d :: more) := by
  rw [next,next,test,test,first_error,
    show (prepend x d).claim = d.claim from rfl,show (single x d).claim = d.claim from rfl]
  cases denied : veto g s.current d.claim with
  | some e => rfl
  | none =>
    cases reason : nameError s.current (single x d) with
    | some e => rfl
    | none =>
      change (match nameError s.current d with
          | none => reference g (s.add (prepend x d)) more
          | some e => Except.error e) =
        reference g (s.add (single x d)) (.add d :: more)
      rw [next,test,show (s.add (single x d)).current = sourceWrite s.current (single x d) from rfl,
        same_level,denied,same_names reason]
      have done : (s.add (single x d)).add d = s.add (prepend x d) := by
        simp only [Snapshot.add,writes]
      rw [done]
      cases nameError s.current d <;> rfl

theorem split (g : Limits) (s : Snapshot N P) (d : Declaration N P) (more : List (Event N P)) :
    reference g s (.add d :: more) = reference g s (separate d ++ more) := by
  obtain ⟨category,name,aliases,b⟩ := d
  induction aliases generalizing name s with
  | nil => rfl
  | cons y ys ih =>
    let tail : Declaration N P := ⟨category,y,ys,b⟩
    rw [show Declaration.mk category name (y::ys) b = prepend name tail from rfl,join]
    change reference g s (.add (single name tail) :: .add tail :: more) =
      reference g s (.add (single name tail) :: (separate tail ++ more))
    rw [next g s,next g s]
    cases sourceError g s.current (single name tail) with
    | some => rfl
    | none => exact ih _ y

/-- The count of installed rules can change. No document continuation
can distinguish the two readings by their visible grammar or errors. -/
theorem fusion (g : Limits) (s : Machine N P) (d : Declaration N P) (more : List (Event N P)) :
    (run g s (.add d :: more)).map Machine.view =
      (run g s (separate d ++ more)).map Machine.view := by
  rw [exact_result,exact_result,split]

end Mettapedia.GSLT.Parsing.ScopedGrammar.Aliases
