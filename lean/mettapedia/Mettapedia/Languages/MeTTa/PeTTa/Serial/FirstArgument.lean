module

public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Permissions
public import Mettapedia.Languages.MeTTa.PeTTa.Serial.ActionResult

/-!
# The first argument of an effectful operation

The first argument may be a literal destination, an inert constructor,
or an action passed by a checked caller. The property is retained
through the evaluation of all subsequent arguments, including raw
arguments passed by substitution.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.Serial

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open SpaceSemantics (Program)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)
open EagerDFS (Control Frame)

namespace FrameRule

variable {p : Program} {s t : State} {perm : Permission} {b bound : Subst}
  {a e pat : Atom} {head name : String} {es vs : List Atom} {keys : List String}

/-- Values of these variables cannot be the reserved action. -/
def Protected (perm : Permission) (keys : List String) (b : Subst) :=
  ∀ k ∈ keys, ∃ v, b.lookup k = some v ∧ v ≠ .symbol perm.reserved

theorem Protected.extend (ok : Protected perm keys b) (more : bound.lookupExtends b) :
    Protected perm keys bound := by
  intro k mem
  obtain ⟨v, eq, diff⟩ := ok k mem
  exact ⟨_, more _ _ eq, diff⟩

def ordinaryValue (p : Program) (perm : Permission) (keys : List String) : Atom → Bool
  | .symbol name => name != perm.reserved
  | .var name => keys.contains name
  | .grounded _ => true
  | .expression (.symbol head :: args) =>
    !DeclarativeSpec.controlForm (form head args) && !callable p head
  | _ => false

inductive Produces (p : Program) (b : Subst) (e : Atom) : Atom → Prop
  | raw : Produces p b e (applySubst b e)
  | eval {s t : State} {a : Atom} : Gives p s b e t a → Produces p b e a

theorem Produces.symbol (value : Produces p b (.symbol name) a) : a = .symbol name := by
  cases value with
  | raw => rfl
  | eval run => exact run.symbol.2

theorem ordinary (safe : Protected perm keys b)
    (test : ordinaryValue p perm keys e = true) (value : Produces p b e a) :
    a ≠ .symbol perm.reserved := by
  unfold ordinaryValue at test
  split at test
  · rw [value.symbol]
    simpa using test
  · rename_i name
    obtain ⟨v, present, diff⟩ := safe name (List.contains_iff_mem.mp test)
    cases value with
    | raw => simpa [applySubst, present] using diff
    | eval run => rwa [(run.lookup present).2]
  · cases value with
    | raw => simp [applySubst]
    | eval run => simp [run.grounded.2]
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at test
    cases value with
    | raw => simp [applySubst]
    | eval run =>
      obtain ⟨_,_,rfl⟩ := Gives.construct test.1 test.2 run
      simp [form]
  · contradiction

def bindKeys (p : Program) (perm : Permission) (keys : List String) (pat e : Atom) :=
  match pat with
  | .var name => if ordinaryValue p perm keys e then name :: keys else keys
  | _ => keys

theorem Protected.bind (safe : Protected perm keys b)
    (matchAt : SpaceSemantics.matchBinding b pat a = some bound) (run : Gives p s b e t a) :
    Protected perm (bindKeys p perm keys pat e) bound := by
  have keep := safe.extend (binding_preserves matchAt)
  unfold bindKeys
  split
  · split
    · rename_i h
      exact List.forall_mem_cons.mpr
        ⟨⟨a, bound_variable matchAt, ordinary safe h (.eval run)⟩, keep⟩
    · exact keep
  · exact keep

/-- A checked selector is safe both when evaluated and when passed
as raw syntax. In the latter case the call itself is an expression. -/
theorem Produces.chosen (value : Produces p b e a)
    (test : chooses p (· != perm.reserved) e = true) : a ≠ .symbol perm.reserved := by
  cases value with
  | eval run =>
    obtain ⟨_,rfl,allowed⟩ := chooses_sound test run
    simpa using allowed
  | raw =>
    unfold chooses at test
    split at test
    · simp [applySubst]
    · contradiction

def allowedArgs (p : Program) (perm : Permission) (keys : List String)
    (d : Demand) (es : List Atom) : Bool :=
  match d, es with
  | .dispatch, x :: _ => ordinaryValue p perm keys x || chooses p (· != perm.reserved) x
  | _, _ => allows perm d es

def Authorized (p : Program) (perm : Permission) (b : Subst)
    (target : Eval.Target) (es vs : List Atom) : Prop :=
  match target with
  | .data => True
  | .function name =>
    match vs, es with
    | [], e :: es => ∀ a, Produces p b e a → allows perm (demand perm name) (a :: es) = true
    | _, _ => allows perm (demand perm name) (vs ++ es) = true

private theorem argument (ok : Protected perm keys b) {d : Demand}
    (checked : allowedArgs p perm keys d (e :: es) = true) (value : Produces p b e a) :
    allows perm d (a :: es) = true := by
  cases d with
  | denied => contradiction
  | free => rfl
  | dispatch =>
    apply bne_iff_ne.mpr
    rcases Bool.or_eq_true_iff.mp checked with direct | selected
    · exact ordinary ok direct value
    · exact value.chosen selected
  | writeSpace | eraseSpace | writeCell =>
    cases e <;> try contradiction
    rw [value.symbol]
    exact checked

theorem authorize (ok : Protected perm keys b)
    (checked : allowedArgs p perm keys (demand perm head) es = true) :
    Authorized p perm b (.function head) es [] := by
  cases es with
  | nil => cases h : demand perm head <;> rw [h] at checked <;> simp [Authorized, h] <;> exact checked
  | cons e es => exact fun _ value => argument ok checked value

theorem Authorized.full (accepted : Authorized p perm b (.function head) [] vs) :
    allows perm (demand perm head) vs = true := by
  cases vs <;> simpa [Authorized] using accepted

private theorem same_tail (perm : Permission) (d : Demand) (v a e : Atom) (es vs : List Atom) :
    allows perm d (v :: (vs ++ [a]) ++ es) = allows perm d (v :: vs ++ e :: es) := by
  simp only [List.cons_append,List.append_assoc,List.nil_append]
  cases d <;> try rfl
  all_goals cases v <;> rcases vs with _ | ⟨_, _|_⟩ <;> cases es <;> rfl

theorem Authorized.next {target : Eval.Target} (ok : Authorized p perm b target (e::es) vs)
    (value : Produces p b e a) : Authorized p perm b target es (vs ++ [a]) := by
  cases target with
  | data => trivial
  | function name =>
    cases vs with
    | nil => exact ok a value
    | cons v vs =>
      change allows perm (demand perm name) (v :: (vs ++ [a]) ++ es) = true
      rw [same_tail perm _ _ _ e]
      exact ok

end FrameRule

end Mettapedia.Languages.MeTTa.PeTTa.Serial
