module

public import Mettapedia.Languages.Lean.Spec.CaseElimination
public import Mettapedia.Languages.Lean.Spec.RecursorReadback
public import Mettapedia.Languages.Lean.Spec.Versions.MinorSelection

/-!
# Applying the branch of an admitted recursor

A client names a constructor by its position in one family. Its
method in a recursor application has a position in the whole mutual
block. The stored equation must first select the global position,
then the case wrapper passes only the fields to the local handler.
The two beta contractions below are on the recursor's actual right
side and on the chosen method. No equation is added for case analysis.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.CaseElimination

open Lean4Lean Expr
open Recursors (Policy)
open RecursorReadback (offset)

variable {d : InductDecl} {q : Policy} {j k m : Nat} {ty : InductiveType}
    {c : Constructor} {x : Expr} {row : RecRule}

private theorem slot {methods : List Expr} (hit : methods[m]? = some x)
    (front xs : List Expr) :
    (Expr.bvar (xs.length + (methods.length - 1 - m))).substAll
      (front ++ methods ++ xs).reverse 0 = x := by
  have inside := (List.getElem?_eq_some_iff.mp hit).choose
  have read : (front ++ methods ++ xs).reverse[xs.length + (methods.length - 1 - m)]? = some x := by
    rw [List.reverse_append, List.getElem?_append_right (by simp),
      List.length_reverse, Nat.add_sub_cancel_left, List.reverse_append,
      List.getElem?_append_left (by rw [List.length_reverse]; omega),
      List.getElem?_reverse (by omega), show methods.length - 1 - (methods.length - 1 - m) = m by omega, hit]
  simp only [substAll, Nat.not_lt_zero, ite_false, Nat.sub_zero, read, ite_true]

/-- These are the recursive calls specified by the policy. They can
include functions, applications at indices and calls to auxiliaries. -/
def calls (d : InductDecl) (q : Policy) (c : Constructor) (us : List VLevel) (args : List Expr) :=
  ((InductDecl.recFields c.fields).map (q.recursiveField d true c.fields.length)).map
    fun h => (h.instL us).substAll args.reverse 0

/-- All universe and argument instantiations precede the choice of
which recursive results to discard. -/
theorem apply_rule (q : Policy) (c : Constructor) (us : List VLevel)
    {front methods xs : List Expr} (params : front.length = d.nparams + d.ntypes)
    (all : methods.length = d.nminors) (fields : c.fields.length = xs.length)
    (hit : methods[m]? = some x) :
    let args := front ++ methods ++ xs
    Check.betaN ((q.rhs d m c).instL us) args =
      x.appN (xs ++ calls d q c us args) := by
  dsimp only [Policy.rhs]
  rw [instL_lamTel, open_all _ _ _ (by simp [Recursors.Policy.prefix_length, params, all, fields, Nat.add_assoc]),
    instL_appN, List.map_append, map_instL_bvarsFrom]
  simp only [instL]
  rw [appN_hom (fun h => h.substAll (front ++ methods ++ xs).reverse 0) (fun _ _ => rfl),
    List.map_append]
  have supply := read_fields xs [] (front ++ methods).reverse 0
  simp only [List.length_nil, List.nil_append, ← List.reverse_append] at supply
  rw [fields, ← all, slot hit, supply]
  simp only [calls, List.map_map, fields, Function.comp_def]

/-- A handler takes one argument per constructor field. The domains
of the adapted method can have been specialized to the caller's
parameters, motives and target universe. -/
structure Branch where
  handler : Expr
  fields : List Expr
  hypotheses : List Expr

def Branch.wrap (b : Branch) : Expr := method b.handler b.fields b.hypotheses

/-- The selected family's methods form one segment. Both other real
families and auxiliary families contribute arguments outside it. -/
def prepare (before : List Expr) (branches : List Branch) (after : List Expr) :=
  before ++ branches.map Branch.wrap ++ after

theorem prepared {before after : List Expr} {branches : List Branch} {b : Branch}
    (which : branches[k]? = some b) :
    (prepare before branches after)[before.length + k]? = some b.wrap := by
  have range := (List.getElem?_eq_some_iff.mp which).choose
  rw [prepare, List.getElem?_append_left (by simp [range]), List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left, List.getElem?_map, which]
  rfl

/-- Read an existing rule by local ordinal, then contract its right
side at the prepared methods and the constructor arguments. An
inactive policy cannot supply the required row. -/
theorem eliminate {front before after xs : List Expr} {branches : List Branch} {b : Branch}
    (seen : d.types[j]? = some ty) (ctor : ty.ctors[k]? = some c)
    (active : (q.rules d j)[k]? = some row)
    (params : front.length = d.nparams + d.ntypes)
    (earlier : before.length = offset d j)
    (all : (prepare before branches after).length = d.nminors)
    (branch : branches[k]? = some b)
    (fields : c.fields.length = xs.length)
    (inputs : b.fields.length = xs.length)
    (answers : b.hypotheses.length = (InductDecl.recFields c.fields).length)
    (us : List VLevel) :
    let args := front ++ prepare before branches after ++ xs
    let hs := calls d q c us args
    row.ctor = c.name ∧ row.nfields = xs.length ∧
    Check.betaN (row.rhs.instL us) args = b.wrap.appN (xs ++ hs) ∧
    Check.betaN b.wrap (xs ++ hs) = b.handler.appN xs := by
  obtain ⟨_, c', place, rfl⟩ := (RecursorReadback.local_iff seen).mp active
  have eq := Option.some.inj (place.symm.trans ctor)
  subst c'
  have hit := prepared (before := before) (after := after) branch
  rw [earlier] at hit
  exact ⟨rfl, fields, apply_rule q c us params all fields hit,
    selected _ inputs (by simpa only [calls, List.length_map])⟩

theorem disabled (off : q.computes = false) :
    (q.rules d j)[k]? = none := by simp [Recursors.Policy.rules, off]

end Mettapedia.Languages.Lean.Spec.CaseElimination
