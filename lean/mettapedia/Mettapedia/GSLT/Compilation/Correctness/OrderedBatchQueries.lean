module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedBatchRules

/-!
# Stable query evidence for arbitrary batch contents

A known argument is sent through its actual occurrence map. Its
successful readback contributes an empty extension, so the complete
incoming assignment (including both surrounding quantifiers) survives.
An invalid member cannot borrow a compatible answer from another one.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Batch.Uniform

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open Native.Family (Pair Series Whole)
open Substitution (liftBVars liftBVars_zero)

open Native (Mark replies query)

def eligible (leg : Leg) : List Pattern := if leg.isSome then [a,sealedA] else [a,b]
def env (leg : Leg) := declare (rel leg) (eligible leg) 1

def testimony (leg : Leg) (u : Pattern) (bs : Bindings) :=
  Mark.query 0 (rel leg) [u] bs [⟨[u],[]⟩]

variable {s : Frame} {bs : Bindings} {x : String} {u : Pattern} {leg : Leg} {L : LanguageDef.Source}

theorem offer (lookup : bs.find? (·.1 == x) = some (x,u))
    (act : (s.sending bs 0 x [] s.depth).act u = some u) :
    Guard.offer (some s) bs [.fvar x] = some [u] := by
  simp [Guard.offer,Frame.offer,Frame.instantiate,lookup,act]

theorem accept (lookup : bs.find? (·.1 == x) = some (x,u))
    (act : (s.sending bs 0 x [] s.depth).act u = some u) :
    Guard.accept (some s) bs [.fvar x] [u] = [[]] := by
  have yes : Frame.agrees u u := Frame.agrees_iff.mpr rfl
  have receive : s.receive bs 0 (.fvar x) u = [[]] := by
    simp [Frame.receive,Bindings.lookup,lookup,act,yes]
  change s.readFields bs 0 [.fvar x] [u] = _
  rw [Frame.readFields.eq_def]
  simp only [receive,List.flatMap_cons,List.flatMap_nil]
  change ((s.readFields bs 1 [] []).filterMap (fun later => mergeBindings [] later)) ++ [] = _
  rw [Frame.readFields.eq_def]
  rfl

theorem provided (lookup : bs.find? (·.1 == x) = some (x,u))
    (act : (s.sending bs 0 x [] s.depth).act u = some u) :
    Guard.provided (some s) (env leg) L bs (rel leg) [.fvar x] =
      if u ∈ eligible leg then [[u]] else [] := by
  have base : Engine.builtinRelationTuples L (rel leg) [u] = [] := by
    cases leg <;> rfl
  rw [Guard.provided,offer lookup act]
  simp [base,env,declare]

theorem answer (lookup : bs.find? (·.1 == x) = some (x,u))
    (act : (s.sending bs 0 x [] s.depth).act u = some u) (depth : s.depth = 0)
    (ok : u ∈ eligible leg) :
    Native.one .rows (env leg) L s bs (ask leg x) (.base bs) = some ([testimony leg u bs],bs) := by
  have rows : replies (env leg) L s bs (rel leg) [.fvar x] bs = [⟨[u],[]⟩] := by
    rw [replies,provided lookup act,ite_eq_left ok,List.flatMap_cons,accept lookup act]
    simp [mergeBindings]
  simp only [Native.one,ask,Native.base,query,offer lookup act,rows]
  rw [depth]
  rfl

theorem viaX (leg : Leg) (xs : List Pattern) (u : Pattern) :
    let s := schematic.localSites (schematic.start (rule leg)) "xs" "x" (ask leg "x")
    (s.sending (atX xs u) 0 "x" [] s.depth).act u = some u := by
  cases leg with
  | none => change some (liftBVars 0 0 u) = _;rw [liftBVars_zero]
  | some p => cases p <;> change some (liftBVars 0 0 u) = _ <;> rw [liftBVars_zero]

theorem viaY (leg : Leg) (xs : List Pattern) (x u : Pattern) :
    let t := schematic.localSites (schematic.next (schematic.start (rule leg))) "xs" "x"
      (.forAll "xs" "y" (ask leg "y"))
    let s := schematic.localSites t "xs" "y" (ask leg "y")
    (s.sending (bindParameter (atX xs x) "y" u) 0 "y" [] s.depth).act u = some u := by
  cases leg with
  | none => change some (liftBVars 0 0 u) = _;rw [liftBVars_zero]
  | some p => cases p <;> change some (liftBVars 0 0 u) = _ <;> rw [liftBVars_zero]

def Good (xs : List Pattern) := ∀ u ∈ xs, u ∈ eligible none

theorem sent_member (p : Phase) (ok : u ∈ eligible none) :
    (image p).plan.term u ∈ eligible (some p) := by
  change u ∈ [a,b] at ok
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ok
  rcases ok with rfl | rfl
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self

theorem translated (p : Phase) (xs : List Pattern) :
    Expansion.values (image p).plan.term (initial xs) = initial (xs.map (image p).plan.term) := by
  unfold initial vec
  simp [Expansion.values,(image p).plan.natural.collectionAt]

theorem test {t : Frame} {p : Phase}
    (lookup : bs.find? (·.1 == x) = some (x,u))
    (act : (s.sending bs 0 x [] s.depth).act u = some u) (depth : s.depth = 0)
    (other : (t.sending (Expansion.values (image p).plan.term bs) 0 x [] t.depth).act
      ((image p).plan.term u) = some ((image p).plan.term u)) (level : t.depth = 0)
    (ok : u ∈ eligible none) :
    Pair .rows (image p) source input.definition target output.definition s t bs bs
      (ask none x) (ask (some p) x) (.base bs) [] := by
  refine ⟨_,answer lookup act depth ok,?_,rfl⟩
  have sent := answer (s := t) (x := x) (L := output.definition)
    (by rw [Expansion.values_find,lookup];rfl) other level (sent_member p ok)
  exact sent

#print axioms test

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Batch.Uniform
