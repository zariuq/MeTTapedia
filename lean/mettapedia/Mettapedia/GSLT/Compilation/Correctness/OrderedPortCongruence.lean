module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedSubmittedConversions

/-!
# Lifting a selected equality derivation through a field occurrence

Prefix the position of every generating edge by the actual surrounding
context. A transitive proof changes its intermediate term too.
Conditional generator premises keep their own local proofs. This
operation applies after weakening the field at the encountered depth.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying.Converting.Proof

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open TypedConversion (Query Passage Columns Conversion)
open TypedConversion renaming Tree → Receipt
open TypedOccurrences (Sites)
open Receipts (index)
open ConversionReads (Ports)

open OpenTypingSearch (Test)
open OpenTypingSearch.Test (exactTest known)

open Mettapedia.OSLF.Framework.RedexPosition (subtermAt plug)
open EngineCoded.Schematic.Uniform
open DerivedContexts (OneHoleContext)

variable {E : RelationEnv} {L : LanguageDef.Source} {x y : Pattern}

theorem subterm_append (s : Pattern) (p q : List Nat) :
    subtermAt s (p++q) = (subtermAt s p).bind fun t => subtermAt t q := by
  induction p generalizing s with
  | nil => rfl
  | cons i p ih =>
    rw [List.cons_append,subtermAt_cons,subtermAt_cons,Option.bind_assoc]
    simp only [ih]

theorem plug_append (s : Pattern) (p q : List Nat) (t : Pattern) :
    plug s (p++q) t = (subtermAt s p).bind fun r =>
      (plug r q t).bind fun u => plug s p u := by
  induction p generalizing s with
  | nil => simp [subtermAt,plug]
  | cons i p ih =>
    rw [List.cons_append,plug_cons,subtermAt_cons]
    cases hit : (OSLF.MeTTaIL.PatternCode.parts s)[i]? with
    | none => rfl
    | some child =>
      simp only [Option.bind_some,ih,plug_cons s i p,hit]
      cases subtermAt child p with
      | none => rfl
      | some found =>
        rw [Option.bind_some,Option.bind_some]
        cases plug found q t <;> rfl

theorem embedded (c : OneHoleContext) (p : List Nat) (t : Pattern) :
    subtermAt (c.fill x) (holePosition c ++ p) = subtermAt x p ∧
    plug (c.fill x) (holePosition c ++ p) t = (plug x p t).map c.fill := by
  rw [subterm_append,plug_append,subtermAt_fill,Option.bind_some,Option.bind_some]
  refine ⟨rfl,?_⟩
  cases plug x p t with
  | none => rfl
  | some z => exact plug_fill c x z

def under (c : OneHoleContext) : Proof → Proof
  | .infer .symm [p] => (under c p).reverse
  | .infer (.trans z) [p,q] => trans (c.fill z) (under c p) (under c q)
  | .infer (.edge path a b reason) ps => .infer (.edge (holePosition c ++ path) a b reason) ps
  | p => p

theorem edge {c : OneHoleContext} {p : List Nat} {a b : Pattern}
    {reason : Conversion.Generator} {children : List Proof}
    (ok : verify E L (.conv x y) (.infer (.edge p a b reason) children)) :
    verify E L (.conv (c.fill x) (c.fill y))
      (.infer (.edge (holePosition c ++ p) a b reason) children) := by
  rw [verify,Conversion.rules,Conversion.edgeRule] at ok ⊢
  obtain ⟨left,right⟩ := embedded (x := x) c p b
  rw [left,right]
  by_cases h : subtermAt x p = some a ∧ plug x p b = some y
  · simp [h.1,h.2] at ok ⊢
    exact ok
  · simp only [Bool.and_eq_true,decide_eq_true_eq,ite_eq_right h] at ok
    contradiction

theorem under_valid {x y : Pattern} (c : OneHoleContext) (p : Proof)
    (ok : verify E L (.conv x y) p) :
    verify E L (.conv (c.fill x) (c.fill y)) (under c p) := by
  cases p with
  | infer label ps =>
    cases label <;> try contradiction
    case refl =>
      have same : x = y := by
        by_contra no
        simp [verify,Conversion.rules,no] at ok
      subst y
      simp [verify,Conversion.rules,under] at ok ⊢
      exact ok
    case edge =>
      rw [under]
      exact edge ok
    case symm =>
      match members : ps with
      | [] | _ :: _ :: _ => simp [verify,Conversion.rules,verifyList] at ok
      | [a] =>
        rw [under,reverse_iff]
        exact under_valid c a ((reverse_iff E L x y a).mp ok)
    case trans z =>
      match members : ps with
      | [] | [_] | _ :: _ :: _ :: _ => simp [verify,Conversion.rules,verifyList] at ok
      | [a,b] =>
        obtain ⟨first,second⟩ := (trans_iff ..).mp ok
        rw [under,trans_iff]
        exact ⟨under_valid c a first,under_valid c b second⟩
termination_by sizeOf p
decreasing_by
  all_goals subst_vars; simp_wf
  omega

def chain (z : Pattern) : Proof → Proof → Proof
  | .infer .refl [],q => q
  | p,.infer .refl [] => p
  | p,q => trans z p q

theorem is_refl (ok : verify E L (.conv x y) refl) : x = y := by
  by_contra no
  simp [verify,Conversion.rules,refl,no] at ok

theorem chained {z : Pattern} {p q : Proof}
    (first : verify E L (.conv x z) p) (last : verify E L (.conv z y) q) :
    verify E L (.conv x y) (chain z p q) := by
  unfold chain
  split
  · rw [is_refl first];exact last
  · rw [← is_refl last];exact first
  · exact (trans_iff ..).mpr ⟨first,last⟩

#print axioms under_valid
#print axioms chained

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying.Converting.Proof
