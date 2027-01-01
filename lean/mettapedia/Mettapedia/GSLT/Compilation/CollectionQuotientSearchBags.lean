module

public import Mettapedia.GSLT.Compilation.RepresentativeSearch
public import Mettapedia.GSLT.Core.MultiRewrite.Comm
public import Mettapedia.GSLT.LanguageDef.BagNormalFormEquivalence
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Data.Multiset.AddSub

import all Mettapedia.GSLT.Compilation.RepresentativeSearch
import all Mettapedia.GSLT.Core.MultiRewrite.Comm
import all Mettapedia.GSLT.LanguageDef.BagNormalFormEquivalence
import all Mathlib.Data.Multiset.Sort
import all Mathlib.Data.Multiset.AddSub
import all Mettapedia.GSLT.Core.GSLT
import all Mettapedia.GSLT.LanguageDef.CanonicalSection
import all Mettapedia.GSLT.LanguageDef.TierLattice
import all Mettapedia.GSLT.Core.MultiRewrite
import all Mettapedia.GSLT.LanguageDef.BagNormalFormSection
import all Mettapedia.GSLT.LanguageDef.ContextSupport
import all Mettapedia.GSLT.LanguageDef.SemanticCategory
import all Mettapedia.GSLT.LanguageDef.VerificationTiers
import all Mettapedia.OSLF.Framework.GSLTTypeSynthesis
import all Mettapedia.GSLT.Core.NonFactorization
import all Mettapedia.GSLT.LanguageDef.BagNormalFormTyping
import all Mettapedia.GSLT.LanguageDef.Interaction.Freeness
import all Init.Core
import all Init.Prelude
import all Init.WF
import all Init.SizeOf
import all Init.WFTactics
import all Init.Data.Nat.Basic
import all Init.Data.Nat.Div.Basic
import all Init.Data.Nat.Lemmas
import all Init.Data.List.Basic
import all Init.Data.List.Impl
import all Init.Data.List.TakeDrop
import all Init.Data.List.Sort.Basic
import all Init.Data.List.Sort.Impl
import all Init.Data.String.Basic
import all Init.Data.String.Legacy
import all Init.Data.String.Decode
import all Init.Data.String.Slice
import all Init.Data.String.Search
import all Init.Data.String.Pattern.String
import all Init.Data.ByteArray.Basic
import all Init.Data.Option.Basic
import all Init.Data.Bool

import all Mathlib.Data.Nat.Pairing
import all Mathlib.Data.List.Sort

@[expose] public section

/-! # Labelled search for the permutation laws of a ground bag

Each label selects its finite inventory of input and output bags. A
firing consumes the advertised multiplicities and retains the residual
bag. Sorting represents the permutation quotient of the existing
commutative multi-rewrite theory. Each enabled label has its own
successor enumeration, including labels that restore the input bag.
For abstract quotient traces, `ComputationQuotient.Split.trace_exact_iff_lifts`
characterizes representative lifting. Here the finite enumeration and
its residual computation come from the ground rules themselves.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.CollectionQuotientSearch.Bags

open MultiRewrite.Comm RepresentativeSearch

variable {A : Type*} [LinearOrder A]

abbrev Rules (A : Type*) := List (Multiset A × Multiset A)

abbrev reactions (rules : Rules A) : CommRewriteTheory where
  Term := A
  rewrites inputs outputs := ((inputs : Multiset A), (outputs : Multiset A)) ∈ rules
  resp_perm p q member := by
    rwa [← Multiset.coe_eq_coe.mpr p, ← Multiset.coe_eq_coe.mpr q]

abbrev system (rules : Rules A) := (reactions rules).toGSLT

def sorted (rules : Rules A) : LanguageDef.ComputableSetoidSection (List A) (system rules).equations where
  normalize xs := (xs : Multiset A).sort
  equivalent xs := Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _)
  complete p := congrArg (fun xs : Multiset A => xs.sort) (Multiset.coe_eq_coe.mpr p)

/-- Characterize the existing window step by its consumed bag,
unchanged residual and produced bag. -/
theorem step_iff (rules : Rules A) (source target : List A) :
    (system rules).Step source target ↔
      ∃ row ∈ rules, row.1 ≠ 0 ∧ row.1 ≤ (source : Multiset A) ∧
        (target : Multiset A) = row.2 + ((source : Multiset A) - row.1) := by
  constructor
  · rintro ⟨ins, outs, rest, rule, before, after, uses⟩
    have src := Multiset.coe_eq_coe.mpr before
    have tgt := Multiset.coe_eq_coe.mpr after
    rw [← Multiset.coe_add] at src tgt
    refine ⟨(ins, outs), rule, ?_, src ▸ Multiset.le_add_right _ _, ?_⟩
    · simpa using uses
    · change (target : Multiset A) = (outs : Multiset A) + ((source : Multiset A) - (ins : Multiset A))
      rw [src, add_tsub_cancel_left]
      exact tgt
  · rintro ⟨⟨ins, outs⟩, rule, uses, enabled, result⟩
    let rest := (source : Multiset A) - ins
    refine ⟨ins.sort, outs.sort, rest.sort, ?_, ?_, ?_, ?_⟩
    · change ((↑ins.sort : Multiset A), (↑outs.sort : Multiset A)) ∈ rules
      simpa only [Multiset.sort_eq] using rule
    · apply Multiset.coe_eq_coe.mp
      rw [← Multiset.coe_add, Multiset.sort_eq, Multiset.sort_eq, add_comm]
      exact (tsub_add_cancel_of_le enabled).symm
    · apply Multiset.coe_eq_coe.mp
      simpa only [← Multiset.coe_add, Multiset.sort_eq] using result
    · intro empty
      apply uses
      simpa using congrArg (fun xs : List A => (xs : Multiset A)) empty

def next (rules : Rules A) (xs : List A) : List (List A) :=
  rules.filterMap fun row =>
    if row.1 ≠ 0 ∧ row.1 ≤ (xs : Multiset A) then some ((row.2 + ((xs : Multiset A) - row.1)).sort)
    else none

theorem mem_next (rules : Rules A) (xs ys : List A) :
    ys ∈ next rules xs ↔ ∃ row ∈ rules, row.1 ≠ 0 ∧ row.1 ≤ (xs : Multiset A) ∧
      (row.2 + ((xs : Multiset A) - row.1)).sort = ys := by
  classical
  simp only [next, List.mem_filterMap]
  constructor
  · rintro ⟨row, listed, result⟩
    split at result
    · exact ⟨row, listed, ‹_ ∧ _›.1, ‹_ ∧ _›.2, Option.some.inj result⟩
    · contradiction
  · rintro ⟨row, listed, consumes, fits, rfl⟩
    exact ⟨row, listed, ite_eq_left ⟨consumes, fits⟩⟩

/-- Coverage for the named inventory, retaining multiplicity and every enabled self-edge. -/
theorem covers (rules : Rules A) :
    CoversClasses (S := system rules) (sorted rules) (next rules) where
  sound x y member := by
    obtain ⟨row, listed, uses, fits, rfl⟩ := (mem_next rules _ _).mp member
    exact (step_iff rules _ _).mpr ⟨row, listed, uses, fits, Multiset.sort_eq _ _⟩
  covers x y step := by
    change List A at x y
    obtain ⟨row, listed, uses, fits, result⟩ := (step_iff rules _ _).mp step
    let produced := row.2 + ((x : Multiset A) - row.1)
    refine ⟨produced.sort, (mem_next rules _ _).mpr ⟨row, listed, uses, fits, rfl⟩, ?_⟩
    change ((produced.sort : List A) : Multiset A).sort = (y : Multiset A).sort
    rw [Multiset.sort_eq, result]

variable {Label : Type*}

/-- Fire the complete word of labels, including repeated and
class-internal firings, in the original commutative theories. -/
inductive Run (inventory : Label → Rules A) : List Label → List A → List A → Prop
  | nil (s) : Run inventory [] s s
  | cons {label rest s t u} : (system (inventory label)).Step s t →
      Run inventory rest t u → Run inventory (label :: rest) s u

def endpoints (inventory : Label → Rules A) : List Label → List A → List (List A)
  | [], xs => [(xs : Multiset A).sort]
  | label :: rest, xs =>
    ((next (inventory label) xs).flatMap (endpoints inventory rest)).eraseDups

theorem endpoints_perm (inventory : Label → Rules A) (word : List Label)
    {s t : List A} (eq : s.Perm t) : endpoints inventory word s = endpoints inventory word t := by
  cases word <;> simp only [endpoints, next, Multiset.coe_eq_coe.mpr eq]

/-- Reading endpoints at their class preserves the whole word of rule
labels. A repeated endpoint may be removed after a given word. -/
theorem endpoints_iff (inventory : Label → Rules A) (word : List Label) (s output : List A) :
    output ∈ endpoints inventory word s ↔
      ∃ t, Run inventory word s t ∧ (t : Multiset A).sort = output := by
  induction word generalizing s output with
  | nil =>
    simp only [endpoints, List.mem_singleton]
    constructor
    · intro eq; exact ⟨s, .nil s, eq.symm⟩
    · rintro ⟨t, run, eq⟩; cases run; exact eq.symm
  | cons label rest ih =>
    simp only [endpoints, List.mem_eraseDups, List.mem_flatMap]
    constructor
    · rintro ⟨u, member, child⟩
      obtain ⟨t, run, eq⟩ := (ih _ _).mp child
      exact ⟨t, .cons ((covers _).sound _ _ member) run, eq⟩
    · rintro ⟨t, run, eq⟩
      cases run with
      | @cons _ _ _ u _ edge tail =>
        obtain ⟨v, member, same⟩ := (covers (inventory label)).covers _ _ edge
        refine ⟨v, member, ?_⟩
        rw [endpoints_perm inventory rest (((sorted (inventory label)).equivalent_iff_normalize_eq v u).mpr same)]
        exact (ih _ _).mpr ⟨t, tail, eq⟩

private inductive ExampleLabel where | keep | move

private def table : ExampleLabel → Rules Nat
  | .keep => [({1}, {1})]
  | .move => [({1, 1}, {2})]

example : endpoints table [.keep, .move] [1, 1] = [[2]] := by
  simp [endpoints, next, table]
  rfl
example : endpoints table [.move, .keep] [1, 1] = [] := by decide +kernel
example : endpoints table [.move] [1] = [] := by decide +kernel

section Authored

open Mettapedia.OSLF.MeTTaIL.Syntax Mettapedia.OSLF.MeTTaIL.ContextualStep
open LanguageDef.BagNormalForm LanguageDef.WellSorted LanguageDef.EquationSemantics
open Mettapedia.OSLF.MeTTaIL.PatternCode (patternCode patternCode_injective)

local instance : LinearOrder Pattern := LinearOrder.lift' patternCode patternCode_injective

/-- Ground bag actions read the components of an authored value. A
family meeting the declared bare-bag discipline has a complete
component-multiset invariant for its source equations. -/
def components (unit : String) (p : Pattern) :=
  bagContents unit [normalForm (some unit) p]

theorem authored_equations_preserve_search {language : LanguageDef.Source} {bag : GrammarRule} {unit : String}
    (laws : BareBagTheory language bag (some unit)) (base : BasePremiseEvaluator)
    {free : FreeTypeContext} {bound : List TypeExpr} {type : TypeExpr} {s t : Pattern}
    (hs : Admissible language free bound type s) (ht : Admissible language free bound type t)
    (sort : collectionFree type = true) (eq : EquationEquiv base language s t)
    (inventory : Label → Rules Pattern) (word : List Label) :
    endpoints inventory word (components unit s) = endpoints inventory word (components unit t) :=
  endpoints_perm inventory word (Multiset.coe_eq_coe.mp
    ((equationEquiv_iff_componentMultiset_eq laws base hs ht sort).mp eq))

/-- On this subtheory the representative search returns a term's
component class exactly when the whole labelled reaction sequence
reaches that multiset. This statement concerns ground component actions;
an action that inspects a syntactic context needs a separate lifting law. -/
theorem component_endpoint_iff (unit : String) (inventory : Label → Rules Pattern)
    (word : List Label) (s t : Pattern) :
    (componentMultiset unit t).sort ∈ endpoints inventory word (components unit s) ↔
      ∃ result, Run inventory word (components unit s) result ∧ result.Perm (components unit t) := by
  rw [endpoints_iff]
  constructor
  · rintro ⟨result, run, eq⟩
    have bags := congrArg (fun xs : List Pattern => (xs : Multiset Pattern)) eq
    simp only [Multiset.sort_eq] at bags
    exact ⟨result, run, Multiset.coe_eq_coe.mp bags⟩
  · rintro ⟨result, run, perm⟩
    exact ⟨result, run, congrArg (fun xs : Multiset Pattern => xs.sort) (Multiset.coe_eq_coe.mpr perm)⟩

end Authored

end Mettapedia.GSLT.Compilation.CollectionQuotientSearch.Bags
