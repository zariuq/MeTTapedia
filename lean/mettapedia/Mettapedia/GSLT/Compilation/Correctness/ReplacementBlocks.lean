module

public import Mettapedia.GSLT.Compilation.Correctness.ReplacementCarriers

/-!
# Sequential interpretation of authored replacement blocks

A block yields one operation interpretation per declaration. Later
expressions see earlier changes of vocabulary. Raw expression
interpretation commutes with substitution. Typed uses include the
representation chosen by each intermediate grammar.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations

open Mettapedia.OSLF.MeTTaIL Syntax
open ContextSubstitution (Assignment substitute)
open LanguageDef.ModuleSource LanguageDef.WellSorted
open LanguageDef.ModuleSource.ReplacementTransport (TermLabelsCoherent)
open Control.OperatorTemplates (term substitution)

def block (value : Value) : List Replacement → Option (Value × List Operation)
  | [] => some (value,[])
  | row :: rows => do
    let (next,image) ← interpret value row
    let (result,images) ← block next rows
    return (result,image :: images)

def expression (ops : List Operation) (x : Pattern) :=
  ops.foldl (fun t op => term op.action t) x

def transfer (ops : List Operation) (x : Pattern) :=
  ops.foldl (fun t op => op.apply t) x

theorem raw_substitution (ops : List Operation) (σ : Assignment) (x : Pattern) :
    expression ops (substitute σ x) = substitute (expression ops ∘ σ) (expression ops x) := by
  induction ops generalizing x σ with
  | nil => rfl
  | cons op rest ih =>
    change expression rest (term op.action (substitute σ x)) = _
    rw [substitution,ih]
    rfl

theorem appended (first second : List Operation) (x : Pattern) :
    expression (first ++ second) x = expression second (expression first x) ∧
    transfer (first ++ second) x = transfer second (transfer first x) := by
  simp [expression,transfer,List.foldl_append]

theorem elaborate_of_interpret {v r : Value} {row : Replacement} {op : Operation}
    (seen : interpret v row = some (r,op)) : elaborateReplacement v row = .ok r := by
  unfold interpret at seen
  cases h : elaborateReplacement v row with
  | error bad => rw [h] at seen; contradiction
  | ok result =>
    rw [h] at seen
    simp only [Except.toOption,Option.bind_eq_bind,Option.bind_some] at seen
    obtain ⟨i,_,readItem⟩ := Option.bind_eq_some_iff.mp seen
    split at readItem
    · obtain ⟨_,_,known⟩ := Option.bind_eq_some_iff.mp readItem
      obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp known
      cases eq
      rfl
    · contradiction

theorem accepted {v r : Value} {rows : List Replacement} {ops : List Operation}
    (success : block v rows = some (r,ops)) :
    rows.foldlM elaborateReplacement v = .ok r ∧ ops.length = rows.length := by
  induction rows generalizing v ops with
  | nil => cases success; exact ⟨rfl,rfl⟩
  | cons row rows ih =>
    rw [block] at success
    obtain ⟨⟨next,op⟩,seen,rest⟩ := Option.bind_eq_some_iff.mp success
    obtain ⟨⟨last,images⟩,read,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    obtain ⟨finished,len⟩ := ih read
    rw [List.foldlM_cons,elaborate_of_interpret seen]
    exact ⟨finished,congrArg Nat.succ len⟩

theorem supplied {v r : Value} (rows : List Replacement)
    (coherent : TermLabelsCoherent v) (valid : LanguageDef.ModuleAlgebra.Valid v.entries.toFinset)
    (ok : rows.foldlM elaborateReplacement v = .ok r) (name : String) :
    ∃ ops, block v rows = some (r,ops) ∧
      ∀ {F Γ x a}, HasType (flattenRaw name v) F Γ x a →
        HasType (flattenRaw name r) F Γ (transfer ops x) a := by
  induction rows generalizing v with
  | nil =>
    have same : v = r := Except.ok.inj ok
    subst r
    exact ⟨[],rfl,fun typed => typed⟩
  | cons row rows ih =>
    rw [List.foldlM_cons] at ok
    cases first : elaborateReplacement v row with
    | error bad => rw [first] at ok; contradiction
    | ok next =>
      rw [first] at ok
      obtain ⟨old,i,label,parsed,signature⟩ := issued first coherent valid name name
      obtain ⟨items,_⟩ := i.compatible first valid label signature
      obtain ⟨agree,checked⟩ := i.accepted_value coherent items
      have carrier := i.determined signature (i.unique_after coherent items name)
      obtain ⟨ops,rest,send⟩ := ih agree checked ok
      refine ⟨i.operation next :: ops,by simp [block,parsed,rest],?_⟩
      intro F Γ x a typed
      change HasType _ _ _ (transfer ops ((i.operation next).apply x)) _
      rw [i.operation_apply next name]
      exact send (i.preserves signature carrier typed)

theorem block_iff (inst : ℕ) {v r : Value} (rows : List Replacement)
    (coherent : TermLabelsCoherent v) (valid : LanguageDef.ModuleAlgebra.Valid v.entries.toFinset)
    (name : String) :
    applyBlock inst v (.replacements rows) = .ok r ↔
      ∃ ops, block v rows = some (r,ops) ∧ ops.length = rows.length ∧
        ∀ {F Γ x a}, HasType (flattenRaw name v) F Γ x a →
          HasType (flattenRaw name r) F Γ (transfer ops x) a := by
  constructor
  · intro ok
    obtain ⟨ops,seen,typed⟩ := supplied rows coherent valid ok name
    exact ⟨ops,seen,(accepted seen).2,typed⟩
  · rintro ⟨_,seen,_⟩
    exact (accepted seen).1

#print axioms raw_substitution
#print axioms block_iff

end Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations
