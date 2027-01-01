module

public import Mettapedia.GSLT.Compilation.Correctness.StaticRequests
public import Mettapedia.GSLT.Compilation.Correctness.TypedOccurrences
public import Mettapedia.GSLT.Compilation.Correctness.FieldDepth
public import Mettapedia.GSLT.Compilation.Correctness.ObjectScopes

/-!
# Formation of a fixed request in its caller

A call known before matching still needs a term of its input sort. For
an operation with a declared telescope the fields are determined without
guessing this sort. A conflict at one of these fields rules out every
result type in the same context.

An uninstantiated variable, an unopened local telescope or a quantified
body with no known member gives no such conclusion. Neither does a
failed attempt to generate a proof.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.RequestFormation

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Engine
open DependentJudgments
open TypedOccurrences.WithTyping (Port Ports)

variable {n : Nat} (e : DependentJudgments.Entry) (Γ : Context n)

/-- Recover the telescope from the operation itself. -/
def obligations : Pattern → Option (List Check)
  | .apply f xs => do
    let i ← Objects.head e f
    return (← Objects.application e Γ i xs).2
  | _ => none

theorem required {p a qs} (read : obligations e Γ p = some qs)
    (ok : Objects.Admissible e Γ p a) : Valid e qs := by
  obtain ⟨_,v,fields,located,typed,_⟩ := ok
  cases p <;> try contradiction
  obtain ⟨i,name,h⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨⟨y,cs⟩,formed,same⟩ := Option.bind_eq_some_iff.mp h
  simp only [Objects.read,name,formed,Option.some.injEq,Prod.mk.injEq] at located
  cases same
  exact located.2.symm ▸ typed

def locate {α β δ : Type} (ls : List α) (test : α → Option β) (tag : Nat → β → δ) :=
  ls.zipIdx.findSome? fun (x,i) => (test x).map (tag i)

private theorem located {α β δ : Type} (ls : List α) (test : α → Option β) (tag : Nat → β → δ) :
    (locate ls test tag).isSome ↔ ∃ x ∈ ls, (test x).isSome := by
  constructor
  · intro h
    obtain ⟨_,found⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨⟨x,i⟩,atPos,hit⟩ := List.exists_of_findSome?_eq_some found
    obtain ⟨v,read,_⟩ := Option.map_eq_some_iff.mp hit
    exact ⟨x,List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp atPos),
      Option.isSome_iff_exists.mpr ⟨v,read⟩⟩
  · rintro ⟨x,mem,seen⟩
    obtain ⟨i,atPos⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨v,read⟩ := Option.isSome_iff_exists.mp seen
    by_contra no
    have absent := List.findSome?_eq_none_iff.mp (Option.not_isSome_iff_eq_none.mp no) (x,i)
      (List.mk_mem_zipIdx_iff_getElem?.mpr atPos)
    simp [read] at absent

def mismatch (p : Pattern) : Option (List Nat) := do
  let qs ← obligations e Γ p
  locate qs (obstruction e) List.cons

def Incompatible (p : Pattern) :=
  ∃ qs, obligations e Γ p = some qs ∧ ∃ q ∈ qs, ∃ path, Conflict e q path

theorem mismatch_iff (p : Pattern) : (mismatch e Γ p).isSome ↔ Incompatible e Γ p := by
  cases h : obligations e Γ p with
  | none => simp [mismatch,Incompatible,h]
  | some qs => simp [mismatch,Incompatible,h,located,obstruction_iff]

theorem refutes {p} (bad : Incompatible e Γ p) (a : Term n) :
    ¬ Objects.Admissible e Γ p a := by
  obtain ⟨qs,seen,q,here,_,issue⟩ := bad
  exact fun ok => issue.refutes e (required e Γ seen ok q here)

def Required (f : Frame) (ps : List Premise) : Prop :=
  ∀ x, some x ∈ requests f ps → ∃ a : Term n, Objects.Admissible e Γ x a

variable {l : LanguageDef.Source} {S : TypedOccurrences.Sites l} {env : RelationEnv}
  (domain : Objects.Domain) {ts : List TypeExpr} (caller : Objects.parameters e Γ = some ts)

private theorem input {judge : TypedOccurrences.Typing} {ds a b s t w}
    (_step : TypedOccurrences.WithTyping.Trace env l S judge ds a b s w t) : judge ds s a := by
  cases _step; assumption

include caller in
theorem child {Ω f before p d w after x}
    (used : Port env l S (Objects.typing e Γ domain l) ts.reverse Ω f before p d w after)
    (source : fixed f p = some x) : ∃ a : Term n, Objects.Admissible e Γ x a := by
  cases used with
  | fresh | relation | each => simp [fixed,stepEndpoints] at source
  | call endpoints _ depth sent trace _ _ =>
    simp only [fixed,endpoints,bind,Option.bind_some] at source
    split at source
    · rename_i root
      have empty := List.length_eq_zero_iff.mp (depth.trans root)
      rw [root] at sent
      have same := ScopedPatterns.fixed_request source sent
      subst x
      rw [empty,List.nil_append] at trace
      obtain ⟨a,_,ok⟩ := (Objects.formable_iff e Γ domain caller _ _).mp (input trace).2
      exact ⟨a,ok⟩
    · contradiction

include caller in
theorem mandatory {f locals initial ps ds proofs final}
    (used : Ports env l S (Objects.typing e Γ domain l) ts.reverse f locals initial ps ds proofs final) :
    Required e Γ f ps := by
  induction ps generalizing f ds proofs initial with
  | nil => simp [Required,requests]
  | cons p ps ih =>
    cases used with
    | cons mid first _ tail =>
      intro x here
      rcases List.mem_cons.mp here with h|later
      · exact child e Γ domain caller first h.symm
      · exact ih tail x later

/-- A diagnostic records the precise port followed by its field path. -/
def diagnose (r : RewriteRule) : Option (Nat × List Nat) :=
  locate (requests (Inputs.schematic.start r) r.premises) (·.bind (mismatch e Γ)) Prod.mk

def IllFormed (r : RewriteRule) :=
  ∃ x, some x ∈ requests (Inputs.schematic.start r) r.premises ∧ Incompatible e Γ x

theorem diagnose_iff (r : RewriteRule) : (diagnose e Γ r).isSome ↔ IllFormed e Γ r := by
  rw [diagnose,located]
  constructor
  · rintro ⟨_|x,mem,seen⟩
    · contradiction
    · exact ⟨x,mem,(mismatch_iff e Γ x).mp seen⟩
  · rintro ⟨x,h,bad⟩
    exact ⟨some x,h,(mismatch_iff e Γ x).mpr bad⟩

theorem impossible {r error} (found : diagnose e Γ r = some error) :
    ¬ Required e Γ (Inputs.schematic.start r) r.premises := by
  obtain ⟨x,here,bad⟩ := (diagnose_iff e Γ r).mp (Option.isSome_iff_exists.mpr ⟨_,found⟩)
  intro ready
  obtain ⟨a,ok⟩ := ready x here
  exact refutes e Γ bad a ok

#print axioms diagnose_iff
#print axioms refutes
#print axioms mandatory
#print axioms impossible

end Mettapedia.GSLT.Compilation.Correctness.RequestFormation
