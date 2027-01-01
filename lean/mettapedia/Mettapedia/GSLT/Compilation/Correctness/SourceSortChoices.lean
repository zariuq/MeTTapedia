module

public import Mettapedia.GSLT.Compilation.Correctness.FormationChoices
public import Mettapedia.OSLF.MeTTaIL.PatternEnumeration

/-!
# Supplying the sorts omitted from a rule

A constructor or a declared relation can suggest a context for all
unannotated variables at once. These proposals are checked at each
reading, including the ones suggested by the source of a transition.
An independent enumeration supplies any other finite context. Thus
the position of a variable can guide the search without deciding
the sort of the other endpoint.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FormationChoices

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef SchemaSortInference
open TypedSourceContexts (missing accepts Context)
open scoped PatternEnumeration

open Parametric ModuleSource
open ParametricDecode (heads)
open SortEnumeration (Projects project project_sound project_complete sorts)
open Unification (solve Solves)

variable {l : LanguageDef.Source} (R : TypedOccurrenceReader.Reading l) (r : RewriteRule)

/-- Solve only the compulsory equations. In particular two known
endpoint sorts need not coincide. The left-to-right numbering of
the remaining variables is the order of the missing names. -/
def contextProblem (xs : List String) : LbnfDecode.Decode (problem R) := do
  let p ← TypedOccurrenceReader.written r
  let q ← ParametricImports.preparedRule (heads R.source.families) p.val
  SortInference.collectWith R.source.signature q xs

def assignments (q : problem R) (size n : Nat) :=
  project (sorts R.source.families [] n) q.constraints (solve q.constraints) (List.range size)

theorem assignments_iff (q : problem R) (size n : Nat)
    (ts : TypedOccurrenceReader.SortChoices (heads R.source.families))
    (available : ∀ t ∈ ts, t ∈ sorts R.source.families [] n) :
    ts ∈ assignments R q size n ↔
      ∃ σ, Solves σ q.constraints ∧ Projects σ (List.range size) ts :=
  ⟨project_sound _,fun ⟨_,ok,chosen⟩ => project_complete _ chosen ok available⟩

theorem assignments_eventually (q : problem R) (size : Nat)
    (ts : TypedOccurrenceReader.SortChoices (heads R.source.families)) :
    (∃ k, ∀ n ≥ k, ts ∈ assignments R q size n) ↔
      ∃ σ, Solves σ q.constraints ∧ Projects σ (List.range size) ts := by
  constructor
  · rintro ⟨k,atLevel⟩
    exact project_sound _ (atLevel k le_rfl)
  · intro solved
    obtain ⟨k,all⟩ := SortEnumeration.together
      (xs := ts) (P := fun t n => t ∈ sorts R.source.families [] n)
      (fun t _ => SortEnumeration.sorts_eventually _ _ t)
    exact ⟨k,fun n le => (assignments_iff R q size n ts (all n le)).mpr solved⟩

def inferred (xs : List String) (n : Nat) : List Context :=
  let named := CoreReduction.bindNamesRule r
  let s := Schema.ofRule named
  let attempts := readings l (signatureSorts R.relations) s (ruleCandidates l named)
  let suggested := attempts.map (·.drop s.typeContext.length)
  match contextProblem R r xs with
  | .error _ => suggested
  | .ok q => suggested ++ (assignments R q xs.length n).filterMap fun ts =>
    (ts.mapM fun (t : Ty (heads R.source.families) (Parameter [])) =>
      t.expr.toTypeExpr?).map (xs.zip ·)

/-- The enumeration uses the written order of the missing names. A
witness need only supply their types. -/
def proposals (n : Nat) : List Context :=
  let xs := missing (schema r)
  if xs.isEmpty then [[]] else
    (inferred R r xs n ++
      (PatternEnumeration.initial (List TypeExpr) n).map (xs.zip ·)).eraseDups

private theorem pair_slots (δ : Context) :
    (δ.map Prod.fst).zip (δ.map Prod.snd) = δ := by
  induction δ with
  | nil => rfl
  | cons p xs ih => simp [ih]

theorem proposals_eventually {δ : Context} (ok : accepts l (schema r) δ) :
    ∃ k, ∀ n ≥ k, δ ∈ proposals R r n := by
  have order := ((TypedSourceContexts.accepts_iff ..).mp ok).1.2
  refine ⟨Encodable.encode (δ.map Prod.snd),fun n enough => ?_⟩
  unfold proposals
  dsimp only
  split
  · rename_i h
    have empty := order.trans (List.isEmpty_iff.mp h)
    simpa using List.map_eq_nil_iff.mp empty
  · rw [List.mem_eraseDups]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨_,PatternEnumeration.covered _ enough,
      by rw [← order]; exact pair_slots δ⟩)

#print axioms assignments_eventually
#print axioms proposals_eventually

end Mettapedia.GSLT.Compilation.Correctness.FormationChoices
