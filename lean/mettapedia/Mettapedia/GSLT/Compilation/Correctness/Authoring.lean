module

public import Mettapedia.GSLT.Compilation.Correctness.AuthoredDeclarationSearch
public import Mettapedia.GSLT.LanguageDef.LanguageSortInference

/-!
# Reading a declaration directly from a selected module

The authored syntax determines the argument sorts of the relation
names. When the remaining constraints suggest a complete tuple,
the reader checks every proposed occurrence, in the order of the
source. A missing proposal leaves the full family of alternatives
available for search.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)
open ModuleGrammar (Entry)
open AuthoredFormation (Signature Submission)

/-- Relation declarations required by the actual written applications. -/
def sourceSignature (e : Entry) : Decode (Signature e) := do
  let rels ← (LanguageSortInference.inferLanguageSignatures e.language []).mapError reprStr
  Selection.signature e (.source rels)

def declarationsFor (e : Entry) : Decode (Submission e) := do
  let s ← sourceSignature e
  AuthoredFormation.submit e s.proposals s.origin

def infer : Proposals := fun e => (declarationsFor e).toOption.toList

def resolve (e : Entry) : Decode Declaration := do
  let s ← declarationsFor e
  match received : s.issue with
  | .error msg => throw msg
  | .ok installation => return ⟨e,s,installation,received⟩

theorem accepted_iff (e : Entry) (d : Declaration) :
    resolve e = .ok d ↔ d ∈ declarations infer e := by
  unfold resolve declarations infer
  cases h : declarationsFor e with
  | error msg => simp [bind,Except.bind,Except.toOption]
  | ok s =>
    simp only [bind,Except.bind,Except.toOption,Option.toList_some,List.filterMap_cons]
    split
    · rename_i msg failed
      have absent : admit s = none := by
        unfold admit
        split
        · rfl
        · rename_i accepted
          rw [failed] at accepted
          contradiction
      rw [absent]
      simp
    · rename_i c known
      have selected : admit s = some ⟨e,s,c,known⟩ := Declaration.read ⟨e,s,c,known⟩
      rw [selected]
      simp [pure,Except.pure,eq_comm]

theorem resolved_iff (e : Entry) (d : Declaration) :
    resolve e = .ok d ↔ d.source = e ∧ declarationsFor d.source = .ok d.submitted := by
  rw [accepted_iff,declarations_iff]
  unfold infer
  cases declarationsFor d.source <;> simp [Except.toOption,eq_comm]

def sourceSignatures : Signatures := fun e => (sourceSignature e).toOption.toList

theorem signature_at {e : Entry} {s : Submission e} (submitted : s ∈ infer e) :
    s.signature ∈ sourceSignatures e := by
  unfold infer declarationsFor at submitted
  unfold sourceSignatures
  cases known : sourceSignature e with
  | error msg => simp [known,bind,Except.bind,Except.toOption] at submitted
  | ok ctx =>
    simp only [known,AuthoredFormation.submit,bind,Except.bind] at submitted
    split at submitted
    · simp [Except.toOption] at submitted
    · rename_i result checked
      simp only [Except.toOption,pure,Except.pure,Option.toList_some,List.mem_singleton] at submitted ⊢
      subst s
      rfl

/-- A direct proposal admitted by the receiver is also found by
the exhaustive search. The same program persists at larger levels. -/
theorem included {env spec files policy t} (issued : Compiled env spec files policy infer t) :
    ∃ n, ∀ k ≥ n, ∃ batch, atLevel sourceSignatures env spec files policy k = some batch ∧
      t ∈ batch := by
  obtain ⟨parsed,sent,rules⟩ := (compiled_iff _ _ _ _ _ _).mp issued
  exact cofinal _ _ _ _ _ ⟨parsed,signature_at sent,rules⟩

end Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation

#print axioms Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation.accepted_iff
#print axioms Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation.included
