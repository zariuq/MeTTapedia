module

public import Mettapedia.GSLT.Compilation.AnswerSearch.ScopedExecution

/-!
# Number of rows and number of proofs are independent

The identity example completes for all questions. Its answers are
the matching local assumptions, the supplied facts, and exactly one
additional result for the closed identity term. In particular four
fixed PeTTa equations realize arbitrarily many independent proofs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.Scoped.Identity

open Mettapedia.Languages.MeTTa.PeTTa
open CompletedEquations PeTTaExecution
open Hosting.Premises
open ModedInferences
open Mettapedia.GSLT.Compilation.AnswerSearch.Stream

variable (f : Provider)

def conclusions (q : Q) : List T :=
  Dictionary.values ((page f).inputs q) ++ if identity = q.input then [base] else []

theorem premise_result (q : Q) :
    ((page f).equations tests).runs .written (below q) (.done [base]) := by
  rw [Equations.unfold_at _ .written (below q),Page.split_definition,code]
  have no : identity ≠ (below q).input := by intro e;cases e
  have one : Dictionary.values ((page f).inputs (below q)) = [base] := by
    unfold Dictionary.values Page.inputs
    simp only [page,f.local_scope]
    rfl
  rw [ite_eq_right no,one]
  exact Or.inl ⟨[base],[],Or.inr rfl,Or.inr rfl,rfl⟩

theorem completed (q : Q) :
    ((page f).equations tests).runs .written q (.done (conclusions f q)) := by
  rw [Equations.unfold_at _ .written q,Page.split_definition,conclusions]
  apply Dictionary.expanded_done
  rw [code]
  split
  · have h := premise_result f q
    refine Or.inl ⟨[base],[],?_,Or.inr rfl,rfl⟩
    exact Search.bind_done.mpr
      ⟨[base],Or.inr h,[base],[],by simp [Code.eval,Search.start,Search.exactList],rfl,rfl⟩
  · exact Or.inr rfl

theorem exact_answers (q : Q) (w z : World) (b : Multiset T) :
    ReturnsBag (layout f) concrete (.inr q) w b z ↔
      (conclusions f q : Multiset T) = b ∧ w = z := by
  rw [all_calls,← (page f).definition_eq tests,← compile_iff]
  apply and_congr_left'
  constructor
  · rintro ⟨xs,g,rfl⟩
    rw [unique_end _ _ (completed f q) g]
  · rintro rfl
    exact ⟨_,completed f q,rfl⟩

def noFacts : Provider where
  rows _ := []
  distinct _ := List.nodup_nil
  local_scope _ := rfl

def repeated (n : Nat) : Q := ⟨[],List.replicate n ⟨⟨identity,base⟩,0⟩,identity⟩

theorem multiplicity (n : Nat) :
    conclusions noFacts (repeated n) = List.replicate (n+1) base := by
  have entries : Dictionary.values ((page noFacts).inputs (repeated n)) = List.replicate n base := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have e : Dictionary.values ((page noFacts).inputs (repeated (n+1))) =
          base :: Dictionary.values ((page noFacts).inputs (repeated n)) := by
        unfold Dictionary.values Page.inputs
        simp only [page,noFacts,repeated,List.replicate_succ]
        rfl
      rw [e,ih,List.replicate_succ]
  rw [conclusions,entries,ite_eq_left (show identity = (repeated n).input from rfl)]
  exact (List.replicate_add n 1 base).symm

/-- No bound on `n` is used in the program, its four patterns, or
its encoding. The proofs are counted by the source rule addresses. -/
theorem arbitrary_size (n : Nat) (w : World) :
    concrete.equations.length = 4 ∧
    ReturnsBag (layout noFacts) concrete (.inr (repeated n)) w (Multiset.replicate (n+1) base) w ∧
    Nat.card {t // CallReturn.Evaluation (ModedInferences.program syntaxPage (page noFacts).supplies)
      (.call (repeated n)) base t} = n+1 := by
  have done : ReturnsBag (layout noFacts) concrete (.inr (repeated n))
      w (Multiset.replicate (n+1) base) w :=
    (exact_answers ..).mpr ⟨by rw [multiplicity];rfl,rfl⟩
  refine ⟨four,done,?_⟩
  rw [← (answer_count _ done base).2.2]
  simp

/-- Reusing the rule on an unrelated input cannot leak the fresh
declaration out of its lexical context. -/
theorem no_leak (w : World) :
    ReturnsBag (layout noFacts) concrete (.inr ⟨[],[],.idx 0⟩) w 0 w :=
  (exact_answers ..).mpr ⟨rfl,rfl⟩

end Mettapedia.GSLT.Compilation.AnswerSearch.Scoped.Identity
