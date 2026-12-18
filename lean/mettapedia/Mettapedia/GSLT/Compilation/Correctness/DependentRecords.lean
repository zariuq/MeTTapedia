module

public import Mettapedia.GSLT.Compilation.Correctness.DependentReplay

/-!
# Shared dependent proofs

A later proof may cite any earlier answer. The stored request retains
its scope and hypotheses and its arguments in declaration order. The
verification theorem is independent of the order selected by a caller.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments

open Mettapedia.GSLT.LanguageDef
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open DependentFormation (Answers)
open DependentFormation.Standard (decoder choices Evidence)
open FormationSensitiveRuleSignature (judgment)
open ModuleSource.JudgmentTelescopes (Header Rule)
open DependentSignatures (Profile)

variable {n m : Nat}

open Hosting.Premises
open ReturnReplay (Results)

variable (L : Language)

abbrev Book := Results (Request L.judgments) Unit

def store (book : Book L) (q : Request L.judgments) (log : Record L) : Option (Book L) :=
  if review L book q log then some (book.push (q,())) else none

theorem stored {book next : Book L} {q : Request L.judgments} {log : Record L}
    (valid : book.Valid (machine L))
    (ok : store L book q log = some next) :
    next.Valid (machine L) ∧ Derives L q ∧ next[book.size]? = some (q,()) := by
  unfold store at ok
  split at ok
  · rename_i h
    obtain rfl := Option.some.inj ok
    have d := (review_iff L valid q).mp ⟨log,h⟩
    have available := ((machine L).leastModel_iff_derivable q ()).mp ((answer_iff L q).mpr d)
    exact ⟨valid.push available,d,by simp⟩
  · contradiction


abbrev Submission := Request L.judgments × Record L

/-- All addresses begin in the empty book. A citation can use exactly
the successful preceding entries in this submission. -/
def submit (formation : Receipts L.declarations) (entries : List (Submission L)) :
    Option (Book L) := do
  guard (replay L.entry L.declarations formation)
  entries.foldlM (fun book pair => store L book pair.1 pair.2) #[]

theorem sequence_ok {initial final : Book L} {entries : List (Submission L)}
    (valid : initial.Valid (machine L))
    (ok : entries.foldlM (fun book pair => store L book pair.1 pair.2) initial = some final) :
    final.Valid (machine L) ∧ final.toList = initial.toList ++ entries.map (fun x => (x.1,())) ∧
      ∀ pair ∈ entries, Derives L pair.1 := by
  induction entries generalizing initial with
  | nil =>
    cases ok
    exact ⟨valid,by simp,by simp⟩
  | cons pair rest ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨next,h,done⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨licensed,proof,_⟩ := stored L valid h
    obtain ⟨last,order,all⟩ := ih licensed done
    unfold store at h
    split at h
    · obtain rfl := Option.some.inj h
      exact ⟨last,by simpa using order,List.forall_mem_cons.mpr ⟨proof,all⟩⟩
    · contradiction

theorem submitted {formation : Receipts L.declarations} {entries : List (Submission L)} {book}
    (ok : submit L formation entries = some book) :
    Formed L ∧ book.Valid (machine L) ∧ book.toList = entries.map (fun x => (x.1,())) ∧
      ∀ pair ∈ entries, Derives L pair.1 := by
  obtain ⟨_,checked,run⟩ := Option.bind_eq_some_iff.mp ok
  have formed : Formed L := by
    apply (verified L).mp
    refine ⟨formation,?_⟩
    simpa [guard] using checked
  have empty : Results.Valid (machine L) #[] := by
    intro i r v h
    simp at h
  obtain ⟨verified,ordered,all⟩ := sequence_ok L empty run
  exact ⟨formed,verified,by simpa using ordered,all⟩

/-- An observation selects positions in the submitted declaration.
Repeating a position is valid and does not change the question. -/
def observe (q : Request L.judgments)
    (indices : List (Fin (L.judgments.get q.goal.index).count)) : List (Term q.depth) :=
  indices.map fun i => q.goal.values i.rev

theorem observe_all (q : Request L.judgments) :
    observe L q (List.finRange _) = forward q.goal.values := by
  simp [observe,forward,List.ofFn_eq_map]

theorem observe_append (q : Request L.judgments) (xs ys) :
    observe L q (xs ++ ys) = observe L q xs ++ observe L q ys := List.map_append

/-- A client may supply a rule position directly. Arguments are still
checked against the telescope belonging to that exact position. -/
def proposeAt (fuel : Nat) (i : Index L) (Γ : Context n)
    (hs : List (Call L.judgments n)) (args : List (Term n)) : Option (Ticket L) := do
  let σ ← vector (atIndex L i).size args
  suggest L fuel (.rule i Γ hs σ)

/-- Searching by name returns every successful position with that
name. Failure to find a certificate at this allowance gives no negative
answer. -/
def named (fuel : Nat) (label : String) (Γ : Context n)
    (hs : List (Call L.judgments n)) (args : List (Term n)) : List (Ticket L) :=
  (List.finRange L.instructions.length).filterMap fun i =>
    if (atIndex L i).label == label then proposeAt L fuel i Γ hs args else none

theorem named_iff (fuel : Nat) (label : String) (Γ : Context n)
    (hs : List (Call L.judgments n)) (args : List (Term n)) (ticket : Ticket L) :
    ticket ∈ named L fuel label Γ hs args ↔ ∃ i, (atIndex L i).label = label ∧
        proposeAt L fuel i Γ hs args = some ticket := by
  simp only [named,List.mem_filterMap,List.mem_finRange,true_and,beq_iff_eq]
  apply exists_congr
  intro i
  split <;> simp_all

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments

#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.stored
