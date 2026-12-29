module

public import Mettapedia.GSLT.Compilation.AnswerSearch.Calls
public import Mettapedia.GSLT.Compilation.DeclaredHornReading
public import Mettapedia.Logic.LP.ProtectedTargetMatching

/-!
# Canonical moded Horn clauses as answer-producing equations

This is the already first-order Horn sublanguage. The higher-order
translation uses signature-indexed ABTs separately. A match retains
the caller's variables as rigid data. Every answer is matched jointly
with the earlier inputs and replies, so aliases across premises are
preserved. Premise inputs are computed only after their variables are
known. External tests look up a single instantiated fact.

The joint matching representation is chosen for the proof. A solver
may keep the accumulated bindings instead. The theorem below reads
the result against the authored signature and its independent least
model. No finite precomputed set of instances is needed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.ModedHorn

open Mettapedia.Logic.LP (Term Atom Subst)
open Mettapedia.Logic.LP.ProtectedTargetMatching
open Mettapedia.GSLT.Parsing
open CanonicalHornModule
open CanonicalHornSemantics
open ModedRuleModule (CallRow BodyLiteral literalHolds)
open Hosting.Premises.CallReturn (Answers)

variable {L : Type}

def join (s t : Datum L) : Datum L := pack (.outputs 2) ![s,t]

theorem join_eq (a b s t : Datum L) (θ : Subst (Signature L)) :
    θ.applyTerm (join a b) = join s t ↔ θ.applyTerm a = s ∧ θ.applyTerm b = t := by
  constructor
  · intro h
    have e : (fun i : Fin 2 => θ.applyTerm (![a,b] i)) = ![s,t] := eq_of_heq (Term.app.inj h).2
    exact ⟨congrFun e 0,congrFun e 1⟩
  · rintro ⟨h,g⟩
    have e : (fun i : Fin 2 => θ.applyTerm (![a,b] i)) = ![s,t] := by
      funext i
      fin_cases i
      · exact h
      · exact g
    exact congrArg (fun args : Fin 2 → Datum L => pack (.outputs 2) args) e

theorem join_vars (a b : Datum L) : (join a b).freeVars = a.freeVars ∪ b.freeVars := by
  ext n
  simp only [join,pack,Term.freeVars,Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_union]
  constructor
  · rintro ⟨i,h⟩
    change Fin 2 at i
    fin_cases i
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h|h)
    · exact ⟨(0 : Fin 2),h⟩
    · exact ⟨(1 : Fin 2),h⟩

private theorem agrees {p t : Datum L} {θ σ : Subst (Signature L)}
    (same : θ.applyTerm p = σ.applyTerm p) (inside : t.freeVars ⊆ p.freeVars) :
    θ.applyTerm t = σ.applyTerm t := by
  apply Mettapedia.Logic.LP.Narrowing.Subst.applyTerm_congr
  exact fun n mem => Mettapedia.Logic.LP.DirectionalMatching.images_equal_of_term_equal
    same n (inside mem)

private theorem test_agrees {p : Datum L} {a : Atom (Signature L)} {θ σ : Subst (Signature L)}
    (same : θ.applyTerm p = σ.applyTerm p) (inside : a.freeVars ⊆ p.freeVars) :
    θ.applyAtom a = σ.applyAtom a := by
  unfold Subst.applyAtom
  congr 1
  funext i
  apply agrees same
  exact fun _ h => inside (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,h⟩)

variable [DecidableEq L] (facts : Set (Atom (Signature L))) [DecidablePred (· ∈ facts)]

def lower (out : Datum L) :
    List (BodyLiteral (Signature L)) → Datum L → Datum L → Clause (Datum L) (Datum L)
  | [], pat, input =>
    match decideMatch pat input with
    | none => .fail
    | some θ => .give (θ.applyTerm out)
  | .extensional test :: rest, pat, input =>
    match decideMatch pat input with
    | none => .fail
    | some θ =>
      if θ.applyAtom test ∈ facts then lower out rest pat input else .fail
  | .intensional row :: rest, pat, input =>
    match decideMatch pat input with
    | none => .fail
    | some θ => .use (θ.applyTerm row.input) fun reply =>
        lower out rest (join pat row.output) (join input reply)

theorem lower_positive (out : Datum L) (body : List (BodyLiteral (Signature L)))
    (pat input : Datum L) : Positive (lower facts out body pat input) := by
  induction body generalizing pat input with
  | nil => rw [lower];split;exact .fail;exact .give
  | cons lit tail ih =>
    cases lit with
    | extensional =>
      rw [lower]
      split
      · exact .fail
      · split
        · exact ih _ _
        · exact .fail
    | intensional =>
      rw [lower]
      split
      · exact .fail
      · exact .use fun _ => ih _ _

def model (A : Answers (Datum L) (Datum L)) : Set (Datum L × Datum L) :=
  {row | A row.1 row.2}

private theorem no_match {pat input : Datum L}
    (miss : decideMatch pat input = none) (σ : Subst (Signature L))
    (hit : σ.applyTerm pat = input) : False := by
  obtain ⟨_,yes⟩ := decideMatch_complete σ hit
  rw [miss] at yes
  cases yes

/-- Only the syntactic mode check of the existing compiler is assumed.
The right side ranges over every substitution on the clause. -/
theorem lower_iff (A : Answers (Datum L) (Datum L)) (out value : Datum L)
    (body : List (BodyLiteral (Signature L))) (pat input : Datum L)
    (safe : loadBody out pat.freeVars body = true) :
    holds A (lower facts out body pat input) value ↔
      ∃ θ : Subst (Signature L), θ.applyTerm pat = input ∧
        (∀ l ∈ body, literalHolds facts (model A) θ l) ∧ θ.applyTerm out = value := by
  induction body generalizing pat input with
  | nil =>
    have bound : out.freeVars ⊆ pat.freeVars := of_decide_eq_true safe
    rw [lower]
    cases hit : decideMatch pat input with
    | none =>
      exact iff_of_false id (by rintro ⟨σ,g,_⟩;exact no_match hit σ g)
    | some θ =>
      have aligned := decideMatch_sound hit
      constructor
      · exact fun g => ⟨θ,aligned,by simp,g⟩
      · rintro ⟨σ,g,_,e⟩
        exact (agrees (aligned.trans g.symm) bound).trans e
  | cons lit tail ih =>
    cases lit with
    | extensional test =>
      rw [loadBody,Bool.and_eq_true] at safe
      have bound : test.freeVars ⊆ pat.freeVars := of_decide_eq_true safe.1
      rw [lower]
      cases hit : decideMatch pat input with
      | none => exact iff_of_false id (by rintro ⟨σ,g,_⟩;exact no_match hit σ g)
      | some θ =>
        have aligned := decideMatch_sound hit
        change holds A (if θ.applyAtom test ∈ facts then lower facts out tail pat input else .fail)
          value ↔ _
        constructor
        · intro run
          split at run
          · rename_i present
            obtain ⟨σ,g,proofs,e⟩ := (ih pat input safe.2).mp run
            refine ⟨σ,g,?_,e⟩
            intro l mem
            rcases List.mem_cons.mp mem with rfl | m
            · change σ.applyAtom test ∈ facts
              rwa [test_agrees (g.trans aligned.symm) bound]
            · exact proofs l m
          · cases run
        · rintro ⟨σ,g,proofs,e⟩
          have present : θ.applyAtom test ∈ facts := by
            rw [test_agrees (aligned.trans g.symm) bound]
            exact proofs _ (.head _)
          rw [ite_eq_left present]
          exact (ih pat input safe.2).mpr ⟨σ,g,fun l m => proofs l (.tail _ m),e⟩
    | intensional row =>
      rw [loadBody,Bool.and_eq_true] at safe
      have bound : row.input.freeVars ⊆ pat.freeVars := of_decide_eq_true safe.1
      have next := ih (join pat row.output)
      have good : loadBody out (join pat row.output).freeVars tail = true := by
        rw [join_vars]
        exact safe.2
      rw [lower]
      cases hit : decideMatch pat input with
      | none => exact iff_of_false id (by rintro ⟨σ,g,_⟩;exact no_match hit σ g)
      | some θ =>
        have aligned := decideMatch_sound hit
        rw [holds]
        constructor
        · rintro ⟨reply,answer,more⟩
          obtain ⟨σ,eq,proofs,e⟩ := (next _ good).mp more
          obtain ⟨g,f⟩ := (join_eq ..).mp eq
          refine ⟨σ,g,?_,e⟩
          intro l mem
          rcases List.mem_cons.mp mem with rfl | m
          · change A (σ.applyTerm row.input) (σ.applyTerm row.output)
            rwa [agrees (g.trans aligned.symm) bound,f]
          · exact proofs l m
        · rintro ⟨σ,g,proofs,e⟩
          refine ⟨σ.applyTerm row.output,?_,(next _ good).mpr
            ⟨σ,(join_eq ..).mpr ⟨g,rfl⟩,fun l m => proofs l (.tail _ m),e⟩⟩
          rw [agrees (aligned.trans g.symm) bound]
          exact proofs _ (.head _)

end Mettapedia.GSLT.Compilation.AnswerSearch.ModedHorn
