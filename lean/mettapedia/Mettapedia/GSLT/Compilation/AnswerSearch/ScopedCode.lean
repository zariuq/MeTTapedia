module

public import Mettapedia.GSLT.Compilation.AnswerSearch.Scoped
public import Mettapedia.GSLT.Compilation.AnswerSearch.Linking
public import Mettapedia.GSLT.Compilation.AnswerSearch.PeTTaExecution

/-!
# Executable scoped clause selection

An inference supplies a test only for its own side condition. The
compiler never needs a decision procedure for arbitrary propositions.
The generic semantic menu and the computed matching clauses agree.
Consequently a completed execution of a program with these local
equation shapes is exact for the authored inferences.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.Scoped

open Hosting.Premises
open Hosting.Premises.ModedInferences
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Term)
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme (fill)

variable {K N : Type} [DecidableEq K] [DecidableEq N]

structure Tests (F : Inferences K) where
  check : (s : F.Site) → Question K → (F.Names s → Term K) → Bool
  correct : ∀ s q v, check s q v = true ↔ (F.inference s).condition.holds q v

/-- The earlier values and the context of the original request are
closed over by the continuation, even below an extended telescope. -/
def emit (rule : Inference K N) (q : Question K) (test : (N → Term K) → Bool) :
    List (Premise K N) → Found K N → Clause (Question K) (Term K)
  | [], seen =>
    if test seen.value then .give (fill id seen.value 0 rule.conclusion.output) else .fail
  | p :: ps, seen => .use (p.question seen.value q) fun a =>
      match seen.matched p.binders.length p.judgment.output a with
      | none => .fail
      | some found => emit rule q test ps found

section Meaning
open scoped Classical

theorem emit_eq (rule : Inference K N) (q : Question K) (test : (N → Term K) → Bool)
    (correct : ∀ v, test v = true ↔ rule.condition.holds q v)
    (ps : List (Premise K N)) (seen : Found K N) :
    emit rule q test ps seen = Calls.lower id (body rule q ps seen) := by
  induction ps generalizing seen with
  | nil => simp [emit,body,Calls.lower,correct]
  | cons p ps ih =>
    rw [emit,body,Calls.lower]
    congr 1
    funext a
    cases seen.matched p.binders.length p.judgment.output a with
    | none => rfl
    | some seen' => exact ih seen'

end Meaning

variable {F : Inferences K} [∀ s, DecidableEq (F.Names s)]

def pick (tests : Tests F) (q : Question K) : Citation F → Option (Clause (Question K) (Term K))
  | .hypothesis i => do
      let h ← q.hypotheses[i]?
      if h.input = q.input then some (.give h.output) else none
  | .fact a => some (.give a)
  | .inference s =>
    let rule := F.inference s
    (Found.matched [] 0 rule.conclusion.input q.input).map (emit rule q (tests.check s q) rule.premises)

namespace Page

variable (p : Page F) (g : Tests F)

def definition : Definition (Question K) (Term K) :=
  fun q => ((p.addresses q).filterMap (pick g q)).foldr Clause.alt .fail

def equations : Equations (Question K) (Term K) := compile (p.definition g)

theorem definition_eq : p.definition g = p.clauses := by
  classical
  funext q
  change ((p.addresses q).filterMap (pick g q)).foldr Clause.alt .fail =
    Calls.alternatives id (p.rows q)
  unfold rows
  induction p.addresses q with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | hypothesis i =>
      cases e : q.hypotheses[i]? with
      | none => simp [pick,select,e,ih]
      | some h =>
        by_cases hit : h.input = q.input <;>
          simp [pick,select,e,hit,Calls.alternatives,Calls.lower,ih]
    | fact => simp [pick,select,Calls.alternatives,Calls.lower,ih]
    | inference s =>
      cases e : Found.matched [] 0 (F.inference s).conclusion.input q.input with
      | none => simp [pick,select,e,ih]
      | some seen =>
        simp [pick,select,e,ih,Calls.alternatives,emit_eq (F.inference s) q _ (g.correct s q)]

theorem completed (moded : ∀ s, (F.inference s).WellModed)
    {o : Order} {q : Question K} {b : Multiset (Term K)}
    (run : (p.equations g).Returns o q b) (a : Term K) :
    a ∈ b ↔ ModedInferences.Derives F p.supplies q a := by
  rw [equations, definition_eq] at run
  exact p.completed_iff moded run a

open Mettapedia.Languages.MeTTa.PeTTa
open CompletedEquations PeTTaExecution

/-- A completed run of an actual PeTTa program compiled from the
inferences. A lexical environment can match an arbitrary number of
equations. Its representation is checked locally, before any premise. -/
theorem operational (moded : ∀ s, (F.inference s).WellModed)
    {L : Layout (Question K) (Term K)} {program : SpaceSemantics.Program}
    (localShape : Implements L program (p.equations g))
    (inj : Function.Injective L.encode)
    {q : Question K} {before after : World} {b : Multiset (Term K)}
    (exec : ReturnsBag L program q before b after) (a : Term K) :
    before = after ∧ (a ∈ b ↔ ModedInferences.Derives F p.supplies q a) ∧
      Finite {t // CallReturn.Evaluation (ModedInferences.program F p.supplies) (.call q) a t} ∧
      b.count a = Nat.card {t // CallReturn.Evaluation
        (ModedInferences.program F p.supplies) (.call q) a t} := by
  obtain ⟨run,rfl⟩ := (localShape.bag_iff inj b).mp exec
  refine ⟨rfl,p.completed g moded run a,?_⟩
  rw [equations, definition_eq] at run
  exact p.count_named run a

/-- Inline any selection of calls, including recursive ones. This
uses no bijection on internal call traces. -/
theorem inlined (which : Question K → Question K → Bool)
    (o : Order) (q : Question K) (b : Multiset (Term K)) :
    ((p.equations g).inlineProgram which).Returns o q b ↔ p.clauses.Ends o q b := by
  rw [equations,definition_eq]
  exact inline_iff ..

end Page

end Mettapedia.GSLT.Compilation.AnswerSearch.Scoped
