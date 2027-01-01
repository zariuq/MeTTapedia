module

public import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule
public import Mettapedia.GSLT.Compilation.EvaluationScopedRootCommit

/-! # A public module rule firing on a live typed occurrence

The operator table remains fixed throughout a store's lifetime. Each
invocation rechecks the supplied object against the selected live root and
the accumulated knowledge before asking the addressed dispatcher to commit.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.MeTTaIL
open Syntax LanguageDef.BindingSyntax
open ScopedElaboration (metaArities)
open ScopedElaboration.SchemaElaboration
open ScopedElaboration.TargetReification (reifyTarget?)
open EvaluationScopedSchemaTerms (toFamily toListSchema headsWith)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax RuleSyntax.Metagraph Publication RuleDomains
open RuleDomains.ClosedValues (ground)
open ScopedHeapTransfer (coded)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
local instance : DecidableEq Tree := Interchange.Ground.structuralEq

variable {l : LanguageDef.Source} {n : Fin l.rewrites.length} {ty : TypeExpr} (c : Program l n ty)
abbrev Subject (c : Program l n ty) := Term (SchemaSignature l (l.rewrites.get n) c.input.spec) [] ty

def Program.headsAt (_c : Program l n ty) (table : List Nat) :=
  headsWith l (metaArities (language := l) (l.rewrites.get n) _c.input.spec) table

def Program.readSubject? (s : Pattern) : Option (Subject c) :=
  (reifyTarget? l (l.rewrites.get n) c.input.spec [] s ty).map (fun v => v.compiled.term)

def Program.inputTree (table : List Nat) (s : Subject c) : Tree := coded (c.headsAt table) (toFamily s)

def consistent? (k : EquationStore Tree) := k.all fun eq => decide (eq.1 = eq.2)

theorem consistent_iff (k : EquationStore Tree) :
    consistent? k = true ↔ ground.Models (a := ()) (b := ()) () k := by
  simp only [consistent?,List.all_eq_true,decide_eq_true_eq]
  rfl

variable {O : Type} [DecidableEq O]

/-- Successful publication returns the state from the real dispatcher and
the guest readback. A refused write has no resulting state. -/
def Program.fireTyped? (table : List Nat) (s : Subject c) (store : Store O) (o : O)
    (k : EquationStore Tree) (can : Write O → Bool) : Option (Pattern × State ClosedValues.T O) := do
  let hc := c.headsAt table
  guard (o ∈ store.live ∧ store.label o = c.inputTree table s ∧ consistent? k = true)
  let q ← EvaluationScopedRootRule.issue? hc c.generated.rule (toFamily s)
  let final ← RuleDispatch.issue? ground RulePositions.anywhere can (Interchange.state () k store)
    (q.clause hc (toFamily s)) (q.proposal hc o)
  return (readback (toListSchema q.result),final)

def Program.fire? (table : List Nat) (s : Pattern) (store : Store O) (o : O) (k : EquationStore Tree)
    (can : Write O → Bool) :=
  (c.readSubject? s).bind fun typed => c.fireTyped? table typed store o k can

theorem Program.fire_exact (table : List Nat) (s : Subject c) (store : Store O) (o : O)
    (k : EquationStore Tree) (can : Write O → Bool) (v : Pattern) :
    (∃ final, c.fireTyped? table s store o k can = some (v,final)) ↔
      o ∈ store.live ∧ store.label o = c.inputTree table s ∧ ground.Models (a := ()) (b := ()) () k ∧
        ∃ t, EvaluationScopedRootRule.Contracts c.generated.rule (toFamily s) t ∧
          can (.put (o,[]) (coded (c.headsAt table) t)) = true ∧ readback (toListSchema t) = v := by
  let hc := c.headsAt table
  by_cases admitted : o ∈ store.live ∧ store.label o = c.inputTree table s ∧ consistent? k = true
  · obtain ⟨live,sees,valid⟩ := admitted
    have ok := (consistent_iff k).mp valid
    simp only [Program.fireTyped?,live,sees,valid,and_self,guard,↓reduceIte,Option.pure_def,Option.bind_eq_bind,Option.bind_some,ok,true_and]
    constructor
    · rintro ⟨final,hit⟩
      obtain ⟨q,issued,last⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨w,physical,end_⟩ := Option.bind_eq_some_iff.mp last
      have commits := (EvaluationScopedRootRule.commit_exact hc c.generated.rule issued store o live sees k ok).2 can
      rw [commits] at physical
      split at physical
      · exact ⟨q.result,(EvaluationScopedRootRule.results_exact hc c.generated.rule _ _).mp ⟨q,issued,rfl⟩,
          by assumption,congrArg Prod.fst (Option.some.inj end_)⟩
      · contradiction
    · rintro ⟨t,step,grant,rfl⟩
      obtain ⟨q,issued,rfl⟩ := (EvaluationScopedRootRule.results_exact hc c.generated.rule _ _).mpr step
      have commits := (EvaluationScopedRootRule.commit_exact hc c.generated.rule issued store o live sees k ok).2 can
      have granted : can (.put (o,[]) (coded hc q.result)) = true := grant
      rw [ite_eq_left granted] at commits
      exact ⟨_,Option.bind_eq_some_iff.mpr ⟨q,issued,Option.bind_eq_some_iff.mpr ⟨_,commits,rfl⟩⟩⟩
  · constructor
    · rintro ⟨w,already⟩
      simp [Program.fireTyped?,guard,admitted] at already
    · rintro ⟨live,sees,ok,_⟩
      exact False.elim (admitted ⟨live,sees,(consistent_iff k).mpr ok⟩)

#print axioms Program.fire_exact
end Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule
