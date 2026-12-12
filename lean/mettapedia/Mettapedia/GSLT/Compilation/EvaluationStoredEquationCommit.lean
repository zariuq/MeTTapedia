module

public import Mettapedia.GSLT.Compilation.EvaluationStoredEquationSites

/-! # Atomic publication of an issued stored equation at its named addresses

The commit re-reads both the whole input occurrence and the live stored
declaration. It replays the ordinary match at the selected evaluation port
before invoking the existing atomic publication operation. A receipt names
the exact rule occurrence read and the exact operand occurrence replaced.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationStoredEquation
open Mettapedia.OSLF.MeTTaIL
open Syntax
open Control.AuthoredEvaluation (Machine)
open EvaluationMachineLowering.SourceInventory (OrdinarySource FirstOrderRows)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax RuleSyntax.Metagraph Publication RuleDomains
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open EvaluationMetagraphValues (tree)
open Hosting.EvaluationContexts (licence)
open ClosedValues (ground)

variable {O : Type} [DecidableEq O]
def Receipt.source (r : Receipt O) : Address O := (r.declaration,[])
def Receipt.destination (r : Receipt O) : Address O := (r.subject,r.path)
def Receipt.write (r : Receipt O) : Write O := .put r.destination (tree r.answer)
def Receipt.code (r : Receipt O) := ScopedTransferFiring.code (stored r.lhs r.rhs) (tree r.redex) (tree r.answer)
def Receipt.prepared (r : Receipt O) : Interchange.Prepared ground r.code O () :=
  ScopedTransferFiring.prepared r.source r.destination (stored r.lhs r.rhs) (tree r.redex) (tree r.answer)

theorem selected_occurrences (r : Receipt O) :
    r.prepared.event.selection.read = [.site (r.declaration,[])] ∧
    r.prepared.event.selection.taken = [.site (r.subject,r.path)] ∧
    r.prepared.event.selection.made = [.output (r.subject,r.path)] := ⟨rfl,rfl,rfl⟩

def commit? (m : Machine) (snap : Snapshot O m.language) (st : Store O) (subject : O) (whole : Pattern)
    (r : Receipt O) (can : Write O → Bool) : Option (Store O) :=
  if r ∈ issue m snap st subject whole then stage can st [r.write] else none

def Receipt.published (r : Receipt O) (st : Store O) : Store O :=
  {st with label := Function.update st.label r.subject (tree r.result)}

private theorem stage_iff {st : Store O} {r : Receipt O} (live : r.subject ∈ st.live)
    (edit : Edit (st.label r.subject) r.path (tree r.answer) (tree r.result)) (can : Write O → Bool) (out : Store O) :
    stage can st [r.write] = some out ↔ can r.write = true ∧ out = r.published st := by
  have replaced := (replace_exact _ _ _ _).mpr edit
  have applied : apply? st r.write = some (r.published st) := by
    simp [Receipt.write,Receipt.destination,apply?,live,replaced,Receipt.published]
  rw [stage,applied]
  cases right : can r.write <;> simp only [Bool.false_eq_true,ite_true,ite_false,reduceCtorEq,true_and,false_and,
    Option.bind_some,stage,Option.some.injEq]
  exact eq_comm

/-- The guarded commit reflects the actual occurrence-indexed source
attempt, its write authority, and the exact new store. -/
theorem commit_iff_use (m : Machine) (ordinary : OrdinarySource m.language) (fo : FirstOrderRows m.language)
    (env : Engine.RelationEnv) (snap : Snapshot O m.language) (st : Store O) (subject : O)
    (whole : Pattern) (r : Receipt O) (can : Write O → Bool) (out : Store O)
    (held : snap.Held st) (live : subject ∈ st.live) (input : st.label subject = tree whole)
    (separate : ∀ i, snap.occurrence i ≠ subject) :
    commit? m snap st subject whole r can = some out ↔
      (∃ i, Use m env snap subject whole i r) ∧ can r.write = true ∧ out = r.published st := by
  have exact_ := issued_all_iff m ordinary fo env snap st subject whole r held live input separate
  unfold commit?
  by_cases seen : r ∈ issue m snap st subject whole
  · rw [ite_eq_left seen]
    obtain ⟨i,u⟩ := exact_.mp seen
    have g := u.geometry
    have edit := g.2.2.2.2.2.2
    rw [←input,←g.2.1] at edit
    simp only [stage_iff (g.2.1 ▸ live) edit can out,and_iff_right (exact_.mp seen)]
  · rw [ite_eq_right seen]
    constructor
    · intro h; cases h
    · intro h; exact (seen (exact_.mpr h.1)).elim

theorem Use.held_after {m : Machine} {env : Engine.RelationEnv} {snap : Snapshot O m.language} {subject whole i r}
    (used : Use m env snap subject whole i r) {st : Store O} (held : snap.Held st)
    (apart : ∀ j, snap.occurrence j ≠ subject) : snap.Held (r.published st) := by
  intro j
  have atSubject := used.geometry.2.1
  exact ⟨(held j).1,by simpa [Receipt.published,Function.update,atSubject,apart] using (held j).2⟩

private theorem program_ready {m : Machine} {env : Engine.RelationEnv} {snap : Snapshot O m.language}
    {st : Store O} {subject whole i r} (u : Use m env snap subject whole i r)
    (held : snap.Held st) (live : subject ∈ st.live) (input : st.label subject = tree whole)
    (apart : ∀ j, snap.occurrence j ≠ subject) (k : EquationStore Tree)
    (ok : ground.Models (a := ()) (b := ()) () k) :
    Interchange.Ready ground (licence m.spec.declaration) k st r.prepared := by
  obtain ⟨src,dst,_,left,right,found,_⟩ := u.geometry
  have ruleVal : st.label r.declaration = stored r.lhs r.rhs := by rw [src,left,right]; exact (held i).2
  have oldVal : RulePositions.probe (licence m.spec.declaration) (st.label r.subject) r.path = some (tree r.redex) := by
    rw [dst,input]; exact found
  have separate : r.source ≠ r.destination := fun h => apart i (src ▸ dst ▸ congrArg Prod.fst h)
  refine ⟨⟨by simp [Receipt.prepared,ScopedTransferFiring.prepared,ScopedTransferFiring.clause],.nil⟩,?_⟩
  exact (ScopedTransferFiring.receipt_admitted st r.source r.destination (stored r.lhs r.rhs) (tree r.redex) (tree r.answer)
    _ k ok (show r.declaration ∈ st.live from src ▸ (held i).1)
    (show r.subject ∈ st.live from dst ▸ live) separate (congrArg some ruleVal) oldVal).1

/-- A successful receipt has an admitted physical firing at its exact read
and take. The declared clause is a literal residual of the live match. -/
theorem commit_fires {m : Machine} (ordinary : OrdinarySource m.language) (fo : FirstOrderRows m.language)
    (env : Engine.RelationEnv) {snap : Snapshot O m.language} {st out : Store O} {subject whole r can}
    (held : snap.Held st) (live : subject ∈ st.live) (input : st.label subject = tree whole)
    (apart : ∀ i, snap.occurrence i ≠ subject) (run : commit? m snap st subject whole r can = some out)
    (k : EquationStore Tree) (ok : ground.Models (a := ()) (b := ()) () k) :
    let policy := licence m.spec.declaration
    Interchange.Ready ground policy k st r.prepared ∧
      Fires (E := Extensions.identity.{0,0,0,0} ground) (.parts policy r.code) ground (Interchange.state () k st)
        (Interchange.state () (k ++ Interchange.contribution ground policy st r.prepared.event) out) can ∧
      snap.Held out := by
  obtain ⟨⟨i,u⟩,right,rfl⟩ := (commit_iff_use m ordinary fo env snap st subject whole r can out held live input apart).mp run
  have ready := program_ready u held live input apart k ok
  have g := u.geometry
  have edit := g.2.2.2.2.2.2
  rw [←input,←g.2.1] at edit
  have batch : Batch can st r.prepared.edits (r.published st) :=
    .cons right (.put (g.2.1 ▸ live) edit) .nil
  exact ⟨ready,Interchange.fires_of_ready ground _ _ _ _ _ _ ready batch,u.held_after held apart⟩

#print axioms commit_iff_use
#print axioms commit_fires
end Mettapedia.GSLT.Compilation.EvaluationStoredEquation
