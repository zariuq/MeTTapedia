module

public import Mettapedia.GSLT.Compilation.EvaluationStoredQuerySource

/-! # Reflecting a shared query substitution and its labelled physical read

The schematic indexed Transform clause establishes a common substitution.
The addressed event establishes that each of its fact occurrences still owns
the required tuple in the entry store. Together they reflect the independent
source instance without invoking the issuer or testing for membership in its
results.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationStoredQuery
open Mettapedia.OSLF.MeTTaIL
open Syntax
open Control.QueryOccurrences (Fact Call)
open Control.AuthoredEvaluation (Machine)
open Uniform.OrderedMatching (isData isDataList)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax RuleSyntax.Metagraph Publication RuleDomains
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open EvaluationMetagraphValues (tree)
open Hosting.EvaluationContexts (licence)
open ClosedValues (ground)
open RuleSyntax.ComputedConditions (Relations RelationStep)
open NamesOnTheStep (Expr)
open RootRewritesOnTheStep (encode numeral)
open Mettapedia.Machines.Refocusing (Context)

variable {O : Type} [DecidableEq O]
omit [DecidableEq O] in
private theorem paired (reads : List (O × Tree)) {x : O × Tree} (mem : x ∈ reads) :
    (x.2,slot x) ∈ (reads.map Prod.snd).zip (reads.map slot) := by
  induction reads with
  | nil => cases mem
  | cons y ys ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih later)

/-- Admission of this specific physical event recovers every live read and
its value from joint equations, even when two list positions use the same
physical address. -/
theorem ready_reads (reads : List (O × Tree)) (st : Store O) (m : RulePositions.Policy) (dst : Address O) (old value : Tree)
    (k : EquationStore Tree) (admitted : Interchange.Ready ground m k st (prepare reads dst old value)) :
    ∀ x ∈ reads, liveRead st x = true := by
  let f := (prepare reads dst old value).event
  let before := RuleDomains.entered m () k st
  have shape := (admits_iff (X := ground) (s := before) f).mp admitted.2
  have checks := (RootCommit.validate_iff ..).mpr shape.2.2.1
  obtain ⟨obj,arrow,solution⟩ := shape.2.2.2.1
  have every := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checks).1).2
  intro x mem
  have inSel : slot x ∈ f.selection.read := List.mem_map_of_mem mem
  have visible := (of_decide_eq_true (List.all_eq_true.mp every (slot x) inSel)).1
  have live := ((site_iff m (Interchange.state () k st) x.1 []).mp visible).1
  have pair : (x.2,slot x) ∈ (f.opened ground).read.zip f.selection.read := by
    change _ ∈ ((reads.map Prod.snd).map id).zip (reads.map slot)
    rw [List.map_id]; exact paired reads mem
  have same := Firing.read_solved (X := ground) (s := before) (f := f) solution pair
  exact (liveRead_iff ..).mpr ⟨live,same.symm⟩

/-- A schematic Transform edge joined to a specific labelled addressed
event and its resulting state. The outer context and table lookup specify
the decoding of the occurrence addresses. -/
def Physical {m : Machine} (tables : Tables O m.language) (st : Store O) (o : O) (whole : Pattern)
    (i : Fin m.language.rewrites.length) (qs : List Call) (program : IndexedQueryCompiler.Code) (R : Relations) (origin : Expr)
    (offer : Receipt O) (can : Write O → Bool) (knowledge : EquationStore Tree) : Prop :=
  (∃ (k : m.spec.declaration.signature.Kind) (ctx : Context m.spec.declaration.signature () k)
        (red : m.spec.declaration.signature.Redex k) (ids : List Nat) (rs : List (O × Fact)) (ans : Pattern),
        ctx.plug red.1 = whole ∧ isData red.1 = true ∧
        List.Forall₂ (fun id row => tables.facts.entries[id]? = some row) ids rs ∧
        offer = record (m := m) tables i o ctx red.1 (body m.language.rewrites[i] qs) ids rs ans ∧
        ∃ next, RelationStep R (IndexedFactFirings.emit i program.origin program.input program.output program.reads)
          (IndexedFactFirings.bag origin (encode red.1) tables.facts.facts) next ∧
          IndexedFactFirings.edge i (IndexedFactFirings.rowList (ids.map numeral)) origin (encode ans) ∈ next) ∧
      Interchange.Ready ground (licence m.spec.declaration) knowledge st offer.plan ∧
      Fires (E := Extensions.identity.{0,0,0,0} ground)
        (.parts (licence m.spec.declaration) (code (offer.inputs.map Prod.snd) (tree offer.redex) (tree offer.answer)))
        ground (Interchange.state () knowledge st)
        (Interchange.state () (knowledge ++ Interchange.contribution ground (licence m.spec.declaration) st offer.plan.event) (offer.updated st)) can

/-- Schematic constraint solving plus occurrence-specific admission and
publication are exactly the source's binding-and-live-read witness. The
right side runs neither the source query enumerator nor the receipt filter. -/
theorem physical_iff_use {m : Machine} (tables : Tables O m.language) (st : Store O) (o : O) (whole : Pattern)
    (i : Fin m.language.rewrites.length) {qs program}
    (compiled : IndexedQueryCompiler.compile m.language.rewrites[i].left m.language.rewrites[i].right qs = some program)
    (admission : eligible tables st o whole = true) (R : Relations) (origin : Expr)
    (offer : Receipt O) (can : Write O → Bool) (authority : can offer.write = true)
    (knowledge : EquationStore Tree) (consistent : ground.Models (a := ()) (b := ()) () knowledge) :
    Use m tables st o whole i qs offer ↔ Physical tables st o whole i qs program R origin offer can knowledge := by
  constructor
  · intro use
    refine ⟨?_,use.fires admission knowledge consistent can authority⟩
    obtain ⟨k,ctx,red,ids,rs,ans,at_,data,_,shared,registered,_,same⟩ := use
    exact ⟨k,ctx,red,ids,rs,ans,at_,data,registered,same,(IndexedQueryCompiler.fires_exact compiled R i _ origin _ ans ids).mpr shared⟩
  · rintro ⟨⟨k,ctx,red,ids,rs,ans,at_,data,registered,rfl,edge⟩,admitted,_⟩
    have read := ready_reads _ _ _ _ _ _ knowledge admitted
    have equation := read _ List.mem_cons_self
    refine ⟨k,ctx,red,ids,rs,ans,at_,data,equation,(IndexedQueryCompiler.fires_exact compiled R i _ origin _ ans ids).mp edge,registered,?_,rfl⟩
    intro x inside; exact (liveRead_iff ..).mp (read (factRead x) (List.mem_cons_of_mem _ (List.mem_map_of_mem inside)))

/-- The issued receipt exists exactly when the two actual target firings
supply the schematic transition and its live occurrence realization. -/
theorem issued_iff_physical {m : Machine} (tables : Tables O m.language) (st : Store O) (o : O) (whole : Pattern)
    (i : Fin m.language.rewrites.length) {qs program}
    (supported : IndexedQueryWitnesses.Supported m.language.rewrites[i] qs)
    (compiled : IndexedQueryCompiler.compile m.language.rewrites[i].left m.language.rewrites[i].right qs = some program)
    (data : ∀ f ∈ tables.facts.facts, isDataList f.2 = true)
    (admission : eligible tables st o whole = true) (R : Relations) (origin : Expr)
    (offer : Receipt O) (can : Write O → Bool) (authority : can offer.write = true)
    (knowledge : EquationStore Tree) (consistent : ground.Models (a := ()) (b := ()) () knowledge) :
    offer ∈ issueOne m tables st o whole i ↔ Physical tables st o whole i qs program R origin offer can knowledge :=
  (issued_iff m tables st o whole i supported compiled data admission offer).trans
    (physical_iff_use tables st o whole i compiled admission R origin offer can authority knowledge consistent)

#print axioms issued_iff_physical
#print axioms physical_iff_use
end Mettapedia.GSLT.Compilation.EvaluationStoredQuery
