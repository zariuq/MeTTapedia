module

public import Mettapedia.GSLT.Compilation.Correctness.CoherentReplacementSource

/-!
# Inputs to replacements in authored modules

The provenance of a value starts at an empty declaration list. Applications
preserve the provenance of their arguments and add their instance name.
Replacement blocks advance one row at a time. This gives an invariant at
the input of a row even if the row or a later part of the module fails.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CoherentInterpretations.ReplacementSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.ModuleSource.ReplacementTransport
  (checkTermLabelsCoherent TermLabelsCoherent)
open Mettapedia.OSLF.MeTTaIL.Syntax (GrammarRule)
open Mettapedia.OSLF.Binding (Term)
open Mettapedia.GSLT.Control.OperatorTemplates (term)
open SignatureInterpretation (ValueSort buildReplacementPlan)
open ReplacementInterpretations (Image)

/-- Closure of the actual value-building operations. Untrusted values and
arbitrary theory closures are not constructors. In particular a replacement
block only enters this relation via the successive applications of its rows. -/
inductive Built : Value → Prop
  | start : Built {entries := []}
  | join {v w result} : Built v → Built w → joinValues v w = .ok result → Built result
  | extend {v inst b result} : Built v → (∀ rs, b ≠ Block.replacements rs) →
      applyBlock inst v b = .ok result → Built result
  | publish {v inst row result} : Built v → elaborateExport inst v row = .ok result → Built result
  | change {v row result} : Built v → elaborateReplacement v row = .ok result → Built result
  | instanceOf {v} : Built v → ∀ owner, Built {v with instanceOf := (owner :: v.instanceOf).eraseDups}

namespace Built

variable {v w y : Value}

theorem admitted (h : Built v) : Admitted v := by
  induction h with
  | start => exact empty
  | join _ _ step left right => exact joined left right _ step
  | extend _ _ step prior => exact block _ prior _ _ step
  | publish _ step prior => exact exportRow _ prior _ _ step
  | change _ step prior => exact edit prior _ _ step
  | instanceOf _ _ prior => exact ⟨prior.labels,prior.valid⟩

theorem edits (h : Built v) (rs : List Edit) :
    Returns (rs.foldlM elaborateReplacement v) Built :=
  fold h (fun _ prior _ _ step => .change prior step) rs

theorem one (h : Built v) (inst : Nat) (b : Block) : Returns (applyBlock inst v b) Built := by
  cases b with
  | replacements rs => exact h.edits rs
  | _ => exact fun _ step => .extend h (fun _ bad => by cases bad) step

theorem sequence (h : Built v) (inst : Nat) (bs : List Block) :
    Returns (bs.foldlM (applyBlock inst) v) Built :=
  fold h (fun _ prior => prior.one inst) bs

/-- Any earlier declaration blocks and any earlier rows of the current
replacement block may precede the next call. The suffix is immaterial. -/
theorem before (h : Built v) {inst : Nat} {bs : List Block} {rs : List Edit}
    (priorBlocks : bs.foldlM (applyBlock inst) v = .ok w)
    (priorRows : rs.foldlM elaborateReplacement w = .ok y) : Built y :=
  (h.sequence inst bs _ priorBlocks).edits rs _ priorRows

theorem keys (h : Built v) : checkTermLabelsCoherent v := h.admitted.keys

theorem readback (h : Built v) {row : Edit} (run : elaborateReplacement v row = .ok w) :
    ∃ (old : GrammarRule) (plan : Image old row.rule)
      (layout : CoherentInterpretations.Replacement.Layout (termRules v.entries)
        (termRules w.entries) old row.rule),
      old.label = row.old ∧ buildReplacementPlan old row.rule = some plan ∧
      ∀ {env : String → ValueSort} {Γ : List ValueSort} {s : ValueSort}
        (x : Term (Scoped (termRules v.entries) env) Γ s),
        let I := layout.interpretation plan
        pattern (v := env) (act I.typed x) = term plan.action (pattern x) ∧
          I.applyPattern (pattern x) = .ok (pattern (v := env) (act I.typed x)) :=
  CoherentInterpretations.Replacement.reader_readback run h.keys

end Built

def Preserves (c : Closure) :=
  ∀ args, (∀ a ∈ args, Built a) → Produces (c.run args) Built

def Prepared (ts : List (Path × Closure)) := ∀ p ∈ ts, Preserves p.2

variable {ts : List (Path × Closure)} {policy : ApplicationPolicy}

theorem lookup (s : Scope) (ready : Prepared s.theories) (path : Path) :
    Returns (lookupTheory s path) Preserves := by
  unfold lookupTheory
  split
  · rename_i e found
    exact done (ready e (List.mem_of_find?_eq_some found))
  · exact error _

mutual
theorem expression (s : Scope) (inst : Nat) (e : Expr)
    (ready : Prepared s.theories) (bound : ∀ p ∈ s.values, Built p.2) :
    Produces (evalExpr s inst e) Built := by
  cases e with
  | ref x =>
    rw [evalExpr]
    split
    · rename_i p found
      exact pureRun (bound p (List.mem_of_find?_eq_some found))
    · intro _
      exact error _
  | apply f args =>
    rw [evalExpr]
    exact thenRun (lift (lookup s ready f)) (fun _ hc =>
      thenRun (arguments s inst args ready bound) hc)
  | join l r =>
    rw [evalExpr]
    exact thenRun (expression s inst l ready bound) fun _ left =>
      thenRun (expression s inst r ready bound) fun _ right =>
        lift (P := Built) (fun _ ok => .join left right ok)
  | extend base bs =>
    cases base with
    | none =>
      rw [evalExpr]
      exact thenRun (pureRun Built.start) fun _ h => lift (h.sequence inst bs)
    | some a =>
      rw [evalExpr]
      exact thenRun (expression s inst a ready bound) fun _ h => lift (h.sequence inst bs)
  | letIn name rhs body =>
    rw [evalExpr]
    refine thenRun (expression s inst rhs ready bound) fun v h => expression _ inst body ready ?_
    intro p hp
    rcases List.mem_cons.mp hp with rfl | prior
    · exact h
    · exact bound _ prior
termination_by sizeOf e

theorem arguments (s : Scope) (inst : Nat) (es : List Expr)
    (ready : Prepared s.theories) (bound : ∀ p ∈ s.values, Built p.2) :
    Produces (evalList s inst es) (fun vs => ∀ v ∈ vs, Built v) := by
  cases es with
  | nil => rw [evalList]; exact pureRun (fun _ h => nomatch h)
  | cons e es =>
    rw [evalList]
    refine thenRun (expression s inst e ready bound) fun _ first =>
      thenRun (arguments s inst es ready bound) fun _ rest => pureRun ?_
    intro v hv
    rcases List.mem_cons.mp hv with rfl | prior
    · exact first
    · exact rest _ prior
termination_by sizeOf es
end

theorem closed (ready : Prepared ts) (owner : String) (t : Theory) :
    Returns (closure ts owner t policy) Preserves := by
  unfold LanguageDef.ModuleSource.closure
  refine after fun formals => done ?_
  intro args supplied
  dsimp only
  split
  · intro _
    exact error _
  · refine afterRun fun _ => afterRun fun i => ?_
    refine thenRun (expression _ i t.body ready ?_) fun _ h => pureRun (.instanceOf h owner)
    intro p hp
    exact supplied _ (List.of_mem_zip hp).2

/-- Imported closures preserve all built argument lists, independently
of qualifiers, application policy or how much import fuel is provided. -/
theorem theories (library : List (String × ModuleData)) (fuel : Nat) (m : ModuleData) :
    Returns (theoriesOf library fuel m policy) Prepared := by
  induction fuel generalizing m with
  | zero => exact error _
  | succ n ih =>
    rw [theoriesOf]
    refine next (P := Prepared) ?_ ?_
    · refine loop (P := Prepared) (x := []) (fun _ h => nomatch h) m.imports ?_
      intro imported scope prior
      split
      · rename_i dep found
        refine next (ih dep.2) fun more hm => done ?_
        intro p hp
        rcases List.mem_append.mp hp with here | there
        · exact prior _ here
        · obtain ⟨e,he,rfl⟩ := List.mem_map.mp there
          exact hm e (List.mem_filter.mp he).1
      · exact error _
    · intro init valid
      refine next (P := Prepared) (loop valid m.theories ?_) fun _ ok => done ok
      intro t scope prior
      refine next (closed prior _ t) fun c hc => done ?_
      intro p hp
      rcases List.mem_append.mp hp with here | there
      · exact prior _ here
      · obtain rfl := List.mem_singleton.mp there
        exact hc

theorem applied (library : List (String × ModuleData)) (m : ModuleData)
    (path : Path) (args : List Expr) :
    Returns (applyTheory library m path args policy) (fun p => Built p.2) := by
  unfold applyTheory
  refine next (theories library _ m) fun env ready => after fun _ => ?_
  exact next (result (expression ⟨env,[]⟩ 0 (.apply path args) ready (fun _ h => nomatch h)) 0)
    fun _ h => done h

theorem assembled {E : ModuleGrammar.Assembled} (ok : E.Selected policy) : Built E.value := by
  obtain ⟨path,args,scope,_,counter,_,imported,_,run,_⟩ := ok
  have ready := theories (policy := policy) _ _ _ scope imported
  exact expression ⟨scope,[]⟩ 0 (.apply path args) ready (fun _ h => nomatch h)
    0 (E.value,counter) run

theorem authored {reader : ModuleGrammar.Reader} {files : ModuleGrammar.Files String}
    {p : ModuleGrammar.Reader.Parse} {E : ModuleGrammar.Entry}
    (ok : reader.entry files policy p = some E) : Built E.value :=
  assembled ((reader.entry_iff files policy E).mp ⟨p,ok⟩).2

theorem stage (A : AuthoredStages.Stage) : Built A.entry.source.value := by
  obtain ⟨_,_,read⟩ := A.valid
  exact authored read

theorem stage_keys (A : AuthoredStages.Stage) :
    checkTermLabelsCoherent A.entry.source.value ∧
      LanguageDef.ModuleAlgebra.Valid A.entry.source.value.entries.toFinset :=
  ⟨(stage A).keys, (stage A).admitted.valid⟩

#print axioms Built.readback
#print axioms expression
#print axioms theories
#print axioms applied
#print axioms authored
#print axioms stage_keys

end Mettapedia.GSLT.Compilation.Correctness.CoherentInterpretations.ReplacementSource
