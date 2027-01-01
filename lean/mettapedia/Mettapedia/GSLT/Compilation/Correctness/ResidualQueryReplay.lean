module

public import Mettapedia.GSLT.Compilation.Correctness.ResidualQueryImage

/-!
# Ordered answers after eliminating name tests

The generic relation reader can replay a scoped guard without adding
an output. Induction on the continuation transports all child proofs
and all later alternatives, including repeated derivations. The
comparison is on step requests. Private relation questions and internal
call traces differ between the two images.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ResidualQueries

open Mettapedia.OSLF.MeTTaIL Syntax RuleBinding CoreReduction OrderedQueries

namespace Scoped

open ScopedPremiseCorrespondence
open ToTransform (Image Provider Test Code perform queryResults enumerate menu initialReplies)
open ScopedPatterns (Template ReadSlot Columns Field build buildList supply NameOperand Subject)
open ReferenceStep (Frame Inputs Witness)
open Match (Bindings)
open Hosting.Premises.CallReturn.Enumeration (bodyAnswers traverse answersFrom scan)
open CallFirings (visit)


structure Replay (k : Nat) (after before : Question → List Response) : Prop where
  steps : ∀ s, after (.inl (.step s)) = before (.inl (.step s))
  checks : ∀ op, after (.inr op) = before (.inr op)
  external : ∀ label, read? k label = none → ∀ bs args,
    after (.inl (.relation label bs args)) = before (.inl (.relation label bs args))
  internal : ∀ (x : ScopedPatterns.Port) t bs, ∃ results : List Bindings,
    after (.inl (.relation (key k x.name) bs (columns x t))) =
      results.map (fun z => Sum.inl (Reply.related reply z)) ∧
    before (.inr (.fresh bs (.scoped x) (.scoped t))) = results.map Sum.inr

theorem inspection {n : Nat} (image : Image n) (depth : Nat) (op : Inspection) :
    enumerate image depth (.inr op) = op.results.map Sum.inr := by
  cases depth with
  | zero => rfl
  | succ depth =>
    simp only [enumerate, answersFrom, scan, menu, List.flatMap_map, bodyAnswers]
    conv_rhs => rw [← List.zipIdx_map_fst 0 op.results, List.map_map]
    rw [← List.map_eq_flatMap]
    rfl

theorem relation {n : Nat} (image : Image n) (depth : Nat) (label : String)
    (bs : Bindings) (args : Columns) :
    enumerate image depth (.inl (.relation label bs args)) =
      ((queryResults image.query label bs args).map Prod.snd).map Sum.inl := by
  cases depth with
  | zero => rfl
  | succ depth =>
    simp only [enumerate, answersFrom, scan, menu, List.flatMap_map, bodyAnswers, List.map_map]
    rw [← List.map_eq_flatMap]
    rfl

theorem replay {n k depth : Nat} {left right : Image n}
    (steps : ∀ s, enumerate left depth (.inl (.step s)) = enumerate right depth (.inl (.step s)))
    (provider : left.query = table k right.query) :
    Replay k (enumerate left depth) (enumerate right depth) where
  steps := steps
  checks := fun op => (inspection left depth op).trans (inspection right depth op).symm
  external := by
    intro label h bs args
    rw [relation,relation,provider,ordinary _ _ h]
  internal := by
    intro x t bs
    exact ⟨_, by simp only [relation,provider,generated,List.map_map]; rfl, inspection right depth _⟩

namespace Replay

variable {k : Nat} {after before : Question → List Response} (h : Replay k after before)
variable (bs : Bindings) (next prev : Witness → Bindings → Continuation)
    (tail : ∀ w b, bodyAnswers after (next w b) = bodyAnswers before (prev w b))

include h tail in
theorem child (sites : Frame) (d : Nat) (context : Option (List TypeExpr × TypeExpr))
    (s t : Pattern) :
    bodyAnswers after (perform (RequestInputs.stepPort .schematic sites d context s t) bs next) =
    bodyAnswers before (perform (RequestInputs.stepPort .schematic sites d context s t) bs prev) := by
  simp only [RequestInputs.stepPort, perform, inspect, bodyAnswers, h.checks]
  apply List.flatMap_congr
  rintro (_|b) _
  · rfl
  simp only
  split
  · rfl
  · simp only [bodyAnswers, h.steps]
    apply List.flatMap_congr
    intro response _
    rcases response with (answer|_) | _ <;> try rfl
    simp only [onReply, inspect, bodyAnswers, h.checks]
    apply List.flatMap_congr
    rintro (_|extras) _
    · rfl
    simp only
    split
    · exact tail _ _
    · rfl

private theorem each {a b : Test} (x : String)
    (step : ∀ (bs : Bindings) (next prev : Witness → Bindings → Continuation),
      (∀ w u, bodyAnswers after (next w u) = bodyAnswers before (prev w u)) →
      bodyAnswers after (perform a bs next) = bodyAnswers before (perform b bs prev))
    (members : List Pattern) (finish start : List Witness → Continuation)
    (same : ∀ ws, bodyAnswers after (finish ws) = bodyAnswers before (start ws)) :
    bodyAnswers after (traverse (fun element more =>
      perform a (ReferenceStep.bindParameter bs x element) fun proof _ => more proof)
      members finish) =
    bodyAnswers before (traverse (fun element more =>
      perform b (ReferenceStep.bindParameter bs x element) fun proof _ => more proof)
      members start) := by
  induction members generalizing finish start with
  | nil => exact same _
  | cons m ms ih =>
    simp only [Hosting.Premises.CallReturn.Enumeration.traverse]
    exact step _ _ _ (fun w _ => ih _ _ fun ws => same (w :: ws))

include h tail in
theorem test (sites : Frame) (p : Premise) (safe : avoids k p) :
    bodyAnswers after (perform (port k sites (lower k p)) bs next) =
    bodyAnswers before (perform (RequestInputs.port .schematic sites p) bs prev) := by
  induction p generalizing sites bs next prev with
  | congruence | scopedStep => exact h.child bs next prev tail _ _ _ _ _
  | relationQuery label args =>
    have plain : read? k label = none := safe (label,args.length) List.mem_cons_self
    simp only [lower,port,plain,RequestInputs.port,Test.ofCall,Inputs.scope,perform,bodyAnswers,h.external _ plain]
    apply List.flatMap_congr
    intro response _
    rcases response with (_ | related) | _ <;> first | rfl | exact tail _ _
  | freshness c =>
    obtain ⟨_,answered,checked⟩ :=
      h.internal (operand sites c.varName) (expression sites c.term) bs
    simp only [lower,port,read_key,RequestInputs.port,Test.ofCall,Inputs.scope,← expression_correct,
      ScopedPatterns.nameOperand,perform,inspect,bodyAnswers]
    rw [show key k c.varName = key k (operand sites c.varName).name from rfl, answered,
      show (⟨c.varName,_⟩ : ScopedPatterns.Port) = operand sites c.varName from rfl, checked,
      List.flatMap_map,List.flatMap_map]
    exact List.flatMap_congr fun _ _ => tail _ _
  | forAll xs x p ih =>
    simp only [lower, port, nested k (p := p) safe, RequestInputs.port, perform]
    split
    · refine each bs x ?_ _ _ _ (fun ws => tail (.forAll ws) bs)
      exact fun u v w e => ih u v w e _ safe
    · rfl

include h in
theorem tests (sites : Frame) (ps : List Premise) (safe : ∀ p ∈ ps, avoids k p)
    (next prev : List Witness → Bindings → Continuation)
    (same : ∀ ws b, bodyAnswers after (next ws b) = bodyAnswers before (prev ws b)) :
    bodyAnswers after (visit perform (ports k sites (ps.map (lower k))) bs next) =
    bodyAnswers before (visit perform (RequestInputs.tests .schematic sites ps) bs prev) := by
  induction ps generalizing sites bs next prev with
  | nil => exact same _ _
  | cons p ps ih =>
    simp only [List.map_cons, ports, RequestInputs.tests, visit]
    refine h.test _ _ _ ?_ _ p (safe _ List.mem_cons_self)
    intro w b
    exact ih _ _ (fun p hp => safe p (List.mem_cons_of_mem _ hp)) _ _ fun ws => same (w :: ws)

include h in
theorem start (r : RewriteRule) (i : Nat) (safe : ∀ p ∈ r.premises, avoids k p) :
    bodyAnswers after ((compile k r).start i bs) =
    bodyAnswers before ((RequestInputs.encode .schematic r).start i bs) := by
  simp only [compile,RequestInputs.encode,Code.start,rule]
  refine h.tests _ _ _ safe _ _ ?_
  intro ws b
  split <;> rfl

end Replay


theorem rule_at (env : Engine.RelationEnv) (l : LanguageDef.Source) (i : Fin l.rewrites.length) :
    (translate env l).rules.get i = compile (width l) (l.rewrites.get i) := by
  simp [translate, Vector.get]
  rfl

/-- Equality of ordered answers including the original rule witness.
This compares two compiled images and does not assume that a bounded
assignment search enumerates the whole declarative relation. -/
theorem enumerate_exact (env : Engine.RelationEnv) (l : LanguageDef.Source)
    (depth : Nat) (s : Pattern) :
    enumerate (translate env l) depth (.inl (.step s)) =
      enumerate (RequestInputs.translate .schematic env l) depth (.inl (.step s)) := by
  induction depth generalizing s with
  | zero => rfl
  | succ depth ih =>
    have h := replay (k := width l) ih rfl
    simp only [enumerate, answersFrom, scan, menu, List.flatMap_assoc]
    apply List.flatMap_congr
    intro i mem
    have bound := List.mem_range.mp mem
    rw [dite_eq_left bound, dite_eq_left bound]
    simp only [rule_at, RequestInputs.rule_at, List.flatMap_map]
    apply List.flatMap_congr
    intro pair _
    have member := List.get_mem l.rewrites ⟨i,bound⟩
    exact h.start pair.1 (l.rewrites.get ⟨i,bound⟩) i (fun p hp =>
      separated (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_,member,hp⟩)))

#print axioms replay
#print axioms Replay.test
#print axioms Replay.tests
#print axioms enumerate_exact

end Scoped

end Mettapedia.GSLT.Compilation.Correctness.ResidualQueries

namespace Mettapedia.OSLF.MeTTaIL.CoreLanguageDef

open Syntax
open Mettapedia.GSLT.Compilation.ScopedPremiseCorrespondence.RequestInputs (translate)
open Mettapedia.GSLT.Compilation.ScopedPremiseCorrespondence.ToTransform (enumerate)

/-- At every finite depth even the ordered witnesses agree. -/
theorem enumerate_exact (c : CoreLanguageDef) (env : Engine.RelationEnv)
    (depth : Nat) (s : Pattern) :
    enumerate (c.compile env) depth (.inl (.step s)) =
      enumerate (translate .schematic env c.presentation) depth (.inl (.step s)) :=
  (c.compile_exact (fun img => enumerate img depth (.inl (.step s))) env).trans
    (Mettapedia.GSLT.Compilation.Correctness.ResidualQueries.Scoped.enumerate_exact env c.presentation depth s)

#print axioms enumerate_exact

end Mettapedia.OSLF.MeTTaIL.CoreLanguageDef
