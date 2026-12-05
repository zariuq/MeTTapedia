import Mettapedia.GSLT.Compilation.EvaluationWirePhysical
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleHistory

/-! # Reflecting an issued evaluator residual at its code occurrence

The authored store holds equations. Each successful issue specializes one
equation at a particular data occurrence and path. The reflected bank is
indexed by this issue list and read authority follows the receipt's source
declaration. The original equation and data stay in the physical store.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationWirePaths.CodeReflection
open Mettapedia.OSLF.MeTTaIL
open Syntax (Pattern)
open Control.AuthoredEvaluation (Machine)
open EvaluationMachineLowering.SourceInventory (OrdinarySource FirstOrderRows)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax RuleSyntax.Metagraph Publication RuleDomains
open ClosedValues (ground)
open RulePositions (anywhere)
open EvaluationStoredEquation (Receipt Snapshot writeAt)
open FixedRuleReflection (root roots bank)

/-- Stored source equations have two children. Every structural rule atom
has ten fields, independently of the encoding of its frame. -/
theorem equation_is_not_rule {A : Type} (frames : RuleData.Codec A) (lhs rhs : Pattern) :
    (RuleData.clause frames).read (equation lhs rhs) = none := by
  cases h : (RuleData.clause frames).read (equation lhs rhs) with
  | none => rfl
  | some c =>
    have eq := (RuleData.clause_exact ..).mp h
    let arity : Tree → Nat := fun | .leaf _ => 0 | .node _ xs => xs.length
    have impossible := congrArg arity eq
    change 2 = 10 at impossible
    contradiction

variable {O : Type}

def residual (r : Receipt O) : Clause Unit :=
  ScopedTransferFiring.clause (equation r.lhs r.rhs) (wire r.redex) (wire r.answer)

def history (rs : List (Receipt O)) (readable : O → Bool) (can : Write O → Bool) : RuleHistory.Context Unit O Nat where
  frames := RuleData.unit
  repository _ := bank RuleData.unit (rs.map residual)
  sites _ := roots (rs.map residual)
  authority _ a := a.2.isEmpty && rs[a.1]?.any (fun r => readable r.declaration)
  policy _ := anywhere
  symbols _ := none
  writes _ := can

private theorem read_slot (rs : List (Receipt O)) (readable : O → Bool) (can : Write O → Bool)
    (s : RuleHistory.Data Unit O) (i : Nat) :
    let ctx := history rs readable can
    LiveRuleDispatch.read? ctx.frames (ctx.repository s) (ctx.authority s) (root i) =
      (rs[i]?.filter (fun r => readable r.declaration)).map residual := by
  let cs := rs.map residual
  have full := FixedRuleReflection.selected RuleData.unit cs i
  simp only [LiveRuleDispatch.read?,ite_true] at full
  change (if (true && (rs[i]?.any (fun r => readable r.declaration))) then
    ((bank RuleData.unit cs).read (root i)).bind (RuleData.clause RuleData.unit).read else none) = _
  rw [full]
  simp only [cs,List.getElem?_map]
  cases found : rs[i]? with
  | none => rfl
  | some r => cases grant : readable r.declaration <;> simp [grant]

/-- The order and multiplicity of decoded code entries are precisely those
of the permitted issued receipts. -/
theorem entries_exact (rs : List (Receipt O)) (readable : O → Bool) (can : Write O → Bool)
    (s : RuleHistory.Data Unit O) :
    let ctx := history rs readable can
    LiveRuleDispatch.entries ctx.frames (ctx.repository s) (ctx.authority s) (ctx.sites s) =
      (List.range rs.length).filterMap fun i =>
        (rs[i]?.filter (fun r => readable r.declaration)).map (fun r => (root i,residual r)) := by
  let ctx := history rs readable can
  change ((roots (rs.map residual)).filterMap (fun a => (LiveRuleDispatch.read? ctx.frames (ctx.repository s) (ctx.authority s) a).map (fun c => (a,c)))) = _
  simp only [roots,List.length_map,List.filterMap_map,Function.comp_def]
  apply congrArg (fun f => (List.range rs.length).filterMap f)
  funext i
  rw [show LiveRuleDispatch.read? ctx.frames (ctx.repository s) (ctx.authority s) (root i) = _ from read_slot rs readable can s i]
  simp only [Option.map_map,Function.comp_def]

theorem entry_at_iff (rs : List (Receipt O)) (readable : O → Bool) (can : Write O → Bool) {i : Nat} {r : Receipt O}
    (at_ : rs[i]? = some r) (s : RuleHistory.Data Unit O) :
    let ctx := history rs readable can
    (root i,residual r) ∈ LiveRuleDispatch.entries ctx.frames (ctx.repository s) (ctx.authority s) (ctx.sites s) ↔
      readable r.declaration = true := by
  let ctx := history rs readable can
  let cs := rs.map residual
  have slot : root i ∈ roots cs := List.mem_map.mpr ⟨i,List.mem_range.mpr (by simpa [cs] using (List.getElem?_eq_some_iff.mp at_).1),rfl⟩
  have encoded := (LiveRuleDispatch.read_exact RuleData.unit (bank RuleData.unit cs) (fun _ => true) (root i) (residual r)).mp
    ((FixedRuleReflection.selected RuleData.unit cs i).trans (by simp [cs,at_]))
  have entry := LiveRuleDispatch.entries_exact ctx.frames (ctx.repository s) (ctx.authority s) (ctx.sites s) (root i) (residual r)
  change ((root i,residual r) ∈ LiveRuleDispatch.entries ctx.frames (ctx.repository s) (ctx.authority s) (ctx.sites s)) ↔ _
  rw [entry]
  change (root i ∈ roots cs ∧ (true && rs[i]?.any (fun x => readable x.declaration)) = true ∧ _) ↔ _
  exact ⟨fun h => by simpa [at_] using h.2.1,fun grant => ⟨slot,by simp [at_,grant],encoded.2⟩⟩

variable [DecidableEq O]
private abbrev E := Extensions.identity.{0,0,0,0} ground

/-- At the specified issue ordinal, selecting the residual is equivalent
to read authority for its source occurrence together with the original
ground physical firing under the supplied write authority. -/
theorem selected_iff (rs : List (Receipt O)) (readable : O → Bool) (can : Write O → Bool)
    {i : Nat} {r : Receipt O} (at_ : rs[i]? = some r) (s t : RuleHistory.Data Unit O) :
    RuleHistory.Selected (E := E) ground (history rs readable can) s (root i,residual r) t ↔
      readable r.declaration = true ∧
        Fires (E := E) (.parts anywhere (ScopedTransferFiring.code (equation r.lhs r.rhs) (wire r.redex) (wire r.answer))) ground s t can := by
  change (_ ∧ RuleDispatch.Contract (E := E) ground anywhere none can s t (residual r)) ↔ _
  have visible := entry_at_iff rs readable can at_ s
  dsimp only at visible
  rw [visible,RuleDispatch.clause_step_iff]
  apply and_congr_right'
  constructor
  · intro step; exact ⟨_,rfl,step⟩
  · rintro ⟨c,member,p,ok,pub⟩
    obtain rfl : c = residual r := member
    exact ⟨p,ok,pub⟩

theorem selected_outputs (m : Machine) (ordinary : OrdinarySource m.language) (fo : FirstOrderRows m.language)
    (env : Engine.RelationEnv) (snap : Snapshot O m.language) (w : World O) (o : O) (s : Pattern) (r : Receipt O)
    (held : Holds snap w) (data : w.sees o = some (wire s)) (apart : ∀ i, snap.occurrence i ≠ o)
    (readable : O → Bool) {i : Nat} (at_ : (issueAt m snap w o)[i]? = some r) (k : EquationStore Tree)
    (consistent : ground.Models (a := ()) (b := ()) () k) (out : Store O) :
    let ctx := history (issueAt m snap w o) readable (writeAt (r.subject,route r.path))
    (∃ k', RuleHistory.Selected (E := E) ground ctx (worldState w k) (root i,residual r) (Interchange.state () k' out)) ↔
      readable r.declaration = true ∧ out = {physicalStore w with label := Function.update (physicalStore w).label r.subject (wire r.result)} := by
  have outputs := physical_outputs m ordinary fo env snap w o s r held data apart (List.mem_of_getElem? at_) k consistent out
  constructor
  · rintro ⟨k',selected⟩
    obtain ⟨grant,fired⟩ := (selected_iff _ _ _ at_ ..).mp selected
    exact ⟨grant,outputs.mp ⟨k',fired⟩⟩
  · rintro ⟨grant,eq⟩
    obtain ⟨k',fired⟩ := outputs.mpr eq
    exact ⟨k',(selected_iff _ _ _ at_ ..).mpr ⟨grant,fired⟩⟩

/-- A published receipt gives a one-event history under independent code
and data permissions. Its physical event reads the original declaration
and writes the chosen data port in the original world. -/
theorem publication_history (m : Machine) (ordinary : OrdinarySource m.language) (fo : FirstOrderRows m.language)
    (env : Engine.RelationEnv) (snap : Snapshot O m.language) (w : World O) (o : O) (s : Pattern) (r : Receipt O)
    (held : Holds snap w) (data : w.sees o = some (wire s)) (apart : ∀ i, snap.occurrence i ≠ o)
    (readable : O → Bool) (can : Write O → Bool) {i : Nat} (at_ : (issueAt m snap w o)[i]? = some r)
    (grant : readable r.declaration = true) {out : Tree} (ready : publishAt? m snap w o r can = some out)
    (k : EquationStore Tree) (consistent : ground.Models (a := ()) (b := ()) () k) :
    let ctx := history (issueAt m snap w o) readable can
    let read := equation r.lhs r.rhs
    let afterK := k ++ [(wire r.redex,wire r.redex),(read,read)]
    (rawEvent r).Admits ground (expose anywhere (worldState w k)) ∧
      ∃ after, Changes w o (route r.path) (wire r.answer) after ∧ after.sees o = some out ∧ Holds snap after ∧
        RuleHistory.Run (E := E) ground ctx (worldState w k) [(root i,residual r)] (worldState after afterK) := by
  obtain ⟨adm,_,after,changed,seen,kept,fire⟩ :=
    physical_publication m ordinary fo env snap w o s r can held data apart ready k consistent
  exact ⟨adm,after,changed,seen,kept,.cons ((selected_iff _ _ _ at_ ..).mpr ⟨grant,fire⟩) .nil⟩

#print axioms publication_history
#print axioms equation_is_not_rule
#print axioms entries_exact
#print axioms selected_outputs
end Mettapedia.GSLT.Compilation.EvaluationWirePaths.CodeReflection
