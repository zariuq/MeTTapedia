module

public import Mettapedia.GSLT.Compilation.EvaluationWireExecutions

import all Mettapedia.GSLT.Compilation.EvaluationWireExecutions
import all Batteries.Data.List.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

/-! # Independent evaluations in a shared store of equations

Two licensed contractions at distinct data occurrences can run in either
order, even when both read the same declaration and their initial terms
share a heap node. The four events retain their specified reads and write
addresses. The final live values agree and the equation logs are permutations.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationWirePaths
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Control.AuthoredEvaluation (Machine)
open EvaluationMachineLowering.SourceInventory (OrdinarySource FirstOrderRows)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax RuleSyntax.Metagraph Publication RuleDomains
open ClosedValues (ground)
open RulePositions (anywhere)
open EvaluationStoredEquation (Snapshot Receipt Use writeAt)
open private alive from Mettapedia.GSLT.Compilation.EvaluationWireDeclarations
variable {O : Type} [DecidableEq O] {m : Machine} {env : RelationEnv}

def additions (r : Receipt O) : EquationStore Tree :=
  [(wire r.redex,wire r.redex),(equation r.lhs r.rhs,equation r.lhs r.rhs)]

omit [DecidableEq O] in
/-- The order of these two equal-length contributions is invisible to the
raw equation log exactly when both recorded redexes and declarations agree. -/
theorem log_order (r u : Receipt O) (k : EquationStore Tree) :
    (k ++ additions r) ++ additions u = (k ++ additions u) ++ additions r ↔
      r.redex = u.redex ∧ equation r.lhs r.rhs = equation u.lhs u.rhs := by
  simp only [List.append_assoc,List.append_cancel_left_eq,additions,List.cons_append,List.nil_append,
    List.cons.injEq,Prod.mk.injEq,and_self,and_true,wire_injective.eq_iff]
  tauto

omit [DecidableEq O] in
/-- A trace that records selected take addresses can distinguish the order
of any two contractions on different roots, including identical redexes. -/
theorem take_order {r u : Receipt O} (distinct : r.subject ≠ u.subject) :
    [(rawEvent r).selection.taken,(rawEvent u).selection.taken] ≠
      [(rawEvent u).selection.taken,(rawEvent r).selection.taken] := by
  intro same
  have one := (List.cons.inj same).1
  change [Slot.site (r.subject,route r.path)] = [Slot.site (u.subject,route u.path)] at one
  exact distinct (congrArg Prod.fst (Slot.site.inj (List.cons.inj one).1))

def plan (r : Receipt O) := ScopedTransferFiring.prepared (r.declaration,[]) (r.subject,route r.path)
  (equation r.lhs r.rhs) (wire r.redex) (wire r.answer)

def Executes (m : Machine) (snap : Snapshot O m.language) (r : Receipt O) (w v : World O) (k : EquationStore Tree) : Prop :=
  r ∈ issueAt m snap w r.subject ∧ Interchange.Ready ground anywhere k (physicalStore w) (plan r) ∧
  Batch (writeAt (r.subject,route r.path)) (physicalStore w) (plan r).edits (physicalStore v) ∧
  Changes w r.subject (route r.path) (wire r.answer) v ∧
  (plan r).event.information ground (expose anywhere (worldState w k)) = k ++ additions r

theorem Executes.fires {snap : Snapshot O m.language} {r : Receipt O} {w v : World O} {k : EquationStore Tree}
    (h : Executes m snap r w v k) : FiresAt m snap r.subject (w,k) (v,k ++ additions r) := by
  obtain ⟨issued,ready,batch,_,info⟩ := h
  have fire := Interchange.fires_of_ready ground anywhere k (physicalStore w) (physicalStore v) (plan r) _ ready batch
  have output := (Interchange.information_eq ground anywhere k (physicalStore w) (plan r).event).symm.trans info
  rw [output] at fire
  exact ⟨r,issued,fire⟩

private theorem realize (ordinary : OrdinarySource m.language) (fo : FirstOrderRows m.language)
    {snap : Snapshot O m.language} {w : World O} {r : Receipt O} {o : O} {s : Pattern} {i}
    (used : Use m env snap o s i r) (table : Holds snap w) (data : w.sees o = some (wire s))
    (apart : ∀ j, snap.occurrence j ≠ o) {k : EquationStore Tree} (valid : ground.Models (a := ()) (b := ()) () k) :
    ∃ v, Executes m snap r w v k ∧ Holds snap v ∧ v.roots.live = w.roots.live ∧
      (∀ q, v.sees q = if q = o then some (wire r.result) else w.sees q) ∧
      ground.Models (a := ()) (b := ()) () (k ++ additions r) := by
  have issued := (issue_iff m ordinary fo env snap w o s r table data apart).mpr ⟨i,used⟩
  have ready := (publish_iff m ordinary fo env snap w o s r (writeAt (r.subject,route r.path)) _
    table data apart).mpr ⟨⟨i,used⟩,decide_eq_true rfl,rfl⟩
  obtain ⟨adm,info,v,change,view,kept,fire⟩ := physical_publication m ordinary fo env snap w o s r _ table data apart ready k valid
  obtain ⟨_,out,_,_,live,views⟩ := reflect_edit change
  have result : out = wire r.result := Option.some.inj ((by simpa using views o : v.sees o = some out).symm.trans view)
  rw [result] at views
  have dest : r.subject ∈ (physicalStore w).live := used.geometry.2.1 ▸ alive data
  have store := (physical_outputs m ordinary fo env snap w o s r table data apart issued k valid
    (physicalStore v)).mp ⟨_,fire⟩
  have batch : Batch (writeAt (r.subject,route r.path)) (physicalStore w) (plan r).edits (physicalStore v) := by
    rw [store]
    exact .cons (decide_eq_true rfl) (.put dest (issued_edit used data)) .nil
  exact ⟨v,⟨used.geometry.2.1 ▸ issued,⟨⟨by simp [plan,ScopedTransferFiring.prepared,ScopedTransferFiring.clause],.nil⟩,adm⟩,
    batch,used.geometry.2.1 ▸ change,info⟩,kept,live,views,
    EvaluationStoredEquation.firing_consistent (st := physicalStore w) (out := physicalStore v) fire⟩

/-- Two selected receipts can be replayed after one another at distinct
subjects. The table may contain a single equation used by both events.
Every final value is read at its original occurrence. -/
theorem occurrence_diamond (ordinary : OrdinarySource m.language) (fo : FirstOrderRows m.language)
    {snap : Snapshot O m.language} (w : World O) {a b : O} {s t : Pattern} {r u : Receipt O}
    (distinct : a ≠ b) (table : Holds snap w) (reads : w.sees a = some (wire s)) (readt : w.sees b = some (wire t))
    (da : ∀ i, snap.occurrence i ≠ a) (db : ∀ i, snap.occurrence i ≠ b)
    (first : r ∈ issueAt m snap w a) (second : u ∈ issueAt m snap w b)
    (k : EquationStore Tree) (valid : ground.Models (a := ()) (b := ()) () k) :
    ∃ wa wb wab wba, Executes m snap r w wa k ∧ Executes m snap u wa wab (k ++ additions r) ∧
      Executes m snap u w wb k ∧ Executes m snap r wb wba (k ++ additions u) ∧
      Alike wab wba ∧ Holds snap wab ∧ Holds snap wba ∧
      ((k ++ additions r) ++ additions u).Perm ((k ++ additions u) ++ additions r) := by
  obtain ⟨i,ru⟩ := (issue_iff m ordinary fo RelationEnv.empty snap w a s r table reads da).mp first
  obtain ⟨j,uu⟩ := (issue_iff m ordinary fo RelationEnv.empty snap w b t u table readt db).mp second
  obtain ⟨wa,ea,ta,la,va,ka⟩ := realize ordinary fo ru table reads da valid
  obtain ⟨wb,eb,tb,lb,vb,kb⟩ := realize ordinary fo uu table readt db valid
  have bt : wa.sees b = some (wire t) := by simpa [distinct.symm,readt] using va b
  have as_ : wb.sees a = some (wire s) := by simpa [distinct,reads] using vb a
  obtain ⟨wab,eab,tab,lab,vab,_⟩ := realize ordinary fo uu ta bt db ka
  obtain ⟨wba,eba,tba,lba,vba,_⟩ := realize ordinary fo ru tb as_ da kb
  refine ⟨wa,wb,wab,wba,ea,eab,eb,eba,⟨lab.trans (la.trans (lb.symm.trans lba.symm)),?_⟩,tab,tba,?_⟩
  · intro q
    rw [vab,vba,va,vb]
    by_cases atA : q = a
    · subst q; simp [distinct]
    · simp [atA]
  · simp only [List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm

end Mettapedia.GSLT.Compilation.EvaluationWirePaths

end
