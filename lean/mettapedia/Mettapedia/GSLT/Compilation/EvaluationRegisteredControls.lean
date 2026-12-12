module

public import Mettapedia.GSLT.Compilation.EvaluationRegisteredQueries
public import Mettapedia.GSLT.Compilation.EvaluationStoredEquationControls
public import Mettapedia.GSLT.Compilation.EvaluationWireGrain

/-! # Address and authority controls on the compiled rule store -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationWirePaths.Controls
open Mettapedia.OSLF.MeTTaIL
open Syntax (Pattern)
open Engine (RelationEnv)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open Control.AuthoredEvaluation (Machine)
open EvaluationStoredEquation.Controls (machine snap offered lhs rhs input result)
open EvaluationStoredEquation (Use)
open EvaluationMachineLowering.SourceInventory (ordinarySourceCheck_iff ordinarySourceCheck)
open Mettapedia.GSLT.Compilation.EvaluationStoredEquation.Controls (separate)

private def programRows := [equation lhs rhs,equation lhs rhs,wire input,wire input]
private def rawRule := equation lhs rhs

theorem two_declarations :
    ∃ w : World Nat, Holds snap w ∧ w.sees 2 = some (wire input) ∧ w.sees 3 = some (wire input) ∧
      ∀ i : Fin 2, publishAt? machine snap w 2 (offered i) (fun _ => true) = some (wire result) ∧
        ∃ out, Changes w 2 (route [0]) (wire (offered i).answer) out ∧ out.sees 2 = some (wire result) ∧
          out.sees 3 = some (wire input) ∧ Holds snap out := by
  obtain ⟨w,table⟩ := load_roots programRows
  have held : Holds snap w := by
    intro i
    change Fin 2 at i
    fin_cases i <;> rw [table] <;> rfl
  have src : w.sees 2 = some (wire input) := table 2
  have peer : w.sees 3 = some (wire input) := table 3
  have valid := (ordinarySourceCheck_iff machine.language).mp (by decide_cbv)
  refine ⟨w,held,src,peer,?_⟩
  intro i
  have direct := (EvaluationStoredEquation.Controls.two_firings i).1
  obtain ⟨used,_,_⟩ := (EvaluationStoredEquation.commit_iff_use machine valid.1 valid.2 RelationEnv.empty snap
    EvaluationStoredEquation.Controls.st 2 input (offered i) _ _ EvaluationStoredEquation.Controls.held (by decide) rfl separate).mp direct
  have ok := (publish_iff machine valid.1 valid.2 RelationEnv.empty snap w 2 input (offered i) (fun _ => true)
    (wire result) held src separate).mpr ⟨used,rfl,rfl⟩
  obtain ⟨out,change,view,other,kept⟩ := publish_world machine valid.1 valid.2 RelationEnv.empty snap w 2 input (offered i)
    (fun _ => true) held src separate ok
  exact ⟨ok,out,change,view,(other 3 (by decide)).trans peer,kept⟩

/-- A public object port cannot expose a collection's representation as
an evaluable operand even though its element is physically addressable. -/
theorem collection_boundary (x y : Pattern) :
    let root := wire (.collection .vec [x] none)
    part? root (route [0]) = some (wire x) ∧
    replace? root (route [0]) (wire y) = some (wire (.collection .vec [y] none)) ∧
    focus root [0] = none ∧ publish root [0] (wire y) = none := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem template_boundary (x : String) :
    readWire (schema (.fvar x)) = none ∧ readSchema (wire (.fvar x)) = none ∧
    readSchema (schema (.fvar x)) = some (.fvar x) ∧ readWire (wire (.fvar x)) = some (.fvar x) :=
  ⟨rfl,rfl,schema_exact (.metavariable x),wire_roundtrip _⟩

example : parseRoute none [1,1,0] = some [1] ∧ parseRoute none [1,1] = none ∧
    EvaluationOperandPaths.positions (route [1,0]) = [2,2,1,2,1] := by decide

end Mettapedia.GSLT.Compilation.EvaluationWirePaths.Controls
