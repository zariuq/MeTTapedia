module

public import Mettapedia.GSLT.Compilation.EvaluationRefocusingKernel
public import Mettapedia.GSLT.Compilation.EquationFreeModuleReach

/-! # Whole-run agreement for nested strict evaluation

Target reachability reflects to semantic configurations with an unbounded
licensed stack. For completeness, the existing independent decomposition of
the plugged term is reached by in-place refocusing. Each chosen contractum
continues in that same stack. The sole extra final move publishes the root value.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.StrictExecution
open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source Pattern TypeExpr)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed (Step)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.Control (Declaration)
open Mettapedia.GSLT.Control.AuthoredEvaluation (Machine SourceStep)
open Mettapedia.Machines.Refocusing (State Context Configuration Decomposition BranchingStrategy)
open RootExecution (alphabet Ground)

def realization {m : Machine} {layout : Layout} {l : LanguageDef.Source} {sort : String}
    (checked : check m layout l sort = true) (env targetEnv : RelationEnv) :
    Realization m layout l sort env targetEnv where
  Invariant := Node.Good m (alphabet m.language sort)
  scans := fun s good => by
    obtain ⟨q,tick,_,_⟩ := search_exact checked env targetEnv s good
    exact ⟨q,tick⟩
  preserves := local_preserves checked env
  steps := local_iff checked env targetEnv

section
variable {m : Machine} {layout : Layout} {l : LanguageDef.Source} {sort : String}
variable (checked : check m layout l sort = true) (env targetEnv : RelationEnv)
include checked

/-- Every intermediate physical endpoint of any finite run is the wire of
one independently reachable well-formed semantic configuration. Conversely
every semantic configuration reached from the source can be executed. -/
theorem reaches_iff {start : Pattern} (ground : Ground (alphabet m.language sort) start) (w : Pattern) :
    Relation.ReflTransGen (Step targetEnv l) (load layout sort start) w ↔
      ∃ node, Relation.ReflTransGen (Local m env) (initial m start) node ∧
        Node.Good m (alphabet m.language sort) node ∧ w = Node.wire m layout sort node :=
  (realization checked env targetEnv).reaches_iff (show (realization checked env targetEnv).Invariant (initial m start) from ⟨trivial,ground⟩) w

/-- A physical run has both a path in the original refocusing machine and
a source reduction path to the plugged term read from its endpoint.
Candidate attempts internal to a contraction can occur on the machine
path even though they have no separately emitted physical control state. -/
theorem reflected_endpoint {start w : Pattern} (ground : Ground (alphabet m.language sort) start)
    (physical : Relation.ReflTransGen (Step targetEnv l) (load layout sort start) w) :
    ∃ node, w = Node.wire m layout sort node ∧ Node.Good m (alphabet m.language sort) node ∧
      Relation.ReflTransGen (SourceStep env m.language m.spec) start (Node.readback m node) ∧
      Relation.ReflTransGen (fun a b => b ∈ ((m.strategy env).machine ()).step a)
        (Configuration.search (.eval start .nil)) (Node.configuration m node) :=
  (realization checked env targetEnv).reflected_endpoint (show (realization checked env targetEnv).Invariant (initial m start) from ⟨trivial,ground⟩) physical

/-- Terminal value observations coincide at unbounded finite reach, with
no strictness-depth bound or source/target fuel identification. -/
theorem value_iff {start : Pattern} (ground : Ground (alphabet m.language sort) start) (v : Pattern) :
    Relation.ReflTransGen (Step targetEnv l) (load layout sort start) (value layout sort v) ↔
      Relation.ReflTransGen (SourceStep env m.language m.spec) start v ∧ m.spec.declaration.isValue v = true :=
  (realization checked env targetEnv).value_iff (show (realization checked env targetEnv).Invariant (initial m start) from ⟨trivial,ground⟩) v

end

theorem public_value_iff (out : DerivedEvaluator.Output) (m : Machine) (sort : String)
    (h : check m out.code.layout out.entry.language.eraseBinderMetadata sort = true)
    (guestEnv targetEnv : RelationEnv) (provider : out.Provider targetEnv)
    (eqFree : out.entry.language.eraseBinderMetadata.isEquationFree = true) (bound : List TypeExpr)
    (legal : out.installed.backend = .uniform → bound ∈ LanguageDef.SortedRewriting.collectionFreeContexts
      LanguageDef.WellSorted.FreeTypeContext.empty) (start goal : Pattern)
    (tree : Ground (alphabet m.language sort) start)
    (initially : LanguageDef.WellSorted.OpenPatternWellSorted out.entry.language.eraseBinderMetadata
      LanguageDef.WellSorted.FreeTypeContext.empty bound (.base out.code.sort) (load out.code.layout sort start))
    (finally_ : LanguageDef.WellSorted.OpenPatternWellSorted out.entry.language.eraseBinderMetadata
      LanguageDef.WellSorted.FreeTypeContext.empty bound (.base out.code.sort) (value out.code.layout sort goal)) :
    let source := Relation.ReflTransGen (SourceStep guestEnv m.language m.spec) start goal ∧ m.spec.declaration.isValue goal = true
    ((∃ depth fuel, out.target.reach targetEnv bound (load out.code.layout sort start)
      (value out.code.layout sort goal) fuel depth = .yes) ↔ source) ∧
    (∀ fuel depth, out.target.reach targetEnv bound (load out.code.layout sort start)
      (value out.code.layout sort goal) fuel depth = .no → ¬ source) := by
  have corresponding := value_iff h guestEnv targetEnv tree goal
  have run := DerivedEvaluator.equationFree_reach_exact out targetEnv provider eqFree bound legal
    ⟨_,initially⟩ ⟨_,finally_⟩
  exact ⟨run.1.trans corresponding,fun fuel depth no source => run.2 fuel depth no (corresponding.mpr source)⟩

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.StrictExecution
