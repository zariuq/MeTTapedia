module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeHOLLightSession
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeDeclarationsControls
-- Kernel evaluation in this file needs these core bodies (array scans, list merge sort), which their modules keep private.
import all Init.Data.Array.Basic
import all Init.Data.List.Sort.Basic

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeStartupControls
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight DefinitionAdapters ContextControls
open HOLNativeDeclarations HOLNativeTermGraph HOLNativePreservation HOLNativeDeclarationsControls
open HOLNativeRegisteredStore HOLNativeHOLLightSession

protected def reserveName (n : Nat) : Name := ⟨List.replicate (n+1) "", ""⟩
open Mettapedia.Logic.TierZero.Adequacy.HOLNativeStartupControls (reserveName)
private theorem reserve_injective : Function.Injective reserveName := by
  intro i j eq
  have sizes := congrArg (fun (n : Name) => n.namespaceComponents.length) eq
  simpa [reserveName] using sizes

protected def operators : Id → TypeOp
  | 0 => TypeOp.function
  | 1 => TypeOp.bool
  | n+2 => .mk (reserveName n) .undefined
open Mettapedia.Logic.TierZero.Adequacy.HOLNativeStartupControls (operators)
protected def constants : Id → Const
  | 0 => Const.equality
  | n+1 => .mk (reserveName n) .undefined
open Mettapedia.Logic.TierZero.Adequacy.HOLNativeStartupControls (constants)

private theorem opInjective : Function.Injective operators := by
  intro i j same
  rcases i with _|(_|i) <;> rcases j with _|(_|j) <;>
    simp_all [operators,TypeOp.function,TypeOp.bool,Name.global,reserveName,List.replicate_succ]
private theorem constInjective : Function.Injective constants := by
  intro i j same
  cases i <;> cases j <;> simp_all [constants,Const.equality,Name.global,reserveName,List.replicate_succ]

private theorem syntax_ok : admitSyntax coreGraph = some #[] := by decide +kernel
private abbrev cache := Cache.admitted syntax_ok
protected abbrev dt := theoryNames coreTable
open Mettapedia.Logic.TierZero.Adequacy.HOLNativeStartupControls (dt)
private theorem opNames : dt.typeNames = #[.global "->",.global "bool"] := by decide +kernel
private theorem sync : TableSync dt coreContext coreGraph operators constants (cache.symbols operators constants).type := by
  refine ⟨by decide +kernel,?_,opInjective,constInjective,⟨?_,?_⟩,?_,?_,?_,?_⟩
  · intro i s got
    cases i <;> simp [dt,theoryNames,coreTable] at got
    subst s; decide +kernel
  · intro i a got
    rcases i with _|i
    · have h : a = 2 := by simpa [dt,theoryNames,coreTable] using got.symm
      subst a; exact core_includes.1 _ _ function_registered
    rcases i with _|i
    · have h : a = 0 := by simpa [dt,theoryNames,coreTable] using got.symm
      subst a; exact core_includes.1 _ _ boolean_registered
    · simp [dt,theoryNames,coreTable] at got
  · intro i id got
    cases i with
    | zero =>
      have h : id = 3 := by simpa [dt,theoryNames,coreTable] using got.symm
      subst id
      have m := cache.decodes operators constants opInjective rfl rfl rfl
      have meaning : (cache.symbols operators constants).type 3 = Ty.equality (.var equalityParameter) := by
        rw [m.applyOp 3 0 [0,2] rfl]
        simp only [List.map_cons,List.map_nil,m.applyOp 2 0 [0,1] rfl,m.applyOp 1 1 [] rfl,m.varType 0 (.global "A") rfl]
        rfl
      rw [meaning]
      exact baseContext.addConstant_registered _ _ _ _
    | succ i => simp [dt,theoryNames,coreTable] at got
  · intro i n got
    rw [opNames] at got
    rcases i with _|(_|i) <;> simp_all [operators,operatorName,TypeOp.function,TypeOp.bool]
  · intro i n got
    cases i <;> simp_all [dt,theoryNames,coreTable,constants,constantName,Const.equality,Name.global]
  · intro n mem
    simp [coreContext,baseContext,booleanContext,TheoryContext.addConstant,TheoryContext.addTypeOperator,
      TheoryContext.empty,operatorName,TypeOp.function,TypeOp.bool] at mem
    rcases mem with rfl|rfl
    · exact ⟨0,by decide +kernel⟩
    · exact ⟨1,by decide +kernel⟩
  · intro n mem
    simp [coreContext,baseContext,booleanContext,TheoryContext.addConstant,TheoryContext.addTypeOperator,
      TheoryContext.empty,constantName,Const.equality] at mem
    subst n; exact ⟨0,by decide +kernel⟩

private theorem unadapted_names_disagree (w : HOLNativeInference.Symbols)
    (fn : w.operator coreGraph.ops.fnOp = TypeOp.function) :
    ¬ TableSync coreTable coreContext coreGraph w.operator w.constant w.type := by
  intro wrong
  have name := wrong.typeNames_ok 0 (.global "fun") rfl
  change operatorName (w.operator coreGraph.ops.fnOp) = .global "fun" at name
  rw [fn] at name
  exact (by decide : operatorName TypeOp.function ≠ .global "fun") name

/-- An inhabited, independently stated stock core at the public spelling boundary. -/
theorem core_reachable : ∃ s, openSession coreTable coreGraph #[] = some s ∧
    Aligned emptyAxiomPolicy s (ProofExecution.Registered.empty coreContext) operators constants := by
  apply start_registered emptyAxiomPolicy dt coreGraph #[] coreContext operators constants syntax_ok
    (by decide +kernel) rfl rfl rfl (by decide +kernel) sync
  rintro i q ⟨_,j,look,_⟩
  simp at look

/-- The HOL Light name "fun" is occupied. A different source declaration
spelled "->" does not collide with it in the canonical table. -/
theorem fresh_arrow_spelling :
    !dt.typeNameFresh (sourceOperatorName (.global "fun")) &&
     dt.typeNameFresh (sourceOperatorName (.global "->")) := by decide +kernel

protected def x := Name.global "x"
open Mettapedia.Logic.TierZero.Adequacy.HOLNativeStartupControls (x)

protected def prefixProgram : List Call := [
  .build (.namedRow (.var x 1)), .build (.namedRow (.abs x 1 0)),
  .constant (.global "identity") 1 ("define",0),
  .flat #[.refl 2] ⟨0,[],("exists",1)⟩,
  .build (.namedRow (.const 0 6)), .build (.namedRow (.app 2 1))]
open Mettapedia.Logic.TierZero.Adequacy.HOLNativeStartupControls (prefixProgram)

protected def introduce (raw : String) : Call :=
  .typeDefinition (.global raw) (.global "absCopy") (.global "repCopy") [] 3 1 ("typedef",2)
open Mettapedia.Logic.TierZero.Adequacy.HOLNativeStartupControls (introduce)

protected def program : List Call := prefixProgram ++ [introduce "->",
  .frame (.enter .deductAntisym ("use",3)),.frame (.cite 2),.frame (.cite 3),.frame .ret]
open Mettapedia.Logic.TierZero.Adequacy.HOLNativeStartupControls (program)

protected def observed : Option (List Id × List Id × Nat) := do
  let s ← openSession coreTable coreGraph #[]
  guard ((run s (prefixProgram ++ [introduce "fun"])).isNone)
  let out ← run s program
  let row ← out.store.proofs[4]?
  let theoremRow ← HOLNativeInference.view out.store 4
  return (row.parents,theoremRow.grants,out.store.proofs.size)
open Mettapedia.Logic.TierZero.Adequacy.HOLNativeStartupControls (observed)

theorem frame_uses_both_new_laws : observed = some ([2,3],[],5) := by decide +kernel

/-- This actual equality proof begins in the stock core, installs a constant
and a type, then cites both representation laws. The receiving registered
calculus derives its final graph handle, with no imported theorems or axioms. -/
theorem registered_five_rows :
    ∃ (out : HOLNativeDeclarationSession.Session #[]) (after : ProofExecution.Registered.State)
      (ops : Id → TypeOp) (cs : Id → Const) (p : HOLNativeInference.Parts) (th : Theorem),
      (openSession coreTable coreGraph #[]).bind (fun s => run s program) = some out ∧
      Relation.ReflTransGen (SourceStep emptyAxiomPolicy) (ProofExecution.Registered.empty coreContext) after ∧
      HOLNativeInference.view out.store 4 = some p ∧ p.grants = [] ∧
      HOLNativeInference.Represents (out.cache.symbols ops cs) out.store.graph #[] p th ∧
      TheoryDerives emptyAxiomPolicy after.context th := by
  obtain ⟨s,start,aligned⟩ := core_reachable
  have observedRow := frame_uses_both_new_laws
  unfold observed at observedRow
  rw [start] at observedRow
  obtain ⟨_,_,later⟩ := Option.bind_eq_some_iff.mp (by simpa only [bind,Option.bind_some] using observedRow)
  obtain ⟨out,executed,tail⟩ := Option.bind_eq_some_iff.mp later
  obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨p,seen,done⟩ := Option.bind_eq_some_iff.mp tail
  have noGrants : p.grants = [] := congrArg (fun x : List Id × List Id × Nat => x.2.1) (Option.some.inj done)
  obtain ⟨src,ops,cs,path,rel⟩ := HOLNativeHOLLightSession.run_registered emptyAxiomPolicy aligned program executed
  obtain ⟨th,atCache,input⟩ := rel.rows.witness seen
  exact ⟨out,src,ops,cs,p,th,by simpa [start] using executed,path,seen,noGrants,input.represents,
    rel.legal th (Array.mem_of_getElem? atCache)⟩

#print axioms registered_five_rows
#print axioms core_reachable
end Mettapedia.Logic.TierZero.Adequacy.HOLNativeStartupControls
