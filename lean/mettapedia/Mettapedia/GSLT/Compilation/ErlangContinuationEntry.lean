module

public import Mettapedia.GSLT.Compilation.ErlangContinuationExecution
import all Mettapedia.GSLT.Compilation.ErlangOperandMachine

/-! # Entry from an actual admitted Core Erlang arena

A fetched sequence or multiple-value let installs an evaluation context before its
argument runs. Its code addresses are closed literals of arbitrary size. Readback
compares the real source transition with the actual installed rule for that address.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
namespace Mettapedia.GSLT.Compilation.ErlangContinuationRules.Execution
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.Languages.Erlang (Program Instruction Environment Frame Continuation)
open Mettapedia.Languages.Erlang.OperandEvaluationOrder (Order step executeAt)
open Mettapedia.OSLF.MeTTaIL.ContextualStep (Step BasePremiseEvaluator)
open Mettapedia.OSLF.MeTTaIL.Match (applyBindings Bindings binderFree binderFreeList ruleDepthAligned_of_binderFree)
open Mettapedia.OSLF.MeTTaIL.Substitution (noExplicitSubst allNoExplicitSubst)
open Mettapedia.OSLF.Framework.CongruenceInstances (Admissible ScopedPremises)
open Mettapedia.GSLT.Compilation.Uniform.OrderedMatching (names namesList)
open Mettapedia.GSLT.Compilation.Uniform.MatchesAndInstances (vectorRests vectorRestsList bagRests bagRestsList)
open Mettapedia.GSLT.LanguageDef.ModuleFormat
open ErlangCompilation (node count code hole rule environment Prepared prepareWith)
open private instance_step checkRow from Mettapedia.GSLT.Compilation.ErlangOperandMachine

private theorem codeData (pc : Nat) :
    binderFree (code pc) = true ∧ noExplicitSubst (code pc) = true ∧ names (code pc) = [] ∧
    vectorRests (code pc) = [] ∧ bagRests (code pc) = [] := by
  unfold ErlangCompilation.code ErlangCompilation.word
  generalize Nat.digits 16 pc = digits
  induction digits with
  | nil => decide
  | cons d ds ih =>
    simpa [node,binderFree,binderFreeList,noExplicitSubst,allNoExplicitSubst,names,namesList,
      vectorRests,vectorRestsList,bagRests,bagRestsList] using ih

private theorem countData (n : Nat) : binderFree (count n) = true ∧ names (count n) = [] := by
  induction n with
  | zero => decide
  | succ n ih => simpa [count,node,binderFree,binderFreeList,names,namesList] using ih

private theorem code_closed (b : Bindings) (n : Nat) : applyBindings b (code n) = code n := by
  simp [ErlangCompilation.code,ErlangCompilation.word,node,applyBindings,List.map_map,Function.comp_def]

private theorem count_closed (b : Bindings) (n : Nat) : applyBindings b (count n) = count n := by
  induction n with
  | zero => simp [count,node,applyBindings]
  | succ n ih => simp [count,node,applyBindings,ih]

private def entryRow (pc : Nat) (p : ContextPlan) := rule ("er-code:" ++ toString pc)
  (evaluate (code pc) (hole "environment") (hole "continuation"))
  (enter p (hole "environment") (hole "continuation"))

private theorem checkedEntry (pc : Nat) (p : ContextPlan) : checkRow (entryRow pc p) = true := by
  obtain ⟨arg,body,m⟩ := p
  have P := codeData pc
  have A := codeData arg
  have B := codeData body
  cases m with
  | discard =>
    simp [checkRow,Admissible,ScopedPremises,entryRow,rule,enter,evaluate,frame,Receive.map,hole,node,
      ruleDepthAligned_of_binderFree,binderFree,binderFreeList,noExplicitSubst,allNoExplicitSubst,
      names,namesList,vectorRests,vectorRestsList,bagRests,bagRestsList,P,A,B]
  | bindExact n =>
    have N := countData n
    simp [checkRow,Admissible,ScopedPremises,entryRow,rule,enter,evaluate,frame,Receive.map,hole,node,
      ruleDepthAligned_of_binderFree,binderFree,binderFreeList,noExplicitSubst,allNoExplicitSubst,
      names,namesList,vectorRests,vectorRestsList,bagRests,bagRestsList,P,A,B,N]

private theorem fetched {p : Program} {depth : Nat} {compiled : Prepared} {pc : Nat} {i : Instruction}
    (admitted : prepareWith instruction p depth = .ok compiled) (fetch : p.instruction? pc = some i) :
    instruction pc i ∈ compiled.compiled.rewrites := by
  have selected : (i,pc) ∈ p.code.toList.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr
    (by simpa [Program.instruction?] using fetch)
  unfold prepareWith at admitted
  dsimp at admitted
  split at admitted
  · split at admitted
    · cases admitted
      simp only [List.mem_append]
      exact Or.inl (Or.inl (Or.inl (Or.inr (List.mem_map.mpr ⟨_,selected,rfl⟩))))
    · contradiction
  · contradiction

private theorem genericEntry (o : Order) (base : BasePremiseEvaluator) {l : LanguageDef.Source} {pc : Nat} (p : ContextPlan)
    (member : entryRow pc p ∈ l.rewrites) (env k : Pattern) :
    Step base (machine o l) (evaluate (code pc) env k) (enter p env k) := by
  have fired := instance_step (ErlangOperandMachine.inherited o (inherited member (by rfl)) (by rfl))
    (checkedEntry pc p) [("er:environment",env),("er:continuation",k)] base
  obtain ⟨arg,body,m⟩ := p
  cases m <;> simpa [entryRow,rule,enter,evaluate,frame,Receive.map,hole,node,applyBindings,List.find?,
    code_closed,count_closed] using fired

/-- A source instruction's two alternatives use the same saved lexical context
as the emitted rule, at the exact fetched program counter. -/
theorem enter_fetched (base : BasePremiseEvaluator) (o : Order) (p : Program) (depth pc : Nat)
    (compiled : Prepared) (i : Instruction) (ctx : ContextPlan) (env : Environment) (stack : Continuation) (k : Pattern)
    (admitted : prepareWith instruction p depth = .ok compiled) (fetch : p.instruction? pc = some i)
    (selected : plan i = some ctx) :
    step o p (.evaluate pc env stack) = .ok (some (.evaluate ctx.argument env ((match ctx.receive with
      | .discard => Frame.sequence ctx.body env | .bindExact n => .letValues n ctx.body env) :: stack))) ∧
    Step base (machine o compiled.compiled) (evaluate (code pc) (environment env) k) (enter ctx (environment env) k) := by
  constructor
  · cases i <;> simp only [plan,Option.some.injEq,reduceCtorEq] at selected
    all_goals subst ctx; simp [step,fetch,executeAt,Mettapedia.Languages.Erlang.execute,bind,Except.bind]; rfl
  · apply genericEntry o base ctx
    have result := fetched admitted fetch
    simpa only [instruction,selected,entryRow] using result

/-- Entry from a successful public derivation of the machine. The program and
its code fetch are the same ones presented to the independent source step. -/
theorem emitted_entry (base : BasePremiseEvaluator) (p : Program) (text : String) (depth pc : Nat)
    (out : LanguageDef.Source) (i : Instruction) (ctx : ContextPlan) (env : Environment) (stack : Continuation) (k : Pattern)
    (emitted : ErlangOperandMachine.derive text p depth = .ok out) (fetch : p.instruction? pc = some i)
    (selected : plan i = some ctx) :
    ∃ o, ErlangOperandMachine.read text = .ok o ∧
      step o p (.evaluate pc env stack) = .ok (some (.evaluate ctx.argument env ((match ctx.receive with
        | .discard => Frame.sequence ctx.body env | .bindExact n => .letValues n ctx.body env) :: stack))) ∧
      Step base out (evaluate (code pc) (environment env) k) (enter ctx (environment env) k) := by
  obtain ⟨o,compiled,read,admitted,_,rfl⟩ := (ErlangOperandMachine.derive_iff ..).mp emitted
  exact ⟨o,read,enter_fetched base o p depth pc compiled i ctx env stack k admitted fetch selected⟩

end Mettapedia.GSLT.Compilation.ErlangContinuationRules.Execution
