module

public import Mettapedia.GSLT.Compilation.Correctness.ResolvedEquationUsePorts

/-! # The observations needed to type a converted premise

A source premise and a compiled test supply the same operations on
actual values. A query first offers the caller's arguments and reads
the provider's tuple. A call instantiates its subject before crossing
the equality boundary and matches the reply afterwards. A quantified
premise opens each member at its own capture depth.

These observations expose the existing operations to one verifier.
They neither enumerate representatives nor select a particular proof.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.Correctness.TypedConversion

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep Engine
open ScopedPremiseCorrespondence (Inspection)
open ScopedPremiseCorrespondence.ToTransform (Test Provider)
open TypedOccurrences (Formation Sites)
open TypedFirings (compile)

inductive Port where
  | fresh (check : Bindings → List Bindings)
  | relation (name : String) (offer : Bindings → Option (List Pattern))
      (answer : Bindings → List (List Pattern))
      (receive : Bindings → List Pattern → List Bindings)
  | call (depth : Nat) (scope : Option (List TypeExpr × TypeExpr))
      (send : Bindings → Bindings → Option Pattern)
      (receive : Bindings → Bindings → Pattern → List Bindings)
      (merge : Bindings → Bindings → Bindings → Option Bindings)
  | each (depth : Nat) (collection member : String) (body : Port)
  | invalid

structure Operations (I : Type) where
  formation : I → Formation
  enter : I → Pattern → List Bindings
  tests : I → List Port
  emit : I → Bindings → Option Pattern

variable {l : LanguageDef.Source} (env : RelationEnv) (S : Sites l)

def call (site : Frame) (depth : Nat) (scope : Option (List TypeExpr × TypeExpr))
    (s t : Pattern) : Port :=
  .call depth scope (fun before => Inputs.schematic.request? site before depth s)
    (fun before after value =>
      Inputs.schematic.outputs site depth t value (Inputs.schematic.enter? before s after))
    (fun before => Inputs.schematic.resolve? before s)

def premise (l : LanguageDef.Source) (site : Frame) : Premise → Port
  | .freshness c =>
    .fresh (fun before => Guard.observe (some site) env l before (.freshness c))
  | .relationQuery name args =>
    .relation name (fun before => site.offer before 0 args)
      (fun before => Guard.provided (some site) env l before name args)
      (fun before => Guard.accept (some site) before args)
  | .congruence s t => call site (Inputs.schematic.level site (.congruence s t)) none s t
  | .scopedStep p => call site (Inputs.schematic.level site (.scopedStep p))
      (some (p.binders,p.resultType)) p.source p.target
  | .forAll c x body =>
    .each ((captureDepth c 0 site.sites).getD 0) c x
      (premise l (Inputs.schematic.localSites site c x body) body)

def premises (l : LanguageDef.Source) (site : Frame) : List Premise → List Port
  | [] => []
  | p :: ps => premise env l site p :: premises l (Inputs.schematic.next site) ps

def source : Operations S.Site where
  formation := S.formation
  enter i := Inputs.schematic.matchLeft (S.rule i)
  tests i := premises env l (Inputs.schematic.start (S.rule i)) (S.rule i).premises
  emit i bs := ruleReduct? (S.rule i) bs .schematic

/-- Only the request forms issued by the schematic compiler can be
annotated by a typed occurrence. -/
def test (query : Provider) : Test → Port
  | .fresh x term => .fresh (fun bs => (Inspection.fresh bs x term).results)
  | .relation name args =>
    .relation name args.offer (args.read (query name)) (fun bs => ScopedPatterns.tuple bs args.fields)
  | .solve names (.step depth scope input output) =>
    .call depth scope (fun bs after => TypedFirings.send bs names after input)
      (fun bs after value => output.read (TypedFirings.enter bs names after) value)
      (fun bs => TypedFirings.receive bs names)
  | .each depth c x body => .each depth c x (test query body)
  | _ => .invalid

def machine {n : Nat} (P : TypedFirings.Program n) : Operations P.Site where
  formation := P.formation
  enter i := ScopedPatterns.run (P.code i).left
  tests i := (P.code i).tests.map (test P.query)
  emit i := ScopedPatterns.emit (P.code i).right

open ScopedPremiseCorrespondence

theorem call_exact (site : Frame) (depth : Nat) (scope : Option (List TypeExpr × TypeExpr))
    (s t : Pattern) :
    test (compile env S).query (RequestInputs.stepPort .schematic site depth scope s t) =
      call site depth scope s t := by
  simp only [test,RequestInputs.stepPort,call,TypedFirings.send_exact,
    ScopedPatterns.reply_exact]
  rfl

theorem test_exact (site : Frame) (p : Premise) :
    test (compile env S).query (RequestInputs.port .schematic site p) =
      premise env l site p := by
  induction p generalizing site with
  | freshness c =>
    simp only [test,RequestInputs.port,Test.ofCall,Inputs.scope,premise]
    exact congrArg Port.fresh (funext (TypedFirings.fresh_exact env l site c))
  | relationQuery j args =>
    simp only [test,RequestInputs.port,Test.ofCall,Inputs.scope,premise]
    congr 1
    · funext bs
      exact ScopedPatterns.offer_exact (some site) bs args
    · funext bs
      exact ScopedPatterns.provided_exact (some site) env l bs j args
    · funext bs values
      exact ScopedPatterns.accept_exact (some site) bs args values
  | congruence s t | scopedStep _ => exact call_exact env S _ _ _ _ _
  | forAll c x body ih => simp only [RequestInputs.port,test,premise,ih]

theorem tests_exact (site : Frame) (ps : List Premise) :
    (RequestInputs.tests .schematic site ps).map (test (compile env S).query) =
      premises env l site ps := by
  induction ps generalizing site with
  | nil => rfl
  | cons p tail ih => rw [RequestInputs.tests,premises,List.map_cons,test_exact,ih]

/-- Every input, intermediate operation and result is the one
observed by the caller, including at a repeated rule occurrence. -/
theorem operations_exact : machine (compile env S) = source env S := by
  unfold machine source
  simp only [compile,RequestInputs.encode]
  congr 1
  · funext i s
    exact ScopedPatterns.entry_exact ..
  · funext i
    exact tests_exact env S _ _
  · funext i bs
    exact RequestInputs.emit_result ..

#print axioms test_exact
#print axioms operations_exact

end Mettapedia.GSLT.Compilation.Correctness.TypedConversion
