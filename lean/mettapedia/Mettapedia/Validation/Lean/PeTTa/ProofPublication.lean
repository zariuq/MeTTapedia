module

public import Mettapedia.Validation.Lean.PeTTa.AxiomGate

/-!
# What can install the result of a portable proof?

A successful publication must commit exactly the rows checked for the pending goal. Only the admission branch performs that commit.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.PeTTa

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (Program)
open Serial (form Returns Applies Definition)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)

open Serial (Gives Invokes Computes Finishes FunctionAt)
open SpaceSemantics (Cases matchValue matchBinding)
open Serial (casesOn singletonPattern)

namespace ProofPublication

open AxiomGate
open Serial (Clause)
open Mettapedia.Languages.ProcessCalculi.MORK (isGroundAtom)

namespace Syntax

def proof (i j ks : Atom) := form "Proof" [i,j,ks]
def pending := form "get-state" [.symbol "&kernel:asked"]
def prepare := form "kernel:facts" [.var "goal",.var "i",.var "j",.var "ks"]
def names := form "kernel:some" [.symbol "Reserved",form "kernel:declared" [.var "facts"]]
def bindings := [Atom.expression [.var "goal",pending], Atom.expression [.var "facts",prepare],
    Atom.expression [Effects.boolean false,names]]
def permission := form "kernel:permission" [.var "policy",.var "goal",.var "facts"]
def changes := [Atom.expression [.var "_facts",form "kernel:declare" [.var "facts"]],
  Atom.expression [.var "_",form "kernel:ask" [.symbol "Nothing"]]]
def assign := form "let*" [.expression changes,accepted]
def decide := casesOn permission [(allow,assign),(barred (.var "c"),barred (.var "c"))]
def body := form "let*" [.expression bindings,decide]
def inputs := [proof (.var "i") (.var "j") (.var "ks"),Atom.var "policy"]
def atProof (policy i j ks : Atom) : Subst :=
  [("policy",policy),("ks",ks),("j",j),("i",i)]

end Syntax

structure Code (p : Program) : Prop where
  gate : AxiomGate.Code p
  ground : GroundCode p
  publication : Clause p "kernel:answer" Syntax.inputs Syntax.body
  facts : FunctionAt p "kernel:facts" 4
  declare : FunctionAt p "kernel:declare" 1
  finish : FunctionAt p "kernel:ask" 1

open Syntax

variable {p : Program} {s u t : State} {b : Subst}
    {policy i j ks current facts result c ps ty claims : Atom}

theorem bind_args (policy i j ks : Atom) :
    matchValue.matchValues [] inputs [proof i j ks,policy] = some (atProof policy i j ks) := by
  simp only [inputs,proof,matchValue.matchValues,Serial.match_tuple (head := "Proof") (by decide),
    Serial.match_fresh (b := []) (name := "i") rfl,bind,Option.bind,
    Serial.match_fresh (b := [("i",i)]) (name := "j") rfl,
    Serial.match_fresh (b := [("j",j),("i",i)]) (name := "ks") rfl,
    Serial.match_fresh (b := [("ks",ks),("j",j),("i",i)]) (name := "policy") rfl,atProof]

theorem prepared (code : Code p)
    (run : Gives p s (("goal",current)::atProof policy i j ks) prepare u facts) :
    Invokes p s "kernel:facts" [current,i,j,ks] u [facts] := by
  obtain ⟨_,_,args,call⟩ := code.facts.operands rfl rfl run
  obtain ⟨_,_,_,rfl,a,es⟩ := args.first
  obtain ⟨_,_,_,rfl,x,es⟩ := es.first
  obtain ⟨_,_,_,rfl,y,es⟩ := es.first
  obtain ⟨_,_,_,rfl,z,es⟩ := es.first
  cases es
  obtain ⟨rfl,rfl⟩ := a.lookup (v := current) rfl
  obtain ⟨rfl,rfl⟩ := x.lookup (v := i) rfl
  obtain ⟨rfl,rfl⟩ := y.lookup (v := j) rfl
  obtain ⟨rfl,rfl⟩ := z.lookup (v := ks) rfl
  exact call

/-- Even when the proof message is supplied directly, the goal
comes from the pending cell and the proposed rows from its checked
premises. No policy is read from the proof message. -/
theorem before (code : Code p)
    (run : Invokes p s "kernel:hear-with" [policy,proof i j ks] t [result]) :
    isGroundAtom (proof i j ks) = true ∧
      ∃ target rows afterChecks afterNames,
        s.cells "&kernel:asked" = some target ∧
        Invokes p s "kernel:facts" [target,i,j,ks] afterChecks [rows] ∧
        Gives p afterChecks (("facts",rows)::("goal",target)::atProof policy i j ks) names
          afterNames (Effects.boolean false) ∧
        Gives p afterNames (("facts",rows)::("goal",target)::atProof policy i j ks)
          Syntax.decide t result := by
  obtain ⟨closed,called⟩ := code.ground.under run
  have reached := code.publication.invoked (bind_args policy i j ks) called
  have expand := Gives.lets (e := form "let" [.var "goal",pending,
    form "let" [.var "facts",prepare,
      form "let" [Effects.boolean false,names,Syntax.decide]]]) reached rfl
  obtain ⟨mid,target,env,read,bound,rest⟩ := Gives.bind expand
  obtain ⟨cell,same⟩ := read.get
  subst mid
  have eq : env = ("goal",target)::atProof policy i j ks := by
    rw [SpaceSemantics.matchBinding_ordinary _ _ _ (by intro e h; cases h)] at bound
    exact Serial.fresh_value rfl bound
  subst env
  obtain ⟨_,rows,localEnv,checked,remember,rest⟩ := Gives.bind rest
  have eq : localEnv = ("facts",rows)::("goal",target)::atProof policy i j ks := by
    rw [SpaceSemantics.matchBinding_ordinary _ _ _ (by intro e h; cases h)] at remember
    exact Serial.fresh_value rfl remember
  subst localEnv
  obtain ⟨_,_,_,noNames,require,step⟩ := Gives.bind rest
  rw [SpaceSemantics.matchBinding_ordinary _ _ _ (by intro e h; cases h)] at require
  obtain ⟨rfl,rfl⟩ := Serial.match_literal (.grounded _) require
  exact ⟨closed,target,rows,_,_,cell,prepared code checked,noNames,step⟩


/-- The gate receives exactly the proposed rows. The only route to
acceptance commits those rows and clears the pending goal. -/
theorem committed (code : Code p)
    (action : Gives p s (("facts",facts)::("goal",current)::atProof policy i j ks)
      Syntax.decide t accepted) :
    ∃ checked after response cleared,
      Invokes p s "kernel:permission" [policy,current,facts] checked [allow] ∧
      Invokes p checked "kernel:declare" [facts] after [response] ∧
      Invokes p after "kernel:ask" [.symbol "Nothing"] t [cleared] := by
  obtain ⟨_,gate⟩ := code.gate.gate
  obtain ⟨_,_,env,step,test,choice,done⟩ := Gives.casesOn action
  have decision := three_arguments gate.dispatch rfl test
    (x := policy) (y := current) (z := facts) rfl rfl rfl
  rcases Serial.select_cons choice with ⟨allowed,rfl⟩ | ⟨_,fallback⟩
  · obtain ⟨rfl,rfl⟩ := Serial.match_symbol allowed
    have expand := Gives.lets (e := form "let" [.var "_facts",form "kernel:declare" [.var "facts"],
      form "let" [.var "_",form "kernel:ask" [.symbol "Nothing"],accepted]]) done rfl
    obtain ⟨_,_,_,added,_,rest⟩ := Gives.bind expand
    have add := Gives.argument added code.declare rfl (v := facts) rfl
    obtain ⟨_,_,_,clear,_,endStep⟩ := Gives.bind rest
    obtain ⟨_,_,arg,clearStep⟩ := code.finish.unary_inv rfl clear
    obtain ⟨rfl,rfl⟩ := arg.symbol
    obtain ⟨rfl,_⟩ := endStep.symbol
    exact ⟨_,_,_,_,decision,add,clearStep⟩
  · obtain ⟨_,rfl⟩ := Serial.select_single fallback
    obtain ⟨_,_,bad⟩ := Gives.unary rfl code.gate.block done
    cases bad

/-- This holds even before classifying a single permission. A
matched witness cannot choose its pending declaration, its emitted
rows or a different axiom policy. -/
theorem only_after (code : Code p)
    (pending : s.cells "&kernel:asked" = some current)
    (acceptedStep : Invokes p s "kernel:hear-with" [policy,proof i j ks] t [accepted]) :
    ∃ rows afterChecks afterNames checked after receipt cleared,
      Invokes p s "kernel:facts" [current,i,j,ks] afterChecks [rows] ∧
      Gives p afterChecks (("facts",rows)::("goal",current)::atProof policy i j ks) names
        afterNames (Effects.boolean false) ∧
      Invokes p afterNames "kernel:permission" [policy,current,rows] checked [allow] ∧
      Invokes p checked "kernel:declare" [rows] after [receipt] ∧
      Invokes p after "kernel:ask" [.symbol "Nothing"] t [cleared] := by
  obtain ⟨_,target,rows,_,_,found,proposal,available,act⟩ := before code acceptedStep
  cases Option.some.inj (pending.symm.trans found)
  obtain ⟨_,_,_,_,ok,add,clear⟩ := committed code act
  exact ⟨_,_,_,_,_,_,_,proposal,available,ok,add,clear⟩

/-- The sealed case is independent of every property of the
proposed rows. The question itself is sufficient to block it. -/
theorem sealed (code : Code p)
    (pending : s.cells "&kernel:asked" = some (goal c ps ty claims)) :
    ¬ Invokes p s "kernel:hear-with" [Profile.sealed.name,proof i j ks] t [accepted] := by
  intro success
  obtain ⟨rows,_,_,_,_,_,_,_,_,ok,_,_⟩ := only_after code pending success
  obtain ⟨_,_,env,step,input,chosen,act⟩ := Gives.casesOn (code.gate.target ok)
  obtain ⟨rfl,rfl⟩ := input.lookup (v := Profile.sealed.name) rfl
  have picked : (env,step) =
      (AxiomGate.Syntax.bound c ps ty claims (AxiomGate.Syntax.base Profile.sealed.name
        (goal c ps ty claims) rows),barred (.var "c")) :=
    Option.some.inj (chosen.symm.trans (by with_unfolding_all rfl))
  cases picked
  cases (AxiomGate.entered (c := c) code.gate rfl act).2

theorem extra (code : Code p)
    (acceptedStep : Invokes p s "kernel:hear-with" [policy,proof i j ks] t [accepted])
    (pending : s.cells "&kernel:asked" = some (goal c ps ty claims))
    (proposal : Applies p s "kernel:facts" [goal c ps ty claims,i,j,ks] u [batch c ps ty true])
    (known : Recognized policy) :
    policy = Profile.unrestricted.name := by
  obtain ⟨mode,rfl⟩ := AxiomGate.recognized.mp known
  obtain ⟨_,_,_,_,_,_,_,step,_,allowed,_,_⟩ := only_after code pending acceptedStep
  have identical := step.identify proposal
  have eq := (List.cons.inj identical.2).1
  cases eq
  have result := (code.gate.answer allowed).2
  cases mode <;> first | rfl | cases result

end ProofPublication
end Mettapedia.Validation.Lean.PeTTa
