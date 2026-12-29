module

public import Mettapedia.Validation.Lean.PeTTa.ProofPublication

/-!
# Extra assumptions in a checked axiom declaration

An accepted axiom has a formation line for its own type. Any exception it needs is classified by the reader. A witness has no field to choose the classification.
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

namespace CheckedAssumptions

open AxiomGate
open ProofPublication.Syntax (proof)
open Serial (Clause)
open _root_.Lean (Name)

namespace Syntax

def params := [form "Axiom" [.var "constant",.var "claims"], Atom.var "i", .var "_j", .var "ks"]
def statement := constant (.var "c") (.var "_ps") (.var "t")
def formation := form "kernel:sort-of" [.var "i",.var "t"]
def obligations := form "kernel:every" [.symbol "IsProved",form "kernel:pairs" [.var "claims",.var "ks"]]
def bindings := [Atom.expression [statement,.var "constant"], Atom.expression [.var "_l",formation],
    Atom.expression [Effects.boolean true,obligations]]
def role := form "kernel:axiom-role" [.var "constant"]
def rows (extra : Bool) :=
  form "cons" [.var "constant",if extra then form "cons" [assumption (.var "c"),.expression []]
    else .expression []]
def decide := form "if" [role,rows false,rows true]
def body := form "let*" [.expression bindings,decide]

def initial (id ps ty claims i j ks : Atom) : Subst :=
  [("ks",ks),("_j",j),("i",i),("claims",claims),("constant",constant id ps ty)]
def opened (id ps ty : Atom) (b : Subst) : Subst := [("t",ty),("_ps",ps),("c",id)] ++ b

end Syntax

structure Code (p : Program) : Prop where
  check : Clause p "kernel:facts" Syntax.params Syntax.body
  sort : FunctionAt p "kernel:sort-of" 2
  role : FunctionAt p "kernel:axiom-role" 1
  data : Serial.callable p "Assumption" = false

open Syntax

variable {p : Program} {s u t : State} {b : Subst}
    {c ps ty claims i j ks out : Atom}

theorem bind_args (c ps ty claims i j ks : Atom) :
    matchValue.matchValues [] params [goal c ps ty claims,i,j,ks] =
      some (initial c ps ty claims i j ks) := by
  simp only [params,goal,matchValue.matchValues,Serial.match_tuple (head := "Axiom") (by decide),
    Serial.match_fresh (b := []) (name := "constant") rfl,bind,Option.bind,
    Serial.match_fresh (b := [("constant",constant c ps ty)]) (name := "claims") rfl,
    Serial.match_fresh (b := [("claims",claims),("constant",constant c ps ty)]) (name := "i") rfl,
    Serial.match_fresh (b := [("i",i),("claims",claims),("constant",constant c ps ty)]) (name := "_j") rfl,
    Serial.match_fresh (b := [("_j",j),("i",i),("claims",claims),("constant",constant c ps ty)]) (name := "ks") rfl,
    initial]

theorem fields :
    matchBinding (initial c ps ty claims i j ks) statement (constant c ps ty) =
      some (opened c ps ty (initial c ps ty claims i j ks)) := by
  rw [SpaceSemantics.matchBinding_ordinary _ _ _ (by intro a eq; simp [statement,constant,form] at eq)]
  let b := initial c ps ty claims i j ks
  change matchValue b _ _ = _
  rw [statement,constant,constant,Serial.match_tuple (by decide)]
  simp only [matchValue.matchValues,Serial.match_fresh (b := b) (name := "c") rfl,
    bind,Option.bind,Serial.match_fresh (b := ("c",c)::b) (name := "_ps") rfl,
    Serial.match_fresh (b := ("_ps",ps)::("c",c)::b) (name := "t") rfl]
  rfl

theorem prepared (code : Code p)
    (invocation : Invokes p s "kernel:facts" [goal c ps ty claims,i,j,ks] t [out]) :
    ∃ checked afterClaims level,
      Invokes p s "kernel:sort-of" [i,ty] checked [level] ∧
      let env := ("_l",level)::opened c ps ty (initial c ps ty claims i j ks)
      Gives p checked env obligations afterClaims (Effects.boolean true) ∧
      Gives p afterClaims env Syntax.decide t out := by
  have action := code.check.invoked (bind_args c ps ty claims i j ks) invocation
  have expand := Gives.lets (e := form "let" [statement,.var "constant",
    form "let" [.var "_l",formation,form "let" [Effects.boolean true,obligations,Syntax.decide]]])
    action rfl
  obtain ⟨_,_,env,read,bound,rest⟩ := Gives.bind expand
  obtain ⟨rfl,rfl⟩ := read.lookup (v := constant c ps ty) rfl
  cases Option.some.inj (bound.symm.trans fields)
  obtain ⟨_,level,inner,formed,remember,rest⟩ := Gives.bind rest
  have lookup := Gives.arguments formed code.sort rfl (u := i) (v := ty) rfl rfl
  rw [SpaceSemantics.matchBinding_ordinary _ _ _ (by intro a eq; cases eq)] at remember
  have eq := Serial.fresh_value (by rfl) remember
  subst inner
  obtain ⟨_,_,_,lets,valid,step⟩ := Gives.bind rest
  rw [SpaceSemantics.matchBinding_ordinary _ _ _ (by intro a eq; cases eq)] at valid
  obtain ⟨rfl,rfl⟩ := Serial.match_literal (.grounded _) valid
  exact ⟨_,_,_,lookup,lets,step⟩

theorem offered (code : Code p) {extra : Bool}
    (seen : b.lookup "constant" = some (constant c ps ty))
    (name : b.lookup "c" = some c)
    (run : Gives p s b (rows extra) t out) : t = s ∧ out = batch c ps ty extra := by
  obtain ⟨_,_,_,read,tail,rfl⟩ := Gives.cons run
  obtain ⟨rfl,rfl⟩ := read.lookup seen
  cases extra with
  | false =>
    obtain ⟨rfl,eq⟩ := Gives.empty_data tail
    cases eq
    exact ⟨rfl,rfl⟩
  | true =>
    obtain ⟨_,_,_,value,empty,eq⟩ := Gives.cons tail
    obtain ⟨_,arg,rfl⟩ := Gives.unary rfl code.data value
    obtain ⟨rfl,rfl⟩ := arg.lookup name
    obtain ⟨rfl,unused⟩ := empty.empty_data
    cases unused
    cases eq
    exact ⟨rfl,rfl⟩


/-- Formation and every attached claim precede the question about the
library name. The answer determines the entire proposed batch. -/
theorem emitted (code : Code p)
    (invocation : Invokes p s "kernel:facts" [goal c ps ty claims,i,j,ks] t [out]) :
    ∃ checked afterClaims level reply,
      Invokes p s "kernel:sort-of" [i,ty] checked [level] ∧
      Gives p checked (("_l",level)::opened c ps ty (initial c ps ty claims i j ks))
        obligations afterClaims (Effects.boolean true) ∧
      Invokes p afterClaims "kernel:axiom-role" [constant c ps ty] t [reply] ∧
      out = batch c ps ty (!(reply == Effects.boolean true)) := by
  obtain ⟨mid,before,l,sort,agree,act⟩ := prepared code invocation
  obtain ⟨temp,value,role,chosen⟩ := Gives.branch act
  have seen := Gives.argument role code.role rfl (v := constant c ps ty) rfl
  split at chosen
  · rename_i h
    obtain ⟨rfl,rfl⟩ := offered (c := c) (ps := ps) (ty := ty) (extra := false) code rfl rfl chosen
    exact ⟨_,_,_,_,sort,agree,seen,by rw [h]; rfl⟩
  · rename_i h
    obtain ⟨rfl,rfl⟩ := offered (c := c) (ps := ps) (ty := ty) (extra := true) code rfl rfl chosen
    exact ⟨_,_,_,_,sort,agree,seen,by rw [Bool.eq_false_iff.mpr h]; rfl⟩

/-- The extra assumption is carried into the actual declaration
call. The accepted witness cannot choose whether to disclose it. -/
theorem published (reader : ProofPublication.Code p) (code : Code p)
    {mode : Profile}
    (pending : s.cells "&kernel:asked" = some (goal c ps ty claims))
    (success : Invokes p s "kernel:hear-with" [mode.name,proof i j ks] t [accepted]) :
    ∃ checked afterClaims level afterChecks afterNames after receipt cleared reply,
      let proposed := batch c ps ty (!(reply == Effects.boolean true))
      Invokes p s "kernel:sort-of" [i,ty] checked [level] ∧
      Gives p checked (("_l",level)::opened c ps ty (initial c ps ty claims i j ks))
        obligations afterClaims (Effects.boolean true) ∧
      Invokes p afterClaims "kernel:axiom-role" [constant c ps ty] afterChecks [reply] ∧
      Gives p afterChecks (("facts",proposed)::("goal",goal c ps ty claims)::
        ProofPublication.Syntax.atProof mode.name i j ks)
        ProofPublication.Syntax.names afterNames (Effects.boolean false) ∧
      Invokes p afterNames "kernel:permission" [mode.name,goal c ps ty claims,proposed]
        afterNames [allow] ∧
      Invokes p afterNames "kernel:declare" [proposed] after [receipt] ∧
      Invokes p after "kernel:ask" [.symbol "Nothing"] t [cleared] ∧
      (reply ≠ Effects.boolean true → mode = .unrestricted) := by
  obtain ⟨_,_,_,_,_,_,_,facts,names,gate,declared,cleared⟩ :=
    ProofPublication.only_after reader pending success
  obtain ⟨_,_,_,reply,formation,valid,role,rfl⟩ := emitted code facts
  obtain ⟨rfl,decision⟩ := reader.gate.answer gate
  refine ⟨_,_,_,_,_,_,_,_,_,formation,valid,role,names,gate,declared,cleared,?_⟩
  intro ne
  have mismatch : (reply == Effects.boolean true) = false :=
    Bool.eq_false_iff.mpr (fun h => ne (eq_of_beq h))
  rw [mismatch] at decision
  cases mode <;> first | rfl | cases decision

theorem standard (reader : ProofPublication.Code p) (code : Code p)
    (pending : s.cells "&kernel:asked" = some (goal c ps ty claims))
    (success : Invokes p s "kernel:hear-with" [Profile.standard.name,proof i j ks] t [accepted]) :
    ∃ checked afterClaims level afterChecks afterNames after receipt cleared,
      Invokes p s "kernel:sort-of" [i,ty] checked [level] ∧
      Gives p checked (("_l",level)::opened c ps ty (initial c ps ty claims i j ks))
        obligations afterClaims (Effects.boolean true) ∧
      Invokes p afterClaims "kernel:axiom-role" [constant c ps ty] afterChecks [Effects.boolean true] ∧
      Invokes p afterNames "kernel:declare" [batch c ps ty false] after [receipt] ∧
      Invokes p after "kernel:ask" [.symbol "Nothing"] t [cleared] := by
  obtain ⟨_,_,_,_,_,_,_,_,reply,formation,valid,role,_,_,declared,cleared,extra⟩ :=
    published reader code pending success
  have eq : reply = Effects.boolean true := by
    by_contra ne
    cases extra ne
  subst reply
  rw [beq_self_eq_true] at declared
  exact ⟨_,_,_,_,_,_,_,_,formation,valid,role,declared,cleared⟩

end CheckedAssumptions
end Mettapedia.Validation.Lean.PeTTa
