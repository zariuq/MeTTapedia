module

public import Mettapedia.GSLT.Compilation.Correctness.ScopedComputationControls

/-!
# Interactions between context, input instances and table answers

A table can read the application of one parameter and supply another
in a single field. The reader distinguishes a bound variable of an
outer collection from a binder introduced only in the inspected term.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.GuardExamples

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep Engine
open RequestInputControls (yes)
open ScopedComputationControls.Tables (twice idArgs flipArgs ty)

def f := Pattern.fvar "F"
def g := Pattern.fvar "G"
def pair (s t : Pattern) := Pattern.apply "pair" [s,t]
def first := Pattern.bvar 1
def second := Pattern.bvar 0
def both := pair first second
def diagonal := pair second second

def mixed : RewriteRule where
  name := "Mixed"
  left := twice f
  right := twice g
  typeContext := [("F",ty),("G",ty)]
  premises := [.relationQuery "edge" [pair (.lambda none f) (twice g)]]
  bindings := some {
    dependencies := [("F",[ty,ty]),("G",[ty,ty])]
    occurrences := [⟨"F",.left,[0,0],idArgs⟩,
      ⟨"F",.premise 0 0 0,[0,0],[second,second]⟩,
      ⟨"G",.premise 0 0 0,[1,0,0],idArgs⟩,⟨"G",.right,[0,0],flipArgs⟩] }

def data (sent : Pattern) : RelationEnv where
  tuples key args := if key == "edge" && args == [pair (.lambda none diagonal) (twice g)] then
    [[pair (.lambda (some "u") sent) (twice both)]] else []

def atoms : Bindings := [("F",both)]
def reply : Witness := .rule 0 atoms [.base (("G",both)::atoms)]
def single (r : RewriteRule) := LanguageDef.Source.ofRows "Observe" [] [] [] [r]

theorem diagonal_checked :
    checkStep (data diagonal) (single mixed) (twice both) reply = some (twice (pair second first)) ∧
    checkStep (data both) (single mixed) (twice both) reply = none := by decide +kernel

theorem diagonal_fires (select : Nat → Bool) :
    ScopedContexts.fires .presentation select (ScopedContexts.compile (data diagonal) (single mixed))
      (twice both) reply (twice (pair second first)) :=
  (ScopedContexts.fires_iff ..).mpr ((checkStep_eq_some_iff ..).mp diagonal_checked.1)

def identityAt (hint : String) := Pattern.lambda (some hint) second
def columns : RewriteRule :=
  ⟨"Columns",[("x",ty)],[.relationQuery "two" [.fvar "x",.fvar "x"]],yes,.fvar "x",none⟩

def entries (other : Pattern) : RelationEnv where
  tuples _ _ := [[identityAt "left",other]]

def spellings := Witness.rule 0 [] [.base [("x",identityAt "left")]]

theorem label_independence :
    checkStep (entries (identityAt "right")) (single columns) yes spellings = some (identityAt "left") ∧
    checkStep (entries (.lambda (some "left") first)) (single columns) yes spellings = none := by
  decide +kernel

def bag (xs : List Pattern) (rest : Option String := none) := Pattern.collection .hashBag xs rest
def wrapped (v : Pattern) := Pattern.lambda (some "x") (bag [v])
def under (p : Premise) : RewriteRule :=
  ⟨"Each",[("xs",.collection .hashBag ty)],[.forAll "xs" "m" p],
    .lambda (some "x") (bag [] (some "xs")),yes,none⟩
def eachProof (v : Pattern) : Witness :=
  let bs : Bindings := [("xs",bag [v])]
  .rule 0 bs [.forAll [.base (bindParameter bs "m" v)]]

def fresh (p : Pattern) := under (.freshness ⟨"m",p⟩)
def shadowed := Pattern.lambda (some "x") second
def outside := Pattern.lambda (some "x") first

theorem member_fresh :
    checkStep RelationEnv.empty (single (fresh (.fvar "free"))) (wrapped second)
      (eachProof second) = some yes ∧
    checkStep RelationEnv.empty (single (fresh shadowed)) (wrapped second)
      (eachProof second) = some yes ∧
    checkStep RelationEnv.empty (single (fresh outside)) (wrapped second)
      (eachProof second) = none := by decide +kernel

def readMember := under (.relationQuery "one" [.lambda (some "x") (.fvar "m")])
def memberTable (answer : Pattern) : RelationEnv where tuples _ _ := [[answer]]

theorem member_under_binder :
    checkStep (memberTable outside) (single readMember) (wrapped second)
      (eachProof second) = some yes ∧
    checkStep (memberTable shadowed) (single readMember) (wrapped second)
      (eachProof second) = none := by decide +kernel

def applied : RewriteRule where
  name := "Avoid"
  left := .apply "choose" [.fvar "n", .fvar "m",twice f]
  right := yes
  typeContext := [("n",ty),("m",ty),("F",ty)]
  premises := [.freshness ⟨"n",f⟩]
  bindings := some {
    dependencies := [("F",[ty,ty]),("n",[]),("m",[])]
    occurrences := [⟨"F",.left,[2,0,0],idArgs⟩,
      ⟨"F",.premise 0 0 0,[],[.fvar "n",.fvar "m"]⟩] }

def choose (v : Pattern) := Pattern.apply "choose" [.fvar "a",.fvar "b",twice v]
def applicationProof (v : Pattern) : Witness :=
  let bs : Bindings := [("m",.fvar "b"),("F",v),("n",.fvar "a")]
  .rule 0 bs [.base bs]

theorem depends_on_argument :
    checkStep RelationEnv.empty (single applied) (choose first) (applicationProof first) = some yes ∧
    checkStep RelationEnv.empty (single applied) (choose second) (applicationProof second) = none := by
  decide +kernel

#print axioms diagonal_checked
#print axioms diagonal_fires
#print axioms label_independence
#print axioms member_fresh
#print axioms member_under_binder
#print axioms depends_on_argument

end Mettapedia.GSLT.Compilation.Correctness.GuardExamples
