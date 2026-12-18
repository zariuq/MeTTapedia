module

public import Mettapedia.GSLT.Compilation.Correctness.FormationLawApplications
public import Mettapedia.GSLT.Compilation.Correctness.FormationLawWitnesses

/-!
# Formation equation controls on source-selected declarations
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.FormationLaws.Controls

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FormationLaws
open Patterns.Closed

open FormationLaws.Patterns.Exclusion
def lit (s : String) : Pattern := .apply s []
def left := lit "Left"
def right := lit "Right"
def aliasTerm := lit "Alias"
def other := lit "Other"
def here := lit "Here"
def there := lit "There"
def finished := lit "Done"
def wrap (x : Pattern) : Pattern := .apply "Wrap" [x]

variable (p : Program)
def law (j : Nat) (args : List Pattern) (proofs : List Proposal) : Proposal :=
  .apply (p.original.length+j) args proofs
def leftForm := byName p "LeftForm"
def rightForm := byName p "RightForm"
def otherForm := byName p "OtherForm"
def aliasForm := byName p "AliasForm"
def same (x : Pattern) : Proposal := law p 0 [x] [leftForm p,rightForm p]
def cross (x : Pattern) : Proposal := law p 1 [x] [leftForm p,otherForm p]
def checked : Proposal := law p 2 [here] [rightForm p,leftForm p]
def cited (j : Nat) : Proposal := law p j [finished,here]
  [byName p "PermitStart",byName p "PermitDone",if j = 3 then leftForm p else rightForm p,aliasForm p]


open Judgments.Meaning (declIndex places)

def excludes (p : Program) : Bool :=
  match declIndex p.declarations "convertible" with
  | none => false
  | some i =>
    (places p.declarations[i]).length == 3 &&
      rejects p (asking "convertible" "Left" "Other") &&
      rejects p (asking "convertible" "Right" "Alias") &&
      rejects p ⟨"convertible",[left,right,there]⟩

/-- An exclusion certificate for the selected declaration rules out
all proofs of the cross-index and unlicensed requests, at any answer
index. It also rules out changing the index of the first equation. -/
theorem excluded {p : Program} (computed : excludes p) (g : Patterns.Guards) (n : Nat) :
    ∃ i, declIndex p.declarations "convertible" = some i ∧
      (∀ x : Pattern, ¬ Answer (Patterns.model g) p.declarations p.inferences
        ⟨n,[],(i,[left,other,x])⟩) ∧
      (∀ x : Pattern, ¬ Answer (Patterns.model g) p.declarations p.inferences
        ⟨n,[],(i,[right,aliasTerm,x])⟩) ∧
      ¬ Answer (Patterns.model g) p.declarations p.inferences ⟨n,[],(i,[left,right,there])⟩ := by
  unfold excludes at computed
  split at computed <;> try contradiction
  rename_i i decl
  simp only [Bool.and_eq_true,beq_iff_eq] at computed
  obtain ⟨⟨⟨arity,both⟩,missing⟩,changed⟩ := computed
  refine ⟨i,decl,any_index decl arity rfl rfl both,any_index decl arity rfl rfl missing,?_⟩
  apply refused (a := fun _ => none) changed
  unfold Judgments.Meaning.readCall
  simp only [decl,Option.bind_some]
  generalize places p.declarations[i] = ts at arity ⊢
  obtain ⟨A,B,C,rfl⟩ : ∃ A B C, ts = [A,B,C] := List.length_eq_three.mp arity
  rfl

#print axioms excluded

def base (p : Program) : Except String Unit := do
  let eq := run p .empty 1 "convertible"
  unless p.original.length + p.conversions.length + 1 == p.signature.rules.length &&
    (language p.rows).equations.isEmpty do throw "unexpected structural equation or lost step"
  unless excludes p do throw "a formation exclusion has no certificate"
  unless eq [left,right,here] (same p here) && eq [other,other,there] (otherForm p) do
    throw "missing formed equality"
  if eq [left,right,there] (same p there) || eq [left,other,here] (cross p here) ||
      eq [left,other,there] (cross p there) then throw "changed or mismatched index accepted"
  unless eq [right,left,here] (checked p) do throw "typed movement premise did not fire"
  unless eq [left,aliasTerm,here] (cited p 3) do throw "premise order or result binding changed"
  if eq [right,aliasTerm,here] (cited p 4) then throw "missing permit accepted"
  unless eq [wrap left,wrap right,here]
      (byName p "WrapCongruence" [left,right,here] [same p here]) do
    throw "missing typed congruence"
  if eq [wrap left,wrap right,there]
      (byName p "WrapCongruence" [left,right,there] [same p here]) then
    throw "congruence forgot its child's index"

def joined (p : Program) : Except String Unit := do
  let args := [lit "Red",lit "Green",lit "Local"]
  let children := [byName p "RedForm",byName p "GreenForm"]
  unless run p .empty 1 "signalEq" args (law p 5 [lit "Local"] children) do
    throw "missing second SameIndex"
  if run p .empty 1 "signalEq" args (law p 0 [lit "Local"] children) then
    throw "two distinct source occurrences of SameIndex were identified"
  unless p.conversions.map (·.position) == [0,1,2,3,4,5] do throw "joined law positions"

namespace Older


def seed : Pattern := .apply "Seed" []
def fiber : Pattern := .apply "Here" []
def lambda : Pattern := .apply "Lam" [.lambda none (.bvar 0)]
def oldApp : Pattern := .apply "App" [lambda,seed]
def old (p : Program) (slot : Nat) (idx : Pattern) : Proposal :=
  let name := byName p "NameForm" [.bvar 0] [.hyp slot]
  let func := byName p "LamForm" [.bvar 0] [name]
  let value := byName p "SeedForm"
  let formed := byName p "AppForm" [lambda,seed] [func,value]
  .apply p.original.length [seed,.bvar 0,idx] [formed,value]


def beta (p : Program) : Except String Unit := do
  let ask := run p .empty 1 "convertible" [oldApp,seed,fiber]
  unless ask (old p 0 fiber) do throw "the scoped beta proof failed"
  if ask (old p 1 fiber) || ask (old p 0 seed) then throw "wrong scope or wrong sort"

def structural (p : Program) : Except String Unit := do
  unless p.conversions.isEmpty && (language p.rows).equations.length == 2 do
    throw "an unmarked structural law was moved"
  let aliasOfSeed := Pattern.apply "Alias" [seed]
  let seedP := byName p "SeedForm"
  let aliasP := byName p "AliasForm" [seed,fiber] [seedP]
  let proof := byName p "Guard" [aliasOfSeed,seed,fiber] [aliasP,seedP]
  unless run p .empty 1 "convertible" [aliasOfSeed,seed,fiber] proof do
    throw "a repeated structural premise was lost"
  let expr := TypeExpr.base "Expr"
  unless (structuralTest p .empty expr expr seed other).run 1 do
    throw "missing original structural equality"
  let bad := byName p "Guard" [seed,other,fiber] [seedP,otherForm p]
  if run p .empty 1 "convertible" [seed,other,fiber] bad then
    throw "a guarded call ignored a mismatched child"

end Older

end Mettapedia.Validation.GSLT.FormationLaws.Controls
