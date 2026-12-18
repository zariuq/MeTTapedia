module

public import Mettapedia.GSLT.Compilation.Correctness.InferenceVisitPrograms
public import Mettapedia.GSLT.Compilation.Correctness.ModuleNotation
meta import Mettapedia.GSLT.Compilation.Correctness.ModuleNotation
meta import Mettapedia.GSLT.Compilation.Correctness.InferenceVisitPrograms

/-!
# Two calls to the same inference with different collection readings

Both `Red` and `Blue` introduce a bare vector of elements of sort `A` at
sort `A`. One inference concludes `givenItem(["First"])`. The other needs
`givenItem("Red"(["First"]))` and `givenItem("Blue"(["First"]))`, in that order.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.InferenceVisits.Controls

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open ModuleGrammar.Proofs (Assembly select)
open FamilyFormation (Site Request)
open FamilyFormation.Replay (Ticket Instruction check)

def text := r#"
Module IndexedCarriers {
  Theory Syntax() {
    Types { A; Index; }
    Terms {
      First . |- "first" : A;
      Red . items:Vec(A) |- "[" items sep(",") "]" : A ![bare];
      Blue . items:Vec(A) |- "(" items sep(",") ")" : A ![bare];
      Here . |- "here" : Index;
      There . |- "there" : Index;
    }
    Judgments {
      conv(A, A) -> (Index);
      givenItem(A);
      both();
      underScope();
    }
    Formation { A : conv; }
    Inferences {
      BlueFirst . |- conv("Blue"(["First"]), "Blue"(["First"]), "Here");
      RedTwo . |- conv("Red"(["First", "First"]), "Red"(["First", "First"]), "Here");
      Give . |- givenItem(["First"]);
      Combine . | givenItem("Red"(["First"])), givenItem("Blue"(["First"])) |- both();
      Under . | fresh x:A in {with givenItem([x]) in {givenItem([x])}} |- underScope();
    }
    Terms { Green . items:Vec(A) |- "green" items : A ![bare]; }
    Equations {
      Grow . |- "Blue"(["First"]) = ["First", "First"];
      Trim . |- ["First", "First", "First"] = ["First"];
    }
  }
  Theory Notice() {
    Types { Signal; }
    Terms { Ping . |- "ping" : Signal; }
    Judgments { notice(Signal); }
    Inferences { Announce . |- notice("Ping"); }
  }
  Theory Add(base:Syntax) {
    (Notice() \/ base)
    Terms { Gold . items:Vec(A) |- "gold" items : A ![bare]; }
    Inferences {
      GreenTwo . |- conv("Green"(["First", "First"]), "Green"(["First", "First"]), "Here");
    }
  }
  Theory Extended() { Add(Syntax()) }
  Theory Reuse() {
    Extended()
    Judgments { mixed(); }
    Inferences {
      TwoColors . |
        conv("Blue"(["First"]), "Red"(["First", "First"]), "Here"),
        conv("Blue"(["First"]), "Green"(["First", "First"]), "Here")
        |- mixed();
    }
  }
  theory Syntax()
}
"#

variable (s : Assembly)

def issued : List (Site (expanded s)) :=
  (List.finRange (expanded s).rules.length).flatMap fun j =>
    SortEnumeration.sites s.typed.context.families (expanded s) j 0

def operands {i : Position s} (v : Visit s i) : Option (List String) := do
  let groups ← v.replay.toOption
  return groups.map Prod.fst

abbrev caller : Frame (ParametricSource.objects (expanded s) Empty) :=
  ⟨Empty,Empty.elim⟩

def guards : GuardedPremises.Interpretation (caller s) where
  elements := by
    letI : DecidableEq (Mettapedia.GSLT.LanguageDef.Parametric.Schemes.ofList
        (expanded s).constructors).Site :=
      inferInstanceAs (DecidableEq (Fin (expanded s).constructors.length))
    exact PremiseValues.canonical (caller s)
  atom _ := none

abbrev Goal := Request (expanded s) (caller s)
abbrev Key := Ticket (expanded s) (caller s)
abbrev Op := Instruction (expanded s) (caller s)

/-- Supply the unique empty assignment only to actual closed declarations. -/
def closed (t : Site (expanded s)) : Option (Goal s × Key s) := do
  if noTypes : ((expanded s).rules.get t.position).names = [] then
    if noVars : (FamilyFormation.SourceBindings.env t).context = [] then
      let σ : FamilyFormation.ArgumentsAt (expanded s) (V := Empty) t.position := fun x =>
        False.elim (List.ne_nil_of_mem x.property noTypes)
      let values : FamilyFormation.SourceBindings.Candidate t σ (caller s) [] := fun i =>
        False.elim ((Nat.not_lt_zero _) (i.isLt.trans_eq (congrArg List.length noVars)))
      let θ ← FamilyFormation.SourceBindings.read t σ (caller s) [] values
      let answer := GuardedPremises.supply θ (GuardedPremises.unit (caller s))
        (GuardedPremises.empty (caller s)) (SortInstantiation.atContext σ t.body.2)
      return (⟨[],[],answer⟩,.rule t [] σ values)
    else none
  else none

def atOrdinal (i : Nat) : List (Site (expanded s)) :=
  (issued s).filter fun t => (source s t.position).1.val == i

def readings (names : List String) (start : Nat) : Bool :=
  let raw := List.finRange (base s).rules.length
  let counts := if start == 0 then [1,1,2,1,4] else [1,1,1,2,1,4,1]
  raw.map (fun i => (atLevel s i 0).length) == counts &&
    raw.map (fun i => (atOrdinal s i.val).length) == counts &&
    (atOrdinal s (start+2)).map (fun t => operands s (localize s t)) ==
      names.map (fun name => some ["givenItem",name,"First"]) &&
    (atOrdinal s (start+3)).map (fun t => operands s (localize s t)) ==
      [some ["givenItem","Red","First","givenItem","Blue","First","both"]] &&
    (atOrdinal s (start+4)).map (fun t => operands s (localize s t)) ==
      names.flatMap fun x => names.map fun y => some ["givenItem",x,"givenItem",y,"underScope"]

def child (q : Goal s) (t : Key s) : List (Op s) :=
  [.push q,.enter t,.yield (),.pop ()]

def children (root : Key s) (x y : Goal s × Key s) : List (Op s) :=
  [.enter root] ++ child s x.1 x.2 ++ child s y.1 y.2 ++ [.yield ()]

def report : Actor s → Nat × String × String
  | .declaration ⟨i,v⟩ => (i.val,v.origin.owner,v.origin.inference.name)
  | .hypothesis i => (i,"","")

def actors (ops : List (Op s)) := (ops.filterMap (actor s (caller s))).map (report s)

def combine (start : Nat) : Option Bool := do
  let leaves ← (atOrdinal s (start+2)).mapM (closed s)
  let x :: y :: _ := leaves | none
  let [both] := atOrdinal s (start+3) | none
  let (q,parent) ← closed s both
  let moves := children s parent x y
  let run := check (expanded s) (caller s) (guards s) q
  let name := "IndexedCarriers.Syntax"
  let pairs := leaves.zipIdx.all fun (u,i) => leaves.zipIdx.all fun (v,j) =>
    run (children s parent u v) == (i == 0 && j == 1)
  return pairs && run moves &&
    actors s moves == [(start+3,name,"Combine"),(start+2,name,"Give"),(start+2,name,"Give")] &&
    !run (children s parent x (y.1,x.2)) &&
    !run (children s parent (x.1,y.2) y) &&
    !run ([.enter parent] ++ child s x.1 x.2 ++ [.yield ()])

def under (start : Nat) (t : Site (expanded s)) : Option Bool := do
  let (q,key) ← closed s t
  let reader := FamilyFormation.Replay.reader (expanded s) (caller s) (guards s) (fun _ _ => True)
  let (_, .invoke request _) ← reader.clause q key | none
  let enter := fun (i : Nat) (r : Goal s) => [.enter key] ++
    child s r (.hypothesis i) ++ [.yield ()]
  let run := check (expanded s) (caller s) (guards s) q
  let moves := enter 0 request
  guard (q.context.isEmpty && q.hypotheses.isEmpty &&
    request.context.length == 1 && request.hypotheses.length == 1)
  guard (actors s moves == [(start+4,"IndexedCarriers.Syntax","Under"),(0,"","")])
  guard (!run (enter 1 request) && !run (enter 0 {request with hypotheses := []}))
  return run moves

/-- Among all formed assumption and child pairs, a local hypothesis
closes just the diagonal. The other combinations still form declarations. -/
def inspect (start : Nat) : Option Bool := do
  let names := ["Red","Blue"]
  let results ← (atOrdinal s (start+4)).mapM (under s start)
  let diagonal := names.flatMap fun x => names.map fun y => x == y
  return readings s names start && (← combine s start) && results == diagonal

def verify : Option Bool := do
  let reader ← ModuleGrammar.Notation.moduleReader
  let docs ← reader.packed ⟨[],text⟩ 4096 ModuleGrammar.Proofs.decode
  guard (!docs.isEmpty)
  let results ← docs.mapM fun pair => do
    let src := pair.2
    let start ← select src
    let finish ← select {src with main := src.main.select ["Extended"]}
    return (← inspect start 0) && (← inspect finish 1)
  return results.all id

#guard verify == some true

end Mettapedia.GSLT.Compilation.Correctness.InferenceVisits.Controls
