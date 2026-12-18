module

public import Mettapedia.GSLT.Compilation.Correctness.PrincipalMovements
public import Mettapedia.OSLF.MeTTaIL.ReferenceStepWitnessEquality
public import Mettapedia.Validation.GSLT.AuthoredMotion
public import Mettapedia.Validation.GSLT.DependentJudgments
meta import Mettapedia.GSLT.Compilation.Correctness.PrincipalMovements
meta import Mettapedia.OSLF.MeTTaIL.ReferenceStepWitnessEquality
meta import Mettapedia.Validation.GSLT.AuthoredMotion
meta import Mettapedia.Validation.GSLT.DependentJudgments

/-!
# Generating a later field in the fibre selected by the first

The same declaration is used at an open index and at a closed one.
A stale argument has a readable result and a rigid conflict inside it.
A different display of the index by a beta redex is convertible.

Return and Reset both produce tickets. Their fibres differ, and each
proof is accepted at its own computed output. Mix has a grammatical
target with an invalid argument and cannot supply an answer.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.PrincipalApplications

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.DependentJudgments
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (Witness witnessEq)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Validation.GSLT.DependentJudgments (literal allowance report)

local instance : DecidableEq Witness := witnessEq

def source := r#"Module Indexed {
  Theory Data() {
    Inductives {
      Index parameters () indices () : Type {
        Zero () : Index;
      }
      Ticket parameters () indices (i : Index) : Type {
        Issue (i : Index) : Ticket i;
        Relay (i : Index, p : Ticket i) : Ticket i;
      }
    }
    Operations {
      Make (i : Index, f : [j : Index] Ticket j) : Ticket i;
      Bundle (i : Index, xs : Vec (Ticket i)) : Ticket i;
    }
    Judgments { audit[i : Index] -> [p : Ticket i]; }
    Inferences { Direct[i : Index] |- audit(i, "Issue"(i)); }
    Rewrites {
      Return . i:Index, p:Ticket |- "Relay"(i,p) ~> "Issue"(i);
      Reset . i:Index, p:Ticket |- "Relay"(i,p) ~> "Issue"("Zero"());
      Mix . i:Index, p:Ticket |- "Relay"(i,p) ~> "Relay"(i,"Issue"("Zero"()));
    }
  }
  theory Data()
}"#

def ticket {n : Nat} (index : Term n) : Term n := .app (literal "Ticket") index
def zero := Pattern.apply "Zero" []
def localIndex := Pattern.bvar 0
def issue (p : Pattern) := Pattern.apply "Issue" [p]

def inspect (files : ModuleGrammar.Files Atom) : Decode Nat := do
  let r ← SharedJudgments.read files
  let program ← r.objects
  let L := r.language
  let e := L.entry
  let fuel := allowance e
  unless (propose e fuel L.declarations).any (replay e L.declarations) do
    throw "the registered declarations did not verify"
  let Γ : Context 1 := .snoc .nil (literal "Index")
  let openType : Term 1 := ticket (.var 0)
  let fixedType : Term 1 := ticket (literal "Zero")
  let sectionTy : Term 1 := .pi (literal "Index") (ticket (.var 0))
  let correctBody := Pattern.lambda (some "j") (issue (.bvar 0))
  let captured := Pattern.lambda (some "j") (issue (.bvar 1))
  let unresolved := Pattern.lambda (some "j") (issue (.fvar "j"))
  let empty := Pattern.collection .vec [] none
  let singleton := fun p => Pattern.collection .vec [issue p] none
  let values := fun a : Term 1 =>
    if a == literal "Index" then [localIndex,zero]
    else if a == openType then [issue zero,issue localIndex]
    else if a == fixedType then [issue zero]
    else if a == sectionTy then [captured,unresolved,correctBody]
    else if a == ConstructorNames.collTy .vec openType then
      [singleton zero,empty,singleton localIndex]
    else []
  let generated := Objects.generate e Γ "Relay" values fuel 0
  let sections := Objects.generate e Γ "Make" values fuel 0
  let vectors := Objects.generate e Γ "Bundle" values fuel 0
  let good := [localIndex,issue localIndex]
  let closed := [zero,issue zero]
  let stale := Pattern.apply "Relay" [localIndex,issue zero]
  let correct := Pattern.apply "Relay" good
  let beta := ticket (.app (.lam (.var 0)) (.var 0))
  let admit := fun p a => (Objects.admitWith e Γ p a (propose e fuel)).isSome
  let caller : r.Caller := ⟨1,Γ,[]⟩
  let give := propose e fuel
  let some scope := give caller.requirements | throw "no scope evidence"
  let some supply := r.submit caller scope [] | throw "scope did not verify"
  let some input := Objects.admitWith e caller.context correct openType give
    | throw "input did not verify"
  let some original := r.boundary caller openType openType | throw "missing input sort"
  let hints := input.advice fixedType fuel
  let domain : Objects.Domain := Objects.ordinary e
  let outputs := program.answers original .empty domain supply hints correct 1
  let [_,reset] := outputs | throw "expected Return followed by Reset"
  let some result := Objects.principal e caller.depth reset.2.1 | throw "missing declared result"
  let some shifted := r.boundary caller openType result | throw "missing shifted sort"
  let same := program.moves original .empty domain supply hints input give 1
  let changed := program.moves shifted .empty domain supply hints input give 1
  let frame := fun (offers : List program.Offer) => offers.map (·.position.val)
  report "generation" [
    ("application category", (Objects.generateAt e Γ "Relay" (.base "Ticket") values fuel 0).contains good),
    ("other category", (Objects.generateAt e Γ "Relay" (.base "Index") values fuel 0).isEmpty),
    ("same order and occurrences",
      Objects.generateAt e Γ "Relay" (.base "Ticket") values fuel 0 == generated.map Prod.fst),
    ("unresolved field", !sections.any fun z => z.1.contains unresolved),
    ("missing operation", (Objects.generateAt e Γ "Unknown" (.base "Ticket") values fuel 0).isEmpty),
    ("open index",generated.contains (good,openType)),
    ("closed index",generated.contains (closed,fixedType)),
    ("reject stale fields",generated.all fun row => row == (good,openType) || row == (closed,fixedType)),
    ("visible type",Objects.principal e 1 stale == some openType),
    ("inner conflict",Objects.mismatch e Γ stale openType 1 == some [2]),
    ("stale root",Objects.mismatch e Γ correct fixedType 0 == some []),
    ("unchanged shape",Objects.shape e fixedType == some (.base "Ticket") &&
      Objects.shape e openType == Objects.shape e fixedType),
    ("displayed beta",admit correct beta && (Objects.mismatch e Γ correct beta 1).isNone),
    ("valid receipt",admit correct openType),
    ("stale receipt",!admit stale openType),
    ("dependent section",sections.contains ([localIndex,correctBody],openType)),
    ("wrong binder",!sections.any fun z => z.1.contains captured),
    ("empty vector",vectors.contains ([localIndex,empty],openType)),
    ("indexed member",vectors.contains ([localIndex,singleton localIndex],openType)),
    ("stale member",!vectors.contains ([localIndex,singleton zero],openType)),
    ("member conflict",Objects.mismatch e Γ (.apply "Bundle" [localIndex,singleton zero])
      openType 2 == some [2,2]),
    ("nullary",Objects.generate e Γ "Zero" values fuel 0 == [([],literal "Index")]),
    ("bad scope",(Objects.generate e (.snoc .nil (literal "Zero")) "Zero" values fuel 0).isEmpty),
    ("arity",(Objects.principal e 1 (.apply "Relay" [localIndex])).isNone),
    ("unbound",(Objects.principal e 1 (.apply "Issue" [.bvar 1])).isNone),
    ("zero fuel",(Objects.generate e Γ "Relay" values 0 0).isEmpty),
    ("two admissible target terms",
      outputs.map (fun x => (x.2.1,frame x.2.2)) == [(issue localIndex,[0]),(issue zero,[1])]),
    ("calculated reset index",result == fixedType),
    ("original dependent boundary",same.map (fun z => (z.target,frame z.data)) == [(issue localIndex,[0])]),
    ("computed dependent boundary",changed.map (fun z => (z.target,frame z.data)) == [(issue zero,[1])]),
    ("unchanged proof",outputs.map Prod.fst == same.map (·.proof) ++ changed.map (·.proof))]

def check : Decode Nat := do
  let [files] ← AuthoredMotion.chart source | throw "ambiguous source"
  inspect files

#guard check.toOption == some 31

end Mettapedia.Validation.GSLT.PrincipalApplications
