module

public import Mettapedia.GSLT.Compilation.ModuleProgram
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.GSLT.LanguageDef.ModuleSource.CheckedBindingRead
public meta import Mettapedia.GSLT.Compilation.ModuleProgram
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.CheckedBindingRead
-- the kernel decisions read elaborated equation rows, whose names carry their index
-- (`Rename@0`, rendered by Nat.repr, which is not exposed upstream)
import all Init.Data.Repr

/-! # Source binder scope and the sort of a grammar field

A fixed abstraction slot expects a particular argument type. A function
may also appear in a simple field of arrow type. Scope checking of the
authored names precedes erasure even if the erased term has the right sort.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option cbv.maxSteps 3000000
set_option maxRecDepth 8192
namespace Mettapedia.GSLT.Compilation.BindingAdmissionControls

open Mettapedia.OSLF.MeTTaIL
open Syntax
open LanguageDef.ModuleSource
open scoped Commands
open Mettapedia.OSLF.MeTTaIL.LanguageDefDSL in
Module BinderRows {
  Theory Grammar() {
    Types { A; }
    Terms {
      EmptyTerm . |- "u" : A;
      Box . ^body:[A -> A] |- "box" body : A;
      PairBox . ^body:[A -> A -> A] |- "pairbox" body : A;
      Value . body:A |- "value" body : A;
      Function . body:A -> A |- "function" body : A;
    }
  }
  Theory Fixed() { Grammar() Rewrites { Go : (Box ^x.x) ~> "EmptyTerm"; } }
  Theory Curried() { Grammar() Rewrites { Go : (PairBox ^x.^y.x) ~> "EmptyTerm"; } }
  Theory PairSpelling() { Grammar() Rewrites { Go : (PairBox ^[x,y].x) ~> "EmptyTerm"; } }
  Theory SimpleArrow() { Grammar() Rewrites { Go : (Function ^x.x) ~> "EmptyTerm"; } }
  Theory Scalar() { Grammar() Rewrites { Go : (Value ^x.x) ~> "EmptyTerm"; } }
  Theory TooMany() { Grammar() Rewrites { Go : (Box ^x.^y.x) ~> "EmptyTerm"; } }
  Theory TooManyRight() { Grammar() Rewrites { Go : "EmptyTerm" ~> (Box ^x.^y.x); } }
  Theory PairOver() { Grammar() Rewrites { Go : (Box ^[x,y].x) ~> "EmptyTerm"; } }
  Theory Preserved() { Grammar() Rewrites { Go : (Box ^x.p) ~> (Box ^x.p); } }
  Theory Lost() { Grammar() Rewrites { Go : (Box ^x.p) ~> (Box ^y.p); } }
  Theory AnonymousGrowth() { Grammar() Rewrites { Go : (Box ^.p) ~> (Box ^.(Box ^.p)); } }
  Theory LostEquation() { Grammar() Equations { Rename . |- (Box ^x.p) = (Box ^y.p); } }
  Theory Escaped() { Grammar() Rewrites { Go : (Box ^x.p) ~> (Value p); } }
  Theory EscapedEquation() { Grammar() Equations { Escape . |- (Box ^x.p) = (Value p); } }
  Theory PairAligned() { Grammar() Rewrites { Go : (PairBox ^x.^z.p) ~> (PairBox ^y.^z.p); } }
  Theory PairConflict() { Grammar() Rewrites { Go : (PairBox ^x.^z.p) ~> (PairBox ^z.^y.p); } }
  Theory EquationConflict() { Grammar() Equations { Clash . |- (PairBox ^x.^z.p) = (PairBox ^z.^y.p); } }
  Theory ForwardChoice() { Grammar() Equations { Choice . |- "EmptyTerm" = (Value p); } }
  theory Fixed()
}

protected def entry (theoryName : String) : ModuleData :=
  { BinderRows.module with
    theories := BinderRows.module.theories.filter (fun t => t.name == "Grammar" || t.name == theoryName)
    entry := some ([theoryName],[]) }
open Mettapedia.GSLT.Compilation.BindingAdmissionControls (entry)

protected def compiles (theoryName : String) := (ModuleProgram.compileAt [] (entry theoryName) (.base "A") []).toOption.isSome
open Mettapedia.GSLT.Compilation.BindingAdmissionControls (compiles)

#guard ["Fixed","Curried","PairSpelling","SimpleArrow","Preserved","Lost","LostEquation",
  "PairAligned"].all compiles
#guard ["Scalar","TooMany","TooManyRight","PairOver","Escaped","EscapedEquation","PairConflict",
  "EquationConflict"].all (fun theoryName => !compiles theoryName)

/-- A second lambda necessarily returns a function, so it cannot inhabit
the base codomain demanded by a fixed unary abstraction. -/
theorem wrong_type_at_fixed_slot {l : LanguageDef.Source} {ctx : LanguageDef.WellSorted.FreeTypeContext}
    {bound : List TypeExpr} {b₁ b₂ : Option String} {body : Pattern} {domain : TypeExpr} {result : String} :
    ¬ LanguageDef.WellSorted.HasType l ctx bound (.lambda b₁ (.lambda b₂ body)) (.arrow domain (.base result)) := by
  intro h
  cases h with
  | lambda inner => cases inner

theorem simultaneous_at_fixed_slot {l : LanguageDef.Source} {ctx : LanguageDef.WellSorted.FreeTypeContext}
    {bound : List TypeExpr} {arity : Nat} {names : List String} {body : Pattern} {domain : String} {result : TypeExpr} :
    ¬ LanguageDef.WellSorted.HasType l ctx bound (.multiLambda arity names body) (.arrow (.base domain) result) := by
  intro h
  cases h

protected def sorted (theoryName : String) := (withEntry [] (entry theoryName) (fun n v => inferSorts (represent n v))).toOption
open Mettapedia.GSLT.Compilation.BindingAdmissionControls (sorted)

protected def checked (theoryName : String) : Option (Except CoreReduction.Failure Unit) := (sorted theoryName).map fun t =>
  (CheckedBindingRead.install t.2.1.relationDeclarations t.1).map (fun _ => ())
open Mettapedia.GSLT.Compilation.BindingAdmissionControls (checked)

/-- In Lost and LostEquation the name changes but the entire binder
telescope survives. Escaped uses the same variable outside its binder.
In PairConflict a shared label moves while the other one is missing,
so neither naming nor alignment supplies both arguments. -/
theorem lost_dependency :
    checked "Lost" = some (.ok ()) ∧ checked "Preserved" = some (.ok ()) ∧
    checked "PairAligned" = some (.ok ()) ∧
    checked "Escaped" = some (.error (.outOfScope "Go" "p" "x")) ∧
    checked "PairConflict" = some (.error (.outOfScope "Go" "p" "x")) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem equation_dependency :
    checked "LostEquation" = some (.ok ()) ∧
    checked "EscapedEquation" = some (.error (.outOfScope "Escape@0" "p" "x")) ∧
    checked "EquationConflict" = some (.error (.outOfScope "Clash@0" "p" "x")) := by
  exact ⟨rfl,rfl,rfl⟩

/-- Read both row kinds before the canonical capture declaration is
compressed. Retain the declaration name and both occurrence addresses. -/
def namedBindings (theoryName : String) : Option (List (String × Option RuleBindingSpec)) := do
  let t ← sorted theoryName
  let g := t.1
  let s := t.2.1.relationDeclarations
  let rs ← (g.rewrites.mapM (CheckedBindingRead.namedRow .rewrite s g)).toOption
  let es ← (g.equations.mapM fun e => CheckedBindingRead.namedRow .equation s g
    (ScopedEquationExecution.orientedRule e .forward)).toOption
  return (rs ++ es).map fun r => (r.name,r.bindings)

def unaryDependency : RuleBindingSpec :=
  ⟨[("p",[.base "A"])],[⟨"p",.left,[0,0],[.bvar 0]⟩,⟨"p",.right,[0,0],[.bvar 0]⟩]⟩

theorem alpha_arguments :
    namedBindings "Lost" = some [("Go",some unaryDependency)] ∧
    namedBindings "Preserved" = some [("Go",some unaryDependency)] ∧
    namedBindings "LostEquation" = some [("Rename@0",some unaryDependency)] := by
  decide +kernel

/-- Use an actual dependent value in the installed declaration. -/
def substituteLocal (theoryName : String) : Option (List (Option Pattern)) := do
  let e ← (ModuleProgram.read [] (entry theoryName)).toOption
  let es := e.language.equations.map fun law => ScopedEquationExecution.orientedRule law .forward
  return (e.language.rewrites ++ es).map fun r => ReferenceStep.ruleReduct? r [("p",.bvar 0)]

theorem alpha_transport :
    substituteLocal "Lost" = some [some (.apply "Box" [.lambda (some "y") (.bvar 0)])] ∧
    substituteLocal "Preserved" = some [some (.apply "Box" [.lambda (some "x") (.bvar 0)])] ∧
    substituteLocal "LostEquation" = some [some (.apply "Box" [.lambda (some "y") (.bvar 0)])] := by
  decide +kernel

theorem first_order_choice : checked "ForwardChoice" = some (.ok ()) := by decide_cbv

/-- The two pair rewrites erase to the very same row. The uniform
checks accept even the partial exchange after erasure. -/
theorem erasure_loses_obligation :
    (sorted "PairAligned").map (fun t => t.1.eraseBinderMetadata.rewrites) =
      (sorted "PairConflict").map (fun t => t.1.eraseBinderMetadata.rewrites) ∧
    ["Preserved","Lost","LostEquation","PairAligned","PairConflict","EquationConflict"].map
      (fun theoryName => (sorted theoryName).any fun t =>
        Uniform.CompiledGSLT.checks t.2.1.relationDeclarations t.1.eraseBinderMetadata (.base "A") []) =
      [true,true,true,true,true,true] := by
  decide +kernel

protected def row : RewriteRule :=
  ⟨"Identity",[("p",.base "A")],[],.fvar "p",.fvar "p",none⟩
open Mettapedia.GSLT.Compilation.BindingAdmissionControls (row)

protected def grammar : LanguageDef.Source := ⟨"A",[⟨"A",.ast⟩],[],[],[]⟩
open Mettapedia.GSLT.Compilation.BindingAdmissionControls (grammar)
protected def explicitSpec : RuleBindingSpec :=
  ⟨[("p",[])],[⟨"p",.left,[],[]⟩,⟨"p",.right,[],[]⟩]⟩
open Mettapedia.GSLT.Compilation.BindingAdmissionControls (explicitSpec)

theorem explicit_when_names_erased :
    CheckedBindingRead.declaration .rewrite [] grammar {row with bindings := some explicitSpec} = .ok (some explicitSpec) ∧
    CheckedBindingRead.declaration .rewrite [] grammar {row with bindings := some ⟨[],[]⟩} = .error (.notAdmitted "Identity") := by
  decide_cbv

/-- Use totality to obtain the clauses once the presentation checks pass.
This avoids materializing the clause bodies in the kernel test. -/
private theorem compiled_of_checks (theoryName : String)
    (accepted : (ModuleProgram.read [] (entry theoryName)).toOption.any (fun e =>
      Uniform.CompiledGSLT.checks e.signatures e.language.eraseBinderMetadata (.base "A") []) = true) :
    compiles theoryName = true := by
  cases h : ModuleProgram.read [] (entry theoryName) with
  | error e => simp [h,Except.toOption] at accepted
  | ok e =>
    simp only [h,Except.toOption,Option.any_some] at accepted
    have parts := accepted
    simp only [Uniform.CompiledGSLT.checks,Uniform.CompiledGSLT.presentationChecks,Bool.and_eq_true] at parts
    obtain ⟨clauses,emitted⟩ := Uniform.Totality.clausesOf_total
      (Uniform.WellFormedCheck.wellFormed_of_check parts.1.1.1.1.1.1)
      (Uniform.WellFormedCheck.compilable_iff_check.mpr parts.1.1.1.1.1.2) []
    have result := (ModuleProgram.compileAt_iff [] (entry theoryName) (.base "A") [] ⟨e,clauses⟩).mpr
      ⟨h,accepted,emitted⟩
    simp [compiles,result,Except.toOption]

open scoped LanguageDef.ModuleSource.ComputedViews

private def preservedLanguage : LanguageDef.Source := module_language_view% (elaborate [] (entry "Preserved")).toOption

private theorem preserved_inventory :
    ((ModuleProgram.read [] (entry "Preserved")).toOption.map
      (fun e => (e.signatures,e.language))) = some ([],preservedLanguage) := by decide +kernel

private theorem preserved_checks :
    Uniform.CompiledGSLT.checks [] preservedLanguage.eraseBinderMetadata (.base "A") [] = true := by decide_cbv

private theorem preserved_compiles : compiles "Preserved" = true := by
  apply compiled_of_checks
  have inventory := preserved_inventory
  cases h : ModuleProgram.read [] (entry "Preserved") with
  | error e => simp [h,Except.toOption] at inventory
  | ok e =>
    simp [h,Except.toOption] at inventory ⊢
    rw [inventory.1,inventory.2]
    exact preserved_checks

private def sourceFailure (theoryName : String) : Option CoreReduction.Failure :=
  match ModuleProgram.read [] (entry theoryName) with
  | .error (.binding e) => some e
  | _ => none

def publicFailure (theoryName : String) (accept : CoreReduction.Failure → Bool) : Bool :=
  match ModuleProgram.compileAt [] (entry theoryName) (.base "A") [] with
  | .error (.source (.binding e)) => accept e
  | _ => false

private theorem publicFailure_of_read {theoryName : String} (accept : CoreReduction.Failure → Bool)
    (found : (sourceFailure theoryName).any accept = true) : publicFailure theoryName accept = true := by
  cases h : ModuleProgram.read [] (entry theoryName) with
  | ok e => simp [sourceFailure,h] at found
  | error err =>
    cases err <;> simp [publicFailure,ModuleProgram.compileAt,sourceFailure,h] at found ⊢
    assumption

protected def lostName : CoreReduction.Failure → Bool
  | .outOfScope "Go" "p" "x" => true
  | _ => false
open Mettapedia.GSLT.Compilation.BindingAdmissionControls (lostName)

protected def lostEquationName : CoreReduction.Failure → Bool
  | .outOfScope "Escape@0" "p" "x" => true
  | _ => false
open Mettapedia.GSLT.Compilation.BindingAdmissionControls (lostEquationName)

/-- The public compiler admits positional alpha-renaming. A genuine
escape and a partial exchange report the missing binder in both row
kinds, at the exact name assigned during source elaboration. -/
theorem public_binding_gate :
    publicFailure "Escaped" lostName = true ∧
    publicFailure "EscapedEquation" lostEquationName = true ∧
    publicFailure "PairConflict" lostName = true ∧
    publicFailure "EquationConflict" (fun e => decide (e = .outOfScope "Clash@0" "p" "x")) = true ∧
    compiles "Preserved" = true ∧ compiles "Lost" = true ∧ compiles "LostEquation" = true ∧
    compiles "PairAligned" = true := by
  refine ⟨publicFailure_of_read _ ?_,publicFailure_of_read _ ?_,publicFailure_of_read _ ?_,
    publicFailure_of_read _ ?_,preserved_compiles,compiled_of_checks _ ?_,
    compiled_of_checks _ ?_,compiled_of_checks _ ?_⟩ <;> decide +kernel

#print axioms lost_dependency
#print axioms equation_dependency
#print axioms alpha_arguments
#print axioms alpha_transport
#print axioms erasure_loses_obligation
#print axioms public_binding_gate

protected def originalAndCore (m : ModuleData) : Option (RewriteRule × RewriteRule) := do
  let l ← (elaborate [] m).toOption
  let c ← l.toCore.toOption.map (·.language)
  return (← l.rewrites.head?, ← c.rewrites.head?)
open Mettapedia.GSLT.Compilation.BindingAdmissionControls (originalAndCore)

private def grown : LanguageDef.Source := module_language_view% (elaborate [] (entry "AnonymousGrowth")).toOption
private def grownCore : LanguageDef.Source := module_language_view% (grown.toCore.toOption.map (·.language))

private theorem grown_loaded : (elaborate [] (entry "AnonymousGrowth")).toOption = some grown := by decide +kernel
private theorem grown_core_loaded : grown.toCore.toOption.map (·.language) = some grownCore := by decide +kernel

protected def box (body : Pattern) : Pattern := .apply "Box" [.lambda none body]
open Mettapedia.GSLT.Compilation.BindingAdmissionControls (box)

/-- At the new inner binder the current core uses the nearest anonymous
position. Transport by ordinary capture instead keeps the old outer
variable. Both readings are evaluated on a value that uses its binder. -/
theorem anonymous_occurrence_arguments :
    (originalAndCore (entry "AnonymousGrowth")).map (fun (r,c) =>
      (r.bindings.isSome && (r.bindings == CaptureBindingSpec.canonicalDeclaration c),
       ReferenceStep.ruleReduct? r [("p",.bvar 0)],
       ReferenceStep.ruleReduct? {r with bindings := none} [("p",.bvar 0)])) =
    some (true, some (box (box (.bvar 0))), some (box (box (.bvar 1)))) := by
  unfold originalAndCore
  rw [grown_loaded]
  simp only [bind,Option.bind]
  rw [grown_core_loaded]
  decide_cbv

protected def identitySpec : RuleBindingSpec :=
  ⟨[("p",[])],[⟨"p",.left,[0],[]⟩,⟨"p",.right,[0],[]⟩]⟩
open Mettapedia.GSLT.Compilation.BindingAdmissionControls (identitySpec)

protected def identityModule : ModuleData :=
  let tag : GrammarRule := {label := "Tag", category := "A", params := [.simple "p" (.base "A")], syntaxPattern := []}
  let identity : RewriteRule := ⟨"R",[("p",.base "A")],[],.apply "Tag" [.fvar "p"],.apply "Tag" [.fvar "p"],some identitySpec⟩
  { imports := [], name := "Annotated", theories := [⟨"T",[],.extend none [.types [⟨"A",.ast⟩],
        .terms [tag], .rewrites [identity]]⟩], entry := some (["T"],[]) }
open Mettapedia.GSLT.Compilation.BindingAdmissionControls (identityModule)

/-- An authored AST may explicitly supply exactly the capture convention.
Both the elaborator and the standalone core retain its explicit evidence.
Their normalized declarations agree, while the written declaration and
the normalized core declaration differ. -/
theorem explicit_redundant_core :
    (originalAndCore identityModule).map (fun (r,c) =>
      (r.bindings, c.bindings, CaptureBindingSpec.canonicalDeclaration r, CaptureBindingSpec.canonicalDeclaration c)) =
    some (some identitySpec, some identitySpec, none, none) := by decide_cbv

end Mettapedia.GSLT.Compilation.BindingAdmissionControls
