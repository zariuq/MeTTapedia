module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ApplicationReadback
public import Mettapedia.Validation.GSLT.SchemaReconstruction

/-!
# Contextual applications inside actual arguments

The outer formal has one input. Its argument is another contextual
application with two inputs. The inner formal occurs at its declared
arity and can be shadowed inside a quantifier.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.ContextualOperands

open Mettapedia.OSLF.MeTTaIL
open Syntax
open Mettapedia.GSLT.LanguageDef
open SchemaReadback
open ModuleSource
open SchemaReconstruction (elem ordered supplied)
open WellSorted (FreeTypeContext)

def hold : GrammarRule :=
  {label := "Hold",category := "Elem",params := [.simple "n" elem,.simple "m" elem,
    .abstractionNamed (some "z") "first" (.arrow elem elem),
    .multiAbstractionNamed ["u","v"] "second" (.arrow (.multiBinder elem) elem)],
   syntaxPattern := [.terminal "hold",.nonTerminal "n",.nonTerminal "m",
     .nonTerminal "first",.nonTerminal "second"]}

def language : LanguageDef.Source := ⟨"Operands",[.plain "Elem"],[hold],[],[]⟩
def δ : Declarations := [("F",elem),("G",elem),("n",elem),("m",elem)]
def inner := DeclaredApplications.applyAt "G" supplied
def outer := DeclaredApplications.applyAt "F" [inner]
def useAt := RulePatternSite.premise 0 0 0

def declaration : RuleBindingSpec :=
  ⟨[("F",[elem]),("G",[elem,elem]),("n",[]),("m",[])],
    [⟨"F",useAt,[],[inner]⟩,⟨"F",.left,[2,0],[.bvar 0]⟩,⟨"G",.left,[3,0],ordered⟩]⟩

def source : RewriteRule :=
  ⟨"Nested",[("F",.arrow elem elem),("G",.arrow elem (.arrow elem elem)),("n",elem),("m",elem)],
    [.freshness ⟨"n",outer⟩],
    .apply "Hold" [.fvar "n",.fvar "m",
      .lambda (some "z") (DeclaredApplications.applyAt "F" [.bvar 0]),
      .multiLambda 2 ["u","v"] (DeclaredApplications.applyAt "G" ordered)],.fvar "m",none⟩

def addressed : RewriteRule :=
  ⟨"Nested",δ,[.freshness ⟨"n",.fvar "F"⟩],
    .apply "Hold" [.fvar "n",.fvar "m",.lambda (some "z") (.fvar "F"),
      .multiLambda 2 ["u","v"] (.fvar "G")],.fvar "m",some declaration⟩

abbrev D := telescope declaration
abbrev f := FreeTypeContext.ofList δ

theorem resolved : ContextualApplications.lower source = .ok addressed := by rfl
theorem written : ContextualApplications.readback addressed = .ok source := by rfl

theorem sides : Sides language addressed D elem elem :=
  checked_sides (b := declaration) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem operands : Operand language f D [] [] inner elem :=
  .invoke (x := "G") (xs := supplied) rfl (by simp) (by decide +kernel)
    (.cons (.fvar ⟨rfl,.inr rfl,List.suffix_rfl⟩) (.cons (.fvar ⟨rfl,.inr rfl,List.suffix_rfl⟩) .nil))

theorem premise :
    Typed language (statedUses addressed declaration) δ [] useAt (.fvar "F") elem := by
  let M := fun _ : List TypeExpr => f
  refine .inScope (M := M) (.fvar rfl) ?_
  intro n member Δ t height slot
  change n ∈ [_] at member
  obtain rfl := List.mem_singleton.mp member
  change Δ.length = 0 at height
  obtain rfl := List.length_eq_zero_iff.mp height
  exact ⟨slot,[inner],by decide +kernel,.terms (.cons operands .nil)⟩

theorem reads :
    ∃ t : Reading language (statedUses addressed declaration) δ [] useAt (.fvar "F") elem,
      project t.body = some (.fvar "F") ∧ ports t.body = [("F",some [inner])] ∧
        ApplicationReadback.read t = some outer := by
  obtain ⟨t⟩ := premise.reads
  have hu : ports t.body = _ := t.arguments
  refine ⟨t,t.source,hu.trans (by decide +kernel),?_⟩
  let entry : MetavariableOccurrence := ⟨"F",useAt,[],[inner]⟩
  exact ApplicationReadback.read_term ApplicationReadback.initial t
    (start := {}) (final := ⟨[entry],[]⟩) (by rfl)

theorem bare_rejected : ¬ Operand language f D [] [] (.fvar "G") elem := by
  intro invalid
  exact absurd (Operand.bare_iff.mp invalid).localOrNullary (by decide +kernel)

theorem short_rejected :
    ¬ Operand language f D [] [] (.apply Pattern.evalHead [.fvar "G",.fvar "n"]) elem := by
  intro invalid
  exact absurd (Operand.applied_iff.mp invalid).2.2.2.length (by decide +kernel)

theorem local_shadow :
    ∃ terms : Arguments language f D [([],elem)] [elem,elem],
      renderArgs (some ["G"]) terms = some [.fvar "G"] :=
  (show Operands language f D ["G"] [elem,elem] [.fvar "G"] [elem] from
    .cons (.fvar ⟨rfl,.inl (by simp),List.suffix_rfl⟩) .nil).reconstruct

theorem no_outer_capture : ¬ Operand language f D ["G"] [elem,elem] inner elem := by
  intro h
  exact (Operand.applied_iff.mp h).2.1 (by simp)

/-- Resolving a collection member records its precise occurrence in
the premise. The current element has no arguments. A claimed argument
at the same address passes the arity check for a unary formal but
cannot be read as a use of the bound value. -/
def memberSpec (args : List Pattern) : RuleBindingSpec :=
  ⟨[("x",args.map (fun _ => elem))],[⟨"x",.premise 0 1 0,[],args⟩]⟩

def memberRule (args : List Pattern) : RewriteRule :=
  ⟨"Each",[("xs",.collection .hashBag elem),("x",elem)],
    [.forAll "xs" "x" (.relationQuery "p" [.fvar "x"])],
    .fvar "xs",.fvar "xs",some (memberSpec args)⟩

theorem member_read :
    ((DeclaredApplications.prepare (memberRule [])).toOption.map
      (fun p => p.uses.filter (·.name == "x"))) = some (memberSpec []).occurrences := by
  decide +kernel

theorem spurious_member_argument :
    let args := [Pattern.apply "K" []]
    RuleBinding.admittedCalls (memberRule args) (memberSpec args) ∧
      (DeclaredApplications.prepare (memberRule args)).toOption = none := by
  dsimp only
  constructor
  · decide +kernel
  · rfl

end Mettapedia.Validation.GSLT.ContextualOperands

#print axioms Mettapedia.Validation.GSLT.ContextualOperands.resolved
#print axioms Mettapedia.Validation.GSLT.ContextualOperands.reads
#print axioms Mettapedia.Validation.GSLT.ContextualOperands.local_shadow
