module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ApplicationReadback
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
meta import Mettapedia.GSLT.LanguageDef.ModuleSource.ApplicationReadback

/-!
# A lexical capture as an argument to a contextual variable

The matched side of Apply sees y under one binder and f under two.
The latter is applied to the nearest binder. On the produced side the
argument to f is the value of y, still depending on the outer binder.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace Mettapedia.Validation.GSLT.MixedApplications

open Mettapedia.OSLF.MeTTaIL
open Syntax
open Mettapedia.GSLT.LanguageDef
open SchemaReadback
open ModuleSource
open SortedRewriting

section
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
#module_file "../../../../../metta/gslt/examples/ScopedInteractions.module"
end

def input : Option LanguageDef.Source :=
  (withEntry ScopedInteractions.library ScopedInteractions.module
    (fun name v => .ok (represent name v))).toOption

def selected := do
  let l ← input
  let r ← l.rewrites[5]?
  (ContextualApplications.lower r).toOption

def elem := TypeExpr.base "T"
def δ : Declarations := [("y",elem),("f",elem)]

def first : MetavariableOccurrence := ⟨"f",.left,[0,0,1,0],[.bvar 0]⟩
def later : MetavariableOccurrence := ⟨"f",.right,[0,0],[.fvar "y"]⟩
def implicitY : MetavariableOccurrence := ⟨"y",.left,[0,0,0],[]⟩
def spec : RuleBindingSpec := ⟨[("f",[elem])],[first,later]⟩

def start (p : Pattern) := Pattern.apply "Start" [.lambda (some "a")
  (.apply "Pack" [.fvar "y",.lambda (some "u") p])]
def finish (p : Pattern) := Pattern.apply "Bind" [.lambda (some "a") p]

def rule : RewriteRule := ⟨"Apply",δ,[],start (.fvar "f"),finish (.fvar "f"),some spec⟩
def source : RewriteRule := ⟨"Apply",[("y",elem),("f",.arrow elem elem)],[],
  start (DeclaredApplications.applyAt "f" [.bvar 0]),
  finish (DeclaredApplications.applyAt "f" [.fvar "y"]),none⟩

theorem selected_rule : selected = some rule := by decide +kernel

theorem input_present : input.isSome := by
  have found := selected_rule
  cases h : input <;> simp [selected,h] at *

def grammar := input.get input_present
theorem written : grammar.rewrites[5]? = some source := by decide +kernel

def D (x : String) : List TypeExpr := if x = "f" then [elem,elem] else [elem]
abbrev c := mixedUses rule spec D

theorem contexts : c.dependencies "y" = [elem] ∧ c.dependencies "f" = [elem] ∧
    c.locals = ["y"] := by decide +kernel

theorem left : Typed grammar c δ [] .left rule.left elem := by
  have formed : ScopedHasType grammar (captureContext D δ) [] rule.left elem :=
    checkScopedHasType_sound (by decide +kernel)
  refine .inScope formed ?_
  intro n mem Δ t _ slot
  obtain ⟨rfl,ok⟩ := captureContext_eq_some slot
  change n ∈ [_,_] at mem
  rcases List.mem_cons.mp mem with rfl | singleton
  · exact ⟨ok,[.bvar 0],by decide +kernel,.bound (.cons ⟨0,rfl,rfl⟩ .nil)⟩
  · obtain rfl := List.mem_singleton.mp singleton
    exact ⟨ok,[.bvar 0],by decide +kernel,.bound (.cons ⟨0,rfl,rfl⟩ .nil)⟩

theorem right : Typed grammar c δ [] .right rule.right elem := by
  have formed : ScopedHasType grammar (captureContext c.dependencies δ) [] rule.right elem :=
    checkScopedHasType_sound (by decide +kernel)
  refine .inScope formed ?_
  intro n mem Δ t _ slot
  obtain ⟨rfl,ok⟩ := captureContext_eq_some slot
  change n ∈ [_] at mem
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨ok,[.fvar "y"],by decide +kernel,
    .terms (.cons (.fvar ⟨rfl,.inl (by decide +kernel),List.suffix_rfl⟩) .nil)⟩

theorem sides : Sides grammar rule D elem elem := ⟨left,right⟩

theorem projection :
    ∃ (l : Reading grammar c δ [] .left rule.left elem)
      (r : Reading grammar c δ [] .right rule.right elem),
      visits c.locals l.body = [("y",some [.bvar 0]),("f",some [.bvar 0])] ∧
      visits c.locals r.body = [("f",some [.fvar "y"])] ∧
      ApplicationReadback.read l = some source.left ∧
      ApplicationReadback.read r = some source.right := by
  obtain ⟨l⟩ := left.reads
  obtain ⟨r⟩ := right.reads
  refine ⟨l,r,l.arguments.trans (by decide +kernel),r.arguments.trans (by decide +kernel),?_,?_⟩
  · exact ApplicationReadback.read_term (ApplicationReadback.mixed D) l
      (start := {}) (final := ⟨[first,implicitY],[]⟩) rfl
  · exact ApplicationReadback.read_term (ApplicationReadback.mixed D) r
      (start := {}) (final := ⟨[later],[]⟩) rfl

theorem cannot_escape : ¬ Operand grammar (WellSorted.FreeTypeContext.ofList δ)
    c.dependencies c.locals [] (.fvar "y") elem := by
  intro operand
  cases operand with
  | fvar h =>
    have absent := h.scope
    rw [contexts.1] at absent
    simp at absent

theorem explicit_empty :
    let b := {spec with dependencies := ("y",[]) :: spec.dependencies}
    (mixedUses rule b D).dependencies "y" = [] ∧ "y" ∉ (mixedUses rule b D).locals := by
  decide +kernel

end Mettapedia.Validation.GSLT.MixedApplications

#print axioms Mettapedia.Validation.GSLT.MixedApplications.projection
