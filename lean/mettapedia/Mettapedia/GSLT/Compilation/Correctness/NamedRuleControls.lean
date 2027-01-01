module

public import Mettapedia.GSLT.Compilation.Correctness.NamedRuleExecution

/-!
# Requests, occurrence order and an observable spelling

A constructor with a binding slot provides two checks. A table can
answer the same request at either spelling. An external relation that
reads the printed name can distinguish them, even after projecting
every output witness.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.BinderProjection

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep RuleBinding
open Pattern (eraseBinderMetadata)
open Mettapedia.GSLT.LanguageDef (NamedPresentation)

namespace Controls

def sym (s : String) : GrammarRule where
  label := s
  category := "Term"
  params := []
  syntaxPattern := [.terminal s]

def box : GrammarRule where
  label := "Box"
  category := "Term"
  params := [.abstractionNamed (some "x") "body" (.arrow (.base "Term") (.base "Term"))]
  syntaxPattern := [.terminal "box",.nonTerminal "body"]

def request (label : Option String) : Pattern := .apply "Box" [.lambda label (.bvar 0)]
def go : Pattern := .apply "Go" []
def done : Pattern := .apply "Done" []

def language := LanguageDef.Source.ofRows "Inspect" [.plain "Term"] [sym "Go",sym "Done",box] []
  [⟨"Choose",[],[.relationQuery "tag" [request (some "x")]],go,done,none⟩]

def inspector : Engine.RelationEnv :=
  ⟨fun _ ps => if ps == [request (some "x")] then [ps] else []⟩

def proof : Witness := .rule 0 [] [.base []]

def named : NamedPresentation :=
  (NamedPresentation.read language).toOption.get (by decide +kernel)

def table : Engine.RelationEnv := ⟨fun _ _ => [[request none]]⟩

theorem same_request :
    checkStep table named.language go proof = some done ∧
    checkStep table named.nameless go proof = some done := by
  decide +kernel

theorem reads_label : ¬ Independent inspector := by
  intro independent
  have mismatch := independent "tag" [request (some "x")]
  exact (by decide +kernel : (inspector.tuples "tag" (tuple [request (some "x")])).map tuple ≠
    (inspector.tuples "tag" [request (some "x")]).map tuple) mismatch

private theorem fixed_proof {w : Witness} (h : witness w = proof) : w = proof := by
  cases w <;> simp [witness,proof,MatchProjection.project,List.map_eq_singleton_iff] at h
  obtain ⟨rfl,rfl,w,rfl,hw⟩ := h
  cases w <;> simp [witness,MatchProjection.project] at hw
  subst_vars
  rfl

theorem separation (select : Nat → Bool) :
    observations (fun w z => StepValid inspector named.language go w z) ≠
      observations (ScopedContexts.fires .presentation select
        (named.compile inspector) go.eraseBinderMetadata) := by
  have reachable : (proof,done) ∈ observations
      (fun w z => StepValid inspector named.language go w z) :=
    ⟨proof,done,(checkStep_eq_some_iff ..).mp (by decide +kernel),by
      simp [witness,proof,MatchProjection.project,done,eraseBinderMetadata]⟩
  intro equal
  rw [equal] at reachable
  obtain ⟨w,z,ok,pair⟩ := reachable
  rw [fixed_proof (congrArg Prod.fst pair)] at ok
  rw [NamedPresentation.compile_eq, ResidualQueries.Scoped.fires_eq] at ok
  have checked := (checkStep_eq_some_iff ..).mpr ((ScopedContexts.fires_iff ..).mp ok)
  rw [show checkStep inspector named.nameless go.eraseBinderMetadata proof =
    none by decide +kernel] at checked
  contradiction

def atSlot (label : String) : Pattern := .apply "Box" [.lambda (some label) (.fvar "B")]

def under : RewriteRule :=
  ⟨"Reopen",[("B",.base "Term")],[],atSlot "i",atSlot "j",none⟩

def alternatives := {language with
  «rewrites» := [under,{under with name := "Repeat"}]}

def resolved : NamedPresentation :=
  (NamedPresentation.read alternatives).toOption.get (by decide +kernel)

def captured (i : Nat) : Witness := .rule i [("B",.bvar 0)] []

/-- The order of identical redexes remains observable. Both reopen B
at the right-hand binder, even when the input uses a third name. -/
theorem occurrence_order :
    resolved.toCore.language.rewrites.map RewriteRule.name = ["Reopen","Repeat"] ∧
    (resolved.toCore.language.rewrites.map (fun r => r.bindings.map (·.occurrences))) =
      List.replicate 2 (some [⟨"B",.left,[0,0],[.bvar 0]⟩,⟨"B",.right,[0,0],[.bvar 0]⟩]) ∧
    checkStep table resolved.language (request (some "y")) (captured 0) = some (request (some "j")) ∧
    checkStep table resolved.language (request (some "y")) (captured 1) = some (request (some "j")) ∧
    checkStep table resolved.nameless (request none) (captured 0) = some (request none) ∧
    checkStep table resolved.nameless (request none) (captured 1) = some (request none) ∧
    checkStep table resolved.nameless (request none) (captured 2) = none := by
  decide +kernel

#print axioms occurrence_order
#print axioms same_request
#print axioms separation

end Controls


end Mettapedia.GSLT.Compilation.Correctness.BinderProjection
