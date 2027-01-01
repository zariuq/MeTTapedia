module

public import Mettapedia.GSLT.Compilation.Correctness.SourceExecution

/-!
# Freshness outside the support of a relation

The provider can distinguish one name. It accepts a variable under a
named binder only at that name. Renaming a payload leaves the proof
valid. Renaming the distinguished name invalidates the same proof.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FreeNames.Examples

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open LanguageDef.Pattern (renameFVars)

def watch : Engine.RelationEnv :=
  ⟨fun n xs => if n == "read" && xs == [.fvar "key"] then [xs] else []⟩

theorem service : ProviderSupport watch ["key"] := by
  intro a b left right n xs ys seen
  simp only [watch] at seen ⊢
  split at seen <;> try contradiction
  rename_i h
  obtain ⟨name,rfl⟩ := (show n = "read" ∧ xs = [.fvar "key"] from by simpa using h)
  cases List.mem_singleton.mp seen
  simp [name,renameFVars,swap_avoids left right "key" List.mem_cons_self]

theorem distinguishes : ¬ProviderSupport watch [] := by
  intro independent
  have observed : [.fvar "key"] ∈ watch.tuples "read" [.fvar "key"] := by decide +kernel
  have contradiction := independent "key" "other" (by simp) (by simp) _ _ _ observed
  simp [watch,renameFVars] at contradiction

def box (x y : Pattern) := Pattern.apply "Box" [x,.lambda (some "z") y]
def read : RewriteRule :=
  ⟨"Read",[],[.relationQuery "read" [.fvar "x"]],box (.fvar "x") (.fvar "y"),.lambda (some "t") (.fvar "y"),none⟩

def language : LanguageDef.Source :=
  { name := "Selective",types := [],terms := [],rewrites := [read], equations := [] }

def payload : Pattern := .apply "pair" [.bvar 0,.fvar "free"]
def source := box (.fvar "key") payload
def target := Pattern.lambda (some "t") payload
def choice : Witness :=
  let bs : Bindings := [("y",payload),("x",.fvar "key")]
  .rule 0 bs [.base bs]

theorem accepted : checkStep watch language source choice = some target := by decide +kernel

theorem retained :
    checkStep watch language (box (.fvar "key") (.apply "pair" [.bvar 0,.fvar "new"]))
      (proof (Equiv.swap "free" "new") choice) =
      some (.lambda (some "t") (.apply "pair" [.bvar 0,.fvar "new"])) := by
  have ok := (checkStep_eq_some_iff _ _ _).mp accepted
  have names : Fixes (Equiv.swap "free" "new") (language.rewrites.flatMap literals) :=
    swap_avoids (by decide +kernel) (by decide +kernel)
  have read := step (service "free" "new" (by decide) (by decide)) names ok
  have checked := (checkStep_eq_some_iff _ _ _).mpr read
  simpa [source,box,target,payload,renameFVars,Equiv.swap_apply_def] using checked

theorem refused :
    checkStep watch language (box (.fvar "other") payload)
      (proof (Equiv.swap "key" "other") choice) = none := by decide +kernel

#print axioms accepted
#print axioms retained
#print axioms refused
#print axioms distinguishes

end Mettapedia.GSLT.Compilation.Correctness.FreeNames.Examples
