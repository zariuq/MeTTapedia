module

public import Mettapedia.GSLT.Compilation.Correctness.ResidualQueries
public import Mettapedia.GSLT.Compilation.Correctness.ResidualQueryImage
public import Mettapedia.GSLT.Compilation.Correctness.FreeApartness
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

/-!
# A mixed binder guard through module elaboration

The outer binder k is withheld and the inner binder z remains an
argument of X. These checks use the ordinary module command, the actual
core conversion and the scoped matcher, including the reduct.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Mettapedia.GSLT.Compilation.Correctness.FreshnessLowering.Controls

open Mettapedia.OSLF.MeTTaIL Syntax RuleBinding ScopedRuleMatching
open OrderedQueries (noPrimitive)

section
open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
open Mettapedia.OSLF.MeTTaIL.LanguageDefDSL
Module NestedGuard {
  Theory Scoped() {
    Types { Term; }
    Terms {
      Unit . |- "u" : Term;
      Box . ^body:[Term -> Term] |- "box" body : Term;
    }
    Rewrites {
      Drop : if k # X then (Box ^k.(Box ^z.X)) ~> (Box ^z.X);
    }
  }
  theory Scoped()
}
#module_roundtrip NestedGuard

Module FreeGuard {
  Theory Scoped() {
    Types { Name; Term; }
    Terms {
      Var . n:Name |- "var" n : Term;
      Pair . n:Name,p:Term |- "pair" n p : Term;
    }
    Rewrites {
      Separate : if a # X then (Pair a X) ~> X;
    }
  }
  theory Scoped()
}
#module_roundtrip FreeGuard

Module SameDisplay {
  Theory Scoped() {
    Types { Term; }
    Terms {
      Unit . |- "u" : Term;
      Box . ^body:[Term -> Term] |- "box" body : Term;
    }
    Rewrites {
      Drop : if k # X then (Box ^k.(Box ^k.X)) ~> (Box ^k.X);
    }
  }
  theory Scoped()
}
end

/-- The same public read that discharges a lexical test also orders a
free-input test. The caller supplies no relation, prefix, or second pass. -/
def freeCore : Option CoreLanguageDef :=
  FreeGuard.language.toOption.bind fun l => l.toCore.toOption

def freeResults (x : String) : Option (List Pattern) :=
  freeCore.map fun c =>
    let s := Pattern.apply "Pair" [.fvar "a",.apply "Var" [.fvar x]]
    (Mettapedia.GSLT.Compilation.ScopedPremiseCorrespondence.ToTransform.enumerate
      (c.compile .empty) 1 (.inl (.step s))).filterMap fun
        | .inl (.reduced (_,t)) => some t
        | _ => none

theorem standard_read :
    freeCore.map (fun c => noPrimitive c.language) = some true ∧
    freeCore.map (fun c => noPrimitive c.presentation) = some false ∧
    freeResults "a" = some [] ∧ freeResults "b" = some [.apply "Var" [.fvar "b"]] := by
  decide +kernel

#print axioms standard_read

def term := TypeExpr.base "Term"
def box (t : Pattern) := Pattern.apply "Box" [.lambda none t]

def spec : RuleBindingSpec where
  dependencies := [("X",[term])]
  occurrences := [⟨"X",.left,[0,0,0,0],[.bvar 0]⟩, ⟨"X",.right,[0,0],[.bvar 0]⟩]

def dropRow : RewriteRule :=
  ⟨"Drop",[("X",term)],[],box (box (.fvar "X")),box (.fvar "X"), some spec⟩

def emitted : Option LanguageDef.Source :=
  NestedGuard.language.toOption.bind fun input => input.toCore.toOption.map (·.language)

theorem actual_elaboration :
    NestedGuard.language.toOption.map (fun l => l.rewrites.map (·.premises)) =
        some [[.freshness ⟨"k",.fvar "X"⟩]] ∧
    emitted.map (·.rewrites) = some [dropRow] ∧
    emitted.map noPrimitive = some true ∧ admittedFor dropRow spec = true := by
  decide +kernel

/-- All subjects of this rule, including open ones with more binders.
No restriction is imposed on the innermost binder or the ambient ones. -/
theorem whole_rule_iff (ambient : Nat) (t : Pattern) :
    (matchRuleAt dropRow spec ambient (box (box t)) ≠ []) ↔
      t.isWellScopedAt (2 + ambient) ∧ ∃ q, Substitution.liftBVars 1 1 q = t := by
  have lowering := DependencyThinning.one_omission (depth := 2) (k := 1) (indices := [0])
    (args := [.bvar 0]) (deps := [term]) (ambient := ambient) (t := t)
    (by decide) (by intro i hi; simp; omega) (by decide +kernel) rfl
  rw [← lowering]
  simp only [matchRuleAt, matchRuleWithAt, dropRow, box, matchAtWith, matchArgsAtWith,
    beq_self_eq_true, ite_true, List.nil_append, captureWith?_literal]
  change ((capture? dropRow spec ambient 2 .left [0,0,0,0] [] "X" t).toList.flatMap
    fun a => [a]).flatMap (fun a => [a]) ≠ [] ↔ _
  have dependency : dependencies? spec "X" = some [term] := by decide +kernel
  have supplied : arguments? dropRow spec "X" .left [0,0,0,0] = some [.bvar 0] := by decide +kernel
  simp only [capture?, dependency, supplied, Option.bind_eq_bind, Option.bind_some]
  cases recoverValue? [term] ambient 2 [.bvar 0] t <;> simp [assign,lookup]

def run (ambient : Nat) (t : Pattern) : List Pattern :=
  (matchRuleAt dropRow spec ambient (box (box t))).filterMap
    fun bs => reduct? dropRow spec ambient bs

theorem nested :
    run 0 (.bvar 0) = [box (.bvar 0)] ∧
    run 0 (.bvar 1) = [] ∧
    run 1 (.bvar 2) = [box (.bvar 1)] ∧
    run 1 (.lambda (some "k") (.bvar 0)) = [box (.lambda (some "k") (.bvar 0))] ∧
    run 1 (.lambda (some "k") (.bvar 1)) = [box (.lambda (some "k") (.bvar 1))] ∧
    run 1 (.lambda (some "k") (.bvar 2)) = [] ∧
    run 1 (.lambda (some "k") (.bvar 3)) = [box (.lambda (some "k") (.bvar 2))] ∧
    run 1 (.collection .hashBag [.bvar 0,.bvar 1] none) = [] := by
  decide +kernel

theorem multiple :
    recoverValue? [term,term] 1 4 [.bvar 3,.bvar 1]
        (.apply "Pair" [.bvar 1,.bvar 3,.bvar 4]) =
      some ⟨[term,term],1,.apply "Pair" [.bvar 1,.bvar 0,.bvar 2]⟩ ∧
    recoverValue? [term,term] 1 4 [.bvar 3,.bvar 1] (.bvar 2) = none ∧
    recoverValue? [term,term] 1 4 [.bvar 3,.bvar 3] (.bvar 3) = none := by
  decide +kernel

theorem shadow :
    CoreReduction.exposed [("X","k",0)] ⟨"k",.lambda (some "k") (.fvar "X")⟩ "X" = false ∧
    CoreReduction.exposed [("X","k",0)] ⟨"k",.lambda (some "z") (.fvar "X")⟩ "X" = false ∧
    CoreReduction.exposed [("X","k",1)] ⟨"k",.lambda (some "z") (.fvar "X")⟩ "X" = true := by
  decide +kernel

theorem capture_avoided :
    NameApartness.remove? (.bvar 0) (.fvar "a") = some (.bvar 0) ∧
    NameApartness.remove? (.fvar "a") (.fvar "a") = none ∧
    NameApartness.remove? (.bvar 0) (.bvar 0) = none ∧
    NameApartness.remove? (.fvar "a") (.apply "Atom" []) = none := by
  simp [NameApartness.remove_free, Substitution.freeVars]
  exact ⟨rfl,rfl⟩


/-- The current source convention excludes every slot with this
spelling. It cannot designate only the outer k from outside both boxes. -/
theorem repeated_label :
    (SameDisplay.language.toOption.bind fun input => input.toCore.toOption.map
      (fun core => core.language.rewrites.map (fun r => r.bindings.map (·.dependencies)))) =
        some [some [("X",[])]] := by
  decide +kernel

/-- A declared parameter is still a free operand even if a binder
on the same row has the very same spelling. -/
theorem explicit_parameter :
    let r := {dropRow with
      typeContext := [("k",term), ("X",term)]
      left := .apply "Box" [.lambda (some "k") (.fvar "X")]
      premises := [.freshness ⟨"k",.fvar "X"⟩]
      bindings := none}
    (LocalFreshness.project .rewrite r).premises = r.premises ∧ localOnly .rewrite r = false := by
  decide +kernel

/-- Noninjective maps on free atoms are not permutations. -/
theorem identify_free :
    NameApartness.permits (.fvar "b") (.fvar "a") ∧
    ¬ NameApartness.permits
      (Mettapedia.GSLT.LanguageDef.Pattern.renameFVars (fun _ => "c") (.fvar "b"))
      (Mettapedia.GSLT.LanguageDef.Pattern.renameFVars (fun _ => "c") (.fvar "a")) := by
  simp [Mettapedia.GSLT.LanguageDef.Pattern.renameFVars, NameApartness.free_iff, Substitution.freeVars]

#print axioms repeated_label
#print axioms explicit_parameter
#print axioms identify_free
#print axioms actual_elaboration
#print axioms whole_rule_iff
#print axioms nested
#print axioms multiple
#print axioms shadow
#print axioms capture_avoided

end Mettapedia.GSLT.Compilation.Correctness.FreshnessLowering.Controls
