module

public import Mettapedia.Languages.MeTTa.Relay.MixedPlans
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ClosedWitnesses

/-!
# A consumer of a selector and a supplier of the selector

The first contributor works under an abstract selector. The second
finds a value of exactly the selector's type among the earlier
declarations. Both read from an already established common history.
Joining the drafts checks the resulting application in the scope of
the original proposition and its evidence.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Languages.MeTTa.Relay.SelectorTeam

open Mettapedia.Languages.Lean.Spec
open Mettapedia.GSLT.ProofPlans (Draft)
open Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Expr
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open FamilyFormation.WrittenOut (noSorts)
open UnseenValues (expr prop const)
open SelectedSpine (Answer)
open Elimination (inside)
open LeanAssembly (Plan Assignment)
open Files (Names Issued)
open AppliedFamily (appAt)
open ConstructorLookup (first)
open QuotientMembers (member)
open StandardAssumptions (zero)
open StandardMembers (called)
open ThreeFamilies (Symbol M Base Host existence)
open UsingChoice (context)
open StandardQuestions (choose)
open TwiceChoice
open MixedPlans (Workspace Supplied)
open FieldIndices (Scope)

noncomputable section

abbrev Port (_ : Bool) := Expr
abbrev consumer := Expr.lam operator body

def supply (e : Expr) : Draft Port
  | false => none
  | true => some e

def askFor : Draft Port
  | false => some consumer
  | true => none

def team := [askFor,supply witness]

def values : ∀ i, Port i
  | false => consumer
  | true => witness

def plan : Plan Port where
  head σ := σ false
  arguments σ := [σ true]
  expected := .bvar 1

theorem assigned : Assignment team values where
  supplied i := by
    cases i
    · exact ⟨_,List.mem_cons_self,rfl⟩
    · exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,rfl⟩
  fits d h := by
    rcases List.mem_cons.mp h with rfl | m
    · intro i x hx
      cases i <;> simp_all [askFor,values]
    obtain rfl := List.mem_singleton.mp m
    intro i x hx
    cases i <;> simp_all [supply,values]

abbrev here : List (Ty H Empty) := [expr,expr]
abbrev locals := [LocalDecl.cdecl request,.cdecl p]
abbrev saved : SelectedSpine.TermAt Symbol [expr] :=
  appAt noSorts (const (member (called 2 zero) first))
    (appAt noSorts (const (member (called 2 zero) first)) (.var .zero))
abbrev facts : GuardedPremises.Facts Articles.Judged Base here :=
  inside (inside [] prop) saved

def area (base : Scope Base []) (v : Revision) : Workspace Symbol here :=
  ⟨M,context v,(start base).push.push,facts,0,locals,ordered v,
    ((aligned base).bind (prop_read (layout base))).bind (request_read (layout base))⟩

abbrev part (base : Scope Base []) (t : Revision.Theory) (lib : DeclarationOrder.Library Symbol) :=
  Work t lib (start base).push.push facts locals

variable {base : Scope Base []} {v : Revision} {t : Revision.Theory}

/-- The consumer does not need the choice axiom to check its function.
The supplier only reads the installed selector's statement. -/
theorem separate (base : Scope Base []) (i : Installed t) (v : Revision) :
    part base t [(2,existence v)] consumer consumer (.forallE operator (.bvar 2)) ∧
    part base t [(6,choose)] witness witness operator := by
  have ok := (layout base).bind.bind
  exact ⟨.abstraction ok.operator (operator_formed (v := v) i ok List.mem_cons_self)
      (participant (v := v) i ok.bind List.mem_cons_self),
    selector i ok List.mem_cons_self⟩

theorem together (base : Scope Base []) (i : Installed t) (v : Revision) :
    Supplied (area base v) t .safe plan team values := by
  obtain ⟨left,right⟩ := separate base i v
  have mem : (2,existence v) ∈ context v :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))
  refine ⟨assigned,.forallE operator (.bvar 2),MixedPlans.reuse ?_ left,
    .arg (MixedPlans.reuse ?_ right) .nil⟩
  · intro a h
    obtain rfl := List.mem_singleton.mp h
    exact mem
  · intro a h
    obtain rfl := List.mem_singleton.mp h
    exact List.mem_cons_self

theorem reversed (base : Scope Base []) (i : Installed t) (v : Revision) :
    Supplied (area base v) t .safe plan [supply witness,askFor] values := by
  have swap : team.Perm [supply witness,askFor] := List.Perm.swap _ _ []
  exact ((together base i v).reorder swap (assigned.move swap)).1

theorem missing : ¬ ∃ xs, Assignment [askFor] xs := by
  rintro ⟨xs,ok⟩
  obtain ⟨d,h,someValue⟩ := ok.supplied true
  obtain rfl := List.mem_singleton.mp h
  cases someValue

theorem disagreement (x : Expr) (different : witness ≠ x) :
    ¬ ∃ xs, Assignment [askFor,supply witness,supply x] xs := by
  apply LeanAssembly.conflict (a := supply witness) (b := supply x)
    (i := true) (x := witness) (y := x)
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · rfl
  · rfl
  · exact different

/-- Receiving the application under its two binders is compatible
with the closed proof, including after the outer contexts are restored. -/
theorem closed (base : Scope Base []) (F : Host) (r : Release) (pg : ProjGuardPolicy) :
    let v := r.revision
    let t := ClosedWitnesses.theory pg v
    Supplied (area base v) t .safe plan team values ∧
    Revision.Derives t 0 .safe locals (plan.term values) (plan.term values) plan.expected ∧
    ClosedWitnesses.spelling base v (answer (plan.term values)) ∧
    Revision.Single .standard t (.thmInfo `Relay.twice 0 target (answer (plan.term values))) := by
  intro v t
  have done := together base (ClosedWitnesses.ready F pg v).1 v
  exact ⟨done,(done.root.assemble (area base v).aligned).2,(ClosedWitnesses.checked base F r pg).2.2.2.1⟩

end

end Mettapedia.Languages.MeTTa.Relay.SelectorTeam
