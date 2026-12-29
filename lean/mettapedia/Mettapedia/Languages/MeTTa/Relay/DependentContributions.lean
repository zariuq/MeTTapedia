module

public import Mettapedia.Languages.MeTTa.Relay.SelectedPlans
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LocalBinding

/-!
# Two contributors to a dependent application

In the context A : Type, P : A → Prop, f : (a : A) → P a and
x y : A, one contributor provides f and the other provides x.
Changing the second contribution to y gives a valid proof of P y.
That proof cannot be presented as the assembled answer to P x.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Languages.MeTTa.Relay.DependentContributions

open Mettapedia.Languages.Lean.Spec
open Mettapedia.GSLT.ProofPlans (Draft)
open Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Expr
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open CodedDerivations (Places)
open FamilyFormation.WrittenOut (noSorts)
open UnseenValues (expr prop sortAt)
open SelectedSpine (Written Answer Host TermAt)
open AppliedFamily (field appAt)
open Elimination (inside)
open LeanAssembly (Plan Assignment)
open SelectedPlans (Fits Contributed InScope Submission)
open Files (Names Issued)
open Ordinary (From)
open HeaderContexts (Supports)
open _root_.Lean (DefinitionSafety)

noncomputable section

abbrev N := Fin 3
abbrev M := Places.fin 3
abbrev here : List (Ty H Empty) := [expr,expr,expr,expr,expr]

abbrev typeA : TermAt N [] := sortAt noSorts (Elimination.oneAt noSorts)
abbrev typeP : TermAt N [expr] := field (.var .zero) prop
abbrev typeF : TermAt N [expr,expr] :=
  field (.var (.succ .zero)) (appAt noSorts (.var (.succ .zero)) (.var .zero))
abbrev typeY : TermAt N [expr,expr,expr] := .var (.succ (.succ .zero))
abbrev typeX : TermAt N [expr,expr,expr,expr] := .var (.succ (.succ (.succ .zero)))

abbrev assumptions := inside (inside (inside (inside (inside (Ordinary.context N 0)
  typeA) typeP) typeF) typeY) typeX

def localTypes : List Expr :=
  [.bvar 3,.bvar 2,.forallE (.bvar 1) (.app (.bvar 1) (.bvar 0)),
    .forallE (.bvar 0) (.sort .zero),.sort (.succ .zero)]

def context : SelectedPlans.Context N here :=
  ⟨M,[],assumptions,ConstantTable.start,0,localTypes.map .cdecl⟩

theorem scope : InScope context .empty .safe := by
  refine ⟨List.nodup_nil,OrdinaryLibrary.initial M,ConstantTable.initial _ _,?_,?_⟩
  · have base := ContextualAssumptions.initial N 0
    exact ((((base.inside typeA).inside typeP).inside typeF).inside typeY).inside typeX
  · have base : Supports M ConstantTable.start 0 [] (Ordinary.context N 0) :=
      LocalSoundness.parameters M 0
    have ha := HeaderContexts.bind M base (a := typeA)
      (A := .sort (.succ .zero)) (.sort (l := .succ .zero) (by decide))
    have hp := HeaderContexts.bind M ha (a := typeP)
      (A := .forallE (.bvar 0) (.sort .zero)) (.pi (.var (by decide)) (.sort (l := .zero) trivial))
    have hf := HeaderContexts.bind M hp (a := typeF)
      (A := .forallE (.bvar 1) (.app (.bvar 1) (.bvar 0)))
      (.pi (.var (by decide)) (.app (.var (by decide)) (.var (by decide))))
    have hy := HeaderContexts.bind M hf (a := typeY) (A := .bvar 2) (.var (by decide))
    exact HeaderContexts.bind M hy (a := typeX) (A := .bvar 3) (.var (by decide))

abbrev f : TermAt N here := .var (.succ (.succ .zero))
abbrev x : TermAt N here := .var .zero
abbrev y : TermAt N here := .var (.succ .zero)
abbrev predicate : TermAt N here := .var (.succ (.succ (.succ .zero)))
abbrev domain : TermAt N here := .var (.succ (.succ (.succ (.succ .zero))))
abbrev family : TermAt N (expr :: here) :=
  appAt noSorts (.var (.succ (.succ (.succ (.succ .zero))))) (.var .zero)

def offer (a : TermAt N here) : Submission N here :=
  ⟨f,[a],field domain family,appAt noSorts predicate a⟩

theorem local_answer {a t : TermAt N here}
    (present : Elimination.bindsAt noSorts a t ∈ assumptions) :
    Answer [] assumptions a a t := by
  apply (Answer.iff_derived M scope.binders scope.ordered).mpr
  exact LocalBinding.lookup present

theorem proposals : Contributed context (offer x) ∧ Contributed context (offer y) := by
  have fn : Answer [] assumptions f f (field domain family) :=
    local_answer (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have left : Answer [] assumptions x x domain := local_answer List.mem_cons_self
  have right : Answer [] assumptions y y domain := local_answer (List.mem_cons_of_mem _ List.mem_cons_self)
  exact ⟨⟨fn,.pass left .stop⟩,⟨fn,.pass right .stop⟩⟩

abbrev Port (_ : Bool) := Expr

def chooseFunction : Draft Port
  | false => some (.bvar 2)
  | true => none

def chooseInput (i : Nat) : Draft Port
  | false => none
  | true => some (.bvar i)

def team (i : Nat) := [chooseFunction, chooseInput i]

def values (i : Nat) : ∀ a, Port a
  | false => .bvar 2
  | true => .bvar i

def plan (i : Nat) : Plan Port where
  head σ := σ false
  arguments σ := [σ true]
  expected := .app (.bvar 3) (.bvar i)

theorem assignment (i : Nat) : Assignment (team i) (values i) where
  supplied a := by
    cases a
    · exact ⟨_,List.mem_cons_self,rfl⟩
    · exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,rfl⟩
  fits d h := by
    rcases List.mem_cons.mp h with rfl | m
    · intro a v hv
      cases a <;> simp_all [chooseFunction,values]
    obtain rfl := List.mem_singleton.mp m
    intro a v hv
    cases a <;> simp_all [chooseInput,values]

theorem fits {i : Nat} {a : TermAt N here} (actual : SelectedPlans.spells context a (.bvar i)) :
    Fits context (offer a) (plan i) (team i) (values i) :=
  ⟨assignment i,.var (show 2 < 5 by decide),.cons actual .nil,
    .app (.var (show 3 < 5 by decide)) actual⟩

theorem first : Fits context (offer x) (plan 0) (team 0) (values 0) :=
  fits (.var (show 0 < 5 by decide))

theorem second : Fits context (offer y) (plan 1) (team 1) (values 1) :=
  fits (.var (show 1 < 5 by decide))

theorem proves_both :
    Revision.Derives .empty 0 .safe context.locals
      (.app (.bvar 2) (.bvar 0)) (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.bvar 0)) ∧
    Revision.Derives .empty 0 .safe context.locals
      (.app (.bvar 2) (.bvar 1)) (.app (.bvar 2) (.bvar 1)) (.app (.bvar 3) (.bvar 1)) :=
  ⟨SelectedPlans.term scope first proposals.1,SelectedPlans.term scope second proposals.2⟩

theorem reversed :
    Fits context (offer x) (plan 0) [chooseInput 0,chooseFunction] (values 0) :=
  (first.reorder (List.Perm.swap _ _ [])
    (first.coherent.move (List.Perm.swap _ _ []))).1

theorem changed_goal : ¬ Fits context (offer y) (plan 0) (team 1) (values 1) := by
  intro wrong
  have mismatch : (plan 0).expected = (plan 1).expected :=
    Written.unique wrong.statement second.statement
  cases mismatch

theorem incompatible :
    ¬ ∃ s, Assignment [chooseFunction,chooseInput 0,chooseInput 1] s := by
  apply LeanAssembly.conflict (a := chooseInput 0) (b := chooseInput 1)
    (i := true) (x := .bvar 0) (y := .bvar 1)
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · rfl
  · rfl
  · nofun

end

end Mettapedia.Languages.MeTTa.Relay.DependentContributions
