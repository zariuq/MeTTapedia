module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ReadbackCapabilities
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ReadbackDependencies
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ReadbackEntries
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Recovering a declaration and its universe arguments

The head and the scheme are read together. A specialization must
supply exactly the number of binders displayed on the issued line.
A comparison can then recover the universes on the right, even
when that occurrence had no separate typing premise.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Expr Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level head sameLevel sortAt zeroAt convert prop)
open FieldIndices (Scope)
open Elimination (inside bindsAt under)
open Mettapedia.Languages.Lean
open GuardedPremises (Query Facts)
open Ordinary (From params context)
open CodedDerivations
open Spec (Expr LocalDecl Revision LocalTyLookup LocalValLookup)
open Lean4Lean (VLevel)
open Files (Names Issued)
open DeclarationOrder (Library)
open ContextualAssumptions (Locals letFacts)
open SelectedSpine (TermAt)
open ScopeReflection (Separates Slots)
open AppliedFamily (field appAt)
open ContainerInstance (substitute)
open ReadbackScope (Reads)
open OpenContributions (Extension)
open _root_.Lean (Name DefinitionSafety)


open scoped UnseenValues
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

open Mettapedia.GSLT.LanguageDef
open CoreReadback (Book)
open GuardedPremises (unit empty)

open Articles (scheme issued)
open UnseenValues (headSays saying sameHead declared atLevel forLevels operationOf secondOf
  saysOperation levelsOperation saysJudgment)
open HeadInstantiation (inContext openAt)
open ParametricSource (ParameterTerms)
open GuardedPremises (Local)

open ReadbackOrigins (Restriction header)

open ReadbackOrigins (Accounted Lifted Path Ends)
open ReadbackGuards (Without Avoids)
open ReadbackOwnerGuards (Requires primitive)

open HeadLevels (fromOutside spine)
open HeadInstantiation (Opens)
open ReadbackCapabilities (Plain)
open LevelTransport (publish)

namespace ReadbackSpine

noncomputable section

variable {N : Type} {U n k : Nat} {Ω Δ : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {old : Library N} {M : Places N} {P : Name → Prop} {Γ : List LocalDecl}
    {env : Scope (Names N) Ω} {h g : T (Names N) Ω head} {a : N} {ls ms : List VLevel}
    {S : T (Names N) Ω scheme} {V : T (Names N) Ω UnseenValues.value} {w : TermAt N Ω}

/-- The terminal operation distinguishes an ordinary signature,
a family declaration and a quotient. Its identity persists through
substitution for all surrounding variables. -/
inductive Depth (i : Nat) : {Ω : List (Ty H Empty)} → Nat → T (Names N) Ω scheme → Prop where
  | terminal {Ω : List (Ty H Empty)} {S : T (Names N) Ω scheme} :
      i ≠ levelsOperation →
      (∀ ⦃Δ : List (Ty H Empty)⦄ (δ : Local (Names N) Ω Δ),
        ReadbackOrigins.tag (bind (S := ParameterTerms Terms (Names N)) δ S) = some i) → Depth i 0 S
  | abstract {Ω : List (Ty H Empty)} {n : Nat} {S : T (Names N) (level::Ω) scheme} :
      Depth i n S → Depth i (n+1) (forLevels S)

variable {i : Nat}

theorem Depth.ends (d : Depth i n S) : Ends i S := by
  induction d with
  | terminal no fixed => exact .terminal no fixed
  | abstract _ ih => exact .levels ih

theorem Depth.map (d : Depth i n S) (δ : Local (Names N) Ω Δ) :
    Depth i n (bind (S := ParameterTerms Terms (Names N)) δ S) := by
  induction d generalizing Δ with
  | terminal last stable =>
    refine .terminal last ?_
    intro Ω ε
    rw [bind_comp]
    exact stable _
  | abstract _ ih => exact .abstract (ih (liftSub δ [level]))

theorem Depth.move (d : Depth i n S) (ρ : Ren (ParameterTerms Terms (Names N)) Ω Δ) :
    Depth i n (rename (S := ParameterTerms Terms (Names N)) ρ S) := by
  rw [← bind_var_eq_rename]
  exact d.map _

theorem Depth.remaining (d : Depth i n S) {f : VLevel → T (Names N) Ω level}
    {out : T (Names N) Ω scheme} (opened : Opens f S ls out) :
    ∃ k, n = ls.length + k ∧ Depth i k out := by
  induction ls generalizing out with
  | nil => exact ⟨n,(Nat.zero_add _).symm,(show out = S from opened).symm ▸ d⟩
  | cons l ls ih =>
    obtain ⟨body,prior,rfl⟩ := opened
    obtain ⟨k,size,depth⟩ := ih prior
    cases depth with
    | terminal last fixed => exact (last (Option.some.inj (fixed (fun _ x => .var x)).symm)).elim
    | abstract rest => exact ⟨_,by simp only [List.length_cons]; omega,rest.map _⟩

theorem Depth.finished (d : Depth i n S) {f : VLevel → T (Names N) Ω level}
    {out : T (Names N) Ω scheme} (opened : Opens f S ls out)
    (stop : ReadbackOrigins.tag out ≠ some levelsOperation) :
    ls.length = n ∧ ReadbackOrigins.tag out = some i := by
  obtain ⟨k,size,depth⟩ := d.remaining opened
  have terminal := depth.ends.now.resolve_left stop
  cases depth with
  | terminal => exact ⟨size.symm,terminal⟩
  | abstract => exact (stop rfl).elim

theorem Depth.wrap {S : T (Names N) (params n) scheme} (d : Depth i k S) :
    Depth i (n + k) (UnseenValues.forAll (Γ := []) n S) := by
  induction n generalizing k with
  | zero => rw [Nat.zero_add]; exact d
  | succ n ih =>
    rw [show n.succ + k = n + (k+1) by omega]
    exact ih d.abstract

theorem Depth.publish {S : T (Names N) (params n) scheme} (d : Depth i 0 S) :
    Depth i n (publish S) :=
  (d.move (LevelTransport.reverse n)).wrap

theorem published (w : TermAt N (params n)) (v : T (Names N) (params n) UnseenValues.value) :
    Depth saysOperation n (publish (saying w v)) :=
  Depth.publish (.terminal (by decide +kernel) (by intro _ _; rfl))

variable {D : ReadbackScope.Reader N U P}

theorem levels (ctx : ReadbackScope.State M U P env hs Γ D) (seen : Path old hs h S) :
    ∃ a s, ∃ ls : List VLevel, (a,s) ∈ old ∧ (∀ l ∈ ls, l.WF U) ∧ h = spine env.universeAt a ls ∧
      Opens env.universeAt (inContext Ω s) ls.reverse S := by
  induction seen with
  | start present => exact ⟨_,_,[],present,by simp,rfl,rfl⟩
  | step _ typed ih =>
    obtain ⟨a,s,ls,present,valid,rfl,earlier⟩ := ih
    obtain ⟨u,_,wf,_,eq,_,_⟩ := ctx.scale.compare ctx.locals typed
    refine ⟨a,s,ls ++ [u],present,?_,?_,?_⟩
    · simpa only [List.forall_mem_append,List.forall_mem_singleton] using And.intro valid wf
    · rw [HeadLevels.spine_cons,eq]
    · rw [List.reverse_append,List.reverse_singleton,List.singleton_append]
      exact ⟨_,earlier,by rw [eq]⟩

theorem matching (ctx : ReadbackScope.State M U P env hs Γ D) (valid : ∀ l ∈ ls, l.WF U)
    (same : From (Issued old) ⟨Ω,hs,sameHead (fromOutside env.universeAt a ls) g⟩) :
    ∃ ms : List VLevel, (∀ l ∈ ms, l.WF U) ∧ List.Forall₂ (· ≈ ·) ls ms ∧
      fromOutside env.universeAt a ms = g := by
  have quiet : ∀ j ∈ hs, HeadLevels.Clear j := by
    intro j h
    cases ctx.locals _ h <;> nofun
  induction ls generalizing g with
  | nil =>
    cases HeadLevels.recovers HeadLevels.clean_lib quiet (by kernel_rfl) same with
    | start => exact ⟨[],by simp,.nil,rfl⟩
  | cons l ls ih =>
    cases HeadLevels.recovers HeadLevels.clean_lib quiet (by kernel_rfl) same with
    | step prior agree =>
      obtain ⟨ms,ok,eq,rfl⟩ := ih (fun u hit => valid u (.tail _ hit)) prior
      obtain ⟨x,y,wf,good,left,right,related⟩ := ctx.scale.compare ctx.locals agree
      obtain rfl := ctx.distinct.level _ _ (valid l List.mem_cons_self) wf left
      exact ⟨y::ms,List.forall_mem_cons.mpr ⟨good,ok⟩,.cons related eq,by rw [right]; rfl⟩

theorem agreement (ctx : ReadbackScope.State M U P env hs Γ D) (valid : ∀ l ∈ ls, l.WF U)
    (same : From (Issued old) ⟨Ω,hs,sameHead (spine env.universeAt a ls) g⟩) :
    ∃ ms : List VLevel, (∀ l ∈ ms, l.WF U) ∧ List.Forall₂ (· ≈ ·) ls ms ∧ spine env.universeAt a ms = g := by
  obtain ⟨ms,ok,eq,rfl⟩ := matching ctx
    (ls := ls.reverse) (fun u h => valid u (List.mem_reverse.mp h)) same
  refine ⟨ms.reverse,fun u h => ok u (List.mem_reverse.mp h),?_,?_⟩
  · simpa only [List.reverse_reverse] using List.forall₂_reverse_iff.mpr eq
  · rw [spine,List.reverse_reverse]

theorem opening (ctx : ReadbackScope.State M U P env hs Γ D) (plain : Plain old)
    (seen : From (Issued old) ⟨Ω,hs,headSays h (saying w V)⟩) :
    ∃ a s, ∃ ls : List VLevel, (a,s) ∈ old ∧ (∀ l ∈ ls, l.WF U) ∧ h = spine env.universeAt a ls ∧
      Opens env.universeAt (inContext Ω s) ls.reverse (saying w V) :=
  levels ctx ((plain.direct ctx.locals).mp seen)

end
end ReadbackSpine
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
