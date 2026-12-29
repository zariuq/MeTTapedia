module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ReadbackLanguage
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Recovering the binding context of a source conversion

A local lookup must point to a declaration in the reference context.
Universe hypotheses can be interleaved with these declarations.
Their positions recover the actual universe levels, including levels
introduced by intermediate steps of a conversion.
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
open UnseenValues (expr level head sameLevel sortAt zeroAt convert)
open FieldIndices (Scope)
open Elimination (inside bindsAt under)
open Mettapedia.Languages.Lean
open GuardedPremises (Query Facts)
open Ordinary (From params context)
open CodedDerivations
open scoped UnseenValues
open Spec (Expr LocalDecl Revision LocalTyLookup LocalValLookup)
open Lean4Lean (VLevel)
open Files (Names Issued)
open DeclarationOrder (Library)
open ContextualAssumptions (Locals letFacts)
open SelectedSpine (TermAt)
open OpenContributions (Extension)
open ScopeReflection (Separates Slots)
open _root_.Lean (Name)

namespace ReadbackScope

noncomputable section

variable {N : Type} {M : Places N} {U : Nat}
    {old : Library N} {Ω : List (Ty H Empty)} {env : Scope (Names N) Ω}
    {hs : Facts Judged (Names N) Ω} {Γ : List LocalDecl}
    {root : Scope (Names N) (params U)}
    {P : Name → Prop} {u v : VLevel} {x y A : Expr}
    {a b d : TermAt N Ω} {j : J (Names N) Ω}

theorem under_origin (M : Places N) (Δ : List (Ty H Empty)) (U : Nat) (u : VLevel) :
    under (LevelBoundary.origin (B := Names N) noParameters M Δ U u) =
      LevelBoundary.origin noParameters M (expr::Δ) U u := by
  induction u with
  | zero => rfl
  | param n => exact FieldSorting.push_parameter (B := Names N) noParameters M Δ U n
  | succ _ ih => exact congrArg (FieldSorting.riseAt noSorts) ih
  | max _ _ left right => exact congrArg₂ (FieldLevels.supAt noSorts) left right
  | imax _ _ left right => exact congrArg₂ (ProjectionInputs.productAt noSorts) left right

/-- The levels occupy the outer part of the scope. -/
inductive Universe (M : Places N) (U : Nat) : {Ω : List (Ty H Empty)} → Scope (Names N) Ω → Prop where
  | atDepth (Δ : List (Ty H Empty)) {scope : Scope (Names N) (LevelAgreement.context Δ U)} :
      (∀ a ∈ Δ, a = expr) →
      scope.universeAt = LevelBoundary.origin noParameters M Δ U → Universe M U scope

theorem initialAt {D : Scope (Names N) Ω} (eq : LevelAgreement.context [] U = Ω)
    (levels : D.universeAt = LevelFacts.atScope M U eq) : Universe M U D := by
  subst Ω
  exact .atDepth [] (by simp) levels

theorem Universe.start (levels : root.universeAt = LevelFacts.read M U) : Universe M U root :=
  initialAt (LevelFacts.order U) levels

theorem Universe.push (ok : Universe M U env) : Universe M U env.push := by
  cases ok with
  | atDepth Δ all lv =>
    refine .atDepth (expr::Δ) (List.forall_mem_cons.mpr ⟨rfl,all⟩) ?_
    funext l
    simp only [Scope.push,lv,under_origin]

theorem Universe.zero (ok : Universe M U env) : env.universeAt .zero = zeroAt noSorts := by
  cases ok with
  | atDepth _ _ lv => rw [lv]; rfl

theorem Universe.succ (ok : Universe M U env) (l : VLevel) :
    env.universeAt (.succ l) = FieldSorting.riseAt noSorts (env.universeAt l) := by
  cases ok with
  | atDepth _ _ lv => rw [lv]; rfl

theorem Universe.product (ok : Universe M U env) (u v : VLevel) :
    env.universeAt (.imax u v) =
      ProjectionInputs.productAt noSorts (env.universeAt u) (env.universeAt v) := by
  cases ok with
  | atDepth _ _ lv => rw [lv]; rfl

theorem Universe.compare (ok : Universe M U env) (localFacts : Locals hs)
    {l m : T (Names N) Ω level} (p : From (Issued old) ⟨Ω,hs,sameLevel l m⟩) :
    ∃ u v : VLevel, u.WF U ∧ v.WF U ∧ l = env.universeAt u ∧ m = env.universeAt v ∧ u ≈ v := by
  cases ok with
  | atDepth Δ all lv =>
    classical
    let extra := hs.filter (fun j => decide (LevelAgreement.separate j))
    have quiet : ∀ j ∈ extra, LevelAgreement.separate j :=
      fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
    have clean : ∀ j, Issued old j → LevelAgreement.separate j := by
      rintro _ ⟨_,_,rfl⟩
      exact show 5 ≠ 2 by decide
    rw [lv]
    apply (LevelBoundary.equation_iff noParameters M clean Δ quiet).mp
    refine Substitutive.more (MixedTransport.move old) p ?_
    intro j h
    by_cases sep : LevelAgreement.separate j
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨h,decide_eq_true sep⟩)
    cases localFacts j h with
    | parameter x => exact List.mem_append_left _ (HeaderFacts.parameter M Δ all x)
    | guard => exact (sep (show 0 ≠ 2 by decide)).elim
    | lookup => exact (sep (show 1 ≠ 2 by decide)).elim
    | value => exact (sep (show 3 ≠ 2 by decide)).elim
    | family => exact (sep (show LocalJudgments.memberAt ≠ 2 by decide +kernel)).elim

variable {D : Reader N U P}

/-- The two kinds of lookup remember their position and use the same
spelling as the independent context. -/
inductive Fact (D : Reader N U P) (env : Scope (Names N) Ω) (Γ : List LocalDecl) :
    J (Names N) Ω → Prop where
  | parameter (x : Var Ω level) : Fact D env Γ (sameLevel (.var x) (.var x))
  | guard (x y a : TermAt N Ω) : Fact D env Γ (convert x y a)
  | hypothesis {i : Nat} {a b : TermAt N Ω} {A : Expr} :
      D.term env a (.bvar i) → D.term env b A → LocalTyLookup Γ i A →
      Fact D env Γ (bindsAt noSorts a b)
  | definition {i : Nat} {a b c : TermAt N Ω} {v A : Expr} :
      D.term env a (.bvar i) → D.term env b v → D.term env c A → LocalValLookup Γ i v A →
      Fact D env Γ (ContextualAssumptions.valueAt noSorts a b c)

theorem Fact.localFact (ok : Fact D env Γ j) (slots : Slots env) :
    ContextualAssumptions.Local j := by
  cases ok with
  | parameter x => exact .parameter x
  | guard x y a => exact .guard x y a
  | hypothesis atIndex _ _ =>
    obtain ⟨_,rfl⟩ := D.index slots atIndex
    exact .lookup _ _
  | definition atIndex _ _ _ =>
    obtain ⟨_,rfl⟩ := D.index slots atIndex
    exact .value _ _ _

theorem Fact.push (ok : Fact D env Γ j) (entry : LocalDecl) :
    Fact D env.push (entry :: Γ) (j.weaken (S := Constructor.signature Terms Empty) [expr]) := by
  cases ok with
  | parameter x => exact .parameter (.succ x)
  | guard x y a => exact .guard (under x) (under y) (under a)
  | hypothesis i ty seen =>
    have shifted := D.lift i
    rw [Expr.lift,Expr.lift_bvar] at shifted
    exact .hypothesis shifted (D.lift ty) (.succ seen)
  | definition i value ty seen =>
    have shifted := D.lift i
    rw [Expr.lift,Expr.lift_bvar] at shifted
    exact .definition shifted (D.lift value) (D.lift ty) (.succ seen)

structure State (M : Places N) (U : Nat) (P : Name → Prop) (env : Scope (Names N) Ω)
    (hs : Facts Judged (Names N) Ω) (Γ : List LocalDecl) (D : Reader N U P := printed N U P) : Prop where
  scale : Universe M U env
  distinct : Separates U P P env env
  facts : ∀ j ∈ hs, Fact D env Γ j

theorem State.locals (ok : State M U P env hs Γ D) : Locals hs :=
  fun j mem => (ok.facts j mem).localFact ok.distinct.left

theorem State.start (levels : root.universeAt = LevelFacts.read M U)
    (separate : Separates U P P root root) : State M U P root (context N U) [] D where
  scale := .start levels
  distinct := separate
  facts := by
    intro j mem
    obtain ⟨w,rfl⟩ := (LevelFacts.in_file N U j).mp mem
    exact .parameter w

theorem State.older (ok : State M U P env hs Γ D) (entry : LocalDecl)
    {q : J (Names N) (expr::Ω)} (mem : q ∈ FamilyFormation.below expr hs) :
    Fact D env.push (entry :: Γ) q := by
  obtain ⟨_,h,rfl⟩ := List.mem_map.mp mem
  exact (ok.facts _ h).push entry

theorem State.bind (ok : State M U P env hs Γ D) (ty : D.term env a A) :
    State M U P env.push (inside hs a) (.cdecl A :: Γ) D where
  scale := ok.scale.push
  distinct := ok.distinct.bind
  facts := by
    intro _ mem
    rcases List.mem_cons.mp mem with rfl | earlier
    · exact .hypothesis (D.fresh env) (D.lift ty) .zeroC
    · exact ok.older _ earlier

theorem State.letE (ok : State M U P env hs Γ D) (ty : D.term env a A) (val : D.term env b x) :
    State M U P env.push (letFacts hs a b) (.ldecl A x :: Γ) D where
  scale := ok.scale.push
  distinct := ok.distinct.bind
  facts := by
    intro _ mem
    rcases List.mem_cons.mp mem with rfl | earlier
    · exact .definition (D.fresh env) (D.lift val) (D.lift ty) .zero
    rcases List.mem_cons.mp earlier with rfl | prior
    · exact .hypothesis (D.fresh env) (D.lift ty) .zeroL
    · exact ok.older _ prior

/-- A fresh variable can be interpreted by a definition. The source
still only knows its type, with no value lookup. -/
theorem State.assign (ok : State M U P env hs Γ D) (ty : D.term env a A) (v : Expr) :
    State M U P env.push (inside hs a) (.ldecl A v :: Γ) D where
  scale := ok.scale.push
  distinct := ok.distinct.bind
  facts := by
    intro _ mem
    rcases List.mem_cons.mp mem with rfl | earlier
    · exact .hypothesis (D.fresh env) (D.lift ty) .zeroL
    · exact ok.older _ earlier

theorem State.guard (ok : State M U P env hs Γ D) (x y t : TermAt N Ω) :
    State M U P env (convert x y t :: hs) Γ D where
  scale := ok.scale
  distinct := ok.distinct
  facts := by
    intro j mem
    rcases List.mem_cons.mp mem with rfl | older
    · exact .guard _ _ _
    · exact ok.facts _ older

/-- An ordinary opening of a telescope has no branch comparisons. -/
theorem no_comparison (path : Extension root env hs Γ) (m : j ∈ hs) :
    Introductions.Clear (judgment% "eq") j := by
  induction path with
  | start =>
    obtain ⟨_,rfl⟩ := (LevelFacts.in_file N U j).mp m
    nofun
  | next _ _ ih =>
    rcases List.mem_cons.mp m with rfl | before
    · nofun
    obtain ⟨_,hit,rfl⟩ := List.mem_map.mp before
    exact ih hit
  | letE _ _ _ ih =>
    rcases List.mem_cons.mp m with rfl | rest
    · nofun
    rcases List.mem_cons.mp rest with rfl | before
    · nofun
    obtain ⟨_,hit,rfl⟩ := List.mem_map.mp before
    exact ih hit

end
end ReadbackScope
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
