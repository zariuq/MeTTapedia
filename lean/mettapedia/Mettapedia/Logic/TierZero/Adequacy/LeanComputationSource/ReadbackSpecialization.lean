module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ReadbackSpine
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecordVocabulary
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Universe specialization of a printed expression

Changing universe parameters commutes with the expression printer.
The statement handles an entire dictionary, including its record
and literal vocabulary, then passes beneath an arbitrary telescope.
It neither rechecks the declaration nor assumes a typing judgment.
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

open LevelTransport (assignment)
open RecursorSubstitution (Map apply under_apply)
open ScopeSubstitution (Carries)
open FamilyControls (Directory environment)

namespace ReadbackSpecialization

noncomputable section

variable {N : Type} {U n : Nat} {Ω Δ : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {M : Places N} {P : Name → Prop} {Γ : List LocalDecl} {ls : List VLevel}
    {src : Scope (Names N) Δ} {env : Scope (Names N) Ω}
    {σ : Map (Names N) Δ Ω} {e : Expr} {d : Directory N}

structure Agrees (σ : Map (Names N) Δ Ω) (ls : List VLevel)
    (src : Scope (Names N) Δ) (env : Scope (Names N) Ω) : Prop where
  localAt : ∀ i, (src.localAt i).map (fun x => RecursorSubstitution.apply σ x) = env.localAt i
  levelAt : ∀ u, apply σ (src.universeAt u) = env.universeAt (u.inst ls)
  headAt : ∀ c us, apply σ (src.constantAt c us) = env.constantAt c (us.map (VLevel.inst ls))
  fieldAt : ∀ c, (apply σ (src.recordAt c).1,apply σ (src.recordAt c).2) = env.recordAt c
  dataAt : ∀ l, apply σ (src.literalAt l) = env.literalAt l

theorem Agrees.push (ok : Agrees σ ls src env) :
    Agrees (RecursorSubstitution.push σ) ls src.push env.push where
  localAt := by
    intro i
    cases i with
    | zero => rfl
    | succ i => simp only [Scope.push,← ok.localAt,Option.map_map,Function.comp_def,under_apply]
  levelAt := by intro u; simp only [Scope.push,under_apply,ok.levelAt]
  headAt := by intro c us; simp only [Scope.push,under_apply,ok.headAt]
  fieldAt := by intro c; simp only [Scope.push,under_apply,← ok.fieldAt c]
  dataAt := by intro l; simp only [Scope.push,under_apply,ok.dataAt]

theorem Agrees.write (ok : Agrees σ ls src env) (e : Expr) :
    Carries σ src env e (e.instL ls) := by
  induction e generalizing Δ Ω with
  | bvar i => exact ok.localAt i
  | lit l =>
    change some (Scope.literal (apply σ (src.literalAt l))) = _
    rw [ok.dataAt]; rfl
  | const c us =>
    change some (UnseenValues.const (apply σ (src.constantAt c us))) = _
    rw [ok.headAt]; rfl
  | sort u =>
    change some (sortAt noSorts (apply σ (src.universeAt u))) = _
    rw [ok.levelAt]; rfl
  | app _ _ f x => exact (f ok).app (x ok)
  | lam _ _ a b => exact (a ok).lam (b ok.push)
  | forallE _ _ a b => exact (a ok).prod (b ok.push)
  | letE _ _ _ a v b => exact (a ok).letE (v ok) (b ok.push)
  | proj c i _ x => exact (x ok).proj i (ok.fieldAt c)

theorem level (M : Places N) (U : Nat) (size : ls.length = n) (u : VLevel) :
    apply (assignment (LevelFacts.read M U) ls n) (LevelFacts.read M n u) =
      LevelFacts.read M U (u.inst ls) := by
  have move {Ω : List (Ty H Empty)} (eq : LevelAgreement.context [] U = Ω) :
      apply (assignment (LevelFacts.atScope M U eq) ls n) (LevelFacts.read M n u) =
        LevelFacts.atScope M U eq (u.inst ls) := by
    subst Ω
    exact PageLevels.specialized M [] U size u
  exact move (LevelFacts.order U)

theorem heads (M : Places N) (U : Nat) (size : ls.length = n) (a : N) (us : List VLevel) :
    apply (assignment (LevelFacts.read M U) ls n) (fromOutside (LevelFacts.read M n) a us) =
      fromOutside (LevelFacts.read M U) a (us.map (VLevel.inst ls)) := by
  induction us with
  | nil => rfl
  | cons u us ih => exact congrArg₂ atLevel ih (level M U size u)

theorem ordinary (M : Places N) (d : Directory N) (U : Nat) (size : ls.length = n) :
    Agrees (assignment (LevelFacts.read M U) ls n) ls (environment M d n) (environment M d U) where
  localAt _ := rfl
  levelAt := level M U size
  headAt := by
    intro c us
    change apply _ (spine (LevelFacts.read M n) (d.names c) us) =
      spine (LevelFacts.read M U) (d.names c) _
    rw [spine,spine,heads M U size,List.map_reverse]
  fieldAt c := congrArg (fun k => (constant (d.fields c).1,k)) (RecursorSubstitution.position _ _)
  dataAt _ := RecordVocabulary.literal _ _ _ _

theorem under_head (env : Scope (Names N) Ω) (a : N) (ls : List VLevel) :
    under (fromOutside env.universeAt a ls) = fromOutside env.push.universeAt a ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih => exact congrArg (fun h => atLevel h (under (env.universeAt l))) ih

theorem names (path : Extension (environment M d U) env hs Γ) (c : Name) (ls : List VLevel) :
    env.constantAt c ls = spine env.universeAt (d.names c) ls := by
  induction path with
  | start => rfl
  | next _ _ ih | letE _ _ _ ih =>
    rw [Scope.push]
    exact (congrArg under ih).trans (under_head _ _ _)

theorem assigned_push (env : Scope (Names N) Ω) (ls : List VLevel) {s : Ty H Empty}
    (w : T (Names N) (params n) s) :
    apply (assignment env.push.universeAt ls n) w =
      under (apply (assignment env.universeAt ls n) w) := by
  let ρ : FamilyIndices.R (Names N) Ω (expr::Ω) := fun _ x => .succ x
  have eq : assignment env.push.universeAt ls n =
      RecursorSubstitution.renameTo (assignment env.universeAt ls n) ρ := by
    funext s x
    obtain rfl := LevelTransport.only x
    rw [RecursorSubstitution.renameTo,LevelTransport.at_level,LevelTransport.at_level]
    rfl
  rw [eq,RecursorSubstitution.moved]
  rfl

/-- The levels and the public directory are unaffected by the
choice of types and values in local declarations. -/
inductive Layers (root : Scope (Names N) (params U)) :
    {Ω : List (Ty H Empty)} → Scope (Names N) Ω → Prop where
  | start : (∀ i, root.localAt i = none) → Layers root root
  | push {Ω : List (Ty H Empty)} {env : Scope (Names N) Ω} :
      Layers root env → Layers root env.push

variable {root : Scope (Names N) (params U)}

theorem Layers.ordinary (path : Extension root env hs Γ) : Layers root env := by
  induction path with
  | start clean => exact .start clean
  | next _ _ ih | letE _ _ _ ih => exact ih.push

theorem Layers.empty (path : Layers root env) : ∀ i, root.localAt i = none := by
  induction path with
  | start clean => exact clean
  | push _ ih => exact ih

theorem inside (path : Layers root env) {w : TermAt N (params n)}
    (read : Reads U P root (apply (assignment root.universeAt ls n) w) e) :
    Reads U P env (apply (assignment env.universeAt ls n) w) e := by
  have closed : e.ClosedN 0 :=
    (ScopedConstructors.write_iff (ConversionLibrary.width (MixedAnswers.Aligned.start path.empty)) _).mp
      (Option.isSome_iff_exists.mpr ⟨_,read.word⟩)
  induction path with
  | start => exact read
  | push _ ih =>
    rw [assigned_push]
    simpa only [Expr.lift,closed.liftN_eq (Nat.zero_le _)] using ih.lift

theorem Agrees.specialize {source : Scope (Names N) (params n)}
    (agree : Agrees (assignment root.universeAt ls n) ls source root)
    (path : Layers root env) {w : TermAt N (params n)}
    (written : source.write e = some w) (names : e.NamesIn P) (well : ∀ l ∈ ls, l.WF U) :
    Reads U P env (apply (assignment env.universeAt ls n) w) (e.instL ls) := by
  refine inside path ⟨Expr.LevelWF.instL well _,(Expr.namesIn_instL P e ls).mpr names,?_⟩
  have related := agree.write e
  unfold Carries at related
  rw [← related,written]
  rfl

theorem printed (path : Extension (environment M d U) env hs Γ) {w : TermAt N (params n)}
    (written : (environment M d n).write e = some w) (names : e.NamesIn P)
    (size : ls.length = n) (well : ∀ l ∈ ls, l.WF U) :
    Reads U P env (apply (assignment env.universeAt ls n) w) (e.instL ls) :=
  (ordinary M d U size).specialize (.ordinary path) written names well

end
end ReadbackSpecialization
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
