module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecordOpening
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProjectionTrace
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Separating parameters from indices in an application

The parameter prefix ends precisely at the first family binder.
Only this prefix may be used to instantiate the constructor. An index
cannot appear as a second argument to a one-parameter constructor.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level)
open FieldIndices (Scope)
open Elimination (under)
open ConstructorLookup (pos first following)
open Mettapedia.Languages.Lean

namespace RecordParameters

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open GuardedPremises (Query Facts)
open UnseenValues (head const headSays)
open Articles (name)
open InductiveAdmission (memberAt declaration)
open ConstructorLookup (seqTy eta after ctor stop marker flag Row tableOfRows)
open Elimination (block paramAt)
open AppliedFamily (appAt)
open EquationPermission (elimination)
open DeclaredFeatures (recTy)
open ContainerInstance (applyArgs underHead substitute Consumes applied_last)
open CopiedConstructors (nameAt)
open RecordSources (rows named)
open RecordOpening (Opens)
open ProjectionInputs (earlier record selection)
open Ordinary (From)
open FieldIndices.Scope (position)
open CodedDerivations
open scoped UnseenValues

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Γ : List (Ty H V)}
  {h g : T B Γ head} {k i : T B Γ pos} {q p : T B (head :: Γ) expr}
  {init b d : T B Γ block} {cs ds : T B Γ seqTy} {xs ys us vs : List (T B Γ expr)}
  {c : T B Γ name} {s f a t v : T B Γ expr} {l : T B Γ level}

/-- The family, as an application, with the supplied arguments. -/
noncomputable abbrev familyAt (g : T B Γ head) (k : T B Γ pos) (xs : List (T B Γ expr)) :=
  applyArgs (const (memberAt noSorts g k)) xs

/-- Only parameters are applied to the constructor. -/
noncomputable abbrev builder (g : T B Γ head) (k : T B Γ pos) (xs : List (T B Γ expr)) :=
  applyArgs (const (nameAt noSorts g k first)) xs

theorem split (hs : familyAt h k xs = applyArgs f ys) :
    ∃ ps, xs = ps ++ ys ∧ f = familyAt h k ps := by
  induction ys using List.reverseRecOn generalizing xs with
  | nil => exact ⟨xs, List.append_nil _ |>.symm, hs.symm⟩
  | append_singleton ys a ih =>
    rw [applied_last] at hs
    cases xs using List.reverseRecOn with
    | nil => cases hs
    | append_singleton xs x =>
      unfold familyAt at hs
      rw [applied_last] at hs
      have inject {f g x y : T B Γ expr} (eq : appAt noSorts f x = appAt noSorts g y) :
          f = g ∧ x = y := by cases eq; exact ⟨rfl,rfl⟩
      obtain ⟨before, rfl⟩ := inject hs
      obtain ⟨ps, rfl, head⟩ := ih before
      exact ⟨ps,List.append_assoc _ _ _,head⟩

/-- Two answers meeting a family boundary must stop after the same
parameters, even if the partition of the arguments is unknown.
Merely knowing that a prefix can be supplied is insufficient. -/
theorem partition (same : xs ++ us = ys ++ vs)
    (left : Consumes init xs b) (right : Consumes init ys d)
    (x : Opens h p i b cs) (y : Opens g q k d ds) :
    xs = ys ∧ us = vs ∧ b = d := by
  induction xs generalizing ys init with
  | nil =>
    change init = b at left
    subst init
    cases ys with
    | nil => exact ⟨rfl,same,right⟩
    | cons a ys =>
      obtain ⟨t,u,h,_⟩ := right
      exact (x.saturated t u h).elim
  | cons a xs ih =>
    obtain ⟨t,u,rfl,step⟩ := left
    cases ys with
    | nil =>
      change paramAt noSorts t u = d at right
      exact (y.saturated t u right.symm).elim
    | cons v ys =>
      obtain ⟨_,_,eq,rest⟩ := right
      cases eq
      change a :: (xs ++ us) = v :: (ys ++ vs) at same
      obtain ⟨rfl,tail⟩ := List.cons.inj same
      obtain ⟨rfl,rfl,rfl⟩ := ih tail step rest
      exact ⟨rfl,rfl,rfl⟩

/-- A completed argument prefix, independent of how it was found. -/
structure Base (A : ClosedJudgment Judged B → Prop) (hs : Facts Judged B Γ)
    (h : T B Γ head) (k : T B Γ pos) (xs : List (T B Γ expr)) (cs : T B Γ seqTy) where
  levelOf : T B Γ level
  mode : T B Γ elimination
  recursion : T B Γ recTy
  source : T B Γ block
  rest : T B Γ block
  available : From A ⟨Γ, hs, headSays h (declaration levelOf mode recursion source)⟩
  unique : ∀ l e r init, From A ⟨Γ, hs, headSays h (declaration l e r init)⟩ →
    l = levelOf ∧ e = mode ∧ r = recursion ∧ init = source
  supplied : Consumes source xs rest
  opened : Opens h (underHead xs) first rest cs

structure Clear (j : J B Γ) : Prop where
  arguments : ContainerInstance.Clear j
  opening : RecordOpening.Clear j
  earlier : Introductions.Clear (judgment% "earlierRecord") j
  record : Introductions.Clear (judgment% "structure") j
  lookup : Isolation.apart ConstructorLookup.chosen j
  walk : ProjectionTrace.Clear j

variable [DecidableEq V] {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Γ}
    (clean : ∀ a, A a → Clear a) (quiet : ∀ a ∈ hs, Clear a)

include clean quiet

theorem Base.applied (base : Base A hs h k xs cs) :
    From A ⟨Γ,hs,ContainerInstance.ask (familyAt h k xs) h k (underHead xs) base.rest⟩ :=
  (ContainerInstance.spine_iff (fun j m => (clean j m).arguments)
    (fun j m => (quiet j m).arguments) _ _ _ _ _ _ _).mpr
      ⟨rfl,rfl,rfl,_,_,_,_,base.available,base.supplied⟩

/-- If a block lookup succeeds anywhere on the application spine,
its division into parameters and indices is forced. -/
theorem Base.invert (base : Base A hs h k xs cs)
    (spine : familyAt h k (xs ++ us) = applyArgs f ys)
    (args : From A ⟨Γ, hs, ContainerInstance.ask f g i q b⟩)
    (body : From A ⟨Γ, hs, rows g first q b ds⟩) :
    h = g ∧ k = i ∧ q = underHead xs ∧ cs = ds ∧ us = ys := by
  obtain ⟨zs, aligned, rfl⟩ := split spine
  obtain ⟨rfl,rfl,rfl,l,e,r,ini,decl,consumed⟩ :=
    (ContainerInstance.spine_iff (fun j m => (clean j m).arguments)
      (fun j m => (quiet j m).arguments) _ _ _ _ _ _ _).mp args
  obtain ⟨_,_,_,rfl⟩ := base.unique l e r ini decl
  have opened := (RecordOpening.rows_iff (fun j m => (clean j m).opening)
    (fun j m => (quiet j m).opening)).mp body
  obtain ⟨rfl,rfl,rfl⟩ := partition aligned base.supplied consumed base.opened opened
  exact ⟨rfl,rfl,rfl,base.opened.unique opened,rfl⟩


section Indices
omit clean quiet

open RecordSteps (inferred_steps view_steps)
open UnseenValues (sameLevel)
open FieldLevels (sup)
open Elimination (oneAt)

inductive Origin (D : Introductions.Predicate B) : Introductions.Predicate B
  | source {Ω : List (Ty H V)} {localFacts : Facts Judged B Ω}
      {receiver start indices g slot q b c cs t l e r init rest : _} :
      receiver = applyArgs start indices →
      D ⟨Ω,localFacts,ContainerInstance.ask start g slot q b⟩ →
      D ⟨Ω,localFacts,headSays g (declaration l e r init)⟩ →
      D ⟨Ω,localFacts,EliminationTags.ask .earlier e⟩ →
      D ⟨Ω,localFacts,named g c⟩ →
      D ⟨Ω,localFacts,rows g first q b cs⟩ →
      D ⟨Ω,localFacts,after slot cs (ctor t (stop rest))⟩ →
      Origin D ⟨Ω,localFacts,earlier receiver c slot (substitute q (nameAt noSorts g slot first)) t l⟩

/-- An additional index changes the receiver, never the constructor. -/
theorem indices (xs : List (T B Γ expr)) (e : From A ⟨Γ, hs, earlier s c k v t l⟩) :
    From A ⟨Γ, hs, earlier (applyArgs s xs) c k v t l⟩ := by
  induction xs using List.reverseRecOn with
  | nil => exact e
  | append_singleton ys a ih =>
    rw [applied_last]
    exact inferred_steps.generate (D := From A) (pageOf logicText).derivesBy_closed
      (.index _ _ _ _ _ _ _ ih)

include clean quiet

theorem origin (e : From A ⟨Γ, hs, earlier s c k v t l⟩) :
    Origin (From A) ⟨Γ, hs, earlier s c k v t l⟩ := by
  refine inferred_steps.induct (fun a h => (clean a h).earlier) (Origin (From A)) ?_
    e (fun a h => (quiet a h).earlier) rfl
  intro q step good _
  cases step with
  | fromBlock f _ _ _ _ _ _ _ _ _ _ _ _ a b d n u p =>
    exact .source (start := f) (indices := []) rfl a.1 b.1 d.1 n.1 u.1 p.1
  | index _ x _ _ _ _ _ h =>
    cases h.2 good rfl with
    | @source _ _ _ s is _ _ _ _ _ _ _ _ _ _ _ _ eq a b d n u p =>
      exact .source (start := s) (indices := is ++ [x]) (by rw [applied_last, eq]) a b d n u p

theorem earlier_iff (base : Base A hs h k xs cs) :
    From A ⟨Γ, hs, earlier (familyAt h k (xs ++ us)) c i v t l⟩ ↔
      k = i ∧ v = builder h k xs ∧ l = base.levelOf ∧
      From A ⟨Γ, hs, EliminationTags.ask .earlier base.mode⟩ ∧
      From A ⟨Γ, hs, named h c⟩ ∧
      ∃ rest, From A ⟨Γ, hs, after k cs (ctor t (stop rest))⟩ := by
  constructor
  · intro step
    cases origin clean quiet step with
    | source eq args decl mode name opened row =>
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := base.invert clean quiet eq args opened
      obtain ⟨rfl,rfl,_,_⟩ := base.unique _ _ _ _ decl
      exact ⟨rfl, ContainerInstance.specializes .., rfl, mode, name, _, row⟩
  · rintro ⟨rfl,rfl,rfl,mode,name,rest,row⟩
    have spine : familyAt h k (xs ++ us) = applyArgs (familyAt h k xs) us :=
      List.foldl_append
    rw [spine, builder, ← ContainerInstance.specializes]
    exact indices us (inferred_steps.generate (D := From A) (pageOf logicText).derivesBy_closed
      (.fromBlock _ _ _ _ _ _ _ _ _ _ _ _ _ (base.applied clean quiet)
        base.available mode name base.opened.read row))

/-- The extra right to treat an older family as a structure
requires a positive result level and never permits structure eta. -/
theorem view_iff (base : Base A hs h k xs cs) (w : T B Γ eta) :
    From A ⟨Γ, hs, record (familyAt h k (xs ++ us)) c i w v t⟩ ↔
      k = i ∧ v = builder h k xs ∧ From A ⟨Γ, hs, named h c⟩ ∧
      ((us = [] ∧ ∃ rest, From A ⟨Γ, hs, after k cs (marker w (ctor t rest))⟩) ∨
      (w = flag false ∧ From A ⟨Γ, hs, EliminationTags.ask .earlier base.mode⟩ ∧
       From A ⟨Γ, hs, sameLevel (sup (oneAt noSorts) base.levelOf) base.levelOf⟩ ∧
       ∃ rest, From A ⟨Γ, hs, after k cs (ctor t (stop rest))⟩)) := by
  rw [view_steps.recover (fun a x => (clean a x).record) (fun a x => (quiet a x).record) rfl]
  constructor
  · intro step
    cases step with
    | explicit _ _ _ _ _ _ _ _ _ _ args root shape right =>
      have path : familyAt h k (xs ++ us) = applyArgs (familyAt h k (xs ++ us)) [] := rfl
      obtain ⟨rfl,rfl,rfl,rfl,eq⟩ := base.invert clean quiet path args shape
      exact ⟨rfl,ContainerInstance.specializes ..,root,.inl ⟨eq,_,right⟩⟩
    | bounded _ _ _ _ _ _ r ok =>
      obtain ⟨eq, val, rfl, mode, root, row⟩ := (earlier_iff clean quiet base).mp r
      exact ⟨eq,val,root,.inr ⟨rfl,mode,ok,row⟩⟩
  · rintro ⟨rfl,rfl,root,⟨rfl,rest,right⟩ | ⟨rfl,mode,ok,row⟩⟩
    · rw [List.append_nil, builder, ← ContainerInstance.specializes]
      exact .explicit _ _ _ _ _ _ _ _ _ _ (base.applied clean quiet) root base.opened.read right
    · exact .bounded _ _ _ _ _ _ ((earlier_iff clean quiet base).mpr ⟨rfl,rfl,rfl,mode,root,row⟩) ok

end Indices

end RecordParameters
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
