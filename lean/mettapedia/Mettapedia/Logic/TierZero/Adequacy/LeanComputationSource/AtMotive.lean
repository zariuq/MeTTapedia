module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecursorFacts
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The indices supplied to a motive

The family and its motive are applied to the same sequence of terms.
The former is a function of the declaration head and the latter is
a function of the motive variable. Each index comes from outside both.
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
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts unit empty)
open CodedDerivations FamilyFormation
open ParametricSource (objects)
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open UnseenValues (expr level sameLevel sameLevelAt zeroAt)
open scoped UnseenValues
open Ordinary (From from_iff)
open EquationPermission (elimination large small unbounded withK inferred)
open ConstructorLookup (seqTy eta)
open Lean4Lean (VLevel)
open Mettapedia.Languages.Lean.Spec

namespace AtMotive

open Elimination (under family)
open AppliedFamily (appAt)
open UnseenValues (head)
open InductiveAdmission (abstractHead)
open ContainerInstance (beneath shift applyArgs)
open Introductions (Predicate ReadingOf)
open RecursorFacts (motiveAt motive)

def sites : List Nat := evaluated% (["AtType","AtIndex"].map names.idxOf)

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Γ : List (Ty H V)}

noncomputable section

def askAt (τ : Parameter [] → Ty H V)
    (f : T B (head :: Γ) expr) (d : T B Γ head) (p : T B Γ expr) (i : T B (expr :: Γ) expr) : J B Γ :=
  ⟨⟨.inl (judgment% "at"),τ⟩,
    .cons (abstractHead f) (.cons d (.cons p (.cons (family i) .nil)))⟩

abbrev ask (f : T B (head :: Γ) expr) (d : T B Γ head) (p : T B Γ expr) (i : T B (expr :: Γ) expr) :=
  askAt noSorts f d p i

abbrev sourceRules : List (Scheme H ParametricDecode.Rule) := part logicText.rules sites
abbrev Rule := Reading (withRules logicText sourceRules)

def first : Rule :=
  let E := beneath (selection := sourceRules) [("F",[head])] <|
    scope (names := []) [("d",head),("T",expr),("F",.arrow head expr),("S",expr),
      ("P",expr)]
    [("F",1),("F",1),("d",0),("T",0),("F",0),("S",0),("P",0)]
  let d : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 5))) .nil
  let t : T (unknowns E) [] expr := .op (.inr (.mk (1 : Fin 5))) .nil
  let f {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (2 : Fin 5))) (.cons x .nil)
  let s : T (unknowns E) [] expr := .op (.inr (.mk (3 : Fin 5))) .nil
  let p : T (unknowns E) [] expr := .op (.inr (.mk (4 : Fin 5))) .nil
  .mk [] E ([premise [] (motive d t (f (.var .zero)) s p)],ask (f (.var .zero)) d p (.var .zero))

def more : Rule :=
  let E := beneath (selection := sourceRules) [("F",[head]),("i",[expr])] <|
    scope (names := []) [("F",.arrow head expr),("a",expr),("d",head),("P",expr),
      ("i",.arrow expr expr)]
    [("F",1),("i",1),("F",1),("i",1),("F",0),("a",0),("d",0),
      ("P",0),("i",0)]
  let f {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (0 : Fin 5))) (.cons x .nil)
  let a {Ω} : T (unknowns E) Ω expr := .op (.inr (.mk (1 : Fin 5))) .nil
  let d : T (unknowns E) [] head := .op (.inr (.mk (2 : Fin 5))) .nil
  let p : T (unknowns E) [] expr := .op (.inr (.mk (3 : Fin 5))) .nil
  let i {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (4 : Fin 5))) (.cons x .nil)
  .mk [] E ([premise [] (ask (f (.var .zero)) d p (i (.var .zero)))],
    ask (appAt noSorts (f (.var .zero)) a) d p (appAt noSorts (i (.var .zero)) a))

abbrev allSites := [first,more]

theorem read : readings (withRules logicText sourceRules) = .ok allSites := by kernel_reflexivity

end

variable [DecidableEq V] {C : GuardedPremises.Interpretation B} {D : Predicate B}

section
variable (hs : Facts Judged B Γ) (σ : Parameter [] → Ty H V)

theorem first_use (θ : Given first σ B Γ) :
    let d : T B Γ head := kernel! θ (0 : Fin 5)
    let t : T B Γ expr := kernel! θ (1 : Fin 5)
    let f : T B (head :: Γ) expr := kernel! θ (2 : Fin 5)
    let s : T B Γ expr := kernel! θ (3 : Fin 5)
    let p : T B Γ expr := kernel! θ (4 : Fin 5)
    Goes C D hs first σ θ ↔
      (D ⟨Γ,hs,motive d t f s p⟩ → D ⟨Γ,hs,ask f d p (.var .zero)⟩) := by
  intro d t f s p
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ,writtenHyps hs,motiveAt (image σ) (written d) (written t)
        (writtenAtVar f) (written s) (written p)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq,writtenAtVar_eq])
  · exact .trans (b := askAt (image σ) (writtenAtVar f) (written d) (written p) (.var .zero))
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenAtVar_eq,written_eq])

theorem more_use (θ : Given more σ B Γ) :
    let f : T B (head :: Γ) expr := kernel! θ (0 : Fin 5)
    let a : T B Γ expr := kernel! θ (1 : Fin 5)
    let d : T B Γ head := kernel! θ (2 : Fin 5)
    let p : T B Γ expr := kernel! θ (3 : Fin 5)
    let i : T B (expr :: Γ) expr := kernel! θ (4 : Fin 5)
    Goes C D hs more σ θ ↔
      (D ⟨Γ,hs,ask f d p i⟩ →
       D ⟨Γ,hs,ask (appAt noSorts f (shift head a)) d p (appAt noSorts i (under a))⟩) := by
  intro f a d p i
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ,writtenHyps hs,
        askAt (image σ) (writtenAtVar f) (written d) (written p) (writtenAtVar i)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq,writtenAtVar_eq])
  · exact .trans (b := askAt (image σ) (appAt (image σ) (writtenAtVar f) (writtenBelow head a))
        (written d) (written p) (appAt (image σ) (writtenAtVar i) (writtenBelow expr a)))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenAtVar_eq,writtenBelow_eq])
end

inductive Needed (D : Predicate B) : Predicate B
  | first {Ω : List (Ty H V)} {hs : Facts Judged B Ω} {d t f s p} :
      D ⟨Ω,hs,motive d t f s p⟩ → Needed D ⟨Ω,hs,ask f d p (.var .zero)⟩
  | more {Ω : List (Ty H V)} {hs : Facts Judged B Ω} {d p f i} (a : T B Ω expr) :
      D ⟨Ω,hs,ask f d p i⟩ →
      Needed D ⟨Ω,hs,ask (appAt noSorts f (shift head a)) d p (appAt noSorts i (under a))⟩

theorem introductions : ReadingOf (B := B) (judgment% "at") sites Needed where
  cover := ⟨by kernel_reflexivity,by simp⟩
  weaken := by
    intro _ _ lift _ step
    cases step with
    | first h => exact .first (lift _ h)
    | more a h => exact .more a (lift _ h)
  exactRead := by
    intro C D
    rw [Introductions.selected read (by kernel_reflexivity) C D]
    simp only [allSites,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    constructor
    · rintro ⟨start,next⟩ u step
      cases step with
      | @first Ω hs d t f s p h =>
        exact (first_use hs noSorts (Fin.cons (kernel! d)
          (four (kernel! t) (kernel! f) (kernel! s) (kernel! p)))).mp (start _ _ _ hs) h
      | @more Ω hs d p f i a h =>
        exact (more_use hs noSorts (Fin.cons (kernel! f)
          (four (kernel! a) (kernel! d) (kernel! p) (kernel! i)))).mp (next _ _ _ hs) h
    · intro use
      exact ⟨fun _ σ θ hs => (first_use hs σ θ).mpr (fun h => use (.first h)),
        fun _ σ θ hs => (more_use hs σ θ).mpr (fun h => use (.more _ h))⟩


abbrev Clear (a : J B Γ) := Introductions.Clear (judgment% "at") a

/-- The path to the common result is the same on both sides. -/
noncomputable def along {s : Ty H V} (f : T B (s :: Γ) expr) (args : List (T B Γ expr)) :=
  applyArgs f (args.map (shift s))

omit [DecidableEq V] in
theorem last {s : Ty H V} (f : T B (s :: Γ) expr) (args : List (T B Γ expr)) (a : T B Γ expr) :
    along f (args ++ [a]) = appAt noSorts (along f args) (shift s a) := by
  simp [along,applyArgs]

variable {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Γ}
    (clean : ∀ a, A a → Clear a) (quiet : ∀ a ∈ hs, Clear a)
    (library : ∀ a, A a → Introductions.Clear (judgment% "motive") a)

/-- The input and output are built from the same argument occurrences.
This records their order, including repeated ones. -/
def Condition (u : Query Judged B) : Prop :=
  (∀ a ∈ u.hypotheses, Clear a) →
  ∀ ⦃f d p i⦄, u.conclusion = ask f d p i →
    ∃ t g s args, motive d t g s p ∈ u.hypotheses ∧ f = along g args ∧ i = along (.var .zero) args

omit [DecidableEq V] in
theorem other {u : Query Judged B} (h : Clear u.conclusion) : Condition u := by
  intro _ _ _ _ _ eq
  exact (h (congrArg (fun j => j.head.index) eq)).elim

include library in
theorem step {u : Query Judged B} (needed : Needed (fun q => From A q ∧ Condition q) u) :
    Condition u := by
  intro visible f d p i same
  cases needed with
  | first h =>
    cases same
    exact ⟨_,_,_,[],(RecursorFacts.motive_iff library _ _ _ _ _).mp h.1,rfl,rfl⟩
  | more a h =>
    cases same
    obtain ⟨t,g,s,xs,mem,source,target⟩ := h.2 visible rfl
    refine ⟨t,g,s,xs ++ [a],mem,?_,?_⟩
    · rw [last,source]
    · rw [last,target]

include clean library in
theorem holds {u : Query Judged B} (shown : From A u) : Condition u := by
  refine MutualReadings.invariant ?_ ?_ ?_ shown
  · intro Ω ls a m h
    exact other (u := ⟨Ω,ls,a⟩) (h a m) h
  · intro ps q rule
    rcases rule with law | line
    · cases law
      exact other (by nofun)
    · cases line with
      | line _ hit => exact other (clean _ hit)
  · intro q
    by_cases apart : Clear q.conclusion
    · exact .inl (other apart)
    · exact .inr ⟨_,_,_,not_not.mp apart,introductions,fun _ h => step library h⟩

theorem use_motive {d t f s p} (mem : motive d t f s p ∈ hs) (xs : List (T B Γ expr)) :
    From A ⟨Γ,hs,ask (along f xs) d p (along (.var .zero) xs)⟩ := by
  have build := introductions.generate (D := From A) (pageOf logicText).derivesBy_closed
  induction xs using List.reverseRecOn with
  | nil => exact build (.first ((pageOf logicText).derivesBy_closed.hypothesis mem))
  | append_singleton xs x ih => rw [last,last]; exact build (.more x ih)

include clean quiet library

theorem iff_spine (f : T B (head :: Γ) expr) (d : T B Γ head) (p : T B Γ expr) (i : T B (expr :: Γ) expr) :
    From A ⟨Γ,hs,ask f d p i⟩ ↔
      ∃ t g s args, motive d t g s p ∈ hs ∧ f = along g args ∧ i = along (.var .zero) args := by
  refine ⟨fun h => holds clean library h quiet rfl,?_⟩
  rintro ⟨_,_,_,args,mem,rfl,rfl⟩
  exact use_motive mem args

theorem from_binder (legal : RecursorFacts.Scoped hs) {f d p i}
    (step : From A ⟨Γ,hs,ask f d p i⟩) : ∃ v : Var Γ expr, p = .var v := by
  obtain ⟨_,_,_,_,mem,_⟩ := (iff_spine clean quiet library _ _ _ _).mp step
  obtain ⟨_,known⟩ := legal
  obtain ⟨x,eq,_⟩ := (known _ mem).motive_role
  exact ⟨x,eq⟩

theorem same_member (legal : RecursorFacts.Scoped hs) {f d p i g e j}
    (left : From A ⟨Γ,hs,ask f d p i⟩) (right : From A ⟨Γ,hs,ask g e p j⟩) : d = e := by
  obtain ⟨_,_,_,_,first,_⟩ := (iff_spine clean quiet library _ _ _ _).mp left
  obtain ⟨_,_,_,_,second,_⟩ := (iff_spine clean quiet library _ _ _ _).mp right
  exact (legal.unique_motive first second).1


section
omit clean quiet library [DecidableEq V]

open ParametricSource (ParameterTerms)

theorem shift_injective {s : Ty H V} {a b : T B Γ expr} (eq : shift s a = shift s b) : a = b :=
  rename_injective (Strengthener.ofWeaken (ParameterTerms Terms B) s) eq

theorem app_injective {f g x y : T B Γ expr}
    (eq : appAt noSorts f x = appAt noSorts g y) : f = g ∧ x = y := by
  cases eq
  exact ⟨rfl,rfl⟩

theorem longer (f x : T B Γ expr) : sizeOf f < sizeOf (appAt noSorts f x) := by
  let args : Args (ParameterTerms Terms B) [([],expr),([],expr)] Γ := .cons f (.cons x .nil)
  have strict : sizeOf f < sizeOf args := by
    have parts := Args.cons.sizeOf_spec (S := ParameterTerms Terms B) (bs := []) f
      (Args.cons (bs := []) x Args.nil)
    unfold args
    omega
  refine Nat.lt_trans strict ?_
  erw [appAt,Term.op.sizeOf_spec]
  exact Nat.lt_add_of_pos_left (by omega)

theorem growth {s : Ty H V} (f : T B (s :: Γ) expr) (args : List (T B Γ expr)) :
    sizeOf f ≤ sizeOf (along f args) := by
  induction args using List.reverseRecOn with
  | nil => exact Nat.le_refl _
  | append_singleton xs x ih => rw [last]; exact Nat.le_trans ih (Nat.le_of_lt (longer ..))

theorem nonempty {s : Ty H V} (f : T B (s :: Γ) expr) (args : List (T B Γ expr))
    (x : T B Γ expr) : along f (args ++ [x]) ≠ f := by
  rw [last]
  exact fun eq => (ne_of_lt ((growth f args).trans_lt (longer _ (shift s x)))).symm (congrArg sizeOf eq)

theorem indices_unique {s : Ty H V} {f : T B (s :: Γ) expr} {xs ys : List (T B Γ expr)}
    (same : along f xs = along f ys) : xs = ys := by
  induction xs using List.reverseRecOn generalizing ys with
  | nil =>
    induction ys using List.reverseRecOn with
    | nil => rfl
    | append_singleton ys y _ => exact (nonempty f ys y same.symm).elim
  | append_singleton xs x ih =>
    induction ys using List.reverseRecOn with
    | nil => exact (nonempty f xs x same).elim
    | append_singleton ys y _ =>
      rw [last,last] at same
      obtain ⟨prefixes,suffix⟩ := app_injective same
      rw [ih prefixes,shift_injective suffix]
end

/-- Keeping the same binder and input fixes both the member and the
index function. Neither the order nor the number of copies can change. -/
theorem deterministic (legal : RecursorFacts.Scoped hs) {f d p i e j}
    (left : From A ⟨Γ,hs,ask f d p i⟩) (right : From A ⟨Γ,hs,ask f e p j⟩) : d = e ∧ i = j := by
  obtain ⟨_,_,_,_,first,source,rfl⟩ := (iff_spine clean quiet library _ _ _ _).mp left
  obtain ⟨_,_,_,_,second,other,rfl⟩ := (iff_spine clean quiet library _ _ _ _).mp right
  obtain ⟨member,_,rfl,_⟩ := legal.unique_motive first second
  rw [indices_unique (source.symm.trans other)]
  exact ⟨member,rfl⟩

end AtMotive
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
