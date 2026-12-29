module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.AtMotive
public import Mettapedia.GSLT.Compilation.Correctness.FamilyArguments
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# A recursive argument with a dependent domain

Each extra argument binds an index of the field. The hypothesis is a
product over that argument and the recursive call is a lambda over the
same argument. Inside the two binders the family has changed position.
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

namespace RecursiveOccurrences

open Elimination (under family)
open AppliedFamily (appAt field)
open Returned (fieldAt)
open UnseenValues (head)
open InductiveAdmission (abstractHead)
open ContainerInstance (beneath shift substitute)
open Introductions (Predicate ReadingOf)
open FieldIndices.Scope (lam)
open ParametricSource (ParameterTerms)

def sites : List Nat := evaluated% (["RecursiveType","RecursiveOver"].map names.idxOf)

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Γ : List (Ty H V)}

noncomputable section

def lamAt (τ : Parameter [] → Ty H V) (w : T B Γ expr) (b : T B (expr :: Γ) expr) : T B Γ expr :=
  .op (.inl ⟨.declared ⟨.inl (operation% "lean:lam"),τ⟩,rfl⟩)
    (show Args (ParameterTerms Terms B) [([],expr),([expr],expr)] Γ from .cons w (.cons b .nil))

def askAt (τ : Parameter [] → Ty H V)
    (f : T B (head :: Γ) expr) (a : T B Γ expr) (d : T B Γ head) (p : T B Γ expr)
    (e v : T B (expr :: Γ) expr) : J B Γ :=
  ⟨⟨.inl (judgment% "recursive"),τ⟩,
    .cons (abstractHead f) (.cons a (.cons d (.cons p (.cons (family e) (.cons (family v) .nil)))))⟩

abbrev ask (f : T B (head :: Γ) expr) (a : T B Γ expr) (d : T B Γ head) (p : T B Γ expr)
    (e v : T B (expr :: Γ) expr) := askAt noSorts f a d p e v

abbrev use (i : T B (expr :: Γ) expr) (a : T B Γ expr) := appAt noSorts i (under a)

abbrev sourceRules : List (Scheme H ParametricDecode.Rule) := part logicText.rules sites
abbrev Rule := Reading (withRules logicText sourceRules)

def first : Rule :=
  let E := beneath (selection := sourceRules) [("F",[head]),("i",[expr])] <|
    scope (names := []) [("F",.arrow head expr),("a",expr),("d",head),("P",expr),
      ("i",.arrow expr expr)]
    [("F",1),("i",1),("F",1),("i",1),("i",1),("F",0),("a",0),
      ("d",0),("P",0),("i",0)]
  let f {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (0 : Fin 5))) (.cons x .nil)
  let a {Ω} : T (unknowns E) Ω expr := .op (.inr (.mk (1 : Fin 5))) .nil
  let d : T (unknowns E) [] head := .op (.inr (.mk (2 : Fin 5))) .nil
  let p : T (unknowns E) [] expr := .op (.inr (.mk (3 : Fin 5))) .nil
  let i {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (4 : Fin 5))) (.cons x .nil)
  .mk [] E ([premise [] (AtMotive.ask (f (.var .zero)) d p (i (.var .zero)))],
    ask (f (.var .zero)) a d p (appAt noSorts (i (.var .zero)) a)
      (appAt noSorts (i (.var .zero)) a))

def more : Rule :=
  let E := beneath (selection := sourceRules) [("F",[head]),("E",[expr]),("v",[expr])] <|
    scope (names := []) [("A",expr),("F",.arrow head (.arrow expr expr)),("a",expr),("d",head),
      ("P",expr),("E",.arrow expr (.arrow expr expr)),("v",.arrow expr (.arrow expr expr))]
    [("F",2),("E",2),("v",2),("F",2),("E",2),("v",2),("A",0),
      ("F",0),("a",0),("d",0),("P",0),("E",0),("v",0)]
  let w {Ω} : T (unknowns E) Ω expr := .op (.inr (.mk (0 : Fin 7))) .nil
  let f {Ω} (x : T (unknowns E) Ω head) (y : T (unknowns E) Ω expr) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (1 : Fin 7))) (.cons x (.cons y .nil))
  let a {Ω} : T (unknowns E) Ω expr := .op (.inr (.mk (2 : Fin 7))) .nil
  let d {Ω} : T (unknowns E) Ω head := .op (.inr (.mk (3 : Fin 7))) .nil
  let p {Ω} : T (unknowns E) Ω expr := .op (.inr (.mk (4 : Fin 7))) .nil
  let e {Ω} (x : T (unknowns E) Ω expr) (y : T (unknowns E) Ω expr) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (5 : Fin 7))) (.cons x (.cons y .nil))
  let v {Ω} (x : T (unknowns E) Ω expr) (y : T (unknowns E) Ω expr) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (6 : Fin 7))) (.cons x (.cons y .nil))
  .mk [] E ([.claim ⟨[expr],[],ask (f (.var .zero) (.var (.succ .zero)))
      (appAt noSorts a (.var .zero)) d p (e (.var .zero) (.var (.succ .zero)))
        (v (.var .zero) (.var (.succ .zero)))⟩],
    ask (field w (f (.var (.succ .zero)) (.var .zero))) a d p
      (field w (e (.var (.succ .zero)) (.var .zero)))
      (lam w (v (.var (.succ .zero)) (.var .zero))))

abbrev allSites := [first,more]

theorem read : readings (withRules logicText sourceRules) = .ok allSites := by kernel_reflexivity

end

variable [DecidableEq V] {C : GuardedPremises.Interpretation B} {D : Predicate B}

section
variable (hs : Facts Judged B Γ) (σ : Parameter [] → Ty H V)

theorem first_use (θ : Given first σ B Γ) :
    let f : T B (head :: Γ) expr := kernel! θ (0 : Fin 5)
    let a : T B Γ expr := kernel! θ (1 : Fin 5)
    let d : T B Γ head := kernel! θ (2 : Fin 5)
    let p : T B Γ expr := kernel! θ (3 : Fin 5)
    let i : T B (expr :: Γ) expr := kernel! θ (4 : Fin 5)
    Goes C D hs first σ θ ↔
      (D ⟨Γ,hs,AtMotive.ask f d p i⟩ → D ⟨Γ,hs,ask f a d p (use i a) (use i a)⟩) := by
  intro f a d p i
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ,writtenHyps hs,
        AtMotive.askAt (image σ) (writtenAtVar f) (written d) (written p) (writtenAtVar i)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq,writtenAtVar_eq])
  · let arg := appAt (image σ) (writtenAtVar i) (writtenBelow expr a)
    exact .trans (b := askAt (image σ) (writtenAtVar f) (written a) (written d) (written p) arg arg)
      (by kernel_rfl) (by simp only [arg,sorts_none (image σ),written_eq,writtenAtVar_eq,writtenBelow_eq])

theorem more_use (θ : Given more σ B Γ) :
    let w : T B Γ expr := kernel! θ (0 : Fin 7)
    let f : T B (head :: expr :: Γ) expr := kernel! θ (1 : Fin 7)
    let a : T B Γ expr := kernel! θ (2 : Fin 7)
    let d : T B Γ head := kernel! θ (3 : Fin 7)
    let p : T B Γ expr := kernel! θ (4 : Fin 7)
    let e : T B (expr :: expr :: Γ) expr := kernel! θ (5 : Fin 7)
    let v : T B (expr :: expr :: Γ) expr := kernel! θ (6 : Fin 7)
    Goes C D hs more σ θ ↔
      (D ⟨expr :: Γ,FamilyFormation.below expr hs,
         ask f (MotiveTelescope.applied a) (under d) (under p) e v⟩ →
       D ⟨Γ,hs,ask (field (shift head w) (swapFirst f)) a d p
        (field (under w) (swapFirst e)) (lam (under w) (swapFirst v))⟩) := by
  intro w f a d p e v
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨expr :: Γ,FamilyFormation.below expr hs,askAt (image σ)
        (beneathPair (.var .zero) (.var (.succ .zero)) f)
        (appAt (image σ) (writtenBelow expr a) (.var .zero)) (writtenBelow expr d) (writtenBelow expr p)
        (beneathPair (.var .zero) (.var (.succ .zero)) e) (beneathPair (.var .zero) (.var (.succ .zero)) v)⟩)
      (by kernel_rfl) (by
        simp only [sorts_none (image σ),writtenBelow_eq]
        erw [beneathPair_keep f,beneathPair_keep e,beneathPair_keep v])
  · exact .trans (b := askAt (image σ)
        (fieldAt (image σ) (writtenBelow head w) (beneathPair (.var (.succ .zero)) (.var .zero) f))
        (written a) (written d) (written p)
        (fieldAt (image σ) (writtenBelow expr w) (beneathPair (.var (.succ .zero)) (.var .zero) e))
        (lamAt (image σ) (writtenBelow expr w) (beneathPair (.var (.succ .zero)) (.var .zero) v)))
      (by kernel_rfl) (by
        simp only [sorts_none (image σ),written_eq,writtenBelow_eq]
        erw [beneathPair_swap f,beneathPair_swap e,beneathPair_swap v]
        rfl)
end


inductive Needed (D : Predicate B) : Predicate B
  | first {Ω : List (Ty H V)} {hs : Facts Judged B Ω} {f d p i} (a : T B Ω expr) :
      D ⟨Ω,hs,AtMotive.ask f d p i⟩ → Needed D ⟨Ω,hs,ask f a d p (use i a) (use i a)⟩
  | more {Ω : List (Ty H V)} {hs : Facts Judged B Ω} (w : T B Ω expr)
      {f : T B (head :: expr :: Ω) expr} (a : T B Ω expr) (d : T B Ω head) (p : T B Ω expr)
      {e v : T B (expr :: expr :: Ω) expr} :
      D ⟨expr :: Ω,FamilyFormation.below expr hs,
         ask f (MotiveTelescope.applied a) (under d) (under p) e v⟩ →
      Needed D ⟨Ω,hs,ask (field (shift head w) (swapFirst f)) a d p
        (field (under w) (swapFirst e)) (lam (under w) (swapFirst v))⟩

theorem introductions : ReadingOf (B := B) (judgment% "recursive") sites Needed where
  cover := ⟨by kernel_reflexivity,by simp⟩
  weaken := by
    intro _ _ lift _ step
    cases step with
    | first a h => exact .first a (lift _ h)
    | more w a d p h => exact .more w a d p (lift _ h)
  exactRead := by
    intro C D
    rw [Introductions.selected read (by kernel_reflexivity) C D]
    simp only [allSites,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    constructor
    · rintro ⟨start,next⟩ u step
      cases step with
      | @first Ω hs f d p i a h =>
        exact (first_use hs noSorts
          (Fin.cons (kernel! f) (four (kernel! a) (kernel! d) (kernel! p) (kernel! i)))).mp (start _ _ _ hs) h
      | @more Ω hs w f a d p e v h =>
        exact (more_use hs noSorts
          (Fin.cons (kernel! w) (Fin.cons (kernel! f)
          (Fin.cons (kernel! a) (four (kernel! d) (kernel! p) (kernel! e) (kernel! v)))))).mp
          (next _ _ _ hs) h
    · intro use
      exact ⟨fun _ σ θ hs => (first_use hs σ θ).mpr (fun h => use (.first _ h)),
        fun _ σ θ hs => (more_use hs σ θ).mpr (fun h => use (.more _ _ _ _ h))⟩

abbrev Clear (a : J B Γ) := Introductions.Clear (judgment% "recursive") a

variable {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Γ}
    (clean : ∀ a, A a → Clear a) (quiet : ∀ a ∈ hs, Clear a)

include clean quiet

theorem recovers_iff (f : T B (head :: Γ) expr) (a : T B Γ expr) (d : T B Γ head) (p : T B Γ expr)
    (e v : T B (expr :: Γ) expr) :
    From A ⟨Γ,hs,ask f a d p e v⟩ ↔ Needed (From A) ⟨Γ,hs,ask f a d p e v⟩ :=
  introductions.recover clean quiet rfl


theorem terminal_iff (f : T B (head :: Γ) expr) (a : T B Γ expr) (d : T B Γ head) (p : T B Γ expr)
    (i v : T B (expr :: Γ) expr) :
    From A ⟨Γ,hs,ask f a d p (use i a) v⟩ ↔
      From A ⟨Γ,hs,AtMotive.ask f d p i⟩ ∧ v = use i a := by
  rw [recovers_iff clean quiet]
  constructor
  · intro step
    cases step with
    | first _ atIndex => exact ⟨atIndex,rfl⟩
  · rintro ⟨atIndex,rfl⟩
    exact .first _ atIndex

section
omit clean quiet [DecidableEq V]

open ParametricSource (ParameterTerms)

theorem product_injective {a b : T B Γ expr} {s t : T B (expr :: Γ) expr}
    (eq : field a s = field b t) : a = b ∧ s = t := by
  cases eq
  exact ⟨rfl,rfl⟩

theorem lambda_injective {a b : T B Γ expr} {s t : T B (expr :: Γ) expr}
    (eq : lam a s = lam b t) : a = b ∧ s = t := by
  cases eq
  exact ⟨rfl,rfl⟩

theorem unchanged {k : Ty H V} {s t : T B (k :: expr :: Γ) expr}
    (eq : swapFirst s = swapFirst t) : s = t := by
  rw [← swap_twice s,eq,swap_twice]

end

/-- The extra domain has to occur on both sides. A product on the
value side or a lambda on the hypothesis side cannot match. -/
theorem product_iff (f : T B (head :: expr :: Γ) expr) (w a : T B Γ expr)
    (d : T B Γ head) (p : T B Γ expr) (e v : T B (expr :: expr :: Γ) expr) :
    From A ⟨Γ,hs,ask (field (shift head w) (swapFirst f)) a d p
      (field (under w) (swapFirst e)) (lam (under w) (swapFirst v))⟩ ↔
    From A ⟨expr :: Γ,FamilyFormation.below expr hs,
      ask f (MotiveTelescope.applied a) (under d) (under p) e v⟩ := by
  rw [recovers_iff clean quiet]
  refine ⟨?_,fun h => .more _ _ _ _ h⟩
  intro step
  generalize input : field (shift head w) (swapFirst f) = g at step
  generalize left : field (under w) (swapFirst e) = l at step
  generalize right : lam (under w) (swapFirst v) = r at step
  cases step with
  | first => cases left
  | more _ _ _ _ h =>
    have source := unchanged (product_injective input).2
    have product := unchanged (product_injective left).2
    have value := unchanged (lambda_injective right).2
    rw [source,product,value]
    exact h

section
omit clean quiet [DecidableEq V]

/-- Every domain has exactly the same representation on both sides.
At the bottom both prescribe the very same application. -/
inductive Paired (B : Frame (Constructor.signature Terms V)) :
    {Ω : List (Ty H V)} → T B Ω expr → T B Ω expr → Nat → Prop
  | leaf {Ω : List (Ty H V)} (i a : T B Ω expr) :
      Paired B (appAt noSorts i a) (appAt noSorts i a) 0
  | bind {Ω : List (Ty H V)} (w : T B Ω expr) {e v n} : Paired B e v n →
      Paired B (field w e) (lam w v) (n+1)

theorem Paired.supply {e v : T B Γ expr} {n} (ok : Paired B e v n)
    {Δ} (σ : Sub (ParameterTerms Terms B) Γ Δ) :
    Paired B (Mettapedia.OSLF.Binding.bind σ e) (Mettapedia.OSLF.Binding.bind σ v) n := by
  induction ok generalizing Δ with
  | leaf i a => exact .leaf (Mettapedia.OSLF.Binding.bind σ i) (Mettapedia.OSLF.Binding.bind σ a)
  | bind w _ ih =>
    exact .bind (Mettapedia.OSLF.Binding.bind σ w) (ih (liftSub σ [expr]))

theorem Paired.exchange {e v : T B (expr :: expr :: Γ) expr} {n} (ok : Paired B e v n) :
    Paired B (swapFirst e) (swapFirst v) n := by
  have pair := ok.supply (Δ := expr :: expr :: Γ) (fun u x =>
    .var (FamilyFormation.exchange (S := ParameterTerms Terms B) u x))
  rw [bind_var_eq_rename,bind_var_eq_rename] at pair
  exact pair

theorem Paired.unique {e v w : T B Γ expr} {n m} (x : Paired B e v n) (y : Paired B e w m) :
    v = w ∧ n = m := by
  induction x generalizing m with
  | leaf => cases y; exact ⟨rfl,rfl⟩
  | bind _ _ ih =>
    cases y with
    | bind _ h =>
      obtain ⟨rfl,rfl⟩ := ih h
      exact ⟨rfl,rfl⟩

def Condition (u : Query Judged B) : Prop :=
  (∀ a ∈ u.hypotheses, Clear a) →
  ∀ ⦃f a d p e v⦄, u.conclusion = ask f a d p e v → ∃ n, Paired B e v n

theorem other {u : Query Judged B} (h : Clear u.conclusion) : Condition u := by
  intro _ _ _ _ _ _ _ eq
  exact (h (congrArg (fun j => j.head.index) eq)).elim

theorem step {u : Query Judged B} (needed : Needed (fun q => D q ∧ Condition q) u) :
    Condition u := by
  intro visible f a d p e v same
  cases needed with
  | first _ _ =>
    cases same
    exact ⟨0,.leaf _ _⟩
  | @more Ω hs w g a d p e v h =>
    cases same
    have later : ∀ a ∈ FamilyFormation.below expr hs, Clear a := by
      intro _ mem
      obtain ⟨prior,here,rfl⟩ := List.mem_map.mp mem
      exact visible prior here
    obtain ⟨n,ok⟩ := h.2 later rfl
    exact ⟨n+1,.bind _ ok.exchange⟩
end

omit quiet in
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
    · exact .inr ⟨_,_,_,not_not.mp apart,introductions,fun _ h => step h⟩

theorem paired {f a d p e v} (h : From A ⟨Γ,hs,ask f a d p e v⟩) :
    ∃ n, Paired B e v n := holds clean h quiet rfl


theorem same_hypothesis {f a d p e v f' a' d' p' v'}
    (first : From A ⟨Γ,hs,ask f a d p e v⟩)
    (second : From A ⟨Γ,hs,ask f' a' d' p' e v'⟩) : v = v' := by
  obtain ⟨_,x⟩ := paired clean quiet first
  obtain ⟨_,y⟩ := paired clean quiet second
  exact (x.unique y).1

theorem cannot_call_product {f a d p e} (w : T B (expr :: Γ) expr)
    (t : T B (expr :: expr :: Γ) expr) :
    ¬ From A ⟨Γ,hs,ask f a d p e (field w t)⟩ := by
  intro step
  obtain ⟨n,ok⟩ := paired clean quiet step
  cases ok

theorem same_domain {f a d p} {w u : T B (expr :: Γ) expr}
    {t r : T B (expr :: expr :: Γ) expr}
    (ok : From A ⟨Γ,hs,ask f a d p (field w t) (lam u r)⟩) : w = u := by
  obtain ⟨n,ok⟩ := paired clean quiet ok
  cases ok
  rfl

end RecursiveOccurrences
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
