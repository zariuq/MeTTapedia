module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NumeralSteps
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeadInstantiation
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The two clauses that unpack a sequence

Reading the original judgments fixes the order of the digits, the representation of the empty sequence, the element map and the constructor used at every step.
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

namespace SequenceReading

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open GuardedPremises (Query Facts unit empty)
open Mettapedia.GSLT.LanguageDef
open CodedDerivations
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open scoped UnseenValues
open ParametricSource (objects)
open Ordinary (From)
open Introductions (Predicate)
open UnseenValues (head convert convertAt)
open Arithmetic (digits numeral)
open AppliedFamily (appAt)
open NumericReading (numeralAt)

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}

noncomputable section

abbrev sequenceTy {V : Type} : Ty H V := .con "Sequence" [] LiteralSyntax.sequence_arity

section
variable (τ : Parameter [] → Ty H V)

def nilAt : T B Ω sequenceTy :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Empty"), τ⟩,rfl⟩) .nil

def prependAt (n : T B Ω digits) (rest : T B Ω sequenceTy) : T B Ω sequenceTy :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Then"), τ⟩,rfl⟩) (.cons n (.cons rest .nil))

def listedAt (h : T B Ω head) (f e c : T B Ω expr) (s : T B Ω sequenceTy) (l : T B Ω expr) : J B Ω :=
  ⟨⟨.inl (judgment% "listed"),τ⟩,.cons h (.cons f (.cons e (.cons c (.cons s (.cons l .nil)))))⟩

def oneMore (h : T B Ω head) (f c : T B Ω expr) (n : T B Ω digits) (l : T B Ω expr) : T B Ω expr :=
  appAt τ (appAt τ c (appAt τ f (numeralAt τ h n))) l

end

def sites : List Nat := evaluated% (["ListedEmpty","ListedThen"].map names.idxOf)
abbrev Rule := ProjectionInputs.Rule sites

def base : Rule :=
  let E := scope (names := []) [("h",head),("f",expr),("e",expr),("c",expr)]
  let h : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 4))) .nil
  let f : T (unknowns E) [] expr := .op (.inr (.mk (1 : Fin 4))) .nil
  let e : T (unknowns E) [] expr := .op (.inr (.mk (2 : Fin 4))) .nil
  let c : T (unknowns E) [] expr := .op (.inr (.mk (3 : Fin 4))) .nil
  .mk [] E ([],listedAt noSorts h f e c (nilAt noSorts) e)

def step : Rule :=
  let E := scope (names := []) [("h",head),("f",expr),("e",expr),("c",expr),("n",digits),
    ("s",sequenceTy),("l",expr)]
  let h : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 7))) .nil
  let f : T (unknowns E) [] expr := .op (.inr (.mk (1 : Fin 7))) .nil
  let e : T (unknowns E) [] expr := .op (.inr (.mk (2 : Fin 7))) .nil
  let c : T (unknowns E) [] expr := .op (.inr (.mk (3 : Fin 7))) .nil
  let n : T (unknowns E) [] digits := .op (.inr (.mk (4 : Fin 7))) .nil
  let s : T (unknowns E) [] sequenceTy := .op (.inr (.mk (5 : Fin 7))) .nil
  let l : T (unknowns E) [] expr := .op (.inr (.mk (6 : Fin 7))) .nil
  .mk [] E ([premise [] (listedAt noSorts h f e c s l)],
    listedAt noSorts h f e c (prependAt noSorts n s) (oneMore noSorts h f c n l))

theorem read : readings (withRules logicText (part logicText.rules sites)) = .ok [base,step] := by
  kernel_reflexivity

theorem covers : Focus.Covers (judgment% "listed") sites [] (fun _ => false) where
  all := by kernel_reflexivity
  other := by intro i impossible; cases impossible

variable [DecidableEq V] {C : GuardedPremises.Interpretation B} {D : Predicate B}

theorem first_use (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V) (θ : Given base σ B Ω) :
    let h : T B Ω head := kernel! θ (0 : Fin 4)
    let f : T B Ω expr := kernel! θ (1 : Fin 4)
    let e : T B Ω expr := kernel! θ (2 : Fin 4)
    let c : T B Ω expr := kernel! θ (3 : Fin 4)
    Goes C D hs base σ θ ↔ D ⟨Ω,hs,listedAt noSorts h f e c (nilAt noSorts) e⟩ := by
  intro h f e c
  refine (imp_iff_right fun _ none => (List.not_mem_nil none).elim).trans (conclusion_strict σ θ hs _ ?_)
  exact .trans (b := listedAt (image σ) (written h) (written f) (written e) (written c)
    (nilAt (image σ)) (written e)) (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq])

theorem next_use (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V) (θ : Given step σ B Ω) :
    let h : T B Ω head := kernel! θ (0 : Fin 7)
    let f : T B Ω expr := kernel! θ (1 : Fin 7)
    let e : T B Ω expr := kernel! θ (2 : Fin 7)
    let c : T B Ω expr := kernel! θ (3 : Fin 7)
    let n : T B Ω digits := kernel! θ (4 : Fin 7)
    let s : T B Ω sequenceTy := kernel! θ (5 : Fin 7)
    let l : T B Ω expr := kernel! θ (6 : Fin 7)
    Goes C D hs step σ θ ↔
      (D ⟨Ω,hs,listedAt noSorts h f e c s l⟩ →
        D ⟨Ω,hs,listedAt noSorts h f e c (prependAt noSorts n s) (oneMore noSorts h f c n l)⟩) := by
  intro h f e c n s l
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω,writtenHyps hs,listedAt (image σ) (written h) (written f) (written e)
      (written c) (written s) (written l)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := listedAt (image σ) (written h) (written f) (written e) (written c)
      (prependAt (image σ) (written n) (written s))
      (oneMore (image σ) (written h) (written f) (written c) (written n) (written l)))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq])

/-- The order on the spine is part of the relation. There is no
permutation or quotienting of the list of elements. -/
inductive Builds (h : T B Ω head) (f e c : T B Ω expr) :
    T B Ω sequenceTy → T B Ω expr → Prop
  | start : Builds h f e c (nilAt noSorts) e
  | next {s l n} : Builds h f e c s l →
      Builds h f e c (prependAt noSorts n s) (oneMore noSorts h f c n l)

def clear (j : J B Ω) : Prop := j.head.index ≠ .inl (judgment% "listed")

def Recovers (q : Query Judged B) : Prop :=
  (∀ a ∈ q.hypotheses, clear a) → ∀ h f e c s l,
    q.conclusion = listedAt noSorts h f e c s l → Builds h f e c s l

omit [DecidableEq V] in
theorem irrelevant {q : Query Judged B} (away : clear q.conclusion) : Recovers q :=
  fun _ _ _ _ _ _ _ same => False.elim (away (congrArg (fun u => u.head.index) same))

theorem closed (d : (pageOf logicText).Closed B D) :
    (pageOf logicText).Closed B (fun q => D q ∧ Recovers q) := by
  obtain ⟨I⟩ := exists_interpretation B
  have within : [base,step] =
      (part (found logicText) sites).map (·.within (part logicText.rules sites)) := by
    have inside : ∀ i ∈ sites, i < logicText.rules.length := by
      have yes : sites.all (Nat.blt · logicText.rules.length) = true := by kernel_reflexivity
      exact fun i mem => Nat.blt_eq.mp (List.all_eq_true.mp yes i mem)
    exact Except.ok.inj (read.symm.trans (readings_part logic_coded.1 inside))
  have fromLogic := LocalBinding.included (D := D) read (by kernel_reflexivity) d I
  refine covers.closed I d (fun mem hs => irrelevant (hs _ mem) hs)
    (fun q apart => irrelevant apart) (by intro t h; cases h) ?_
  have use : ∀ r ∈ [base,step], r.Holds B I (fun q => D q ∧ Recovers q) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    constructor
    · intro Γ σ θ hs
      exact (first_use hs σ θ).mpr
        ⟨(first_use hs σ θ).mp (fromLogic base List.mem_cons_self _ _ _ hs),by
          intro _ h f e c s l same
          cases same
          exact .start⟩
    · intro Γ σ θ hs
      refine (next_use hs σ θ).mpr ?_
      intro earlier
      refine ⟨(next_use hs σ θ).mp
        (fromLogic step (List.mem_cons_of_mem _ List.mem_cons_self) _ _ _ hs) earlier.1,?_⟩
      intro quiet h f e c s l same
      cases same
      exact .next (earlier.2 quiet _ _ _ _ _ _ rfl)
  rw [within,List.forall_mem_map] at use
  exact use

private def seven {P : Fin 7 → Type} (a : P 0) (b : P 1) (c : P 2) (d : P 3) (e : P 4)
    (f : P 5) (g : P 6) : ∀ i, P i := fun | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | 6 => g

variable {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Ω} {h : T B Ω head}
    {f e c l : T B Ω expr} {s : T B Ω sequenceTy}

theorem derive (made : Builds h f e c s l) :
    From A ⟨Ω,hs,listedAt noSorts h f e c s l⟩ := by
  obtain ⟨I⟩ := exists_interpretation B
  have hold := LocalBinding.included (D := From A) read (by kernel_reflexivity)
    (pageOf logicText).derivesBy_closed I
  induction made with
  | start =>
    exact (first_use hs noSorts (four (kernel! h) (kernel! f) (kernel! e) (kernel! c))).mp
      (hold base List.mem_cons_self _ _ _ hs)
  | @next s l n _ ih =>
    exact (next_use hs noSorts (seven (kernel! h) (kernel! f) (kernel! e) (kernel! c)
      (kernel! n) (kernel! s) (kernel! l))).mp (hold step (List.mem_cons_of_mem _ List.mem_cons_self) _ _ _ hs) ih

theorem derived_iff (clean : ∀ a, A a → clear a) (quiet : ∀ a ∈ hs, clear a) :
    From A ⟨Ω,hs,listedAt noSorts h f e c s l⟩ ↔ Builds h f e c s l := by
  refine ⟨fun issued => ?_,derive⟩
  refine (issued _ (closed (D := From A) (pageOf logicText).derivesBy_closed) ?_).2 quiet h f e c s l rfl
  intro ps q rule all
  refine ⟨(pageOf logicText).derivesBy_holds _ _ rule (fun a mem => (all a mem).1), irrelevant ?_⟩
  rcases rule with law | line
  · cases law
    nofun
  · cases line with
    | line _ hit => exact clean _ hit

omit [DecidableEq V] in
theorem Builds.unique {u : T B Ω expr}
    (one : Builds h f e c s l) (two : Builds h f e c s u) : l = u := by
  induction one generalizing u with
  | start => cases two; rfl
  | next _ ih =>
    cases two with
    | next other => rw [ih other]


omit [DecidableEq V] in
theorem larger (h : T B Ω head) (f c : T B Ω expr) (n : T B Ω digits) (l : T B Ω expr) :
    sizeOf l < sizeOf (oneMore noSorts h f c n l) := by
  let op := appAt noSorts c (appAt noSorts f (numeralAt noSorts h n))
  let rest : Args (ParametricSource.ParameterTerms Terms B) [([],expr)] Ω := .cons l .nil
  let args : Args (ParametricSource.ParameterTerms Terms B) [([],expr),([],expr)] Ω := .cons op rest
  have strict : sizeOf l < sizeOf args := by
    have parts := Args.cons.sizeOf_spec (S := ParametricSource.ParameterTerms Terms B) (bs := []) op rest
    have last := Args.cons.sizeOf_spec (S := ParametricSource.ParameterTerms Terms B) (bs := []) l Args.nil
    unfold args rest at *
    omega
  refine Nat.lt_trans strict ?_
  erw [oneMore,appAt,Term.op.sizeOf_spec]
  exact Nat.lt_add_of_pos_left (by omega)

omit [DecidableEq V] in
theorem Builds.bound (ok : Builds h f e c s l) : sizeOf e ≤ sizeOf l := by
  induction ok with
  | start => exact Nat.le_refl _
  | next _ ih => exact ih.trans (Nat.le_of_lt (larger ..))

omit [DecidableEq V] in
theorem Builds.injective {t : T B Ω sequenceTy} {r : T B Ω expr}
    (one : Builds h f e c s l) (two : Builds h f e c t r) (same : l = r) : s = t := by
  induction one generalizing t r with
  | start =>
    cases two with
    | start => rfl
    | next other => exact ((ne_of_lt (other.bound.trans_lt (larger ..))) (congrArg sizeOf same)).elim
  | @next s l n rest ih =>
    cases two with
    | start => exact ((ne_of_lt (rest.bound.trans_lt (larger ..))) (congrArg sizeOf same.symm)).elim
    | @next t r m other =>
      have parts : n = m ∧ l = r := by cases same; exact ⟨rfl,rfl⟩
      rw [parts.1,ih other parts.2]

section
variable {G : Frame (Constructor.signature Terms Empty)} {Δ : List (Ty H Empty)}
    (tag : T G Δ head) (map stop cons : T G Δ expr)

def expand : List UInt8 → T G Δ expr
  | [] => stop
  | b :: rest => oneMore noSorts tag map cons (numeral b.toNat) (expand rest)

theorem builds (xs : List UInt8) :
    Builds tag map stop cons (LiteralSyntax.bytes xs) (expand tag map stop cons xs) := by
  induction xs with
  | nil => exact .start
  | cons b rest ih => exact .next ih

theorem order {xs ys : List UInt8} :
    expand tag map stop cons xs = expand tag map stop cons ys ↔ xs = ys := by
  refine ⟨fun eq => ?_,fun eq => congrArg (expand tag map stop cons) eq⟩
  exact LiteralSyntax.bytes_injective ((builds tag map stop cons xs).injective
    (builds tag map stop cons ys) eq)

theorem swapped {x y : UInt8} (different : x ≠ y) (xs : List UInt8) :
    expand tag map stop cons (x :: y :: xs) ≠ expand tag map stop cons (y :: x :: xs) :=
  fun eq => different (List.cons.inj ((order tag map stop cons).mp eq)).1

end

end

end SequenceReading
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
