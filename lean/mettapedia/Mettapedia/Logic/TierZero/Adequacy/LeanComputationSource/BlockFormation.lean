module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ConstructorFormation
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Formation at the binders of a mutual declaration

Only a type former puts a new family in scope. A parameter merely
has the type stated in the declaration. Nested types carry their
own expansion obligation.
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

namespace BlockFormation
open ConstructorLookup (done Row tableOfRows)
open FieldFormation (five arity arityAt among amongAt)
open ConstructorFormation (formsAt forms)
open Elimination (inside under bindsAt block paramAt formerAt whereAt)
open MutualFeatures (nested)
open UnseenValues (sortAt convert convertAt)

def sites : List Nat := evaluated%
  (["FormedWhere","FormedParameter","FormedType","FormedNested"].map names.idxOf)

theorem covers : Focus.Covers (judgment% "formed") sites [] (fun _ => false) where
  all := by kernel_reflexivity
  other := by simp

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Γ : List (Ty H V)}

noncomputable section

section
variable (τ : Parameter [] → Ty H V)
def formedAt (l : T B Γ level) (e : T B Γ elimination) (b : T B Γ block) : J B Γ :=
  ⟨⟨.inl (judgment% "formed"),τ⟩,.cons l (.cons e (.cons b .nil))⟩

def nestedAt (f t : T B Γ expr) (b : T B (expr :: Γ) block) : T B Γ block :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Nested"),τ⟩,rfl⟩)
    (show Args (ParametricSource.ParameterTerms Terms B) [([],expr),([],expr),([expr],block)] Γ from
      .cons f (.cons t (.cons b .nil)))

def unchanged : T B Γ (.arrow seqTy seqTy) :=
  .op (.inl ⟨.lambda seqTy seqTy,rfl⟩)
    (kernel! (show Args (ParametricSource.ParameterTerms Terms B) [([seqTy],seqTy)] Γ from
      .cons (.var .zero) .nil))

def expandAt (l : T B Γ level) (e : T B Γ elimination) (b : T B Γ block) : J B Γ :=
  ⟨⟨.inl (judgment% "nested"),τ⟩,.cons l (.cons e (.cons b (.cons b (.cons unchanged .nil))))⟩
end

abbrev formed (l : T B Γ level) (e : T B Γ elimination) (b : T B Γ block) :=
  formedAt noSorts l e b

/-- An already expanded nested declaration must reproduce the given
block with no extra constructors still waiting before its tail. -/
abbrev expanded (l : T B Γ level) (e : T B Γ elimination) (b : T B Γ block) :=
  expandAt noSorts l e b

abbrev sourceRules : List (Scheme H ParametricDecode.Rule) := part logicText.rules sites
abbrev Rule := Reading (withRules logicText sourceRules)

def table : Rule :=
  let E := scope (names := []) [("l",level),("E",elimination),("G",seqTy)]
  let l : T (unknowns E) [] level := .op (.inr (.mk (0 : Fin 3))) .nil
  let e : T (unknowns E) [] elimination := .op (.inr (.mk (1 : Fin 3))) .nil
  let g : T (unknowns E) [] seqTy := .op (.inr (.mk (2 : Fin 3))) .nil
  .mk [] E ([premise [] (forms l e g done)],formed l e (whereAt noSorts g))

def parameter : Rule :=
  let E := scope (names := []) [("l",level),("E",elimination),("A",expr),("u",level),("B",.arrow expr block)]
    [("B",1),("B",1),("l",0),("E",0),("A",0),("u",0),("B",0)]
  let l {Ω} : T (unknowns E) Ω level := .op (.inr (.mk (0 : Fin 5))) .nil
  let e {Ω} : T (unknowns E) Ω elimination := .op (.inr (.mk (1 : Fin 5))) .nil
  let a {Ω} : T (unknowns E) Ω expr := .op (.inr (.mk (2 : Fin 5))) .nil
  let u : T (unknowns E) [] level := .op (.inr (.mk (3 : Fin 5))) .nil
  let b : T (unknowns E) [expr] block := .op (.inr (.mk (4 : Fin 5))) (.cons (.var .zero) .nil)
  .mk [] E ([premise [] (convert a a (sortAt noSorts u)),
    .claim ⟨[expr],[bindsAt noSorts (.var .zero) a],formed l e b⟩],formed l e (paramAt noSorts a b))

def former : Rule :=
  let E := scope (names := []) [("l",level),("E",elimination),("T",expr),("u",level),("B",.arrow expr block)]
    [("B",1),("B",1),("l",0),("E",0),("T",0),("u",0),("B",0)]
  let l {Ω} : T (unknowns E) Ω level := .op (.inr (.mk (0 : Fin 5))) .nil
  let e {Ω} : T (unknowns E) Ω elimination := .op (.inr (.mk (1 : Fin 5))) .nil
  let t {Ω} : T (unknowns E) Ω expr := .op (.inr (.mk (2 : Fin 5))) .nil
  let u : T (unknowns E) [] level := .op (.inr (.mk (3 : Fin 5))) .nil
  let b : T (unknowns E) [expr] block := .op (.inr (.mk (4 : Fin 5))) (.cons (.var .zero) .nil)
  .mk [] E ([premise [] (convert t t (sortAt noSorts u)),premise [] (arity t l),
    .claim ⟨[expr],[among (.var .zero),bindsAt noSorts (.var .zero) t],formed l e b⟩],
    formed l e (formerAt noSorts t b))

def auxiliary : Rule :=
  let E := Elimination.beneath (selection := sourceRules) ["B"] <|
    scope (names := []) [("l",level),("E",elimination),("F",expr),("T",expr),("B",.arrow expr block)]
    [("B",1),("B",1),("B",1),("l",0),("E",0),("F",0),("T",0),("B",0)]
  let l : T (unknowns E) [] level := .op (.inr (.mk (0 : Fin 5))) .nil
  let e : T (unknowns E) [] elimination := .op (.inr (.mk (1 : Fin 5))) .nil
  let f : T (unknowns E) [] expr := .op (.inr (.mk (2 : Fin 5))) .nil
  let t : T (unknowns E) [] expr := .op (.inr (.mk (3 : Fin 5))) .nil
  let b : T (unknowns E) [expr] block := .op (.inr (.mk (4 : Fin 5))) (.cons (.var .zero) .nil)
  .mk [] E ([premise [] (expanded l e (nested f t b))], formed l e (nested f t b))

abbrev allSites := [table,parameter,former,auxiliary]

theorem read : readings (withRules logicText sourceRules) = .ok allSites := by kernel_reflexivity

theorem present : allSites = (part (found logicText) sites).map (·.within sourceRules) := by
  have inside : ∀ i ∈ sites, i < logicText.rules.length := by
    have result : sites.all (Nat.blt · logicText.rules.length) = true := by kernel_reflexivity
    exact fun i mem => Nat.blt_eq.mp (List.all_eq_true.mp result i mem)
  exact Except.ok.inj (read.symm.trans (readings_part logic_coded.1 inside))

end


variable [DecidableEq V] {C : GuardedPremises.Interpretation B} {D : Query Judged B → Prop}

noncomputable def withFormer (hs : Facts Judged B Γ) (t : T B Γ expr) : Facts Judged B (expr :: Γ) :=
  among (.var .zero) :: inside hs t

section
variable (hs : Facts Judged B Γ) (σ : Parameter [] → Ty H V)

theorem table_use (θ : Given table σ B Γ) :
    let l : T B Γ level := kernel! θ (0 : Fin 3)
    let e : T B Γ elimination := kernel! θ (1 : Fin 3)
    let g : T B Γ seqTy := kernel! θ (2 : Fin 3)
    Goes C D hs table σ θ ↔ (D ⟨Γ,hs,forms l e g done⟩ → D ⟨Γ,hs,formed l e (whereAt noSorts g)⟩) := by
  intro l e g
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ,writtenHyps hs,
      formsAt (image σ) (written l) (written e) (written g) (ConstructorFormation.endAt (image σ))⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ),writtenHyps_eq,written_eq,written_eq,written_eq]; rfl)
  · exact .trans (b := formedAt (image σ) (written l) (written e) (whereAt (image σ) (written g)))
      (by kernel_rfl) (by rw [sorts_none (image σ),written_eq,written_eq,written_eq])

theorem parameter_use (θ : Given parameter σ B Γ) :
    let l : T B Γ level := kernel! θ (0 : Fin 5)
    let e : T B Γ elimination := kernel! θ (1 : Fin 5)
    let a : T B Γ expr := kernel! θ (2 : Fin 5)
    let u : T B Γ level := kernel! θ (3 : Fin 5)
    let b : T B (expr :: Γ) block := kernel! θ (4 : Fin 5)
    Goes C D hs parameter σ θ ↔
      (D ⟨Γ,hs,convert a a (sortAt noSorts u)⟩ ∧ D ⟨expr :: Γ,inside hs a,formed (under l) (under e) b⟩ →
        D ⟨Γ,hs,formed l e (paramAt noSorts a b)⟩) := by
  intro l e a u b
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_)))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ,writtenHyps hs,convertAt (image σ) (written a) (written a)
      (sortAt (image σ) (written u))⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ),writtenHyps_eq,written_eq,written_eq])
  · exact .trans (b := ⟨expr :: Γ,
      bindsAt (image σ) (.var .zero) (writtenBelow expr a) :: FamilyFormation.below expr hs,
      formedAt (image σ) (writtenBelow expr l) (writtenBelow expr e) (writtenAtVar b)⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ),writtenBelow_eq,writtenBelow_eq,writtenBelow_eq,
        writtenAtVar_eq]; rfl)
  · exact .trans (b := formedAt (image σ) (written l) (written e)
      (paramAt (image σ) (written a) (writtenAtVar b)))
      (by kernel_rfl) (by rw [sorts_none (image σ),written_eq,written_eq,written_eq,writtenAtVar_eq])

theorem former_use (θ : Given former σ B Γ) :
    let l : T B Γ level := kernel! θ (0 : Fin 5)
    let e : T B Γ elimination := kernel! θ (1 : Fin 5)
    let t : T B Γ expr := kernel! θ (2 : Fin 5)
    let u : T B Γ level := kernel! θ (3 : Fin 5)
    let b : T B (expr :: Γ) block := kernel! θ (4 : Fin 5)
    Goes C D hs former σ θ ↔
      (D ⟨Γ,hs,convert t t (sortAt noSorts u)⟩ ∧ D ⟨Γ,hs,arity t l⟩ ∧
        D ⟨expr :: Γ,withFormer hs t,formed (under l) (under e) b⟩ →
        D ⟨Γ,hs,formed l e (formerAt noSorts t b)⟩) := by
  intro l e t u b
  refine imp_congr (forall_three.trans (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_))))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ,writtenHyps hs,convertAt (image σ) (written t) (written t)
      (sortAt (image σ) (written u))⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ),writtenHyps_eq,written_eq,written_eq])
  · exact .trans (b := ⟨Γ,writtenHyps hs,arityAt (image σ) (written t) (written l)⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ),writtenHyps_eq,written_eq,written_eq])
  · exact .trans (b := ⟨expr :: Γ,amongAt (image σ) (.var .zero) ::
      bindsAt (image σ) (.var .zero) (writtenBelow expr t) :: FamilyFormation.below expr hs,
      formedAt (image σ) (writtenBelow expr l) (writtenBelow expr e) (writtenAtVar b)⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ),writtenBelow_eq,writtenBelow_eq,writtenBelow_eq,
        writtenAtVar_eq]; rfl)
  · exact .trans (b := formedAt (image σ) (written l) (written e)
      (formerAt (image σ) (written t) (writtenAtVar b)))
      (by kernel_rfl) (by rw [sorts_none (image σ),written_eq,written_eq,written_eq,writtenAtVar_eq])

theorem auxiliary_use (θ : Given auxiliary σ B Γ) :
    let l : T B Γ level := kernel! θ (0 : Fin 5)
    let e : T B Γ elimination := kernel! θ (1 : Fin 5)
    let f : T B Γ expr := kernel! θ (2 : Fin 5)
    let t : T B Γ expr := kernel! θ (3 : Fin 5)
    let b : T B (expr :: Γ) block := kernel! θ (4 : Fin 5)
    Goes C D hs auxiliary σ θ ↔
      (D ⟨Γ,hs,expanded l e (nested f t b)⟩ → D ⟨Γ,hs,formed l e (nested f t b)⟩) := by
  intro l e f t b
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ,writtenHyps hs,expandAt (image σ) (written l) (written e)
      (nestedAt (image σ) (written f) (written t) (writtenAtVar b))⟩) (by kernel_rfl)
      (by rw [sorts_none (image σ),writtenHyps_eq,written_eq,written_eq,written_eq,written_eq,writtenAtVar_eq]; rfl)
  · exact .trans (b := formedAt (image σ) (written l) (written e)
      (nestedAt (image σ) (written f) (written t) (writtenAtVar b))) (by kernel_rfl)
      (by rw [sorts_none (image σ),written_eq,written_eq,written_eq,written_eq,writtenAtVar_eq]; rfl)

end

inductive Requires (D : Query Judged B → Prop) (hs : Facts Judged B Γ) (l : T B Γ level)
    (e : T B Γ elimination) : T B Γ block → Prop
  | table {g} : D ⟨Γ,hs,forms l e g done⟩ → Requires D hs l e (whereAt noSorts g)
  | parameter {a u b} :
      D ⟨Γ,hs,convert a a (sortAt noSorts u)⟩ →
      D ⟨expr :: Γ,inside hs a,formed (under l) (under e) b⟩ → Requires D hs l e (paramAt noSorts a b)
  | former {t u b} :
      D ⟨Γ,hs,convert t t (sortAt noSorts u)⟩ → D ⟨Γ,hs,arity t l⟩ →
      D ⟨expr :: Γ,withFormer hs t,formed (under l) (under e) b⟩ → Requires D hs l e (formerAt noSorts t b)
  | auxiliary {f t b} : D ⟨Γ,hs,expanded l e (nested f t b)⟩ → Requires D hs l e (nested f t b)

def Introduces (D : Query Judged B → Prop) : Prop :=
  ∀ {Ω} {hs : Facts Judged B Ω} {l e b}, Requires D hs l e b → D ⟨Ω,hs,formed l e b⟩

variable (C) in
theorem intro_iff :
    (∀ r ∈ part (found logicText) sites, r.Holds B C D) ↔ Introduces D := by
  have within : (∀ r ∈ part (found logicText) sites, r.Holds B C D) ↔
      (∀ r ∈ allSites, r.Holds B C D) := by
    rw [present,List.forall_mem_map]
    rfl
  rw [within]
  simp only [allSites,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  constructor
  · rintro ⟨s,p,f,a⟩ Ω hs l e tree step
    cases step with
    | @table g rest =>
      exact (table_use hs noSorts (three (kernel! l) (kernel! e) (kernel! g))).mp (s _ _ _ hs) rest
    | @parameter t u b typed rest =>
      exact (parameter_use hs noSorts (five (kernel! l) (kernel! e) (kernel! t) (kernel! u) (kernel! b))).mp
        (p _ _ _ hs) ⟨typed,rest⟩
    | @former t u b typed form rest =>
      exact (former_use hs noSorts (five (kernel! l) (kernel! e) (kernel! t) (kernel! u) (kernel! b))).mp
        (f _ _ _ hs) ⟨typed,form,rest⟩
    | @auxiliary x t b rest =>
      exact (auxiliary_use hs noSorts (five (kernel! l) (kernel! e) (kernel! x) (kernel! t) (kernel! b))).mp
        (a _ _ _ hs) rest
  · intro step
    exact ⟨fun _ σ θ hs => (table_use hs σ θ).mpr (fun h => step (.table h)),
      fun _ σ θ hs => (parameter_use hs σ θ).mpr (fun h => step (.parameter h.1 h.2)),
      fun _ σ θ hs => (former_use hs σ θ).mpr (fun h => step (.former h.1 h.2.1 h.2.2)),
      fun _ σ θ hs => (auxiliary_use hs σ θ).mpr (fun h => step (.auxiliary h))⟩

theorem introduces (d : (pageOf logicText).Closed B D) : Introduces D := by
  obtain ⟨C⟩ := exists_interpretation B
  have known := ((closed_iff_readings (readings_found logic_coded.1) B C D).mp ((closedOf_split _ C
    (ofClaims_of_fits fits_logic) D).mp (((pageOf logicText).closed_logic B C D).mpr d))).2
  intro Ω hs l e b step
  exact (intro_iff C).mp (fun u mem => known u (mem_of_part mem)) step

omit [DecidableEq V] in
theorem Requires.map {hs : Facts Judged B Γ} {l e b}
    {E : Query Judged B → Prop} (weaken : ∀ q, D q → E q)
    (h : Requires D hs l e b) : Requires E hs l e b := by
  cases h with
  | table done => exact .table (weaken _ done)
  | parameter typed rest => exact .parameter (weaken _ typed) (weaken _ rest)
  | former typed form rest => exact .former (weaken _ typed) (weaken _ form) (weaken _ rest)
  | auxiliary ok => exact .auxiliary (weaken _ ok)

def Clear (j : J B Γ) : Prop := j.head.index ≠ .inl (judgment% "formed")

def Recovers (D : Query Judged B → Prop) (q : Query Judged B) : Prop :=
  (∀ a ∈ q.hypotheses, Clear a) →
    ∀ l e b, q.conclusion = formed l e b → Requires D q.hypotheses l e b

omit [DecidableEq V] in
theorem other {q : Query Judged B} (h : Clear q.conclusion) : Recovers D q :=
  fun _ _ _ _ same => False.elim (h (congrArg (fun u => u.head.index) same))

theorem closed (d : (pageOf logicText).Closed B D) :
    (pageOf logicText).Closed B (fun q => D q ∧ Recovers D q) := by
  obtain ⟨C⟩ := exists_interpretation B
  refine covers.closed C d (fun mem hs => other (hs _ mem) hs)
    (fun q apart => other apart) (by simp) ((intro_iff C).mpr ?_)
  intro Ω hs l e b need
  have facts := need.map (E := D) fun _ p => p.1
  refine ⟨introduces d facts, fun _ _ _ _ same => ?_⟩
  cases same
  exact facts

variable {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Γ}

theorem recovers_iff (clean : ∀ a, A a → Clear a) (localFacts : ∀ a ∈ hs, Clear a)
    (l : T B Γ level) (e : T B Γ elimination) (b : T B Γ block) :
    From A ⟨Γ,hs,formed l e b⟩ ↔ Requires (From A) hs l e b := by
  refine ⟨fun h => ?_, introduces (pageOf logicText).derivesBy_closed⟩
  refine (h _ (closed (D := From A) (pageOf logicText).derivesBy_closed) ?_).2 localFacts l e b rfl
  intro ps q rule all
  refine ⟨(pageOf logicText).derivesBy_holds _ _ rule (fun a mem => (all a mem).1), other ?_⟩
  rcases rule with law | line
  · cases law
    nofun
  · cases line with
    | line _ hit => exact clean _ hit


/-- Local variables and library lines may supply facts about types,
levels and earlier declarations. They cannot postulate the formation
of this block or the consumption of its constructor tail. -/
structure Separate (j : J B Γ) : Prop where
  blocks : Clear j
  rows : ConstructorFormation.Clear j

section
omit [DecidableEq V]

theorem enter (ok : ∀ j ∈ hs, Separate j) (a : T B Γ expr) : ∀ j ∈ inside hs a, Separate j := by
  intro j mem
  rcases List.mem_cons.mp mem with rfl | rest
  · exact ⟨by nofun,by nofun⟩
  obtain ⟨prior,live,rfl⟩ := List.mem_map.mp rest
  exact ⟨(ok prior live).blocks,(ok prior live).rows⟩

theorem list_family (ok : ∀ j ∈ hs, Separate j) (t : T B Γ expr) :
    ∀ j ∈ withFormer hs t, Separate j := by
  intro j mem
  rcases List.mem_cons.mp mem with rfl | rest
  · exact ⟨by nofun,by nofun⟩
  exact enter ok t _ rest

theorem family_names (ok : ∀ j ∈ hs, ConstructorFields.Local j) (t : T B Γ expr) :
    ∀ j ∈ withFormer hs t, ConstructorFields.Local j := by
  intro j mem
  rcases List.mem_cons.mp mem with rfl | rest
  · exact ⟨by nofun,.inr ⟨.zero,rfl⟩⟩
  exact ConstructorFields.under_field ok t _ rest

theorem listed (visible : ∀ j ∈ hs, ConstructorFields.Local j) (x : Var Γ expr) (a : T B Γ expr) :
    among (.var (.succ x)) ∈ withFormer hs a ↔ among (.var x) ∈ hs := by
  rw [withFormer,List.mem_cons,ConstructorFields.earlier_family visible]
  exact or_iff_right (by intro eq; cases eq)

theorem fresh (t : T B Γ expr) : among (.var .zero) ∈ withFormer hs t := List.mem_cons_self

end

section
variable (lines : ∀ j, A j → Separate j) (safe : ∀ j ∈ hs, Separate j)
  (l : T B Γ level) (e : T B Γ elimination)
include lines safe

theorem table_iff (rows : List (Row B Γ)) :
    From A ⟨Γ,hs,formed l e (whereAt noSorts (tableOfRows rows))⟩ ↔
      (∀ r ∈ rows, ConstructorFormation.RowReady (From A) hs l e r) ∧ From A ⟨Γ,hs,sameLevel l l⟩ := by
  rw [recovers_iff (fun j h => (lines j h).blocks) (fun j h => (safe j h).blocks)]
  have ready := ConstructorFormation.table_iff (fun j h => (lines j h).rows)
    (fun j h => (safe j h).rows) l e rows done
  constructor
  · intro step
    cases step with
    | table h => exact ⟨(ready.mp h).1,(ready.mp h).2.2⟩
  · exact fun h => .table (ready.mpr ⟨h.1,rfl,h.2⟩)

theorem repeated_tail (rows : List (Row B Γ)) (g : T B Γ seqTy) :
    ¬ From A ⟨Γ,hs,formed l e (whereAt noSorts (rows.foldr Row.write (ConstructorFormation.repeats g)))⟩ := by
  rw [recovers_iff (fun j h => (lines j h).blocks) (fun j h => (safe j h).blocks)]
  intro step
  cases step with
  | table h =>
    exact ConstructorFormation.cannot_hide (fun j mem => (lines j mem).rows)
      (fun j mem => (safe j mem).rows) l e rows g h

theorem parameter_iff (a : T B Γ expr) (b : T B (expr :: Γ) block) :
    From A ⟨Γ,hs,formed l e (paramAt noSorts a b)⟩ ↔
      (∃ u, From A ⟨Γ,hs,convert a a (sortAt noSorts u)⟩) ∧
        From A ⟨expr :: Γ,inside hs a,formed (under l) (under e) b⟩ := by
  rw [recovers_iff (fun j h => (lines j h).blocks) (fun j h => (safe j h).blocks)]
  constructor
  · intro step
    cases step with
    | parameter typed rest => exact ⟨⟨_,typed⟩,rest⟩
  · rintro ⟨⟨_,typed⟩,rest⟩
    exact .parameter typed rest

theorem former_iff (t : T B Γ expr) (b : T B (expr :: Γ) block) :
    From A ⟨Γ,hs,formed l e (formerAt noSorts t b)⟩ ↔
      (∃ u, From A ⟨Γ,hs,convert t t (sortAt noSorts u)⟩) ∧ From A ⟨Γ,hs,arity t l⟩ ∧
        From A ⟨expr :: Γ,withFormer hs t,formed (under l) (under e) b⟩ := by
  rw [recovers_iff (fun j h => (lines j h).blocks) (fun j h => (safe j h).blocks)]
  constructor
  · intro step
    cases step with
    | former typed form rest => exact ⟨⟨_,typed⟩,form,rest⟩
  · rintro ⟨⟨_,typed⟩,form,rest⟩
    exact .former typed form rest

theorem auxiliary_iff (f t : T B Γ expr) (b : T B (expr :: Γ) block) :
    From A ⟨Γ,hs,formed l e (nested f t b)⟩ ↔ From A ⟨Γ,hs,expanded l e (nested f t b)⟩ := by
  rw [recovers_iff (fun j h => (lines j h).blocks) (fun j h => (safe j h).blocks)]
  constructor
  · intro step
    cases step with
    | auxiliary ok => exact ok
  · exact fun h => .auxiliary h

end

end BlockFormation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
