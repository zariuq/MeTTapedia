module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.EliminationTags
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ConstructorLookup
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Eliminating an inductive family

A level may by itself authorize an elimination. At a level which can
be zero, elimination into data depends on the shape of the whole
block. The earlier editions ask whether a constructor's result
determines its arguments. The explicit edition can grant eta instead.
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

namespace Elimination

def sites : List Nat := evaluated%
  (["EliminatesSmall", "EarlierSmall", "EliminatesUnbounded", "EarlierProposition",
    "EliminatesType", "EarlierData", "EliminatesEmpty", "EarlierEmpty", "EliminatesUnder",
    "EliminatesStructure", "EliminatesConstant", "EliminatesUnit", "EarlierSingle",
    "EarlierStructure"].map names.idxOf)

theorem covers : Focus.Covers (judgment% "eliminates") sites [] (fun _ => false) where
  all := by kernel_reflexivity
  other := by simp

theorem block_arity : H "Block" = some 0 := by decide +kernel
abbrev block {V : Type} : Ty H V := .con "Block" [] block_arity

noncomputable section Syntax

variable {V : Type} {F : Frame (Constructor.signature Terms V)} {Γ : List (Ty H V)}
  (τ : Parameter [] → Ty H V)

def askAt (l : T F Γ level) (b : T F Γ block) (e : T F Γ elimination) : J F Γ :=
  ⟨⟨.inl (judgment% "eliminates"), τ⟩, .cons l (.cons b (.cons e .nil))⟩

def bindsAt (x a : T F Γ expr) : J F Γ :=
  ⟨⟨.inl (judgment% "lookup"), τ⟩, .cons x (.cons a .nil)⟩

def fixesAt (x c : T F Γ expr) : J F Γ :=
  ⟨⟨.inl (judgment% "determined"), τ⟩, .cons x (.cons c .nil)⟩

def family (c : T F (expr :: Γ) expr) : T F Γ (.arrow expr expr) :=
    .op (.inl ⟨.lambda expr expr, rfl⟩)
      (kernel! (show Args (ParametricSource.ParameterTerms Terms F) [([expr], expr)] Γ from .cons c .nil))

def appliedAt (c : T F (expr :: Γ) expr) : J F Γ :=
  ⟨⟨.inl (judgment% "applied"), τ⟩, .cons (family c) .nil⟩

def paramAt (a : T F Γ expr) (b : T F (expr :: Γ) block) : T F Γ block :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Parameter"), τ⟩, rfl⟩)
    (show Args (ParametricSource.ParameterTerms Terms F) [([],expr),([expr],block)] Γ from
      .cons a (.cons b .nil))

def formerAt (t : T F Γ expr) (b : T F (expr :: Γ) block) : T F Γ block :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Former"), τ⟩, rfl⟩)
    (show Args (ParametricSource.ParameterTerms Terms F) [([],expr),([expr],block)] Γ from
      .cons t (.cons b .nil))

def whereAt (g : T F Γ seqTy) : T F Γ block :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Where"), τ⟩, rfl⟩) (.cons g .nil)

def endAt : T F Γ seqTy :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Complete"), τ⟩, rfl⟩)
    (.cons (.op (.inl ⟨.declared ⟨.inl (operation% "Done"), τ⟩, rfl⟩) .nil) .nil)

def singleAt (c : T F Γ expr) : T F Γ seqTy :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Constructor"), τ⟩, rfl⟩) (.cons c (.cons (endAt τ) .nil))

def markedAt (w : T F Γ eta) (g : T F Γ seqTy) : T F Γ seqTy :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Structure"), τ⟩, rfl⟩) (.cons w (.cons g .nil))

def expandAt : T F Γ eta := .op (.inl ⟨.declared ⟨.inl (operation% "WithEta"), τ⟩, rfl⟩) .nil

def kAt (e : T F Γ elimination) : T F Γ elimination :=
  .op (.inl ⟨.declared ⟨.inl (operation% "WithK"), τ⟩, rfl⟩) (.cons e .nil)

def oneAt : T F Γ level :=
  .op (.inl ⟨.declared ⟨.inl (operation% "lean:succ"), τ⟩, rfl⟩) (.cons (zeroAt τ) .nil)

def closedAt (t : T F Γ expr) (g : T F (expr :: Γ) seqTy) : T F Γ block :=
  formerAt τ t (whereAt τ g)

abbrev ask (l : T F Γ level) (b : T F Γ block) (e : T F Γ elimination) : J F Γ :=
  askAt noSorts l b e
abbrev closedBlock (t : T F Γ expr) (g : T F (expr :: Γ) seqTy) := closedAt noSorts t g

def edition (earlier : Bool) (e : T F Γ elimination) : T F Γ elimination :=
  if earlier then inferred e else e

end Syntax

noncomputable section Readings

abbrev sourceRules : List (Scheme H ParametricDecode.Rule) := part logicText.rules sites
abbrev Rule := Reading (withRules logicText sourceRules)

/-- Keep the scope of the written occurrence beneath the former.
Explicit arguments still determine the arity of each unknown. -/
def beneath {selection : List (Scheme H ParametricDecode.Rule)} (inner : List String)
    (env : ParametricSource.Environment (withRules logicText selection) (Parameter [])) :
    ParametricSource.Environment (withRules logicText selection) (Parameter []) :=
  { env with captures := env.context.map fun (entry : String × Ty H (Parameter [])) =>
      if inner.contains entry.1 then (entry.1, ⟨[expr],[expr],List.suffix_rfl⟩)
      else (entry.1, ⟨[],[],List.suffix_rfl⟩) }


def smallRule (old : Bool) : Rule :=
  let E := scope (names := []) [("l", level), ("B", block)]
  let l : T (unknowns E) [] level := .op (.inr (.mk (0 : Fin 2))) .nil
  let b : T (unknowns E) [] block := .op (.inr (.mk (1 : Fin 2))) .nil
  .mk [] E ([], ask l b (edition old small))

def propRule (old : Bool) : Rule :=
  let E := scope (names := []) [("l", level), ("B", block)]
  let l : T (unknowns E) [] level := .op (.inr (.mk (0 : Fin 2))) .nil
  let b : T (unknowns E) [] block := .op (.inr (.mk (1 : Fin 2))) .nil
  .mk [] E ([premise [] (sameLevel l LevelAgreement.zero)], ask l b (edition old unbounded))

def dataRule (old : Bool) : Rule :=
  let E := scope (names := []) [("l", level), ("B", block)]
  let l : T (unknowns E) [] level := .op (.inr (.mk (0 : Fin 2))) .nil
  let b : T (unknowns E) [] block := .op (.inr (.mk (1 : Fin 2))) .nil
  .mk [] E ([premise [] (sameLevel (FieldLevels.sup (oneAt noSorts) l) l)], ask l b (edition old large))

def emptyRule (old : Bool) : Rule :=
  let E := scope (names := []) [("l", level), ("T", expr)]
  let l : T (unknowns E) [] level := .op (.inr (.mk (0 : Fin 2))) .nil
  let t : T (unknowns E) [] expr := .op (.inr (.mk (1 : Fin 2))) .nil
  .mk [] E ([], ask l (closedBlock t (endAt noSorts)) (edition old large))

def underRule : Rule :=
  let E := scope (names := []) [("l",level),("A",expr),("B",.arrow expr block),("E",elimination)]
    [("B",1),("B",1),("l",0),("A",0),("B",0),("E",0)]
  let l {Γ} : T (unknowns E) Γ level := .op (.inr (.mk (0 : Fin 4))) .nil
  let a {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (1 : Fin 4))) .nil
  let b : T (unknowns E) [expr] block := .op (.inr (.mk (2 : Fin 4))) (.cons (.var .zero) .nil)
  let e {Γ} : T (unknowns E) Γ elimination := .op (.inr (.mk (3 : Fin 4))) .nil
  .mk [] E ([.claim ⟨[expr], [bindsAt noSorts (.var .zero) a], ask l b e⟩],
    ask l (paramAt noSorts a b) e)

def etaRule : Rule :=
  let E := beneath (selection := sourceRules) ["C"] <| scope (names := []) [("l",level),("T",expr),("C",.arrow expr expr)]
    [("C",1),("l",0),("T",0),("C",0)]
  let l : T (unknowns E) [] level := .op (.inr (.mk (0 : Fin 3))) .nil
  let t : T (unknowns E) [] expr := .op (.inr (.mk (1 : Fin 3))) .nil
  let c : T (unknowns E) [expr] expr := .op (.inr (.mk (2 : Fin 3))) (.cons (.var .zero) .nil)
  .mk [] E ([], ask l (closedBlock t (markedAt noSorts (expandAt noSorts) (singleAt noSorts c))) large)

def kRule : Rule :=
  let E := beneath (selection := sourceRules) ["C"] <| scope (names := []) [("l",level),("T",expr),("C",.arrow expr expr),("E",elimination)]
    [("C",1),("C",1),("l",0),("T",0),("C",0),("E",0)]
  let l : T (unknowns E) [] level := .op (.inr (.mk (0 : Fin 4))) .nil
  let t : T (unknowns E) [] expr := .op (.inr (.mk (1 : Fin 4))) .nil
  let c : T (unknowns E) [expr] expr := .op (.inr (.mk (2 : Fin 4))) (.cons (.var .zero) .nil)
  let e : T (unknowns E) [] elimination := .op (.inr (.mk (3 : Fin 4))) .nil
  .mk [] E ([premise [] (sameLevel l LevelAgreement.zero),premise [] (appliedAt noSorts c)],
    ask l (closedBlock t (singleAt noSorts c)) (withK e))

def unitRule : Rule :=
  let E := beneath (selection := sourceRules) ["w","G"] <| scope (names := []) [("l",level),("T",expr),("w",eta),("G",.arrow expr seqTy),("E",elimination)]
    [("G",1),("G",1),("l",0),("T",0),("w",0),("G",0),("E",0)]
  let l : T (unknowns E) [] level := .op (.inr (.mk (0 : Fin 5))) .nil
  let t : T (unknowns E) [] expr := .op (.inr (.mk (1 : Fin 5))) .nil
  let w : T (unknowns E) [expr] eta := .op (.inr (.mk (2 : Fin 5))) .nil
  let g : T (unknowns E) [expr] seqTy := .op (.inr (.mk (3 : Fin 5))) (.cons (.var .zero) .nil)
  let e : T (unknowns E) [] elimination := .op (.inr (.mk (4 : Fin 5))) .nil
  .mk [] E ([premise [] (ask l (closedBlock t g) (withK e))],
    ask l (closedBlock t (markedAt noSorts w g)) (withK e))

def singleRule : Rule :=
  let E := scope (names := []) [("l",level),("T",expr),("C",.arrow expr expr)]
    [("C",1),("C",1),("l",0),("T",0),("C",0)]
  let l : T (unknowns E) [] level := .op (.inr (.mk (0 : Fin 3))) .nil
  let t {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (1 : Fin 3))) .nil
  let c : T (unknowns E) [expr] expr := .op (.inr (.mk (2 : Fin 3))) (.cons (.var .zero) .nil)
  .mk [] E ([.claim ⟨[expr], [bindsAt noSorts (.var .zero) t], fixesAt noSorts (.var .zero) c⟩],
    ask l (closedBlock t (singleAt noSorts c)) (inferred large))

def structureRule : Rule :=
  let E := beneath (selection := sourceRules) ["w"] <| scope (names := []) [("l",level),("T",expr),("w",eta),("C",.arrow expr expr)]
    [("C",1),("C",1),("l",0),("T",0),("w",0),("C",0)]
  let l : T (unknowns E) [] level := .op (.inr (.mk (0 : Fin 4))) .nil
  let t {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (1 : Fin 4))) .nil
  let w : T (unknowns E) [expr] eta := .op (.inr (.mk (2 : Fin 4))) .nil
  let c : T (unknowns E) [expr] expr := .op (.inr (.mk (3 : Fin 4))) (.cons (.var .zero) .nil)
  .mk [] E ([.claim ⟨[expr], [bindsAt noSorts (.var .zero) t], fixesAt noSorts (.var .zero) c⟩],
    ask l (closedBlock t (markedAt noSorts w (singleAt noSorts c))) (inferred large))

abbrev allRules := [smallRule false,smallRule true,propRule false,propRule true,dataRule false,
  dataRule true,emptyRule false,emptyRule true,underRule,etaRule,kRule,unitRule,singleRule,structureRule]

theorem read : readings (withRules logicText sourceRules) = .ok allRules := by kernel_reflexivity

theorem present : allRules = (part (found logicText) sites).map (·.within sourceRules) := by
  have inside : ∀ i ∈ sites, i < logicText.rules.length := by
    have result : sites.all (Nat.blt · logicText.rules.length) = true := by kernel_reflexivity
    exact fun i mem => Nat.blt_eq.mp (List.all_eq_true.mp result i mem)
  exact Except.ok.inj (read.symm.trans (readings_part logic_coded.1 inside))

variable {V : Type} [DecidableEq V] {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}
  {C : GuardedPremises.Interpretation B} {D : Query Judged B → Prop}

section
variable (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V) (old : Bool)

def editionAt (τ : Parameter [] → Ty H V) (old : Bool) (e : T B Ω elimination) : T B Ω elimination :=
  if old then FieldLevels.earlierAt τ e else e

def largeAt (τ : Parameter [] → Ty H V) : T B Ω elimination :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Large"), τ⟩, rfl⟩) .nil

def smallAt (τ : Parameter [] → Ty H V) : T B Ω elimination :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Small"), τ⟩, rfl⟩) .nil

theorem small_use (θ : Given (smallRule old) σ B Ω) :
    let l : T B Ω level := kernel! θ (0 : Fin 2)
    let b : T B Ω block := kernel! θ (1 : Fin 2)
    Goes C D hs (smallRule old) σ θ ↔ D ⟨Ω,hs,ask l b (edition old small)⟩ := by
  intro l b
  refine (imp_iff_right fun _ none => (List.not_mem_nil none).elim).trans (conclusion_strict σ θ hs _ ?_)
  exact .trans (b := askAt (image σ) (written l) (written b)
    (editionAt (image σ) old (smallAt (image σ)))) (by cases old <;> kernel_rfl)
    (by rw [sorts_none (image σ),written_eq,written_eq]; cases old <;> kernel_rfl)

theorem prop_use (θ : Given (propRule old) σ B Ω) :
    let l : T B Ω level := kernel! θ (0 : Fin 2)
    let b : T B Ω block := kernel! θ (1 : Fin 2)
    Goes C D hs (propRule old) σ θ ↔
      (D ⟨Ω,hs,sameLevel l LevelAgreement.zero⟩ → D ⟨Ω,hs,ask l b (edition old unbounded)⟩) := by
  intro l b
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω,writtenHyps hs,sameLevelAt (image σ) (written l) (zeroAt (image σ))⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ),writtenHyps_eq,written_eq]; kernel_rfl)
  · exact .trans (b := askAt (image σ) (written l) (written b)
      (editionAt (image σ) old (FieldLevels.anyAt (image σ)))) (by cases old <;> kernel_rfl)
      (by rw [sorts_none (image σ),written_eq,written_eq]; cases old <;> kernel_rfl)

theorem data_use (θ : Given (dataRule old) σ B Ω) :
    let l : T B Ω level := kernel! θ (0 : Fin 2)
    let b : T B Ω block := kernel! θ (1 : Fin 2)
    Goes C D hs (dataRule old) σ θ ↔
      (D ⟨Ω,hs,sameLevel (FieldLevels.sup (oneAt noSorts) l) l⟩ →
       D ⟨Ω,hs,ask l b (edition old large)⟩) := by
  intro l b
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω,writtenHyps hs,sameLevelAt (image σ)
      (FieldLevels.supAt (image σ) (oneAt (image σ)) (written l)) (written l)⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := askAt (image σ) (written l) (written b)
      (editionAt (image σ) old (largeAt (image σ)))) (by cases old <;> kernel_rfl)
      (by rw [sorts_none (image σ),written_eq,written_eq]; cases old <;> kernel_rfl)

theorem empty_use (θ : Given (emptyRule old) σ B Ω) :
    let l : T B Ω level := kernel! θ (0 : Fin 2)
    let t : T B Ω expr := kernel! θ (1 : Fin 2)
    Goes C D hs (emptyRule old) σ θ ↔
      D ⟨Ω,hs,ask l (closedBlock t (endAt noSorts)) (edition old large)⟩ := by
  intro l t
  refine (imp_iff_right fun _ none => (List.not_mem_nil none).elim).trans (conclusion_strict σ θ hs _ ?_)
  exact .trans (b := askAt (image σ) (written l) (closedAt (image σ) (written t) (endAt (image σ)))
    (editionAt (image σ) old (largeAt (image σ)))) (by cases old <;> kernel_rfl)
    (by rw [sorts_none (image σ),written_eq,written_eq]; cases old <;> kernel_rfl)

end

def inside (hs : Facts Judged B Ω) (a : T B Ω expr) : Facts Judged B (expr :: Ω) :=
  bindsAt noSorts (.var .zero) (under a) :: FamilyFormation.below expr hs

section

variable (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V)

theorem under_use (θ : Given underRule σ B Ω) :
    let l : T B Ω level := kernel! θ (0 : Fin 4)
    let a : T B Ω expr := kernel! θ (1 : Fin 4)
    let b : T B (expr :: Ω) block := kernel! θ (2 : Fin 4)
    let e : T B Ω elimination := kernel! θ (3 : Fin 4)
    Goes C D hs underRule σ θ ↔
      (D ⟨expr :: Ω,inside hs a, ask (under l) b (under e)⟩ →
       D ⟨Ω,hs,ask l (paramAt noSorts a b) e⟩) := by
  intro l a b e
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨expr :: Ω,
      bindsAt (image σ) (.var .zero) (writtenBelow expr a) :: FamilyFormation.below expr hs,
      askAt (image σ) (writtenBelow expr l) (writtenAtVar b) (writtenBelow expr e)⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ), writtenBelow_eq, writtenBelow_eq,
        writtenAtVar_eq, writtenBelow_eq]; rfl)
  · exact .trans (b := askAt (image σ) (written l) (paramAt (image σ) (written a) (writtenAtVar b))
      (written e)) (by kernel_rfl)
      (by rw [sorts_none (image σ), written_eq, written_eq, writtenAtVar_eq, written_eq])

theorem eta_use (θ : Given etaRule σ B Ω) :
    let l : T B Ω level := kernel! θ (0 : Fin 3)
    let t : T B Ω expr := kernel! θ (1 : Fin 3)
    let c : T B (expr :: Ω) expr := kernel! θ (2 : Fin 3)
    Goes C D hs etaRule σ θ ↔
      D ⟨Ω,hs,ask l (closedBlock t (markedAt noSorts (expandAt noSorts) (singleAt noSorts c))) large⟩ := by
  intro l t c
  refine (imp_iff_right fun _ none => (List.not_mem_nil none).elim).trans (conclusion_strict σ θ hs _ ?_)
  exact .trans (b := askAt (image σ) (written l) (closedAt (image σ) (written t)
    (markedAt (image σ) (expandAt (image σ)) (singleAt (image σ) (writtenAtVar c)))) (largeAt (image σ)))
    (by kernel_rfl) (by rw [sorts_none (image σ),written_eq,written_eq,writtenAtVar_eq]; kernel_rfl)

theorem k_use (θ : Given kRule σ B Ω) :
    let l : T B Ω level := kernel! θ (0 : Fin 4)
    let t : T B Ω expr := kernel! θ (1 : Fin 4)
    let c : T B (expr :: Ω) expr := kernel! θ (2 : Fin 4)
    let e : T B Ω elimination := kernel! θ (3 : Fin 4)
    Goes C D hs kRule σ θ ↔
      (D ⟨Ω,hs,sameLevel l LevelAgreement.zero⟩ ∧ D ⟨Ω,hs,appliedAt noSorts c⟩ →
       D ⟨Ω,hs,ask l (closedBlock t (singleAt noSorts c)) (withK e)⟩) := by
  intro l t c e
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_)))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω,writtenHyps hs,sameLevelAt (image σ) (written l) (zeroAt (image σ))⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ),writtenHyps_eq,written_eq]; kernel_rfl)
  · exact .trans (b := ⟨Ω,writtenHyps hs,appliedAt (image σ) (writtenAtVar c)⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ),writtenHyps_eq,writtenAtVar_eq])
  · exact .trans (b := askAt (image σ) (written l)
      (closedAt (image σ) (written t) (singleAt (image σ) (writtenAtVar c))) (kAt (image σ) (written e)))
      (by kernel_rfl) (by rw [sorts_none (image σ),written_eq,written_eq,writtenAtVar_eq,written_eq]; kernel_rfl)

theorem unit_use (θ : Given unitRule σ B Ω) :
    let l : T B Ω level := kernel! θ (0 : Fin 5)
    let t : T B Ω expr := kernel! θ (1 : Fin 5)
    let w : T B Ω eta := kernel! θ (2 : Fin 5)
    let g : T B (expr :: Ω) seqTy := kernel! θ (3 : Fin 5)
    let e : T B Ω elimination := kernel! θ (4 : Fin 5)
    Goes C D hs unitRule σ θ ↔
      (D ⟨Ω,hs,ask l (closedBlock t g) (withK e)⟩ →
       D ⟨Ω,hs,ask l (closedBlock t (markedAt noSorts (under w) g)) (withK e)⟩) := by
  intro l t w g e
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω,writtenHyps hs,askAt (image σ) (written l)
      (closedAt (image σ) (written t) (writtenAtVar g)) (kAt (image σ) (written e))⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ),writtenHyps_eq,written_eq,written_eq,
        writtenAtVar_eq,written_eq]; kernel_rfl)
  · exact .trans (b := askAt (image σ) (written l) (closedAt (image σ) (written t)
      (markedAt (image σ) (writtenBelow expr w) (writtenAtVar g))) (kAt (image σ) (written e)))
      (by kernel_rfl) (by rw [sorts_none (image σ),written_eq,written_eq,writtenBelow_eq,
        writtenAtVar_eq,written_eq]; kernel_rfl)

theorem single_use (θ : Given singleRule σ B Ω) :
    let l : T B Ω level := kernel! θ (0 : Fin 3)
    let t : T B Ω expr := kernel! θ (1 : Fin 3)
    let c : T B (expr :: Ω) expr := kernel! θ (2 : Fin 3)
    Goes C D hs singleRule σ θ ↔
      (D ⟨expr :: Ω,inside hs t, fixesAt noSorts (.var .zero) c⟩ →
       D ⟨Ω,hs,ask l (closedBlock t (singleAt noSorts c)) (inferred large)⟩) := by
  intro l t c
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨expr :: Ω,
      bindsAt (image σ) (.var .zero) (writtenBelow expr t) :: FamilyFormation.below expr hs,
      fixesAt (image σ) (.var .zero) (writtenAtVar c)⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ),writtenBelow_eq,writtenAtVar_eq]; rfl)
  · exact .trans (b := askAt (image σ) (written l)
      (closedAt (image σ) (written t) (singleAt (image σ) (writtenAtVar c)))
      (FieldLevels.earlierAt (image σ) (largeAt (image σ)))) (by kernel_rfl)
      (by rw [sorts_none (image σ),written_eq,written_eq,writtenAtVar_eq]; kernel_rfl)

theorem structure_use (θ : Given structureRule σ B Ω) :
    let l : T B Ω level := kernel! θ (0 : Fin 4)
    let t : T B Ω expr := kernel! θ (1 : Fin 4)
    let w : T B Ω eta := kernel! θ (2 : Fin 4)
    let c : T B (expr :: Ω) expr := kernel! θ (3 : Fin 4)
    Goes C D hs structureRule σ θ ↔
      (D ⟨expr :: Ω,inside hs t, fixesAt noSorts (.var .zero) c⟩ →
       D ⟨Ω,hs,ask l (closedBlock t (markedAt noSorts (under w) (singleAt noSorts c))) (inferred large)⟩) := by
  intro l t w c
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨expr :: Ω,
      bindsAt (image σ) (.var .zero) (writtenBelow expr t) :: FamilyFormation.below expr hs,
      fixesAt (image σ) (.var .zero) (writtenAtVar c)⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ),writtenBelow_eq,writtenAtVar_eq]; rfl)
  · exact .trans (b := askAt (image σ) (written l) (closedAt (image σ) (written t)
      (markedAt (image σ) (writtenBelow expr w) (singleAt (image σ) (writtenAtVar c))))
      (FieldLevels.earlierAt (image σ) (largeAt (image σ)))) (by kernel_rfl)
      (by rw [sorts_none (image σ),written_eq,written_eq,writtenBelow_eq,writtenAtVar_eq]; kernel_rfl)

end

end Readings

end Elimination
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
