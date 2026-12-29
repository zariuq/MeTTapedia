module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.BinderDischarge
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ContextualAssumptions
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Typed observations under an open binder

The function in an eta expansion is lifted under a fresh variable. A local definition contributes two hypotheses to its body, one for its type and one for its value.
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

namespace ScopedConversion

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open GuardedPremises (Query Facts)
open Mettapedia.GSLT.LanguageDef
open CodedDerivations
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open scoped UnseenValues
open ParametricSource (objects ParameterTerms)
open AppliedFamily (appAt field)
open UnseenValues (convert convertAt sortAt zeroAt prop)
open Elimination (inside bindsAt)
open RecursiveOccurrences (lamAt)
open ContextualAssumptions (letFacts)
open ContainerInstance (substitute)
open Introductions (Predicate)

def sites : List Nat := evaluated% (["Eta","ProofIrrel","VarZeta","Let","Zeta"].map names.idxOf)
abbrev Rule := ProjectionInputs.Rule sites

noncomputable section

def bindAt {V : Type} {B : Frame (Constructor.signature Terms V)} {Γ : List (Ty H V)}
    (τ : Parameter [] → Ty H V) (a v : T B Γ expr) (b : T B (expr :: Γ) expr) : T B Γ expr :=
  .op (.inl ⟨.declared ⟨.inl (operation% "lean:let"), τ⟩, rfl⟩)
    (show Args (ParameterTerms Terms B) [([],expr),([],expr),([expr],expr)] Γ from
      .cons v (.cons a (.cons b .nil)))

def eta : Rule :=
  let E := ContainerInstance.beneath (selection := ProjectionInputs.rulesAt sites) [("B",[expr])] <|
    scope (names := []) [("e",expr),("A",expr),("B",.arrow expr expr)]
    [("B",1),("B",1),("e",0),("A",0),("B",0)]
  let e {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (0 : Fin 3))) .nil
  let a : T (unknowns E) [] expr := .op (.inr (.mk (1 : Fin 3))) .nil
  let b : T (unknowns E) [expr] expr := .op (.inr (.mk (2 : Fin 3))) (.cons (.var .zero) .nil)
  .mk [] E ([premise [] (convert e e (field a b))],
    convert (lamAt noSorts a (appAt noSorts e (.var .zero))) e (field a b))

def irrelevance : Rule :=
  let E := scope (names := []) [("p",expr),("h",expr),("k",expr)]
  let p : T (unknowns E) [] expr := .op (.inr (.mk (0 : Fin 3))) .nil
  let h : T (unknowns E) [] expr := .op (.inr (.mk (1 : Fin 3))) .nil
  let k : T (unknowns E) [] expr := .op (.inr (.mk (2 : Fin 3))) .nil
  .mk [] E ([premise [] (convert p p prop),premise [] (convert h h p),premise [] (convert k k p)],
    convert h k p)

def localValue : Rule :=
  let E := scope (names := []) [("x",expr),("v",expr),("T",expr)]
  let x : T (unknowns E) [] expr := .op (.inr (.mk (0 : Fin 3))) .nil
  let v : T (unknowns E) [] expr := .op (.inr (.mk (1 : Fin 3))) .nil
  let t : T (unknowns E) [] expr := .op (.inr (.mk (2 : Fin 3))) .nil
  .mk [] E ([premise [] (ContextualAssumptions.valueAt noSorts x v t)],convert x v t)

def congruence : Rule :=
  let E := scope (names := []) [("A",expr),("C",expr),("u",level),("v",expr),("w",expr),
      ("b",.arrow expr expr),("d",.arrow expr expr),("B",.arrow expr expr)]
    [("b",1),("d",1),("B",1),("b",1),("d",1),("B",1),
      ("A",0),("C",0),("u",0),("v",0),("w",0),("b",0),("d",0),("B",0)]
  let a {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (0 : Fin 8))) .nil
  let c : T (unknowns E) [] expr := .op (.inr (.mk (1 : Fin 8))) .nil
  let u : T (unknowns E) [] level := .op (.inr (.mk (2 : Fin 8))) .nil
  let v {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (3 : Fin 8))) .nil
  let w : T (unknowns E) [] expr := .op (.inr (.mk (4 : Fin 8))) .nil
  let b : T (unknowns E) [expr] expr := .op (.inr (.mk (5 : Fin 8))) (.cons (.var .zero) .nil)
  let d : T (unknowns E) [expr] expr := .op (.inr (.mk (6 : Fin 8))) (.cons (.var .zero) .nil)
  let t {Γ} (x : T (unknowns E) Γ expr) : T (unknowns E) Γ expr :=
    .op (.inr (.mk (7 : Fin 8))) (.cons x .nil)
  let x : T (unknowns E) [expr] expr := .var .zero
  .mk [] E ([premise [] (convert a c (sortAt noSorts u)),premise [] (convert v w a),
    .claim ⟨[expr],[ContextualAssumptions.valueAt noSorts x v a,bindsAt noSorts x a],convert b d (t x)⟩],
    convert (bindAt noSorts a v b) (bindAt noSorts c w d) (t v))

def zeta : Rule :=
  let E := scope (names := []) [("v",expr),("A",expr),("b",.arrow expr expr),("B",.arrow expr expr)]
    [("b",1),("b",1),("B",1),("b",1),("b",1),("B",1),("v",0),("A",0),("b",0),("B",0)]
  let v {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (0 : Fin 4))) .nil
  let a {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (1 : Fin 4))) .nil
  let b {Γ} (x : T (unknowns E) Γ expr) : T (unknowns E) Γ expr :=
    .op (.inr (.mk (2 : Fin 4))) (.cons x .nil)
  let t {Γ} (x : T (unknowns E) Γ expr) : T (unknowns E) Γ expr :=
    .op (.inr (.mk (3 : Fin 4))) (.cons x .nil)
  let x : T (unknowns E) [expr] expr := .var .zero
  .mk [] E ([premise [] (convert v v a),
    .claim ⟨[expr],[ContextualAssumptions.valueAt noSorts x v a,bindsAt noSorts x a],convert (b x) (b x) (t x)⟩],
    convert (bindAt noSorts a v (b x)) (b v) (t v))

theorem read : readings (withRules logicText (part logicText.rules sites)) =
    .ok [eta,irrelevance,localValue,congruence,zeta] := by kernel_reflexivity

end

variable {V : Type} [DecidableEq V] {B : Frame (Constructor.signature Terms V)}
    {Γ : List (Ty H V)} {C : GuardedPremises.Interpretation B} {D : Predicate B}

section
variable (hs : Facts Judged B Γ) (σ : Parameter [] → Ty H V)

theorem eta_use (θ : Given eta σ B Γ) :
    let e : T B Γ expr := kernel! θ (0 : Fin 3)
    let a : T B Γ expr := kernel! θ (1 : Fin 3)
    let b : T B (expr::Γ) expr := kernel! θ (2 : Fin 3)
    Goes C D hs eta σ θ ↔
      (D ⟨Γ,hs,convert e e (field a b)⟩ →
       D ⟨Γ,hs,convert (lamAt noSorts a (appAt noSorts (under e) (.var .zero))) e (field a b)⟩) := by
  intro e a b
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ,writtenHyps hs,convertAt (image σ) (written e) (written e)
      (Returned.fieldAt (image σ) (written a) (writtenAtVar b))⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq,writtenAtVar_eq]; rfl)
  · exact .trans (b := convertAt (image σ)
      (lamAt (image σ) (written a) (appAt (image σ) (writtenBelow expr e) (.var .zero)))
      (written e) (Returned.fieldAt (image σ) (written a) (writtenAtVar b)))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenBelow_eq,writtenAtVar_eq]; rfl)

theorem irrelevance_use (θ : Given irrelevance σ B Γ) :
    let p : T B Γ expr := kernel! θ (0 : Fin 3)
    let h : T B Γ expr := kernel! θ (1 : Fin 3)
    let k : T B Γ expr := kernel! θ (2 : Fin 3)
    Goes C D hs irrelevance σ θ ↔
      (D ⟨Γ,hs,convert p p prop⟩ ∧ D ⟨Γ,hs,convert h h p⟩ ∧ D ⟨Γ,hs,convert k k p⟩ →
       D ⟨Γ,hs,convert h k p⟩) := by
  intro p h k
  refine imp_congr (forall_three.trans (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_))))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ,writtenHyps hs,convertAt (image σ) (written p) (written p)
      (sortAt (image σ) (zeroAt (image σ)))⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨Γ,writtenHyps hs,convertAt (image σ) (written h) (written h) (written p)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨Γ,writtenHyps hs,convertAt (image σ) (written k) (written k) (written p)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := convertAt (image σ) (written h) (written k) (written p))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq])

theorem localValue_use (θ : Given localValue σ B Γ) :
    let x : T B Γ expr := kernel! θ (0 : Fin 3)
    let v : T B Γ expr := kernel! θ (1 : Fin 3)
    let a : T B Γ expr := kernel! θ (2 : Fin 3)
    Goes C D hs localValue σ θ ↔
      (D ⟨Γ,hs,ContextualAssumptions.valueAt noSorts x v a⟩ → D ⟨Γ,hs,convert x v a⟩) := by
  intro x v a
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ,writtenHyps hs,ContextualAssumptions.valueAt (image σ) (written x) (written v) (written a)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := convertAt (image σ) (written x) (written v) (written a))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq])

theorem congruence_use (θ : Given congruence σ B Γ) :
    let a : T B Γ expr := kernel! θ (0 : Fin 8)
    let c : T B Γ expr := kernel! θ (1 : Fin 8)
    let u : T B Γ level := kernel! θ (2 : Fin 8)
    let v : T B Γ expr := kernel! θ (3 : Fin 8)
    let w : T B Γ expr := kernel! θ (4 : Fin 8)
    let b : T B (expr::Γ) expr := kernel! θ (5 : Fin 8)
    let d : T B (expr::Γ) expr := kernel! θ (6 : Fin 8)
    let t : T B (expr::Γ) expr := kernel! θ (7 : Fin 8)
    Goes C D hs congruence σ θ ↔
      (D ⟨Γ,hs,convert a c (sortAt noSorts u)⟩ ∧ D ⟨Γ,hs,convert v w a⟩ ∧
       D ⟨expr::Γ,letFacts hs a v,convert b d t⟩ →
       D ⟨Γ,hs,convert (Scope.bind a v b) (Scope.bind c w d) (substitute t v)⟩) := by
  intro a c u v w b d t
  refine imp_congr (forall_three.trans (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_))))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ,writtenHyps hs,convertAt (image σ) (written a) (written c)
      (sortAt (image σ) (written u))⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨Γ,writtenHyps hs,convertAt (image σ) (written v) (written w) (written a)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨expr::Γ,
      ContextualAssumptions.valueAt (image σ) (.var .zero) (writtenBelow expr v) (writtenBelow expr a) ::
      bindsAt (image σ) (.var .zero) (writtenBelow expr a) :: FamilyFormation.below expr hs,
      convertAt (image σ) (writtenAtVar b) (writtenAtVar d) (writtenAtVar t)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenBelow_eq,writtenAtVar_eq]; rfl)
  · exact .trans (b := convertAt (image σ)
      (bindAt (image σ) (written a) (written v) (writtenAtVar b))
      (bindAt (image σ) (written c) (written w) (writtenAtVar d)) (writtenAt (written v) t))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenAtVar_eq,writtenAt_eq]; rfl)

theorem zeta_use (θ : Given zeta σ B Γ) :
    let v : T B Γ expr := kernel! θ (0 : Fin 4)
    let a : T B Γ expr := kernel! θ (1 : Fin 4)
    let b : T B (expr::Γ) expr := kernel! θ (2 : Fin 4)
    let t : T B (expr::Γ) expr := kernel! θ (3 : Fin 4)
    Goes C D hs zeta σ θ ↔
      (D ⟨Γ,hs,convert v v a⟩ ∧ D ⟨expr::Γ,letFacts hs a v,convert b b t⟩ →
       D ⟨Γ,hs,convert (Scope.bind a v b) (substitute b v) (substitute t v)⟩) := by
  intro v a b t
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_)
    (premise_strict σ θ hs _ ?_))) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ,writtenHyps hs,convertAt (image σ) (written v) (written v) (written a)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨expr::Γ,
      ContextualAssumptions.valueAt (image σ) (.var .zero) (writtenBelow expr v) (writtenBelow expr a) ::
      bindsAt (image σ) (.var .zero) (writtenBelow expr a) :: FamilyFormation.below expr hs,
      convertAt (image σ) (writtenAtVar b) (writtenAtVar b) (writtenAtVar t)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenBelow_eq,writtenAtVar_eq]; rfl)
  · exact .trans (b := convertAt (image σ)
      (bindAt (image σ) (written a) (written v) (writtenAtVar b))
      (writtenAt (written v) b) (writtenAt (written v) t))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenAtVar_eq,writtenAt_eq]; rfl)

end

variable (closed : (pageOf logicText).Closed B D) {hs : Facts Judged B Γ}
    {x y a c v w : T B Γ expr} {b d U : T B (expr::Γ) expr} {u : T B Γ level}

include closed

theorem expand (fn : D ⟨Γ,hs,convert x x (field a U)⟩) :
    D ⟨Γ,hs,convert (Scope.lam a (appAt noSorts (under x) (.var .zero))) x (field a U)⟩ := by
  obtain ⟨I⟩ := exists_interpretation B
  have yes := LocalBinding.included read (by kernel_reflexivity) closed I eta List.mem_cons_self
  exact (eta_use hs noSorts (three (kernel! x) (kernel! a) (kernel! U))).mp (yes _ _ _ hs) fn

theorem proofIrrel (p : D ⟨Γ,hs,convert a a prop⟩) (h : D ⟨Γ,hs,convert x x a⟩)
    (k : D ⟨Γ,hs,convert y y a⟩) : D ⟨Γ,hs,convert x y a⟩ := by
  obtain ⟨I⟩ := exists_interpretation B
  have yes := LocalBinding.included read (by kernel_reflexivity) closed I irrelevance
    (List.mem_cons_of_mem _ List.mem_cons_self)
  exact (irrelevance_use hs noSorts (three (kernel! a) (kernel! x) (kernel! y))).mp
    (yes _ _ _ hs) ⟨p,h,k⟩

theorem lookup (atLet : ContextualAssumptions.valueAt noSorts x v a ∈ hs) : D ⟨Γ,hs,convert x v a⟩ := by
  obtain ⟨I⟩ := exists_interpretation B
  have yes := LocalBinding.included read (by kernel_reflexivity) closed I localValue
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  exact (localValue_use hs noSorts (three (kernel! x) (kernel! v) (kernel! a))).mp
    (yes _ _ _ hs) (closed.hypothesis atLet)

theorem bind (dom : D ⟨Γ,hs,convert a c (sortAt noSorts u)⟩)
    (val : D ⟨Γ,hs,convert v w a⟩)
    (body : D ⟨expr::Γ,letFacts hs a v,convert b d U⟩) :
    D ⟨Γ,hs,convert (Scope.bind a v b) (Scope.bind c w d) (substitute U v)⟩ := by
  obtain ⟨I⟩ := exists_interpretation B
  have yes := LocalBinding.included read (by kernel_reflexivity) closed I congruence
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  let θ : Given congruence noSorts B Γ := fun (i : Fin 8) => match i with
    | 0 => kernel! a
    | 1 => kernel! c
    | 2 => kernel! u
    | 3 => kernel! v
    | 4 => kernel! w
    | 5 => kernel! b
    | 6 => kernel! d
    | 7 => kernel! U
  exact (congruence_use hs noSorts θ).mp (yes _ _ _ hs) ⟨dom,val,body⟩

theorem reduce (val : D ⟨Γ,hs,convert v v a⟩)
    (body : D ⟨expr::Γ,letFacts hs a v,convert b b U⟩) :
    D ⟨Γ,hs,convert (Scope.bind a v b) (substitute b v) (substitute U v)⟩ := by
  obtain ⟨I⟩ := exists_interpretation B
  have yes := LocalBinding.included read (by kernel_reflexivity) closed I zeta
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self))))
  exact (zeta_use hs noSorts (four (kernel! v) (kernel! a) (kernel! b) (kernel! U))).mp
    (yes _ _ _ hs) ⟨val,body⟩

end ScopedConversion
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
