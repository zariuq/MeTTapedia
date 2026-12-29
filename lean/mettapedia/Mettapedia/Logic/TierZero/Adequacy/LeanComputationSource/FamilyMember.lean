module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeadIntroductions
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecursionInstances
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Reading the first type of an inductive group

A use of a type member passes beneath each parameter. The placeholder for the head is kept distinct from the parameter that enters its argument list.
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

namespace FamilyMember

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open GuardedPremises (Query Facts unit empty)
open Mettapedia.GSLT.LanguageDef
open CodedDerivations
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open scoped UnseenValues
open ParametricSource (objects)
open Ordinary (From)
open AppliedFamily (appAt field)
open UnseenValues (convert convertAt sortAt sameLevel)
open Introductions (Predicate)

open UnseenValues (head sameHead sameHeadAt declared atLevel headSays constAt saysAt
  sayingAt primitiveAt const saying primitive)
open InductiveAdmission (abstractHead firstAt declaration declarationAt memberAt)
open DeclaredFeatures (recTy)
open EquationPermission (elimination)
open Elimination (block paramAt formerAt)
open ContainerInstance (beneath)
open MethodInstances (supplied)
open Returned (fieldAt)

def sites : List Nat := evaluated%
  (["TypeMember","MemberParameter","MemberType","FormerHere"].map names.idxOf)
abbrev sourceRules : List (Scheme H ParametricDecode.Rule) := part logicText.rules sites
abbrev Rule := Reading (withRules logicText sourceRules)

noncomputable section

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Γ : List (Ty H V)}

def memberAtType (τ : Parameter [] → Ty H V)
    (h e : T B Γ head) (p : T B (head :: Γ) expr)
    (b : T B Γ block) (t : T B Γ expr) : J B Γ :=
  ⟨⟨.inl (judgment% "member"), τ⟩,
    .cons h (.cons e (.cons (abstractHead p) (.cons b (.cons t .nil))))⟩

def formerAtType (τ : Parameter [] → Ty H V)
    (h : T B Γ head) (i k : T B Γ pos) (p : T B (head :: Γ) expr)
    (b : T B Γ block) (t : T B Γ expr) : J B Γ :=
  ⟨⟨.inl (judgment% "former"), τ⟩,
    .cons h (.cons i (.cons k (.cons (abstractHead p) (.cons b (.cons t .nil)))))⟩

abbrev lookup := @memberAtType V B Γ noSorts
abbrev former := @formerAtType V B Γ noSorts
abbrev member (h : T B Γ head) (k : T B Γ pos) := memberAt noSorts h k

def published : Rule :=
  let E := scope (names := []) [("h",head),("k",pos),("l",level),("E",elimination),("r",recTy),
    ("B",block),("T",expr)] [("h",0),("k",0),("l",0),("E",0),("r",0),("B",0),("T",0)]
  let h : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 7))) .nil
  let k : T (unknowns E) [] pos := .op (.inr (.mk (1 : Fin 7))) .nil
  let l : T (unknowns E) [] level := .op (.inr (.mk (2 : Fin 7))) .nil
  let e : T (unknowns E) [] elimination := .op (.inr (.mk (3 : Fin 7))) .nil
  let r : T (unknowns E) [] recTy := .op (.inr (.mk (4 : Fin 7))) .nil
  let b : T (unknowns E) [] block := .op (.inr (.mk (5 : Fin 7))) .nil
  let t : T (unknowns E) [] expr := .op (.inr (.mk (6 : Fin 7))) .nil
  .mk [] E ([premise [] (headSays h (declaration l e r b)),
    premise [] (lookup h (member h k) (const (.var .zero)) b t)],
    headSays (member h k) (saying t primitive))

def parameter : Rule :=
  let E := beneath (selection := sourceRules) [("p",[head])] <|
    scope (names := []) [("h",head),("e",head),("p",.arrow head expr),("A",expr),
      ("B",.arrow expr block),("T",.arrow expr expr)]
    [("p",1),("B",1),("T",1),("p",1),("B",1),("T",1),
      ("h",0),("e",0),("p",0),("A",0),("B",0),("T",0)]
  let h {Ω} : T (unknowns E) Ω head := .op (.inr (.mk (0 : Fin 6))) .nil
  let e {Ω} : T (unknowns E) Ω head := .op (.inr (.mk (1 : Fin 6))) .nil
  let p {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (2 : Fin 6))) (.cons x .nil)
  let a : T (unknowns E) [] expr := .op (.inr (.mk (3 : Fin 6))) .nil
  let b : T (unknowns E) [expr] block := .op (.inr (.mk (4 : Fin 6))) (.cons (.var .zero) .nil)
  let t : T (unknowns E) [expr] expr := .op (.inr (.mk (5 : Fin 6))) (.cons (.var .zero) .nil)
  .mk [] E ([.claim ⟨[expr],[],lookup h e
    (appAt noSorts (p (.var .zero)) (.var (.succ .zero))) b t⟩],
    lookup h e (p (.var .zero)) (paramAt noSorts a b) (field a t))

def declaredType : Rule :=
  let E := beneath (selection := sourceRules) [("p",[head])] <|
    scope (names := []) [("h",head),("k",pos),("p",.arrow head expr),("B",block),("T",expr)]
    [("p",1),("p",1),("h",0),("k",0),("p",0),("B",0),("T",0)]
  let h : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 5))) .nil
  let k : T (unknowns E) [] pos := .op (.inr (.mk (1 : Fin 5))) .nil
  let p : T (unknowns E) [head] expr := .op (.inr (.mk (2 : Fin 5))) (.cons (.var .zero) .nil)
  let b : T (unknowns E) [] block := .op (.inr (.mk (3 : Fin 5))) .nil
  let t : T (unknowns E) [] expr := .op (.inr (.mk (4 : Fin 5))) .nil
  .mk [] E ([premise [] (former h k first p b t)],lookup h (member h k) p b t)

def here : Rule :=
  let E := beneath (selection := sourceRules) [("p",[head]),("B",[expr])] <|
    scope (names := []) [("h",head),("k",pos),("p",.arrow head expr),("T",expr),("B",.arrow expr block)]
    [("p",1),("B",1),("h",0),("k",0),("p",0),("T",0),("B",0)]
  let h : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 5))) .nil
  let k : T (unknowns E) [] pos := .op (.inr (.mk (1 : Fin 5))) .nil
  let p : T (unknowns E) [head] expr := .op (.inr (.mk (2 : Fin 5))) (.cons (.var .zero) .nil)
  let t : T (unknowns E) [] expr := .op (.inr (.mk (3 : Fin 5))) .nil
  let b : T (unknowns E) [expr] block := .op (.inr (.mk (4 : Fin 5))) (.cons (.var .zero) .nil)
  .mk [] E ([],former h k k p (formerAt noSorts t b) t)

abbrev steps := [published,parameter,declaredType,here]

theorem read : readings (withRules logicText sourceRules) = .ok steps := by kernel_reflexivity

variable [DecidableEq V] {C : GuardedPremises.Interpretation B} {D : Predicate B}
    (hs : Facts Judged B Γ) (σ : Parameter [] → Ty H V)

theorem published_use (θ : Given published σ B Γ) :
    let h : T B Γ head := kernel! θ (0 : Fin 7)
    let k : T B Γ pos := kernel! θ (1 : Fin 7)
    let l : T B Γ level := kernel! θ (2 : Fin 7)
    let e : T B Γ elimination := kernel! θ (3 : Fin 7)
    let r : T B Γ recTy := kernel! θ (4 : Fin 7)
    let b : T B Γ block := kernel! θ (5 : Fin 7)
    let t : T B Γ expr := kernel! θ (6 : Fin 7)
    Goes C D hs published σ θ ↔
      (D ⟨Γ,hs,headSays h (declaration l e r b)⟩ ∧
        D ⟨Γ,hs,lookup h (member h k) (const (.var .zero)) b t⟩ →
        D ⟨Γ,hs,headSays (member h k) (saying t primitive)⟩) := by
  intro h k l e r b t
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_)
    (premise_strict σ θ hs _ ?_))) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ,writtenHyps hs,saysAt (image σ) (written h)
      (declarationAt (image σ) (written l) (written e) (written r) (written b))⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨Γ,writtenHyps hs,memberAtType (image σ) (written h)
      (memberAt (image σ) (written h) (written k)) (constAt (image σ) (.var .zero))
      (written b) (written t)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := saysAt (image σ) (memberAt (image σ) (written h) (written k))
      (sayingAt (image σ) (written t) (primitiveAt (image σ))))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq])

theorem parameter_use (θ : Given parameter σ B Γ) :
    let h : T B Γ head := kernel! θ (0 : Fin 6)
    let e : T B Γ head := kernel! θ (1 : Fin 6)
    let p : T B (head :: Γ) expr := kernel! θ (2 : Fin 6)
    let a : T B Γ expr := kernel! θ (3 : Fin 6)
    let b : T B (expr :: Γ) block := kernel! θ (4 : Fin 6)
    let t : T B (expr :: Γ) expr := kernel! θ (5 : Fin 6)
    Goes C D hs parameter σ θ ↔
      (D ⟨expr :: Γ,FamilyFormation.below expr hs,lookup (under h) (under e) (supplied p) b t⟩ →
       D ⟨Γ,hs,lookup h e p (paramAt noSorts a b) (field a t)⟩) := by
  intro h e p a b t
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨expr :: Γ,FamilyFormation.below expr hs,
      memberAtType (image σ) (writtenBelow expr h) (writtenBelow expr e)
        (appAt (image σ) (writtenUnderVar expr p) (.var (.succ .zero)))
        (writtenAtVar b) (writtenAtVar t)⟩)
      (by kernel_rfl) (by
        simp only [sorts_none (image σ),writtenBelow_eq,writtenUnderVar_eq,writtenAtVar_eq]
        rfl)
  · exact .trans (b := memberAtType (image σ) (written h) (written e) (writtenAtVar p)
      (paramAt (image σ) (written a) (writtenAtVar b)) (fieldAt (image σ) (written a) (writtenAtVar t)))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenAtVar_eq]; rfl)

theorem type_use (θ : Given declaredType σ B Γ) :
    let h : T B Γ head := kernel! θ (0 : Fin 5)
    let k : T B Γ pos := kernel! θ (1 : Fin 5)
    let p : T B (head :: Γ) expr := kernel! θ (2 : Fin 5)
    let b : T B Γ block := kernel! θ (3 : Fin 5)
    let t : T B Γ expr := kernel! θ (4 : Fin 5)
    Goes C D hs declaredType σ θ ↔
      (D ⟨Γ,hs,former h k first p b t⟩ → D ⟨Γ,hs,lookup h (member h k) p b t⟩) := by
  intro h k p b t
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ,writtenHyps hs,formerAtType (image σ) (written h)
      (written k) (firstAt (image σ)) (writtenAtVar p) (written b) (written t)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq,writtenAtVar_eq]; rfl)
  · exact .trans (b := memberAtType (image σ) (written h) (memberAt (image σ) (written h) (written k))
      (writtenAtVar p) (written b) (written t))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenAtVar_eq])

theorem here_use (θ : Given here σ B Γ) :
    let h : T B Γ head := kernel! θ (0 : Fin 5)
    let k : T B Γ pos := kernel! θ (1 : Fin 5)
    let p : T B (head :: Γ) expr := kernel! θ (2 : Fin 5)
    let t : T B Γ expr := kernel! θ (3 : Fin 5)
    let b : T B (expr :: Γ) block := kernel! θ (4 : Fin 5)
    Goes C D hs here σ θ ↔ D ⟨Γ,hs,former h k k p (formerAt noSorts t b) t⟩ := by
  intro h k p t b
  refine (imp_iff_right fun _ none => (List.not_mem_nil none).elim).trans (conclusion_strict σ θ hs _ ?_)
  exact .trans (b := formerAtType (image σ) (written h) (written k) (written k) (writtenAtVar p)
      (formerAt (image σ) (written t) (writtenAtVar b)) (written t))
    (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenAtVar_eq])

/-- The first member's type abstracts exactly the parameters before
the first former. Its continuation can contain other types. -/
inductive First (B : Frame (Constructor.signature Terms V)) :
    {Ω : List (Ty H V)} → T B Ω block → T B Ω expr → Prop
  | start {Ω : List (Ty H V)} {a : T B Ω expr} {b : T B (expr :: Ω) block} :
      First B (formerAt noSorts a b) a
  | more {Ω : List (Ty H V)} {a : T B Ω expr} {b : T B (expr :: Ω) block}
      {t : T B (expr :: Ω) expr} :
      First B b t → First B (paramAt noSorts a b) (field a t)

private def five {P : Fin 5 → Type} (a : P 0) (b : P 1) (c : P 2) (d : P 3) (e : P 4) :
    ∀ i, P i := fun | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e

theorem First.read_type {b : T B Γ block} {t : T B Γ expr}
    (shape : First B b t) (closed : (pageOf logicText).Closed B D)
    (h : T B Γ head) (p : T B (head :: Γ) expr) :
    D ⟨Γ,hs,lookup h (member h first) p b t⟩ := by
  obtain ⟨I⟩ := exists_interpretation B
  have known := LocalBinding.included read (by kernel_reflexivity) closed I
  induction shape with
  | @start Ω a b =>
    have get := known declaredType (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    refine (type_use hs noSorts (five (kernel! h) (kernel! (first : T B Ω pos))
      (kernel! p) (kernel! (formerAt noSorts a b)) (kernel! a))).mp (get _ _ _ hs) ?_
    have atHead := known here (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))
    exact (here_use hs noSorts (five (kernel! h) (kernel! (first : T B Ω pos))
      (kernel! p) (kernel! a) (kernel! b))).mp (atHead _ _ _ hs)
  | @more Ω a b t shape ih =>
    let θ : Given parameter noSorts B Ω := fun (i : Fin 6) => match i with
      | 0 => kernel! h
      | 1 => kernel! (member h first)
      | 2 => kernel! p
      | 3 => kernel! a
      | 4 => kernel! b
      | 5 => kernel! t
    have above := known parameter (List.mem_cons_of_mem _ List.mem_cons_self)
    exact (parameter_use hs noSorts θ).mp (above _ _ _ hs)
      (ih (FamilyFormation.below expr hs) (under h) (supplied p))

variable {h : T B Γ head} {b : T B Γ block} {t : T B Γ expr}
    {l : T B Γ level} {e : T B Γ elimination} {r : T B Γ recTy}

theorem statement (closed : (pageOf logicText).Closed B D)
    (line : D ⟨Γ,hs,headSays h (declaration l e r b)⟩)
    (shape : First B b t) :
    D ⟨Γ,hs,headSays (member h first) (saying t primitive)⟩ := by
  obtain ⟨I⟩ := exists_interpretation B
  have yes := LocalBinding.included read (by kernel_reflexivity) closed I published List.mem_cons_self
  let θ : Given published noSorts B Γ := fun (i : Fin 7) => match i with
    | 0 => kernel! h
    | 1 => kernel! (first : T B Γ pos)
    | 2 => kernel! l
    | 3 => kernel! e
    | 4 => kernel! r
    | 5 => kernel! b
    | 6 => kernel! t
  exact (published_use hs noSorts θ).mp (yes _ _ _ hs)
    ⟨line,shape.read_type hs closed h (const (.var .zero))⟩

theorem typed {A : ClosedJudgment Judged B → Prop}
    (same : From A ⟨Γ,hs,sameHead h h⟩)
    (line : From A ⟨Γ,hs,headSays h (declaration l e r b)⟩)
    (shape : First B b t) :
    From A ⟨Γ,hs,convert (const (member h first)) (const (member h first)) t⟩ :=
  HeadInstantiation.constant_step (statement hs (pageOf logicText).derivesBy_closed line shape)
    (HeadIntroductions.member (pageOf logicText).derivesBy_closed first same)

end

end FamilyMember
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
