module

public import Mettapedia.GSLT.Compilation.Correctness.MemberClasses

/-!
# Structural equality at polymorphic occurrences

To compare two applications one needs the declaration identity and the
sort supplied at each declared parameter. This gives a computable
choice of equality for families with no additional equational laws.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.PremiseValues

open Mettapedia.OSLF.Binding
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open ParametricSource (ParameterTerms)
open CollectionSplices (extend)

variable {H : Sorts} {V : Type} {cs : Schemes H Constructor}

section
variable {F : Type → Type} {ds : Schemes H F}

def key (o : Occurrence ds V) : ds.Site × List (Ty H V) :=
  ⟨o.index,(ds.entry o.index).names.attach.map o.arguments⟩

theorem key_injective : Function.Injective (key (ds := ds) (V := V)) := by
  rintro ⟨i,f⟩ ⟨j,g⟩ h
  obtain ⟨rfl,same⟩ := Prod.mk.inj h
  have eq : f = g := by
    funext x
    exact List.map_inj_left.mp same x (List.mem_attach _ _)
  rw [eq]

local instance occurrenceEq [DecidableEq ds.Site] [DecidableEq V] :
    DecidableEq (Occurrence ds V) := key_injective.decidableEq

local instance operatorEq [DecidableEq cs.Site] [DecidableEq V] :
    DecidableEq (Constructor.Operator cs V) := by
  rintro a b
  cases a <;> cases b <;> simp only [Constructor.Operator.declared.injEq,Constructor.Operator.lambda.injEq,
    Constructor.Operator.multiLambda.injEq,Constructor.Operator.substitute.injEq,
    Constructor.Operator.collection.injEq,reduceCtorEq] <;> infer_instance

/-- No function extensionality oracle is needed to evaluate a set literal. -/
def syntactic [DecidableEq V] [DecidableEq cs.Site] (B : Frame (Constructor.signature cs V))
    [DecidableEq B.Names] : Equalities B := by
  letI : ∀ s, DecidableEq ((ParameterTerms cs B).Op s) := fun _ => inferInstanceAs
    (DecidableEq ({o : Constructor.Operator cs V // o.result = _} ⊕ ContextualFamily.Operator B.arity _))
  exact fun _ _ => Classes.equality


open HypotheticalJudgments (JudgmentAt Sequent)
open SortInstantiation (arities)

section
variable {rs : Schemes H Relation} {B : Frame (Constructor.signature cs V)}
  [DecidableEq V] [DecidableEq cs.Site] [DecidableEq rs.Site] [DecidableEq B.Names]

local instance judgmentEq {Γ : List (Ty H V)} :
    DecidableEq (JudgmentAt (arities cs rs V) B Γ) := by
  letI : ∀ s, DecidableEq ((ParameterTerms cs B).Op s) := fun _ => inferInstanceAs
    (DecidableEq ({o : Constructor.Operator cs V // o.result = _} ⊕ ContextualFamily.Operator B.arity _))
  rintro ⟨i,a⟩ ⟨j,b⟩
  by_cases same : i = j
  · subst j
    by_cases arg : a = b
    · subst b
      exact .isTrue rfl
    · exact .isFalse fun e => arg (by cases e; rfl)
  · exact .isFalse fun e => same (congrArg JudgmentAt.head e)

def requestEq : DecidableEq (Sequent (arities cs rs V) B) := by
  rintro ⟨Γ,xs,a⟩ ⟨Δ,ys,b⟩
  by_cases same : Γ = Δ
  · subst Δ
    by_cases hs : xs = ys
    · subst ys
      by_cases last : a = b
      · subst b
        exact .isTrue rfl
      · exact .isFalse fun e => last (by cases e; rfl)
    · exact .isFalse fun e => hs (by cases e; rfl)
  · exact .isFalse fun e => same (congrArg Sequent.context e)

end

end

local instance spliceEq : DecidableEq CollectionSplices.Splice := by
  rintro ⟨_,_⟩ ⟨_,_⟩
  simp only [CollectionSplices.Splice.mk.injEq]
  infer_instance

def canonical [DecidableEq V] [DecidableEq cs.Site] (B : Frame (Constructor.signature (extend cs) V))
    [DecidableEq B.Names] : Equalities B := by
  letI : DecidableEq (extend cs).Site :=
    inferInstanceAs (DecidableEq (cs.Site ⊕ CollectionSplices.Splice))
  exact syntactic B


open Mettapedia.GSLT.LanguageDef.ModuleSource

def sourceRequestEq [DecidableEq V] (d : ParametricDecode.Declarations H)
    (B : Frame (ParametricSource.objects d V)) [DecidableEq B.Names] :
    DecidableEq (HypotheticalJudgments.Sequent (ParametricSource.arities d V) B) := by
  letI : DecidableEq (ParametricSource.constructors d).Site :=
    inferInstanceAs (DecidableEq (Fin d.constructors.length ⊕ CollectionSplices.Splice))
  letI : DecidableEq (ParametricSource.relations d).Site :=
    inferInstanceAs (DecidableEq (Fin d.judgments.length ⊕ Judgments.Claim))
  exact requestEq

end Mettapedia.GSLT.Compilation.Correctness.PremiseValues
