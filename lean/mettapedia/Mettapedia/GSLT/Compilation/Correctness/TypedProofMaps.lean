module

public import Mettapedia.GSLT.Compilation.Correctness.WitnessIdentity
public import Mettapedia.GSLT.Compilation.Correctness.VisitSupport

/-!
# Maps on named families of typed rule applications

A family may be a finite list of proposed proofs, or the whole set of
visits of an authored stage. Only its valid proposals are observations.
Two occurrences can be distinct even with the same input and output.

A map assigns each observed occurrence a receiving one. One operation
interpretation, one sort transformation and one rule index map must
account for every assignment. Existence of this action at a fixed
interpretation is characterized by finite readback of each occurrence.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots

open _root_.CategoryTheory
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.LanguageDef (LanguageDefSymbolMap mapTypeExpr mapTypeExpr_comp mapTypeExpr_id)
open LanguageDef.WellSorted (FreeTypeContext)
open ContextualReduction (Judgment)
open Control.OperatorTemplates (Action term compose applied unit)
open ReplacementInterpretations

structure Family where
  stage : Stage
  Name : Type
  entry : Name → stage.Visit

namespace Family

def full (A : Stage) : Family := ⟨A,A.Visit,id⟩
def listed (A : Stage) (ps : List A.Visit) : Family := ⟨A,Fin ps.length,ps.get⟩

abbrev Original (A : Family) := {i : A.Name // (A.entry i).observed}
abbrev Replay (A : Family) := {i : A.Name // ∃ n, (A.entry i).verify n}

def issued (A : Family) : A.Original ≃ A.Replay where
  toFun i := ⟨i.val,by
    obtain ⟨n,h⟩ := (A.entry i.val).eventually i.property
    exact ⟨n,h n le_rfl⟩⟩
  invFun i := ⟨i.val,by
    obtain ⟨_,h⟩ := i.property
    exact ModuleReplay.verifySource_sound _ _ _ _ _ _ _ _ _ _ h⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Family

structure Interpretation where
  images : Action
  sort : String → String
  index : Nat → Nat

namespace Interpretation

variable (f g : Interpretation)

abbrev types : LanguageDefSymbolMap := {LanguageDefSymbolMap.id with sort := f.sort}

def identity : Interpretation := ⟨[],id,id⟩
def comp : Interpretation := ⟨compose f.images g.images,g.sort ∘ f.sort,g.index ∘ f.index⟩

def question (q : Judgment) : Judgment :=
  ⟨q.free.map f.types,FormationImages.types f.types q.ambient,
    mapTypeExpr f.types q.input,mapTypeExpr f.types q.output⟩

theorem question_id (q : Judgment) : identity.question q = q := by
  change Judgment.mk (q.free.map .id) (FormationImages.types .id q.ambient)
    (mapTypeExpr .id q.input) (mapTypeExpr .id q.output) = q
  rw [FreeTypeContext.map_id,FormationImages.types_id,mapTypeExpr_id,mapTypeExpr_id]

theorem question_comp (q : Judgment) : (f.comp g).question q = g.question (f.question q) := by
  change Judgment.mk (q.free.map (f.types.comp g.types)) (FormationImages.types (f.types.comp g.types) q.ambient)
    (mapTypeExpr (f.types.comp g.types) q.input) (mapTypeExpr (f.types.comp g.types) q.output) = _
  rw [FreeTypeContext.map_comp,FormationImages.types_comp,mapTypeExpr_comp,mapTypeExpr_comp]
  rfl

variable {A B C : Stage} {p : A.Visit} {q : B.Visit} {r : C.Visit}

def carries (p : A.Visit) (q : B.Visit) :=
  Readback.sends f.images f.index p (f.question p.question) q

theorem ident (ok : p.observed) : identity.carries p p := by
  have seen : StepValid A.provider A.definition p.before p.proof p.after := by
    obtain ⟨tr,_⟩ := ok
    exact tr.valid (fun _ => rfl)
  exact ⟨ok,ok,Readback.self _ (stepValid_equational_of_presentation ⊥ p.proof seen),
    (question_id p.question).symm,(unit _).symm,(unit _).symm⟩

variable {f g}

theorem carries.comp (a : f.carries p q) (b : g.carries q r) : (f.comp g).carries p r := by
  have question : q.question = f.question p.question := a.2.2.2.1
  unfold carries
  rw [question_comp,← question]
  exact Readback.sends.comp (i := f.index) (j := g.index) a b

end Interpretation

variable {A B C : Family}

def Acts (f : Interpretation) (pick : A.Original → B.Original) :=
  ∀ i, f.carries (A.entry i.val) (B.entry (pick i).val)

structure Arrow (A B : Family) where
  pick : A.Original → B.Original
  valid : ∃ f, Acts f pick

namespace Arrow

@[ext] theorem ext {a b : Arrow A B} (h : a.pick = b.pick) : a = b := by
  cases a
  cases b
  cases h
  rfl

def identity (A : Family) : Arrow A A :=
  ⟨id,.intro Interpretation.identity fun i => Interpretation.ident i.property⟩

def comp (a : Arrow A B) (b : Arrow B C) : Arrow A C where
  pick := b.pick ∘ a.pick
  valid := by
    obtain ⟨f,first⟩ := a.valid
    obtain ⟨g,last⟩ := b.valid
    exact ⟨f.comp g,fun i => (first i).comp (last (a.pick i))⟩

end Arrow

instance : Category.{0} Family where
  Hom := Arrow
  id := Arrow.identity
  comp := Arrow.comp
  id_comp _ := Arrow.ext rfl
  comp_id _ := Arrow.ext rfl
  assoc _ _ _ := Arrow.ext rfl

def Offers (f : Interpretation) (B : Family) (i : A.Original) (k : Nat) :=
  Readback.images B.stage f.images f.index (A.entry i.val) (f.question (A.entry i.val).question) k

theorem possible (A B : Family) (f : Interpretation) :
    (∃ a : A ⟶ B, Acts f a.pick) ↔ ∀ i : A.Original, ∃ n j, B.entry j ∈ Offers f B i n := by
  constructor
  · rintro ⟨a,ok⟩ i
    obtain ⟨k,ready⟩ := Readback.annotated _ _ _ _ _ (ok i)
    exact ⟨k,_,ready k le_rfl⟩
  · intro each
    choose bounds choice valid using each
    have mapped (i : A.Original) : f.carries (A.entry i.val) (B.entry (choice i)) :=
      Readback.image _ _ _ _ _ (valid i)
    let pick : A.Original → B.Original := fun i => ⟨choice i,(mapped i).2.1⟩
    exact ⟨⟨pick,f,mapped⟩,mapped⟩

theorem full_iff (A B : Stage) (f : Interpretation) :
    (∃ a : Family.full A ⟶ Family.full B, Acts f a.pick) ↔
      ∀ p : A.Visit, p.observed → ∃ n,
        (Readback.images B f.images f.index p (f.question p.question) n).isEmpty = false := by
  rw [possible]
  constructor
  · intro all p h
    obtain ⟨n,q,mem⟩ := all ⟨p,h⟩
    exact ⟨n,List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem mem)⟩
  · intro each i
    obtain ⟨n,h⟩ := each i.val i.property
    obtain ⟨q,mem⟩ := List.exists_mem_of_ne_nil _ (List.isEmpty_eq_false_iff.mp h)
    exact ⟨n,q,mem⟩

#print axioms possible
#print axioms full_iff

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots
