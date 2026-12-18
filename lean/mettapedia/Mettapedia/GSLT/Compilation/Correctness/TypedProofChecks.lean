module

public import Mettapedia.GSLT.Compilation.Correctness.TypedProofMaps

/-!
# Reading a typed proof occurrence and comparing its image

A finite free-variable context denotes first-match lookup. To compare
two such contexts after a change of sorts it suffices to inspect the
names on either side. The test respects order when an entry is
shadowed. An occurrence selects one of the checked formations of
the supplied proof. The map test inspects every assignment and all
ordered subtrees.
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

abbrev Context := List (String × TypeExpr)

def free (xs : Context) : FreeTypeContext := fun x => xs.lookup x

structure Record (A : Stage) where
  context : Context
  data : A.Visit
  states : data.question.free = free context
  valid : data.observed

namespace Record

variable {A B : Stage}

def same (f : Interpretation) (xs ys : Context) :=
  (xs ++ ys).all fun p => ys.lookup p.1 == (xs.lookup p.1).map (mapTypeExpr f.types)

theorem same_iff (f : Interpretation) (xs ys : Context) :
    same f xs ys ↔ free ys = FreeTypeContext.map f.types (free xs) := by
  constructor
  · intro test
    funext x
    by_cases mentioned : x ∈ (xs ++ ys).map Prod.fst
    · obtain ⟨p,h,rfl⟩ := List.mem_map.mp mentioned
      exact beq_iff_eq.mp (List.all_eq_true.mp test p h)
    · have missing (p : String × TypeExpr) (present : p ∈ xs ++ ys) : x != p.1 :=
        bne_iff_ne.mpr fun eq => mentioned (List.mem_map.mpr ⟨_,present,eq.symm⟩)
      simp only [free,FreeTypeContext.map,List.lookup_eq_none_iff.mpr
        (fun p h => missing _ (List.mem_append_left ys (h : p ∈ xs))),
        List.lookup_eq_none_iff.mpr (fun p h => missing _ (List.mem_append_right xs (h : p ∈ ys))),
        Option.map_none]
  · intro eq
    exact List.all_eq_true.mpr (fun p _ => beq_iff_eq.mpr (congrFun eq p.1))

def question (f : Interpretation) (p : Record A) (q : Record B) :=
  same f p.context q.context &&
  q.data.question.ambient == FormationImages.types f.types p.data.question.ambient &&
  q.data.question.input == mapTypeExpr f.types p.data.question.input &&
  q.data.question.output == mapTypeExpr f.types p.data.question.output

theorem question_iff (f : Interpretation) (p : Record A) (q : Record B) :
    question f p q ↔ q.data.question = f.question p.data.question := by
  simp only [question,Bool.and_eq_true,beq_iff_eq,same_iff,← p.states,← q.states]
  have fields (u v : Judgment) :
      (((u.free = v.free ∧ u.ambient = v.ambient) ∧ u.input = v.input) ∧
        u.output = v.output) ↔ u = v := by
    cases u
    cases v
    simp [and_assoc]
  exact fields q.data.question (f.question p.data.question)

def check (f : Interpretation) (p : Record A) (q : Record B) : Bool :=
  Readback.related f.images f.index p.data.proof q.data.proof &&
  question f p q && q.data.before == term f.images p.data.before &&
    q.data.after == term f.images p.data.after

theorem check_iff (f : Interpretation) (p : Record A) (q : Record B) :
    check f p q ↔ f.carries p.data q.data := by
  simp only [check,Interpretation.carries,Readback.sends,Bool.and_eq_true,
    Readback.related_iff,question_iff,beq_iff_eq,p.valid,q.valid,true_and,and_assoc]

structure Request where
  context : Context
  ambient : List TypeExpr
  input : TypeExpr
  output : TypeExpr
  before : Pattern
  proof : Witness
  after : Pattern

namespace Request

variable (request : Request)

def judgment : Judgment :=
  Judgment.mk (free request.context) request.ambient request.input request.output

def issue (A : Stage) (n : Nat) : List (Record A) :=
  (A.recover request.judgment request.before request.proof request.after n).attach.map fun p =>
    let ok := A.recovered request.judgment request.before request.proof request.after n p.val p.property
    Record.mk request.context p.val (congrArg Judgment.free ok.1) ok.2.2.2.2

def names (p : Record A) :=
  request.context = p.context ∧ p.data.question = request.judgment ∧
    p.data.before = request.before ∧ p.data.proof = request.proof ∧ p.data.after = request.after

theorem admitted (p : Record A) :
    (∃ n, p ∈ request.issue A n) ↔ request.names p := by
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp h
    obtain ⟨q,x,w,y,_⟩ := A.recovered _ _ _ _ _ r.val r.property
    exact ⟨rfl,q,x,w,y⟩
  · rintro ⟨c,q,x,w,y⟩
    obtain ⟨n,known⟩ := A.supplied _ _ _ _ p.data ⟨q,x,w,y,p.valid⟩
    refine ⟨n,List.mem_map.mpr ⟨⟨p.data,known _ le_rfl⟩,List.mem_attach _ _,?_⟩⟩
    obtain ⟨ctx,d,h,ok⟩ := p
    dsimp only at c
    subst ctx
    rfl

end Request

#print axioms same_iff
#print axioms check_iff
#print axioms Request.admitted

end Record
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots
