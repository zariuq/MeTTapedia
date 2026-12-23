module

public import Mettapedia.Languages.MeTTa.Relay.MaterialFormation
public import Mettapedia.TypeTheory.IndexedPolynomialRecoding

/-!
# The list declaration as a basis for later indices

Read the two actual telescopes. Compare their generated shapes and
positions with the existing list polynomial. The resulting equivalence
transports a member into a length and its position graph, not an
identity between those two material encodings.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.MaterialList

open Mettapedia.TypeTheory
open Calculi.ParameterizedPiSigmaId.Presentation
open Declaration.IndexedFamily Paths IndexedSource
open MaterialSets.Hypersets MaterialFormation
open IndexedPolynomial

def source : InductionArticle.Article :=
  ⟨`List,1,.pi (.head 0) (.head 0),[
    ⟨`nil,.pi (.head 0) (.app (.const `List) (.var 0)),[]⟩,
    ⟨`cons,.pi (.head 0) (.pi (.var 0)
      (.pi (.app (.const `List) (.var 1)) (.app (.const `List) (.var 2)))),[.data,.child]⟩]⟩

def header : Header 1 :=
  ⟨.bind (.head 0) .endAt,fun _ => none,.sort 0⟩

def declaration : Rows header.roles [] 2
  | ⟨0,_⟩ => .endAt .done
  | ⟨1,_⟩ => .bind (.plain (.parameter (Γ := header.roles.context) 0 0 rfl)) (.bind (.recursive .done) (.endAt .done))

def compiled : Compiled source where
  inputs := header
  rows := declaration
  checked := by
    simp [InductionArticle.verify,source,InductionArticle.arity,absent,InductionArticle.checkRow,
      InductionArticle.agrees,fields,scan,terminal,full,uniform,spine]
  header := by
    apply written_kind.mpr
    refine ⟨Block.read_iff.mpr ⟨?_,?_⟩,rfl⟩
    · intro i j h; contradiction
    · intro i; change Fin 1 at i; fin_cases i; rfl
  recovered := by
    intro i
    apply written_roundtrip
    · change Fin 2 at i; fin_cases i <;> decide
    · change Fin 2 at i; fin_cases i <;> unfold Permitted <;> decide
    · change Fin 2 at i; fin_cases i <;> rfl
  positions := by intro i; change Fin 2 at i; fin_cases i <;> rfl

theorem accepted : compile source = some compiled := complete compiled

universe u

noncomputable section

variable {A : Type u} (D : PresentedType A)

def input : Base.{u} 1 := .plain (fun _ => ⟨A,D⟩) Catalogue.finite

abbrev fields := Rows.family.{u} compiled.rows
abbrev Tree := compiled.Tree (input D) PUnit.unit
abbrev Vertex := fields.Node (input D) PUnit.unit

def first : Case source := ⟨0,by decide⟩
def second : Case source := ⟨1,by decide⟩

def nilNode : Vertex D := ⟨first,PUnit.unit,rfl⟩

def consNode (x : A) : Vertex D :=
  ⟨second,(⟨x,.unit,.unit⟩ : Σ _ : A, Σ _ : PUnit.{u+1}, PUnit.{u+1}),rfl⟩

def shape : ListExample.Shape A → Vertex D
  | .nil => nilNode D
  | .cons x => consNode D x

def inspect : Vertex D → ListExample.Shape A
  | ⟨⟨0,_⟩,_,_⟩ => .nil
  | ⟨⟨1,_⟩,a,_⟩ => .cons (show (Σ _ : A, Σ _ : PUnit.{u+1}, PUnit.{u+1}) from a).1

def shapes : ListExample.Shape A ≃ Vertex D where
  toFun := shape D
  invFun := inspect D
  left_inv x := by cases x <;> rfl
  right_inv x := by
    obtain ⟨i,a,h⟩ := x
    change Fin 2 at i
    fin_cases i <;> rfl

def tailSlot (x : A) : fields.polynomial.Position (consNode D x) :=
  Sum.inr (Sum.inl PUnit.unit : PUnit.{u+1} ⊕ PEmpty.{u+1})

def recoding : Recoding (ListExample.polynomial A) fields.polynomial where
  context _ := input D
  index _ _ := .unit
  shapes _ _ := shapes D
  positions := by
    intro b i l
    cases b; cases i
    change ListExample.Shape A at l
    cases l with
    | nil =>
      exact ⟨(fun z => nomatch z),fun z => PEmpty.elim z,
             (fun z => nomatch z),fun z => PEmpty.elim z⟩
    | cons x =>
      refine ⟨fun _ => tailSlot D x,fun _ => ListExample.One.star,
              fun z => ?_,fun z => ?_⟩
      · change ListExample.One at z
        cases z; rfl
      · change PEmpty.{u+1} ⊕ PUnit.{u+1} ⊕ PEmpty.{u+1} at z
        rcases z with z | (z|z)
        · exact PEmpty.elim z
        · rfl
        · exact PEmpty.elim z
  next := by
    intro b i l j
    rfl

def trees : List A ≃ Tree D :=
  (ListExample.equivList A).symm.trans ((recoding D).equivalence .star .star)

def empty : Tree D := fields.construct (nilNode D) PUnit.unit

def prepend (x : A) (l : Tree D) : Tree D :=
  fields.construct (consNode D x) (PUnit.unit,ULift.up l,PUnit.unit)

theorem trees_nil : trees D [] = empty D := by
  obtain ⟨ys,h,_⟩ := (recoding D).preserves_address
    (x := .star) (i := .star) .nil ListExample.nilChildren
  refine h.trans ?_
  unfold empty Field.Family.construct
  congr 1
  funext i
  exact PEmpty.elim i

theorem trees_cons (x : A) (xs : List A) : trees D (x :: xs) = prepend D x (trees D xs) := by
  obtain ⟨ys,h,address⟩ := (recoding D).preserves_address
    (x := .star) (i := .star) (.cons x) (ListExample.consChildren (ListExample.ofList xs))
  refine h.trans ?_
  unfold prepend Field.Family.construct
  congr 1
  funext i
  change PEmpty.{u+1} ⊕ PUnit.{u+1} ⊕ PEmpty.{u+1} at i
  rcases i with a | (a|a)
  · exact PEmpty.elim a
  · exact address .star
  · exact PEmpty.elim a

def model := compiled.model (input D) PUnit.unit

/-- Two presentations of the same list. Only the one on the left
is the constructor tree of the checked declaration. -/
def asIndex : {x // x ∈ (model D).carrier} ≃ {x // x ∈ D.lists.carrier} :=
  (model D).decode.trans ((trees D).symm.trans D.lists.decode.symm)

theorem asIndex_val (xs : List A) :
    (asIndex D ((model D).decode.symm (trees D xs))).val =
      HSet.kpair (NaturalOrdinalModel.ordinal xs.length) (D.positions xs) := by
  have same := (model D).decode.apply_symm_apply (trees D xs)
  have read := (congrArg (trees D).symm same).trans ((trees D).symm_apply_apply xs)
  exact (congrArg D.lists.value read).trans (D.lists_value xs)

theorem position (xs : List A) (i : ℕ) (x : A) :
    HSet.kpair (NaturalOrdinalModel.ordinal i) (D.value x) ∈
      HSet.snd (asIndex D ((model D).decode.symm (trees D xs))).val ↔
      xs[i]? = some x := by
  rw [asIndex_val,HSet.snd_kpair,D.position_iff]

end

end Mettapedia.Languages.MeTTa.Relay.MaterialList
