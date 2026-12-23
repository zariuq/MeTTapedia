module

public import Mettapedia.Languages.MeTTa.Relay.MaterialList
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyAssembly

/-!
# An occurrence proof at an element and a list

The recursive occurrence skips the head and keeps the selected
element fixed. Its index contains the actual tail, not its length.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.MaterialOccurrence

open Mettapedia.TypeTheory
open Calculi.ParameterizedPiSigmaId.Presentation
open Declaration.IndexedFamily Paths IndexedSource
open MaterialSets.Hypersets MaterialFormation IndexedPolynomial

def header : Header 1 :=
  ⟨.bind (.head 0) .endAt,fun _ => none,
    .more (.item 0 0 rfl) (.more (.sequence 1 0 rfl) (.sort 0))⟩

def axes : List (Axis 1) := [.item 0,.sequence 0]

def listAt {n : ℕ} (a : Fin n) : IndexedSource.Term n := .app (.const `List) (.var a)
def put {n : ℕ} (a x xs : Fin n) : IndexedSource.Term n :=
  .app (.app (.app (.const `cons) (.var a)) (.var x)) (.var xs)
def occurs {n : ℕ} (a x : Fin n) (xs : IndexedSource.Term n) : IndexedSource.Term n :=
  .app (.app (.app (.const `Occurs) (.var a)) (.var x)) xs

def source : InductionArticle.Article :=
  ⟨`Occurs,1,.pi (.head 0) (.pi (.var 0) (.pi (listAt 1) (.head 0))),[
    ⟨`«first-at», .pi (.head 0) (.pi (.var 0) (.pi (listAt 1)
      (occurs 2 1 (put 2 1 0)))),[.data,.data]⟩,
    ⟨`«past-one», .pi (.head 0) (.pi (.var 0) (.pi (.var 1) (.pi (listAt 2)
      (.pi (occurs 3 2 (.var 0)) (occurs 4 3 (put 4 2 1)))))),[.data,.data,.data,.child]⟩]⟩

theorem structural : InductionArticle.verify source = true := by
  simp [InductionArticle.verify,source,InductionArticle.arity,absent,InductionArticle.checkRow,
      InductionArticle.agrees,fields,scan,terminal,full,uniform,spine,listAt,put,occurs]

abbrev bindX := push header.roles.context (.element 0)
abbrev bindY := push bindX (.element 0)
abbrev afterX := push bindX (.sequence 0)
abbrev afterY := push bindY (.sequence 0)

def atRow {n} {Γ : Context 1 n} (x : Access Γ (.element 0)) (xs : Sequence Γ 0) :
    Target Γ axes :=
  .next (a := .item 0) x (.next (a := .sequence 0) xs .done)

def front : Row axes header.roles.context :=
  .bind (.plain (.parameter (Γ := header.roles.context) 0 0 rfl))
     (.bind (.plain (.sequence (Γ := bindX) 1 0 rfl))
       (.endAt (atRow (Γ := afterX) (.localAt 1)
          (.cons (.localAt 2) (.localAt 1) (.variableAt (.localAt 0))))))

def skip : Row axes header.roles.context :=
  .bind (.plain (.parameter (Γ := header.roles.context) 0 0 rfl))
    (.bind (.plain (.parameter (Γ := bindX) 1 0 rfl))
      (.bind (.plain (.sequence (Γ := bindY) 2 0 rfl))
        (.bind (.recursive (atRow (Γ := afterY) (.localAt 2) (.variableAt (.localAt 0))))
          (.endAt (atRow (Γ := push afterY .other) (.localAt 3)
             (.cons (.localAt 4) (.localAt 2) (.variableAt (.localAt 1))))))))

def declarations : Rows header.roles axes 2
  | ⟨0,_⟩ => front
  | ⟨1,_⟩ => skip

def compiled : Compiled source where
  inputs := header
  rows := declarations
  checked := structural
  header := by
    apply written_kind.mpr
    refine ⟨Block.read_iff.mpr ⟨?_,?_⟩,rfl⟩
    · intro i j h; contradiction
    · intro i; change Fin 1 at i; fin_cases i; rfl
  recovered := by
    intro i
    apply written_roundtrip
    · change Fin 2 at i; fin_cases i <;>
        simp [declarations,front,skip,Row.fresh,Argument.fresh,Domain.raw,absent,source]
    · change Fin 2 at i; fin_cases i <;> unfold Permitted <;> decide
    · change Fin 2 at i; fin_cases i <;> rfl
  positions := by intro i; change Fin 2 at i; fin_cases i <;> rfl

theorem accepted : compile source = some compiled := complete compiled

noncomputable section

universe u

variable {A : Type u} (D : PresentedType A)
open MaterialList (input)

abbrev Key := Indices (input D) axes
def key (x : A) (xs : List A) : Key D := ⟨x,xs,.unit⟩
abbrev Tree (x : A) (xs : List A) := compiled.Tree (input D) (key D x xs)
abbrev DataAt (x : A) (xs : List A) :=
  Rows.Supplied (input D) compiled.rows (key D x xs)

inductive Layer : A → List A → Type u
  | here (x xs) : Layer x (x::xs)
  | later (x y xs) (q : Tree D x xs) : Layer x (y::xs)

def first : Case source := ⟨0,by decide⟩
def second : Case source := ⟨1,by decide⟩

abbrev Front (A : Type u) := Σ _ : A, Σ _ : List A, PUnit.{u+1}
abbrev Past := Σ x : A, Σ _ : A, Σ xs : List A, Σ _ : Tree D x xs, PUnit.{u+1}

def pack : {x : A} → {xs : List A} → Layer D x xs → DataAt D x xs
  | _,_,.here x xs => ⟨first,⟨(⟨x,xs,.unit⟩ : Front A),rfl⟩⟩
  | _,_,.later x y xs q => ⟨second,⟨(⟨x,y,xs,q,.unit⟩ : Past D),rfl⟩⟩

theorem key_eq {x y : A} {xs ys : List A} :
    key D x xs = key D y ys ↔ x = y ∧ xs = ys := by
  constructor
  · intro e
    exact ⟨congrArg (fun z : Key D => z.1) e,congrArg (fun z : Key D => z.2.1) e⟩
  · rintro ⟨rfl,rfl⟩; rfl

variable {x : A} {xs : List A}

def unpack (q : DataAt D x xs) : Layer D x xs := by
  rcases q with ⟨tag,a,h⟩
  change Fin 2 at tag
  rcases tag with ⟨_|(_|n),ok⟩
  · change Front A at a
    obtain ⟨y,ys,_⟩ := a
    change key D y (y::ys) = key D x xs at h
    obtain ⟨rfl,rfl⟩ := (key_eq D).mp h
    exact .here _ _
  · change Past D at a
    obtain ⟨z,y,ys,p,_⟩ := a
    change key D z (y::ys) = key D x xs at h
    obtain ⟨rfl,rfl⟩ := (key_eq D).mp h
    exact .later _ _ _ p
  · omega

theorem unpack_pack (l : Layer D x xs) : unpack D (pack D l) = l := by
  cases l <;> rfl

theorem pack_unpack (q : DataAt D x xs) : pack D (unpack D q) = q := by
  rcases q with ⟨tag,a,h⟩
  change Fin 2 at tag
  rcases tag with ⟨_|(_|n),ok⟩
  · change Front A at a
    obtain ⟨y,ys,_⟩ := a
    change key D y (y::ys) = key D x xs at h
    obtain ⟨rfl,rfl⟩ := (key_eq D).mp h
    rfl
  · change Past D at a
    obtain ⟨z,y,ys,p,_⟩ := a
    change key D z (y::ys) = key D x xs at h
    obtain ⟨rfl,rfl⟩ := (key_eq D).mp h
    rfl
  · omega

def layer (x : A) (xs : List A) : Tree D x xs ≃ Layer D x xs :=
  (Rows.tree (input D) compiled.rows (key D x xs)).symm.trans
    ⟨unpack D,pack D,pack_unpack D,unpack_pack D⟩

def Position (x : A) (xs : List A) := {i : ℕ // xs[i]? = some x}

variable {y : A}

def locate (tail : Tree D x xs ≃ Position x xs) :
    Layer D x (y::xs) → Position x (y::xs)
  | .here _ _ => ⟨0,rfl⟩
  | .later _ _ _ a => ⟨(tail a).val + 1,(tail a).property⟩

def rebuild (tail : Tree D x xs ≃ Position x xs) :
    Position x (y::xs) → Layer D x (y::xs)
  | ⟨0,h⟩ => (Option.some.inj (show some y = some x from h)) ▸ Layer.here y xs
  | ⟨i+1,h⟩ => .later x y xs (tail.symm ⟨i,h⟩)

def move (tail : Tree D x xs ≃ Position x xs) :
    Layer D x (y::xs) ≃ Position x (y::xs) where
  toFun := locate D tail
  invFun := rebuild D tail
  left_inv a := by
    cases a with
    | here => rfl
    | later z w a =>
      change Layer.later x y xs (tail.symm (tail a)) = _
      rw [Equiv.symm_apply_apply]
  right_inv i := by
    rcases i with ⟨_|i,h⟩
    · obtain rfl := Option.some.inj (show some y = some x from h)
      rfl
    · change locate D tail (Layer.later x y xs (tail.symm ⟨i,h⟩)) = _
      apply Subtype.ext
      exact congrArg (fun q : Position x xs => q.val+1) (tail.apply_symm_apply ⟨i,h⟩)

def occurrence (x : A) : (xs : List A) → Tree D x xs ≃ Position x xs
  | [] => (layer D x []).trans {
      toFun := fun h => nomatch h
      invFun := fun q => (by have := q.property; simp at this)
      left_inv := fun h => nomatch h
      right_inv := fun q => (by have := q.property; simp at this) }
  | y :: xs => (layer D x _).trans (move D (occurrence x xs))

def here (x : A) (xs : List A) : Tree D x (x :: xs) :=
  (layer D x _).symm (.here x xs)

def later (y : A) (p : Tree D x xs) : Tree D x (y :: xs) :=
  (layer D x _).symm (.later x y xs p)

theorem position_here (x : A) (xs : List A) :
    (occurrence D x (x::xs) (here D x xs)).val = 0 := by
  rw [occurrence,here,Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

theorem position_later (y : A) (p : Tree D x xs) :
    (occurrence D x (y::xs) (later D y p)).val = (occurrence D x xs p).val + 1 := by
  rw [occurrence,later,Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

def model (x : A) (xs : List A) := compiled.model (input D) (key D x xs)

abbrev Member (x : A) (xs : List A) := {z // z ∈ (model D x xs).carrier}

def positions (x : A) (xs : List A) : Member D x xs ≃ Position x xs :=
  (model D x xs).decode.trans (occurrence D x xs)

open NaturalOrdinalModel (ordinal)

/-- Address the list independently of its constructor coding. -/
def graphPositions (x : A) (xs : List A) : Member D x xs ≃
    {i : ℕ // HSet.kpair (ordinal i) (D.value x) ∈ D.positions xs} :=
  (positions D x xs).trans (Equiv.subtypeEquivRight fun i => (D.position_iff xs i x).symm)

theorem represented (x : A) (xs : List A) :
    (∃ z, z ∈ (model D x xs).carrier) ↔ x ∈ xs := by
  rw [List.mem_iff_getElem?]
  exact ⟨fun ⟨z,h⟩ => ⟨_,(positions D x xs ⟨z,h⟩).property⟩,
         fun ⟨i,h⟩ => ⟨_,((positions D x xs).symm ⟨i,h⟩).property⟩⟩

/-- The selected element can survive a revision even when the proof
cannot be used *at the new type* without rebuilding it. -/
theorem valid_at (a : Member D x xs) (y : A) (ys : List A) :
    a.val ∈ (model D y ys).carrier ↔ x = y ∧ xs = ys := by
  have law := compiled.membership ((model D x xs).decode a) (key D y ys)
  exact (by
    change (model D x xs).value ((model D x xs).decode a) ∈ (model D y ys).carrier ↔
      key D x xs = key D y ys at law
    rw [PresentedType.value_decode,key_eq] at law
    exact law)

theorem duplicate (x : A) (xs : List A) :
    ∃ a b : Member D x (x::x::xs), a.val ≠ b.val ∧
      (positions D x _ a).val = 0 ∧ (positions D x _ b).val = 1 ∧
      b.val ∉ (model D x (x::xs)).carrier ∧ Nonempty (Member D x (x::xs)) := by
  let address := positions D x (x::x::xs)
  let a := address.symm ⟨0,rfl⟩
  let b := address.symm ⟨1,rfl⟩
  have l : (address a).val = 0 := congrArg Subtype.val (address.apply_symm_apply _)
  have r : (address b).val = 1 := congrArg Subtype.val (address.apply_symm_apply _)
  refine ⟨a,b,?_,l,r,?_,⟨(positions D x (x::xs)).symm ⟨0,rfl⟩⟩⟩
  · intro h
    have := congrArg (fun z => (address z).val) (Subtype.ext h : a = b)
    exact Nat.zero_ne_one (l.symm.trans (this.trans r))
  · intro h
    have := congrArg List.length ((valid_at D b _ _).mp h).2
    simp at this

end

end Mettapedia.Languages.MeTTa.Relay.MaterialOccurrence
