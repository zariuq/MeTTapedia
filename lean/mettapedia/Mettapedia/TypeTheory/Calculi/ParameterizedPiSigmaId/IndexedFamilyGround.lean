module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyAssembly
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyReduction

/-!
# Ground evidence in a declared family

A proof word cites constructors and supplies an ordered list of
arguments for each. The indices are recovered from the telescopes.
The ground fragment below admits natural data and arbitrary direct
recursive children. A family can have other constructors; using
one of them requires an interpretation for its other fields.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Declaration.IndexedFamily.IndexedSource

open Paths

namespace Ground

variable {p n count : ℕ} {axes : List (Axis p)} {roles : Roles p}
    {Γ : Context p n} (b : Base.{0} p) (d : Rows roles axes count)

abbrev Keys (b : Base.{0} p) (axes : List (Axis p)) := Indices b axes
abbrev Tree (i : Indices b axes) := (Rows.family d).polynomial.Fix b i

mutual
  inductive Witness : Indices b axes → Type
    | cite (tag : Fin count) {i : Indices b axes}
        (fields : Supply (d tag) (available roles b) i) : Witness i

  inductive Supply : {n : ℕ} → {Γ : Context p n} → (r : Row axes Γ) →
      Values b Γ → Indices b axes → Type
    | finish {n : ℕ} {Γ : Context p n} {e : Values b Γ} (t : Target Γ axes) :
        Supply (.endAt t) e (t.run e)
    | number {n : ℕ} {Γ : Context p n} {e : Values b Γ}
        {r : Row axes (push Γ .number)} {i : Indices b axes} (x : ℕ)
        (rest : Supply r (extendValues (k := .number) e ⟨x⟩) i) :
        Supply (.bind (.plain .nat) r) e i
    | child {n : ℕ} {Γ : Context p n} {e : Values b Γ}
        {r : Row axes (push Γ .other)} {i : Indices b axes} {t : Target Γ axes}
        (w : Witness (t.run e)) (rest : Supply r (extendValues (k := .other) e PUnit.unit) i) :
        Supply (.bind (.recursive t) r) e i
end

abbrev Args (r : Row axes Γ) (e : Values b Γ) (i : Indices b axes) :=
  {v // (r.direct b (Tree b d) e).expose v = i}

variable {b d} {i : Indices b axes} {r : Row axes Γ} {e : Values b Γ}

mutual
  noncomputable def Witness.tree : {j : Indices b axes} → Witness b d j → Tree b d j
    | _,.cite tag fields => Rows.tree b d _ ⟨tag,fields.inputs⟩

  noncomputable def Supply.inputs : {n : ℕ} → {Γ : Context p n} → {r : Row axes Γ} →
      {e : Values b Γ} → {j : Indices b axes} → Supply b d r e j → Args b d r e j
    | _,_,_,_,_,.finish _ => ⟨PUnit.unit,rfl⟩
    | _,_,_,_,_,.number x t =>
      ⟨⟨(⟨x⟩ : ULift.{0} ℕ),t.inputs.val⟩,t.inputs.property⟩
    | _,_,_,_,_,.child w t =>
      ⟨⟨w.tree,t.inputs.val⟩,t.inputs.property⟩
end

abbrev Raw := Tm Nat 0

mutual
  def Witness.term (label : Fin count → DeclName) : {j : Indices b axes} → Witness b d j → Raw
    | _,.cite tag fields => applyArgs (.const (label tag)) (fields.terms label)

  def Supply.terms (label : Fin count → DeclName) : {n : ℕ} → {Γ : Context p n} →
      {r : Row axes Γ} → {e : Values b Γ} → {j : Indices b axes} → Supply b d r e j → List Raw
    | _,_,_,_,_,.finish _ => []
    | _,_,_,_,_,.number x t => ProductRecursion.numeral x :: t.terms label
    | _,_,_,_,_,.child w t => w.term label :: t.terms label
end

theorem Witness.tree_injective (w : Witness b d i) :
    ∀ v, w.tree = v.tree → w = v := by
  refine Witness.rec
    (motive_1 := fun i w => ∀ v : Witness b d i, w.tree = v.tree → w = v)
    (motive_2 := fun r e i l => ∀ k : Supply b d r e i, l.inputs = k.inputs → l = k)
    ?_ ?_ ?_ ?_ w
  · intro tag j fields ih v h
    cases v with
    | cite t other =>
      rw [Witness.tree,Witness.tree] at h
      have eq := (Rows.tree b d j).injective h
      obtain ⟨rfl,same⟩ := Sigma.mk.inj eq
      exact congrArg (Witness.cite _) (ih other (eq_of_heq same))
  · intro _ _ _ _ k _
    cases k
    rfl
  · intro _ _ _ _ _ x rest ih k h
    cases k with
    | number y more =>
      have same := congrArg Subtype.val h
      rw [Supply.inputs,Supply.inputs] at same
      obtain ⟨a,t⟩ := Sigma.mk.inj same
      have : x = y := congrArg ULift.down a
      subst y
      exact congrArg (Supply.number x) (ih more (Subtype.ext (eq_of_heq t)))
  · intro _ _ _ _ _ _ x rest head tail k h
    cases k with
    | child y more =>
      have same := congrArg Subtype.val h
      rw [Supply.inputs,Supply.inputs] at same
      obtain ⟨a,t⟩ := Sigma.mk.inj same
      exact congrArg₂ Supply.child (head y a) (tail more (Subtype.ext (eq_of_heq t)))

noncomputable def Witness.member (w : Witness b d i) :=
  (Rows.carrier d b i).value w.tree

theorem Witness.at_index (w : Witness b d i) (j : Indices b axes) :
    w.member ∈ (Rows.carrier d b j).carrier ↔ i = j :=
  Rows.index_iff d w.tree j

theorem Witness.material_injective (w v : Witness b d i) : w.member = v.member ↔ w = v := by
  constructor
  · intro h
    exact w.tree_injective v ((Rows.carrier d b i).value_injective h)
  · rintro rfl; rfl

theorem Witness.keeps_term (w v : Witness b d i) (label : Fin count → DeclName)
    (same : w.member = v.member) : w.term label = v.term label :=
  congrArg (Witness.term label) ((w.material_injective v).mp same)

def vector (b : Base.{0} 0) : {as : List (Axis 0)} → Indices b as → List ℕ
  | [],_ => []
  | .number::_,t => t.1.down :: vector b t.2
  | .item i::_,_ | .sequence i::_,_ => i.elim0

theorem vector_injective {axes : List (Axis 0)} (b : Base.{0} 0) :
    Function.Injective (vector b (as := axes)) := by
  induction axes with
  | nil => exact fun _ _ _ => rfl
  | cons a as ih =>
    cases a with
    | item i | sequence i => exact i.elim0
    | number =>
      intro x y h
      rw [vector,vector] at h
      obtain ⟨l,r⟩ := List.cons.inj h
      exact congrArg₂ (fun i j => (⟨⟨i⟩,j⟩ : Indices b (.number::as))) l (ih r)

end Ground
end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Declaration.IndexedFamily.IndexedSource
