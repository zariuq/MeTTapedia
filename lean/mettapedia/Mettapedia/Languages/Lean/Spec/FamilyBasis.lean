module

public import Mettapedia.Languages.Lean.Spec.RecursorEquations
public import Mettapedia.Languages.Lean.Spec.Versions.FamilyPositions

/-!
# An admission criterion on the data of an inductive declaration

The declared policy and earlier container permissions determine a
feature record for the major family of every equation. With formation
and layout checked, no separate validation of the generated recursor
types, the index coverage or the computation equations is necessary.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.FamilyBasis

open Revision Block
open Revision.Layout (Permissions Formation Resident Verified Request)
open ConstructorStage (Data)
open _root_.Lean (Name)

variable {u t : Theory} {r : Request} {p : AxiomPolicy}
    {index : Permissions} {i : Nat} {ty : InductiveType}

theorem inherited (shape : Request.Matches .v438 r) (flat : r.d.norig = r.d.ntypes) :
    r.Inherited index := by
  obtain ⟨a,rest,source,_⟩ := shape.2
  refine ⟨a,rest,source,?_⟩
  intro t f hit c found
  have inside : t ∈ r.d.types := (List.of_mem_zip hit).1
  have prior : t ∈ r.d.types.take r.d.norig := by
    rwa [flat,InductDecl.ntypes,List.take_length]
  rw [InductDecl.container_of_take prior] at found
  cases found

theorem positioned (shape : Request.Matches .v438 r) (distinct : (r.records.map ConstInfo.name).Nodup)
    (copies : r.Inherited index)
    (stage : Data u r) (present : r.d.types[i]? = some ty) :
    (r.extend index (Recursors.majorName r.d i)).isSome := by
  obtain ⟨a,rest,source,valid,_⟩ := shape.2
  have hit := (List.getElem?_eq_some_iff.mp present).choose
  have bound : i < (a::rest).length := by rw [← valid.length]; exact hit
  have flag := List.getElem?_eq_getElem bound
  cases kind : r.d.containerOf i with
  | none =>
    have actual := FamilyPositions.lookup shape distinct source present
      (stage.public_index present kind) flag
    rw [Recursors.majorName,kind,InductDecl.typeName,present,Option.map_some,Option.getD_some,
      Request.extend,actual]
    rfl
  | some C =>
    obtain ⟨b,more,same,agree⟩ := copies
    cases Option.some.inj (source.symm.trans same)
    have pair : (ty,(a::rest)[i]) ∈ r.d.types.zip (a::rest) := by
      have yes : i < (r.d.types.zip (a::rest)).length := by rw [List.length_zip]; omega
      have mem := List.getElem_mem yes
      rw [List.getElem_zip,(List.getElem?_eq_some_iff.mp present).2] at mem
      exact mem
    have place : ty.container = some C := by
      simpa only [InductDecl.containerOf,present,Option.bind_some] using kind
    obtain ⟨old,found,_⟩ := agree _ _ pair _ place
    rw [Recursors.majorName,kind,Request.extend,found]
    cases r.lookup C.name <;> rfl

theorem coverage (shape : Request.Matches .v438 r) (distinct : (r.records.map ConstInfo.name).Nodup)
    (copies : r.Inherited index) (stage : Data u r) : r.known (r.extend index) := by
  obtain ⟨a,rest,source,_⟩ := shape.2
  rw [Request.known,List.all_eq_true]
  intro item hit
  unfold Request.tagged at hit
  rw [source] at hit
  change item ∈ (Recursors.declared a).tagged r.d r.isUnsafe at hit
  unfold Recursors.Policy.tagged at hit
  split at hit
  · obtain ⟨⟨⟨j,c⟩,m⟩,cons,rfl⟩ := List.mem_map.mp hit
    have entry := List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp cons)
    obtain ⟨_,atType,_⟩ := InductDecl.mem_ctors.mp entry
    exact positioned shape distinct copies stage atType
  · cases hit

/-- All premises mention input data or the earlier theory. The
type-former phase uses its own temporary context. -/
structure Basis (p : AxiomPolicy) (t : Theory) (r : Request) : Prop where
  shape : Request.Matches .v438 r
  copies : r.Inherited t.index
  permitted : r.isUnsafe = true → p.allowUnsafe = true
  fresh : ∀ ci ∈ r.records, t.env.lookup ci.name = none
  distinct : (r.records.map ConstInfo.name).Nodup
  reserved : ∀ ci ∈ r.records, isQuotFamily ci.name = false
  formed : Formation .v438 (familyJ t r.safety) (Available t r.safety)
    (familyJ (t.append (typeInfos r.d r.isUnsafe)) r.safety) r.d r.isUnsafe
  laid : LaidOut (Available t r.safety) r.d

theorem of_family (block : Family p t r) : Basis p t r :=
  ⟨block.shape,block.inherited,block.permitted,block.fresh,block.distinct,
    block.reserved,block.formed,block.laid⟩

theorem Basis.family (inputs : Basis p t r) (ok : t.Valid) : Family p t r := by
  have stage := RecursorFormation.stage ok.hidden ok.active inputs.shape inputs.fresh
    inputs.distinct inputs.formed
  have all := coverage inputs.shape inputs.distinct inputs.copies stage
  exact RecursorFormation.revised ok inputs.shape inputs.copies all inputs.permitted
    inputs.fresh inputs.distinct inputs.reserved inputs.formed inputs.laid

theorem exact_criterion (ok : t.Valid) :
    Basis p t r ↔ Family p t r ∧ ∀ df ∈ r.computations, Theory.RuleTyped (signature t r) df :=
  ⟨fun h => ⟨h.family ok,RecursorEquations.revised ok (h.family ok)⟩,fun h => of_family h.1⟩

theorem Basis.step (inputs : Basis p t r) (ok : t.Valid) : Step p t (addFamily t r) :=
  .inductiveBlock (inputs.family ok) (RecursorEquations.revised ok (inputs.family ok))

theorem Basis.history (inputs : Basis p t r) (history : History p t) :
    History p (addFamily t r) :=
  .step history (inputs.step history.valid)

end Mettapedia.Languages.Lean.Spec.FamilyBasis
