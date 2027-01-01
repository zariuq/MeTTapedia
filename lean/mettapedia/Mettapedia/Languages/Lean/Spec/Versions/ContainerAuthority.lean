module

public import Mettapedia.Languages.Lean.Spec.Versions.PublishedNames

/-!
# Where the names of copied constructors come from

The two formation policies check a container application at different
stages. Both take its head and the ordered constructor names from a
previous declaration. Freshness excludes these exact names from the
public directory of the new declaration, including its extra recursors.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision
namespace ContainerAuthority

open _root_.Lean (Name DefinitionSafety)
open Block Layout

variable {v : Revision} {d : InductDecl} {t : Theory} {r : Request}
    {J JT : Judgment} {old : InductDecl → Prop}
    {E : Env} {eqs : Equation → Prop} {s : DefinitionSafety} {index : Permissions}
    {ty : InductiveType} {C : Container} {n : Name} {j i : Nat}
    {c : Constructor} {policy : AxiomPolicy}

/-- The application need not be typable until the public type
formers have been installed. The supplier is earlier in either case. -/
theorem source {marked : Bool} (admitted : Formation v J old JT d marked)
    (atType : ty ∈ d.types) (origin : ty.container = some C) :
    ContainerIn old C (ty.ctors.map Constructor.name) := by
  cases v with
  | v436 =>
    change WF J old JT d marked at admitted
    have read := (admitted.2.2.2.1 ty atType).2.2.2
    rw [origin] at read
    exact read.2.2
  | v438 =>
    change Nested.Staged J old JT d marked at admitted
    have both : ty ∈ d.types.take d.norig ++ d.types.drop d.norig := by simpa
    rcases List.mem_append.mp both with publicPart | later
    · rw [d.container_of_take publicPart] at origin
      contradiction
    · have read := (admitted.applied ty later).2.2.2
      rw [origin] at read
      exact read.2.2

def Present (E : Env) (s : DefinitionSafety) (n : Name) (arity : Nat) :=
  ∃ ci, E.lookup n = some ci ∧ constAllowed s ci ∧ ci.uvars = arity

theorem data (inside : Resident index v E eqs s d) (declared : j < d.norig)
    (atType : d.types[j]? = some ty) :
    Present E s ty.name d.uvars ∧ ∀ c ∈ ty.ctors, Present E s c.name d.uvars := by
  have prefixMem : ty ∈ d.types.take d.norig := List.mem_of_getElem? (i := j)
    (by rw [List.getElem?_take,ite_eq_left declared,atType])
  have publicCtor (c) (atCtor : c ∈ ty.ctors) : (j,c) ∈ d.ctors.filter (·.1 < d.norig) :=
    List.mem_filter.mpr ⟨InductDecl.mem_ctors.mpr ⟨ty,atType,atCtor⟩,decide_eq_true declared⟩
  cases v with
  | v436 =>
    change InEnvOf E eqs s d at inside
    constructor
    · obtain ⟨ci,read,valid,arity,_⟩ := inside.1 (ty.name,d.uvars,ty.type)
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨ty,prefixMem,rfl⟩)))
      exact ⟨ci,read,valid,arity⟩
    · intro c member
      obtain ⟨ci,read,valid,arity,_⟩ := inside.1 (c.name,d.uvars,d.ctorType j c)
        (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,publicCtor c member,rfl⟩)))
      exact ⟨ci,read,valid,arity⟩
  | v438 =>
    obtain ⟨prior,rfl,shape,present,_⟩ := inside
    rw [Request.records,shape.1,Layout.data] at present
    constructor
    · obtain ⟨read,valid⟩ := present (typeInfo prior.d prior.isUnsafe ty)
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨ty,prefixMem,rfl⟩)))
      exact ⟨_,read,valid,rfl⟩
    · intro c member
      obtain ⟨read,valid⟩ := present (ctorInfo prior.d prior.isUnsafe j c)
        (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,publicCtor c member,rfl⟩)))
      exact ⟨_,read,valid,rfl⟩


structure Evidence (E : Env) (s : DefinitionSafety) (C : Container) (ty : InductiveType) : Prop where
  head : Present E s C.name C.levels.length
  ctor : ∀ c ∈ ty.ctors, Present E s c.name C.levels.length

theorem resident (supplied : ContainerIn (Resident index v E eqs s) C
    (ty.ctors.map Constructor.name)) : Evidence E s C ty := by
  obtain ⟨parent,k,original,inside,known,entry,eq,width,_,owners⟩ := supplied
  obtain ⟨found,ctors⟩ := data inside known entry
  refine ⟨by rw [← eq,width]; exact found,?_⟩
  intro c atCtor
  have refs : c.name ∈ ty.ctors.map Constructor.name := List.mem_map_of_mem atCtor
  rw [owners] at refs
  obtain ⟨w,here,same⟩ := List.mem_map.mp refs
  rw [width,← same]
  exact ctors w here

theorem earlier {pg : ProjGuardPolicy} (admitted : Verified .v436 pg policy E eqs r index)
    (atType : ty ∈ r.d.types) (origin : ty.container = some C) :
    Evidence E r.safety C ty :=
  resident (source admitted.formed atType origin)

theorem current (admitted : Family policy t r)
    (atType : ty ∈ r.d.types) (origin : ty.container = some C) :
    Evidence t.visible r.safety C ty := by
  have info := source admitted.formed atType origin
  exact resident (info.mono fun _ h => Available.resident h)

theorem outside (shape : Request.Matches v r) (fresh : ∀ ci ∈ r.records, E.lookup ci.name = none)
    {arity : Nat} (present : Present E s n arity) :
    n ∉ PublishedNames.names r.d := by
  rw [PublishedNames.records shape]
  intro claim
  obtain ⟨ci,read,_⟩ := present
  obtain ⟨ci',member,rfl⟩ := List.mem_map.mp claim
  rw [fresh ci' member] at read
  contradiction

theorem unseen {w : Revision} (fresh : ∀ ci ∈ r.records, E.lookup ci.name = none) :
    ∀ ci ∈ r.records, (w.visible E).lookup ci.name = none := by
  intro ci member
  cases w with
  | v436 => exact fresh ci member
  | v438 => simp [visible,Env.hideProofs,fresh ci member]

structure External (d : InductDecl) : Prop where
  container : ∀ ty ∈ d.types, ∀ C, ty.container = some C →
    C.name ∉ PublishedNames.names d ∧ ∀ c ∈ ty.ctors, c.name ∉ PublishedNames.names d

theorem external (shape : Request.Matches v r) (fresh : ∀ ci ∈ r.records, E.lookup ci.name = none)
    (evidence : ∀ ty ∈ r.d.types, ∀ C, ty.container = some C → Evidence E r.safety C ty) :
    External r.d where
  container ty atType C origin :=
    let ev := evidence ty atType C origin
    ⟨outside shape fresh ev.head, fun c member => outside shape fresh (ev.ctor c member)⟩

theorem previous {pg : ProjGuardPolicy} (admitted : Verified .v436 pg policy E eqs r index) :
    External r.d :=
  external admitted.matchesProfile admitted.fresh fun _ entry _ fromEarlier =>
    earlier admitted entry fromEarlier

theorem revised (admitted : Family policy t r) : External r.d :=
  external admitted.shape (unseen (w := t.revision) admitted.fresh)
    fun _ entry _ fromEarlier => current admitted entry fromEarlier


theorem copied_type (external : External d) (seen : d.containerOf j = some C) :
    C.name ∉ PublishedNames.names d := by
  obtain ⟨ty,atType,origin⟩ := Option.bind_eq_some_iff.mp seen
  exact (external.container _ (List.mem_of_getElem? atType) _ origin).1

theorem copied_ctor (external : External d) (seen : d.containerOf j = some C)
    (positioned : (⟨j,i,c⟩ : ConstructorOrder.Slot) ∈ ConstructorOrder.table d) :
    c.name ∉ PublishedNames.names d := by
  obtain ⟨ty,atType,atCtor⟩ := ConstructorOrder.member.mp positioned
  simp [InductDecl.containerOf,atType] at seen
  exact (external.container _ (List.mem_of_getElem? atType) _ seen).2 _ (List.mem_of_getElem? atCtor)

theorem displayed (external : External d) : External (CanonicalRecursion.display d) := by
  constructor
  intro t atType C origin
  obtain ⟨ty,member,rfl⟩ := List.mem_map.mp atType
  rw [PublishedNames.names,PublishedNames.displayed_entries]
  obtain ⟨free,ctors⟩ := external.container _ member C origin
  refine ⟨free,?_⟩
  intro c atCtor
  obtain ⟨s,known,rfl⟩ := List.mem_map.mp atCtor
  exact ctors s known

theorem marked (external : External d) (u : Lean4Lean.VLevel) :
    External (MotiveTemplate.withSort d u) := by
  constructor
  intro t atType C origin
  obtain ⟨ty,member,rfl⟩ := List.mem_map.mp atType
  rw [PublishedNames.names,PublishedNames.with_sort]
  exact external.container _ member C origin

theorem prepared (external : External d) :
    External (MotiveTemplate.template (CanonicalRecursion.display d)) :=
  marked (displayed external) _

end ContainerAuthority
end Mettapedia.Languages.Lean.Spec.Revision
