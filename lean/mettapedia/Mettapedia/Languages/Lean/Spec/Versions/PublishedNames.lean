module

public import Mettapedia.Languages.Lean.Spec.Versions.MotiveTemplate
public import Mettapedia.Languages.Lean.Spec.Versions.FamilyTerms
public import Mettapedia.Languages.Lean.Spec.Versions.BlockNames
public import Mettapedia.Languages.Lean.Spec.Versions.CanonicalRecursion

/-!
# Names issued by an expanded inductive declaration

The members and constructors of copied families already belong to
their containers. Only the public prefix of the block issues those
names. Recursors differ. There is one public recursor for each member
of the expansion, including every copy. The local constructor ordinal
and the family position remain separate throughout.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision
namespace PublishedNames

open _root_.Lean (Name)
open BlockNames (Role find at_name)
open ConstructorOrder (Slot)
open CanonicalRecursion (display)
open Layout (Request)

variable {d : InductDecl} {v : Revision} {r : Request} {i j : Nat}
    {c : Constructor} {key : Name} {role : Role}

def publicSlots (d : InductDecl) :=
  (ConstructorOrder.table d).filter fun s => decide (s.family < d.norig)

def entries (d : InductDecl) : List (Name × Role) :=
  ((d.types.take d.norig).zipIdx.map fun p => (p.1.name, Role.member p.2)) ++
  ((publicSlots d).map fun s => (s.ctor.name, Role.ctor s.family s.ordinal)) ++
  ((List.range d.ntypes).map fun i => (d.recNameOf i, Role.recursor i))

def names (d : InductDecl) := (entries d).map Prod.fst

theorem erase (d : InductDecl) :
    (publicSlots d).map Slot.entry = d.ctors.filter (·.1 < d.norig) := by
  rw [← ConstructorOrder.erase, List.filter_map]
  rfl

theorem family_names (d : InductDecl) :
    ((d.types.take d.norig).zipIdx.map fun p => p.1.name) =
      (d.types.take d.norig).map InductiveType.name := by
  simpa only [List.map_map, Function.comp_def] using
    congrArg (List.map InductiveType.name) (List.zipIdx_map_fst 0 (d.types.take d.norig))

theorem constructor_names (d : InductDecl) :
    (publicSlots d).map (fun s => s.ctor.name) =
      (d.ctors.filter (·.1 < d.norig)).map fun p => p.2.name := by
  rw [← erase, List.map_map]
  rfl

theorem records (shape : Request.Matches v r) :
    names r.d = r.records.map ConstInfo.name := by
  have rs : r.recs.map ConstInfo.name = (List.range r.d.ntypes).map r.d.recNameOf := by
    obtain ⟨_,recs⟩ := shape
    cases v with
    | v436 => rw [recs.2.2,List.map_map]; rfl
    | v438 =>
      obtain ⟨a,bs,_,_,found⟩ := recs
      rw [found,List.map_map]
      rfl
  rw [Request.records, List.map_append, rs, shape.1, Layout.data, Block.typeInfos]
  simp only [names, entries, List.map_append, List.map_map, Function.comp_def, family_names,
    constructor_names]
  rfl

theorem ordinary (plain : d.norig = d.ntypes) :
    entries d = BlockNames.entries d := by
  have all : publicSlots d = ConstructorOrder.table d := by
    refine List.filter_eq_self.mpr ?_
    rintro ⟨j,i,c⟩ member
    obtain ⟨ty, pos, _⟩ := ConstructorOrder.member.mp member
    rw [plain]
    exact decide_eq_true (List.getElem?_eq_some_iff.mp pos).1
  rw [entries, all, plain, InductDecl.ntypes, List.take_length]
  rfl

theorem find_iff (distinct : (names d).Nodup) :
    find key (entries d) = some role ↔ (key, role) ∈ entries d := by
  refine ⟨?_, at_name distinct⟩
  generalize entries d = ls
  induction ls with
  | nil => simp [find]
  | cons p ls ih =>
    obtain ⟨n,value⟩ := p
    rw [find]
    split
    · intro same
      cases same
      subst n
      exact List.mem_cons_self
    · exact fun got => List.mem_cons_of_mem _ (ih got)

theorem member_iff (distinct : (names d).Nodup) :
    find key (entries d) = some (.member j) ↔
      j < d.norig ∧ d.typeName j = key := by
  rw [find_iff distinct, entries]
  simp only [List.mem_append, List.mem_map, Prod.mk.injEq, reduceCtorEq, and_false,
    exists_false, or_false, Role.member.injEq]
  constructor
  · rintro ⟨⟨t,n⟩,atType,eq,rfl⟩
    have read := List.mk_mem_zipIdx_iff_getElem?.mp atType
    have seen := (List.getElem?_eq_some_iff.mp read).1
    have lt : n < d.norig := Nat.lt_of_lt_of_le seen (List.length_take_le _ _)
    rw [List.getElem?_take, ite_eq_left lt] at read
    exact ⟨lt, by simpa [InductDecl.typeName,read] using eq⟩
  · rintro ⟨lt, rfl⟩
    have bound : j < d.types.length := Nat.lt_of_lt_of_le lt d.norig_le_ntypes
    have atType := List.getElem?_eq_getElem bound
    exact ⟨(d.types[j],j), List.mk_mem_zipIdx_iff_getElem?.mpr
      (by rw [List.getElem?_take, ite_eq_left lt, atType]),
      by simp [InductDecl.typeName,atType]⟩

theorem constructor_iff (distinct : (names d).Nodup) :
    find key (entries d) = some (.ctor j i) ↔
      j < d.norig ∧ ∃ c, (⟨j,i,c⟩ : Slot) ∈ ConstructorOrder.table d ∧ c.name = key := by
  rw [find_iff distinct, entries]
  simp only [List.mem_append, List.mem_map, Prod.mk.injEq, reduceCtorEq, and_false,
    exists_false, or_false, false_or, Role.ctor.injEq, publicSlots, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨n,m,c⟩,⟨here,lt⟩,eq,rfl,rfl⟩
    exact ⟨lt,c,here,eq⟩
  · rintro ⟨lt,c,here,rfl⟩
    exact ⟨⟨j,i,c⟩,⟨here,lt⟩,rfl,rfl,rfl⟩

theorem recursor_iff (distinct : (names d).Nodup) :
    find key (entries d) = some (.recursor j) ↔
      j < d.ntypes ∧ d.recNameOf j = key := by
  rw [find_iff distinct, entries]
  simp only [List.mem_append, List.mem_map, Prod.mk.injEq, reduceCtorEq, and_false,
    exists_false, false_or, Role.recursor.injEq, List.mem_range]
  exact ⟨by rintro ⟨i,lt,eq,rfl⟩; exact ⟨lt,eq⟩, fun h => ⟨j,h.1,h.2,rfl⟩⟩

/-- Re-expressing recursive fields by their telescopes cannot change
an address or a public spelling. -/
def shown (d : InductDecl) (s : Slot) : Slot :=
  ⟨s.family, s.ordinal, CanonicalRecursion.constructor d s.ctor⟩

theorem displayed_table (d : InductDecl) :
    ConstructorOrder.table (display d) = (ConstructorOrder.table d).map (shown d) := by
  simp only [ConstructorOrder.table, display, List.zipIdx_map, List.flatMap_map, List.map_flatMap]
  congr 1
  funext ⟨t,i⟩
  simp [CanonicalRecursion.family, ConstructorOrder.row, List.zipIdx_map, Function.comp_def, shown]

theorem displayed_slots (d : InductDecl) :
    publicSlots (display d) = (publicSlots d).map (shown d) := by
  rw [publicSlots, displayed_table, List.filter_map, CanonicalRecursion.norig]
  rfl

theorem displayed_entries (d : InductDecl) :
    entries (display d) = entries d := by
  rw [entries, CanonicalRecursion.norig, displayed_slots, CanonicalRecursion.ntypes,
    CanonicalRecursion.recursor]
  simp only [entries, display, ← List.map_take, List.zipIdx_map, List.map_map, Function.comp_def]
  rfl

/-- The issued names are identical to the names of all records even
if the method telescope is displayed in canonical form. -/
theorem displayed_records (shape : Request.Matches v r) :
    names (display r.d) = r.records.map ConstInfo.name := by
  rw [names, displayed_entries]
  exact records shape

theorem public_arity (d : InductDecl) :
    (entries d).length = d.norig + (publicSlots d).length + d.ntypes := by
  have within : d.norig ≤ d.types.length := d.norig_le_ntypes
  simp [entries, Nat.min_eq_left within, Nat.add_assoc]

/-- Every equation slot has a public recursor. Its constructor comes
from the current declaration exactly in the original prefix. -/
theorem owners (distinct : (names d).Nodup) {s : Slot} {m : Nat}
    (here : (ConstructorOrder.table d)[m]? = some s) :
    find (d.recNameOf s.family) (entries d) = some (.recursor s.family) ∧
    (find (d.typeName s.family) (entries d) = some (.member s.family) ↔ s.family < d.norig) ∧
    (find s.ctor.name (entries d) = some (.ctor s.family s.ordinal) ↔ s.family < d.norig) := by
  have known := List.mem_of_getElem? here
  obtain ⟨ty, pos, _⟩ := ConstructorOrder.member.mp known
  rw [recursor_iff distinct, member_iff distinct, constructor_iff distinct]
  exact ⟨⟨(List.getElem?_eq_some_iff.mp pos).1, rfl⟩,
    ⟨And.left,fun lt => ⟨lt,rfl⟩⟩, ⟨And.left,fun lt => ⟨lt,_,known,rfl⟩⟩⟩

theorem copied (shape : Request.Matches v r) (distinct : (r.records.map ConstInfo.name).Nodup)
    (inner : r.d.norig ≤ j) (within : j < r.d.ntypes) :
    find (r.d.recNameOf j) (entries (display r.d)) = some (.recursor j) ∧
    (∀ n, find n (entries (display r.d)) ≠ some (.member j)) ∧
    ∀ n k, find n (entries (display r.d)) ≠ some (.ctor j k) := by
  rw [← records shape] at distinct
  rw [displayed_entries]
  exact ⟨(recursor_iff distinct).mpr ⟨within,rfl⟩,
    fun _ bad => (Nat.not_lt_of_le inner) ((member_iff distinct).mp bad).1,
    fun _ _ bad => (Nat.not_lt_of_le inner) ((constructor_iff distinct).mp bad).1⟩


/-- Once a copied container occurs, no ordinary root may follow. -/
def Partition (d : InductDecl) : Prop :=
  ∀ j, j < d.ntypes → d.containerOf j = none → j < d.norig

theorem partition {t : Theory} (header : HeaderStage t r) : Partition r.d := by
  obtain ⟨_,wf⟩ := header.formed
  intro j seen bare
  apply Classical.byContradiction
  intro late
  have bound : j < r.d.types.length := seen
  have read := List.getElem?_eq_getElem bound
  have here : (r.d.types.drop r.d.norig)[j-r.d.norig]? = some r.d.types[j] := by
    rw [List.getElem?_drop, Nat.add_sub_of_le (Nat.le_of_not_gt late),read]
  have copied := wf.2.1 _ (List.mem_of_getElem? here)
  simp [InductDecl.containerOf,read] at bare
  simp [bare] at copied

theorem plain (eq : d.norig = d.ntypes) : Partition d :=
  fun _ seen _ => eq.symm ▸ seen

theorem type_at (distinct : (names d).Nodup) (ok : Partition d) (seen : j < d.ntypes)
    (bare : d.containerOf j = none) :
    find (d.typeName j) (entries d) = some (.member j) :=
  (member_iff distinct).mpr ⟨ok _ seen bare,rfl⟩

theorem constructor_at (distinct : (names d).Nodup) (ok : Partition d)
    (here : (⟨j,i,c⟩ : Slot) ∈ ConstructorOrder.table d) (bare : d.containerOf j = none) :
    find c.name (entries d) = some (.ctor j i) := by
  obtain ⟨_,seen,_⟩ := ConstructorOrder.member.mp here
  exact (constructor_iff distinct).mpr ⟨ok _ (List.getElem?_eq_some_iff.mp seen).1 bare,c,here,rfl⟩

theorem recursor_at (distinct : (names d).Nodup) (seen : j < d.ntypes) :
    find (d.recNameOf j) (entries d) = some (.recursor j) :=
  (recursor_iff distinct).mpr ⟨seen,rfl⟩

theorem reserved (d : InductDecl) (key : Name)
    (clean : (names d).any (nameEqB · key) = false) : find key (entries d) = none := by
  apply BlockNames.outside
  intro mem
  have yes : (names d).any (nameEqB · key) = true :=
    List.any_eq_true.mpr ⟨key,mem,nameEqB_iff.mpr rfl⟩
  cases clean.symm.trans yes

theorem with_sort (d : InductDecl) (u : Lean4Lean.VLevel) :
    entries (MotiveTemplate.withSort d u) = entries d := by
  rw [entries,publicSlots,MotiveTemplate.table,MotiveTemplate.ntypes,MotiveTemplate.norig,
    MotiveTemplate.recursor,entries,publicSlots]
  simp only [MotiveTemplate.withSort, ← List.map_take, List.zipIdx_map,List.map_map]
  rfl

theorem template (d : InductDecl) :
    entries (MotiveTemplate.template (display d)) = entries d := by
  rw [MotiveTemplate.template,with_sort,displayed_entries]

theorem prepared (ok : Partition d) : Partition (MotiveTemplate.template (display d)) := by
  unfold Partition MotiveTemplate.template
  rw [MotiveTemplate.container, MotiveTemplate.ntypes, MotiveTemplate.norig,
    CanonicalRecursion.ntypes, CanonicalRecursion.norig, CanonicalRecursion.container]
  exact ok

end PublishedNames
end Mettapedia.Languages.Lean.Spec.Revision
