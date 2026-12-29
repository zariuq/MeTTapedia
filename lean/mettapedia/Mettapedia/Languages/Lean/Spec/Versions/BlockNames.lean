module

public import Mettapedia.Languages.Lean.Spec.Versions.FamilyLayout
public import Mettapedia.Languages.Lean.Spec.ConstructorOrder

/-!
# Resolving the names of a mutual declaration

The two export editions store different information about a
recursor. Both lay out the names in the same order. This index
retains separate family and constructor positions on lookup.
Only a public block is considered here. Restored constructors
are resolved in the earlier library that owns them.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision
namespace BlockNames

open _root_.Lean (Name)
open Layout (Request)
open ConstructorOrder (Slot)
open Lean4Lean (VLevel)

inductive Role where
  | member (j : Nat)
  | ctor (j i : Nat)
  | recursor (j : Nat)
  deriving DecidableEq

def entries (d : InductDecl) : List (Name × Role) :=
  (d.types.zipIdx.map fun p => (p.1.name,Role.member p.2)) ++
  ((ConstructorOrder.table d).map fun s => (s.ctor.name,Role.ctor s.family s.ordinal)) ++
  ((List.range d.ntypes).map fun i => (d.recNameOf i,Role.recursor i))

def names (d : InductDecl) := (entries d).map Prod.fst

variable {d : InductDecl} {v : Revision} {r : Request} {i j : Nat}
    {c : Constructor} {key : Name} {role : Role}

theorem types (d : InductDecl) :
    (d.types.zipIdx.map fun p => p.1.name) = d.types.map InductiveType.name := by
  simpa only [List.map_map,Function.comp_def] using
    congrArg (List.map InductiveType.name) (List.zipIdx_map_fst 0 d.types)

theorem ctors (d : InductDecl) :
    ((ConstructorOrder.table d).map fun s => s.ctor.name) =
      d.ctors.map (fun p => p.2.name) := by
  rw [← ConstructorOrder.erase,List.map_map]
  rfl

theorem records (shape : Request.Matches v r) (plain : r.d.norig = r.d.ntypes) :
    names r.d = r.records.map ConstInfo.name := by
  have all : r.d.ctors.filter (·.1 < r.d.norig) = r.d.ctors := by
    refine List.filter_eq_self.mpr ?_
    rintro ⟨k,c⟩ mem
    obtain ⟨ty,atType,_⟩ := InductDecl.mem_ctors.mp mem
    rw [plain]
    exact decide_eq_true (List.getElem?_eq_some_iff.mp atType).1
  have rs : r.recs.map ConstInfo.name = (List.range r.d.ntypes).map r.d.recNameOf := by
    obtain ⟨_,recs⟩ := shape
    cases v with
    | v436 => rw [recs.2.2,List.map_map]; rfl
    | v438 =>
      obtain ⟨a,bs,_,_,found⟩ := recs
      rw [found,List.map_map]
      rfl
  rw [Request.records,List.map_append,rs,shape.1,Layout.data,all,Block.typeInfos,plain,
    InductDecl.ntypes,List.take_length]
  simp only [names,entries,List.map_append,List.map_map,Function.comp_def,types,ctors]
  rfl

def find (key : Name) : List (Name × Role) → Option Role
  | [] => none
  | (n,r) :: xs => if n = key then some r else find key xs

theorem at_name {xs : List (Name × Role)} (distinct : (xs.map Prod.fst).Nodup)
    (present : (key,role) ∈ xs) : find key xs = some role := by
  induction xs with
  | nil => cases present
  | cons p xs ih =>
    obtain ⟨n,value⟩ := p
    rw [List.map_cons,List.nodup_cons] at distinct
    rcases List.mem_cons.mp present with eq | tail
    · cases eq; simp [find]
    · have diff : n ≠ key := fun same =>
        distinct.1 (by change n ∈ xs.map Prod.fst; rw [same]; exact List.mem_map_of_mem (f := Prod.fst) tail)
      rw [find,ite_eq_right diff]
      exact ih distinct.2 tail

theorem outside {xs : List (Name × Role)} (free : key ∉ xs.map Prod.fst) :
    find key xs = none := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨n,value⟩ := p
    simp only [List.map_cons,List.mem_cons,not_or] at free
    rw [find,ite_eq_right (Ne.symm free.1)]
    exact ih free.2

theorem type_at (distinct : (names d).Nodup) (seen : j < d.ntypes) :
    find (d.typeName j) (entries d) = some (.member j) := by
  have index : j < d.types.length := seen
  have here := List.getElem?_eq_getElem index
  refine at_name distinct (List.mem_append_left _ (List.mem_append_left _ ?_))
  exact List.mem_map.mpr ⟨(d.types[j],j),List.mk_mem_zipIdx_iff_getElem?.mpr here,
    by simp [InductDecl.typeName,here]⟩

theorem constructor_at (distinct : (names d).Nodup)
    (here : (⟨j,i,c⟩ : Slot) ∈ ConstructorOrder.table d) :
    find c.name (entries d) = some (.ctor j i) :=
  at_name distinct (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,here,rfl⟩)))

theorem recursor_at (distinct : (names d).Nodup) (seen : j < d.ntypes) :
    find (d.recNameOf j) (entries d) = some (.recursor j) :=
  at_name distinct (List.mem_append_right _ (List.mem_map.mpr ⟨j,List.mem_range.mpr seen,rfl⟩))


/-- Specialize the extra motive universe when it is present.
The common parameters retain their order and relative levels. -/
def pull (d : InductDecl) (l : VLevel) : List VLevel :=
  if d.largeElim then l :: VLevel.params d.uvars else VLevel.params d.uvars

def target (d : InductDecl) (l : VLevel) := if d.largeElim then l else .zero

theorem level_count (d : InductDecl) (l : VLevel) : (pull d l).length = d.recUvars := by
  unfold pull InductDecl.recUvars
  split <;> simp

theorem return_levels (d : InductDecl) (l : VLevel) :
    d.blockLevels.map (VLevel.inst (pull d l)) = VLevel.params d.uvars := by
  unfold InductDecl.blockLevels pull
  split
  · rw [List.map_map,VLevel.params]
    apply List.map_congr_left
    intro i member
    have old := List.mem_range.mp member
    simp [VLevel.inst,List.getD_eq_getElem?_getD,old]
  · exact VLevel.inst_map_id VLevel.params_length

theorem reindex (d : InductDecl) (l u : VLevel) :
    (u.inst d.blockLevels).inst (pull d l) = u.inst (VLevel.params d.uvars) := by
  rw [VLevel.inst_inst,return_levels]

theorem external_levels (d : InductDecl) (l : VLevel) (us : List VLevel) :
    (us.map (VLevel.inst d.blockLevels)).map (VLevel.inst (pull d l)) =
      us.map (VLevel.inst (VLevel.params d.uvars)) := by
  simp only [List.map_map,Function.comp_def,reindex]

theorem preserves (d : InductDecl) (l : VLevel) {u : VLevel} (wf : u.WF d.uvars) :
    (u.inst d.blockLevels).inst (pull d l) = u :=
  (reindex d l u).trans (VLevel.inst_id wf)

theorem family_levels (d : InductDecl) :
    (VLevel.params d.uvars).map (VLevel.inst d.blockLevels) = d.blockLevels := by
  apply VLevel.inst_map_id
  unfold InductDecl.blockLevels
  split <;> simp

theorem reserved (d : InductDecl) (key : Name)
    (clean : (names d).any (nameEqB · key) = false) : find key (entries d) = none := by
  apply outside
  intro mem
  have yes : (names d).any (nameEqB · key) = true :=
    List.any_eq_true.mpr ⟨key,mem,nameEqB_iff.mpr rfl⟩
  cases clean.symm.trans yes

end BlockNames
end Mettapedia.Languages.Lean.Spec.Revision
