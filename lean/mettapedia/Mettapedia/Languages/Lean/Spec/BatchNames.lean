module

public import Mettapedia.Languages.Lean.Spec.LibraryMerge

/-!
# Names reserved by independent declaration sequences

An ordered sequence may add many records per declaration, including
generated constructors and recursors. For extensions preserving the
quotient initialization bit, a single pass over the names characterizes
separation of all the resulting libraries. There is no restriction on
the equations added by each worker.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.BatchNames

open LibraryMerge (State Separate Independent)
open _root_.Lean (Name)

variable {E : Env} {as bs : List ConstInfo}

structure Fresh (E : Env) (added : List ConstInfo) : Prop where
  free : ∀ c ∈ added, E.lookup c.name = none
  unique : (added.map ConstInfo.name).Nodup

theorem absent {n : Name} (entries : List ConstInfo) :
    (entries.foldl Env.extend E).lookup n = none ↔
      E.lookup n = none ∧ n ∉ entries.map ConstInfo.name := by
  induction entries generalizing E with
  | nil => simp
  | cons c rest ih =>
    rw [List.foldl_cons,ih,Env.lookup_extend,List.map_cons,List.mem_cons]
    by_cases h : n = c.name <;> simp [h]

theorem append (xs ys : List ConstInfo) :
    Fresh E (xs ++ ys) ↔ Fresh E xs ∧ Fresh (xs.foldl Env.extend E) ys := by
  constructor
  · intro full
    have unique := full.unique
    rw [List.map_append,List.nodup_append] at unique
    refine ⟨⟨fun _ h => full.free _ (List.mem_append_left _ h),unique.1⟩,?_,unique.2.1⟩
    intro c hit
    exact (absent _).mpr ⟨full.free _ (List.mem_append_right _ hit),
      fun used => unique.2.2 _ used _ (List.mem_map_of_mem hit) rfl⟩
  · rintro ⟨a,b⟩
    refine ⟨List.forall_mem_append.mpr ⟨a.free,fun c h => ((absent _).mp (b.free c h)).1⟩,?_⟩
    rw [List.map_append,List.nodup_append]
    refine ⟨a.unique,b.unique,?_⟩
    intro n old m later eq
    obtain ⟨c,hit,rfl⟩ := List.mem_map.mp later
    exact ((absent _).mp (b.free c hit)).2 (eq ▸ old)

theorem separate (left : Fresh E as) :
    Separate E (as.foldl Env.extend E) (bs.foldl Env.extend E) ↔
      List.Disjoint (as.map ConstInfo.name) (bs.map ConstInfo.name) := by
  constructor
  · intro clear n inLeft inRight
    obtain ⟨c,hit,rfl⟩ := List.mem_map.mp inLeft
    exact ((absent bs).mp (clear.names (left.free c hit)
      (Env.lookup_foldl_extend_of_mem left.unique hit))).2 inRight
  · intro disjoint
    refine ⟨?_,fun free _ => (Env.quotInit_foldl_extend E bs).trans free⟩
    intro n c free read
    apply (absent bs).mpr
    refine ⟨free,?_⟩
    rcases Env.lookup_foldl_extend read with ⟨member,rfl⟩ | present
    · exact disjoint (List.mem_map_of_mem member)
    · cases free.symm.trans present

universe u

variable {ι : Type u} {x : State} {xs : List ι} {ext : Bool}
    {pg : ProjGuardPolicy} {p : AxiomPolicy}

/-- The worker's index can carry the actual source, including checking
requests with no writes. No enumeration or uniqueness of indices is needed. -/
theorem criterion (added : ι → List ConstInfo) (target : ι → State)
    (shape : ∀ i ∈ xs, (target i).1 = (added i).foldl Env.extend x.1)
    (fresh : ∀ i ∈ xs, Fresh x.1 (added i))
    (checked : ∀ i ∈ xs, TypedEnvExt ext pg p x (target i)) :
    Independent ext pg p x (xs.map target) ↔
      (xs.flatMap fun i => (added i).map ConstInfo.name).Nodup := by
  induction xs with
  | nil => exact ⟨fun _ => List.nodup_nil,fun _ => ⟨(fun _ h => nomatch h),.nil⟩⟩
  | cons i xs ih =>
    have first := fresh i List.mem_cons_self
    have tail := ih (fun _ m => shape _ (List.mem_cons_of_mem _ m))
      (fun _ m => fresh _ (List.mem_cons_of_mem _ m))
      (fun _ m => checked _ (List.mem_cons_of_mem _ m))
    rw [List.map_cons,List.flatMap_cons,List.nodup_append]
    constructor
    · intro ok
      refine ⟨first.unique,tail.mp ok.tail,?_⟩
      intro a hit b mem eq
      obtain ⟨j,inside,used⟩ := List.mem_flatMap.mp mem
      have sep := (List.pairwise_cons.mp ok.disjoint).1 (target j) (List.mem_map_of_mem inside)
      rw [shape i List.mem_cons_self,shape j (List.mem_cons_of_mem _ inside)] at sep
      exact (separate first).mp sep hit (eq.symm ▸ used)
    · rintro ⟨_,unq,apart⟩
      have rest := tail.mpr unq
      refine ⟨List.forall_mem_cons.mpr ⟨checked i List.mem_cons_self,rest.checked⟩,
        List.pairwise_cons.mpr ⟨?_,rest.disjoint⟩⟩
      intro _ mem
      obtain ⟨j,inside,rfl⟩ := List.mem_map.mp mem
      rw [shape i List.mem_cons_self,shape j (List.mem_cons_of_mem _ inside)]
      exact (separate first).mpr fun n hit used =>
        apart _ hit _ (List.mem_flatMap.mpr ⟨j,inside,used⟩) rfl

end Mettapedia.Languages.Lean.Spec.BatchNames
