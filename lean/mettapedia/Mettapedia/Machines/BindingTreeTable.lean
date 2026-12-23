module

public import Mettapedia.Machines.BindingTreeCancellation

/-!
# A contiguous typed frame

The caller chooses the first level and stores a type identifier at
each successive level. A lookup uses one array position and compares
the type identifier before converting the level to an index.
The identifiers must carry their context when equality depends on it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Delayed.BindingTrees.Abstraction.Table

variable {V H : Type} [DecidableEq V]

def keys (first : Nat) (types : Array V) :=
  ((List.range' first types.size).zip types.toList).reverse

def frame (first : Nat) (types : Array V) : Frame (Nat × V) :=
  ⟨types.size,fun k =>
    if first ≤ k.1 ∧ types[k.1-first]? = some k.2 then some (k.1-first) else none⟩

omit [DecidableEq V] in
theorem keys_push (first : Nat) (types : Array V) (ty : V) :
    keys first (types.push ty) = (first+types.size,ty)::keys first types := by
  rw [keys,Array.size_push,Array.toList_push,List.range'_1_concat,
    List.zip_append (by simp),List.reverse_append]
  rfl

theorem frame_push (first : Nat) (types : Array V) (ty : V) :
    frame first (types.push ty) = (frame first types).push (first+types.size,ty) := by
  dsimp only [frame,Frame.push]
  rw [Array.size_push]
  congr 1
  funext k
  rcases k with ⟨level,t⟩
  simp only [Array.getElem?_push,Prod.mk.injEq]
  by_cases outside : level < first
  · simp [Nat.not_le.mpr outside,show level ≠ first+types.size by omega]
  by_cases last : level = first + types.size
  · subst level
    by_cases same : t = ty
    · simp [same]
    · simp [same,Ne.symm same]
  · simp [last,show level - first ≠ types.size by omega]

theorem frame_ok (first : Nat) (types : Array V) :
    (frame first types).Represents (keys first types) := by
  cases types with
  | mk ts =>
    induction ts using List.reverseRecOn with
    | nil =>
      have empty : frame first (#[] : Array V) = Frame.empty := by
        simp [frame,Frame.empty]
      change (frame first (#[] : Array V)).Represents []
      rw [empty]
      exact Frame.represents_empty
    | append_singleton ts ty ih =>
      rw [show (⟨ts ++ [ty]⟩ : Array V) = (⟨ts⟩ : Array V).push ty from by
            apply Array.toList_inj.mp; rw [Array.toList_push]]
      rw [keys_push,frame_push]
      exact ih.push _

theorem key_lookup (first : Nat) (types : Array V) (level : Nat) (ty : V) :
    find (level,ty) (keys first types) =
      if first ≤ level ∧ types[level-first]? = some ty
      then some (types.size-1-(level-first)) else none := by
  rw [← (frame_ok first types).locate]
  dsimp only [frame,Frame.place]
  split <;> rfl

theorem render (first : Nat) (types : Array V) {t : Syntax H (Nat × V)}
    {p : Builder H (Nat × V)} (ok : Builder.Realizes p t) :
    p (frame first types) = close (keys first types) 0 t :=
  ok (frame_ok _ _)

theorem direct_open (first : Nat) (types : Array V) {t : Syntax H (Nat × V)}
    {p : Builder H (Nat × V)} {ρ : List (Syntax H (Nat × V))}
    (ok : Builder.Realizes p t) (arity : ρ.length = types.size) :
    fill ρ 0 (p (frame first types)) = replaceNames (lookup (keys first types) ρ) 0 t := by
  rw [render first types ok,open_close (arity.trans (frame_ok first types).length)]

theorem controls :
    let F := frame 9 #[13,14,13]
    F.place (9,13) = some 2 ∧ F.place (10,14) = some 1 ∧ F.place (11,13) = some 0 ∧
    F.place (9,14) = none ∧ F.place (8,13) = none ∧ F.place (12,13) = none :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩


omit [DecidableEq V] in
theorem levels (first : Nat) (types : Array V) :
    (keys first types).map Prod.fst = (List.range' first types.size).reverse := by
  rw [keys,List.map_reverse,List.map_fst_zip (by simp)]

omit [DecidableEq V] in
theorem distinct (first : Nat) (types : Array V) : (keys first types).Nodup := by
  apply List.Nodup.of_map Prod.fst
  rw [levels]
  simp [List.nodup_range']

/-- If all locals in the body precede the block, opening with the
block's typed entries and abstracting again can be bypassed. -/
theorem cancel (first : Nat) (types : Array V) {t : Syntax H (Nat × V)}
    (older : ∀ k, mentions k t → k.1 < first) (depth : Nat) :
    close (keys first types) depth (fill ((keys first types).map free) depth t) = t := by
  apply reclose (distinct _ _)
  intro k member
  apply Bool.eq_false_iff.mpr
  intro used
  have above := List.mem_map_of_mem (f := Prod.fst) member
  rw [levels,List.mem_reverse,List.mem_range'] at above
  obtain ⟨i,_,eq⟩ := above
  have earlier := older k used
  omega

end Mettapedia.Machines.Delayed.BindingTrees.Abstraction.Table

