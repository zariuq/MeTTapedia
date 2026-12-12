module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.FreshResultNames

/-! # Construct a finite renaming fixing an external interface
Words are aligned in semantic slot order, not allocator chronology. A
repeated name must have the same aliases on both sides. Each accepted
position fixes its target for the rest of the walk. The returned swaps
can be replayed; no enumeration or infinite supply of names is needed. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.NameAlignment
variable {V : Type} [DecidableEq V]
abbrev Word (V : Type) := List (V × V)

def perm : Word V → Equiv.Perm V
  | [] => Equiv.refl V
  | (x,y)::more => (Equiv.swap x y).trans (perm more)

def Fixes (f : Equiv.Perm V) (public_ : Finset V) := ∀ v ∈ public_, f v = v

def align (public_ : Finset V) (xs ys : List V) : Option (Word V) :=
  match xs,ys with
  | [],[] => some []
  | x::rest,y::later =>
    if x = y ∨ (x ∉ public_ ∧ y ∉ public_) then
      (align (insert y public_) (rest.map (Equiv.swap x y)) later).map ((x,y)::·)
    else none
  | _,_ => none
termination_by ys.length

private theorem swap_fixed {F : Finset V} {x y : V} (ok : x = y ∨ (x ∉ F ∧ y ∉ F)) :
    Fixes (Equiv.swap x y) F := by
  intro a mem; rcases ok with rfl|⟨left,right⟩
  · simp
  · exact Equiv.swap_apply_of_ne_of_ne (fun eq => left (eq ▸ mem)) (fun eq => right (eq ▸ mem))

theorem sound (F : Finset V) (xs ys : List V) {moves : Word V} (h : align F xs ys = some moves) :
    xs.map (perm moves) = ys ∧ Fixes (perm moves) F := by
  induction ys generalizing F xs moves with
  | nil =>
    cases xs with
    | nil => simp only [align,Option.some.injEq] at h; subst moves; exact ⟨rfl,fun _ _ => rfl⟩
    | cons => simp [align] at h
  | cons y ys ih =>
    cases xs with
    | nil => simp [align] at h
    | cons x xs =>
      rw [align] at h; split at h
      · rename_i ok
        obtain ⟨tail,done_,e⟩ := Option.map_eq_some_iff.mp h
        cases e
        obtain ⟨eq,fixed⟩ := ih _ _ done_
        refine ⟨?_,fun a ha => ?_⟩
        · change (perm tail (Equiv.swap x y x)) :: xs.map (fun v => perm tail (Equiv.swap x y v)) = y::ys
          rw [Equiv.swap_apply_left,fixed y (Finset.mem_insert_self ..)]
          exact congrArg (y::·) (List.map_map .. ▸ eq)
        · change perm tail (Equiv.swap x y a) = a
          rw [swap_fixed ok a ha]; exact fixed a (Finset.mem_insert_of_mem ha)
      · contradiction

theorem complete (F : Finset V) (xs ys : List V) (rename : Equiv.Perm V) (word : xs.map rename = ys)
    (fixed : Fixes rename F) : (align F xs ys).isSome := by
  induction ys generalizing F xs rename with
  | nil => cases xs <;> simp_all [align]
  | cons y ys ih =>
    cases xs with
    | nil => cases word
    | cons x xs =>
      obtain ⟨head_,tail⟩ := List.cons.inj word
      have ok : x = y ∨ (x ∉ F ∧ y ∉ F) := by
        by_cases e : x = y; exact Or.inl e
        exact Or.inr ⟨fun h => e ((fixed x h).symm.trans head_),
          fun h => e (rename.injective (head_.trans (fixed y h).symm))⟩
      let next := (Equiv.swap x y).trans rename
      have residual : (xs.map (Equiv.swap x y)).map next = ys := by
        simpa [next,List.map_map,Function.comp_def] using tail
      have keeps : Fixes next (insert y F) := by
        intro a mem; rcases Finset.mem_insert.mp mem with rfl|old
        · simpa [next] using head_
        · change rename (Equiv.swap x y a) = a; rw [swap_fixed ok a old,fixed a old]
      simpa only [align,ite_eq_left ok,Option.isSome_map] using ih (insert y F) _ next residual keeps

theorem exact_alignment (public_ : Finset V) (xs ys : List V) :
    (align public_ xs ys).isSome = true ↔ ∃ e : Equiv.Perm V, xs.map e = ys ∧ Fixes e public_ := by
  constructor
  · intro h; obtain ⟨word,found⟩ := Option.isSome_iff_exists.mp h
    exact ⟨perm word,sound _ _ _ found⟩
  · rintro ⟨e,matched,fix⟩; exact complete _ _ _ e matched fix

/-- Distinct fresh slots are the familiar allocation case; they always
align. The checker also decides words that contain shared or rigid slots. -/
theorem fresh (F : Finset V) (xs ys : List V) (dx : xs.Nodup) (dy : ys.Nodup) (len : xs.length = ys.length)
    (left : ∀ x ∈ xs, x ∉ F) (right : ∀ y ∈ ys, y ∉ F) : (align F xs ys).isSome :=
  (exact_alignment ..).mpr (JointFirings.FreshResultNames.align F xs ys dx dy len left right)

theorem outside {F : Finset V} {xs ys : List V} {moves : Word V} (ok : align F xs ys = some moves)
    (a : V) (src : a ∉ xs) (dst : a ∉ ys) : perm moves a = a := by
  induction ys generalizing xs F moves with
  | nil =>
    cases xs <;> simp [align] at ok
    cases ok; rfl
  | cons y ys ih =>
    cases xs with
    | nil => simp [align] at ok
    | cons x xs =>
      rw [align] at ok; split at ok
      · obtain ⟨ms,more,e⟩ := Option.map_eq_some_iff.mp ok
        cases e
        have ax : a ≠ x := fun e => src (e ▸ List.mem_cons_self)
        have ay : a ≠ y := fun e => dst (e ▸ List.mem_cons_self)
        have stay := Equiv.swap_apply_of_ne_of_ne ax ay
        have untouched : a ∉ xs.map (Equiv.swap x y) := by
          rintro h
          obtain ⟨b,hb,eq⟩ := List.mem_map.mp h
          have ba := (Equiv.swap x y).injective (eq.trans stay.symm)
          exact src (.tail _ (ba ▸ hb))
        change perm ms (Equiv.swap x y a) = a; rw [stay]
        exact ih more untouched (fun h => dst (.tail _ h))
      · contradiction

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.NameAlignment
