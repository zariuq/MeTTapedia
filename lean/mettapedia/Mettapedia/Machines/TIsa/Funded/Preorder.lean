module

public import Mettapedia.Machines.TIsa.Funded.Origins
public import Mathlib.Data.List.Nodup

/-!
# Numbering source occurrences before moving the code

Enumerate the source tree in preorder. Sequence nodes concatenate
their two children. Skip contributes no entry. A test precedes both
arms. A funded loop precedes its body and pause handler, irrespective
of which will be emitted first. An ordinal locates one occurrence even
if the code graph shares syntax or one branch is emitted twice.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.FundedLoop.Origins

open SourceSyntax Regions Extended

variable {E : Type}

abbrev Path := List ℕ

def below (i : ℕ) (ps : List Path) : List Path := ps.map (i :: ·)

def orderOf : Form E → List Path
  | .skip => []
  | .seq x y => below 0 (orderOf x) ++ below 1 (orderOf y)
  | .branch _ x y => [] :: (below 1 (orderOf x) ++ below 2 (orderOf y))
  | .counted _ _ _ x | .early _ _ _ _ x => [] :: below 0 (orderOf x)
  | .instruction (.transform (.funded _ x y)) =>
      [] :: (below 0 (orderOf x) ++ below 1 (orderOf y))
  | _ => [[]]
termination_by s => sizeOf s

def recorded : Form E → Bool
  | .skip | .seq .. => false
  | _ => true

theorem under {i j : ℕ} {xs : Path} {ps : List Path} :
    i :: xs ∈ below j ps ↔ i = j ∧ xs ∈ ps := by
  simp [below,eq_comm,and_comm]

theorem root (s : Form E) : [] ∈ orderOf s ↔ recorded s = true := by
  cases s with
  | instruction i =>
    cases i with
    | transform op => cases op <;> simp [orderOf,recorded]
    | _ => simp [orderOf,recorded]
  | _ => simp [orderOf,recorded,below]

theorem child (s : Focus E) (i : ℕ) (xs : Path) :
    i :: xs ∈ orderOf s.code ↔ ∃ q, s.child i = some q ∧ xs ∈ orderOf q.code := by
  obtain ⟨term,t⟩ := s
  rcases i with _|_|_|n <;> cases term with
    | instruction op =>
      cases op with
      | transform f => cases f <;> simp [orderOf,Focus.child,under]
      | _ => simp [orderOf,Focus.child]
    | _ => simp [orderOf,Focus.child,under]

/-- Every nonstructural position occurs, and every entry is reached by
the context-sensitive path walk. -/
theorem mem_order (s : Focus E) (xs : Path) :
    xs ∈ orderOf s.code ↔ ∃ q, s.follow xs = some q ∧ recorded q.code = true := by
  induction xs generalizing s with
  | nil => simp [Focus.follow,root]
  | cons i xs ih =>
    rw [child,Focus.follow]
    cases hit : s.child i with
    | none => simp
    | some q => simp [ih q]

theorem below_distinct {ps : List Path} (ok : ps.Nodup) (i : ℕ) :
    (below i ps).Nodup :=
  ok.map (fun _ _ h => (List.cons.inj h).2)

theorem disjoint {i j : ℕ} {a b : List Path} (ne : i ≠ j) (x : a.Nodup) (y : b.Nodup) :
    (below i a ++ below j b).Nodup := by
  refine List.nodup_append.mpr ⟨below_distinct x _,below_distinct y _,?_⟩
  rintro p l _ r rfl
  obtain ⟨_,_,eq⟩ := List.mem_map.mp l
  obtain ⟨_,_,eq'⟩ := List.mem_map.mp r
  exact ne (List.cons.inj (eq.trans eq'.symm)).1

theorem start {ps : List Path} {i : ℕ} (p : ps.Nodup) :
    ([] :: below i ps).Nodup :=
  List.nodup_cons.mpr ⟨by simp [below],below_distinct p _⟩

theorem forks {a b : List Path} {i j : ℕ} (ne : i ≠ j) (x : a.Nodup) (y : b.Nodup) :
    ([] :: (below i a ++ below j b)).Nodup :=
  List.nodup_cons.mpr ⟨by simp [below],disjoint ne x y⟩

theorem distinct : (s : Form E) → (orderOf s).Nodup
  | .skip => by rw [orderOf]; exact List.nodup_nil
  | .seq x y => by rw [orderOf]; exact disjoint (by decide) (distinct x) (distinct y)
  | .branch _ x y => by rw [orderOf]; exact forks (by decide) (distinct x) (distinct y)
  | .counted _ _ _ x | .early _ _ _ _ x => by rw [orderOf]; exact start (distinct x)
  | .instruction i => by
    cases i with
    | transform op =>
      cases op with
      | funded _ x y =>
        rw [orderOf]
        exact forks (by decide) (distinct x) (distinct y)
      | _ => simp [orderOf]
    | _ => simp [orderOf]
  | .fund .. | .ret .. => by simp [orderOf]
termination_by s => sizeOf s

theorem numbered (s : Focus E) (xs : Path) :
    (∃! i : Fin (orderOf s.code).length, (orderOf s.code).get i = xs) ↔
      ∃ q, s.follow xs = some q ∧ recorded q.code = true := by
  rw [← mem_order]
  constructor
  · rintro ⟨i,rfl,_⟩
    exact List.get_mem _ _
  · intro mem
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp mem
    refine ⟨i,hi,?_⟩
    intro j hj
    exact Fin.ext ((List.Nodup.getElem_inj_iff (distinct _)).mp (hj.trans hi.symm))

end Mettapedia.Machines.TIsa.FundedLoop.Origins
