module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate
public import Std.Data.TreeMap.Lemmas

/-! # Certificates for ordered joins of authored declarations

Index the two keys on which a declaration can collide. A successful pass
has the exact first-occurrence order of the ordinary module join. A
failed pass leaves the original detailed collision diagnostic available.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.IndexedJoinCertificate
open ModuleAlgebra
open Std

attribute [local instance] lexOrd

def kindCode : Kind → Nat
  | .sort => 0
  | .term => 1
  | .equation => 2
  | .rewrite => 3

def originKey (e : Item) := (e.origin.inst, kindCode e.origin.kind, e.origin.name)
/-- The secondary index for equations and rewrites includes their
declaring instance. A sort or constructor has one global key. -/
def labelIndex : Label → (Nat × String) × Nat
  | (.sort, n) => ((kindCode .sort, n), 0)
  | (.term, n) => ((kindCode .term, n), 0)
  | (.equation i, n) => ((kindCode .equation, n), i)
  | (.rewrite i, n) => ((kindCode .rewrite, n), i)

def labelKey (e : Item) := labelIndex e.label

abbrev Origins := TreeMap (Nat × Nat × String) Item
abbrev Labels := TreeMap ((Nat × String) × Nat) Item

private def Index {K : Type} [Ord K] (key : Item → K) (m : TreeMap K Item) (rows : List Item) : Prop :=
  ∀ k row, m[k]? = some row ↔ row ∈ rows ∧ key row = k

private theorem emptyIndex {K : Type} [Ord K] [TransOrd K] (key : Item → K) :
    Index key ∅ [] := by
  intro k row
  simp

private theorem insertIndex {K : Type} [Ord K] [TransOrd K] [LawfulEqOrd K]
    (key : Item → K) (m : TreeMap K Item) (rows : List Item) (a : Item)
    (indexed : Index key m rows) (absent : m[key a]? = none) :
    Index key (m.insert (key a) a) (rows ++ [a]) := by
  intro k row
  rw [TreeMap.getElem?_insert]
  by_cases same : key a = k
  · subst k
    rw [ite_eq_left (Std.compare_eq_iff_eq.mpr rfl)]
    simp only [Option.some.injEq,List.mem_append,List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨Or.inr rfl,rfl⟩
    · rintro ⟨old | rfl, atKey⟩
      · have someRow := (indexed _ row).2 ⟨old,atKey⟩
        rw [absent] at someRow
        contradiction
      · rfl
  · rw [ite_eq_right (fun h => same (Std.compare_eq_iff_eq.mp h)),indexed]
    simp only [List.mem_append,List.mem_singleton]
    constructor
    · exact fun ⟨old,eq⟩ => ⟨Or.inl old,eq⟩
    · rintro ⟨old | rfl,eq⟩
      · exact ⟨old,eq⟩
      · exact (same eq).elim

private theorem old {o : Origins} {l : Labels} {rows : List Item}
    (io : Index originKey o rows) (il : Index labelKey l rows) :
    List.AllCompatible entryCompatible rows := by
  intro a ha b hb
  simp only [entryCompatible,decide_eq_true_eq]
  intro overlap
  rcases overlap with hor | hl
  · exact Option.eq_some_unique ((io _ a).2 ⟨ha,rfl⟩)
      ((io _ b).2 ⟨hb,by simp [originKey,hor]⟩)
  · exact Option.eq_some_unique ((il _ a).2 ⟨ha,rfl⟩)
      ((il _ b).2 ⟨hb,by simp [labelKey,hl]⟩)

private theorem insertResult {rows : List Item} {a : Item}
    (hrows : List.AllCompatible entryCompatible rows)
    (compatible : ∀ b ∈ rows, entryCompatible b a = true) :
    List.insertCompatible? entryCompatible a rows =
      some (if a ∈ rows then rows else rows ++ [a]) := by
  obtain ⟨out,found⟩ := Option.isSome_iff_exists.mp
    ((List.insertCompatible?_isSome_iff _ _ _ hrows).2 compatible)
  rw [found,List.insertCompatible?_order _ _ _ _ found]

def scan (o : Origins) (l : Labels) (rev : List Item) : List Item → Option (List Item)
  | [] => some rev.reverse
  | a :: rest =>
    match o[originKey a]?, l[labelKey a]? with
    | none,none => scan (o.insert (originKey a) a) (l.insert (labelKey a) a) (a :: rev) rest
    | some seen,some _ => if a = seen then scan o l rev rest else none
    | _,_ => none

private theorem scan_sound {o : Origins} {l : Labels} {rev : List Item} {added result : List Item}
    (io : Index originKey o rev.reverse) (il : Index labelKey l rev.reverse)
    (computed : scan o l rev added = some result) :
    List.unionCompatible? entryCompatible rev.reverse added = some result := by
  induction added generalizing o l rev with
  | nil => exact computed
  | cons a rest ih =>
    simp only [scan] at computed
    cases ho : o[originKey a]? with
    | none =>
      cases hl : l[labelKey a]? with
      | none =>
        have freshO : ∀ b ∈ rev.reverse, originKey b ≠ originKey a := by
          intro b mem eq
          have someRow := (io _ b).2 ⟨mem,eq⟩
          rw [ho] at someRow
          contradiction
        have freshL : ∀ b ∈ rev.reverse, labelKey b ≠ labelKey a := by
          intro b mem eq
          have someRow := (il _ b).2 ⟨mem,eq⟩
          rw [hl] at someRow
          contradiction
        have compatible : ∀ b ∈ rev.reverse, entryCompatible b a = true := by
          intro b mem
          simp only [entryCompatible,decide_eq_true_eq]
          rintro (eq | eq)
          · exact (freshO b mem (by simp [originKey,eq])).elim
          · exact (freshL b mem (by simp [labelKey,eq])).elim
        have absent : a ∉ rev.reverse := fun mem => freshO a mem rfl
        simp only [ho,hl] at computed
        have inf := insertIndex originKey o rev.reverse a io ho
        have inl := insertIndex labelKey l rev.reverse a il hl
        have step := ih (rev := a :: rev) (by simpa using inf) (by simpa using inl) computed
        simpa [List.unionCompatible?, insertResult (old io il) compatible, absent] using step
      | some b => simp [ho,hl] at computed
    | some found =>
      cases hl : l[labelKey a]? with
      | none => simp [ho,hl] at computed
      | some b =>
        simp only [ho,hl] at computed
        split at computed
        · rename_i eq
          subst found
          have mem := ((io _ a).1 ho).1
          have compatible := fun b hb => (old io il) b hb a mem
          simpa [List.unionCompatible?,insertResult (old io il) compatible,mem] using ih io il computed
        · contradiction

/-- Look up a shared declaration by both its origin and its exposed label. -/
def collect (entries : List Item) : Option (List Item) := scan ∅ ∅ [] entries

theorem collect_sound {entries result : List Item} (h : collect entries = some result) :
    ModuleAlgebra.orderedCheck? entries = some result :=
  scan_sound (rev := []) (emptyIndex originKey) (emptyIndex labelKey) h

/-- A proof-producing reduction may use the two indexes when they return a
value, and otherwise retains the ordinary join and its original diagnostic. -/
theorem joinEntries_eq (xs ys : List Item) : joinEntries xs ys =
    match collect (xs ++ ys) with
    | some result => .ok result
    | none => match ModuleAlgebra.orderedJoin? xs ys with
      | some result => .ok result
      | none => .error (.collision (firstCollision (xs ++ ys))) := by
  unfold joinEntries
  cases h : collect (xs ++ ys) with
  | none => rfl
  | some result =>
    have checked : ModuleAlgebra.orderedJoin? xs ys = some result := collect_sound h
    rw [checked]

end Mettapedia.GSLT.LanguageDef.ModuleSource.IndexedJoinCertificate

