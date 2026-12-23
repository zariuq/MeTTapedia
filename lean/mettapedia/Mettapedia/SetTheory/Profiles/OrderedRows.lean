module

public import Mettapedia.SetTheory.Profiles.LabelledEntries

/-!
# An occurrence table and its material relation

One ordinal dictionary suffices for both coordinates. Every row has
its own ordered position even if several rows denote one ordered pair.
Read the table as a finite relation by its Kuratowski pairs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.SetTheory.Profiles.OrderedRows

open Mettapedia.TypeTheory.MaterialSets.Hypersets
open NaturalOrdinalModel (ordinal)
open ProfileGraphReadout.Presentations

variable {m : ℕ}

abbrev Rows (m : ℕ) := List (Fin m × Fin m)

abbrev Label (r : Rows m) := Fin r.length

abbrev Vertex (r : Rows m) := LabelledEntries.Vertex m r.length 1

open LabelledEntries

variable (r : Rows m)

def table : Table m r.length 1 where
  label i := r[i].1
  target i := point r[i].2
  links _ := List.ofFn entry

def head : Vertex r := node 0

def picture : Checked := LabelledEntries.picture (table r) (head r)

theorem read_entry (i : Label r) :
    read (table r) (entry i) = HSet.kpair (ordinal r[i].1.val) (ordinal r[i].2.val) := by
  rw [LabelledEntries.read_entry]
  exact congrArg (HSet.kpair (ordinal r[i].1.val)) (read_point (table r) r[i].2)

theorem member_iff (z : HSet.{0}) :
    z ∈ material (picture r) ↔
      ∃ item ∈ r, HSet.kpair (ordinal item.1.val) (ordinal item.2.val) = z := by
  rw [picture,result,head,node_iff]
  simp only [table]
  constructor
  · rintro ⟨v,h,rfl⟩
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    exact ⟨r[i],List.getElem_mem _,(read_entry r i).symm⟩
  · rintro ⟨item,h,rfl⟩
    obtain ⟨i,e,rfl⟩ := List.getElem_of_mem h
    exact ⟨_,List.mem_ofFn.mpr ⟨⟨i,e⟩,rfl⟩,read_entry r ⟨i,e⟩⟩

def values : List (ℕ × ℕ) := r.map fun v => (v.1.val,v.2.val)

theorem lookup (x y : ℕ) :
    HSet.kpair (ordinal x) (ordinal y) ∈ material (picture r) ↔ (x,y) ∈ values r := by
  simp [member_iff,values,HSet.kpair_inj,NaturalOrdinalModel.ordinal_injective.eq_iff]

theorem relation_eq {k : ℕ} (s : Rows k) :
    material (picture r) = material (picture s) ↔
      ∀ p, p ∈ values r ↔ p ∈ values s := by
  constructor
  · rintro e ⟨x,y⟩
    rw [← lookup,e,lookup]
  · intro test
    apply HSet.ext
    intro z
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := (member_iff r z).mp h
      exact (lookup s ..).mpr ((test _).mp (List.mem_map_of_mem hi))
    · intro h
      obtain ⟨i,hi,rfl⟩ := (member_iff s z).mp h
      exact (lookup r ..).mpr ((test _).mpr (List.mem_map_of_mem hi))

theorem root_ports :
    row (picture r) (ProfileGraphReadout.Presentations.root (picture r)) =
      List.ofFn (fun i : Label r => (order (entry (m := m) (k := 1) i)).val) := by
  rw [picture,LabelledEntries.picture,← Numbering.address_root,Numbering.port_list]
  simp [head,node,ports,table,List.map_ofFn,Numbering.portNumber,Function.comp_def]

theorem number_of_rows :
    (row (picture r) (ProfileGraphReadout.Presentations.root (picture r))).length = r.length := by
  rw [root_ports,List.length_ofFn]

theorem distinct_ports (i j : Label r) :
    (order (entry (m := m) (k := 1) i)).val = (order (entry (m := m) (k := 1) j)).val ↔ i = j := by
  constructor
  · intro h
    simpa [entry] using order.injective (Fin.ext h)
  · rintro rfl; rfl

theorem entry_value (i : Label r) :
    HSet.decorate (edge (picture r))
        (Numbering.address order (head r) (ports (table r)) (entry i)) =
      HSet.kpair (ordinal r[i].1.val) (ordinal r[i].2.val) :=
  ((Numbering.maps order (head r) (ports (table r)) (relation (table r))
    (fun _ _ => Iff.rfl)).decorate_apply _).trans (read_entry r i)

theorem duplicate :
    let a : Rows 2 := [(0,1),(0,1)]
    let b : Rows 2 := [(0,1)]
    material (picture a) = material (picture b) ∧
      (row (picture a) (ProfileGraphReadout.Presentations.root (picture a))).length ≠
        (row (picture b) (ProfileGraphReadout.Presentations.root (picture b))).length := by
  dsimp only
  rw [relation_eq,number_of_rows,number_of_rows]
  simp [values]

def bounded (m : ℕ) (ps : List (ℕ × ℕ)) : Option (Rows m) :=
  ps.mapM fun i => if h : i.1 < m ∧ i.2 < m then
    some (⟨i.1,h.1⟩,⟨i.2,h.2⟩) else none

theorem bounded_values {ps : List (ℕ × ℕ)} (ok : bounded m ps = some r) :
    values r = ps := by
  induction ps generalizing r with
  | nil => cases ok; rfl
  | cons a ps ih =>
    rw [bounded,List.mapM_cons] at ok
    simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨p,h,s,rest,rfl⟩ := ok
    split at h
    · cases h; exact congrArg (a :: ·) (ih s rest)
    · contradiction

def charge (m n : ℕ) := 1 + (9*n + m*(m+1)/2)

theorem charge_exact : cells (picture r) = charge m r.length := by
  rw [picture,LabelledEntries.charge]
  simp [charge,table]
  omega

theorem bounded_some (r : Rows m) : bounded m (values r) = some r := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    change bounded m ((a.1.val,a.2.val)::values r) = _
    unfold bounded at *
    rw [List.mapM_cons]
    simp [ih]

def review (m : ℕ) (ps : List (ℕ × ℕ)) (p : Checked) : Bool :=
  if charge m ps.length = cells p then
    match bounded m ps with
    | none => false
    | some a => decide ((picture a).val = p.val)
  else false

theorem review_iff (ps : List (ℕ × ℕ)) (p : Checked) :
    review m ps p = true ↔ ∃ r : Rows m, values r = ps ∧ picture r = p := by
  constructor
  · intro test
    unfold review at test
    split at test <;> try contradiction
    split at test <;> try contradiction
    rename_i r ok
    exact ⟨r,bounded_values _ ok,Subtype.ext (of_decide_eq_true test)⟩
  · rintro ⟨r,rfl,rfl⟩
    rw [review, bounded_some]
    simp only [values,List.length_map,charge_exact,ite_eq_left,decide_eq_true_eq]

theorem review_sound {ps : List (ℕ × ℕ)} {p : Checked}
    (ok : review m ps p = true) (x y : ℕ) :
    HSet.kpair (ordinal x) (ordinal y) ∈ material p ↔ (x,y) ∈ ps := by
  obtain ⟨r,rfl,rfl⟩ := (review_iff ..).mp ok
  exact lookup r x y

end Mettapedia.SetTheory.Profiles.OrderedRows
