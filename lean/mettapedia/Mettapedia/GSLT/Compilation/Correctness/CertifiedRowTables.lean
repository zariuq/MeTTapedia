module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedRowPartitions

/-!
# From grouped facts to relation declarations

Partition a nonempty image around its first key and continue on the
other rows. The order of tables is the order in which the keys first
occur. Order and multiplicity inside a table are inherited from the
original sequence. Empty declarations can be added independently.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.RowPartitions

variable {A K V : Type} [DecidableEq K]

def others (key : A → K) (target : K) (xs : List A) :=
  xs.filter fun x => decide (key x ≠ target)

def tables (key : A → K) (value : A → V) : List A → List (K × List V)
  | [] => []
  | x :: xs =>
    (key x,value x :: (select key (key x) xs).map value) ::
      tables key value (others key (key x) xs)
termination_by xs => xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem select_others (key : A → K) (k l : K) (different : k ≠ l) (xs : List A) :
    select key k (others key l xs) = select key k xs := by
  rw [select,others,List.filter_filter,select]
  apply List.filter_congr
  intro x _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun h => h.1,fun e => ⟨e,e.symm ▸ different⟩⟩

theorem tables_iff (key : A → K) (value : A → V) (xs : List A) (k : K) (vs : List V) :
    (k,vs) ∈ tables key value xs ↔
      (∃ x ∈ xs, key x = k) ∧ vs = (select key k xs).map value := by
  induction xs using tables.induct key with
  | case1 => simp [tables]
  | case2 x xs ih =>
    rw [tables,List.mem_cons,ih]
    by_cases same : k = key x
    · subst k
      simp only [Prod.mk.injEq,others,List.mem_filter,decide_eq_true_eq]
      have absent : ¬ ∃ y, (y ∈ xs ∧ key y ≠ key x) ∧ key y = key x :=
        fun ⟨_,h,e⟩ => h.2 e
      simp [absent,select]
    · have other := select_others key k (key x) same xs
      rw [other]
      simp only [Prod.mk.injEq,same,false_and,false_or]
      have saved : (∃ y ∈ others key (key x) xs, key y = k) ↔ ∃ y ∈ xs, key y = k := by
        simp only [others,List.mem_filter,decide_eq_true_eq]
        exact exists_congr fun y => ⟨fun h => ⟨h.1.1,h.2⟩,
          fun h => ⟨⟨h.1,h.2.symm ▸ same⟩,h.2⟩⟩
      rw [saved]
      simp [select,Ne.symm same]

theorem nodup (key : A → K) (value : A → V) (xs : List A) :
    ((tables key value xs).map Prod.fst).Nodup := by
  induction xs using tables.induct key with
  | case1 => simp [tables]
  | case2 x xs ih =>
    rw [tables,List.map_cons,List.nodup_cons]
    refine ⟨?_,ih⟩
    intro h
    obtain ⟨⟨k,v⟩,mem,e⟩ := List.mem_map.mp h
    obtain ⟨⟨y,inOther,same⟩,_⟩ := (tables_iff ..).mp mem
    exact (of_decide_eq_true (List.mem_filter.mp inOther).2) (same.trans e)

theorem table_row (key : A → K) (value : A → V) {xs : List A} {k : K} {vs : List V}
    (mem : (k,vs) ∈ tables key value xs) (i : Nat) (v : V) :
    vs[i]? = some v ↔ ∃ x j, lookup key k xs i = some (x,j) ∧ value x = v := by
  have same := ((tables_iff ..).mp mem).2
  rw [same,← project,List.getElem?_map,List.getElem?_map]
  cases h : (indexed key k xs)[i]? with
  | none => simp [lookup,h]
  | some p => obtain ⟨x,j⟩ := p; simp [lookup,h]

variable [DecidableEq V]

/-- Images of two declarations with the same key must agree in
the entire ordered value, even if the current question uses none
of the rows in that declaration. -/
def declare (ds : List (K × V)) (d : K × V) : Option (List (K × V)) :=
  if ds.any (fun e => decide (e.1 = d.1 ∧ e.2 ≠ d.2)) then none
  else if d ∈ ds then some ds else some (ds ++ [d])

def Consistent (ds : List (K × V)) : Prop :=
  ∀ x ∈ ds, ∀ y ∈ ds, x.1 = y.1 → x.2 = y.2

theorem add_iff (ds : List (K × V)) (d : K × V) :
    (declare ds d).isSome ↔ ∀ e ∈ ds, e.1 = d.1 → e.2 = d.2 := by
  by_cases bad : ds.any (fun e => decide (e.1 = d.1 ∧ e.2 ≠ d.2))
  · rw [declare,ite_eq_left bad]
    obtain ⟨e,inside,seen⟩ := List.any_eq_true.mp bad
    obtain ⟨eq,ne⟩ := of_decide_eq_true seen
    exact iff_of_false (by simp) (fun ok => ne (ok e inside eq))
  · rw [declare,ite_eq_right bad]
    exact iff_of_true (by split <;> rfl) (fun e mem eq => by
      by_contra ne
      exact bad (List.any_eq_true.mpr ⟨e,mem,decide_eq_true ⟨eq,ne⟩⟩))

theorem again {ds : List (K × V)} {d : K × V} (good : Consistent ds) (mem : d ∈ ds) :
    declare ds d = some ds := by
  have ok := (add_iff ds d).mpr (fun e he => good e he d mem)
  unfold declare at ok ⊢
  split at ok
  · contradiction
  · rw [ite_eq_right (by assumption),ite_eq_left mem]

theorem conflict {ds : List (K × V)} {d e : K × V} (old : e ∈ ds) (same : e.1 = d.1)
    (changed : e.2 ≠ d.2) : declare ds d = none := by
  exact Option.not_isSome_iff_eq_none.mp fun ok => changed ((add_iff ..).mp ok e old same)

theorem included {ds next : List (K × V)} {d : K × V} (ok : declare ds d = some next) (x : K × V) :
    x ∈ next ↔ x ∈ ds ∨ x = d := by
  unfold declare at ok
  split at ok
  · contradiction
  split at ok
  · rename_i mem
    cases ok
    exact ⟨Or.inl,fun h => h.elim id fun e => e.symm ▸ mem⟩
  · cases ok
    simp

private theorem load_iff (ds rows : List (K × V)) :
    Consistent ds ∧ (rows.foldlM declare ds).isSome ↔ Consistent (ds ++ rows) := by
  induction rows generalizing ds with
  | nil => simp
  | cons d more ih =>
    rw [List.foldlM_cons]
    cases hit : declare ds d with
    | none =>
      constructor
      · rintro ⟨_,bad⟩
        contradiction
      · intro all
        have ok := (add_iff ds d).mpr fun e mem => all e (List.mem_append_left _ mem)
          d (List.mem_append_right _ List.mem_cons_self)
        rw [hit] at ok
        contradiction
    | some next =>
      have same : Consistent (next ++ more) ↔ Consistent (ds ++ d :: more) := by
        simp only [Consistent,List.mem_append,included hit,List.mem_cons,or_assoc]
      rw [← same,← ih,Option.bind_eq_bind,Option.bind_some]
      have good := (add_iff ds d).mp (Option.isSome_of_eq_some hit)
      apply and_congr_left
      intro _
      constructor
      · intro old x hx y hy eq
        rcases (included hit x).mp hx with xe | rfl <;>
          rcases (included hit y).mp hy with ye | rfl
        · exact old _ xe _ ye eq
        · exact good x xe eq
        · exact (good y ye eq.symm).symm
        · rfl
      · exact fun all x hx y hy => all x ((included hit _).mpr (.inl hx))
          y ((included hit _).mpr (.inl hy))

def load (ds : List (K × V)) := ds.foldlM declare []

theorem load_exact (ds : List (K × V)) : (load ds).isSome ↔ Consistent ds := by
  simpa [load,Consistent] using load_iff [] ds

theorem contents {ds final : List (K × V)} (ok : load ds = some final) (x : K × V) :
    x ∈ final ↔ x ∈ ds := by
  suffices ∀ start, ds.foldlM declare start = some final →
      (x ∈ final ↔ x ∈ start ∨ x ∈ ds) by simpa using this [] ok
  clear ok
  induction ds with
  | nil =>
    intro start h
    change some start = some final at h
    obtain rfl := Option.some.inj h
    simp
  | cons d ds ih =>
    intro start h
    rw [List.foldlM_cons] at h
    obtain ⟨next,read,done⟩ := Option.bind_eq_some_iff.mp h
    rw [ih next done,included read,List.mem_cons,or_assoc]

end Mettapedia.GSLT.Compilation.Correctness.RowPartitions
