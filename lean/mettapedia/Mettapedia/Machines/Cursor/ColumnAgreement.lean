module

public import Mettapedia.Machines.SpaceFileLaws
public import Mettapedia.Machines.Cursor.FileOccurrences

/-!
# Repeated variables in views of immutable records

A query over ground columns can be read directly in the representation
of the store. A literal restricts its own column. Each occurrence of a
variable after its first one compares its field with a previous field.
An aggregate may forget the bindings while it retains these comparisons.

Keys denote variable identities after resolving outer bindings. Only
unobserved variables can be projected away. Rows are ordered and may have
equal contents. This test never replaces occurrence identity.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.ColumnAgreement

open SpaceFileLaws

inductive Field (K A : Type) where
  | rigid (a : A)
  | free (k : K)
  deriving DecidableEq

inductive Test (A : Type) where
  | literal (a : A)
  | equal (index : Nat)
  deriving DecidableEq

variable {K A B : Type}

def value (env : K → Option A) : Field K A → Option A
  | .rigid a => some a
  | .free x => env x

/-- A single assignment has to realize every occurrence. -/
def Matches (p : List (Field K A)) (row : List A) : Prop :=
  ∃ env, p.map (value env) = row.map some

def inspect (row : List A) : Test A → Option A
  | .literal a => some a
  | .equal j => row[j]?

variable [DecidableEq K] [DecidableEq A]

def compile (p : List (Field K A)) : List (Test A) :=
  p.map fun
  | .rigid a => .literal a
  | .free x => .equal (p.idxOf (.free x))

def accepts (code : List (Test A)) (row : List A) : Bool :=
  decide (code.map (inspect row) = row.map some)

def first (p : List (Field K A)) (row : List A) (x : K) : Option A :=
  row[p.idxOf (.free x)]?

theorem projects (p : List (Field K A)) (row : List A) :
    (compile p).map (inspect row) = p.map (value (first p row)) := by
  rw [compile,List.map_map]
  apply List.map_congr_left
  intro col _
  cases col <;> rfl

theorem determined {p : List (Field K A)} {row : List A} {env : K → Option A}
    (matchRow : p.map (value env) = row.map some) {x : K} (occurs : .free x ∈ p) :
    first p row x = env x := by
  have column := congrArg (·[p.idxOf (.free x)]?) matchRow
  simp only [List.getElem?_map,List.getElem?_idxOf occurs,Option.map_some,value] at column
  unfold first
  cases h : row[p.idxOf (.free x)]? <;> rw [h] at column
  · contradiction
  · exact (Option.some.inj column).symm

theorem accepts_iff (p : List (Field K A)) (row : List A) :
    accepts (compile p) row ↔ Matches p row := by
  rw [accepts,decide_eq_true_eq,projects]
  refine ⟨fun h => ⟨_,h⟩,?_⟩
  rintro ⟨env,h⟩
  rw [← h]
  apply List.map_congr_left
  rintro (a|x) occurs
  · rfl
  · exact determined h occurs

/-- Local links point backwards. The first occurrence tests itself,
so a scan can omit that comparison once the arity has been checked. -/
theorem backward {p : List (Field K A)} {i j : Nat}
    (edge : (compile p)[i]? = some (.equal j)) : j ≤ i := by
  unfold compile at edge
  rw [List.getElem?_map] at edge
  cases found : p[i]? with
  | none => simp [found] at edge
  | some col =>
    cases col with
    | rigid a => simp [found] at edge
    | free x =>
      simp only [found,Option.map_some,Option.some.injEq,Test.equal.injEq] at edge
      subst j
      induction p generalizing i with
      | nil => cases found
      | cons c rest ih =>
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero,Option.some.injEq] at found
          simp [found]
        | succ i =>
          by_cases h : c = .free x
          · simp [h]
          · simp [h, ih found]

/-- A key need only distinguish each stored field from every potential
query. Missing keys can share one out-of-dictionary code. -/
def Represents (encode : A → B) (row : List A) : Prop :=
  ∀ a ∈ row, ∀ b, encode b = encode a → b = a

def transfer (encode : A → B) : Test A → Test B
  | .literal a => .literal (encode a)
  | .equal j => .equal j

section Storage
variable {e : A → B} {row : List A}

omit [DecidableEq A] in
theorem map_fields (ok : Represents e row) (fields : List (Option A)) :
    fields.map (Option.map e) = (row.map e).map some ↔ fields = row.map some := by
  induction row generalizing fields with
  | nil => cases fields <;> simp
  | cons a xs ih =>
    cases fields with
    | nil => simp
    | cons h t =>
      cases h with
      | none => simp
      | some b =>
        have seen : e b = e a ↔ b = a :=
          ⟨ok a List.mem_cons_self b,fun h => h ▸ rfl⟩
        have tail : Represents e xs := fun x hx => ok x (List.mem_cons_of_mem _ hx)
        simp only [List.map_cons, Option.map_some, List.cons.injEq, Option.some.injEq,
          seen, ih tail]

variable [DecidableEq B]

theorem stored (ok : Represents e row) (tests : List (Test A)) :
    accepts (tests.map (transfer e)) (row.map e) = accepts tests row := by
  have mapped : (tests.map (transfer e)).map (inspect (row.map e)) =
      (tests.map (inspect row)).map (Option.map e) := by
    simp only [List.map_map]
    apply List.map_congr_left
    rintro (a|j) _
    · rfl
    · exact List.getElem?_map
  apply Bool.eq_iff_iff.mpr
  rw [accepts,accepts,decide_eq_true_eq,decide_eq_true_eq,mapped,map_fields ok]

theorem encoded_match (ok : Represents e row) (p : List (Field K A)) :
    accepts ((compile p).map (transfer e)) (row.map e) ↔ Matches p row := by
  rw [stored ok,accepts_iff]

end Storage

/-- Dictionary positions represent every row even for a query naming
a symbol outside the dictionary. -/
theorem covered (dict row : List Nat) (all : ∀ a ∈ row, a ∈ dict) :
    Represents (code dict) row := by
  intro a used b same
  have ha := all a used
  have hb : b ∈ dict := by
    apply List.idxOf_lt_length_iff.mp
    change code dict b < _
    rw [same]
    exact List.idxOf_lt_length_of_mem ha
  exact code_inj _ _ _ hb ha same

theorem dictionary_match (facts : List Fact) {row : Fact} (seen : row ∈ facts)
    (p : List (Field K Nat)) :
    accepts ((compile p).map (transfer (code (dictionary facts))))
      (encodeFact (dictionary facts) row) ↔ Matches p row :=
  encoded_match (covered _ _ (mem_dictionary facts row seen)) p

open Mettapedia.Data.List.OrderedOccurrenceCursor
open FileOccurrences

/-- The mask and posting restrict the file only. The tail keeps its
own representation. Every surviving occurrence retains its identity. -/
theorem ordered {s : View Fact} {posting : OrderedSpace Fact} (p : List (Field K Nat))
    (distinct : (s.layer.file.map Occurrence.identity).Nodup)
    (order : posting.Sublist s.layer.file)
    (covers : ∀ t ∈ s.layer.file, t ∉ s.layer.tombstones → Matches p t.value →
      t.identity ∈ posting.map Occurrence.identity) :
    let dict := dictionary (s.layer.file.map Occurrence.value)
    let tests := (compile p).map (transfer (code dict))
    (posting.filter (fun t => decide (t ∉ s.layer.tombstones))).filter
        (fun t => accepts tests (encodeFact dict t.value)) ++
        s.layer.added.filter (fun t => accepts (compile p) t.value) =
      (live s).filter (fun t => accepts (compile p) t.value) := by
  let visit := fun t : Occurrence Fact => if accepts (compile p) t.value then [t] else []
  have filtering (xs : OrderedSpace Fact) :
      xs.flatMap visit = xs.filter (fun t => accepts (compile p) t.value) := by
    induction xs with
    | nil => rfl
    | cons t xs ih =>
      cases h : accepts (compile p) t.value <;> simp [visit, h] at ih ⊢ <;> exact ih
  have complete := layered distinct order visit (fun t ht ok h =>
    covers t ht ok ((accepts_iff p t.value).mp (by
      by_contra fail
      exact h (ite_eq_right fail))))
  rw [filtering,filtering,filtering] at complete
  dsimp only
  rw [← complete]
  apply congrArg (· ++ _)
  apply List.filter_congr
  intro t ht
  have file := order.subset (List.mem_filter.mp ht).1
  apply Bool.eq_iff_iff.mpr
  rw [dictionary_match _ (List.mem_map_of_mem file), accepts_iff]

/-- A scan needs no comparison at the first occurrence of a free
variable. At every other position it performs at most one comparison.
Field counts are checked by reaching both ends at once. -/
def scan (whole : List A) : Nat → List (Test A) → List A → Bool
  | _, [], [] => true
  | i, .literal x :: tests, a :: tail => decide (x = a) && scan whole (i+1) tests tail
  | i, .equal j :: tests, a :: tail =>
    (i == j || decide (whole[j]? = some a)) && scan whole (i+1) tests tail
  | _, _, _ => false

theorem scan_iff {whole : List A} (tests : List (Test A)) (i : Nat) :
    scan whole i tests (whole.drop i) ↔
      tests.map (inspect whole) = (whole.drop i).map some := by
  induction tests generalizing i with
  | nil =>
    cases h : whole.drop i <;> simp [scan]
  | cons test tests ih =>
    cases h : whole.drop i with
    | nil => cases test <;> simp [scan]
    | cons a rest =>
      have here : whole[i]? = some a := by
        simpa using congrArg (·.head?) h
      have later : whole.drop (i+1) = rest := by
        rw [← List.drop_drop, h]; rfl
      have tail := ih (i+1)
      rw [later] at tail
      cases test with
      | literal x => simp [scan, inspect, tail]
      | equal j =>
        by_cases same : i = j
        · subst j; simp [scan,inspect,here,tail]
        · simp [scan,inspect,same,tail]

theorem scan_matches (p : List (Field K A)) (row : List A) :
    scan row 0 (compile p) row ↔ Matches p row := by
  simpa only [List.drop_zero, ← accepts_iff p, accepts, decide_eq_true_eq] using
    (scan_iff (whole := row) (compile p) 0)

def comparisons : Nat → List (Test A) → Nat
  | _, [] => 0
  | i, .literal _ :: more => 1 + comparisons (i+1) more
  | i, .equal j :: more => (if i = j then 0 else 1) + comparisons (i+1) more

omit [DecidableEq A] in
theorem comparisons_le (tests : List (Test A)) (i : Nat) :
    comparisons i tests ≤ tests.length := by
  induction tests generalizing i with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    have := ih (i+1)
    cases t with
    | literal a => simp only [comparisons,List.length_cons]; omega
    | equal j => simp only [comparisons,List.length_cons]; split <;> omega

omit [DecidableEq A] in
theorem alias_required {x y : A} (different : x ≠ y) :
    ¬ Matches [.free (0 : Nat),.free 0] [x,y] ∧ Matches [.free (0 : Nat),.free 1] [x,y] := by
  constructor
  · rintro ⟨env,h⟩
    simp [value] at h
    exact different (Option.some.inj (h.1.symm.trans h.2))
  · exact ⟨fun i => if i = 0 then some x else some y,rfl⟩

/-- Two pairs of equal positions in an ordinary record.
The two alias comparisons suffice in addition to the head test. -/
theorem linked :
    let query : List (Field Nat Nat) := [.rigid 4,.free 1,.free 2,.free 2,.free 1]
    comparisons 0 (compile query) = 3 ∧
    scan [4,8,7,7,8] 0 (compile query) [4,8,7,7,8] ∧
    ¬ scan [4,8,7,7,7] 0 (compile query) [4,8,7,7,7] ∧
    ¬ scan [4,8,7,7] 0 (compile query) [4,8,7,7] := by
  decide

theorem lossy :
    let query : List (Field Nat Nat) := [.free 0,.free 0]
    let lowBit := fun n : Nat => n % 2
    accepts ((compile query).map (transfer lowBit)) ([1,3].map lowBit) ∧
    ¬ Matches query [1,3] := by
  exact ⟨rfl,(alias_required (x := 1) (y := 3) (by decide)).1⟩

end Mettapedia.Machines.Cursor.ColumnAgreement
