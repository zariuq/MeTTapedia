module

public import Mettapedia.GSLT.Compilation.EvaluationComparison

/-! # The tables installed by a comparison question

Rule order selects the first table with a matching row. Inside that table,
row order selects the body. The rank travels with the row and is consulted
later when two *different* heads compete. Membership tests on just a prefix
of a row lose both the relation and the position of its final body.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationComparison.Tables
open Mettapedia.OSLF.MeTTaIL.Syntax

structure LookupRule where
  head : String
  relation : String
  arity : Nat
  deriving DecidableEq, Repr

structure Row (A : Type) where
  relation : String
  rank : Nat
  cells : List A
  deriving DecidableEq, Repr

/-- Split off exactly one output after the declared number of inputs. -/
def rowKey {A : Type} : Nat → List A → Option (List A)
  | 0, [_] => some []
  | n+1, x :: xs => (rowKey n xs).map (x :: ·)
  | _, _ => none

theorem rowKey_iff {A : Type} (n : Nat) (xs key : List A) :
    rowKey n xs = some key ↔ key.length = n ∧ ∃ v, xs = key ++ [v] := by
  induction n generalizing xs key with
  | zero =>
    cases xs with
    | nil => simp [rowKey]
    | cons x xs =>
      cases xs <;> cases key <;> simp [rowKey]
  | succ n ih =>
    cases xs with
    | nil => simp [rowKey]
    | cons x xs =>
      cases key with
      | nil => simp [rowKey]
      | cons y ys =>
        simp only [rowKey,Option.map_eq_some_iff,List.cons_append,List.cons.injEq,List.length_cons,Nat.succ.injEq]
        constructor
        · rintro ⟨z,ok,rfl,rfl⟩
          obtain ⟨len,v,rfl⟩ := (ih xs z).mp ok
          exact ⟨len,v,rfl,rfl⟩
        · rintro ⟨len,v,rfl,rfl⟩
          exact ⟨_,(ih _ _).mpr ⟨len,v,rfl⟩,rfl,rfl⟩

variable {A : Type} [DecidableEq A]

def firstRow (table : String) (key : List A) (arity : Nat) (rows : List (Row A)) :=
  rows.find? fun row => row.relation == table && rowKey arity row.cells == some key

def lookup (head : String) (key : List A) (rules : List LookupRule) (rows : List (Row A)) :=
  rules.findSome? fun rule =>
    if head = rule.head then firstRow rule.relation key rule.arity rows else none

def result (row : Row A) : Option (Nat × A) := row.cells.getLast?.map (row.rank, ·)

def table (rel : String) (rows : List (Row A)) : List (Nat × List A) :=
  rows.filterMap fun row => if row.relation = rel then some (row.rank,row.cells) else none

private theorem match_entry (key : List Pattern) (n) (len : key.length = n) (r : Nat) (xs : List Pattern) :
    (if rowKey n xs = some key then xs.getLast?.map (r, ·) else none) = Theory.entry? key (r,xs) := by
  by_cases mem : rowKey n xs = some key
  · obtain ⟨_,v,rfl⟩ := (rowKey_iff n xs key).mp mem
    simp [mem,Theory.entry?]
  · simp only [mem,ite_false]
    cases xs using List.reverseRecOn with
    | nil => simp [Theory.entry?]
    | append_singleton ys y =>
      have ne : ys ≠ key := by
        rintro rfl; exact mem ((rowKey_iff ..).mpr ⟨len,y,rfl⟩)
      simp [Theory.entry?,ne]

theorem firstRow_result (tab : String) (key : List Pattern) (n) (len : key.length = n) (rows : List (Row Pattern)) :
    (firstRow tab key n rows).bind result = (table tab rows).findSome? (Theory.entry? key) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    by_cases same : r.relation = tab
    · have eq := match_entry key n len r.rank r.cells
      by_cases ok : rowKey n r.cells = some key
      · obtain ⟨_,v,shape⟩ := (rowKey_iff ..).mp ok
        simp only [firstRow,List.find?_cons,same,beq_self_eq_true,ok,Bool.and_self,Option.bind_some]
        simp [table,same,Theory.entry?,result,shape]
      · have miss : Theory.entry? key (r.rank,r.cells) = none := by simpa [ok] using eq.symm
        simpa [firstRow,table,same,ok,miss,List.findSome?_cons] using ih
    · simpa [firstRow,table,same] using ih

def describe (r : RewriteRule) := (table? r).map fun (h,t) =>
  LookupRule.mk h t (match r.left with | .apply _ xs => xs.length | _ => 0)

def declarations (source : LanguageDef.Source) := source.rewrites.filterMap describe

theorem declarations_map (source : LanguageDef.Source) :
    (declarations source).map (fun r => (r.head,r.relation)) = source.rewrites.filterMap table? := by
  unfold declarations
  induction source.rewrites with
  | nil => rfl
  | cons r rs ih =>
    cases found : table? r with
    | none => simpa [describe,found] using ih
    | some hd => obtain ⟨h,t⟩ := hd; simpa [describe,found] using ih

/-- Comparison with the independently defined source lookup, including
the order of rule declarations and repeated keys in the same relation. -/
theorem lookup_source (S : Theory) (held : List (Row Pattern)) (head : String) (key : List Pattern)
    (tables : ∀ rel, S.atoms rel = table rel held)
    (arity : ∀ r ∈ declarations S.extension, r.head = head → key.length = r.arity) :
    (lookup head key (declarations S.extension) held).bind result = S.waiting (.apply head key) := by
  unfold Theory.waiting
  rw [←declarations_map]
  generalize hs : declarations S.extension = ds at arity ⊢
  clear hs
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have tail := ih (fun r h => arity r (List.mem_cons_of_mem _ h))
    by_cases same : d.head = head
    · have law := firstRow_result d.relation key _ (arity _ List.mem_cons_self same) held
      cases h : firstRow d.relation key d.arity held with
      | none =>
        have empty : (table d.relation held).findSome? (Theory.entry? key) = none := by simpa [h] using law.symm
        simpa [lookup,same,tables,empty,h,List.findSome?_cons] using tail
      | some r =>
        have chosen := List.find?_some (p := fun x : Row Pattern => x.relation == d.relation && rowKey d.arity x.cells == some key) h
        have keyOk : rowKey d.arity r.cells = some key := beq_iff_eq.mp (Bool.and_eq_true_iff.mp chosen).2
        obtain ⟨_,v,shape⟩ := (rowKey_iff ..).mp keyOk
        have hit : (table d.relation held).findSome? (Theory.entry? key) = some (r.rank,v) := by simpa [h,result,shape] using law.symm
        simp [lookup,same,tables,hit,h,result,shape]
    · simpa [lookup,same,Ne.symm same,List.findSome?_cons] using tail

end Mettapedia.GSLT.Compilation.EvaluationComparison.Tables
