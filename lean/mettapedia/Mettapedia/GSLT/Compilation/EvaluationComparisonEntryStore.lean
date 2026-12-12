module

public import Mettapedia.GSLT.Compilation.EvaluationComparisonTables

/-! # Exact positive and negative entries for ordered comparison tables

The question loader publishes one selected input fact or a folded entry
for each waiting head. A relation with one rule per head can be shared.
When a head has competing rules the selected fact names that head as
well as the relation. This prevents a choice made for one constructor
from authorizing a different constructor's shadowed rewrite.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationComparison.Tables
open Mettapedia.OSLF.MeTTaIL.Syntax

inductive TableId where
  | plain (relation : String)
  | scoped (head relation : String)
  deriving DecidableEq, Repr

def matching (h : String) (ds : List LookupRule) := ds.filter (fun d => d.head == h)

def tableId (ds : List LookupRule) (h rel : String) :=
  if 1 < (matching h ds).length then TableId.scoped h rel else .plain rel

abbrev Address (A : Type) := String × List A

inductive Fact (A : Type) where
  | holds (id : TableId) (rank : Nat) (cells : List A)
  | folded (key : Address A)
  deriving DecidableEq, Repr

variable {A : Type} [DecidableEq A]

def installOne (ds : List LookupRule) (rows : List (Row A)) (x : Address A) : Fact A :=
  match lookup x.1 x.2 ds rows with
  | some r => .holds (tableId ds x.1 r.relation) r.rank r.cells
  | none => .folded x

def install (ds : List LookupRule) (rows : List (Row A)) (heads : List (Address A)) :=
  heads.map (installOne ds rows)

/-- A missing definition is loaded directly. A positive entry is produced
by a declared rule matching its table, every key field and its final body. -/
inductive Entry (ds : List LookupRule) (facts : List (Fact A)) : Address A → Option (Nat × A) → Prop
  | folded (x) : .folded x ∈ facts → Entry ds facts x none
  | holds (d : LookupRule) (key : List A) (n : Nat) (v : A) : d ∈ ds → key.length = d.arity →
    .holds (tableId ds d.head d.relation) n (key ++ [v]) ∈ facts → Entry ds facts (d.head,key) (some (n,v))

private theorem lookup_matching (h : String) (key : List A) (ds : List LookupRule) (rows : List (Row A)) :
    lookup h key ds rows = (matching h ds).findSome? (fun d => firstRow d.relation key d.arity rows) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    by_cases same : d.head = h <;> simp [lookup,matching,List.findSome?_cons,same,Ne.symm,lookup,matching] at ih ⊢ <;> simp_all

private theorem found {ds h key rows} {r : Row A} (ok : lookup h key ds rows = some r) :
    ∃ d ∈ ds, d.head = h ∧ firstRow d.relation key d.arity rows = some r ∧
      r.relation = d.relation ∧ key.length = d.arity ∧ ∃ v, r.cells = key ++ [v] := by
  rw [lookup_matching] at ok
  obtain ⟨d,mem,take⟩ := List.exists_of_findSome?_eq_some ok
  obtain ⟨listed,name⟩ := List.mem_filter.mp mem
  have pass := List.find?_some (p := fun x : Row A => x.relation == d.relation && rowKey d.arity x.cells == some key) take
  obtain ⟨t,k⟩ := Bool.and_eq_true_iff.mp pass
  exact ⟨d,listed,beq_iff_eq.mp name,take,beq_iff_eq.mp t,(rowKey_iff ..).mp (beq_iff_eq.mp k)⟩

private theorem single {ds : List LookupRule} {d} (member : d ∈ ds) (small : ¬1 < (matching d.head ds).length) :
    matching d.head ds = [d] := by
  have mem : d ∈ matching d.head ds := List.mem_filter.mpr ⟨member,by simp⟩
  cases eq : matching d.head ds with
  | nil => rw [eq] at mem; contradiction
  | cons a xs =>
    rw [eq] at small mem
    cases xs with
    | nil => exact congrArg (fun t => [t]) (List.mem_singleton.mp mem).symm
    | cons b xs => simp at small

/-- All rules that can consume a chosen fact agree on the source row
for their own head and key. -/
private theorem shared {rows : List (Row A)} {ds} {x : Address A} {r : Row A} {d : LookupRule} {key : List A} {v : A}
    (choice : lookup x.1 x.2 ds rows = some r) (member : d ∈ ds)
    (tag : tableId ds x.1 r.relation = tableId ds d.head d.relation)
    (shape : r.cells = key ++ [v]) (length : key.length = d.arity) :
    lookup d.head key ds rows = some r := by
  obtain ⟨original,listed,name,take,rel,len,u,cells⟩ := found choice
  have keyEq : x.2 = key := by
    have := congrArg List.dropLast (cells.symm.trans shape)
    simpa using this
  by_cases same : x.1 = d.head
  · simpa only [←same,←keyEq] using choice
  have src : ¬1 < (matching x.1 ds).length := by
    intro many
    unfold tableId at tag
    split at tag <;> split at tag <;> simp_all
  have dst : ¬1 < (matching d.head ds).length := by
    intro many; simp [tableId,src,many] at tag
  have eqRel : r.relation = d.relation := by simpa [tableId,src,dst] using tag
  rw [lookup_matching,single member dst]
  have ok : firstRow d.relation key d.arity rows = some r := by
    simpa only [←eqRel,←rel,←length,←keyEq,len] using take
  simp [ok]

theorem entry_sound {ds} {rows : List (Row A)} {heads h v} (seen : Entry ds (install ds rows heads) h v) :
    (lookup h.1 h.2 ds rows).bind result = v := by
  cases seen with
  | folded x held =>
    obtain ⟨a,_,same⟩ := List.mem_map.mp held
    unfold installOne at same; split at same <;> try contradiction
    obtain rfl := Fact.folded.inj same
    simp_all
  | holds d key n value listed len held =>
    obtain ⟨a,_,eq⟩ := List.mem_map.mp held
    unfold installOne at eq; split at eq <;> try contradiction
    rename_i r ok
    obtain ⟨tag,rfl,cells⟩ := Fact.holds.inj eq
    have hit := shared (x := a) ok listed tag cells len
    simp [hit,result,cells]

theorem entry_complete {ds rows heads} {x : Address A} (requested : x ∈ heads) :
    Entry ds (install ds rows heads) x ((lookup x.1 x.2 ds rows).bind result) := by
  have present : installOne ds rows x ∈ install ds rows heads := List.mem_map_of_mem requested
  cases ok : lookup x.1 x.2 ds rows with
  | none => exact .folded _ (by simpa [installOne,ok] using present)
  | some r =>
    obtain ⟨d,listed,name,_,rel,len,v,shape⟩ := found ok
    obtain ⟨h,key⟩ := x
    dsimp at name len shape
    subst h
    simpa [result,shape] using Entry.holds d key r.rank v listed len (by simpa [installOne,ok,rel,shape] using present)

theorem entry_iff {ds rows heads} {x : Address A} (requested : x ∈ heads) (out) :
    Entry ds (install ds rows heads) x out ↔ (lookup x.1 x.2 ds rows).bind result = out :=
  ⟨entry_sound,fun eq => eq ▸ entry_complete requested⟩

theorem source_entry_iff (S : Theory) (held : List (Row Pattern)) (heads : List (Address Pattern))
    (h : String) (key : List Pattern) (requested : (h,key) ∈ heads)
    (tables : ∀ rel, S.atoms rel = table rel held)
    (arity : ∀ r ∈ declarations S.extension, r.head = h → key.length = r.arity) (out) :
    Entry (declarations S.extension) (install (declarations S.extension) held heads) (h,key) out ↔
      S.waiting (.apply h key) = out :=
  (entry_iff requested out).trans (by rw [←lookup_source S held h key tables arity])

end Mettapedia.GSLT.Compilation.EvaluationComparison.Tables
