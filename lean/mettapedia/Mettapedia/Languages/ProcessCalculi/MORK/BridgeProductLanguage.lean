module

public import Mettapedia.Languages.ProcessCalculi.MORK.BridgeProductSelectionMany
public import Mettapedia.Machines.PolyCursor

/-!
# From a navigable finite trie to the language of a product

Acceptance after following a word and membership in the support of
a completed traversal are related here by lookup. This transports the
polynomial word-cursor product to the direct occurrence enumeration.
The leaf-only language law concerns *complete* words. For the raw
stitched view the language also contains the intermediate positions.

The support map deliberately forgets answer identities and ordering.
The selection theorems retain the order and multiplicity of the
concatenated words. Observing the split itself requires keeping the
pair before projecting to concatenation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.MORK.BridgeProductAdmission.Language

open Mettapedia.Machines.PolyCursor
open Mettapedia.OSLF.PathMap.Trie FTrie
open Mettapedia.OSLF.PathMap.FTrie (subtreeAt_append rootVal?_subtreeAt_eq_lookup)
open Mettapedia.Machines.Cursor.Polling
open ZipperPolling (Path Entry)

def cursor : Cursor UInt8 (FTrie Unit) where
  acc t := t.rootVal? = some ()
  step t b := t.subtreeAt [b]

def support (xs : List (Entry Unit)) : Set Path := {p | (p,()) ∈ xs}

theorem navigate (t : FTrie Unit) (p : Path) :
    cursor.run t p = t.subtreeAt p := by
  induction p generalizing t with
  | nil => exact (subtreeAt_nil _).symm
  | cons b p ih =>
    change cursor.run (t.subtreeAt [b]) p = _
    rw [ih,subtreeAt_append]
    rfl

theorem recognizes (t : FTrie Unit) (p : Path) :
    p ∈ cursor.lang t ↔ t.lookup p = some () := by
  change (cursor.run t p).rootVal? = some () ↔ _
  rw [navigate,rootVal?_subtreeAt_eq_lookup]

theorem supported (t : FTrie Unit) (ordered : t.Sorted) :
    support t.entries = cursor.lang t := by
  ext p
  rw [recognizes]
  exact ⟨t.entries_mem_lookup p () ordered,t.lookup_mem_entries p ()⟩

theorem rows_support (xs ys : List (Entry Unit)) :
    support (rows xs ys) = Set.image2 (· ++ ·) (support xs) (support ys) := by
  ext p
  constructor
  · intro h
    obtain ⟨⟨⟨x,⟨⟩⟩,⟨y,⟨⟩⟩⟩,mem,e⟩ := List.mem_map.mp h
    have parts := List.mem_product.mp mem
    exact ⟨x,parts.1,y,parts.2,congrArg Prod.fst e⟩
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact List.mem_map.mpr ⟨((x,()),(y,())),List.mem_product.mpr ⟨hx,hy⟩,rfl⟩

theorem full {l r : FTrie Unit} (a : l.Sorted) (b : r.Sorted) :
    support (rows l.entries r.entries) = (depProd cursor cursor (fun _ => r)).lang (l,[],∅) := by
  rw [rows_support,supported _ a,supported _ b,lang_prod]

theorem ends_at_leaf {t : FTrie Unit} (law : Leaves t) (p : Path)
    (read : t.lookup p = some ()) :
    t.subtreeAt p = .node (some ()) [] := by
  induction p generalizing t with
  | nil =>
    rw [subtreeAt_nil]
    cases law with
    | empty | fork => cases read
    | tip => rfl
  | cons b p ih =>
    rw [show b::p = [b]++p from rfl,← subtreeAt_append]
    exact ih (law.child b) (by rwa [subtreeAt_lookup])

theorem prefix_free {t : FTrie Unit} (law : Leaves t) : PrefixFree (cursor.lang t) := by
  intro u found v longer
  rw [recognizes] at found longer
  rw [← subtreeAt_lookup,ends_at_leaf law u found] at longer
  cases v with
  | nil => rfl
  | cons => cases longer

/-- The guarded *machine* supplies the support of the full cursor
product as well as that of the polynomial construction at leaves. -/
theorem selected_language {l r : FTrie Unit} (coded : Leaves l) (proper : l.rootVal? = none)
    (left : l.Sorted) (right : r.Sorted) {n answers t}
    (seen : Reads (select (complete l r) ZipperPolling.pull) .all
      (ZipperPolling.start (stitched l r)) n answers .exhausted t) :
    support answers = (depProd cursor cursor (fun _ => r)).lang (l,[],∅) ∧
      support answers = leafConcat (cursor.lang l) (fun _ => cursor.lang r) := by
  rw [(seen.unique (charged coded proper left r)).2.1,full left right,
    leafConcat_eq_of_prefixFree _ _ (prefix_free coded),lang_depProd]
  exact ⟨rfl,rfl⟩

/-- The raw traversal keeps a separate copy of the first factor at
every boundary. Support forgets whether two payloads were equal. -/
theorem raw_language {l r : FTrie Unit} (coded : Leaves l) (proper : l.rootVal? = none)
    (left : l.Sorted) (right : r.Sorted) :
    support (stitched l r).entries = cursor.lang l ∪
      (depProd cursor cursor (fun _ => r)).lang (l,[],∅) := by
  have add : support (r.withRootValue ()).entries = insert [] (cursor.lang r) := by
    rw [← supported r right]
    ext p
    cases r with
    | empty => simp [support,withRootValue,FTrie.singleton,entries,entriesChildren]
    | node v cs =>
      cases v <;> simp [support,withRootValue,entries]
  rw [visible coded proper,rows_support,add,supported l left,lang_prod]
  ext w
  constructor
  · rintro ⟨x,h,y,(rfl|inR),rfl⟩
    · exact .inl (by simpa using h)
    · exact .inr ⟨x,h,y,inR,rfl⟩
  · rintro (hit|⟨x,h,y,k,rfl⟩)
    · exact ⟨w,hit,[],.inl rfl,List.append_nil _⟩
    · exact ⟨x,h,y,.inr k,rfl⟩

end Mettapedia.Languages.ProcessCalculi.MORK.BridgeProductAdmission.Language
