module

public import Batteries.Tactic.OpenPrivate
public import Mettapedia.GSLT.LanguageDef.ModuleSource.IndexedJoinCertificate
import all Mettapedia.GSLT.LanguageDef.ModuleSource.IndexedJoinCertificate
public import Std.Data.TreeSet.Lemmas
/-! # Checking ordered joins of fresh declarations

When both origin keys and exposed labels are distinct, the ordered join
is the original concatenation. This certificate checks two sets of keys
without storing declaration bodies in either set. Shared declarations
and conflicts use the general checked join and its original diagnostic.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.LanguageDef.ModuleSource.FreshJoinCertificate

open Mettapedia.GSLT.LanguageDef.ModuleAlgebra
open Std
attribute [local instance] lexOrd
open Mettapedia.GSLT.LanguageDef.ModuleSource.IndexedJoinCertificate (labelKey labelIndex)
open Mettapedia.GSLT.LanguageDef.ModuleSource.IndexedJoinCertificate (originKey)
open Mettapedia.GSLT.LanguageDef.ModuleSource.IndexedJoinCertificate (kindCode)
def freshScan {α : Type} [Ord α] : TreeSet α → List α → Bool
  | _, [] => true
  | seen,a::rest => !seen.contains a && freshScan (seen.insert a) rest
private theorem fresh_sound {α : Type} [Ord α] [TransOrd α] [LawfulEqOrd α] {l : List α} {seen : TreeSet α}
    (h : freshScan seen l = true) : l.Nodup ∧ ∀ x ∈ l, x ∉ seen := by
  induction l generalizing seen with
  | nil => simp
  | cons a rest ih =>
    simp only [freshScan,Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨unique,absent⟩ := ih h.2
    have old : a ∉ seen := fun ha => by simpa [h.1] using (TreeSet.mem_iff_contains.mp ha)
    have hd : a ∉ rest := by
      intro hx
      exact absent a hx (by simp)
    exact ⟨List.nodup_cons.mpr ⟨hd,unique⟩, fun x hx => by
      rcases List.mem_cons.mp hx with rfl | later
      · exact old
      · intro prior
        exact absent x later (by simp [prior])⟩
private theorem fresh_complete {α : Type} [Ord α] [TransOrd α] [LawfulEqOrd α] {l : List α} {seen : TreeSet α}
    (h : l.Nodup) (new : ∀ x ∈ l, x ∉ seen) : freshScan seen l = true := by
  induction l generalizing seen with
  | nil => rfl
  | cons a rest ih =>
    have absent : seen.contains a = false := Bool.eq_false_iff.mpr (fun k => new a List.mem_cons_self (TreeSet.contains_iff_mem.mp k))
    simp only [freshScan,absent,Bool.not_false,Bool.true_and]
    apply ih (List.nodup_cons.mp h).2
    intro x hx mem
    have choices : a = x ∨ x ∈ seen := (TreeSet.mem_insert.mp mem).imp_left Std.compare_eq_iff_eq.mp
    rcases choices with rfl | old
    · exact (List.nodup_cons.mp h).1 hx
    · exact new x (List.mem_cons_of_mem _ hx) old

private theorem insert_fresh (row : Item) (prior : List Item) (o : row.origin ∉ prior.map (·.origin))
    (l : row.label ∉ prior.map (·.label)) :
    List.insertCompatible? entryCompatible row prior = some (prior ++ [row]) := by
  induction prior with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at o l
    have other : row ≠ a := fun e => o.1 (congrArg (·.origin) e)
    have ok : entryCompatible a row = true := by
      simp [entryCompatible,Ne.symm o.1,Ne.symm l.1]
    simp [List.insertCompatible?,other,ok,ih o.2 l.2]
private theorem union_fresh (prior rows : List Item) (o : ((prior ++ rows).map (·.origin)).Nodup)
    (l : ((prior ++ rows).map (·.label)).Nodup) :
    List.unionCompatible? entryCompatible prior rows = some (prior ++ rows) := by
  induction rows generalizing prior with
  | nil => simp [List.unionCompatible?]
  | cons a rest ih =>
    have absent {β : Type} (f : Item → β) (h : ((prior ++ a::rest).map f).Nodup) : f a ∉ prior.map f := by
      rw [List.map_append] at h
      exact fun ha => (List.disjoint_of_nodup_append h) ha (by simp)
    have ho : (((prior ++ [a]) ++ rest).map (·.origin)).Nodup := by simpa using o
    have hl : (((prior ++ [a]) ++ rest).map (·.label)).Nodup := by simpa using l
    simpa [List.unionCompatible?,insert_fresh a prior (absent _ o) (absent _ l)] using ih (prior ++ [a]) ho hl
private theorem key_unique {α β γ : Type} {rows : List α} (f : α → β) (g : β → γ)
    (h : (rows.map (g ∘ f)).Nodup) : (rows.map f).Nodup := by
  rw [← List.map_map] at h
  exact h.of_map _
def distinctKeys (xs ys : List Item) : Bool :=
  freshScan ∅ ((xs ++ ys).map originKey) && freshScan ∅ ((xs ++ ys).map labelKey)
private theorem distinct_sound (xs ys : List Item) (h : distinctKeys xs ys = true) : joinEntries xs ys = .ok (xs ++ ys) := by
  obtain ⟨ho,hl⟩ := Bool.and_eq_true_iff.mp h
  have os : ((xs ++ ys).map (·.origin)).Nodup :=
    key_unique _ (fun o => (o.inst,kindCode o.kind,o.name)) (fresh_sound ho).1
  have ls : ((xs ++ ys).map (·.label)).Nodup :=
    key_unique _ labelIndex (fresh_sound hl).1
  have complete := union_fresh [] (xs ++ ys) (by simpa using os) (by simpa using ls)
  simp [joinEntries,orderedJoin?,orderedCheck?,complete]
theorem joinEntries_eq (xs ys : List Item) : joinEntries xs ys =
    if distinctKeys xs ys then .ok (xs ++ ys) else
      match IndexedJoinCertificate.collect (xs ++ ys) with
      | some result => .ok result
      | none => match orderedJoin? xs ys with
        | some result => .ok result
        | none => .error (.collision (firstCollision (xs ++ ys))) := by
  split
  · exact distinct_sound xs ys ‹_›
  · exact IndexedJoinCertificate.joinEntries_eq xs ys
open Mettapedia.OSLF.MeTTaIL.Syntax (TypeDecl GrammarRule)

def typeItems (n : Nat) (ds : List TypeDecl) := ds.map fun d => newItem n .sort d.name (.sort d)
def termItems (n : Nat) (ts : List GrammarRule) := ts.map fun t => newItem n .term t.label (.term t)

def typesFresh (n : Nat) (v : Value) (ds : List TypeDecl) := distinctKeys v.entries (typeItems n ds)
def termsFresh (n : Nat) (v : Value) (ts : List GrammarRule) := distinctKeys v.entries (termItems n ts)
def withTypes (n : Nat) (v : Value) (ds : List TypeDecl) := {v with entries := v.entries ++ typeItems n ds}
def withTerms (n : Nat) (v : Value) (ts : List GrammarRule) := {v with entries := v.entries ++ termItems n ts}

theorem apply_types {n : Nat} {v : Value} {ds : List TypeDecl} (h : typesFresh n v ds = true) :
    applyBlock n v (.types ds) = .ok (withTypes n v ds) := by
  have joined := distinct_sound v.entries (typeItems n ds) h
  change (do let es ← joinEntries v.entries (typeItems n ds); return {v with entries := es}) = _
  rw [joined]
  rfl

theorem apply_terms {n : Nat} {v : Value} {ts : List GrammarRule} (h : termsFresh n v ts = true) :
    applyBlock n v (.terms ts []) = .ok (withTerms n v ts) := by
  have joined := distinct_sound v.entries (termItems n ts) h
  unfold termItems at joined
  simp only [applyBlock,applyBlock.add,joined,bind,Except.bind,pure,Except.pure,List.append_nil]
  rfl

/-- The identifiers checked by a block of authored rewrites. The row
bodies do not need to be traversed to certify a wholly fresh block. -/
def freshRewriteNames (inst : Nat) (v : Value) (names : List String) : Bool :=
  freshScan ∅ (v.entries.map originKey ++ names.map fun n => (inst,kindCode .rewrite,n)) &&
    freshScan ∅ (v.entries.map labelKey ++ names.map fun n => ((kindCode .rewrite,n),inst))

def freshRewrites (inst : Nat) (v : Value) (rows : List Mettapedia.OSLF.MeTTaIL.Syntax.RewriteRule) :=
  freshRewriteNames inst v (rows.map (·.name))

def withRewrites (inst : Nat) (v : Value) (rows : List Mettapedia.OSLF.MeTTaIL.Syntax.RewriteRule) : Value :=
  let appended := rows.map fun r => newItem inst .rewrite r.name
    (.rewrite (Lexical.rewrite v r))
  { v with entries := v.entries ++ appended, literalScopes := Lexical.Collections.scopes v appended }

theorem apply_rewrites {inst : Nat} {v : Value} {rows : List Mettapedia.OSLF.MeTTaIL.Syntax.RewriteRule}
    (h : freshRewrites inst v rows = true) :
    applyBlock inst v (.rewrites rows) = .ok (withRewrites inst v rows) := by
  let extra := rows.map fun r => newItem inst .rewrite r.name
    (.rewrite (Lexical.rewrite v r))
  have keys : distinctKeys v.entries extra = true := by
    simpa [distinctKeys,freshRewrites,freshRewriteNames,extra,List.map_append,List.map_map,originKey,labelKey,labelIndex,newItem,Kind.atInstance,Function.comp_def] using h
  have joined := distinct_sound v.entries extra keys
  change (do let es ← joinEntries v.entries extra
             return {v with entries := es, literalScopes := Lexical.Collections.scopes v extra}) = _
  rw [joined]
  rfl

def labelText (k : Nat × String) := toString k.1 ++ ":" ++ k.2
def keys (v : Value) := v.entries.map fun e => labelText (labelKey e).1
def origins (v : Value) := v.entries.map fun e => labelText (originKey e).2
def sortName (d : TypeDecl) := labelText (kindCode .sort,d.name)
def termName (g : GrammarRule) := labelText (kindCode .term,g.label)
def rewriteName (s : String) := labelText (kindCode .rewrite,s)

private theorem checkedKeys (os : List (Nat × Nat × String)) (ls : List ((Nat × String) × Nat))
    (same : os.map (fun o => labelText o.2) = ls.map (fun k => labelText k.1)) (unique : (ls.map (fun k => labelText k.1)).Nodup) :
    (freshScan ∅ os && freshScan ∅ ls) = true := by
  have ho : os.Nodup := List.Nodup.of_map (fun o => labelText o.2) (same ▸ unique)
  have hl := List.Nodup.of_map (fun k : (Nat × String) × Nat => labelText k.1) unique
  exact Bool.and_eq_true_iff.mpr ⟨fresh_complete ho (by simp), fresh_complete hl (by simp)⟩

/-- A single distinctness certificate licenses a source extension with a
sort, constructor and rewrite block in order. Projecting the key to its kind and
name gives a sufficient distinctness check, even for instance-local rules. -/
theorem three_blocks (n : Nat) (v : Value) (ds : List TypeDecl) (ts : List GrammarRule) (ns : List String)
    (same : origins v = keys v)
    (unique : (((keys v ++ ds.map sortName) ++ ts.map termName) ++ ns.map rewriteName).Nodup) :
    typesFresh n v ds = true ∧ termsFresh n (withTypes n v ds) ts = true ∧
      freshRewriteNames n (withTerms n (withTypes n v ds) ts) ns = true := by
  have ht := unique.of_append_left
  have hs := ht.of_append_left
  simp only [keys,origins] at same unique ht hs
  constructor
  · apply checkedKeys <;> simp only [List.map_append,List.map_map,Function.comp_def,typeItems]
    · rw [same]
      rfl
    · exact hs
  constructor
  · apply checkedKeys <;> simp only [List.map_append,List.map_map,Function.comp_def,withTypes,termItems,typeItems]
    · rw [same]
      rfl
    · exact ht
  · apply checkedKeys <;> simp only [List.map_append,List.map_map,Function.comp_def,withTerms,withTypes,typeItems,termItems]
    · rw [same]
      rfl
    · exact unique

end Mettapedia.GSLT.LanguageDef.ModuleSource.FreshJoinCertificate
