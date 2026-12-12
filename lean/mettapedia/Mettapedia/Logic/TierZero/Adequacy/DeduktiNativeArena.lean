module

public import Mettapedia.Logic.TierZero.Adequacy.Dedukti

/-! Addressed lambda-Pi syntax shared by a live typed occurrence store. Every
allocated child precedes its parent. The tree relation is used only in proofs. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiNative
open Mettapedia.GSLT.LanguageDef LF LFTyping

inductive Head where | app | lam | pi deriving Repr, DecidableEq

def Head.join : Head → Term → Term → Term
  | .app => Term.app
  | .lam => Term.lam
  | .pi => Term.pi

def Head.inner : Head → Nat → Nat
  | .app, k => k
  | .pi, k | .lam, k => k+1

inductive Node where
  | sort (s : Srt)
  | var (index : Nat)
  | con (name : String)
  | bin (head : Head) (left right : Nat)
  deriving Repr, DecidableEq

def Node.children : Node → List Nat
  | .bin _ l r => [l,r]
  | _ => []

structure Arena where
  rows : Array Node := #[]
  distinct : rows.toList.Nodup := by decide
  earlier : ∀ (i : Nat) n, rows[i]? = some n → ∀ j ∈ n.children, j < i := by simp

inductive Reads (g : Arena) : Nat → Term → Prop where
  | sort : g.rows[i]? = some (.sort s) → Reads g i (.srt s)
  | var : g.rows[i]? = some (.var k) → Reads g i (.var k)
  | con : g.rows[i]? = some (.con n) → Reads g i (.con n)
  | bin : g.rows[i]? = some (.bin head l r) → Reads g l a → Reads g r b →
      Reads g i (head.join a b)

structure Extends (g h : Arena) : Prop where
  row : ∀ {i : Nat} {n}, g.rows[i]? = some n → h.rows[i]? = some n

theorem Extends.refl (g : Arena) : Extends g g := ⟨id⟩
theorem Extends.trans (a : Extends g h) (b : Extends h t) : Extends g t := ⟨fun hit => b.row (a.row hit)⟩

theorem Reads.later (h : Reads g i t) (e : Extends g g') : Reads g' i t := by
  induction h with
  | sort r => exact .sort (e.row r)
  | var r => exact .var (e.row r)
  | con r => exact .con (e.row r)
  | bin r _ _ l q => exact .bin (e.row r) l q

theorem Reads.live (h : Reads g i t) : i < g.rows.size := by
  cases h with
  | sort r | var r | con r | bin r _ _ => exact (Array.getElem?_eq_some_iff.mp r).1

theorem Reads.unique (left : Reads g i x) (right : Reads g i y) : x = y := by
  induction left generalizing y with
  | sort r | var r | con r =>
    cases right <;> simp_all
  | bin r _ _ il ir =>
    cases right with
    | sort _ | var _ | con _ => simp_all
    | bin r' l' q' =>
      obtain ⟨rfl,rfl,rfl⟩ := Node.bin.inj (Option.some.inj (r.symm.trans r'))
      rw [il l',ir q']

private theorem same_index {g : Arena} {i j : Nat} {n : Node} (a : g.rows[i]? = some n) (b : g.rows[j]? = some n) : i = j := by
  have x : g.rows.toList[i]? = some n := by simpa using a
  have y : g.rows.toList[j]? = some n := by simpa using b
  obtain ⟨li,lr⟩ := List.getElem?_eq_some_iff.mp x
  obtain ⟨lj,jr⟩ := List.getElem?_eq_some_iff.mp y
  rcases Nat.lt_trichotomy i j with l | eq | r
  · exact False.elim (g.distinct.rel_getElem_of_lt li lj l (lr.trans jr.symm))
  · exact eq
  · exact False.elim (g.distinct.rel_getElem_of_lt lj li r (jr.trans lr.symm))

theorem Reads.canonical (a : Reads g i x) (b : Reads g j y) (same : x = y) : i = j := by
  induction a generalizing j y with
  | sort r | var r | con r =>
    cases b with
    | sort s | var s | con s => solve | cases same | cases same; exact same_index r s
    | @bin _ _ _ _ _ head _ _ _ => cases head <;> contradiction
  | @bin i l x r y h row _ _ il ir =>
    cases b with
    | sort _ | var _ | con _ => cases h <;> contradiction
    | @bin _ l' x' r' y' h' row' a' b' =>
      cases h <;> cases h' <;> simp only [Head.join] at same <;> try contradiction
      all_goals
        injection same with px py
        cases il a' px; cases ir b' py
        exact same_index row row'

theorem readable (g : Arena) (i : Nat) (live : i < g.rows.size) : ∃ t, Reads g i t := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have rd := Array.getElem?_eq_getElem (xs := g.rows) live
    cases s : g.rows[i] with
    | sort k => exact ⟨_,.sort (rd.trans (congrArg some s))⟩
    | var k => exact ⟨_,.var (rd.trans (congrArg some s))⟩
    | con k => exact ⟨_,.con (rd.trans (congrArg some s))⟩
    | bin h l r =>
      have row := rd.trans (congrArg some s)
      have ll := g.earlier i _ row l (by simp [Node.children])
      have rr := g.earlier i _ row r (by simp [Node.children])
      obtain ⟨x,a⟩ := ih l ll (lt_trans ll live)
      obtain ⟨y,b⟩ := ih r rr (lt_trans rr live)
      exact ⟨_,.bin row a b⟩

/-- A builder result retains all old addresses even when interning hits. -/
structure Built (g : Arena) where
  arena : Arena
  addr : Nat
  grows : Extends g arena
  live : addr < arena.rows.size

def Built.after (e : Extends g h) (value : Built h) : Built g :=
  ⟨value.arena,value.addr,e.trans value.grows,value.live⟩

def keep (g : Arena) (i : Nat) : Option (Built g) :=
  if live : i < g.rows.size then some ⟨g,i,.refl _,live⟩ else none

def put (g : Arena) (n : Node) (valid : ∀ c ∈ n.children, c < g.rows.size) : Built g :=
  match seen : g.rows.findIdx? (fun r => decide (r = n)) with
  | some i =>
    have ok := (Array.findIdx?_eq_some_iff_getElem.mp seen).1
    ⟨g,i,.refl _,ok⟩
  | none =>
    have absent : n ∉ g.rows.toList := by
      intro present
      have fail := (Array.findIdx?_eq_none_iff.mp seen) n (by simpa using present)
      simp at fail
    have unique : (g.rows.push n).toList.Nodup := by
      simp only [Array.toList_push,List.nodup_append,List.nodup_singleton,true_and]
      refine ⟨g.distinct,?_⟩
      intro a mem b singleton eq
      exact absent (List.mem_singleton.mp singleton ▸ eq ▸ mem)
    let h : Arena := ⟨g.rows.push n,unique, by
      intro i k row j child
      by_cases last : i = g.rows.size
      · subst i; cases Option.some.inj (Array.getElem?_push_size.symm.trans row)
        exact valid j child
      · exact g.earlier i k (by simpa [Array.getElem?_push,last] using row) j child⟩
    ⟨h,g.rows.size,⟨fun {i k} prior => by
      change (g.rows.push n)[i]? = some k
      rw [Array.getElem?_push_lt (Array.getElem?_eq_some_iff.mp prior).1]
      exact congrArg some (Array.getElem?_eq_some_iff.mp prior).2⟩,by simp [h]⟩

theorem put_row {g : Arena} (n : Node) (valid) :
    (put g n valid).arena.rows[(put g n valid).addr]? = some n := by
  unfold put; split
  · rename_i i h
    obtain ⟨lt,eq,_⟩ := Array.findIdx?_eq_some_iff_getElem.mp h
    exact Array.getElem?_eq_some_iff.mpr ⟨lt,by simpa using eq⟩
  · exact Array.getElem?_push_size

def make (g : Arena) (n : Node) : Option (Built g) :=
  if ok : ∀ c ∈ n.children, c < g.rows.size then some (put g n ok) else none

theorem make_ok {g : Arena} (n : Node) (ok : ∀ c ∈ n.children, c < g.rows.size) :
    ∃ h, make g n = some h ∧ h.arena.rows[h.addr]? = some n :=
  ⟨put g n ok,by unfold make; rw [dite_eq_left ok],put_row n ok⟩

theorem sort_ok (g : Arena) (s : Srt) : ∃ h, make g (.sort s) = some h ∧ Reads h.arena h.addr (.srt s) := by
  obtain ⟨h,r,atH⟩ := make_ok (g := g) (.sort s) (by simp [Node.children])
  exact ⟨h,r,.sort atH⟩

theorem var_ok (g : Arena) (k : Nat) : ∃ h, make g (.var k) = some h ∧ Reads h.arena h.addr (.var k) := by
  obtain ⟨h,r,atH⟩ := make_ok (g := g) (.var k) (by simp [Node.children])
  exact ⟨h,r,.var atH⟩

theorem con_ok (g : Arena) (c : String) : ∃ h, make g (.con c) = some h ∧ Reads h.arena h.addr (.con c) := by
  obtain ⟨h,r,atH⟩ := make_ok (g := g) (.con c) (by simp [Node.children])
  exact ⟨h,r,.con atH⟩

theorem bin_ok (g : Arena) (h : Head) (l : Reads g i a) (r : Reads g j b) :
    ∃ out, make g (.bin h i j) = some out ∧ Reads out.arena out.addr (h.join a b) := by
  obtain ⟨out,run,atH⟩ := make_ok (g := g) (.bin h i j) (by simpa [Node.children] using And.intro l.live r.live)
  exact ⟨out,run,.bin atH (l.later out.grows) (r.later out.grows)⟩

end Mettapedia.Logic.TierZero.Adequacy.DeduktiNative
