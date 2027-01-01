module

public import Mettapedia.GSLT.Compilation.PositionedEvaluationRunner
public import Std.Data.HashMap.Lemmas

/-! # Reusing contractions at a shared metagraph node

The table stores the full ordered matcher output for a node at one language
and relation environment. Selecting a demanded port, admitting a contraction
and rebuilding the enclosing value depend on the current occurrence. A hit
therefore reuses only the matcher output. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.PositionedEvaluation
open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (stepsAt Witness)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open Control.AuthoredEvaluation (Machine Root)
open EvaluationMetagraphValues (tree term_tree term?)

abbrev Candidates := List (Witness × Pattern)
def candidates (l : LanguageDef.Source) (env : RelationEnv) (t : Tree) : Candidates :=
  match term? t with
  | none => []
  | some r => stepsAt env l 1 r

structure Memo {A : Type} (compute : Tree → List (A × Pattern)) (values : List Tree) where
  entries : Std.HashMap Nat (List (A × Pattern))
  valid : ∀ (i : Nat) rows, entries[i]? = some rows → ∃ t, values[i]? = some t ∧ rows = compute t

variable {A : Type} {compute : Tree → List (A × Pattern)} {values : List Tree}
namespace Memo
def empty (compute : Tree → List (A × Pattern)) (values : List Tree) : Memo compute values :=
  ⟨∅,by simp⟩

def insert (c : Memo compute values) (i : Nat) (t : Tree) (at_ : values[i]? = some t)
    (rows : List (A × Pattern)) (answer : rows = compute t) : Memo compute values where
  entries := c.entries.insert i rows
  valid := by
    intro j rs get
    by_cases same : i = j
    · subst j
      exact ⟨t,at_,(by simpa using get.symm : rs = rows).trans answer⟩
    · exact c.valid j rs (by simpa [Std.HashMap.getElem?_insert,same] using get)

def fetch (c : Memo compute values) (i : Nat) : List (A × Pattern) × Memo compute values :=
  match c.entries[i]? with
  | some rows => (rows,c)
  | none =>
    match at_ : values[i]? with
    | none => ([],c)
    | some t =>
      let rows := compute t
      (rows,c.insert i t at_ rows rfl)

theorem fetch_hit (c : Memo compute values) {i : Nat} {rows : List (A × Pattern)} (hit : c.entries[i]? = some rows) :
    c.fetch i = (rows,c) := by simp [fetch,hit]

theorem fetch_records (c : Memo compute values) {i : Nat} {t : Tree} (at_ : values[i]? = some t) :
    (c.fetch i).1 = compute t ∧ (c.fetch i).2.entries[i]? = some (compute t) := by
  cases h : c.entries[i]? with
  | none =>
    have result : c.fetch i = (compute t,c.insert i t at_ (compute t) rfl) := by
      simp only [fetch,h]
      split
      · rename_i unavailable
        rw [at_] at unavailable
        contradiction
      · rename_i value read
        obtain rfl := Option.some.inj (read.symm.trans at_)
        rfl
    simp [result,insert]
  | some rs =>
    obtain ⟨v,hv,rfl⟩ := c.valid i rs h
    obtain rfl := Option.some.inj (hv.symm.trans at_)
    simp [fetch,h]

/-- The append-only storage invariant is sufficient even for an edit
made by another participant outside the evaluation strategy. -/
def ofPrefix {later : List Tree} (c : Memo compute values) (prefix_ : values <+: later) : Memo compute later where
  entries := c.entries
  valid := by
    intro i rows found
    obtain ⟨t,view,same⟩ := c.valid i rows found
    obtain ⟨extra,h⟩ := prefix_
    exact ⟨t,by rw [←h]; exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp view).choose).trans view,same⟩

end Memo

variable {O : Type} [DecidableEq O]
/-- Permission is recomputed from the current root and strategy before
consulting the shared table. Each candidate edit is applied to this root. -/
def atPortUsing (m : Machine) (w : World O) (o : O) (p : Path)
    (c : Memo compute w.values) : List (A × Tree) × Memo compute w.values :=
  let site : Option (Tree × Nat) := do
    let root ← w.sees o
    let s ← term? root
    let (q,_) ← selected m.spec.declaration s
    if q = p then
      let i ← follow? w.heap (w.roots.target o) p
      some (root,i)
    else none
  match site with
  | none => ([],c)
  | some (root,i) =>
    let (rows,updated) := c.fetch i
    (replaceResults root p rows,updated)

abbrev atPort (m : Machine) (env : RelationEnv) (w : World O) (o : O) (p : Path)
    (c : Memo (candidates m.language env) w.values) := atPortUsing m w o p c

theorem handle_of_selection (m : Machine) (env : RelationEnv) {w : World O} {o : O} {s r : Pattern} {p : Path}
    (root : w.sees o = some (tree s)) (pick : selected m.spec.declaration s = some (p,r)) :
    ∃ i, follow? w.heap (w.roots.target o) p = some i ∧ w.values[i]? = some (tree r) := by
  have entry : w.values[w.roots.target o]? = some (tree s) := by
    by_cases live : o ∈ w.roots.live
    · simpa [World.sees,Roots.read,live] using root
    · simp [World.sees,Roots.read,live] at root
  exact Option.bind_eq_some_iff.mp ((follow_exact w.layout entry p).trans (at_selection m env pick).1)

/-- The whole list agrees, including repeated destinations and the evidence
for each firing. The caller may use any table built for this snapshot. -/
theorem atPort_exact (m : Machine) (env : RelationEnv) (w : World O) (o : O) (s : Pattern) (p : Path)
    (c : Memo (candidates m.language env) w.values) (root : w.sees o = some (tree s)) :
    (atPort m env w o p c).1 = edits m env (tree s) p := by
  cases pick : selected m.spec.declaration s with
  | none => simp [atPort,atPortUsing,edits,root,term_tree,pick]
  | some pair =>
    obtain ⟨q,r⟩ := pair
    by_cases same : q = p
    · subst q
      obtain ⟨i,at_,val⟩ := handle_of_selection m env root pick
      simp [atPort,atPortUsing,edits,root,term_tree,pick,at_,(c.fetch_records val).1,candidates]
    · simp [atPort,atPortUsing,edits,root,term_tree,pick,same]

theorem atPort_source (m : Machine) (env : RelationEnv) (w : World O) (o : O) (s : Pattern) (p : Path)
    (c : Memo (candidates m.language env) w.values) (root : w.sees o = some (tree s)) (dest : Tree) :
    (∃ witness, (witness,dest) ∈ (atPort m env w o p c).1) ↔
      ∃ v, sourceAt m.spec.declaration (Root env m.language m.spec) s p v ∧ tree v = dest := by
  rw [atPort_exact m env w o s p c root,edits_exact]

/-- The selected address determines the world edit. Its handle determines
the candidate list for this lookup, as well as the next hit at the handle. -/
theorem selected_entry (m : Machine) (w : World O) (o : O) (s r : Pattern) (p : Path)
    (c : Memo compute w.values) (root : w.sees o = some (tree s))
    (pick : selected m.spec.declaration s = some (p,r)) :
    ∃ i, follow? w.heap (w.roots.target o) p = some i ∧ w.values[i]? = some (tree r) ∧
      (atPortUsing m w o p c).1 = replaceResults (tree s) p (compute (tree r)) ∧
      (atPortUsing m w o p c).2.entries[i]? = some (compute (tree r)) := by
  obtain ⟨i,at_,val⟩ := handle_of_selection m RelationEnv.empty root pick
  exact ⟨i,at_,val,by simp [atPortUsing,root,term_tree,pick,at_,(c.fetch_records val).1],
    by simpa [atPortUsing,root,term_tree,pick,at_] using (c.fetch_records val).2⟩

theorem atPort_physical (m : Machine) (env : RelationEnv) (w : World O) (o : O) (s v : Pattern) (p : Path)
    (c : Memo (candidates m.language env) w.values) (root : w.sees o = some (tree s)) :
    (∃ h, (h,tree v) ∈ (atPort m env w o p c).1) ↔
      ∃ output, physical m.spec.declaration (Root env m.language m.spec) w o p output ∧ output.sees o = some (tree v) := by
  rw [atPort_source m env w o s p c root,physical_exact _ _ _ _ _ _ _ root]
  exact ⟨fun ⟨v',move,equal⟩ => EvaluationMetagraphValues.tree_injective equal ▸ move,
    fun move => ⟨v,move,rfl⟩⟩

/-- Each address keeps its own place in the query, even when two addresses
end at the same heap node. The input list may repeat an address. -/
def batch (m : Machine) (w : World O) : List (O × Path) → Memo compute w.values →
    List ((O × Path) × (A × Tree)) × Memo compute w.values
  | [],c => ([],c)
  | a :: rest,c =>
    let (here,updated) := atPortUsing m w a.1 a.2 c
    let (later,final_) := batch m w rest updated
    (here.map (fun entry => (a,entry)) ++ later,final_)

theorem batch_exact (m : Machine) (env : RelationEnv) (w : World O) (addresses : List (O × Path))
    (root : ∀ a ∈ addresses, ∃ s, w.sees a.1 = some (tree s)) (c : Memo (candidates m.language env) w.values) :
    (batch m w addresses c).1 = addresses.flatMap (fun a =>
      ((w.sees a.1).toList.flatMap (fun v => edits m env v a.2)).map (fun h => (a,h))) := by
  induction addresses generalizing c with
  | nil => rfl
  | cons a rest ih =>
    obtain ⟨s,get⟩ := root a List.mem_cons_self
    have one := atPort_exact m env w a.1 s a.2 c get
    simp only [batch,List.flatMap_cons,get,Option.toList_some,List.flatMap_nil,List.append_nil]
    rw [←one,ih (fun x mem => root x (List.mem_cons_of_mem _ mem))]

/-- Two live roots can address the same node. The scan is stored on the
first access and the second fetch is a hit. Each occurrence still attaches
its own address to the full word. -/
theorem shared_root_batch (m : Machine) (w : World O) (a b : O) (s : Pattern) (i : Nat)
    (first : w.sees a = some (tree s)) (second : w.sees b = some (tree s))
    (pick : selected m.spec.declaration s = some ([],s))
    (ia : follow? w.heap (w.roots.target a) [] = some i) (ib : follow? w.heap (w.roots.target b) [] = some i)
    (at_ : w.values[i]? = some (tree s)) (scan : Tree → List (A × Pattern)) :
    let here := replaceResults (tree s) [] (scan (tree s))
    let out := batch m w [(a,[]),(b,[])] (Memo.empty scan w.values)
    out.1 = here.map (fun x => ((a,[]),x)) ++ here.map (fun x => ((b,[]),x)) ∧ out.2.entries.size = 1 := by
  let c := Memo.empty scan w.values
  have cold : c.fetch i = (scan (tree s), c.insert i (tree s) at_ (scan (tree s)) rfl) := by
    simp only [Memo.fetch,c,Memo.empty,Std.HashMap.getElem?_empty]
    split
    · rename_i miss; rw [at_] at miss; contradiction
    · rename_i t read
      obtain rfl := Option.some.inj (read.symm.trans at_)
      rfl
  have warm : (c.insert i (tree s) at_ (scan (tree s)) rfl).entries[i]? = some (scan (tree s)) := by
    simp [Memo.insert]
  have site (q : O) (view : w.sees q = some (tree s)) (addr : follow? w.heap (w.roots.target q) [] = some i)
      (cache : Memo scan w.values) : atPortUsing m w q [] cache =
        (replaceResults (tree s) [] (cache.fetch i).1,(cache.fetch i).2) := by
    simp [atPortUsing,view,term_tree,pick,addr]
  change ((batch m w [(a,[]),(b,[])] c).1 = _) ∧ (batch m w [(a,[]),(b,[])] c).2.entries.size = 1
  simp only [batch,site a first ia,site b second ib,cold,Memo.fetch_hit _ warm,List.append_nil]
  simp [c,Memo.insert,Memo.empty,Std.HashMap.size_insert]

end Mettapedia.GSLT.Compilation.PositionedEvaluation
