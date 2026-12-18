module

public import Mettapedia.GSLT.Compilation.Correctness.FormationActionReader

/-!
# All legal positions in a transport plan

Judgment lookup fixes a declaration slot. Inferences compare at the
chosen collection reading, with the entire ordered premise tree and
binder telescope. A promoted equation additionally compares its carrier,
indices, guards, rule and mapped equation address. Its clause number
starts after the ordinary clauses of the receiving stage.

Positions are chosen independently. Distinct source sites may have
the same image, and equal target clauses can have different positions.
The search emits full tables. A shorter table has identity defaults.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FormationLaws.Transport.Plan

open Mettapedia.GSLT.LanguageDef (mapEquation)
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning (declIndex)
open AuthoredStages.Structural (Table)

variable (P Q : Stage) (symbols : Table) (laws : List Nat)

def headTargets (i : Fin P.heads.length) :=
  let decl := declaration symbols.symbols (P.heads.get i)
  (List.range Q.heads.length).filter fun j =>
    decide (Q.heads[j]? = some decl ∧ (declIndex Q.heads decl.name).map Fin.val = some j)

def originalTargets (i : Fin P.original.length) :=
  let row := inference symbols.symbols (P.original.get i)
  (List.range Q.original.length).filter fun j => decide (Q.original[j]? = some row)

def promotedTargets (i : Fin P.promoted.length) :=
  let row := law symbols.symbols (atIndex laws) (P.promoted.get i)
  (List.finRange Q.promoted.length).filterMap fun j =>
    if Q.promoted.get j = row then some (Q.original.length + j.val) else none

theorem head_iff (i : Fin P.heads.length) (j : Nat) :
    j ∈ headTargets P Q symbols i ↔
      let decl := declaration symbols.symbols (P.heads.get i)
      Q.heads[j]? = some decl ∧ (declIndex Q.heads decl.name).map Fin.val = some j := by
  simp only [headTargets,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨(List.getElem?_eq_some_iff.mp h.1).choose,h⟩⟩

theorem original_iff (i : Fin P.original.length) (j : Nat) :
    j ∈ originalTargets P Q symbols i ↔
      Q.original[j]? = some (inference symbols.symbols (P.original.get i)) := by
  simp only [originalTargets,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨(List.getElem?_eq_some_iff.mp h).choose,h⟩⟩

theorem promoted_iff (i : Fin P.promoted.length) (k : Nat) :
    k ∈ promotedTargets P Q symbols laws i ↔
      ∃ j : Fin Q.promoted.length, k = Q.original.length + j.val ∧
        Q.promoted.get j = law symbols.symbols (atIndex laws) (P.promoted.get i) := by
  simp only [promotedTargets,List.mem_filterMap,List.mem_finRange,true_and]
  apply exists_congr
  intro j
  split <;> simp_all [eq_comm]

abbrev count (P : Stage) := P.original.length + P.promoted.length

theorem count_eq : count P = P.rules.length := by
  change _ = (P.original ++ P.promoted.map Record.inference).length
  simp [count]

def ruleTargets : Fin (count P) → List Nat :=
  Fin.addCases (originalTargets P Q symbols) (promotedTargets P Q symbols laws)

private theorem independently {α : Type} (targets : α → List Nat) (is : List α) (xs : List Nat) :
    xs ∈ is.mapM targets ↔ List.Forall₂ (fun i j => j ∈ targets i) is xs := by
  induction is generalizing xs with
  | nil => cases xs <;> simp
  | cons i is ih =>
    rw [List.mapM_cons]
    simp only [bind,pure,List.mem_flatMap,List.mem_singleton,ih]
    constructor
    · rintro ⟨j,hit,js,rest,rfl⟩
      exact .cons hit rest
    · intro h
      cases h with
      | cons hit rest => exact ⟨_,hit,_,rest,rfl⟩

private theorem positions {n : Nat} (targets : Fin n → List Nat) (xs : List Nat) :
    xs ∈ (List.finRange n).mapM targets ↔
      xs.length = n ∧ ∀ i, atIndex xs i.val ∈ targets i := by
  rw [independently,List.forall₂_iff_get]
  constructor
  · rintro ⟨len,all⟩
    have size : xs.length = n := by simpa using len.symm
    refine ⟨size,fun i => ?_⟩
    have hi : i.val < xs.length := i.isLt.trans_eq size.symm
    have entry := all i.val (by simp) hi
    simpa [atIndex,hi] using entry
  · rintro ⟨len,all⟩
    refine ⟨by simp [len],fun j bound inside => ?_⟩
    have entry := all ⟨j,inside.trans_eq len⟩
    simpa [atIndex,inside] using entry

theorem local_iff (d : Plan) :
    d.Legal P Q ↔
      (∀ h ∈ (language P.program.rows).equations,
        mapEquation d.symbols.symbols h ∈ (language Q.program.rows).equations) ∧
      (∀ i, atIndex d.heads i.val ∈ headTargets P Q d.symbols i) ∧
      (∀ i, atIndex d.rules i.val ∈ ruleTargets P Q d.symbols d.laws i) := by
  simp only [Legal,Declared,head_iff]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨first,last⟩ i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simpa [ruleTargets,original_iff] using first j
    · intro j
      simpa [ruleTargets,promoted_iff] using last j
  · intro all
    exact ⟨fun i => by simpa [ruleTargets,original_iff] using all (Fin.castAdd P.promoted.length i),
      fun i => by simpa [ruleTargets,promoted_iff] using all (Fin.natAdd P.original.length i)⟩

def search (P Q : Stage) (symbols : Table := {}) (laws : List Nat := []) : List Plan :=
  if ∀ h ∈ (language P.program.rows).equations,
      mapEquation symbols.symbols h ∈ (language Q.program.rows).equations then do
    let hs ← (List.finRange P.heads.length).mapM (headTargets P Q symbols)
    let rs ← (List.finRange (count P)).mapM (ruleTargets P Q symbols laws)
    return ⟨symbols,hs,rs,laws⟩
  else []

/-- The enumerator emits exactly the legal complete tables with the
given symbol action and equation addresses. -/
theorem mem_search (d : Plan) :
    d ∈ search P Q symbols laws ↔ d.symbols = symbols ∧ d.laws = laws ∧
      d.heads.length = P.heads.length ∧ d.rules.length = P.rules.length ∧ d.Legal P Q := by
  constructor
  · intro h
    unfold search at h
    split at h
    · rename_i structural
      simp only [bind,pure,List.mem_flatMap,List.mem_singleton,positions] at h
      obtain ⟨hs,⟨nh,heads⟩,rs,⟨nr,rules⟩,rfl⟩ := h
      exact ⟨rfl,rfl,nh,nr.trans (count_eq P),(local_iff ..).mpr ⟨structural,heads,rules⟩⟩
    · contradiction
  · rintro ⟨rfl,rfl,nh,nr,ok⟩
    obtain ⟨structural,heads,rules⟩ := (local_iff ..).mp ok
    rw [search,ite_eq_left structural]
    simp only [bind,pure,List.mem_flatMap,List.mem_singleton,positions]
    exact ⟨d.heads,⟨nh,heads⟩,d.rules,⟨nr.trans (count_eq P).symm,rules⟩,rfl⟩

def normalize (d : Plan) (P : Stage) : Plan :=
  {d with
    heads := List.ofFn fun i : Fin P.heads.length => atIndex d.heads i.val
    rules := List.ofFn fun i : Fin (count P) => atIndex d.rules i.val}

variable (d : Plan)

theorem normalized_head (i : Fin P.heads.length) :
    atIndex (d.normalize P).heads i.val = atIndex d.heads i.val := by
  simp [normalize,atIndex]

theorem normalized_rule (i : Fin (count P)) :
    atIndex (d.normalize P).rules i.val = atIndex d.rules i.val := by
  simp [normalize,atIndex]

theorem normalized_legal :
    (d.normalize P).Legal P Q ↔ d.Legal P Q := by
  rw [local_iff,local_iff]
  simp only [normalized_head,normalized_rule]
  rfl

theorem normalize_mem :
    d.normalize P ∈ search P Q d.symbols d.laws ↔ d.Legal P Q := by
  rw [mem_search,normalized_legal]
  simp [normalize,count_eq]

theorem full (found : d ∈ search P Q symbols laws) : d.normalize P = d := by
  obtain ⟨_,_,nh,nr,_⟩ := (mem_search ..).mp found
  rw [← count_eq] at nr
  have same (xs : List Nat) (n : Nat) (size : xs.length = n) :
      List.ofFn (fun i : Fin n => atIndex xs i.val) = xs := by
    subst n
    simp [atIndex]
  rw [normalize,same _ _ nh,same _ _ nr]

/-- The existing reader also verifies the object presentation and
requires all source movements to have images at the requested level. -/
def Ready (P Q : Stage) (symbols : Table) (n : Nat) : Prop :=
  ∃ h : symbols.verify P.base.family.signature Q.base.family.signature,
    Reader.movements P Q ((symbols.verify_iff ..).mp h).presentation n

theorem read_iff (n : Nat) :
    (d.read P Q n).isSome ↔ d.Legal P Q ∧ Ready P Q d.symbols n := by
  unfold read Ready
  split
  · rename_i verified
    simp only [verified,exists_prop_of_true]
    split
    · rename_i ok
      split <;> simp_all
    · simp_all
  · rename_i none
    simp [none]

def arrows (P Q : Stage) (symbols : Table := {}) (laws : List Nat := []) (n : Nat := 0) :=
  (search P Q symbols laws).filterMap fun d => d.read P Q n

theorem read_head {n : Nat} {f : Arrow P Q} (ok : d.read P Q n = some f)
    (i : Fin P.heads.length) : (f.head i).val = atIndex d.heads i.val := by
  unfold read at ok
  split at ok <;> try contradiction
  dsimp only at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  rfl

/-- Reading a plan, including one using defaults, is possible precisely
when the search produces an arrow with its prescribed action on every
live source position. Arbitrary trailing entries have no such positions. -/
theorem arrows_iff (n : Nat) :
    (d.read P Q n).isSome ↔ ∃ f ∈ arrows P Q d.symbols d.laws n,
      f.symbols = d.symbols.symbols ∧ f.address = atIndex d.laws ∧
      (∀ i, (f.head i).val = atIndex d.heads i.val) ∧
      (∀ i : Fin P.rules.length, f.index i.val = atIndex d.rules i.val) := by
  constructor
  · intro yes
    obtain ⟨ok,base⟩ := (read_iff ..).mp yes
    have read := (read_iff P Q (d.normalize P) n).mpr ⟨(normalized_legal ..).mpr ok,base⟩
    obtain ⟨f,got⟩ := Option.isSome_iff_exists.mp read
    obtain ⟨_,sym,idx,addr⟩ := (d.normalize P).legal P Q got
    refine ⟨f,List.mem_filterMap.mpr ⟨_,(normalize_mem ..).mpr ok,got⟩,sym,addr,?_,?_⟩
    · exact fun i => (read_head _ _ _ got i).trans (normalized_head P d i)
    · intro i
      rw [idx]
      exact normalized_rule P d ⟨i.val,i.isLt.trans_eq (count_eq P).symm⟩
  · rintro ⟨f,member,_,_,heads,rules⟩
    obtain ⟨e,hit,read⟩ := List.mem_filterMap.mp member
    obtain ⟨sym,laws,_,_,ok⟩ := (mem_search ..).mp hit
    have idx := (e.legal P Q read).2.2.1
    have base := ((read_iff ..).mp (Option.isSome_iff_exists.mpr ⟨f,read⟩)).2
    rw [sym] at base
    rw [local_iff] at ok
    rw [sym,laws] at ok
    refine (read_iff ..).mpr ⟨(local_iff ..).mpr ⟨ok.1,?_,?_⟩,base⟩
    · intro i
      rw [← heads,read_head _ _ _ read]
      exact ok.2.1 i
    · intro i
      have atI := rules ⟨i.val,i.isLt.trans_eq (count_eq P)⟩
      rw [← atI,idx]
      exact ok.2.2 i


theorem defaults (n : Nat) (size : d.rules.length ≤ P.rules.length) :
    (d.normalize P).read P Q n = d.read P Q n := by
  have same : atIndex (d.normalize P).rules = atIndex d.rules := by
    funext j
    by_cases inside : j < count P
    · exact normalized_rule P d ⟨j,inside⟩
    · have off := Nat.le_of_not_lt inside
      have past : d.rules.length ≤ j := size.trans ((count_eq P).symm.le.trans off)
      unfold atIndex
      rw [List.getElem?_eq_none past,List.getElem?_eq_none (by simpa [normalize] using off)]
  unfold read
  split
  · rename_i base
    rw [dite_eq_left (show d.symbols.verify _ _ from base)]
    dsimp only
    split
    · rename_i ok
      rw [dite_eq_left ((normalized_legal ..).mp ok)]
      split <;> split
      · apply congrArg some
        apply Arrow.ext
        · rfl
        · exact funext fun i => Fin.ext (normalized_head P d i)
        · exact same
        · rfl
      · contradiction
      · contradiction
      · rfl
    · rename_i invalid
      rw [dite_eq_right (fun h => invalid ((normalized_legal ..).mpr h))]
  · rename_i none
    rw [dite_eq_right (show ¬d.symbols.verify _ _ from none)]

/-- On tables with no entries beyond the program the actual returned
arrow, including its action outside the live interval, is recovered. -/
theorem mem_arrows (n : Nat) (f : Arrow P Q) :
    f ∈ arrows P Q symbols laws n ↔
      ∃ e : Plan, e.symbols = symbols ∧ e.laws = laws ∧ e.rules.length ≤ P.rules.length ∧
        e.read P Q n = some f := by
  constructor
  · intro h
    obtain ⟨e,found,read⟩ := List.mem_filterMap.mp h
    obtain ⟨sym,eq,_,len,_⟩ := (mem_search ..).mp found
    exact ⟨e,sym,eq,len.le,read⟩
  · rintro ⟨e,rfl,rfl,size,read⟩
    exact List.mem_filterMap.mpr ⟨_,(normalize_mem ..).mpr (e.legal P Q read).1,
      (defaults P Q e n size).trans read⟩

#print axioms mem_search
#print axioms normalize_mem
#print axioms arrows_iff
#print axioms mem_arrows

end Mettapedia.GSLT.Compilation.Correctness.FormationLaws.Transport.Plan
