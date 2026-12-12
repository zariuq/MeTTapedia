module

public import Mettapedia.Languages.MeTTa.HE.IndexedQueryTrie

/-!
# Edits of an ordered grounding-space token trie

A path consumes one pending atom at each edge, and an expression
opening contributes its arity in pending children. Installing a path
updates an existing edge in place or appends a new edge. Deleting a
named occurrence prunes prefixes that no longer have descendants,
without rebuilding their surviving siblings.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.IndexedQueryEdits

open IndexedQueryTrie (Key Trie Below children)

def arity : Key → Nat
  | .opening n => n
  | _ => 0

/-- Equality as index coordinates, not query matching. A variable's
stored identity and an installed spelling can share a prefix. Native
unifying atoms get a distinct edge on each insertion. -/
def shares : Key → Key → Bool
  | .opening a,.opening b => a == b
  | .literal i _,.literal j _ => i == j
  | .flexible (.var a),.flexible (.var b) => a == b
  | _,_ => false

theorem shared_arity {first second : Key} (same : shares first second = true) : arity first = arity second := by
  cases first <;> cases second <;> simp [shares,arity] at same ⊢
  exact same

inductive Path : Nat → List Key → Prop where
  | endHere : Path 0 []
  | advance {remaining : Nat} {key : Key} {rest : List Key} :
      Path (remaining + arity key) rest → Path (remaining + 1) (key :: rest)

theorem Path.append {n m : Nat} {first last : List Key} (head : Path n first) (tail : Path m last) :
    Path (n + m) (first ++ last) := by
  induction head with
  | endHere => simpa only [Nat.zero_add,List.nil_append] using tail
  | @advance remaining key rest _ ih =>
    rw [Nat.add_right_comm remaining 1 m,List.cons_append]
    apply Path.advance
    rw [Nat.add_right_comm remaining m (arity key)]
    exact ih

abbrev Edge := Key × Trie

inductive Balanced : Nat → Trie → Prop where
  | leaf (occurrences : List Nat) : Balanced 0 (.leaf occurrences)
  | fork {remaining : Nat} {edges : List Edge} :
      (∀ edge ∈ edges, Balanced (remaining + arity edge.1) edge.2) → Balanced (remaining + 1) (.fork edges)

def empty : Trie := .fork []

theorem empty_balanced : Balanced 1 empty := .fork (by simp)

def singlePath (label : Nat) : List Key → Trie
  | [] => .leaf [label]
  | key :: rest => .fork [(key,singlePath label rest)]

theorem singlePath_balanced (label : Nat) {n : Nat} {code : List Key} (path : Path n code) :
    Balanced n (singlePath label code) := by
  induction path with
  | endHere => exact .leaf _
  | advance _ ih =>
    apply Balanced.fork
    intro edge found
    obtain rfl := List.mem_singleton.mp found
    exact ih

def installEdge (key : Key) (change : Trie → Option Trie) (newChild : Trie) : List Edge → Option (List Edge)
  | [] => some [(key,newChild)]
  | edge :: rest =>
    if shares key edge.1 then (change edge.2).map (fun after => (edge.1,after) :: rest)
    else (installEdge key change newChild rest).map (edge :: ·)

theorem installEdge_retains_existing_order (key : Key) (change : Trie → Option Trie) (newChild : Trie)
    {before after : List Edge} (done : installEdge key change newChild before = some after) :
    ∃ appended, after.map Prod.fst = before.map Prod.fst ++ appended ∧ (appended = [] ∨ appended = [key]) := by
  induction before generalizing after with
  | nil =>
    obtain rfl := Option.some.inj done
    exact ⟨[key],rfl,Or.inr rfl⟩
  | cons edge rest ih =>
    by_cases same : shares key edge.1 = true
    · simp only [installEdge,ite_eq_left same] at done
      obtain ⟨next,_,rfl⟩ := Option.map_eq_some_iff.mp done
      exact ⟨[],by simp,Or.inl rfl⟩
    · simp only [installEdge,ite_eq_right same] at done
      obtain ⟨later,ran,rfl⟩ := Option.map_eq_some_iff.mp done
      obtain ⟨extra,ordered,shape⟩ := ih ran
      exact ⟨extra,by simp only [List.map_cons,List.cons_append,ordered],shape⟩

private theorem installEdge_total (key : Key) (change : Trie → Option Trie) (newChild : Trie)
    (n : Nat) (newWell : Balanced (n + arity key) newChild) (before : List Edge)
    (oldWell : ∀ edge ∈ before, Balanced (n + arity edge.1) edge.2)
    (canChange : ∀ edge ∈ before, shares key edge.1 = true →
      ∃ child, change edge.2 = some child ∧ Balanced (n + arity edge.1) child) :
    ∃ after, installEdge key change newChild before = some after ∧
      ∀ edge ∈ after, Balanced (n + arity edge.1) edge.2 := by
  induction before with
  | nil =>
    refine ⟨[(key,newChild)],rfl,?_⟩
    intro edge found
    obtain rfl := List.mem_singleton.mp found
    exact newWell
  | cons edge rest ih =>
    by_cases same : shares key edge.1 = true
    · obtain ⟨child,changed,valid⟩ := canChange edge List.mem_cons_self same
      refine ⟨(edge.1,child) :: rest,by simp [installEdge,same,changed],?_⟩
      intro later found
      rcases List.mem_cons.mp found with rfl | present
      · exact valid
      · exact oldWell later (List.mem_cons_of_mem _ present)
    · obtain ⟨after,changed,valid⟩ := ih
        (fun later found => oldWell later (List.mem_cons_of_mem _ found))
        (fun later found => canChange later (List.mem_cons_of_mem _ found))
      refine ⟨edge :: after,by simp [installEdge,same,changed],?_⟩
      intro later found
      rcases List.mem_cons.mp found with rfl | present
      · exact oldWell _ List.mem_cons_self
      · exact valid later present

def insert (label : Nat) : List Key → Trie → Option Trie
  | [], .leaf found => some (.leaf (found ++ [label]))
  | key :: rest, .fork edges =>
    (installEdge key (insert label rest) (singlePath label rest) edges).map Trie.fork
  | _,_ => none

theorem insert_total (label : Nat) {n : Nat} {code : List Key} {before : Trie}
    (path : Path n code) (balanced : Balanced n before) :
    ∃ after, insert label code before = some after ∧ Balanced n after := by
  induction path generalizing before with
  | endHere =>
    cases balanced with
    | leaf found => exact ⟨.leaf (found ++ [label]),rfl,.leaf _⟩
  | @advance remaining key rest tail ih =>
    cases balanced with
    | @fork _ edges valid =>
      have extension : ∀ edge ∈ edges, shares key edge.1 = true →
          ∃ branch, insert label rest edge.2 = some branch ∧ Balanced (remaining + arity edge.1) branch := by
        intro edge present matchesKey
        rw [← shared_arity matchesKey]
        have subtree := valid edge present
        rw [← shared_arity matchesKey] at subtree
        obtain ⟨branch,inserted,well⟩ := ih subtree
        exact ⟨branch,inserted,well⟩
      obtain ⟨updated,changed,well⟩ := installEdge_total key (insert label rest) (singlePath label rest)
        remaining (singlePath_balanced label tail) edges valid extension
      exact ⟨.fork updated,by simp [insert,changed],.fork well⟩

def occupied : Trie → Bool
  | .leaf ids => !ids.isEmpty
  | .fork edges => !edges.isEmpty

def keepEdge (key : Key) (next : Trie) : Option Edge :=
  if occupied next then some (key,next) else none

/-- Removes an already selected occurrence, not any other occurrence
with the same written atom. A parent keeps its edge exactly when the
edited continuation remains occupied. -/
def eraseOccurrence (label : Nat) (tree : Trie) : Trie :=
  match tree with
  | .leaf ids => .leaf (ids.filter (· != label))
  | .fork edges => .fork ((children (.fork edges)).filterMap fun (key,child) =>
      keepEdge key (eraseOccurrence label child.1))
termination_by sizeOf tree
decreasing_by exact child.2

private theorem view_children (edges : List Edge) :
    (children (.fork edges)).map (fun (key,child) => (key,child.1)) = edges := by
  simp only [children,List.map_map,Function.comp_def,Prod.mk.eta,List.attach_map_subtype_val]

private theorem child_mem {edges : List Edge} {key : Key} {child : Below (.fork edges)}
    (seen : (key,child) ∈ children (.fork edges)) : (key,child.1) ∈ edges := by
  have inside : (key,child.1) ∈ (children (.fork edges)).map (fun (key,child) => (key,child.1)) :=
    List.mem_map.mpr ⟨_,seen,rfl⟩
  simpa only [view_children] using inside

theorem erase_balanced (label : Nat) {n : Nat} {tree : Trie} (before : Balanced n tree) :
    Balanced n (eraseOccurrence label tree) := by
  induction before with
  | leaf ids => rw [eraseOccurrence.eq_def]; exact .leaf _
  | @fork remaining edges checked ih =>
    rw [eraseOccurrence.eq_def]
    apply Balanced.fork
    intro edge kept
    obtain ⟨⟨key,child⟩,seen,selected⟩ := List.mem_filterMap.mp kept
    by_cases keep : occupied (eraseOccurrence label child.1) = true
    · simp only [keepEdge,ite_eq_left keep,Option.some.injEq] at selected
      subst edge
      exact ih (key,child.1) (child_mem seen)
    · simp [keepEdge,keep] at selected

private theorem retainedKeys_in_order {A : Type} (key : A → Key) (update : A → Trie) (entries : List A) :
    List.Sublist ((entries.filterMap fun item => keepEdge (key item) (update item)).map Prod.fst) (entries.map key) := by
  induction entries with
  | nil => exact .slnil
  | cons first tail ih =>
    by_cases keep : occupied (update first) = true
    · simpa only [List.filterMap_cons,keepEdge,ite_eq_left keep,List.map_cons] using List.Sublist.cons_cons (key first) ih
    · simpa only [List.filterMap_cons,keepEdge,ite_eq_right keep,List.map_cons] using List.Sublist.cons (key first) ih

theorem erase_keeps_surviving_edges_in_order (label : Nat) (before : List Edge) :
    ∃ after, eraseOccurrence label (.fork before) = .fork after ∧
      List.Sublist (after.map Prod.fst) (before.map Prod.fst) := by
  rw [eraseOccurrence.eq_def]
  refine ⟨_,rfl,?_⟩
  have stayed := retainedKeys_in_order Prod.fst (fun edge => eraseOccurrence label edge.2.1) (children (.fork before))
  have same : (children (.fork before)).map Prod.fst = before.map Prod.fst := calc
    _ = ((children (.fork before)).map (fun (key,child) => (key,child.1))).map Prod.fst := by
      rw [List.map_map]
      apply List.map_congr_left
      rintro ⟨_,_⟩ _
      rfl
    _ = _ := congrArg (List.map Prod.fst) (view_children before)
  simpa only [same] using stayed

inductive HasOccurrence (label : Nat) : Trie → Prop where
  | terminal {ids : List Nat} : label ∈ ids → HasOccurrence label (.leaf ids)
  | descendant {edges : List Edge} (edge : Edge) : edge ∈ edges → HasOccurrence label edge.2 → HasOccurrence label (.fork edges)

@[simp] theorem HasOccurrence.leaf_iff (label : Nat) (ids : List Nat) :
    HasOccurrence label (.leaf ids) ↔ label ∈ ids :=
  ⟨fun present => by cases present with | terminal found => exact found, .terminal⟩

@[simp] theorem HasOccurrence.fork_iff (label : Nat) (edges : List Edge) :
    HasOccurrence label (.fork edges) ↔ ∃ edge ∈ edges, HasOccurrence label edge.2 :=
  ⟨fun present => by cases present with | descendant edge chosen found => exact ⟨edge,chosen,found⟩,
    fun ⟨edge,chosen,found⟩ => .descendant edge chosen found⟩

theorem HasOccurrence.occupied {label : Nat} {trie : Trie} (present : HasOccurrence label trie) : occupied trie = true := by
  cases present with
  | @terminal ids found => cases ids with | nil => cases found | cons _ _ => rfl
  | @descendant edges _ chosen _ => cases edges with | nil => cases chosen | cons _ _ => rfl

theorem erase_occurrences_exact (discard asked : Nat) (trie : Trie) :
    HasOccurrence asked (eraseOccurrence discard trie) ↔ HasOccurrence asked trie ∧ asked ≠ discard := by
  cases trie with
  | leaf ids => simp [eraseOccurrence.eq_def]
  | fork edges =>
    rw [eraseOccurrence.eq_def,HasOccurrence.fork_iff,HasOccurrence.fork_iff]
    constructor
    · rintro ⟨edge,kept,read⟩
      obtain ⟨⟨key,child⟩,inside,restored⟩ := List.mem_filterMap.mp kept
      by_cases live : occupied (eraseOccurrence discard child.1) = true
      · simp only [keepEdge,ite_eq_left live,Option.some.injEq] at restored
        subst edge
        have source := (erase_occurrences_exact discard asked child.1).mp read
        exact ⟨⟨(key,child.1),child_mem inside,source.1⟩,source.2⟩
      · simp [keepEdge,live] at restored
    · rintro ⟨⟨old,atNode,found⟩,retained⟩
      have listed : old ∈ (children (.fork edges)).map (fun (key,child) => (key,child.1)) := by
        simpa only [view_children] using atNode
      obtain ⟨⟨key,child⟩,inside,rfl⟩ := List.mem_map.mp listed
      have now := (erase_occurrences_exact discard asked child.1).mpr ⟨found,retained⟩
      refine ⟨(key,eraseOccurrence discard child.1),List.mem_filterMap.mpr ⟨(key,child),inside,?_⟩,now⟩
      simp [keepEdge,now.occupied]
termination_by sizeOf trie
decreasing_by all_goals exact child.2

private theorem singlePath_occurrences (inserted asked : Nat) (code : List Key) :
    HasOccurrence asked (singlePath inserted code) ↔ asked = inserted := by
  induction code with
  | nil => simp [singlePath]
  | cons _ _ ih => simp [singlePath,ih]

private theorem installEdge_observes (key : Key) (change : Trie → Option Trie) (newChild : Trie)
    (P : Trie → Prop) (newly : Prop) (minted : P newChild ↔ newly) {before after : List Edge}
    (changes : ∀ old ∈ before, shares key old.1 = true → ∀ updated,
      change old.2 = some updated → (P updated ↔ P old.2 ∨ newly))
    (done : installEdge key change newChild before = some after) :
    (∃ edge ∈ after, P edge.2) ↔ (∃ edge ∈ before, P edge.2) ∨ newly := by
  induction before generalizing after with
  | nil =>
    obtain rfl := Option.some.inj done
    simpa using minted
  | cons edge rest ih =>
    by_cases same : shares key edge.1 = true
    · simp only [installEdge,ite_eq_left same] at done
      obtain ⟨updated,known,rfl⟩ := Option.map_eq_some_iff.mp done
      rw [List.exists_mem_cons_iff,List.exists_mem_cons_iff,changes edge List.mem_cons_self same updated known]
      exact or_right_comm
    · simp only [installEdge,ite_eq_right same] at done
      obtain ⟨updated,known,rfl⟩ := Option.map_eq_some_iff.mp done
      have covered := ih (fun old inside => changes old (List.mem_cons_of_mem _ inside)) known
      rw [List.exists_mem_cons_iff,List.exists_mem_cons_iff,covered]
      exact or_assoc.symm

theorem insert_occurrences_exact (inserted asked : Nat) (code : List Key) {before after : Trie}
    (done : insert inserted code before = some after) :
    HasOccurrence asked after ↔ HasOccurrence asked before ∨ asked = inserted := by
  induction code generalizing before after with
  | nil =>
    cases before with
    | fork _ => cases done
    | leaf ids =>
      obtain rfl := Option.some.inj done
      simp
  | cons key rest ih =>
    cases before with
    | leaf _ => cases done
    | fork edges =>
      obtain ⟨updated,complete,rfl⟩ := Option.map_eq_some_iff.mp done
      rw [HasOccurrence.fork_iff,HasOccurrence.fork_iff]
      exact installEdge_observes key _ _ (HasOccurrence asked) (asked = inserted)
        (singlePath_occurrences inserted asked rest) (fun _ _ _ _ changed => ih changed) complete

#print axioms installEdge_retains_existing_order
#print axioms insert_total
#print axioms erase_balanced
#print axioms erase_keeps_surviving_edges_in_order
#print axioms erase_occurrences_exact
#print axioms insert_occurrences_exact

end Mettapedia.Languages.MeTTa.HE.IndexedQueryEdits
