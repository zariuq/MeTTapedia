module

public import Mathlib.Data.List.Dedup
public import Mettapedia.Languages.MeTTa.SpaceTheory.Atoms
public import Mettapedia.Languages.MeTTa.SpaceTheory.EquationCursorEditTraces
public import Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualMatcher

/-!
# Profile-selected rule reads

A dialect chooses its admitted syntax and the meaning of head comparison.
The cursor reads the same ordered occurrences that remain visible as atoms.
The binding mode survives selection. A contextual directional match
extends the rule assignment and keeps all caller variables outside it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.ProfiledRuleReads

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Term)
open Atoms (Content content)
open EquationCursorVisibility (Slice word itinerary visit visit_exact)
open EquationCursorEditTraces (View Erasure)

inductive Binding where
  | unify | matchHead
  deriving DecidableEq, Repr

structure RuleForms where
  directional : Bool
  namedOnly : Bool

/-- Selection by a reached symbolic head. The head relation is supplied by
the dialect's interpretation of the visible name class. An open head in
HE remains a candidate; a different structured head is excluded. -/
def headMatches (forms : RuleForms) (sameHead : String → String → Bool)
    (reached : String) : Atom → Bool
  | .symbol name => !forms.namedOnly && sameHead name reached
  | .var _ => !forms.namedOnly
  | .expression (.symbol name :: _) => sameHead name reached
  | .expression (.var _ :: _) => !forms.namedOnly
  | _ => false

/-- Decode the authored declaration and decide its profile eligibility in
one pass. A caller that needs only the binding mode can project it. -/
def selectedRule? (forms : RuleForms) (sameHead : String → String → Bool)
    (reached : String) (atom : Atom) : Option (Binding × Atom × Atom) :=
  match content atom with
  | .definition lhs rhs =>
      if headMatches forms sameHead reached lhs then some (.unify, lhs, rhs) else none
  | .directed lhs rhs =>
      if forms.directional && headMatches forms sameHead reached lhs
      then some (.matchHead, lhs, rhs) else none
  | _ => none

def bindingAt (forms : RuleForms) (sameHead : String → String → Bool)
    (reached : String) (atom : Atom) : Option Binding :=
  (selectedRule? forms sameHead reached atom).map Prod.fst

@[simp] theorem selectedRule_mode (forms : RuleForms) (sameHead : String → String → Bool)
    (reached : String) (atom : Atom) :
    (selectedRule? forms sameHead reached atom).map Prod.fst =
  match content atom with
  | .definition lhs _ =>
      if headMatches forms sameHead reached lhs then some .unify else none
  | .directed lhs _ =>
      if forms.directional && headMatches forms sameHead reached lhs then some .matchHead else none
  | _ => none := by
  cases written : content atom <;> simp only [selectedRule?, written]
  all_goals first | rfl | split <;> rfl

/-- Source declaration and dispatch evidence, before matching arguments. -/
inductive Admits (forms : RuleForms) (sameHead : String → String → Bool)
    (reached : String) : Atom → Binding → Prop where
  | ordinary (lhs rhs : Atom) (head : headMatches forms sameHead reached lhs = true) :
      Admits forms sameHead reached (Content.definition lhs rhs).syntax .unify
  | directional (lhs rhs : Atom) (active : forms.directional = true)
      (head : headMatches forms sameHead reached lhs = true) :
      Admits forms sameHead reached (Content.directed lhs rhs).syntax .matchHead

theorem bindingAt_exact {forms : RuleForms} {sameHead : String → String → Bool}
    {reached : String} {atom : Atom} {binding : Binding} :
    bindingAt forms sameHead reached atom = some binding ↔
      Admits forms sameHead reached atom binding := by
  constructor
  · intro read
    have written := Atoms.content_syntax atom
    cases kind : content atom with
    | definition lhs rhs =>
      rw [kind] at written
      by_cases eligible : headMatches forms sameHead reached lhs = true
      · have : binding = .unify := by simpa [bindingAt, kind, eligible] using read.symm
        exact written ▸ this.symm ▸ Admits.ordinary lhs rhs eligible
      · simp [bindingAt, kind, eligible] at read
    | directed lhs rhs =>
      rw [kind] at written
      by_cases eligible : forms.directional && headMatches forms sameHead reached lhs
      · obtain ⟨enabled, eligibleHead⟩ := Bool.and_eq_true_iff.mp eligible
        have : binding = .matchHead := by simpa [bindingAt, kind, eligible] using read.symm
        exact written ▸ this.symm ▸ Admits.directional lhs rhs enabled eligibleHead
      · simp [bindingAt, kind, eligible] at read
    | _ => simp [bindingAt, kind] at read
  · intro admitted
    cases admitted with
    | ordinary lhs rhs head => simp [bindingAt, Content.syntax, content, head]
    | directional lhs rhs active head => simp [bindingAt, Content.syntax, content, active, head]

variable {Member Entry : Type}

def selects (forms : RuleForms) (sameHead : String → String → Bool)
    (reached : String) (atomOf : Entry → Atom) (entry : Entry) : Bool :=
  (bindingAt forms sameHead reached (atomOf entry)).isSome

/-- Entry payloads can carry an issuance identifier in addition to the
member and query-local rank. Filtering never coalesces equal rule bodies. -/
def candidates (forms : RuleForms) (sameHead : String → String → Bool) (reached : String)
    (atomOf : Entry → Atom) (view : View Member Entry) : List (Member × Nat × Entry) :=
  word view.store (selects forms sameHead reached atomOf)
    (itinerary view.store view.imported view.root view.links)

theorem candidates_exact {forms : RuleForms} {sameHead : String → String → Bool}
    {reached : String} {atomOf : Entry → Atom} (view : View Member Entry) (member : Member)
    (rank : Nat) (entry : Entry) :
    (member, rank, entry) ∈ candidates forms sameHead reached atomOf view ↔
      ∃ s ∈ itinerary view.store view.imported view.root view.links,
        s.member = member ∧ s.lower ≤ rank ∧ rank < s.upper ∧
        (∃ mode, Admits forms sameHead reached (atomOf entry) mode) ∧
        (view.store member)[rank]? = some entry := by
  simpa only [candidates, selects, Option.isSome_iff_exists, bindingAt_exact] using
    (EquationCursorVisibility.word_exact view.store
      (selects forms sameHead reached atomOf) (itinerary view.store view.imported view.root view.links)
      member rank entry)

private theorem merge_filters {Item : Type} (rank : Item → Nat) (left right : Item → Bool)
    (source : List Item) (ordered : source.Pairwise fun a b => rank a < rank b)
    (disjoint : ∀ a ∈ source, left a = true → right a = false) :
    (source.filter left).merge (source.filter right) (fun a b => rank a ≤ rank b) =
      source.filter (fun a => left a || right a) := by
  induction source with
  | nil => simp
  | cons a rest ih =>
    rw [List.pairwise_cons] at ordered
    have tail := ih ordered.2 (fun b found => disjoint b (List.mem_cons_of_mem _ found))
    cases pa : left a <;> cases qa : right a
    · simpa [List.filter_cons, pa, qa] using tail
    · cases l : rest.filter left with
      | nil =>
        simpa [List.filter_cons, pa, qa, l] using congrArg (List.cons a) tail
      | cons b bs =>
        have found : b ∈ rest := List.mem_of_mem_filter (l ▸ List.mem_cons_self)
        have smaller := ordered.1 b found
        have later : ¬ rank b ≤ rank a := Nat.not_le.mpr smaller
        rw [l] at tail
        simpa [List.filter_cons, pa, qa, l, List.cons_merge_cons, later] using
          congrArg (List.cons a) tail
    · cases r : rest.filter right with
      | nil =>
        simpa [List.filter_cons, pa, qa, r] using congrArg (List.cons a) tail
      | cons b bs =>
        have found : b ∈ rest := List.mem_of_mem_filter (r ▸ List.mem_cons_self)
        have first := Nat.le_of_lt (ordered.1 b found)
        rw [r] at tail
        simpa [List.filter_cons, pa, qa, r, List.cons_merge_cons, first] using
          congrArg (List.cons a) tail
    · have impossible := disjoint a List.mem_cons_self pa
      simp [qa] at impossible

private theorem filter_visit {Member Entry : Type} (store : Member → List Entry) (slice : Slice Member)
    (test : Entry → Bool) :
    (visit store (fun _ => true) slice).filter (fun pair => test pair.2) = visit store test slice := by
  unfold visit
  rw [List.filter_filterMap]
  apply List.filterMap_congr
  intro entry _
  by_cases lower : slice.lower ≤ entry.2 <;>
    by_cases upper : entry.2 < slice.upper <;>
    by_cases chosen : test entry.1 = true <;>
    simp [lower, upper, chosen, Option.filter]

private theorem visit_rank_increasing {Member Entry : Type} (store : Member → List Entry)
    (slice : Slice Member) :
    (visit store (fun _ => true) slice).Pairwise (fun a b => a.1 < b.1) := by
  unfold visit
  apply List.pairwise_filterMap.mpr
  have ranked : ((store slice.member).zipIdx).Pairwise (fun a b => a.2 < b.2) := by
    rw [← List.pairwise_map (f := Prod.snd), List.zipIdx_map_snd]
    exact List.pairwise_lt_range'
  apply ranked.imp
  rintro ⟨first, a⟩ ⟨second, b⟩ smaller x hx y hy
  by_cases earlier : slice.lower ≤ a ∧ a < slice.upper <;> simp [earlier] at hx
  by_cases later : slice.lower ≤ b ∧ b < slice.upper <;> simp [later] at hy
  rw [← hx, ← hy]
  exact smaller

/-- Two disjoint posting lists can be merged by occurrence position inside
one member slice. The order of member slices is supplied by the itinerary. -/
theorem merge_postings {Member Entry : Type} (store : Member → List Entry) (slice : Slice Member)
    (left right : Entry → Bool) (disjoint : ∀ a, left a = true → right a = false) :
    (visit store left slice).merge (visit store right slice) (fun a b => a.1 ≤ b.1) =
      visit store (fun a => left a || right a) slice := by
  rw [← filter_visit store slice left, ← filter_visit store slice right,
    ← filter_visit store slice (fun a => left a || right a)]
  exact merge_filters Prod.fst _ _ _ (visit_rank_increasing store slice) (fun a _ => disjoint a.2)

def selectsBinding (forms : RuleForms) (sameHead : String → String → Bool)
    (reached : String) (atomOf : Entry → Atom) (mode : Binding) (entry : Entry) : Bool :=
  decide (bindingAt forms sameHead reached (atomOf entry) = some mode)

theorem binding_postings_merge {Member Entry : Type} (store : Member → List Entry)
    (slice : Slice Member) (forms : RuleForms) (sameHead : String → String → Bool)
    (reached : String) (atomOf : Entry → Atom) :
    let selected := selectsBinding forms sameHead reached atomOf
    (visit store (selected .unify) slice).merge (visit store (selected .matchHead) slice)
        (fun a b => a.1 ≤ b.1) =
      visit store (selects forms sameHead reached atomOf) slice := by
  dsimp only
  rw [merge_postings]
  · congr 1
    funext entry
    unfold selects selectsBinding
    cases bindingAt forms sameHead reached (atomOf entry) with
    | none => rfl
    | some mode => cases mode <;> rfl
  · intro entry ordinary
    have read := of_decide_eq_true ordinary
    simp [selectsBinding, read]

/-- Several alias heads can see the same open occurrence. Coalesce equal
coordinates in the captured slice. Equal payloads at different coordinates
remain separate. -/
theorem union_postings {Member Entry : Type} [DecidableEq Entry]
    (store : Member → List Entry) (slice : Slice Member) (tests : List (Entry → Bool)) :
    ((tests.flatMap fun test => visit store test slice).mergeSort (fun a b => a.1 ≤ b.1)).dedup =
      visit store (fun x => tests.any (fun test => test x)) slice := by
  let chosen (x : Entry) := tests.any (fun test => test x)
  let reached := tests.flatMap fun test => visit store test slice
  let sorted := reached.mergeSort (fun a b => a.1 ≤ b.1)
  change sorted.dedup = visit store chosen slice
  have includes (candidate : Nat × Entry) :
      candidate ∈ sorted.dedup ↔ candidate ∈ visit store chosen slice := by
    rcases candidate with ⟨index, atom⟩
    simp only [sorted, reached, List.mem_dedup, List.mem_mergeSort, List.mem_flatMap]
    constructor
    · rintro ⟨test, included, read⟩
      obtain ⟨lower, upper, accepted, stored⟩ := (visit_exact store test slice index atom).mp read
      exact (visit_exact store chosen slice index atom).mpr
        ⟨lower, upper, List.any_eq_true.mpr ⟨test, included, accepted⟩, stored⟩
    · intro read
      obtain ⟨lower, upper, accepted, stored⟩ := (visit_exact store chosen slice index atom).mp read
      obtain ⟨test, included, selected⟩ := List.any_eq_true.mp accepted
      exact ⟨test, included,
        (visit_exact store test slice index atom).mpr ⟨lower, upper, selected, stored⟩⟩
  have ordered : (visit store chosen slice).Pairwise (fun a b => a.1 < b.1) := by
    rw [← filter_visit store slice chosen]
    exact (visit_rank_increasing store slice).filter _
  have unique : (visit store chosen slice).Nodup :=
    ordered.imp fun earlier same => (Nat.ne_of_lt earlier) (congrArg Prod.fst same)
  have perm := (List.perm_ext_iff_of_nodup (List.nodup_dedup sorted) unique).mpr includes
  have orderedSorted : sorted.Pairwise (fun a b => a.1 ≤ b.1) := by
    exact (List.pairwise_mergeSort
      (le := fun (a b : Nat × Entry) => decide (a.1 ≤ b.1))
      (by intros; simpa using Nat.le_trans (of_decide_eq_true ‹_›) (of_decide_eq_true ‹_›))
      (by intro a b; simpa using Nat.le_total a.1 b.1) reached).imp
      (fun cmp => of_decide_eq_true cmp)
  apply List.Perm.eq_of_pairwise (le := fun a b => a.1 ≤ b.1) ?_
    (List.Pairwise.sublist (List.dedup_sublist sorted) orderedSorted) (ordered.imp Nat.le_of_lt) perm
  rintro ⟨i, a⟩ ⟨j, b⟩ first second forward back
  have same : i = j := Nat.le_antisymm forward back
  subst j
  have before := ((visit_exact store chosen slice i a).mp (includes (i, a) |>.mp first)).2.2.2
  have after := ((visit_exact store chosen slice i b).mp second).2.2.2
  cases Option.some.inj (before.symm.trans after)
  rfl

/-- An unrelated removal transports ranks and keeps the selected entries.
Keep the head relation fixed, or establish that the edit preserved it. -/
theorem erase_unselected [DecidableEq Member]
    (forms : RuleForms) (sameHead : String → String → Bool) (reached : String)
    (atomOf : Entry → Atom) (view : View Member Entry) (edit : Erasure Member)
    (ready : EquationCursorEditTraces.Ready (selects forms sameHead reached atomOf) view edit) :
    candidates forms sameHead reached atomOf (EquationCursorEditTraces.erase view edit) =
      (candidates forms sameHead reached atomOf view).map
        (EquationCursorRankTransport.rebaseReceipt edit.member edit.rank) :=
  EquationCursorEditTraces.observed_after _ view edit ready

section Contextual

open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Sources (Subst)

variable {Head V : Type} [DecidableEq Head] [DecidableEq V]

/-- At the contextual matcher seam the dialect supplies the elaborated left
side. Pattern variables belong to the rule and the target stays in its scope. -/
def matchDirectional? (forms : RuleForms) (sameHead : String → String → Bool)
    (reached : String) (atom : Atom) (left : ContextualPatterns.Pattern Head V)
    (env : Subst V (Term Head)) (target : Term Head) : Option (Subst V (Term Head)) :=
  if bindingAt forms sameHead reached atom = some .matchHead then
    ContextualPatterns.match? left env target
  else none

theorem matchDirectional_exact {forms : RuleForms} {sameHead : String → String → Bool}
    {reached : String} {atom : Atom} {left : ContextualPatterns.Pattern Head V}
    {env output : Subst V (Term Head)} {target : Term Head} (checked : left.inputCheck = true) :
    matchDirectional? forms sameHead reached atom left env target = some output ↔
      Admits forms sameHead reached atom .matchHead ∧
        ContextualPatterns.layer.Step env left target output := by
  unfold matchDirectional?
  rw [← bindingAt_exact]
  split
  · rename_i selected
    simp only [selected, true_and]
    exact ContextualPatterns.checked_match_exact checked env output target
  · rename_i refused
    simp [refused]

theorem directional_keeps_caller {forms : RuleForms} {sameHead : String → String → Bool}
    {reached : String} {atom : Atom} {left : ContextualPatterns.Pattern Head V}
    {env output : Subst V (Term Head)} {target : Term Head}
    (ran : matchDirectional? forms sameHead reached atom left env target = some output)
    {v : V} (caller : v ∉ left.vars) : output v = env v := by
  unfold matchDirectional? at ran
  split at ran
  · exact (ContextualPatterns.match_sound ran).only v caller
  · contradiction

end Contextual

namespace Controls

open ContextualPatterns.MatcherControls (binderPattern)
open ContextualPatterns.Recovery.Controls (lam)

def plain : RuleForms := ⟨false, true⟩
def extended : RuleForms := ⟨true, true⟩

def clause (mode : String) (head : String) : Atom :=
  .expression [.symbol mode, .expression [.symbol head, .var "syntax"], .symbol "answer"]

def related (stored call : String) : Bool :=
  stored == call || (stored == "alias" && call == "f") || (stored == "f" && call == "alias")

def visible : View Bool (Nat × Atom) :=
  { store := fun root =>
      if root then [(0, clause "=" "f")]
      else [(1, clause "=" "f"), (2, clause "=%" "alias"), (3, clause "=%" "alias")]
    imported := fun root => if root then 0 else 1
    root := true
    links := [false] }

theorem raw_head_cannot_exclude_directional_alias :
    (candidates extended related "f" Prod.snd visible).map (fun r => r.2.2.1) = [0, 2, 3] ∧
    (candidates extended (· == ·) "f" Prod.snd visible).map (fun r => r.2.2.1) = [0] ∧
    (candidates plain related "f" Prod.snd visible).map (fun r => r.2.2.1) = [0] := by decide

theorem merging_preserves_interleaved_duplicates :
    let rows := [clause "=" "f", clause "=%" "alias", clause "=" "f", clause "=%" "alias"]
    let slice : Slice Unit := ⟨(), 0, rows.length⟩
    let read := fun mode => visit (fun _ => rows)
      (selectsBinding extended related "f" id mode) slice
    ((read .unify).merge (read .matchHead) (fun a b => a.1 ≤ b.1)).map Prod.fst = [0, 1, 2, 3] ∧
    ((read .unify) ++ (read .matchHead)).map Prod.fst = [0, 2, 1, 3] := by
  dsimp only
  constructor
  · rw [binding_postings_merge]
    decide
  · decide

theorem overlapping_postings_keep_distinct_open_occurrences :
    let rows := [(0, "rule"), (2, "open"), (1, "rule"), (2, "open")]
    let slice : Slice Unit := ⟨(), 0, rows.length⟩
    let reads (head : Nat) (entry : Nat × String) := entry.1 == head || entry.1 == 2
    ((((List.map reads [0, 1]).flatMap fun test => visit (fun _ => rows) test slice).mergeSort
      (fun a b => a.1 ≤ b.1)).dedup).map Prod.fst = [0, 1, 2, 3] := by
  dsimp only
  rw [union_postings]
  decide

def directed : Atom := clause "=%" "f"

theorem directional_recovers_ambient_value_under_binder :
    (matchDirectional? extended (· == ·) "f" directed binderPattern
        (fun _ => none) (lam (.idx 1))).map (fun answer => answer 0) =
      some (some (.idx 0)) := by decide

theorem directional_refuses_capture_of_new_binder :
    matchDirectional? extended (· == ·) "f" directed binderPattern
        (fun _ => none) (lam (.idx 0)) = none := by decide

theorem plain_declines_the_same_directional_match :
    matchDirectional? plain (· == ·) "f" directed binderPattern
        (fun _ => none) (lam (.idx 1)) = none := by decide

end Controls
end Mettapedia.Languages.MeTTa.SpaceTheory.ProfiledRuleReads
