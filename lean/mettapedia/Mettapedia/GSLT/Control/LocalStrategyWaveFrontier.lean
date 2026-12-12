module

public import Mettapedia.GSLT.Control.FairOccurrenceKeys
public import Mettapedia.GSLT.Control.LocalStrategyOccurrences

/-! # A partial wave of a closed-menu controller

The current queue is the unprocessed suffix of a source layer. The next
queue contains the children of the processed prefix. A silent control
move or an outstanding private menu leaves its job at the queue head.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.LocalStrategy.WaveFrontier

open FairOccurrenceEnumeration (layer batch prefix_succ keyedNext keyedReport keyedPrefix
  keyed_depth keyed_layer_order)
open Occurrences (Rank rank rank_lt rank_append)

variable {S A : Type}

def wave (menu : S → List (Nat × S)) (start : S) (depth : Nat) : List (List Nat × S) :=
  layer (keyedNext menu) depth [([],start)]

def pending (menu : S → List (Nat × S)) (start : S) (depth processed : Nat) : List (List Nat × S) :=
  let current := wave menu start depth
  current.drop processed ++ (current.take processed).flatMap (keyedNext menu)

def published (menu : S → List (Nat × S)) (report : S → Option A) (start : S)
    (depth processed : Nat) : List (List Nat × A) :=
  keyedPrefix menu report start depth ++
    ((wave menu start depth).take processed).filterMap (keyedReport report)

def bound {S : Type} (remaining : List (List Nat × S)) : WithTop Rank :=
  match remaining with
  | [] => ⊤
  | first :: _ => ↑(rank first.1)

private theorem next_mem_wave {menu : S → List (Nat × S)} {start : S} {depth processed : Nat}
    {child : List Nat × S}
    (found : child ∈ ((wave menu start depth).take processed).flatMap (keyedNext menu)) :
    child ∈ wave menu start (depth+1) := by
  obtain ⟨parent,earlier,read⟩ := List.mem_flatMap.mp found
  change child ∈ (wave menu start depth).flatMap (keyedNext menu)
  exact List.mem_flatMap.mpr ⟨parent,List.mem_of_mem_take earlier,read⟩

private theorem raw_order (menu : S → List (Nat × S))
    (ordered : ∀ s, (menu s).Pairwise fun a b => a.1 < b.1) (start : S) (depth : Nat) :
    (wave menu start depth).Pairwise (fun a b => rank a.1 < rank b.1) := by
  apply (keyed_layer_order menu ordered start depth).imp_of_mem
  intro left right leftIn rightIn before
  exact rank_lt.mpr (.of_lex ((keyed_depth menu start depth leftIn).trans
    (keyed_depth menu start depth rightIn).symm) before)

theorem pending_ordered (menu : S → List (Nat × S))
    (ordered : ∀ s, (menu s).Pairwise fun a b => a.1 < b.1) (start : S) (depth processed : Nat) :
    (pending menu start depth processed).Pairwise (fun a b => rank a.1 < rank b.1) := by
  unfold pending
  rw [List.pairwise_append]
  refine ⟨(raw_order menu ordered start depth).drop,?_,?_⟩
  · exact List.Pairwise.sublist ((List.take_sublist processed _).flatMap (keyedNext menu))
      (raw_order menu ordered start (depth+1))
  · intro current available later scheduled
    apply rank_lt.mpr
    apply List.Shortlex.of_length_lt
    rw [keyed_depth menu start depth (List.mem_of_mem_drop available),
      keyed_depth menu start (depth+1) (next_mem_wave scheduled)]
    exact Nat.lt_succ_self _

theorem bound_safe {remaining : List (List Nat × S)}
    (ordered : remaining.Pairwise (fun a b => rank a.1 < rank b.1))
    {job : List Nat × S} (active : job ∈ remaining) (suffix : List Nat) :
    bound remaining ≤ (rank (job.1 ++ suffix) : WithTop Rank) := by
  cases remaining with
  | nil => cases active
  | cons first later =>
    have firstLe : rank first.1 ≤ rank job.1 := by
      rcases List.mem_cons.mp active with rfl | found
      · exact le_rfl
      · exact ((List.pairwise_cons.mp ordered).1 job found).le
    exact WithTop.coe_le_coe.mpr (firstLe.trans (rank_append _ _))

theorem published_prefix (menu : S → List (Nat × S)) (report : S → Option A)
    (start : S) (depth processed : Nat) :
    published menu report start depth processed <+: keyedPrefix menu report start (depth+1) := by
  unfold published keyedPrefix
  rw [prefix_succ]
  obtain ⟨suffix,exactSuffix⟩ := (List.take_prefix processed (wave menu start depth)).filterMap (keyedReport report)
  exact ⟨suffix,by rw [List.append_assoc,exactSuffix]; rfl⟩

private theorem earlier_depth {menu : S → List (Nat × S)} {report : S → Option A}
    {start : S} {depth : Nat} {answer : List Nat × A}
    (found : answer ∈ keyedPrefix menu report start depth) : answer.1.length < depth := by
  obtain ⟨round,before,found⟩ := List.mem_flatMap.mp found
  obtain ⟨source,present,result⟩ := List.mem_filterMap.mp found
  obtain ⟨value,_,rfl⟩ := Option.map_eq_some_iff.mp result
  rw [keyed_depth menu start round present]
  exact List.mem_range.mp before

theorem published_before_pending (menu : S → List (Nat × S))
    (ordered : ∀ s, (menu s).Pairwise fun a b => a.1 < b.1) (report : S → Option A)
    (start : S) (depth processed : Nat)
    {answer : List Nat × A} (visible : answer ∈ published menu report start depth processed)
    {job : List Nat × S} (waiting : job ∈ pending menu start depth processed) :
    rank answer.1 < rank job.1 := by
  rcases List.mem_append.mp visible with earlier | current
  · apply rank_lt.mpr
    apply List.Shortlex.of_length_lt
    have below := earlier_depth earlier
    rcases List.mem_append.mp waiting with todo | child
    · rwa [keyed_depth menu start depth (List.mem_of_mem_drop todo)]
    · rw [keyed_depth menu start (depth+1) (next_mem_wave child)]
      exact below.trans (Nat.lt_succ_self _)
  · obtain ⟨parent,processed_,value⟩ := List.mem_filterMap.mp current
    obtain ⟨result,_,rfl⟩ := Option.map_eq_some_iff.mp value
    rcases List.mem_append.mp waiting with todo | child
    · have inOrder : ((wave menu start depth).take processed ++ (wave menu start depth).drop processed).Pairwise
          (fun a b => rank a.1 < rank b.1) := by
        simpa only [List.take_append_drop] using raw_order menu ordered start depth
      exact (List.pairwise_append.mp inOrder).2.2 _ processed_ _ todo
    · apply rank_lt.mpr
      apply List.Shortlex.of_length_lt
      rw [keyed_depth menu start depth (List.mem_of_mem_take processed_),
        keyed_depth menu start (depth+1) (next_mem_wave child)]
      exact Nat.lt_succ_self _

private theorem wave_ancestor {menu : S → List (Nat × S)} {start : S} {depth extra : Nat}
    {job : List Nat × S} (read : job ∈ wave menu start (depth+extra)) :
    ∃ prior ∈ wave menu start depth, ∃ suffix, job.1 = prior.1 ++ suffix := by
  induction extra generalizing job with
  | zero => exact ⟨job,read,[],(List.append_nil _).symm⟩
  | succ extra ih =>
    change job ∈ (wave menu start (depth+extra)).flatMap (keyedNext menu) at read
    obtain ⟨parent,reached,child⟩ := List.mem_flatMap.mp read
    obtain ⟨prior,earlier,suffix,form⟩ := ih reached
    obtain ⟨edge,_,rfl⟩ := List.mem_map.mp child
    exact ⟨prior,earlier,suffix ++ [edge.1],by simp [form,List.append_assoc]⟩

abbrev returns (menu : S → List (Nat × S)) (report : S → Option A) (start : S) (answer : List Nat × A) :=
  ∃ round, answer ∈ batch (keyedNext menu) (keyedReport report) [([],start)] round

theorem published_sound {menu : S → List (Nat × S)} {report : S → Option A} {start : S}
    {depth processed : Nat} {answer : List Nat × A}
    (visible : answer ∈ published menu report start depth processed) : returns menu report start answer := by
  rcases List.mem_append.mp visible with earlier | current
  · obtain ⟨round,_,read⟩ := List.mem_flatMap.mp earlier
    exact ⟨round,read⟩
  · obtain ⟨parent,earlier,read⟩ := List.mem_filterMap.mp current
    exact ⟨depth,List.mem_filterMap.mpr ⟨parent,List.mem_of_mem_take earlier,read⟩⟩

theorem covers {menu : S → List (Nat × S)} {report : S → Option A} {start : S} {depth processed : Nat}
    {answer : List Nat × A} (source : returns menu report start answer) :
    answer ∈ published menu report start depth processed ∨
      ∃ job ∈ pending menu start depth processed, ∃ suffix, answer.1 = job.1 ++ suffix := by
  obtain ⟨round,read⟩ := source
  rcases Nat.lt_trichotomy round depth with earlier | same | later
  · exact .inl (List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨round,List.mem_range.mpr earlier,read⟩)))
  · subst round
    obtain ⟨parent,reached,result⟩ := List.mem_filterMap.mp read
    obtain ⟨value,atValue,rfl⟩ := Option.map_eq_some_iff.mp result
    have split : parent ∈ (wave menu start depth).take processed ++ (wave menu start depth).drop processed := by
      change parent ∈ wave menu start depth at reached
      simpa only [List.take_append_drop] using reached
    rcases List.mem_append.mp split with done_ | active
    · exact .inl (List.mem_append.mpr (.inr (List.mem_filterMap.mpr
        ⟨parent,done_,Option.map_eq_some_iff.mpr ⟨value,atValue,rfl⟩⟩)))
    · exact .inr ⟨parent,List.mem_append.mpr (.inl active),[],(List.append_nil _).symm⟩
  · obtain ⟨endpoint,reached,result⟩ := List.mem_filterMap.mp read
    obtain ⟨value,_,rfl⟩ := Option.map_eq_some_iff.mp result
    have height : round = (depth+1) + (round-depth-1) := by omega
    change endpoint ∈ wave menu start round at reached
    rw [height] at reached
    obtain ⟨child,next,suffix,extension⟩ := wave_ancestor reached
    obtain ⟨parent,reached,selected⟩ := List.mem_flatMap.mp next
    have split : parent ∈ (wave menu start depth).take processed ++ (wave menu start depth).drop processed := by
      change parent ∈ wave menu start depth at reached
      simpa only [List.take_append_drop] using reached
    rcases List.mem_append.mp split with done_ | active
    · exact .inr ⟨child,List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨parent,done_,selected⟩)),suffix,extension⟩
    · obtain ⟨hit,_,rfl⟩ := List.mem_map.mp selected
      exact .inr ⟨parent,List.mem_append.mpr (.inl active),[hit.1] ++ suffix,by simpa only [List.append_assoc] using extension⟩

/-- Every reply strictly below the first outstanding address is already
published. When no jobs remain this is the complete source observation. -/
theorem published_exact (menu : S → List (Nat × S))
    (ordered : ∀ s, (menu s).Pairwise fun a b => a.1 < b.1) (report : S → Option A)
    (start : S) (depth processed : Nat) (answer : List Nat × A) :
    answer ∈ published menu report start depth processed ↔
      returns menu report start answer ∧
      (rank answer.1 : WithTop Rank) < bound (pending menu start depth processed) := by
  constructor
  · intro visible
    refine ⟨published_sound visible,?_⟩
    cases remaining : pending menu start depth processed with
    | nil => exact WithTop.coe_lt_top _
    | cons first later =>
      have active : first ∈ pending menu start depth processed := remaining.symm ▸ List.mem_cons_self
      exact WithTop.coe_lt_coe.mpr (published_before_pending menu ordered report start depth processed visible active)
  · rintro ⟨source,earlier⟩
    rcases covers (depth := depth) (processed := processed) source with visible | ⟨job,waiting,suffix,address⟩
    · exact visible
    · rw [address] at earlier
      exact (not_lt_of_ge (bound_safe (pending_ordered menu ordered start depth processed) waiting suffix) earlier).elim

end Mettapedia.GSLT.Control.LocalStrategy.WaveFrontier
