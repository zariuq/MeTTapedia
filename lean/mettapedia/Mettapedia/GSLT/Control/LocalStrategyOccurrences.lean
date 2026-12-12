module

public import Mettapedia.GSLT.Control.LocalStrategyRuns
public import Mettapedia.GSLT.Control.OrderedFrontier
public import Mathlib.Data.List.Lex
public import Mathlib.Data.List.Shortlex
public import Mathlib.Order.Prod.Lex.Basic

/-! # Occurrence addresses for local strategies

At a root focus the ordered menu supplies the next address digit. Each
digit selects a menu slot, even if another slot has the same witness and
result. Structural continuations take only deterministic silent steps.
Shortlex on the guest address therefore gives a bound for an unfinished
path without counting administrative transitions as contractions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.LocalStrategy.Occurrences

open Mettapedia.Machines.Refocusing (BranchingStrategy Configuration)
open Control.OrderedFrontier (Frontier)

variable {T M F E : Type} {root : M}

def atChoice : Config T M F E root → Bool
  | .focus .. => true
  | _ => false

def atAttempt : Config T M F E root → Nat
  | .attempt .. => 1
  | _ => 0

def value : Config T M F E root → Option T
  | .search (.ret answer .nil) => some answer
  | _ => none

def needsClosedMenu (l : Language T M F E) (mode : M) (term : T) (word : List (Item M F)) : Bool :=
  match inspect l mode term word with
  | .pending => true
  | .root .. => !l.closed term
  | _ => false

/-- Inspect the next offer before dispatch erases the difference between
a missing rule and a root menu that has yet to close. -/
def menuOpen (l : Language T M F E) : Config T M F E root → Bool
  | .search (.eval (kind := m) term _) => needsClosedMenu l m term (l.word m term)
  | .search (.ret term (.cons (b := m) _ frame)) => needsClosedMenu l m (frame.put term) frame.rest
  | .focus _ (term,_,_) => !l.closed term
  | _ => false

private theorem needsClosedMenu_false (l : Language T M F E) (mode : M) (term : T) (word : List (Item M F))
    (closed : l.closed term = true) : needsClosedMenu l mode term word = false := by
  induction word with
  | nil =>
    cases accepted : l.accepts mode term <;> simp [needsClosedMenu,inspect,accepted]
  | cons first rest ih =>
    cases first with
    | field field sub =>
      cases found : l.locate term field <;> simp [needsClosedMenu,inspect,visit,found]
    | guarded guard field sub =>
      cases tested : test l term guard with
      | none => simp [needsClosedMenu,inspect,tested]
      | some present =>
        cases present
        · simpa only [needsClosedMenu,inspect,tested] using ih
        · cases found : l.locate term field <;> simp [needsClosedMenu,inspect,tested,visit,found]
    | root =>
      cases found : l.roots term with
      | nil => simpa only [needsClosedMenu,inspect,found,closed,ite_true] using ih
      | cons => simp [needsClosedMenu,inspect,found,closed]

theorem menuOpen_false (l : Language T M F E) (closed : ∀ term, l.closed term = true)
    (q : Config T M F E root) : menuOpen l q = false := by
  cases q with
  | search state =>
    cases state with
    | eval => exact needsClosedMenu_false l _ _ _ (closed _)
    | ret term ctx =>
      cases ctx with
      | nil => rfl
      | cons rest frame => exact needsClosedMenu_false l _ _ _ (closed _)
  | focus ctx redex =>
    obtain ⟨term,first,more⟩ := redex
    simp [menuOpen,closed]
  | attempt | blocked => rfl

/-- Number the original successor list at a focus. All other phases
have at most one continuation and consume no digit. -/
def next (l : Language T M F E) (q : Config T M F E root) : List (Option Nat × Config T M F E root) :=
  let candidates := ((machine l).machine root).step q
  if atChoice q then candidates.zipIdx.map (fun entry => (some entry.2,entry.1))
  else candidates.map (fun r => (none,r))

theorem next_projection (l : Language T M F E) (q : Config T M F E root) :
    (next l q).map Prod.snd = ((machine l).machine root).step q := by
  by_cases chooses : atChoice q <;> simp [next,chooses,List.map_map,Function.comp_def,List.zipIdx_map_fst]

theorem next_choice {l : Language T M F E} {q r : Config T M F E root} {tag : Option Nat}
    (moved : (tag,r) ∈ next l q) : tag.isSome = atChoice q := by
  cases chooses : atChoice q
  · simp only [next,chooses,Bool.false_eq_true,ite_false,List.mem_map] at moved
    obtain ⟨_,_,equal⟩ := moved
    rw [← (Prod.mk.inj equal).1]
    rfl
  · simp only [next,chooses,ite_true,List.mem_map] at moved
    obtain ⟨_,_,equal⟩ := moved
    rw [← (Prod.mk.inj equal).1]
    rfl

private theorem silent_target {l : Language T M F E} {q r s : Config T M F E root}
    (silent : atChoice q = false) (left : r ∈ ((machine l).machine root).step q)
    (right : s ∈ ((machine l).machine root).step q) : r = s := by
  cases q with
  | search q =>
    change r ∈ ((machine l).searchStep q).toList at left
    change s ∈ ((machine l).searchStep q).toList at right
    cases taken : (machine l).searchStep q <;> simp_all
  | focus context redex => cases silent
  | attempt context redex candidate =>
    change r ∈ [_] at left
    change s ∈ [_] at right
    exact (List.mem_singleton.mp left).trans (List.mem_singleton.mp right).symm
  | blocked context term => cases left

theorem next_address_unique {l : Language T M F E} {q r s : Config T M F E root} {tag : Option Nat}
    (left : (tag,r) ∈ next l q) (right : (tag,s) ∈ next l q) : r = s := by
  by_cases chooses : atChoice q
  · simp only [next,chooses,ite_true,List.mem_map] at left right
    obtain ⟨⟨a,i⟩,foundA,equalA⟩ := left
    obtain ⟨⟨b,j⟩,foundB,equalB⟩ := right
    obtain ⟨slotA,rfl⟩ := Prod.mk.inj equalA
    obtain ⟨slotB,rfl⟩ := Prod.mk.inj equalB
    have same := Option.some.inj (slotA.trans slotB.symm)
    change i = j at same
    subst j
    exact Option.some.inj ((List.mk_mem_zipIdx_iff_getElem?.mp foundA).symm.trans
      (List.mk_mem_zipIdx_iff_getElem?.mp foundB))
  · have silent : atChoice q = false := Bool.eq_false_of_not_eq_true chooses
    apply silent_target (l := l) silent
    · rw [← next_projection]
      exact List.mem_map_of_mem left
    · rw [← next_projection]
      exact List.mem_map_of_mem right

/-- A positioned path reads the same events as the reference machine.
Its address additionally remembers the selected occurrence of each menu. -/
inductive Path (l : Language T M F E) (root : M) :
    Config T M F E root → List Nat → List E → Config T M F E root → Prop where
  | nil {q} : Path l root q [] [] q
  | cons {q r target tag address events} (step : (tag,r) ∈ next l q)
      (tail : Path l root r address events target) :
      Path l root q (tag.toList ++ address) (eventAt q ++ events) target

theorem Path.append {l : Language T M F E} {q r s : Config T M F E root}
    {a b : List Nat} {w z : List E} (left : Path l root q a w r) (right : Path l root r b z s) :
    Path l root q (a ++ b) (w ++ z) s := by
  induction left with
  | nil => exact right
  | cons first _ ih => simpa only [List.append_assoc] using Path.cons first (ih right)

theorem Path.forget {l : Language T M F E} {q target : Config T M F E root} {address : List Nat} {events : List E}
    (traced : Path l root q address events target) : LocalStrategy.Path l q events target := by
  induction traced with
  | nil => exact .nil
  | cons step _ ih => exact .cons (by rw [← next_projection]; exact List.mem_map_of_mem step) ih

theorem locatePath {l : Language T M F E} {q target : Config T M F E root} {events : List E}
    (reference : LocalStrategy.Path l q events target) : ∃ address, Path l root q address events target := by
  induction reference with
  | nil => exact ⟨[],.nil⟩
  | cons step _ ih =>
    rw [← next_projection] at step
    obtain ⟨⟨tag,_⟩,numbered,rfl⟩ := List.mem_map.mp step
    obtain ⟨address,tail⟩ := ih
    exact ⟨tag.toList ++ address,.cons numbered tail⟩

theorem value_eq_return {q : Config T M F E root} {answer : T}
    (returned : value q = some answer) : q = .search (.ret answer .nil) := by
  cases q with
  | search state =>
    cases state with
    | eval => cases returned
    | ret v k =>
      cases k with
      | cons => cases returned
      | nil => cases returned; rfl
  | focus | attempt | blocked => cases returned

theorem value_next_empty {l : Language T M F E} {q : Config T M F E root} {answer : T}
    (returned : value q = some answer) : next l q = [] := by
  rw [value_eq_return returned]
  rfl

private theorem splitAddress {a b : Option Nat} {left right : List Nat}
    (kind : a.isSome = b.isSome) (same : a.toList ++ left = b.toList ++ right) : a = b ∧ left = right := by
  cases a <;> cases b <;> simp_all [Option.toList]

/-- At a stopped position the address determines the result and every
guest event, independently of duplicated candidates in the menu. -/
theorem Path.unique_end {l : Language T M F E} {q r s : Config T M F E root}
    {a b : List Nat} {w z : List E} (one : Path l root q a w r) (other : Path l root q b z s)
    (same : a = b) (closedR : next l r = []) (closedS : next l s = []) : r = s ∧ w = z := by
  induction one generalizing b z s with
  | nil => cases other with
    | nil => exact ⟨rfl,rfl⟩
    | cons step _ => simp [closedR] at step
  | cons left _ ih =>
    cases other with
    | nil => simp [closedS] at left
    | cons right tail =>
      obtain ⟨rfl,addresses⟩ := splitAddress ((next_choice left).trans (next_choice right).symm) same
      have states := next_address_unique left right
      cases states
      obtain ⟨ends,events⟩ := ih tail addresses closedR closedS
      exact ⟨ends,congrArg (eventAt _ ++ ·) events⟩

private theorem step_guest_count {l : Language T M F E} {q r : Config T M F E root} {tag : Option Nat}
    (step : (tag,r) ∈ next l q) :
    tag.toList.length + atAttempt q = (eventAt q).length + atAttempt r := by
  have kind := next_choice step
  have projected : r ∈ ((machine l).machine root).step q := by
    rw [← next_projection]
    exact List.mem_map_of_mem step
  cases q with
  | search state =>
    cases tag with
    | some => cases kind
    | none =>
      have plain {m : M} (ctx : Stack T M F E root m) (d : Mettapedia.Machines.Refocusing.Decision (signature T M F E) m) :
          atAttempt (Configuration.dispatch (Candidate := E × T) ctx d) = 0 := by cases d <;> rfl
      cases state with
      | eval t k =>
        obtain rfl := List.mem_singleton.mp projected
        simp only [Option.toList,List.length_nil,eventAt,Nat.zero_add]
        exact (plain _ _).symm
      | ret v k =>
        cases k with
        | nil => cases projected
        | cons rest f =>
          obtain rfl := List.mem_singleton.mp projected
          simp only [Option.toList,List.length_nil,eventAt,Nat.zero_add]
          exact (plain _ _).symm
  | focus ctx redex =>
    cases tag with
    | none => cases kind
    | some i =>
      obtain ⟨candidate,_,rfl⟩ := List.mem_map.mp projected
      rfl
  | attempt ctx redex candidate =>
    obtain rfl := List.mem_singleton.mp projected
    cases tag with
    | none => rfl
    | some => cases kind
  | blocked => cases projected

/-- Choosing the occurrence happens before its commitment step. At a
completed path these two counts coincide. -/
theorem Path.guest_count {l : Language T M F E} {q target : Config T M F E root} {address : List Nat} {events : List E}
    (traced : Path l root q address events target) :
    address.length + atAttempt q = events.length + atAttempt target := by
  induction traced with
  | nil => rfl
  | cons step _ ih =>
    have exactStep := step_guest_count step
    simp only [List.length_append]
    omega

def selectStep (l : Language T M F E) (q : Config T M F E root) (slot : Option Nat) :
    Option (Config T M F E root) :=
  ((next l q).find? fun edge => edge.1 == slot).map Prod.snd

theorem selectStep_iff {l : Language T M F E} {q r : Config T M F E root} {slot : Option Nat} :
    selectStep l q slot = some r ↔ (slot,r) ∈ next l q := by
  cases found : (next l q).find? (fun edge => edge.1 == slot) with
  | none =>
    simp only [selectStep,found,Option.map_none,reduceCtorEq,false_iff]
    intro edge
    have nonempty : ((next l q).find? fun candidate => candidate.1 == slot).isSome :=
      List.find?_isSome.mpr ⟨(slot,r),edge,by simp⟩
    simp [found] at nonempty
  | some edge =>
    obtain ⟨tag,state⟩ := edge
    have selected : (tag == slot) = true :=
      List.find?_some (p := fun (edge : Option Nat × Config T M F E root) => edge.1 == slot) found
    have same : tag = slot := beq_iff_eq.mp selected
    subst tag
    have legal := List.mem_of_find?_eq_some found
    simp only [selectStep,found,Option.map_some,Option.some.injEq]
    exact ⟨fun eq => eq ▸ legal,fun choice => next_address_unique legal choice⟩

def takeDigit (q : Config T M F E root) (address : List Nat) : Option (Option Nat × List Nat) :=
  if atChoice q then
    match address with
    | [] => none
    | slot :: rest => some (some slot,rest)
  else some (none,address)

theorem takeDigit_iff {q : Config T M F E root} {address rest : List Nat} {slot : Option Nat} :
    takeDigit q address = some (slot,rest) ↔ slot.isSome = atChoice q ∧ address = slot.toList ++ rest := by
  cases focus : atChoice q <;> cases slot <;> cases address <;> simp [takeDigit,focus,Option.toList]

/-- Read the events and value of one occurrence with a finite transition allowance. -/
def readAddress (l : Language T M F E) : Nat → Config T M F E root → List Nat → Option (List E × T)
  | fuel,q,address => match value q with
    | some answer => if address.isEmpty then some ([],answer) else none
    | none => match fuel with
      | 0 => none
      | more+1 => do
        let (slot,rest) ← takeDigit q address
        let r ← selectStep l q slot
        let (events,answer) ← readAddress l more r rest
        return (eventAt q ++ events,answer)

theorem readAddress_sound {l : Language T M F E} {q : Config T M F E root} {fuel : Nat} {address : List Nat}
    {events : List E} {answer : T} (read : readAddress l fuel q address = some (events,answer)) :
    Path l root q address events (.search (.ret answer .nil)) := by
  induction fuel generalizing q address events answer with
  | zero =>
    cases returned : value q with
    | none => simp [readAddress,returned] at read
    | some result =>
      cases address with
      | cons => simp [readAddress,returned] at read
      | nil =>
        obtain ⟨rfl,rfl⟩ : [] = events ∧ result = answer := by simpa [readAddress,returned] using read
        rw [value_eq_return returned]
        exact .nil
  | succ fuel ih =>
    cases returned : value q with
    | some result =>
      cases address with
      | cons => simp [readAddress,returned] at read
      | nil =>
        obtain ⟨rfl,rfl⟩ : [] = events ∧ result = answer := by simpa [readAddress,returned] using read
        rw [value_eq_return returned]
        exact .nil
    | none =>
      cases route : takeDigit q address with
      | none => simp [readAddress,returned,route] at read
      | some branch =>
        obtain ⟨slot,rest⟩ := branch
        cases moved : selectStep l q slot with
        | none => simp [readAddress,returned,route,moved] at read
        | some r =>
          cases resumed : readAddress l fuel r rest with
          | none => simp [readAddress,returned,route,moved,resumed] at read
          | some reply =>
            obtain ⟨tail,result⟩ := reply
            obtain ⟨rfl,rfl⟩ : eventAt q ++ tail = events ∧ result = answer := by
              simpa [readAddress,returned,route,moved,resumed] using read
            rw [(takeDigit_iff.mp route).2]
            exact .cons (selectStep_iff.mp moved) (ih resumed)

theorem Path.readAddress_complete {l : Language T M F E} {q stop : Config T M F E root} {address : List Nat}
    {events : List E} {answer : T} (path : Path l root q address events stop)
    (returned : value stop = some answer) : ∃ fuel, readAddress l fuel q address = some (events,answer) := by
  induction path with
  | nil => exact ⟨0,by simp [readAddress,returned]⟩
  | @cons q r stop slot rest tail step path ih =>
    obtain ⟨fuel,read⟩ := ih returned
    have active : value q = none := by
      cases returned : value q with
      | none => rfl
      | some answer => simp [value_next_empty returned] at step
    have digits : takeDigit q (slot.toList ++ rest) = some (slot,rest) :=
      takeDigit_iff.mpr ⟨next_choice step,rfl⟩
    exact ⟨fuel+1,by simp [readAddress,active,digits,selectStep_iff.mpr step,read]⟩

def Returns (l : Language T M F E) (start : Config T M F E root) (address : List Nat) : Prop :=
  ∃ events stop answer, Path l root start address events stop ∧ value stop = some answer

/-- The occurrence-reading preserves the independent local-word
evaluation, including every event in the witness. -/
theorem evaluates_iff (l : Language T M F E) (m : M) (term answer : T) (events : List E) :
    (∃ address, Path l m (.search (.eval term .nil)) address events (.search (.ret answer .nil))) ↔
      Evaluates l m term (l.word m term) events answer := by
  rw [← machine_iff]
  exact ⟨fun ⟨_,path⟩ => path.forget,locatePath⟩

structure Job (T M F E : Type) (root : M) where
  address : List Nat
  state : Config T M F E root

def Job.remaining (job : Job T M F E root) (l : Language T M F E) (address : List Nat) : Prop :=
  ∃ suffix, address = job.address ++ suffix ∧ Returns l job.state suffix

/-- One source frontier. Pending jobs account for every result that has
yet to be returned, together with the actual address already selected. -/
structure Snapshot (l : Language T M F E) (start : Config T M F E root) where
  ready : Finset (List Nat)
  pending : List (Job T M F E root)
  awaiting : List (Job T M F E root)
  sound : ∀ address ∈ ready, Returns l start address
  reached : ∀ job ∈ pending ++ awaiting, ∃ events, Path l root start job.address events job.state
  openMenu : ∀ job ∈ awaiting, menuOpen l job.state = true
  covers : ∀ address, Returns l start address → address ∈ ready ∨
    (∃ job ∈ pending, job.remaining l address) ∨ ∃ job ∈ awaiting, job.remaining l address

def Snapshot.initial (l : Language T M F E) (start : Config T M F E root) : Snapshot l start where
  ready := ∅
  pending := [⟨[],start⟩]
  awaiting := []
  sound := by simp
  reached := by
    intro job present
    obtain rfl := List.mem_singleton.mp (by simpa using present)
    exact ⟨[],.nil⟩
  openMenu := by simp
  covers := fun address returned => .inr (.inl ⟨⟨[],start⟩,List.mem_singleton_self _,address,rfl,returned⟩)

def Job.child (job : Job T M F E root) (edge : Option Nat × Config T M F E root) : Job T M F E root :=
  ⟨job.address ++ edge.1.toList,edge.2⟩

def Snapshot.advance {l : Language T M F E} {start : Config T M F E root}
    (snapshot : Snapshot l start) : Snapshot l start :=
  match pending : snapshot.pending with
  | [] => snapshot
  | first :: rest =>
    have reachedFirst := snapshot.reached first (List.mem_append.mpr (.inl (pending.symm ▸ List.mem_cons_self)))
    have reachedOther := fun (job : Job T M F E root) (found : job ∈ rest ∨ job ∈ snapshot.awaiting) =>
      snapshot.reached job (List.mem_append.mpr (found.imp (fun earlier => pending.symm ▸ List.mem_cons_of_mem _ earlier) id))
    if menu : menuOpen l first.state = true then by
      refine ⟨snapshot.ready,rest,first :: snapshot.awaiting,snapshot.sound,?_,?_,?_⟩
      · intro job available
        simp only [List.mem_append,List.mem_cons] at available
        rcases available with later | rfl | earlier
        · exact reachedOther job (.inl later)
        · exact reachedFirst
        · exact reachedOther job (.inr earlier)
      · intro job asleep
        rcases List.mem_cons.mp asleep with rfl | earlier
        · exact menu
        · exact snapshot.openMenu _ earlier
      · intro key reachable
        rcases snapshot.covers key reachable with earlier | ⟨job,available,continues⟩ | ⟨job,asleep,continues⟩
        · exact .inl earlier
        · rw [pending,List.mem_cons] at available
          rcases available with equal | available
          · subst job
            exact .inr (.inr ⟨first,List.mem_cons_self,continues⟩)
          · exact .inr (.inl ⟨job,available,continues⟩)
        · exact .inr (.inr ⟨job,List.mem_cons_of_mem _ asleep,continues⟩)
    else
      match returned : value first.state with
      | some answer => by
        refine ⟨insert first.address snapshot.ready,rest,snapshot.awaiting,?_,?_,snapshot.openMenu,?_⟩
        · intro key member
          rcases Finset.mem_insert.mp member with rfl | earlier
          · obtain ⟨events,path⟩ := reachedFirst
            exact ⟨events,first.state,answer,path,returned⟩
          · exact snapshot.sound key earlier
        · intro job available
          exact reachedOther job (List.mem_append.mp available)
        · intro key reachable
          rcases snapshot.covers key reachable with earlier | ⟨job,available,continues⟩ | asleep
          · exact .inl (Finset.mem_insert_of_mem earlier)
          · rw [pending,List.mem_cons] at available
            rcases available with rfl | available
            · obtain ⟨extra,same,events,terminal,v,path,_⟩ := continues
              cases path with
              | nil => exact .inl (by simp [same])
              | cons moved _ => rw [value_next_empty returned] at moved; cases moved
            · exact .inr (.inl ⟨job,available,continues⟩)
          · exact .inr (.inr asleep)
      | none => by
        let children := (next l first.state).map first.child
        refine ⟨snapshot.ready,rest ++ children,snapshot.awaiting,snapshot.sound,?_,snapshot.openMenu,?_⟩
        · intro job available
          simp only [List.mem_append] at available
          rcases available with (kept | newborn) | parked
          · exact reachedOther job (.inl kept)
          · obtain ⟨⟨tag,state⟩,selected,rfl⟩ := List.mem_map.mp newborn
            obtain ⟨events,path⟩ := reachedFirst
            refine ⟨events ++ eventAt first.state,?_⟩
            simpa [Job.child] using path.append (Path.cons selected Path.nil)
          · exact reachedOther job (.inr parked)
        · intro key reachable
          rcases snapshot.covers key reachable with ready | ⟨job,available,continues⟩ | asleep
          · exact .inl ready
          · rw [pending,List.mem_cons] at available
            rcases available with equal | kept
            · subst job
              obtain ⟨extra,same,events,terminal,v,path,done_⟩ := continues
              cases path with
              | nil => rw [returned] at done_; contradiction
              | @cons _ state _ tag suffix tailEvents moved tail =>
                exact .inr (.inl ⟨first.child (tag,state),
                  List.mem_append.mpr (.inr (List.mem_map_of_mem moved)),
                  suffix,by simpa [Job.child,List.append_assoc] using same,tailEvents,terminal,v,tail,done_⟩)
            · exact .inr (.inl ⟨job,List.mem_append.mpr (.inl kept),continues⟩)
          · exact .inr (.inr asleep)

def Snapshot.advanceBy {l : Language T M F E} {start : Config T M F E root} : Nat → Snapshot l start → Snapshot l start
  | 0, snapshot => snapshot
  | n+1, snapshot => advanceBy n snapshot.advance

theorem Snapshot.advanceBy_add {l : Language T M F E} {start : Config T M F E root} (snapshot : Snapshot l start)
    (first later : Nat) : snapshot.advanceBy (first + later) = (snapshot.advanceBy first).advanceBy later := by
  induction first generalizing snapshot with
  | zero => simp [Snapshot.advanceBy]
  | succ first ih =>
    rw [Nat.succ_add]
    exact ih snapshot.advance

private theorem queue_tail {l : Language T M F E} {start : Config T M F E root} (snapshot : Snapshot l start)
    {first : Job T M F E root} {rest : List (Job T M F E root)} (ordered : snapshot.pending = first :: rest) :
    ∃ extra, snapshot.advance.pending = rest ++ extra := by
  unfold Snapshot.advance
  split
  · rename_i empty
    rw [empty] at ordered
    cases ordered
  · rename_i head tail headAndTail
    obtain ⟨_,rfl⟩ := List.cons.inj (headAndTail.symm.trans ordered)
    split
    · exact ⟨[],by simp⟩
    · split
      · exact ⟨[],by simp⟩
      · exact ⟨_,rfl⟩

private theorem seek {l : Language T M F E} {start : Config T M F E root} (snapshot : Snapshot l start)
    (earlier later : List (Job T M F E root)) (job : Job T M F E root)
    (pending : snapshot.pending = earlier ++ job :: later) :
    ∃ afterwards, (snapshot.advanceBy earlier.length).pending = job :: afterwards := by
  induction earlier generalizing snapshot later with
  | nil => exact ⟨later,pending⟩
  | cons first earlier ih =>
    obtain ⟨extra,queue⟩ := queue_tail snapshot pending
    change snapshot.advance.pending = (earlier ++ job :: later) ++ extra at queue
    exact ih snapshot.advance (later ++ extra) (by simpa only [List.append_assoc,List.cons_append] using queue)

private theorem advance_head {l : Language T M F E} {start : Config T M F E root} (snapshot : Snapshot l start)
    {first : Job T M F E root} {rest : List (Job T M F E root)} (ordered : snapshot.pending = first :: rest)
    (closed : menuOpen l first.state = false) :
    (snapshot.advance.ready = snapshot.ready ∪ ((value first.state).toList.map (fun _ => first.address)).toFinset) ∧
      (∀ edge ∈ next l first.state, first.child edge ∈ snapshot.advance.pending) := by
  unfold Snapshot.advance
  split
  · rename_i empty
    rw [empty] at ordered
    cases ordered
  · rename_i head tail headAndTail
    obtain ⟨rfl,rfl⟩ := List.cons.inj (headAndTail.symm.trans ordered)
    split
    · rename_i open_
      rw [closed] at open_
      cases open_
    · split
      · rename_i answer returned
        have empty := value_next_empty (l := l) returned
        simp [returned,empty]
      · rename_i returned
        simp only [returned,Option.toList,List.map_nil,List.toFinset_nil,Finset.union_empty,true_and]
        intro edge found
        exact List.mem_append.mpr (.inr (List.mem_map_of_mem found))

/-- When its reachable menus are closed, a finite returning path
eventually becomes ready under FIFO scheduling. -/
theorem Snapshot.eventually_ready {l : Language T M F E} {start : Config T M F E root}
    {q stop : Config T M F E root} {suffix : List Nat} {events : List E} {answer : T}
    (path : Path l root q suffix events stop) (returned : value stop = some answer)
    (closed : ∀ {state address trace}, Path l root q address trace state → menuOpen l state = false)
    (snapshot : Snapshot l start) (before : List Nat) (listed : ⟨before,q⟩ ∈ snapshot.pending) :
    ∃ steps, before ++ suffix ∈ (snapshot.advanceBy steps).ready := by
  induction path generalizing snapshot before with
  | nil =>
    obtain ⟨earlier,later,queue⟩ := List.append_of_mem listed
    obtain ⟨afterwards,head⟩ := seek snapshot earlier later _ queue
    have announcement := (advance_head _ head (closed Path.nil)).1
    refine ⟨earlier.length + 1,?_⟩
    rw [Snapshot.advanceBy_add]
    change before ++ [] ∈ (snapshot.advanceBy earlier.length).advance.ready
    rw [announcement]
    simp [returned]
  | @cons q r stop tag suffix events step tail ih =>
    obtain ⟨earlier,later,queue⟩ := List.append_of_mem listed
    obtain ⟨afterwards,head⟩ := seek snapshot earlier later _ queue
    have reached := (advance_head _ head (closed Path.nil)).2 _ step
    obtain ⟨steps,ready⟩ := ih returned (fun seen => closed (.cons step seen))
      (snapshot.advanceBy earlier.length).advance (before ++ tag.toList) reached
    refine ⟨earlier.length + (1 + steps),?_⟩
    rw [Snapshot.advanceBy_add,Snapshot.advanceBy_add]
    simpa only [Snapshot.advanceBy,List.append_assoc] using ready

theorem eventually_ready_of_evaluates {l : Language T M F E} {mode : M} {term result : T} {events : List E}
    (menus : ∀ subject, l.closed subject = true)
    (run : Evaluates l mode term (l.word mode term) events result) :
    ∃ address steps, address.length = events.length ∧
      address ∈ ((Snapshot.initial l (.search (.eval term (.nil : Stack T M F E mode mode)))).advanceBy steps).ready := by
  obtain ⟨address,path⟩ := (evaluates_iff l mode term result events).mpr run
  let frontier := Snapshot.initial l (.search (.eval term (.nil : Stack T M F E mode mode)))
  obtain ⟨steps,ready⟩ := Snapshot.eventually_ready path rfl
    (fun {state _address _trace} _ => menuOpen_false l menus state) frontier [] (List.mem_singleton_self _)
  exact ⟨address,steps,by simpa [atAttempt] using path.guest_count,ready⟩

def Snapshot.remaining {l : Language T M F E} {start : Config T M F E root}
    (snapshot : Snapshot l start) : List (Job T M F E root) := snapshot.pending ++ snapshot.awaiting

theorem Snapshot.advance_from {l : Language T M F E} {start : Config T M F E root} (snapshot : Snapshot l start)
    {job : Job T M F E root} (present : job ∈ snapshot.advance.remaining) :
    ∃ prior ∈ snapshot.remaining, ∃ suffix, job.address = prior.address ++ suffix := by
  have unchanged (known : job ∈ snapshot.remaining) :
      ∃ prior ∈ snapshot.remaining, ∃ suffix, job.address = prior.address ++ suffix :=
    ⟨job,known,[],(List.append_nil _).symm⟩
  unfold Snapshot.advance at present
  split at present
  · exact unchanged present
  · rename_i first rest queue
    have keep (tail : job ∈ rest ∨ job ∈ snapshot.awaiting) : job ∈ snapshot.remaining := by
      rw [Snapshot.remaining,queue,List.mem_append,List.mem_cons]
      exact tail.elim (fun h => .inl (.inr h)) Or.inr
    have atHead : first ∈ snapshot.remaining := by
      rw [Snapshot.remaining,queue]
      exact List.mem_append.mpr (.inl List.mem_cons_self)
    split at present
    · change job ∈ rest ++ first :: snapshot.awaiting at present
      simp only [List.mem_append,List.mem_cons] at present
      rcases present with later | rfl | parked
      · exact unchanged (keep (.inl later))
      · exact unchanged atHead
      · exact unchanged (keep (.inr parked))
    · split at present
      · change job ∈ rest ++ snapshot.awaiting at present
        exact unchanged (keep (List.mem_append.mp present))
      · change job ∈ (rest ++ (next l first.state).map first.child) ++ snapshot.awaiting at present
        simp only [List.mem_append] at present
        rcases present with (later | produced) | parked
        · exact unchanged (keep (.inl later))
        · obtain ⟨edge,_,rfl⟩ := List.mem_map.mp produced
          exact ⟨first,atHead,edge.1.toList,rfl⟩
        · exact unchanged (keep (.inr parked))

abbrev Rank := Lex (Nat × List Nat)

def rank (address : List Nat) : Rank := toLex (address.length,address)

def Rank.address (key : Rank) : List Nat := (ofLex key).2

theorem rank_injective : Function.Injective rank := fun _ _ same => congrArg Rank.address same

theorem rank_lt {left right : List Nat} :
    rank left < rank right ↔ List.Shortlex (· < ·) left right := Iff.rfl

theorem rank_append (before rest : List Nat) : rank before ≤ rank (before ++ rest) := by
  rcases List.shortlex_nil_or_eq_nil (r := (· < ·)) rest with shorter | rfl
  · simpa only [List.append_nil] using (rank_lt.mpr (shorter.append_left before)).le
  · simp

/-- Every caller transports the same local order through its own address.
The table does not need a different ordering for each subscriber. -/
theorem rank_prepend (before left right : List Nat) :
    rank (before ++ left) < rank (before ++ right) ↔ rank left < rank right := by
  simp only [rank_lt]
  induction before with
  | nil => rfl
  | cons _ rest ih => simpa only [List.cons_append,List.shortlex_cons_iff] using ih

def Snapshot.frontier {l : Language T M F E} {start : Config T M F E root} (snapshot : Snapshot l start) :
    Frontier (fun key : Rank => ∃ address, rank address = key ∧ Returns l start address)
      (fun (i : Fin snapshot.remaining.length) key => ∃ address, rank address = key ∧ snapshot.remaining[i].remaining l address) where
  ready := snapshot.ready.image rank
  running := Finset.univ
  sound := by
    intro key found
    obtain ⟨address,ready,rfl⟩ := Finset.mem_image.mp found
    exact ⟨address,rfl,snapshot.sound address ready⟩
  covers := by
    rintro key ⟨address,rfl,returned⟩
    rcases snapshot.covers address returned with ready | still
    · exact .inl (Finset.mem_image_of_mem rank ready)
    · obtain ⟨job,waiting,cont⟩ : ∃ job ∈ snapshot.remaining, job.remaining l address := by
        rcases still with ⟨job,runnable,cont⟩ | ⟨job,asleep,cont⟩
        · exact ⟨job,List.mem_append.mpr (.inl runnable),cont⟩
        · exact ⟨job,List.mem_append.mpr (.inr asleep),cont⟩
      obtain ⟨i,inBounds,same⟩ := List.getElem_of_mem waiting
      exact .inr ⟨⟨i,inBounds⟩,Finset.mem_univ _,address,rfl,same.symm ▸ cont⟩

def jobsBound : List (Job T M F E root) → WithTop Rank
  | [] => ⊤
  | job :: rest => min (rank job.address : WithTop Rank) (jobsBound rest)

theorem le_jobsBound (jobs : List (Job T M F E root)) (key : WithTop Rank) :
    key ≤ jobsBound jobs ↔ ∀ job ∈ jobs, key ≤ (rank job.address : WithTop Rank) := by
  induction jobs with
  | nil => simp [jobsBound]
  | cons first rest ih => simp [jobsBound,le_min_iff,ih]

def Snapshot.bound {l : Language T M F E} {start : Config T M F E root} (snapshot : Snapshot l start) : WithTop Rank :=
  jobsBound snapshot.remaining

theorem Snapshot.bound_safe {l : Language T M F E} {start : Config T M F E root} (snapshot : Snapshot l start) :
    snapshot.frontier.BelowRemaining snapshot.bound := by
  rintro i _ key ⟨_,rfl,suffix,rfl,_⟩
  exact ((le_jobsBound _ _).mp le_rfl _ (List.getElem_mem _)).trans
    (WithTop.coe_le_coe.mpr (rank_append _ suffix))

theorem Snapshot.bound_eq_top {l : Language T M F E} {start : Config T M F E root} (snapshot : Snapshot l start) :
    snapshot.bound = ⊤ ↔ snapshot.pending = [] ∧ snapshot.awaiting = [] := by
  rw [← List.append_eq_nil_iff]
  change snapshot.bound = ⊤ ↔ snapshot.remaining = []
  cases remaining : snapshot.remaining with
  | nil => simp [Snapshot.bound,remaining,jobsBound]
  | cons job rest =>
    constructor
    · intro top
      have before := (le_jobsBound _ _).mp (show (⊤ : WithTop Rank) ≤ snapshot.bound by rw [top])
        job (remaining.symm ▸ List.mem_cons_self)
      exact (WithTop.not_top_le_coe _ before).elim
    · intro impossible
      cases impossible

/-- The bound is derived from the open paths of the actual source
machine. Nothing already determined can be withheld by a later key. -/
theorem Snapshot.publish_exact {l : Language T M F E} {start : Config T M F E root} (snapshot : Snapshot l start)
    (address : List Nat) : rank address ∈ snapshot.frontier.publish snapshot.bound ↔
      Returns l start address ∧ (rank address : WithTop Rank) < snapshot.bound := by
  rw [Frontier.publish_exact _ _ snapshot.bound_safe]
  constructor
  · rintro ⟨⟨other,same,returned⟩,below⟩
    exact ⟨rank_injective same ▸ returned,below⟩
  · exact fun ⟨returned,below⟩ => ⟨⟨address,rfl,returned⟩,below⟩

theorem Snapshot.publish_replay {l : Language T M F E} {start : Config T M F E root} (snapshot : Snapshot l start)
    (address : List Nat) : rank address ∈ snapshot.frontier.publish snapshot.bound ↔
      ∃ fuel events answer, readAddress l fuel start address = some (events,answer) ∧
        (rank address : WithTop Rank) < snapshot.bound := by
  rw [snapshot.publish_exact]
  constructor
  · rintro ⟨⟨events,_,answer,path,returned⟩,below⟩
    obtain ⟨fuel,read⟩ := path.readAddress_complete returned
    exact ⟨fuel,events,answer,read,below⟩
  · rintro ⟨fuel,events,answer,read,below⟩
    exact ⟨⟨events,_,answer,readAddress_sound read,rfl⟩,below⟩

theorem Snapshot.finished_all {l : Language T M F E} {start : Config T M F E root} (snapshot : Snapshot l start)
    (noWork : snapshot.pending = []) (noMenus : snapshot.awaiting = []) (address : List Nat) :
    rank address ∈ snapshot.frontier.publish snapshot.bound ↔ Returns l start address := by
  rw [snapshot.publish_exact,(snapshot.bound_eq_top).mpr ⟨noWork,noMenus⟩]
  exact and_iff_left (WithTop.coe_lt_top _)

theorem Snapshot.advance_bound {l : Language T M F E} {start : Config T M F E root} (snapshot : Snapshot l start) :
    snapshot.bound ≤ snapshot.advance.bound := by
  apply (le_jobsBound _ _).mpr
  intro job pending
  obtain ⟨prior,earlier,suffix,extension⟩ := snapshot.advance_from pending
  rw [extension]
  exact ((le_jobsBound _ _).mp le_rfl _ earlier).trans
    (WithTop.coe_le_coe.mpr (rank_append _ suffix))

theorem Snapshot.advanceBy_bound {l : Language T M F E} {start : Config T M F E root} (snapshot : Snapshot l start)
    (steps : Nat) : snapshot.bound ≤ (snapshot.advanceBy steps).bound := by
  induction steps generalizing snapshot with
  | zero => exact le_rfl
  | succ _ ih => exact snapshot.advance_bound.trans (ih snapshot.advance)

/-- Every call to advance publishes a contiguous prefix extension. A
change in how much pending work is done cannot retract an answer. -/
theorem Snapshot.publish_extends {l : Language T M F E} {start : Config T M F E root} (snapshot : Snapshot l start)
    (steps : Nat) :
    snapshot.frontier.publish snapshot.bound <+:
      (snapshot.advanceBy steps).frontier.publish (snapshot.advanceBy steps).bound :=
  snapshot.frontier.extends _ snapshot.bound_safe (snapshot.advanceBy steps).bound_safe
    (snapshot.advanceBy_bound steps)

section

private def duplicateMenu : Language Nat Unit Unit Unit where
  word := fun _ t => if t = 0 then [.root] else []
  locate := fun _ _ => none
  readback := by simp
  hasHead := fun _ _ => false
  roots := fun t => if t = 0 then [((),1),((),1)] else []
  closed := fun _ => true
  accepts := fun _ t => t == 1

private def duplicateStart : Config Nat Unit Unit Unit () := .search (.eval (0 : Nat) .nil)

private def duplicateAfter (steps : Nat) : Snapshot duplicateMenu duplicateStart :=
  (Snapshot.initial duplicateMenu duplicateStart).advanceBy steps

example : (readAddress duplicateMenu 4 duplicateStart [0],readAddress duplicateMenu 4 duplicateStart [1]) =
    (some ([()],1),some ([()],1)) := by decide

example : readAddress duplicateMenu 4 duplicateStart [2] = none := by decide

-- A single answer can leave the frontier while a later equal-valued
-- occurrence is pending at exactly the same guest depth.
example : (duplicateAfter 7).pending.map Job.address = [[1]] := by decide

private theorem firstSlot : rank [0] < rank [1] :=
  rank_lt.mpr ((List.shortlex_singleton_iff _ _).2 (by decide))

example : (duplicateAfter 7).frontier.publish (duplicateAfter 7).bound = [rank [0]] := by
  have ready : (duplicateAfter 7).frontier.ready = {rank [0]} := by
    change (Finset.image rank (insert [0] ∅)) = _
    simp
  have bound : (duplicateAfter 7).bound = (rank [1] : WithTop Rank) := by
    change min (rank [1] : WithTop Rank) ⊤ = _
    simp
  simp only [Frontier.publish,ready,bound,WithTop.coe_lt_coe]
  rw [Finset.filter_singleton]
  simp only [firstSlot,ite_true,Finset.sort_singleton]

example : (duplicateAfter 8).frontier.publish (duplicateAfter 8).bound = [rank [0],rank [1]] := by
  have ready : (duplicateAfter 8).frontier.ready = insert (rank [0]) {rank [1]} := by
    change (Finset.image rank (insert [1] (insert [0] ∅))) = _
    simpa using Finset.pair_comm (rank [1]) (rank [0])
  have bound : (duplicateAfter 8).bound = (⊤ : WithTop Rank) := rfl
  simp only [Frontier.publish,ready,bound,WithTop.coe_lt_top,Finset.filter_true]
  have order (other : Rank) (found : other ∈ ({rank [1]} : Finset Rank)) : rank [0] ≤ other :=
    (Finset.mem_singleton.mp found).symm ▸ firstSlot.le
  rw [Finset.sort_insert (r := (· ≤ ·)) order (by simp [firstSlot.ne]),Finset.sort_singleton]

private def incompleteMenu (openEarlier closed : Bool) : Language Nat Unit Unit Unit where
  word := fun _ t => if t = 2 then [] else [.root]
  locate := fun _ _ => none
  readback := by simp
  hasHead := fun _ _ => false
  roots := fun t => if t = 0 then
    if openEarlier then [((),1),((),2)] else [((),2),((),1)]
    else []
  closed := fun t => t != 1 || closed
  accepts := fun _ t => t == 2

private def afterIncomplete (openEarlier closed : Bool) (steps : Nat) :
    Snapshot (incompleteMenu openEarlier closed) duplicateStart :=
  (Snapshot.initial (incompleteMenu openEarlier closed) duplicateStart).advanceBy steps

-- Dispatch alone cannot distinguish the two source cases.
example : ((machine (incompleteMenu true false)).machine ()).step (.search (.eval (1 : Nat) .nil)) =
    ((machine (incompleteMenu true true)).machine ()).step (.search (.eval (1 : Nat) .nil)) := rfl

example : (afterIncomplete true false 7).awaiting.map Job.address = [[0]] := by decide

-- The later answer is ready but an earlier menu is still open.
example : (afterIncomplete true false 7).frontier.publish (afterIncomplete true false 7).bound = [] := by
  have ready : (afterIncomplete true false 7).frontier.ready = {rank [1]} := by
    change (Finset.image rank (insert [1] ∅)) = _
    simp
  have bound : (afterIncomplete true false 7).bound = (rank [0] : WithTop Rank) := by
    change min (rank [0] : WithTop Rank) ⊤ = _
    simp
  simp only [Frontier.publish,ready,bound,WithTop.coe_lt_coe,Finset.filter_singleton,firstSlot.not_gt,ite_false,
    Finset.sort_empty]

-- The same stopped branch, now with a complete menu, no longer holds the answer.
example : (afterIncomplete true true 8).frontier.publish (afterIncomplete true true 8).bound = [rank [1]] := by
  have ready : (afterIncomplete true true 8).frontier.ready = {rank [1]} := by
    change (Finset.image rank (insert [1] ∅)) = _
    simp
  have bound : (afterIncomplete true true 8).bound = (⊤ : WithTop Rank) := rfl
  simp [Frontier.publish,ready,bound]

private def emptyFallthrough (closed : Bool) : Language Nat Unit Unit Unit :=
  { incompleteMenu true closed with accepts := fun _ t => t == 1 || t == 2 }

-- Closing the earlier menu with no contraction can return at its
-- existing address. An open empty menu retains that lower bound.
example :
    ((Snapshot.initial (emptyFallthrough false) duplicateStart).advanceBy 7).awaiting.map Job.address = [[0]] ∧
      readAddress (emptyFallthrough true) 4 duplicateStart [0] = some ([()],1) := by decide

end

end Mettapedia.GSLT.Control.LocalStrategy.Occurrences
