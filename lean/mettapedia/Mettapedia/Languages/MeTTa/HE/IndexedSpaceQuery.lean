module

public import Mettapedia.Languages.MeTTa.HE.IndexedQueryTrie
public import Mettapedia.Languages.MeTTa.HE.RawBindingReconciliationReplay
public import Mettapedia.Languages.MeTTa.HE.RawBindingSupport
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.TypeReadSupply
public import Mettapedia.Machines.FirstAppearanceOrdinal
public import Mettapedia.Machines.ReadOnlyQueryAccumulator

/-!
# The ordered grounding-space match word

An equality query visits its exact continuations first and then tests
the unifying edges. A variable or native matching query instead
unpacks one whole stored atom. The stored atom is freshened on the
left. If its standalone match offers any frames, the continuation is
read once. Its frames are the outer loop of the subsequent merge;
looping merged frames are discarded here, before space narrowing.
Every reached raw reply protects its name support before the next
opening, including replies the loop check discards.

The literal directory and the local edge words are distinct parts of
the reached index. The directory gives all registered equal spellings
in its own order. Without a directory hit, equality scans the local
literal keys. An unresolved comparison is not an empty result.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.IndexedSpaceQuery

open Mettapedia.Languages.MeTTa.OSLFCore (GroundedValue)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.TypeReadSupply (Supply remember)
open Mettapedia.Machines.ReadOnlyQuery
open Spec.Eval.Entry (Value)
open RawBindingScopeExit (Frame)
open RawBindingReconciliation (Profile Request Reply Query ask looping continueWith traverseWord collectWords evaluate run_traverse_word)
open RawBindingReconciliation (readSupport)
open Mettapedia.Machines.FirstAppearanceOrdinal (mem_scan)
open RawBindingReconciliation.Replay (Ready Extends completed_query_covered completed_query_replays)
open IndexedQueryTrie (Trie Below openingChildren spellingChildren literalChildren unifyingChildren unpack)

inductive ScalarMode where
  | keyed
  | localEquality
  | unifying
  deriving DecidableEq

/-- The semantic capabilities of grounded atoms and the reached order
of registered spellings. Equality on opaque payloads may be open. -/
structure Alphabet where
  mode : GroundedValue → ScalarMode
  directory : List (Nat × Value)
  equal : Value → Value → Option Bool

def classify (alphabet : Alphabet) : Value → ScalarMode
  | .symbol _ => .keyed
  | .var _ => .unifying
  | .expression .. => .localEquality
  | .grounded value => alphabet.mode value

def select {A B : Type} (items : List A) (test : A → Option Bool) (emit : A → B) : Option (List B) :=
  collectWords items fun item => (test item).map fun keep => if keep then [emit item] else []

def registered (alphabet : Alphabet) (atom : Value) : Option (List Nat) :=
  select alphabet.directory (fun (_,stored) => alphabet.equal stored atom) Prod.fst

def byLocalEquality (alphabet : Alphabet) (trie : Trie) (atom : Value) : Option (List (Below trie)) :=
  select (literalChildren trie) (fun ((_,stored),_) => alphabet.equal stored atom) Prod.snd

def equalBranches (alphabet : Alphabet) (trie : Trie) (atom : Value) : Option (List (Below trie)) :=
  match atom with
  | .expression _ children => some (openingChildren trie children.length)
  | _ => if classify alphabet atom = .keyed then
      (registered alphabet atom).bind fun spellings =>
        if spellings.isEmpty then byLocalEquality alphabet trie atom else some (spellingChildren trie spellings)
    else byLocalEquality alphabet trie atom

def afterEqual (atom : Value) (tail : List Value) : List Value :=
  match atom with
  | .expression _ children => children ++ tail
  | _ => tail

structure Opening where
  cache : List (String × String)
  supply : Supply

def allocate (opening : Opening) (name : String) : Opening :=
  match opening.cache.lookup name with
  | some _ => opening
  | none =>
    let fresh := instanceName opening.supply.used [name] opening.supply.next name
    ⟨(name,fresh) :: opening.cache,⟨fresh :: opening.supply.used,opening.supply.next + 1⟩⟩

theorem allocate_reuses {opening : Opening} {name fresh : String} (known : opening.cache.lookup name = some fresh) :
    allocate opening name = opening := by simp [allocate,known]

theorem allocate_avoids {opening : Opening} {name : String} (unused : opening.cache.lookup name = none) :
    (allocate opening name).cache.lookup name =
      some (instanceName opening.supply.used [name] opening.supply.next name) ∧
      instanceName opening.supply.used [name] opening.supply.next name ∉ opening.supply.used := by
  refine ⟨?_,instanceName_not_mem _ _ _ _⟩
  simp [allocate,unused]

theorem allocate_keeps_earlier {opening : Opening} {prior name fresh : String}
    (known : opening.cache.lookup prior = some fresh) : (allocate opening name).cache.lookup prior = some fresh := by
  cases found : opening.cache.lookup name with
  | some _ => simp [allocate,found,known]
  | none =>
    have apart : prior ≠ name := fun same => by subst name; simp [known] at found
    have bne : (prior == name) = false := Bool.eq_false_of_not_eq_true (fun h => apart (beq_iff_eq.mp h))
    simp [allocate,found,List.lookup_cons,bne,known]

theorem opening_keeps_earlier (needed : List String) {opening : Opening} {prior fresh : String}
    (known : opening.cache.lookup prior = some fresh) :
    (needed.foldl allocate opening).cache.lookup prior = some fresh := by
  induction needed generalizing opening with
  | nil => exact known
  | cons _ _ ih => exact ih (allocate_keeps_earlier known)

def instantiate (opening : Opening) (stored : Value) : Value × Opening :=
  let reached := (atomVariables stored.erase).foldl allocate opening
  (stored.rename (fun name => (reached.cache.lookup name).getD name),reached)

def beginQuery (before : Supply) (target : Value) : Opening := ⟨[],remember before [target.erase]⟩

def reserve (opening : Opening) (exposed : List String) : Opening :=
  { opening with supply := {opening.supply with
    used := exposed.foldl Mettapedia.Machines.FirstAppearanceOrdinal.remember opening.supply.used} }

theorem mem_reserved (opening : Opening) (exposed : List String) (name : String) :
    name ∈ (reserve opening exposed).supply.used ↔ name ∈ opening.supply.used ∨ name ∈ exposed :=
  mem_scan opening.supply.used exposed name

@[simp] theorem reserve_cache (opening : Opening) (exposed : List String) :
    (reserve opening exposed).cache = opening.cache := rfl

@[simp] theorem reserve_next (opening : Opening) (exposed : List String) :
    (reserve opening exposed).supply.next = opening.supply.next := rfl

def reserveRead (opening : Opening) (request : Request) (reply : Reply) : Opening :=
  reserve opening (readSupport (request,reply))

def reserveReads {A : Type} (query : Query (Option A)) (opening : Opening) :
    Query (Option (A × Opening)) :=
  map (fun (word,reached) => word.map (·,reached)) (accumulateReads reserveRead query opening)

theorem run_reserveReads {A : Type} (read : Request → Reply) (query : Query (Option A)) (opening : Opening) :
    run read (reserveReads query opening) =
      let seen := run read query
      let reached := seen.reads.foldl (fun state event => reserveRead state event.1 event.2) opening
      ⟨seen.answer.map (·,reached),seen.reads⟩ := by
  simp only [reserveReads,run_map,run_accumulateReads]

theorem reserveReads_ready {A : Type} (query : Query (Option A)) (ready : Ready query) (opening : Opening) :
    Ready (reserveReads query opening) := by
  intro read result completed event visited
  simp only [run_reserveReads] at completed visited
  obtain ⟨answer,found,_⟩ := Option.map_eq_some_iff.mp completed
  exact ready read answer found event visited

abbrev Candidate := Nat × Frame
abbrev Scan := List Candidate × Opening

def discardLoops (word : List Frame) : List Frame := word.filter (fun frame => !looping frame)

def tagMatches (occurrence : Nat) (word : List Frame) : List Candidate :=
  (discardLoops word).map (occurrence, ·)

def mergeSuffix (front : List Frame) (suffix : List Candidate) : Query (Option (List Candidate)) :=
  traverseWord suffix fun (id,later) => traverseWord front fun earlier =>
    map (Option.map (tagMatches id)) (ask (.merge earlier later))

theorem mergeSuffix_answer (read : Request → Reply) (front : List Frame) (suffix : List Candidate) :
    (run read (mergeSuffix front suffix)).answer = collectWords suffix (fun (id,later) =>
      collectWords front (fun earlier => (read (.merge earlier later)).map (tagMatches id))) := by
  rw [mergeSuffix,run_traverse_word]
  simp only [run_traverse_word,run_map,ask,run]

theorem mergeSuffix_ready (front : List Frame) (suffix : List Candidate) : Ready (mergeSuffix front suffix) :=
  Ready.traverse suffix _ (fun (_,_) => Ready.traverse front _ (fun _ => (Ready.ask _).map _))

def tryStored (opening : Opening) (stored target : Value) (tail : Opening → Query (Option Scan)) : Query (Option Scan) :=
  let (freshened,reached) := instantiate opening stored
  continueWith (reserveReads (ask (.atoms freshened target)) reached) fun (raw,reserved) =>
    let front := discardLoops raw
    if front.isEmpty then .pure (some ([],reserved)) else
      continueWith (tail reserved) fun (later,names) =>
        reserveReads (mergeSuffix front later) names

theorem tryStored_ready (opening : Opening) (stored target : Value) (tail : Opening → Query (Option Scan))
    (ready : ∀ opening, Ready (tail opening)) : Ready (tryStored opening stored target tail) := by
  rw [tryStored]
  refine (reserveReads_ready _ (Ready.ask _) _).thenChecked ?_
  intro (raw,reserved)
  dsimp only
  split
  · exact Ready.pure _
  · exact (ready _).thenChecked (fun (later,names) =>
      reserveReads_ready _ (mergeSuffix_ready (discardLoops raw) later) names)

def scanBranches {A : Type} : List A → Opening → (A → Opening → Query (Option Scan)) → Query (Option Scan)
  | [], opening, _ => .pure (some ([],opening))
  | first :: rest, opening, visit => continueWith (visit first opening) fun (word,reached) =>
    map (Option.map (fun (tail,after) => (word ++ tail,after))) (scanBranches rest reached visit)

theorem scanBranches_ready {A : Type} (items : List A) (opening : Opening) (visit : A → Opening → Query (Option Scan))
    (ready : ∀ item opening, Ready (visit item opening)) : Ready (scanBranches items opening visit) := by
  induction items generalizing opening with
  | nil => exact Ready.pure _
  | cons first rest ih => exact (ready first opening).thenChecked (fun (word,reached) => (ih reached).map _)

def terminal : Trie → Bool
  | .leaf _ => true
  | .fork _ => false

def prepare (alphabet : Alphabet) (trie : Trie) (pending : List Value) (opening : Opening) : Query (Option Scan) :=
  match pending with
  | [] => match trie with
    | .leaf ids => .pure (some (ids.map (·,[]),opening))
    | .fork _ => .pure none
  | target :: tail =>
    if terminal trie then .pure (some ([],opening))
    else if classify alphabet target = .unifying then
      scanBranches (unpack trie) opening fun (stored,child) state =>
        tryStored state stored target (prepare alphabet child.1 tail)
    else
      match equalBranches alphabet trie target with
      | none => .pure none
      | some choices =>
        continueWith (scanBranches choices opening (fun child => prepare alphabet child.1 (afterEqual target tail)))
          fun (exactWord,reached) => map (Option.map (fun (word,after) => (exactWord ++ word,after)))
            (scanBranches (unifyingChildren trie) reached fun (stored,child) state =>
              tryStored state stored target (prepare alphabet child.1 tail))
termination_by sizeOf trie
decreasing_by all_goals exact child.2

theorem prepare_ready (alphabet : Alphabet) (trie : Trie) (pending : List Value) (opening : Opening) :
    Ready (prepare alphabet trie pending opening) := by
  cases pending with
  | nil => cases trie <;> rw [prepare.eq_def] <;> exact Ready.pure _
  | cons target tail =>
    rw [prepare.eq_def]
    by_cases stopped : terminal trie = true
    · simp only [ite_eq_left stopped]
      exact Ready.pure _
    · simp only [ite_eq_right stopped]
      by_cases flexible : classify alphabet target = .unifying
      · simp only [ite_eq_left flexible]
        apply scanBranches_ready
        intro (stored,child) state
        exact tryStored_ready state stored target _ (prepare_ready alphabet child.1 tail)
      · simp only [ite_eq_right flexible]
        cases equalBranches alphabet trie target with
        | none => exact Ready.pure _
        | some choices =>
          apply Ready.thenChecked
          · exact scanBranches_ready _ _ _ (fun child => prepare_ready alphabet child.1 (afterEqual target tail))
          · intro (exactWord,reached)
            apply Ready.map
            apply scanBranches_ready
            intro (stored,child) state
            exact tryStored_ready state stored target _ (prepare_ready alphabet child.1 tail)
termination_by sizeOf trie
decreasing_by all_goals exact child.2

def query (alphabet : Alphabet) (profile : Profile) (depth : Nat) (trie : Trie)
    (target : Value) (before : Supply) : Option (List Candidate × Supply) :=
  ((run (evaluate profile depth) (prepare alphabet trie [target] (beginQuery before target))).answer).map
    fun (word,reached) => (word,reached.supply)

theorem completed_query_reads_covered (alphabet : Alphabet) (profile : Profile) (depth : Nat) (trie : Trie)
    (target : Value) (before : Supply) {word : List Candidate × Supply}
    (completed : query alphabet profile depth trie target before = some word) :
    RawBindingReconciliation.queryCovered profile depth (prepare alphabet trie [target] (beginQuery before target)) = true := by
  obtain ⟨_,result,_⟩ := Option.map_eq_some_iff.mp completed
  exact completed_query_covered profile depth (prepare_ready alphabet trie [target] (beginQuery before target)) result

theorem completed_query_word_replays (alphabet : Alphabet) {beforeProfile afterProfile : Profile}
    (extension : Extends beforeProfile afterProfile) (depth extra : Nat) (trie : Trie)
    (target : Value) (before : Supply) {word : List Candidate × Supply}
    (completed : query alphabet beforeProfile depth trie target before = some word) :
    query alphabet afterProfile (depth + extra) trie target before = some word := by
  obtain ⟨seen,result,report⟩ := Option.map_eq_some_iff.mp completed
  have read := completed_query_replays extension depth extra (prepare_ready alphabet trie [target] (beginQuery before target)) result
  exact Option.map_eq_some_iff.mpr ⟨seen,(congrArg (·.answer) read).trans result,report⟩

#print axioms allocate_avoids
#print axioms opening_keeps_earlier
#print axioms run_reserveReads
#print axioms mergeSuffix_answer
#print axioms prepare_ready
#print axioms completed_query_reads_covered
#print axioms completed_query_word_replays

end Mettapedia.Languages.MeTTa.HE.IndexedSpaceQuery
