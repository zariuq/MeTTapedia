module

public import Mettapedia.Languages.MeTTa.HE.IndexedSpaceQuery

/-!
# Name protection along an ordered index query

Opening a stored atom retains existing coordinates. A completed comparison
protects the names in the request and its entire reply before the scan
continues. The protection composes over the actual reads, even when a reply
contains no surviving frame.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.IndexedSpaceQuery

open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.TypeReadSupply (Supply remember remember_old remember_new)
open Mettapedia.Machines.ReadOnlyQuery
open RawBindingReconciliation (Profile Request Reply Query ask continueWith evaluate readSupport frameSupport
  wordSupport replySupport traverseWord collectWords collected_word_occurs run_traverse_word)
open Spec.Eval.Entry (Value)
open IndexedQueryTrie (Trie Below unpack unifyingChildren)

def candidateSupport (word : List Candidate) : List String :=
  word.flatMap (fun (_,frame) => frameSupport frame)

protected theorem reads_of_completed_traversal {A B : Type} (read : Request → Reply)
    {items : List A} (visit : A → Query (Option (List B))) {word : List B}
    (completed : (run read (traverseWord items visit)).answer = some word)
    {item : A} (present : item ∈ items) :
    (run read (visit item)).reads ⊆ (run read (traverseWord items visit)).reads := by
  induction items generalizing word with
  | nil => cases present
  | cons first rest ih =>
    rw [traverseWord, continueWith, run_bind] at completed ⊢
    cases ran : (run read (visit first)).answer with
    | none => simp [run, ran] at completed
    | some early =>
      simp only [ran, run_map] at completed ⊢
      obtain ⟨_, continued, _⟩ := Option.map_eq_some_iff.mp completed
      rcases List.mem_cons.mp present with rfl | later
      · exact fun _ member => List.mem_append_left _ member
      · exact fun _ member => List.mem_append_right _ (ih continued later member)
open Mettapedia.Languages.MeTTa.HE.IndexedSpaceQuery (reads_of_completed_traversal)

/-- The merge does not invent an output coordinate. Every retained
frame is taken from one of its actual comparison replies. -/
theorem mergeSuffix_support (read : Request → Reply) (front : List RawBindingScopeExit.Frame)
    (suffix : List Candidate) {word : List Candidate}
    (completed : (run read (mergeSuffix front suffix)).answer = some word) :
    candidateSupport word ⊆ (run read (mergeSuffix front suffix)).reads.flatMap readSupport := by
  intro name inside
  obtain ⟨⟨id,frame⟩, retained, named⟩ := List.mem_flatMap.mp inside
  have answers := completed
  rw [mergeSuffix_answer] at answers
  obtain ⟨⟨position,later⟩, inSuffix, merged, mergeDone, inMerged⟩ := collected_word_occurs answers retained
  obtain ⟨earlier, inFront, tagged, tagDone, inTagged⟩ := collected_word_occurs mergeDone inMerged
  obtain ⟨raw, replied, tagWord⟩ := Option.map_eq_some_iff.mp tagDone
  rw [← tagWord] at inTagged
  obtain ⟨kept, member, pair⟩ := List.mem_map.mp inTagged
  have inRaw : frame ∈ raw := by
    rw [← (Prod.mk.inj pair).2]
    exact (List.mem_filter.mp member).1
  let take := fun earlier => map (Option.map (tagMatches position)) (ask (.merge earlier later))
  have groupRan : (run read (traverseWord front take)).answer = some merged := by
    rw [run_traverse_word]
    simpa only [take, run_map, ask, run] using mergeDone
  have eventInRead : (Request.merge earlier later,some raw) ∈ (run read (take earlier)).reads := by
    simp only [take, run_map, ask, run, replied, List.mem_singleton]
  have eventInGroup := reads_of_completed_traversal read take groupRan inFront eventInRead
  let each : Candidate → Query (Option (List Candidate)) := fun (position,later) =>
    traverseWord front fun earlier =>
      map (Option.map (tagMatches position)) (ask (.merge earlier later))
  have full : (run read (traverseWord suffix each)).answer = some word := completed
  have eventInMerge := reads_of_completed_traversal read each full inSuffix eventInGroup
  refine List.mem_flatMap.mpr ⟨_,eventInMerge, List.mem_append_right _ ?_⟩
  exact List.mem_flatMap.mpr ⟨frame,inRaw,named⟩

def CacheProtected (opening : Opening) : Prop :=
  opening.cache.map Prod.snd ⊆ opening.supply.used

structure Protects (start : Opening) (reads : Reads Request Reply) (reached : Opening) : Prop where
  prior : start.supply.used ⊆ reached.supply.used
  observed : ∀ event ∈ reads, readSupport event ⊆ reached.supply.used
  cache : CacheProtected start → CacheProtected reached

namespace Protects

theorem withoutReads {start reached : Opening}
    (prior : start.supply.used ⊆ reached.supply.used)
    (cache : CacheProtected start → CacheProtected reached) :
    Protects start [] reached :=
  ⟨prior, by simp, cache⟩

theorem append {start middle reached : Opening} {first later : Reads Request Reply}
    (earlier : Protects start first middle) (suffix : Protects middle later reached) :
    Protects start (first ++ later) reached := by
  refine ⟨fun _ member => suffix.prior (earlier.prior member), ?_, suffix.cache ∘ earlier.cache⟩
  intro event seen name listed
  rcases List.mem_append.mp seen with early | late
  · exact suffix.prior (earlier.observed event early listed)
  · exact suffix.observed event late listed

end Protects

theorem reserve_eq_self_of_protected (opening : Opening) (exposed : List String)
    (protectedNames : exposed ⊆ opening.supply.used) : reserve opening exposed = opening := by
  have unchanged (known names : List String) (contained : names ⊆ known) :
      names.foldl Mettapedia.Machines.FirstAppearanceOrdinal.remember known = known := by
    induction names with
    | nil => rfl
    | cons name rest ih =>
      have old : name ∈ known := contained List.mem_cons_self
      rw [List.foldl_cons, Mettapedia.Machines.FirstAppearanceOrdinal.remember, ite_eq_left old]
      exact ih (fun _ member => contained (List.mem_cons_of_mem _ member))
  simp only [reserve, unchanged _ _ protectedNames]

theorem reserveRead_protects (start : Opening) (event : Request × Reply) :
    Protects start [event] (reserveRead start event.1 event.2) := by
  refine ⟨fun name old => (mem_reserved start _ name).mpr (.inl old), ?_, ?_⟩
  · intro seen inside name listed
    obtain rfl := List.mem_singleton.mp inside
    exact (mem_reserved start _ name).mpr (.inr listed)
  · intro old name member
    simp only [reserveRead, reserve_cache] at member
    exact (mem_reserved start _ name).mpr (.inl (old member))

theorem fold_reads_protects (start : Opening) (reads : Reads Request Reply) :
    Protects start reads (reads.foldl (fun state event => reserveRead state event.1 event.2) start) := by
  induction reads generalizing start with
  | nil => exact Protects.withoutReads (fun _ member => member) id
  | cons event rest ih =>
    exact (reserveRead_protects start event).append (ih _)

theorem allocate_protects (opening : Opening) (name : String) :
    Protects opening [] (allocate opening name) := by
  cases found : opening.cache.lookup name with
  | some fresh =>
    rw [allocate_reuses found]
    exact Protects.withoutReads (fun _ member => member) id
  | none =>
    simp only [allocate, found]
    refine Protects.withoutReads (fun _ member => List.mem_cons_of_mem _ member) ?_
    intro old listed member
    simp only [List.map_cons, List.mem_cons] at member ⊢
    exact member.imp id (fun inside => old inside)

theorem opening_protects (opening : Opening) (needed : List String) :
    Protects opening [] (needed.foldl allocate opening) := by
  induction needed generalizing opening with
  | nil => exact Protects.withoutReads (fun _ member => member) id
  | cons name rest ih => exact (allocate_protects opening name).append (ih _)

def Tracks {A : Type} (start : Opening) (query : Query (Option (A × Opening))) : Prop :=
  ∀ (read : Request → Reply) word reached, (run read query).answer = some (word,reached) →
    Protects start (run read query).reads reached

namespace Tracks

theorem pure {A : Type} (start : Opening) (word : Option A) :
    Tracks start (Program.pure (word.map (·,start))) := by
  intro read out reached completed
  obtain ⟨_, _, same⟩ := Option.map_eq_some_iff.mp completed
  cases same
  exact Protects.withoutReads (fun _ member => member) id

theorem before {A : Type} {start middle : Opening} {query : Query (Option (A × Opening))}
    (prepared : Protects start [] middle) (tracked : Tracks middle query) :
    Tracks start query :=
  fun read word reached completed => prepared.append (tracked read word reached completed)

theorem mapWord {A B : Type} {start : Opening} {query : Query (Option (A × Opening))}
    (tracked : Tracks start query) (f : A → B) :
    Tracks start (map (Option.map (fun (word,reached) => (f word,reached))) query) := by
  intro read word reached completed
  simp only [run_map] at completed ⊢
  obtain ⟨⟨previous, opening⟩, seen, same⟩ := Option.map_eq_some_iff.mp completed
  cases same
  exact tracked read previous opening seen

theorem thenChecked {A B : Type} {start : Opening} {query : Query (Option (A × Opening))}
    {next : (A × Opening) → Query (Option (B × Opening))}
    (tracked : Tracks start query) (rest : ∀ result, Tracks result.2 (next result)) :
    Tracks start (continueWith query next) := by
  intro read result reached complete
  cases seen : (run read query).answer with
  | none => simp [continueWith, run_bind, run, seen] at complete
  | some pair =>
    obtain ⟨word, opening⟩ := pair
    simp only [continueWith, run_bind, seen] at complete ⊢
    exact (tracked read word opening seen).append (rest (word,opening) read result reached complete)

end Tracks

theorem reserveReads_tracks {A : Type} (query : Query (Option A)) (opening : Opening) :
    Tracks opening (reserveReads query opening) := by
  intro read word reached completed
  simp only [run_reserveReads] at completed ⊢
  obtain ⟨_, _, same⟩ := Option.map_eq_some_iff.mp completed
  cases same
  exact fold_reads_protects _ _

theorem run_reservedAsk (read : Request → Reply) (request : Request) (opening : Opening) :
    run read (reserveReads (ask request) opening) =
      ⟨(read request).map (·, reserveRead opening request (read request)), [(request,read request)]⟩ := by
  rw [run_reserveReads]
  rfl

/-- The suffix actually runs with the names of the entire standalone
reply protected, not merely with the names of the surviving frames. -/
theorem tryStored_reads_suffix_with_protection (read : Request → Reply) (opening : Opening)
    (stored target : Value) (tail : Opening → Query (Option Scan))
    {raw : List RawBindingScopeExit.Frame}
    (reply : read (.atoms (instantiate opening stored).1 target) = some raw)
    (survives : (discardLoops raw).isEmpty = false) :
    let opened := instantiate opening stored
    let request := Request.atoms opened.1 target
    let reserved := reserveRead opened.2 request (some raw)
    let later := run read (continueWith (tail reserved) fun (suffix,names) =>
      reserveReads (mergeSuffix (discardLoops raw) suffix) names)
    run read (tryStored opening stored target tail) =
      ⟨later.answer,(request,some raw) :: later.reads⟩ := by
  simp only [tryStored, continueWith, run_bind, run_reservedAsk, reply, Option.map_some,
    survives, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]

theorem tryStored_tracks (opening : Opening) (stored target : Value) (tail : Opening → Query (Option Scan))
    (tracked : ∀ opening, Tracks opening (tail opening)) : Tracks opening (tryStored opening stored target tail) := by
  rw [tryStored]
  dsimp only [instantiate]
  apply Tracks.before (opening_protects opening (atomVariables stored.erase))
  refine (reserveReads_tracks (ask _) _).thenChecked ?_
  intro (raw,reserved)
  dsimp only
  split
  · exact Tracks.pure _ (some [])
  · exact (tracked reserved).thenChecked (fun (later,names) =>
      reserveReads_tracks (mergeSuffix (discardLoops raw) later) names)

theorem scanBranches_tracks {A : Type} (items : List A) (opening : Opening)
    (visit : A → Opening → Query (Option Scan)) (tracked : ∀ item opening, Tracks opening (visit item opening)) :
    Tracks opening (scanBranches items opening visit) := by
  induction items generalizing opening with
  | nil => exact Tracks.pure _ (some [])
  | cons first rest ih =>
    exact (tracked first opening).thenChecked (fun (word,reached) => (ih reached).mapWord (word ++ ·))

theorem prepare_tracks (alphabet : Alphabet) (trie : Trie) (pending : List Value) (opening : Opening) :
    Tracks opening (prepare alphabet trie pending opening) := by
  cases pending with
  | nil =>
    cases trie with
    | leaf ids => rw [prepare.eq_def]; exact Tracks.pure _ (some (ids.map (·,[])))
    | fork _ => rw [prepare.eq_def]; exact Tracks.pure _ (none : Option (List Candidate))
  | cons target tail =>
    rw [prepare.eq_def]
    by_cases stopped : terminal trie = true
    · simp only [ite_eq_left stopped]
      exact Tracks.pure _ (some [])
    · simp only [ite_eq_right stopped]
      by_cases flexible : classify alphabet target = .unifying
      · simp only [ite_eq_left flexible]
        apply scanBranches_tracks
        intro (stored,child) state
        exact tryStored_tracks state stored target _ (prepare_tracks alphabet child.1 tail)
      · simp only [ite_eq_right flexible]
        cases equalBranches alphabet trie target with
        | none => exact Tracks.pure _ (none : Option (List Candidate))
        | some choices =>
          dsimp only
          apply Tracks.thenChecked
          · exact scanBranches_tracks _ _ _ (fun child => prepare_tracks alphabet child.1 (afterEqual target tail))
          · intro (word,reached)
            apply Tracks.mapWord
            apply scanBranches_tracks
            intro (stored,child) state
            exact tryStored_tracks state stored target _ (prepare_tracks alphabet child.1 tail)
termination_by sizeOf trie
decreasing_by all_goals exact child.2

/-- A completed query protects the caller's names, the target's names and
every request and reply along its actual read path. -/
theorem completed_query_protects_names (alphabet : Alphabet) (profile : Profile) (depth : Nat)
    (trie : Trie) (target : Value) (before : Supply) {word : List Candidate} {reached : Supply}
    (completed : query alphabet profile depth trie target before = some (word,reached)) :
    before.used ⊆ reached.used ∧ atomVariables target.erase ⊆ reached.used ∧
    ∀ event ∈ (run (evaluate profile depth) (prepare alphabet trie [target] (beginQuery before target))).reads,
      readSupport event ⊆ reached.used := by
  obtain ⟨⟨previous, after⟩, found, same⟩ := Option.map_eq_some_iff.mp completed
  have tracked := prepare_tracks alphabet trie [target] (beginQuery before target) _ previous after found
  have supply : after.supply = reached := congrArg Prod.snd same
  rw [← supply]
  refine ⟨fun _ member => tracked.prior (remember_old before [target.erase] member), ?_, tracked.observed⟩
  intro name listed
  apply tracked.prior
  apply remember_new before [target.erase]
  simpa only [atomListVariables, List.append_nil] using listed

#print axioms reserveRead_protects
#print axioms reserve_eq_self_of_protected
#print axioms mergeSuffix_support
#print axioms tryStored_reads_suffix_with_protection
#print axioms scanBranches_tracks
#print axioms prepare_tracks
#print axioms completed_query_protects_names

end Mettapedia.Languages.MeTTa.HE.IndexedSpaceQuery
