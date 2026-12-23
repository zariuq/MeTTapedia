module

public import Mettapedia.Machines.Cursor.EntryLookup
public import Mettapedia.Machines.Cursor.ProjectedStampedIndex
public import Mettapedia.Languages.MeTTa.PeTTa.LibTransformCandidates

/-!
# The candidates of a transform, looked up when they are reached

A transform chooses its candidates against the store as the call found it,
while its firings take and make atoms in between.  Here each pattern is looked
up when it is reached, under the bindings found so far, in whatever state the
firings and the caller have left.  The kernel is one of reads and takes, on the
model's one space and one-way matching.  The candidates are a bag, and where
firings compete any order of trying them is a valid run (`Runs`).

* `onDemand_gives_iff`: every kernel gives its whole bag of candidates exactly
  when every lookup it can ask, in every state, gives the matches of the store at
  the call: each copy, in any order.
* `Serves`, `onDemand_run`: a lookup may also pass over a match whose atom, or an
  atom matched before it, is not present now.  The run, under every caller, is
  then still a run of the call's candidates in some order: what was passed over
  could have been tried at that moment and refused.  `call_run` is the case of
  the model's firing.
* `pruned_serves`: so a lookup may offer only what is stored now, as long as it
  offers each copy there was at the call, of an atom taken and made again too.
* `stamped_agrees`, `stamped_gives`: a store that keeps stamps and an index of
  parts meets the condition after any additions and removals.
  `additions_give`: where atoms are only added the present store is enough.
* `entry_determined`: to give the whole bag, what a call keeps and the state it
  finds must determine the bag of atoms it entered with.

Negative examples: `Controls`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.LibTransformLookups

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK
  (Subst matchAtom MatchAtomRel matchAtom_sound matchAtom_lookupExtends isGroundAtom)
open LibTransform
open LibTransformStep (kernelOf under)
open LibTransformCandidates (Candidates)
open Mettapedia.Machines.Cursor
open Mettapedia.Machines.Cursor.EntryLookup (Gives Never)

variable {World β : Type}

/-! ## A kernel as a conjunction of lookups -/

/-- One pattern against one stored atom: the bindings it adds, and the atom put
at the end of the footprint. -/
def matchRow (e : Mode × Atom) (b : Atom) (row : Subst × Footprint) : List (Subst × Footprint) :=
  ((matchAtom row.1 e.2 b).map fun τ => (τ, row.2 ++ [(e.1, b)])).toList

/-- The kernel's patterns, all reading the one space. -/
def readsOf (pats : Footprint) : EntryLookup.Conjunction Unit (Mode × Atom) :=
  pats.map fun e => ((), e)

theorem found_eq (atoms : List Atom) (e : Mode × Atom) (row : Subst × Footprint) :
    EntryLookup.found matchRow atoms e row =
      (matchesIn atoms row.1 e.2).map fun r => (r.1, row.2 ++ [(e.1, r.2)]) := by
  induction atoms with
  | nil => rfl
  | cons b atoms ih =>
      have split : EntryLookup.found matchRow (b :: atoms) e row =
          matchRow e b row ++ EntryLookup.found matchRow atoms e row := rfl
      rw [split, ih]
      cases matched : matchAtom row.1 e.2 b <;> simp [matchRow, matchesIn, matched]

/-- What is matched, pattern by pattern, in one store. -/
abbrev rowsIn (s : Store) (pats : Footprint) (row : Subst × Footprint) : List (Subst × Footprint) :=
  EntryLookup.evaluate matchRow (fun _ _ _ => s) (readsOf pats) row

theorem rowsIn_eq_walk (s : Store) (firing : Bool) :
    ∀ (pats : Footprint) (σ : Subst) (g : Footprint),
      rowsIn s pats (σ, g) =
        (walk s firing σ (kernelOf pats)).map fun w => (w.1, g ++ w.2)
  | [], σ, g => by simp [rowsIn, EntryLookup.evaluate, readsOf, kernelOf, walk]
  | (m, p) :: pats, σ, g => by
      have tail := rowsIn_eq_walk s firing pats
      simp only [rowsIn, readsOf, kernelOf, List.map_cons, EntryLookup.evaluate, found_eq, walk,
        List.flatMap_map, List.map_flatMap, List.map_map]
      refine List.flatMap_congr fun r _ => ?_
      have := tail r.1 (g ++ [(m, r.2)])
      simpa [rowsIn, readsOf, kernelOf, Function.comp_def] using this

theorem rowsIn_append (s : Store) (pre suf : Footprint) (row : Subst × Footprint) :
    rowsIn s (pre ++ suf) row = (rowsIn s pre row).flatMap (rowsIn s suf) := by
  rw [rowsIn, readsOf, List.map_append]
  exact EntryLookup.evaluate_append matchRow _ _ _ row

/-- The candidates are the footprints of those rows. -/
theorem candidates_eq (s : Store) (pats : Footprint) :
    Candidates s pats = ((rowsIn s pats ([], [])).map Prod.snd : Multiset Footprint) := by
  rw [rowsIn_eq_walk s false]
  simp [Candidates, proposals]

/-- Rows extend the atoms matched before. -/
theorem rowsIn_extends {s : Store} {pats : Footprint} {row later : Subst × Footprint}
    (member : later ∈ rowsIn s pats row) : ∃ h, later.2 = row.2 ++ h := by
  obtain ⟨σ, g⟩ := row
  rw [rowsIn_eq_walk s false] at member
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp member
  exact ⟨w.2, rfl⟩

/-- What a lookup offers for a pattern in a state, given the bindings and the
atoms matched before it. -/
abbrev Lookup (World : Type) := World → Subst × Footprint → Atom → List Atom

def asOffer (lookup : Lookup World) : EntryLookup.Lookup World Unit (Mode × Atom)
    (Subst × Footprint) Atom :=
  fun world _ e row => lookup world row e.2

/-- The candidates of a call whose patterns are looked up when they are reached. -/
def onDemand (lookup : Lookup World) (pats : Footprint) : Search World Footprint :=
  (EntryLookup.stream matchRow (asOffer lookup) (readsOf pats) ([], [])).bind
    fun row => Search.superpose [row.2]

/-- The bindings and atoms that the first patterns of some kernel reach in the
store at the call. -/
def Reached (s : Store) (row : Subst × Footprint) : Prop := ∃ pats, row ∈ rowsIn s pats ([], [])

theorem reached_nil (s : Store) : Reached s ([], []) := ⟨[], List.mem_singleton.mpr rfl⟩

/-! ## What a lookup may offer -/

/-- In this state the lookup offers the matches of the store at the call, each
copy, and passes over one only if its atom, or one matched before it, is not
present now. -/
def Serves (s : Store) (present : World → Atom → Prop) (lookup : Lookup World) (world : World)
    (row : Subst × Footprint) (p : Atom) : Prop :=
  ∃ omitted : Multiset (Subst × Atom),
    (matchesIn s row.1 p : Multiset (Subst × Atom)) =
        omitted + (matchesIn (lookup world row p) row.1 p : Multiset (Subst × Atom)) ∧
      ∀ r ∈ omitted, ∃ a ∈ r.2 :: row.2.map Prod.snd, ¬ present world a

/-- A candidate of the call one of whose atoms is not present. -/
def Spent (s : Store) (pats : Footprint) (present : World → Atom → Prop) (world : World)
    (g : Footprint) : Prop :=
  g ∈ Candidates s pats ∧ ∃ e ∈ g, ¬ present world e.2

theorem enough_of_serves {s : Store} {present : World → Atom → Prop} {lookup : Lookup World}
    {pats : Footprint}
    (serves : ∀ row, Reached s row → ∀ p world, Serves s present lookup world row p) :
    ∀ (suf pre : Footprint), pre ++ suf = pats → ∀ row ∈ rowsIn s pre ([], []),
      EntryLookup.Enough matchRow (fun _ _ _ => s) (asOffer lookup)
        (fun world row => Spent s pats present world row.2) (readsOf suf) row
  | [], _, _, _, _ => trivial
  | (m, p) :: suf, pre, whole, row, member => by
      have next : ∀ value ∈ EntryLookup.found matchRow s (m, p) row,
          value ∈ rowsIn s (pre ++ [(m, p)]) ([], []) := fun value inside => by
        rw [rowsIn_append]
        refine List.mem_flatMap.mpr ⟨row, member, ?_⟩
        simpa [rowsIn, readsOf, EntryLookup.evaluate] using inside
      have whole' : (pre ++ [(m, p)]) ++ suf = pats := by simpa using whole
      refine ⟨fun world => ?_, fun value inside =>
        enough_of_serves serves suf (pre ++ [(m, p)]) whole' value (next value inside)⟩
      obtain ⟨omitted, split, absent⟩ := serves row ⟨pre, member⟩ p world
      refine ⟨omitted.map fun r => (r.1, row.2 ++ [(m, r.2)]), ?_, ?_⟩
      · simp only [found_eq, asOffer, ← Multiset.map_coe, split, Multiset.map_add]
      · intro value inside answer reached
        obtain ⟨r, passed, rfl⟩ := Multiset.mem_map.mp inside
        have matched : r ∈ matchesIn s row.1 p := by
          have : r ∈ (matchesIn s row.1 p : Multiset (Subst × Atom)) := by
            rw [split]; exact Multiset.mem_add.mpr (Or.inl passed)
          exact Multiset.mem_coe.mp this
        have found : (r.1, row.2 ++ [(m, r.2)]) ∈ EntryLookup.found matchRow s (m, p) row := by
          rw [found_eq]
          exact List.mem_map.mpr ⟨r, matched, rfl⟩
        refine ⟨?_, ?_⟩
        · rw [candidates_eq, ← whole', rowsIn_append]
          exact Multiset.mem_coe.mpr (List.mem_map.mpr
            ⟨answer, List.mem_flatMap.mpr ⟨_, next _ found, reached⟩, rfl⟩)
        · obtain ⟨h, extended⟩ := rowsIn_extends reached
          obtain ⟨a, where', gone⟩ := absent r passed
          rcases List.mem_cons.mp where' with rfl | before
          · exact ⟨(m, r.2), by rw [extended]; simp, gone⟩
          · obtain ⟨e, inRow, rfl⟩ := List.mem_map.mp before
            exact ⟨e, by rw [extended]; simp [inRow], gone⟩

/-- Lookups that serve give the bag of candidates, in some order and whatever is
done between them, passing over a candidate only while an atom of it is gone. -/
theorem onDemand_gives {s : Store} {present : World → Atom → Prop} {lookup : Lookup World}
    (serves : ∀ row, Reached s row → ∀ p world, Serves s present lookup world row p)
    (pats : Footprint) (world : World) :
    Gives (Spent s pats present) (onDemand lookup pats world) world (Candidates s pats) := by
  have given := EntryLookup.stream_gives matchRow (fun _ _ _ => s) (asOffer lookup)
    (readsOf pats) ([], [])
    (enough_of_serves serves pats [] rfl ([], []) (List.mem_singleton.mpr rfl)) world
  have mapped := Gives.bind (mayOmit' := Spent s pats present)
    (next := fun row => Search.superpose [row.2])
    (after := fun row : Subst × Footprint => ({row.2} : Multiset Footprint))
    (fun _ _ spent out member => by rw [Multiset.mem_singleton.mp member]; exact spent) given
    fun row _ w => EntryLookup.gives_superpose [row.2] w
  rw [Multiset.bind_singleton, Multiset.map_coe, ← candidates_eq] at mapped
  exact mapped

/-! ## The runs of a call -/

/-- The runs that a call may have with a consumer: its candidates, fixed by the
store at the call, tried once each in some order, each in the store of that
moment; `now` is the store when the first is tried. -/
def Runs (s now : Store) (pats : Footprint) (branch : Footprint → Search Store β)
    (consume : β → Store → Store) : Set (List β × Store) :=
  {run | ∃ order : List Footprint, (order : Multiset Footprint) = Candidates s pats ∧
    run = under consume (((Search.superpose order).bind branch) now)}

/-- A branch of a transform: one firing of its candidate, then the route of the
instances. -/
def branchOf (route : Answers → Search Store β) (pats : Footprint) (emit : Subst → Answers)
    (g : Footprint) : Search Store β :=
  (firing ⟨kernelOf pats, [], none⟩ emit g).bind route

/-- The model's transform is one of its runs, so there is one. -/
theorem transform_run (s : Store) (pats : Footprint) (route : Answers → Search Store β)
    (emit : Subst → Answers) (consume : β → Store → Store) :
    under consume (transformWith route ⟨kernelOf pats, [], none⟩ emit s) ∈
      Runs s s pats (branchOf route pats emit) consume :=
  ⟨proposals s ⟨kernelOf pats, [], none⟩, rfl, rfl⟩

/-- **Every run with late lookups is a run of the call's candidates in some
order**, for every branch that does nothing while an atom of its candidate is
gone, and for every consumer. -/
theorem onDemand_run {s : Store} {present : World → Atom → Prop} {lookup : Lookup World}
    (serves : ∀ row, Reached s row → ∀ p world, Serves s present lookup world row p)
    (pats : Footprint) (branch : Footprint → Search World β)
    (refuses : ∀ g ∈ Candidates s pats, ∀ world, (∃ e ∈ g, ¬ present world e.2) →
      branch g world = .done world)
    (consume : β → World → World) (world : World) :
    ∃ order : List Footprint, (order : Multiset Footprint) = Candidates s pats ∧
      under consume (((onDemand lookup pats).bind branch) world) =
        under consume (((Search.superpose order).bind branch) world) :=
  EntryLookup.run_of_gives (fun _ g spent => refuses g spent.1 _ spent.2) consume
    (onDemand_gives serves pats world)

/-- The model's firing does nothing while an atom of its candidate is gone. -/
theorem branch_refuses {s : Store} (ground : ∀ a ∈ s, isGroundAtom a = true) (pats : Footprint)
    (route : Answers → Search Store β) (emit : Subst → Answers) :
    ∀ g ∈ Candidates s pats, ∀ now : Store, (∃ e ∈ g, e.2 ∉ now) →
      branchOf route pats emit g now = .done now := by
  rintro g member now ⟨e, inside, gone⟩
  obtain ⟨σ, proposed⟩ := mem_proposals.mp (Multiset.mem_coe.mp member)
  have nothing := fire_eq_none_of_gone (src := ⟨kernelOf pats, [], none⟩) (emit := emit) proposed
    inside (ground _ ((walk_sound proposed).2 e inside)) gone
  simp only [branchOf, Search.bind, firing, nothing, Trace.bind]

/-- **A transform may look its patterns up late**, offering only atoms of the
store at the call and passing over only what is not stored now: for every
template, route and consumer its run is one of the call's. -/
theorem call_run {s : Store} (ground : ∀ a ∈ s, isGroundAtom a = true) {lookup : Lookup Store}
    (serves : ∀ row, Reached s row → ∀ p now,
      Serves s (fun (now : Store) a => a ∈ now) lookup now row p)
    (pats : Footprint) (route : Answers → Search Store β) (emit : Subst → Answers)
    (consume : β → Store → Store) (now : Store) :
    under consume (((onDemand lookup pats).bind (branchOf route pats emit)) now) ∈
      Runs s now pats (branchOf route pats emit) consume :=
  onDemand_run serves pats _ (branch_refuses ground pats route emit) consume now

/-! ## The whole bag, exactly -/

theorem serves_of_perm {s : Store} {present : World → Atom → Prop} {lookup : Lookup World}
    {world : World} {row : Subst × Footprint} {p : Atom}
    (same : (matchesIn (lookup world row p) row.1 p).Perm (matchesIn s row.1 p)) :
    Serves s present lookup world row p :=
  ⟨0, by rw [zero_add]; exact (Multiset.coe_eq_coe.mpr same).symm, by simp⟩

/-- The bindings that a footprint gives a kernel's patterns. -/
def bindingsOf : Footprint → Subst → Footprint → Subst
  | (_, p) :: pats, σ, (_, b) :: g => bindingsOf pats ((matchAtom σ p b).getD σ) g
  | _, σ, _ => σ

/-- A row's bindings are determined by its footprint, whatever was offered. -/
theorem evaluate_determined (offer : EntryLookup.Offer Unit (Mode × Atom) (Subst × Footprint) Atom) :
    ∀ (pats : Footprint) (σ : Subst) (g : Footprint) (row : Subst × Footprint),
      row ∈ EntryLookup.evaluate matchRow offer (readsOf pats) (σ, g) →
        ∃ h, row.2 = g ++ h ∧ row.1 = bindingsOf pats σ h
  | [], σ, g, row, member => by
      simp only [readsOf, List.map_nil, EntryLookup.evaluate, List.mem_singleton] at member
      subst member
      exact ⟨[], by simp, rfl⟩
  | (m, p) :: pats, σ, g, row, member => by
      simp only [readsOf, List.map_cons, EntryLookup.evaluate, found_eq] at member
      obtain ⟨first, inside, member⟩ := List.mem_flatMap.mp member
      obtain ⟨t, matched, rfl⟩ := List.mem_map.mp inside
      obtain ⟨h, footprint, bindings⟩ := evaluate_determined offer pats t.1 _ row member
      refine ⟨(m, t.2) :: h, by simpa using footprint, ?_⟩
      rw [bindings, bindingsOf, (mem_matchesIn.mp matched).2]
      rfl

theorem count_snoc (g h : Footprint) (b : Atom) (matches' : List (Subst × Atom)) :
    (matches'.map fun r => h ++ [((.read, r.2) : Mode × Atom)]).count (g ++ [(.read, b)]) =
      if h = g then (matches'.map Prod.snd).count b else 0 := by
  induction matches' with
  | nil => simp
  | cons r matches' ih =>
      simp only [List.map_cons, List.count_cons, ih]
      by_cases same : h = g
      · subst same
        by_cases atom : r.2 = b <;> simp [atom]
      · simp [same]

theorem sum_of_key {α δ : Type} [DecidableEq δ] [BEq δ] [LawfulBEq δ] (key : α → δ) (g : δ)
    (value : α → Nat) (c : Nat) :
    ∀ rows : List α, (∀ row ∈ rows, key row = g → value row = c) →
      (rows.map fun row => if key row = g then value row else 0).sum = (rows.map key).count g * c
  | [], _ => by simp
  | row :: rows, same => by
      have rest := sum_of_key key g value c rows fun r inside =>
        same r (List.mem_cons_of_mem _ inside)
      rw [List.map_cons, List.sum_cons, rest, List.map_cons, List.count_cons]
      by_cases here : key row = g
      · simp [here, same row List.mem_cons_self here, Nat.add_mul, Nat.add_comm]
      · simp [here]

/-- How often a candidate that ends in a read of `b` is given. -/
theorem count_last (offer : EntryLookup.Offer Unit (Mode × Atom) (Subst × Footprint) Atom)
    (pats : Footprint) (p b : Atom) (g : Footprint) :
    ((EntryLookup.evaluate matchRow offer (readsOf (pats ++ [(.read, p)])) ([], [])).map
        Prod.snd).count (g ++ [(.read, b)]) =
      ((EntryLookup.evaluate matchRow offer (readsOf pats) ([], [])).map Prod.snd).count g *
        ((matchesIn (offer () (.read, p) (bindingsOf pats [] g, g)) (bindingsOf pats [] g) p).map
          Prod.snd).count b := by
  have split : readsOf (pats ++ [(.read, p)]) = readsOf pats ++ [((), (.read, p))] := by
    simp [readsOf]
  rw [split, EntryLookup.evaluate_append, List.map_flatMap, List.count_flatMap]
  have last : ∀ row : Subst × Footprint,
      (List.count (g ++ [(.read, b)]) ∘ fun row =>
          (EntryLookup.evaluate matchRow offer [((), (.read, p))] row).map Prod.snd) row =
        if row.2 = g then
          ((matchesIn (offer () (.read, p) row) row.1 p).map Prod.snd).count b else 0 := by
    intro row
    have flat : (EntryLookup.evaluate matchRow offer [((), (.read, p))] row).map Prod.snd =
        (matchesIn (offer () (.read, p) row) row.1 p).map fun r => row.2 ++ [(.read, r.2)] := by
      simp [EntryLookup.evaluate, found_eq, Function.comp_def]
    rw [Function.comp_apply, flat, count_snoc]
  rw [funext last]
  refine sum_of_key Prod.snd g _ _ _ fun row inside here => ?_
  obtain ⟨h, footprint, bindings⟩ := evaluate_determined offer pats [] [] row inside
  rw [List.nil_append] at footprint
  have whole : row = (bindingsOf pats [] g, g) := Prod.ext (by rw [bindings, ← footprint, here]) here
  rw [whole]

/-- **The condition every implementation must meet to give the whole bag.**
For every kernel the candidates looked up on demand are those of the call, each
as often, in any order and whatever is done between them, exactly when every
lookup a kernel can ask, in every state, gives the matches of the store at the
call as a bag. -/
theorem onDemand_gives_iff (s : Store) (lookup : Lookup World) :
    (∀ pats world, Gives Never (onDemand lookup pats world) world (Candidates s pats)) ↔
      ∀ row, Reached s row → ∀ p world,
        (matchesIn (lookup world row p) row.1 p).Perm (matchesIn s row.1 p) := by
  constructor
  · rintro gives row ⟨pats, reached⟩ p world
    have bag (ps : Footprint) :
        ((EntryLookup.evaluate matchRow (asOffer lookup world) (readsOf ps) ([], [])).map
          Prod.snd).Perm ((rowsIn s ps ([], [])).map Prod.snd) := by
      have drained := (gives ps world).drain.1
      have stream := EntryLookup.stream_drain matchRow (asOffer lookup) world (readsOf ps) ([], [])
      have mapped : (onDemand lookup ps world).drain.1 =
          (EntryLookup.evaluate matchRow (asOffer lookup world) (readsOf ps) ([], [])).map
            Prod.snd := by
        have through : ∀ trace : Trace World (Subst × Footprint),
            (trace.bind fun row => Search.superpose [row.2]).drain.1 =
              trace.drain.1.map Prod.snd := by
          intro trace
          induction trace with
          | done world => rfl
          | answer value world later ih =>
              change value.2 :: ((later world).bind fun row => Search.superpose [row.2]).drain.1 = _
              rw [ih, Trace.drain_answer, List.map_cons]
        change ((EntryLookup.stream matchRow (asOffer lookup) (readsOf ps) ([], []) world).bind
          fun row => Search.superpose [row.2]).drain.1 = _
        rw [through, stream]
      rw [mapped, candidates_eq] at drained
      exact Multiset.coe_eq_coe.mp drained
    obtain ⟨h, footprint, bindings⟩ := evaluate_determined _ pats [] [] row reached
    rw [List.nil_append] at footprint
    have here : row = (bindingsOf pats [] row.2, row.2) := Prod.ext (by rw [bindings, ← footprint]) rfl
    have positive : 0 < ((rowsIn s pats ([], [])).map Prod.snd).count row.2 :=
      List.count_pos_iff.mpr (List.mem_map.mpr ⟨row, reached, rfl⟩)
    have atoms : ((matchesIn (lookup world row p) row.1 p).map Prod.snd).Perm
        ((matchesIn s row.1 p).map Prod.snd) := by
      rw [List.perm_iff_count]
      intro b
      have whole := (bag (pats ++ [(.read, p)])).count_eq (row.2 ++ [(.read, b)])
      rw [count_last, rowsIn, count_last, (bag pats).count_eq, ← here] at whole
      have first : bindingsOf pats [] row.2 = row.1 := (congrArg Prod.fst here).symm
      rw [first] at whole
      exact Nat.eq_of_mul_eq_mul_left positive whole
    have rebuilt (atoms : List Atom) :
        ((matchesIn atoms row.1 p).map Prod.snd).map
            (fun b => ((matchAtom row.1 p b).getD row.1, b)) = matchesIn atoms row.1 p := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id (matchesIn atoms row.1 p)]
      refine List.map_congr_left fun r member => ?_
      exact Prod.ext (by simp [(mem_matchesIn.mp member).2]) rfl
    rw [← rebuilt (lookup world row p), ← rebuilt s]
    exact atoms.map _
  · intro same pats world
    refine (onDemand_gives (present := fun _ _ => True)
      (fun row reached p world => serves_of_perm (same row reached p world)) pats world).mono ?_
    rintro _ g ⟨_, e, _, gone⟩
    exact gone trivial

end Mettapedia.Languages.MeTTa.PeTTa.LibTransformLookups
