module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEEquationVisitCoverage
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEEquationEmission
public import Mettapedia.Languages.MeTTa.HE.IndexedEquationFrontier

/-! # Index visits at the original HE emission port
Use the original declaration rank for opening even when it is visited out
of order. Only passive structural HE heads are covered here. A completed
bag is not a statement about declaration order, body effects, or another
matcher budget. An authenticated native event stream remains a host premise. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEIndexedEmissionVisit
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.HE
open Spec.Eval Spec.Eval.Steps
open HEAddressedEquationBranch (Call)
open HEStampedEquationOrigins
open CheckedEquationFrontier (asEquation scanRow)
open Mettapedia.Util.StableCandidatePostings (keep)
open IndexedEquationFrontier (posting queryKey Shape)
open EquationVisits

def blocks (es : Entries) (inst : Nat → Atom → Atom) (q : Atom) (incoming : Bindings) (d : Nat) :
    Blocks Offer := fun rank => do
  let (slot,a) ← es[rank]?
  let ws ← scanRow inst q incoming d (a,rank)
  return ws.map (fun w => ⟨slot,w⟩)

def matcher (es : Entries) (c : Call) (visible : List String) (seed d : Nat) :=
  blocks es (opening es c visible seed) c.original.erase c.activation.bindings d

/-- Non-equations are not candidates; a different keyed posting is
excluded only if the key is usable at this matcher depth. An unknown
posting is not a proved miss. Hash equality never proves a match. -/
def excludes {n : Nat} (hash : Shape → Fin n) (es : Entries) (q : Atom) (d rank : Nat) : Bool :=
  match es[rank]? with
  | none => false
  | some (_,a) => (asEquation a).isNone || !keep (posting hash (a,rank)) (queryKey hash q d)

theorem excludes_sound {n : Nat} (hash : Shape → Fin n) (es : Entries) (c : Call) (names : List String)
    (seed d : Nat) : SoundSkips es.length (matcher es c names seed d) (excludes hash es c.original.erase d) := by
  intro i _ excluded
  cases h : es[i]? with
  | none => simp [excludes,h] at excluded
  | some e =>
    obtain ⟨slot,a⟩ := e
    simp only [excludes,h,Bool.or_eq_true,Bool.not_eq_true'] at excluded
    rcases excluded with non | different
    · have data := Option.isNone_iff_eq_none.mp non
      simp [matcher,blocks,h,scanRow,data]
    · let base := EquationBatchAllocation.allocate (space es)
        (EquationBatchAllocation.protectedNames (HEAlignedEquationPublication.retain c names)
          (c.expected::c.live) c.original.erase c.activation.bindings) seed
      let rename := fun i => (atCandidate base i).name
      have empty := IndexedEquationFrontier.omission_sound hash rename c.original.erase c.activation.bindings d (a,i) different
      change scanRow (opening es c names seed) c.original.erase c.activation.bindings d (a,i) = some [] at empty
      simp [matcher,blocks,h,empty]

private theorem at_most_one {inst q env d e ws} (yes : scanRow inst q env d e = some ws) : ws.length ≤ 1 := by
  unfold scanRow at yes
  cases h : asEquation e.1 with
  | none => simp [h] at yes; subst ws; simp
  | some pair =>
    rcases pair with ⟨l,r⟩
    simp only [h] at yes
    unfold CheckedEquationFrontier.candidate at yes
    split at yes
    · split at yes <;> cases yes <;> simp
    · cases yes

theorem unitary (es : Entries) (inst : Nat → Atom → Atom) (q : Atom) (env : Bindings) (d : Nat) :
    Unitary (blocks es inst q env d) := by
  intro i bs ok
  cases h : es[i]? with
  | none => simp [blocks,h] at ok
  | some e =>
    rcases e with ⟨slot,a⟩
    cases t : scanRow inst q env d (a,i) with
    | none => simp [blocks,h,t] at ok
    | some ws => simp [blocks,h,t] at ok; subst bs; simpa using at_most_one t

private theorem from_rank (all_ : Entries) (inst : Nat → Atom → Atom) (q : Atom) (env : Bindings) (d : Nat)
    (es : Entries) (at_ : Nat) (source : ∀ i e, es[i]? = some e → all_[at_+i]? = some e) :
    (run (blocks all_ inst q env d) (List.range' at_ es.length)).map (List.map Prod.snd) =
      HEEquationEmission.emit inst q env d at_ es := by
  induction es generalizing at_ with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨slot,a⟩ := e
    have read : all_[at_]? = some (slot,a) := by simpa using source 0 _ rfl
    have next : ∀ i entry, es[i]? = some entry → all_[at_+1+i]? = some entry := by
      intro i entry m; simpa [Nat.add_assoc,Nat.add_comm 1 i] using source (i+1) entry m
    have tail := ih (at_+1) next
    simp only [List.length_cons,List.range'_succ,run,HEEquationEmission.emit]
    cases h : scanRow inst q env d (a,at_) with
    | none => simp [blocks,read,h]
    | some ws =>
      rw [← tail]
      cases r : run (blocks all_ inst q env d) (List.range' (at_+1) es.length) <;>
        simp [blocks,read,h,List.map_map,Function.comp_def]

theorem reference (es : Entries) (c : Call) (visible : List String) (seed d : Nat) :
    (run (matcher es c visible seed d) (List.range es.length)).map (List.map Prod.snd) =
      capture es c visible seed d := by
  rw [← HEEquationEmission.capture_exact,List.range_eq_range']
  exact from_rank _ _ _ _ _ _ 0 (by simp)

theorem accepted {n : Nat} (hash : Shape → Fin n) (es : Entries) (c : Call) (visible : List String)
    (seed d : Nat) (visits : List Nat) (how : End) (offers : List (Nat × Offer))
    (ok : assess es.length (matcher es c visible seed d) (excludes hash es c.original.erase d) visits how = .complete offers) :
    how = .exhausted ∧ ∃ original, capture es c visible seed d = some original ∧ (offers.map Prod.snd).Perm original := by
  obtain ⟨end_,_,canonical,perm⟩ := completion_sound (excludes_sound hash es c visible seed d) ok
  exact ⟨end_,_,by rw [← reference,canonical]; rfl,perm.map Prod.snd⟩

/-- An original traversal may be complete but not in HE declaration order.
If its successful ranks do increase, the actual ordered offers, including
the private openings and source slots, form the ordinary complete frontier. -/
theorem ordered_capture {n : Nat} (hash : Shape → Fin n) (es : Entries) (c : Call) (visible : List String)
    (seed d : Nat) (visits : List Nat) (how : End) (offers : List (Nat × Offer))
    (ok : assess es.length (matcher es c visible seed d) (excludes hash es c.original.erase d) visits how = .complete offers)
    (order : (visits.filter (positive (matcher es c visible seed d))).Pairwise (· < ·)) :
    capture es c visible seed d = some (offers.map Prod.snd) := by
  let f := matcher es c visible seed d
  let skip := excludes hash es c.original.erase d
  have sound := excludes_sound hash es c visible seed d
  obtain ⟨rfl,seen,full,_⟩ := completion_sound sound ok
  have yes : covers es.length f skip visits = true := by
    by_contra no
    change assess es.length f skip visits .exhausted = .complete offers at ok
    change run f visits = some offers at seen
    cases v : validVisits es.length f visits <;> simp [assess,v,seen,no] at ok
  have same := (exact_order_iff sound (unitary es (opening es c visible seed) c.original.erase c.activation.bindings d) yes).mpr order
  rw [run_exact] at seen
  split at seen <;> rename_i budget
  · rw [← reference,full,← same,Option.some.inj seen]; rfl
  · cases seen

/-- The completion witness may refer to a verified prepared posting at the
entry snapshot. Its checker needs only the residual candidate ranks, not
an event or an exact matcher invocation for each excluded declaration. -/
def required {n : Nat} (t : IndexedEquationFrontier.Prepared n) (q : Atom) (d : Nat) :=
  (Mettapedia.Util.StableCandidatePostings.probe Prod.snd t.table (queryKey t.hash q d)).map Prod.snd

theorem required_iff {n : Nat} (hash : Shape → Fin n) (es : Entries) (q : Atom) (d i : Nat) :
    i ∈ required (IndexedEquationFrontier.compile hash (space es)) q d ↔
      i<es.length ∧ excludes hash es q d i = false := by
  let s := space es
  have order := (Mettapedia.Util.StableCandidatePostings.ordinal_order s.atoms).filter
    (fun e => (asEquation e.1).isSome)
  change (IndexedEquationFrontier.equations (space es)).Pairwise (fun a b => a.2 < b.2) at order
  change i ∈ (Mettapedia.Util.StableCandidatePostings.probe Prod.snd
    (Mettapedia.Util.StableCandidatePostings.prepare (posting hash) (IndexedEquationFrontier.equations (space es)))
    (queryKey hash q d)).map Prod.snd ↔ _
  rw [Mettapedia.Util.StableCandidatePostings.probe_exact (posting hash) _ _ order]
  simp only [IndexedEquationFrontier.equations,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨⟨a,j⟩,⟨⟨at_,eqn⟩,kept⟩,rfl⟩
    have entry := List.mem_zipIdx_iff_getElem?.mp at_
    change (es.map Prod.snd)[j]? = some a at entry
    rw [List.getElem?_map] at entry
    obtain ⟨⟨slot,b⟩,hit,rfl⟩ := Option.map_eq_some_iff.mp entry
    exact ⟨(List.getElem?_eq_some_iff.mp hit).1,by simpa [excludes,hit,kept] using eqn⟩
  · rintro ⟨lt,include_⟩
    let row := es[i]
    have at_ : es[i]? = some row := List.getElem?_eq_getElem lt
    have stored : (row.2,i) ∈ (space es).atoms.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by simp [space,Space.ofList,at_])
    have kept : (asEquation row.2).isSome = true ∧ keep (posting hash (row.2,i)) (queryKey hash q d) = true := by
      cases roweq : asEquation row.2 with
      | none => simp [excludes,at_,roweq] at include_
      | some _ => simpa [excludes,at_,roweq] using include_
    exact ⟨(row.2,i),⟨⟨stored,kept.1⟩,kept.2⟩,rfl⟩

theorem required_checked {n : Nat} (hash : Shape → Fin n) (es : Entries) (q : Atom) (d : Nat)
    (visited : List Nat) :
    (required (IndexedEquationFrontier.compile hash (space es)) q d).all (visited.contains ·) =
      (List.range es.length).all (fun i => visited.contains i || excludes hash es q d i) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,List.contains_iff_mem,Bool.or_eq_true,List.mem_range]
  constructor
  · intro ok i lt
    cases off : excludes hash es q d i with
    | true => exact .inr rfl
    | false => exact .inl (ok i ((required_iff ..).mpr ⟨lt,off⟩))
  · intro ok i mem
    obtain ⟨lt,kept⟩ := (required_iff ..).mp mem
    rcases ok i lt with yes | no
    · exact yes
    · simp [kept] at no

/-- Close an exhausted producer by checking the live posted candidates.
The table must be qualified for this entry; an unrelated prepared table
cannot certify this lookup. This is equivalent to checking the full
domain with the same exclusion law, not a bound on native overhead. -/
def closeAtRanks (ranks : List Nat) (es : Entries) (c : Call)
    (visible : List String) (seed d : Nat) (visits : List Nat) : Status Offer :=
  let f := matcher es c visible seed d
  if validVisits es.length f visits && ranks.all (visits.contains ·) then
    match run f visits with
    | some xs => .complete xs
    | none => .unchecked
  else .unchecked

def closeWithPosting {n : Nat} (t : IndexedEquationFrontier.Prepared n) (es : Entries) (c : Call)
    (visible : List String) (seed d : Nat) (visits : List Nat) : Status Offer :=
  closeAtRanks (required t c.original.erase d) es c visible seed d visits

theorem close_exact {n : Nat} (hash : Shape → Fin n) (es : Entries) (c : Call)
    (visible : List String) (seed d : Nat) (visits : List Nat) :
    closeWithPosting (IndexedEquationFrontier.compile hash (space es)) es c visible seed d visits =
      assess es.length (matcher es c visible seed d) (excludes hash es c.original.erase d) visits .exhausted := by
  let f := matcher es c visible seed d
  let skip := excludes hash es c.original.erase d
  unfold closeWithPosting closeAtRanks
  rw [required_checked]
  have gates : covers es.length f skip visits =
      (validVisits es.length f visits && (List.range es.length).all (fun i => visits.contains i || skip i)) := rfl
  change (if validVisits es.length f visits && (List.range es.length).all (fun i => visits.contains i || skip i) then
    match run f visits with | some xs => .complete xs | none => .unchecked else .unchecked) =
    assess es.length f skip visits .exhausted
  unfold assess
  rw [gates]
  cases validVisits es.length f visits <;>
    cases (List.range es.length).all (fun i => visits.contains i || skip i) <;>
    cases run f visits <;> rfl

end Mettapedia.Languages.MeTTa.SpaceTheory.HEIndexedEmissionVisit
