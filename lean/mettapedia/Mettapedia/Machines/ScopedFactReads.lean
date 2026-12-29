module

public import Mettapedia.Machines.ReadOnlyQuery.RecursiveQuestions

/-!
# Reusing queries under local assumptions

Keep the named context, program and question fixed. The remaining
assumptions form a finite set of facts. A key selects a group of
facts, potentially under local additions. The program can observe
the complete selected set, including its emptiness, and can choose
its next read from the result. If it observes order or multiplicity,
the identity of an occurrence must include those coordinates.

The two parts of the summary bound the new world from below and
above. One keeps the required positive facts. The other excludes
new selects at any read, including the ones made in subquestions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ScopedFactReads

open ReadOnlyQuery

variable {F Q A : Type*} [DecidableEq F]

structure Query (F : Type*) where
  added : Finset F
  selects : F → Bool

def read (facts : Finset F) (q : Query F) :=
  (facts ∪ q.added).filter (fun x => q.selects x)

def Query.sees (q : Query F) (x : F) : Bool := q.selects x && decide (x ∉ q.added)

variable {a b added : Finset F} {q : Query F} {x : F}

theorem visible : x ∈ read a q ↔ (x ∈ a ∨ x ∈ q.added) ∧ q.selects x := by
  simp [read]

theorem sees : q.sees x = true ↔ q.selects x ∧ x ∉ q.added := by
  simp [Query.sees]

theorem read_iff : read a q = read b q ↔ ∀ x, q.sees x → (x ∈ a ↔ x ∈ b) := by
  constructor
  · intro same x hit
    obtain ⟨selected,external⟩ := sees.mp hit
    have e : x ∈ read a q ↔ x ∈ read b q := by rw [same]
    simpa only [visible,selected,external,or_false,and_true] using e
  · intro eq
    ext x
    by_cases localFact : x ∈ q.added
    · simp [visible,localFact]
    by_cases included : q.selects x
    · simp only [visible,localFact,or_false,included,and_true]
      exact eq x (sees.mpr ⟨included,localFact⟩)
    · simp [visible,included]

abbrev Log (F : Type*) := Reads (Query F) (Finset F)

/-- The mask detects potentially relevant changes. Enlarging it
can reduce reuse but cannot validate a changed observation. -/
structure Frame (F : Type*) where
  used : Finset F
  asked : F → Bool

def Frame.both (p r : Frame F) : Frame F :=
  ⟨p.used ∪ r.used, fun x => p.asked x || r.asked x⟩

def summarize : Log F → Frame F
  | [] => ⟨∅,fun _ => false⟩
  | (key,hits) :: rs => Frame.both ⟨hits \ key.added,key.sees⟩ (summarize rs)

def Frame.valid (p : Frame F) (facts : Finset F) :=
  p.used ⊆ facts ∧ ∀ x ∈ facts, p.asked x → x ∈ p.used

def Frame.accept (p : Frame F) (facts : Finset F) : Bool :=
  decide (p.used ⊆ facts) && decide ((facts \ p.used).filter (fun x => p.asked x) = ∅)

theorem accepts {p : Frame F} : p.accept a = true ↔ p.valid a := by
  simp only [Frame.accept,Frame.valid,Bool.and_eq_true,decide_eq_true_eq,
    Finset.eq_empty_iff_forall_notMem,Finset.mem_filter,Finset.mem_sdiff]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro _
  tauto

omit [DecidableEq F] in
theorem conservative {p r : Frame F} (used : p.used = r.used)
    (covers : ∀ x, p.asked x → r.asked x) (ok : r.valid a) : p.valid a :=
  ⟨used.symm ▸ ok.1,fun x mem hit => used.symm ▸ ok.2 x mem (covers _ hit)⟩

theorem combine (rs ss : Log F) :
    summarize (rs ++ ss) = (summarize rs).both (summarize ss) := by
  induction rs with
  | nil => simp [summarize,Frame.both]
  | cons pair rs ih =>
    obtain ⟨k,vs⟩ := pair
    simp [summarize,ih,Frame.both,Finset.union_assoc,Bool.or_assoc]

variable {rs ss : Log F}

theorem asked_iff :
    (summarize rs).asked x = true ↔ ∃ r ∈ rs, r.1.sees x = true := by
  induction rs with
  | nil => simp [summarize]
  | cons pair rs ih =>
    obtain ⟨q,hits⟩ := pair
    simp [summarize,Frame.both,ih,List.mem_cons]

theorem used_iff (prior : Agrees (read a) rs) :
    x ∈ (summarize rs).used ↔ x ∈ a ∧ (summarize rs).asked x := by
  induction rs with
  | nil => simp [summarize]
  | cons pair rs ih =>
    obtain ⟨q,hits⟩ := pair
    have first : read a q = hits := prior _ List.mem_cons_self
    subst hits
    simp only [summarize,Frame.both,Finset.mem_union,Finset.mem_sdiff,visible,
      ih (fun r mem => prior r (List.mem_cons_of_mem _ mem)),Bool.or_eq_true,sees]
    tauto

theorem exact_iff (prior : Agrees (read a) rs) :
    (summarize rs).valid b ↔ Agrees (read b) rs := by
  have observed : Agrees (read b) rs ↔ ∀ x, (summarize rs).asked x → (x ∈ a ↔ x ∈ b) := by
    constructor
    · intro later x h
      obtain ⟨pair,m,seen⟩ := asked_iff.mp h
      exact read_iff.mp ((prior _ m).trans (later _ m).symm) x seen
    · intro same r m
      exact (read_iff.mpr fun x hit => (same _ (asked_iff.mpr ⟨r,m,hit⟩)).symm).trans (prior _ m)
  rw [observed,Frame.valid]
  constructor
  · rintro ⟨kept,extra⟩ x asked
    exact ⟨fun m => kept ((used_iff prior).mpr ⟨m,asked⟩),
      fun m => ((used_iff prior).mp (extra _ m asked)).1⟩
  · intro same
    constructor
    · intro x hit
      obtain ⟨m,asked⟩ := (used_iff prior).mp hit
      exact (same _ asked).mp m
    · exact fun x hit asked => (used_iff prior).mpr ⟨(same _ asked).mpr hit,asked⟩

theorem run_iff (p : Program (Query F) (Finset F) A) :
    (summarize (run (read a) p).reads).accept b = true ↔ run (read b) p = run (read a) p := by
  rw [accepts,exact_iff (run_agrees _ _)]
  refine ⟨run_eq_of_agrees _ _ _,fun same => ?_⟩
  rw [← same]
  exact run_agrees _ _

open ReadOnlyQuery.Recursive

theorem nested_iff {body : Q → Program (Query F ⊕ Q) (Finset F) (Finset F)}
    {p : Program (Query F ⊕ Q) (Finset F) (Finset F)} {out : Finset F} {qs : List Q}
    (prior : Gives body (read a) p out rs qs) :
    (summarize rs).accept b = true ↔ Gives body (read b) p out rs qs := by
  rw [accepts,exact_iff prior.agrees]
  exact ⟨prior.transport,fun new => new.agrees⟩


/-- Local facts are supplied again on replay. If an assumption
already held on entry, recording it as a dependency is conservative. -/
def Frame.close (p : Frame F) (inside : Finset F) : Frame F :=
  ⟨p.used \ inside,fun x => p.asked x && decide (x ∉ inside)⟩

theorem close_iff {p : Frame F} (original : p.valid (a ∪ added)) :
    (p.close added).valid b ↔ p.valid (b ∪ added) := by
  constructor
  · intro ok
    constructor
    · intro x mem
      by_cases built : x ∈ added
      · exact Finset.mem_union.mpr (.inr built)
      · exact Finset.mem_union.mpr (.inl (ok.1 (Finset.mem_sdiff.mpr ⟨mem,built⟩)))
    · intro x present hit
      by_cases built : x ∈ added
      · exact original.2 _ (Finset.mem_union.mpr (.inr built)) hit
      · have kept := ok.2 x ((Finset.mem_union.mp present).resolve_right built)
          (Bool.and_eq_true_iff.mpr ⟨hit,decide_eq_true built⟩)
        exact (Finset.mem_sdiff.mp kept).1
  · intro ok
    constructor
    · intro x mem
      obtain ⟨required,outside⟩ := Finset.mem_sdiff.mp mem
      exact (Finset.mem_union.mp (ok.1 required)).resolve_right outside
    · intro x present hit
      obtain ⟨hit,away⟩ := Bool.and_eq_true_iff.mp hit
      exact Finset.mem_sdiff.mpr
        ⟨ok.2 x (Finset.mem_union.mpr (.inl present)) hit,of_decide_eq_true away⟩

/-- The extra assumptions can be recovered from two snapshots.
Their overlap was already available, so this test can miss a reuse
without accepting a spurious one. -/
def Frame.fromDelta (p : Frame F) (parent child : Finset F) : Frame F :=
  ⟨p.used \ (child \ parent),p.asked⟩

theorem delta_sound {p : Frame F} (original : p.valid (a ∪ added))
    (ok : (p.fromDelta a (a ∪ added)).valid b) : p.valid (b ∪ added) := by
  apply (close_iff original).mp
  constructor
  · intro x hit
    obtain ⟨mem,away⟩ := Finset.mem_sdiff.mp hit
    apply ok.1
    exact Finset.mem_sdiff.mpr ⟨mem,fun h => (Finset.mem_sdiff.mp h).2
      ((Finset.mem_union.mp (Finset.mem_sdiff.mp h).1).resolve_right away)⟩
  · intro x mem found
    obtain ⟨hit,away⟩ := Bool.and_eq_true_iff.mp found
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (ok.2 x mem hit)).1,of_decide_eq_true away⟩

/-- A retained question stores only a result and a summary. Full
reads are used to state and prove the invariant. -/
abbrev Cache (F Q : Type*) := Q → Option (Finset F × Frame F)

def Sound (body : Q → Program (Query F ⊕ Q) (Finset F) (Finset F)) (a : Finset F)
    (table : Cache F Q) :=
  ∀ q v r, table q = some (v,r) → ∃ rs qs, Gives body (read a) (body q) v rs qs ∧
    r.used = (summarize rs).used ∧ (∀ x, (summarize rs).asked x → r.asked x)

def pack (table : Store (Query F) (Finset F) Q) : Cache F Q :=
  fun q => (table q).map fun e => (e.1,summarize e.2)

def keep (table : Cache F Q) (facts : Finset F) : Cache F Q :=
  fun q => (table q).filter fun e => e.2.accept facts

variable {body : Q → Program (Query F ⊕ Q) (Finset F) (Finset F)}

theorem pack_sound {table : Store (Query F) (Finset F) Q}
    (valid : Right body (read a) table) : Sound body a (pack table) := by
  intro q v r hit
  obtain ⟨⟨answer,rs⟩,atQ,eq⟩ := Option.map_eq_some_iff.mp hit
  cases eq
  obtain ⟨qs,called⟩ := valid _ _ _ atQ
  exact ⟨rs,qs,called,rfl,fun _ h => h⟩

theorem retain {table : Cache F Q} (prior : Sound body a table) (later : Finset F) :
    Sound body later (keep table later) := by
  intro q v r hit
  obtain ⟨was,ok⟩ := Option.filter_eq_some_iff.mp hit
  obtain ⟨rs,qs,proof,used,masked⟩ := prior _ _ _ was
  have valid := conservative used.symm masked (accepts.mp ok)
  exact ⟨rs,qs,proof.transport ((exact_iff proof.agrees).mp valid),used,masked⟩

theorem exact_retention {table : Store (Query F) (Finset F) Q} (prior : Right body (read a) table)
    (later : Finset F) : keep (pack table) later = pack (compared (read later) table) := by
  funext q
  unfold keep pack compared
  cases hit : table q with
  | none => rfl
  | some entry =>
    obtain ⟨v,rs⟩ := entry
    obtain ⟨qs,proof⟩ := prior _ _ _ hit
    have eq : (summarize rs).accept later = checkReads (read later) rs := by
      rw [Bool.eq_iff_iff,accepts,exact_iff proof.agrees,checkReads_iff]
    simp only [Option.map_some,Option.filter_some,eq]
    split <;> rfl

end Mettapedia.Machines.ScopedFactReads
