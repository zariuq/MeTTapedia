module

public import Mettapedia.Languages.MeTTa.Relay.RequestFrontier
public import Mettapedia.Languages.MeTTa.Relay.OpenBag
public import Mettapedia.Languages.MeTTa.Relay.Journal
public import Mettapedia.GSLT.Core.NonFactorization
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

/-!
# Revising individual branches of a dependent request

Replaying the complete frontier fails as soon as one read has changed.
A per-branch report can still retain a justified part of the new result.
A successful wake may produce its own subtree, distinct from a fork
already present in the old frontier. Failed leaves retain their reads.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.RequestFrontier

open Handler AllResults RetainedAnswers

variable {Q A : Type} {R : Q → Type}

inductive Revision (Q : Type) (R : Q → Type) (A : Type) where
  | rechecked : Tree Q R A → Revision Q R A
  | invalidated : Revision Q R A
  | siblings : Revision Q R A → Revision Q R A → Revision Q R A

/-- Only leaves can be invalidated. Choice is always examined on both sides. -/
inductive Revises (v : Known R) : Tree Q R A → Revision Q R A → Prop where
  | answer {a r} : Current v r → Revises v (.answer a r) (.rechecked (.answer a r))
  | failed {r} : Current v r → Revises v (.noneLeft r) (.rechecked (.noneLeft r))
  | wake {q k r g} : Current v r → Runs v r (.ask q k) g →
      Revises v (.wait q k r) (.rechecked g)
  | lostAnswer {a r} : ¬ Current v r → Revises v (.answer a r) .invalidated
  | lostFailure {r} : ¬ Current v r → Revises v (.noneLeft r) .invalidated
  | lostWait {q k r} : ¬ Current v r → Revises v (.wait q k r) .invalidated
  | both {f g l h} : Revises v f l → Revises v g h → Revises v (.both f g) (.siblings l h)

def Revision.whole : Revision Q R A → Option (Tree Q R A)
  | .rechecked t => some t
  | .invalidated => none
  | .siblings l h => do return .both (← l.whole) (← h.whole)

def Revision.retained : Revision Q R A → Multiset (Branch Q R A)
  | .rechecked t => visible t
  | .invalidated => 0
  | .siblings l h => l.retained + h.retained

variable {w v : Known R} {r : Reads R} {p : Program Q R A} {f g : Tree Q R A}
  {out : Revision Q R A}

theorem Tree.revision (f : Tree Q R A) (v : Known R) : ∃ out, Revises v f out := by
  induction f with
  | answer a r =>
    by_cases h : Current v r
    · exact ⟨_, .answer h⟩
    · exact ⟨_, .lostAnswer h⟩
  | noneLeft r =>
    by_cases h : Current v r
    · exact ⟨_, .failed h⟩
    · exact ⟨_, .lostFailure h⟩
  | wait q k r =>
    by_cases h : Current v r
    · obtain ⟨_, fresh⟩ := realizes v r (.ask q k)
      exact ⟨_, .wake h fresh⟩
    · exact ⟨_, .lostWait h⟩
  | both _ _ l h =>
    obtain ⟨_, left⟩ := l
    obtain ⟨_, right⟩ := h
    exact ⟨_, .both left right⟩

/-- A report can be reassembled exactly when every old read remains current. -/
theorem Revises.whole_iff (update : Revises v f out) :
    (∃ next, out.whole = some next) ↔ Current v f.consumed := by
  induction update with
  | answer ok | failed ok | wake ok _ => simp [Revision.whole, Tree.consumed, ok]
  | lostAnswer no | lostFailure no | lostWait no => simp [Revision.whole, Tree.consumed, no]
  | @both _ _ l h _ _ il ih =>
    rw [Tree.consumed, current_append, ← il, ← ih]
    cases el : l.whole <;> cases eh : h.whole <;> simp [Revision.whole, el, eh]

theorem Revises.resume (update : Revises v f out) (all : out.whole = some g) :
    Resumes v f g := by
  induction update generalizing g with
  | answer ok => cases all; exact .keep ok
  | failed ok => cases all; exact .still ok
  | wake ok fresh => cases all; exact .wake ok fresh
  | lostAnswer | lostFailure | lostWait => cases all
  | @both _ _ l h _ _ il ih =>
    cases el : l.whole <;> cases eh : h.whole <;> simp [Revision.whole, el, eh] at all
    subst g
    exact .pair (il el) (ih eh)

/-- An inherited read is present on every descendant, including leaves
that did no further work. A lost ancestor disqualifies the whole subtree. -/
theorem Runs.lost_below (h : Runs w r p f) (update : Revises v f out)
    (bad : ¬ Current v r) : out.retained = 0 := by
  induction h generalizing out with
  | done | failed | stop =>
    cases update <;> first | contradiction | rfl
  | fork _ _ l h =>
    cases update with
    | both a b => simp [Revision.retained, l a bad, h b bad]
  | reply _ _ next =>
    exact next update (fun ok => bad (current_cons.mp ok).2)

/-- A revision may miss answers from invalidated paths. Every retained
answer or pending continuation, counted with its original multiplicity,
is present in an independent execution with the new replies. -/
theorem Runs.retained_le (h : Runs w r p f) (update : Revises v f out) :
    out.retained ≤ run v p := by
  induction h generalizing out with
  | done =>
    cases update with
    | answer => exact le_rfl
    | lostAnswer => exact Multiset.zero_le _
  | failed =>
    cases update <;> exact le_rfl
  | stop =>
    cases update with
    | wake _ fresh => exact fresh.visible_eq.le
    | lostWait => exact Multiset.zero_le _
  | fork _ _ l h =>
    cases update with
    | both a b => exact add_le_add (l a) (h b)
  | @reply r q a f k _ old next =>
    by_cases ok : v q = some a
    · simpa only [run, ok] using next update
    · rw [old.lost_below update (fun cur => ok (current_cons.mp cur).1)]
      exact Multiset.zero_le _

/-- The two equal answers in the old world do not have the same support.
The new reply happens to leave the second result unchanged. Its old
derivation is lost even so. -/
theorem equal_answers :
    let old : Known (fun _ : Unit => Bool) := fun _ => some false
    let now : Known (fun _ : Unit => Bool) := fun _ => some true
    let p : Program Unit (fun _ => Bool) Nat := .choose (.ret 0) (.ask () fun _ => .ret 0)
    ∃ t out, Runs old [] p t ∧ Revises now t out ∧ out.whole = none ∧
      out.retained = {.answer 0} ∧ run now p = {.answer 0, .answer 0} := by
  intro old now p
  refine ⟨_, _, .fork .done (.reply rfl .done),
    .both (.answer (by simp [Current])) (.lostAnswer (by simp [now])), rfl, rfl, ?_⟩
  simp [run, now, p, Multiset.singleton_add]

/-- Keep exactly the replies shared by two tables. A missing key
carries no evidence. The operation concerns pure, functional tables. -/
noncomputable def common (u v : Known R) : Known R := by
  classical
  exact fun q => if u q = v q then u q else none

variable {u : Known R}

theorem common_some {q : Q} {a : R q} :
    common u v q = some a ↔ u q = some a ∧ v q = some a := by
  unfold common
  split
  · rename_i h
    rw [h, and_self]
  · rename_i h
    simp only [reduceCtorEq, false_iff, not_and]
    exact fun left right => h (left.trans right.symm)

theorem refines_common_iff :
    Refines w (common u v) ↔ Refines w u ∧ Refines w v := by
  constructor
  · intro h
    exact ⟨fun q a e => (common_some.mp (h q a e)).1,
           fun q a e => (common_some.mp (h q a e)).2⟩
  · rintro ⟨l,h⟩ q a e
    exact common_some.mpr ⟨l q a e, h q a e⟩

/-- Only the replies actually consumed by the frontier matter, including
those of failed arms. The criterion applies even to a third source world. -/
theorem Tree.common_iff (t : Tree Q R A) (u v : Known R) :
    (∃ h, Resumes (common u v) t h) ↔
      (∃ l, Resumes u t l) ∧ (∃ r, Resumes v t r) := by
  simp only [Tree.resume_iff, Current, common_some, forall_and]

theorem Runs.determined (h : Runs w r p f) (j : Runs w r p g) : f = g := by
  induction h generalizing g with
  | done | failed => cases j; rfl
  | fork _ _ l h =>
    cases j with
    | fork a b => rw [l a, h b]
  | stop none =>
    cases j with
    | stop => rfl
    | reply hit _ => simp [none] at hit
  | reply found _ ih =>
    cases j with
    | stop none => simp [none] at found
    | reply hit rest =>
      cases Option.some.inj (found.symm.trans hit)
      exact ih rest

/-- A common run may be used in either world. No answer returned
before their first disagreement needs to be delivered a second time. -/
theorem Runs.fork_worlds (h : Runs (common u v) [] p f) :
    (∀ g, Resumes u f g ↔ Runs u [] p g) ∧
    (∀ g, Resumes v f g ↔ Runs v [] p g) := by
  have refs : Refines (common u v) u ∧ Refines (common u v) v :=
    refines_common_iff.mp (fun _ _ e => e)
  constructor
  · intro g
    simp only [h.replay_iff, refs.1.preserves p, Current, List.not_mem_nil, false_implies,
      implies_true, true_and]
  · intro g
    simp only [h.replay_iff, refs.2.preserves p, Current, List.not_mem_nil, false_implies,
      implies_true, true_and]

/-- The common run is the furthest common frontier in the resumption
order. A saved run from any table can advance to this very frontier
iff both intended readers can reuse it. -/
theorem Runs.greatest_common (shared : Runs (common u v) [] p g)
    (earlier : Runs w [] p f) :
    Resumes (common u v) f g ↔ (∃ l, Resumes u f l) ∧ (∃ r, Resumes v f r) := by
  rw [← Tree.common_iff]
  constructor
  · exact fun h => ⟨_, h⟩
  · rintro ⟨k, hk⟩
    obtain rfl := (earlier.replay_iff.mp hk).2.2.determined shared
    exact hk

/-- A common question can wake in one world to failure and in the
other to an additional copy of the pre-existing answer. -/
theorem different_futures :
    let l : Known (fun _ : Unit => Bool) := fun _ => some false
    let r : Known (fun _ : Unit => Bool) := fun _ => some true
    let p : Program Unit (fun _ => Bool) Nat :=
      .choose (.ret 1) (.ask () fun x => if x then .ret 1 else .fail)
    ∃ t a b, Runs (common l r) [] p t ∧ Resumes l t a ∧ Resumes r t b ∧
      visible a = {.answer 1} ∧ visible b = {.answer 1, .answer 1} ∧
      ¬ ∃ fresh, Resumes r a fresh := by
  intro l r p
  have disagreement : common l r () = none := by simp [common, l, r]
  have saved : Runs (common l r) [] p _ := Runs.fork .done
    (Runs.stop (k := fun x => if x then .ret 1 else .fail) disagreement)
  have old : Runs l [] p _ := Runs.fork .done
    (Runs.reply (w := l) (q := ()) (k := fun x => if x then .ret 1 else .fail)
      (a := false) rfl .failed)
  have new : Runs r [] p _ := Runs.fork .done
    (Runs.reply (w := r) (q := ()) (k := fun x => if x then .ret 1 else .fail)
      (a := true) rfl .done)
  refine ⟨_, _, _, saved, (saved.fork_worlds.1 _).mpr old,
    (saved.fork_worlds.2 _).mpr new, ?_, ?_, ?_⟩
  · simp [visible]
  · simp [visible, Multiset.singleton_add]
  · simp [Tree.resume_iff, Tree.consumed, Current, r]

/-! ## Repair with retained request continuations -/

/-- A consumed request keeps its continuation *above* the entire subtree
it produced. This avoids copying the continuation into each returned
row and represents even a request that led to a failure. -/
inductive Saved (Q : Type) (R : Q → Type) (A : Type)
    (K : Q → Type := fun q => R q → Program Q R A) where
  | answer : A → Saved Q R A K
  | failed : Saved Q R A K
  | fork : Saved Q R A K → Saved Q R A K → Saved Q R A K
  | waiting : (q : Q) → (R q → Program Q R A) → Saved Q R A K
  | used : (q : Q) → K q → R q → Saved Q R A K → Saved Q R A K

namespace Saved

def save (w : Known R) : Program Q R A → Saved Q R A
  | .ret a => .answer a
  | .fail => .failed
  | .choose p q => .fork (save w p) (save w q)
  | .ask q k => match w q with
    | none => .waiting q k
    | some a => .used q k a (save w (k a))

/-- Executable content retained by the record, before erasing reads.
The memory cost can include all the original program. -/
def source : Saved Q R A → Program Q R A
  | .answer a => .ret a
  | .failed => .fail
  | .fork l h => .choose l.source h.source
  | .waiting q k | .used q k _ _ => .ask q k

theorem source_save (w : Known R) (p : Program Q R A) : (save w p).source = p := by
  induction p with
  | ret | fail => rfl
  | choose p q ip iq => simp [save, source, ip, iq]
  | ask q k _ => cases h : w q <;> simp [save, source, h]

def erase {K : Q → Type} (r : Reads R) : Saved Q R A K → Tree Q R A
  | .answer a => .answer a r
  | .failed => .noneLeft r
  | .fork l h => .both (erase r l) (erase r h)
  | .waiting q k => .wait q k r
  | .used q _ a next => erase (⟨q,a⟩ :: r) next

theorem erase_runs (w : Known R) (r : Reads R) (p : Program Q R A) :
    Runs w r p (erase r (save w p)) := by
  induction p generalizing r with
  | ret => exact .done
  | fail => exact .failed
  | choose p q ip iq => exact .fork (ip r) (iq r)
  | ask q k ih =>
    cases h : w q with
    | none => simpa only [save, h, erase] using (Runs.stop (k := k) (r := r) h)
    | some a =>
      simpa only [save, h, erase] using (Runs.reply (k := k) h (ih a (⟨q,a⟩ :: r)))

/-- Stop at the first changed reply on each path. This operation never
applies a continuation. The later table is the only one needed. -/
def cut [∀ q, DecidableEq (R q)] (v : Known R) : Saved Q R A → Saved Q R A
  | .fork l h => .fork (cut v l) (cut v h)
  | .used q k a next =>
    if v q = some a then .used q k a (cut v next) else .waiting q k
  | t => t

/-- Only the questions left open by the cut can enter new continuations. -/
def advance (v : Known R) : Saved Q R A → Saved Q R A
  | .fork l h => .fork (advance v l) (advance v h)
  | .used q k a next => .used q k a (advance v next)
  | .waiting q k => save v (.ask q k)
  | t => t

variable [∀ q, DecidableEq (R q)]

theorem cut_save (u v : Known R) (p : Program Q R A) :
    cut v (save u p) = save (common u v) p := by
  induction p with
  | ret | fail => rfl
  | choose p q ip iq => simp [save, cut, ip, iq]
  | ask q k ih =>
    cases hu : u q with
    | none =>
      have hc : common u v q = none := by simp [common, hu]
      simp [save, hu, hc, cut]
    | some a =>
      by_cases good : v q = some a
      · have hc := common_some.mpr (And.intro hu good)
        simp [save, hu, good, hc, cut, ih]
      · have hc : common u v q = none := by
          unfold common
          rw [ite_eq_right (fun eq => (good (eq.symm.trans hu)).elim)]
        simp [save, hu, good, hc, cut]

/-- Recover the maximal common frontier *after* learning of an edit.
The old table is absent from the construction on the left. -/
theorem maximal (old later : Known R) (p : Program Q R A)
    (earlier : Runs w [] p f) :
    Resumes (common old later) f (erase [] (cut later (save old p))) ↔
      (∃ l, Resumes old f l) ∧ (∃ r, Resumes later f r) := by
  rw [cut_save]
  exact (erase_runs _ _ p).greatest_common earlier

omit [∀ q, DecidableEq (R q)] in
theorem advance_save (more : Refines w v) (p : Program Q R A) :
    advance v (save w p) = save v p := by
  induction p with
  | ret | fail => rfl
  | choose p q ip iq => simp [save, advance, ip, iq]
  | ask q k ih =>
    cases h : w q with
    | none => rw [save, h]; rfl
    | some a => simp [save, h, more q a h, advance, ih]

def repair (v : Known R) (t : Saved Q R A) := advance v (cut v t)

/-- The entire repaired record agrees with a fresh one. Consequently
another edit can use the repaired record as its starting point. -/
theorem repair_save (u v : Known R) (p : Program Q R A) :
    repair v (save u p) = save v p := by
  rw [repair, cut_save]
  exact advance_save ((refines_common_iff.mp (fun _ _ h => h)).2) p

theorem repaired_run (u v : Known R) (p : Program Q R A) :
    Runs v [] p (erase [] (repair v (save u p))) := by
  rw [repair_save]
  exact erase_runs _ _ _

theorem through (u v w : Known R) (p : Program Q R A) :
    repair w (repair v (save u p)) = repair w (save u p) := by
  rw [repair_save, repair_save, repair_save]

/-- Count instantiations of supplied replies. This count excludes table
lookups, equality checks and the work of inspecting a saved node. -/
def calls : Saved Q R A → Nat
  | .fork l h => l.calls + h.calls
  | .used _ _ _ next => next.calls + 1
  | _ => 0

def newCalls (v : Known R) : Saved Q R A → Nat
  | .fork l h => newCalls v l + newCalls v h
  | .used _ _ _ next => newCalls v next
  | .waiting q k => (save v (.ask q k)).calls
  | _ => 0

omit [∀ q, DecidableEq (R q)] in
theorem advance_cost (v : Known R) (t : Saved Q R A) :
    (advance v t).calls = t.calls + newCalls v t := by
  induction t with
  | fork l h il ih => rw [advance, calls, calls, newCalls, il, ih]; omega
  | used q k a next ih => rw [advance, calls, calls, newCalls, ih]; omega
  | waiting => simp [advance, calls, newCalls]
  | _ => rfl

theorem repair_cost (u v : Known R) (p : Program Q R A) :
    (save v p).calls = (save (common u v) p).calls + newCalls v (cut v (save u p)) := by
  have eq := advance_cost v (cut v (save u p))
  rw [← repair, repair_save] at eq
  exact eq.trans (by rw [cut_save])

/-- A finite table may list a key more than once. Presenting a partial
function requires agreement of all copies. -/
def Presents (rows : Reads R) (w : Known R) : Prop :=
  ∀ q a, (⟨q,a⟩ : Sigma R) ∈ rows ↔ w q = some a

/-- Only a proved withdrawal or replacement can remove a row. Traversal
keeps the original order, including repeated identical entries. -/
inductive SharedReplies (v : Known R) : Reads R → Reads R → Prop where
  | empty : SharedReplies v [] []
  | keep {q a xs ys} : v q = some a → SharedReplies v xs ys →
      SharedReplies v (⟨q,a⟩ :: xs) (⟨q,a⟩ :: ys)
  | drop {q a xs ys} : (v q = none ∨ ∃ b, v q = some b ∧ a ≠ b) →
      SharedReplies v xs ys → SharedReplies v (⟨q,a⟩ :: xs) ys

theorem shared_iff {xs ys : Reads R} :
    SharedReplies v xs ys ↔
      xs.filter (fun qa => decide (v qa.1 = some qa.2)) = ys := by
  constructor
  · intro h
    induction h with
    | empty => rfl
    | keep same _ ih => simp [same, ih]
    | drop gone _ ih =>
      rcases gone with missing | ⟨b, changed, different⟩
      · simp [missing, ih]
      · simp [changed, different.symm, ih]
  · rintro rfl
    induction xs with
    | nil => exact .empty
    | cons x xs ih =>
      obtain ⟨q,a⟩ := x
      cases reply : v q with
      | none =>
        simpa [List.filter_cons, reply] using
          (SharedReplies.drop (a := a) (.inl reply) ih)
      | some b =>
        by_cases hit : a = b
        · subst b
          simpa [List.filter_cons, reply] using SharedReplies.keep reply ih
        · simpa [List.filter_cons, reply, Ne.symm hit] using
            (SharedReplies.drop (a := a) (.inr ⟨b,reply,hit⟩) ih)

theorem represents_common {xs ys : Reads R} (table : Presents xs u)
    (shared : SharedReplies v xs ys) (m : Known R) :
    Presents ys m ↔ m = common u v := by
  obtain rfl := (shared_iff.mp shared).symm
  have represents : Presents (xs.filter (fun qa => decide (v qa.1 = some qa.2))) (common u v) :=
    fun q a => by simp [List.mem_filter, table q a, common_some]
  constructor
  · intro hm
    funext q
    have same := fun a => (hm q a).symm.trans (represents q a)
    cases h : m q with
    | some a => exact ((same a).mp h).symm
    | none =>
      cases e : common u v q with
      | none => rfl
      | some a => cases h.symm.trans ((same a).mpr e)
  · rintro rfl
    exact represents

/-- A certificate only needs the original program, the proposed common
frontier, and its two resumptions. The proof checker does not need the
recorder. Conversely a saved run computes exactly the certified cut and
destination, with no supplied copies of the old table or program. -/
theorem certificate_iff {xs : Reads R} (table : Presents xs u)
    {t : Tree Q R A} :
    (∃ ys m, SharedReplies v xs ys ∧ Presents ys m ∧ Runs m [] p t ∧
        Resumes u t f ∧ Resumes v t g) ↔
      t = erase [] (cut v (save u p)) ∧ Runs u [] p f ∧
        g = erase [] (repair v (save u p)) := by
  have runCut : Runs (common u v) [] p (erase [] (cut v (save u p))) := by
    rw [cut_save]
    exact erase_runs _ _ _
  constructor
  · rintro ⟨ys,m,shared,atM,cutRun,old,new⟩
    obtain rfl := (represents_common table shared m).mp atM
    exact ⟨cutRun.determined runCut, (cutRun.fork_worlds.1 _).mp old,
      ((cutRun.fork_worlds.2 _).mp new).determined (repaired_run _ _ _)⟩
  · rintro ⟨rfl, old, rfl⟩
    have shared := (shared_iff (xs := xs) (v := v)).mpr rfl
    exact ⟨_, common u v, shared, (represents_common table shared _).mpr rfl, runCut,
      (runCut.fork_worlds.1 _).mpr old,
      (runCut.fork_worlds.2 _).mpr (repaired_run _ _ _)⟩

section
omit [∀ q, DecidableEq (R q)]

/-! ## The path view of a saved computation

One event occurs at each entry to an alternative, each use of a
reply and each terminal. An answer and a failed leaf end a journal.
An unanswered question only gives a prefix. -/

abbrev Explanation (R : Q → Type) (A : Type) := Journal.Tape R × (Option A ⊕ Q)

def prepend (e : Journal.Event R) (t : Explanation R A) : Explanation R A :=
  (e :: t.1, t.2)

def explanations {K : Q → Type} : Saved Q R A K → Multiset (Explanation R A)
  | .answer a => {([], .inl (some a))}
  | .failed => {([], .inl none)}
  | .waiting q _ => {([], .inr q)}
  | .used q _ a t => t.explanations.map (prepend (.saw q (.ok a)))
  | .fork l r => l.explanations.map (prepend .left) + r.explanations.map (prepend .right)

def close : Explanation R A → Multiset (Journal.Path R A)
  | (es, .inl x) => {(es, x.map Verdict.ok)}
  | (_, .inr _) => 0

def available (w : Known R) : Server R :=
  fun q => match w q with
    | none => 0
    | some a => {.ok a}

private theorem close_prepend (e : Journal.Event R) (rows : Multiset (Explanation R A)) :
    (rows.map (prepend e)).bind close = (rows.bind close).map (Journal.mark e) := by
  rw [Multiset.bind_map, Multiset.map_bind]
  apply Multiset.bind_congr
  rintro ⟨es, z | q⟩ _ <;> simp [prepend, close, Journal.mark]

/-- Selecting every complete leaf and following its parents yields the
ordinary journals with their multiplicities. An unanswered request
is excluded from this observation, including its partial tape. -/
theorem journals (w : Known R) (p : Program Q R A) :
    (save w p).explanations.bind close = Journal.paths (available w) p := by
  induction p with
  | ret | fail => simp [save, explanations, close, Journal.paths]
  | choose p q ip iq =>
    rw [save, explanations, Multiset.add_bind, close_prepend, close_prepend, ip, iq, Journal.paths]
  | ask q k ih =>
    cases h : w q with
    | none => simp [save, explanations, close, Journal.paths, available, h]
    | some a => simp [save, explanations, Journal.paths, available, h, close_prepend, ih]

theorem replay_iff [DecidableEq Q] (w : Known R) (p : Program Q R A)
    (es : Journal.Tape R) (out : Journal.Outcome A) :
    (es, out) ∈ (save w p).explanations.bind close ↔
      Journal.replay p es = some out ∧ ∀ e ∈ es, Journal.supported (available w) e := by
  rw [journals, Journal.exact_replay]

/-- Count vertices in the shared history and slots in the expanded paths.
These counts measure events only. An event's payload may have any size. -/
def events {K : Q → Type} : Saved Q R A K → Nat
  | .fork l r => l.events + r.events + 2
  | .used _ _ _ t => t.events + 1
  | _ => 1

def expanded (rows : Multiset (Explanation R A)) : Nat :=
  (rows.map fun t => t.1.length + 1).sum

private theorem extended_size (e : Journal.Event R) (rows : Multiset (Explanation R A)) :
    expanded (rows.map (prepend e)) = expanded rows + rows.card := by
  induction rows using Multiset.induction_on with
  | empty => simp [expanded]
  | @cons a m ih =>
    simp [expanded, prepend] at ih ⊢
    omega

/-- Each prefix event is copied once per extra descendant when paths
are stored separately. A fork has one such event per outgoing arm. -/
def copies {K : Q → Type} : Saved Q R A K → Nat
  | .fork l r =>
    l.copies + r.copies + (l.explanations.card - 1) + (r.explanations.card - 1)
  | .used _ _ _ t => t.copies + (t.explanations.card - 1)
  | _ => 0

theorem shared_size {K : Q → Type} (t : Saved Q R A K) :
    0 < t.explanations.card ∧ expanded t.explanations = t.events + t.copies := by
  induction t with
  | fork l r il ir =>
    have add (a b : Multiset (Explanation R A)) :
        expanded (a+b) = expanded a + expanded b := by simp [expanded]
    rw [explanations, Multiset.card_add, Multiset.card_map, Multiset.card_map, add,
      extended_size, extended_size, events, copies]
    omega
  | used q k a t ih =>
    rw [explanations, Multiset.card_map, extended_size, events, copies]
    omega
  | _ => simp [explanations, expanded, events, copies]

theorem shared_reply :
    let w : Known (fun _ : Unit => Bool) := fun _ => some true
    let p : Program Unit (fun _ => Bool) Bool :=
      .ask () (fun a => .choose (.ret a) (.ret a))
    let t := save w p
    t.events = 5 ∧ t.copies = 1 ∧ expanded t.explanations = 6 ∧
      (t.explanations.bind close).card = 2 := by
  intro w p t
  rw [(shared_size t).2]
  simp [t, p, w, save, explanations, close, events, copies, prepend]

/-! ## Selecting which continuations to keep

A pending question always retains its continuation. After an answer,
the client may keep only the key, reply and resulting subtree. The
first changed question on a path must have retained its continuation
for direct repair. Later changes on that path do not matter. -/

abbrev Selective (Q : Type) (R : Q → Type) (A : Type) :=
  Saved Q R A (fun q => Option (R q → Program Q R A))

variable (keep : Q → Bool)

def retain : Saved Q R A → Selective Q R A
  | .answer a => .answer a
  | .failed => .failed
  | .fork l h => .fork (retain l) (retain h)
  | .waiting q k => .waiting q k
  | .used q k a t => .used q (if keep q then some k else none) a (retain t)

theorem erase_retain (r : Reads R) (t : Saved Q R A) :
    erase r (retain keep t) = erase r t := by
  induction t generalizing r with
  | fork l h il ih => simp only [retain, erase, il, ih]
  | used _ _ _ _ ih => exact ih _
  | _ => rfl

theorem explanations_retain (t : Saved Q R A) :
    (retain keep t).explanations = t.explanations := by
  induction t <;> simp_all only [retain, explanations]

/-- A decision-theoretic boundary independent of the particular repair
algorithm. For an omitted question with just one possible reply, its
only continuation value can be read back from the subtree. -/
def reconstruct : Selective Q R A → Program Q R A
  | .answer a => .ret a
  | .failed => .fail
  | .fork l h => .choose (reconstruct l) (reconstruct h)
  | .waiting q k | .used q (some k) _ _ => .ask q k
  | .used q none _ next => .ask q (fun _ => reconstruct next)

open Mettapedia.GSLT.Core.NonFactorization in
theorem recover_source_iff (w : Known R) (answer : A) :
    Factors (fun p : Program Q R A => retain keep (save w p)) id ↔
      ∀ q a, w q = some a → keep q = false → ∀ b : R q, a = b := by
  classical
  constructor
  · intro factor q a reached omitted b
    by_contra ne
    let l : Program Q R A := .ask q (fun x => if x = a then .fail else .ret answer)
    let r : Program Q R A := .ask q (fun _ => .fail)
    have equal : l = r := factor.constantOnFibers l r (by simp [l, r, save, reached, retain, omitted])
    have same := (Program.ask.inj equal).2
    have result := congrFun (eq_of_heq same) b
    simp [Ne.symm ne] at result
  · intro unique
    refine ⟨reconstruct, fun p => ?_⟩
    change reconstruct (retain keep (save w p)) = p
    induction p with
    | ret | fail => rfl
    | choose p q ip iq => simp only [save, retain, reconstruct, ip, iq]
    | ask q k ih =>
      cases h : w q with
      | none => simp [save, h, retain, reconstruct]
      | some a =>
        cases e : keep q with
        | true => simp [save, h, retain, e, reconstruct]
        | false =>
          simp only [save, h, retain, e, Bool.false_eq_true, ↓reduceIte, reconstruct, ih]
          exact congrArg (Program.ask q) (funext fun b => congrArg k (unique q a h e b))

end

section

variable (keep : Q → Bool)

/-- Observe the new answers and unanswered questions. A withdrawal
occupies one slot even if the old response produced many leaves.
Reusing a subtree at an omitted call requires a justification such
as the policy in `recover_view_iff`. -/
def view (v : Known R) : Selective Q R A → Multiset (A ⊕ Q)
  | .answer a => {Sum.inl a}
  | .failed => 0
  | .fork l h => view v l + view v h
  | .waiting q k => (run v (.ask q k)).map OpenBag.project
  | .used q k a t =>
    match v q with
    | none => {Sum.inr q}
    | some b =>
      if b = a then view v t else
        match k with
        | none => view v t
        | some f => (run v (f b)).map OpenBag.project

theorem view_save (u v : Known R)
    (changes : ∀ q a b, u q = some a → v q = some b → b ≠ a → keep q = true)
    (p : Program Q R A) :
    view v (retain keep (save u p)) = (run v p).map OpenBag.project := by
  induction p with
  | ret | fail => simp [save, retain, view, run, OpenBag.project]
  | choose p q ip iq => simp [save, retain, view, run, ip, iq]
  | ask q k ih =>
    cases hu : u q with
    | none => simp [save, hu, retain, view]
    | some a =>
      cases hv : v q with
      | none => simp [save, hu, retain, view, hv, run, OpenBag.project]
      | some b =>
        by_cases same : b = a
        · subst b
          simp [save, hu, retain, view, hv, run, ih]
        · simp [save, hu, retain, view, hv, run, same, changes q a b hu hv same]

open Mettapedia.GSLT.Core.NonFactorization in
omit [∀ q, DecidableEq (R q)] in
/-- Independently of the recovery algorithm, the keys whose reply
changes to another value are exactly those every universal policy
must keep. A withdrawn key needs no code for this observation. -/
theorem recover_view_iff (u v : Known R) (answer : A) :
    Factors (fun p : Program Q R A => retain keep (save u p))
      (fun p => (run v p).map OpenBag.project) ↔
      ∀ q a b, u q = some a → v q = some b → b ≠ a → keep q = true := by
  classical
  constructor
  · intro factor q a b reached now ne
    by_contra omitted
    let l : Program Q R A := .ask q (fun x => if x = a then .fail else .ret answer)
    let r : Program Q R A := .ask q (fun _ => .fail)
    have same := factor.constantOnFibers l r (by simp [l, r, save, reached, retain, omitted])
    have count := congrArg Multiset.card same
    simp [l, r, run, now, ne] at count
  · intro changes
    exact ⟨view v, view_save keep u v changes⟩

/-- A missing continuation matters only at a change we actually reach. -/
def sufficient (v : Known R) : Saved Q R A → Prop
  | .fork l h => sufficient v l ∧ sufficient v h
  | .used q _ a t => if v q = some a then sufficient v t else keep q = true
  | _ => True

def tryCut (v : Known R) : Selective Q R A → Option (Selective Q R A)
  | .fork l h => (tryCut v l).bind fun left => (tryCut v h).map (.fork left)
  | .used q k a t =>
    if v q = some a then (tryCut v t).map (.used q k a)
    else k.map (fun f => .waiting q f)
  | t => some t

theorem tryCut_iff (v : Known R) (t : Saved Q R A) (s : Selective Q R A) :
    tryCut v (retain keep t) = some s ↔ sufficient keep v t ∧ s = retain keep (cut v t) := by
  induction t generalizing s with
  | fork l h il ih =>
    simp only [retain, cut, tryCut, sufficient, Option.bind_eq_some_iff, Option.map_eq_some_iff, il, ih]
    constructor
    · rintro ⟨_, ⟨left, rfl⟩, _, ⟨right, rfl⟩, rfl⟩
      exact ⟨⟨left, right⟩, rfl⟩
    · rintro ⟨⟨left, right⟩, rfl⟩
      exact ⟨_, ⟨left, rfl⟩, _, ⟨right, rfl⟩, rfl⟩
  | used q k a next ih =>
    by_cases same : v q = some a
    · simp only [retain, cut, tryCut, sufficient, same, ↓reduceIte,
        Option.map_eq_some_iff, ih]
      constructor
      · rintro ⟨_, ⟨enough, rfl⟩, rfl⟩
        exact ⟨enough, rfl⟩
      · rintro ⟨enough, rfl⟩
        exact ⟨_, ⟨enough, rfl⟩, rfl⟩
    · cases e : keep q <;> simp [retain, cut, tryCut, sufficient, same, e, eq_comm (a := s)]
  | _ => simp [retain, cut, tryCut, sufficient, eq_comm (a := s)]

def proceed (v : Known R) : Selective Q R A → Selective Q R A
  | .fork l h => .fork (proceed v l) (proceed v h)
  | .used q k a t => .used q k a (proceed v t)
  | .waiting q k => retain keep (save v (.ask q k))
  | t => t

omit [∀ q, DecidableEq (R q)] in
theorem proceed_retain (v : Known R) (t : Saved Q R A) :
    proceed keep v (retain keep t) = retain keep (advance v t) := by
  induction t <;> simp_all only [retain, proceed, advance]

/-- After a successful repair the same selection policy can be applied
again. No assumption is made about changes hidden by earlier ones. -/
theorem selective_iff (u v : Known R) (p : Program Q R A) (s : Selective Q R A) :
    (tryCut v (retain keep (save u p))).map (proceed keep v) = some s ↔
      sufficient keep v (save u p) ∧ s = retain keep (save v p) := by
  rw [Option.map_eq_some_iff]
  simp only [tryCut_iff, and_assoc, exists_and_left, exists_eq_left, proceed_retain]
  rw [← repair, repair_save, eq_comm (a := s)]

end

end Saved

#print axioms Saved.source_save
#print axioms Saved.erase_runs
#print axioms Saved.cut_save
#print axioms Saved.maximal
#print axioms Saved.repair_save
#print axioms Saved.repaired_run
#print axioms Saved.through
#print axioms Saved.repair_cost
#print axioms Saved.shared_iff
#print axioms Saved.represents_common
#print axioms Saved.certificate_iff
#print axioms Saved.journals
#print axioms Saved.replay_iff
#print axioms Saved.shared_size
#print axioms Saved.shared_reply
#print axioms Saved.erase_retain
#print axioms Saved.explanations_retain
#print axioms Saved.recover_source_iff
#print axioms Saved.view_save
#print axioms Saved.recover_view_iff
#print axioms Saved.tryCut_iff
#print axioms Saved.selective_iff

#print axioms refines_common_iff
#print axioms Tree.common_iff
#print axioms Runs.fork_worlds
#print axioms Runs.greatest_common
#print axioms different_futures
#print axioms Tree.revision
#print axioms Revises.whole_iff
#print axioms Revises.resume
#print axioms Runs.retained_le
#print axioms equal_answers

end Mettapedia.Languages.MeTTa.Relay.RequestFrontier
