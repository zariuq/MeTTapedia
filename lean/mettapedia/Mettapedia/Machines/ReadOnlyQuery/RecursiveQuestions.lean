module

public import Mettapedia.Machines.ReadOnlyQuery
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic

/-!
# Questions that ask further questions, with and without remembered answers

A question is answered by a program that reads the world and may ask further questions; each reply selects what the
program does next.  The type of an expression is such a question (it asks for the types of the parts), and so are a
normal form, an equality of types and a proof search with one answer.

`Gives body w p a rs qs` says that the program `p` answers `a` in the world `w`, having made the reads `rs`, those of
the further questions included, and having asked the questions `qs`, listed once for every time they are asked.  It
has a finite derivation, so a question that comes back to itself has no answer.  Every function that answers each
question as its program does agrees with these answers (`Gives.solution`), and a run whose replies are such answers
gives such an answer (`Gives.of_run`).

**With a store.**  `Runs` is the same computation with a store of answers.  A question that the store knows is not
run again; its answer comes with the reads that were made for it.

* From a right store the answers and the reads are the same with the store as without it (`runs_iff`), and the store
  that is left is right again (`Runs.right`).  The store may forget entries at any time (`Right.forget`).
* What is run with the store is a sublist of what is run without it (`Runs.sublist`), and no kept question is run
  twice (`Runs.once`).  If everything is kept, the number of questions run from an empty store is exactly the number
  of *different* questions asked (`Runs.cost`).
* An evaluator that stops when its depth is used up leaves a right store as well (`evaluate_right`): the finished
  parts of an unfinished question are kept, the question itself is not.

**When an answer stays right.**  An answer stays right in another world exactly as far as its reads go: if the reads
made for it, those of the further questions included, give the same values there, the whole computation is the same
(`Gives.transport`).  Hence

* filling in an unknown spoils only the answers that looked at it (`Gives.of_unread`): "is this unknown still open?"
  is itself a read;
* a store that keeps only answers whose reads lie in a stable part of the world needs one stamp for that part and no
  reads (`Right.of_stable`).

**Questions in progress.**  An evaluator may give a stand-in reply to a question that is in progress.  An answer for
which no stand-in was used is the real one, whatever was in progress, and only such answers may be stored
(`Guarded.sound`).  With a stand-in the answer depends on who asked (`Examples.stand_in_depends_on_the_caller`).

`RevisionedQueryWork` counts the same for questions that ask no further ones.  The counts are of questions run;
looking up a question and comparing keys is not counted.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ReadOnlyQuery.Recursive

universe u v w

variable {K : Type u} {V : Type v} {Q : Type w}

/-! ## Without a store -/

section Without

variable (body : Q → Program (K ⊕ Q) V V)

/-- The program answers `a` in the world, with the reads `rs` and after asking the questions `qs`. -/
inductive Gives (world : K → V) : Program (K ⊕ Q) V V → V → Reads K V → List Q → Prop
  | pure (a : V) : Gives world (.pure a) a [] []
  | read {k : K} {next : V → Program (K ⊕ Q) V V} {a : V} {rs : Reads K V} {qs : List Q}
      (rest : Gives world (next (world k)) a rs qs) :
      Gives world (.read (.inl k) next) a ((k, world k) :: rs) qs
  | ask {q : Q} {next : V → Program (K ⊕ Q) V V} {v a : V} {rs rs' : Reads K V} {qs qs' : List Q}
      (reply : Gives world (body q) v rs qs) (rest : Gives world (next v) a rs' qs') :
      Gives world (.read (.inr q) next) a (rs ++ rs') (q :: (qs ++ qs'))

variable {body} {world : K → V} {p : Program (K ⊕ Q) V V} {a : V} {rs : Reads K V} {qs : List Q}

/-- There is one answer at most, reached in one way. -/
theorem Gives.unique (first : Gives body world p a rs qs) :
    ∀ {a' : V} {rs' : Reads K V} {qs' : List Q}, Gives body world p a' rs' qs' → a = a' ∧ rs = rs' ∧ qs = qs' := by
  induction first with
  | pure a => intro a' rs' qs' second; cases second; exact ⟨rfl, rfl, rfl⟩
  | read _ ih =>
      intro a' rs' qs' second
      cases second with
      | read rest => obtain ⟨rfl, rfl, rfl⟩ := ih rest; exact ⟨rfl, rfl, rfl⟩
  | ask _ _ ihReply ihRest =>
      intro a' rs' qs' second
      cases second with
      | ask reply rest =>
          obtain ⟨rfl, rfl, rfl⟩ := ihReply reply
          obtain ⟨rfl, rfl, rfl⟩ := ihRest rest
          exact ⟨rfl, rfl, rfl⟩

theorem Gives.agrees (gives : Gives body world p a rs qs) : Agrees world rs := by
  induction gives with
  | pure => simp [Agrees]
  | read _ ih =>
      intro r member
      rcases List.mem_cons.mp member with rfl | member
      · rfl
      · exact ih r member
  | ask _ _ ihReply ihRest => exact (agrees_append world _ _).mpr ⟨ihReply, ihRest⟩

/-- In a world in which the reads give the same values, the whole computation is the same. -/
theorem Gives.transport {later : K → V} (gives : Gives body world p a rs qs) (same : Agrees later rs) :
    Gives body later p a rs qs := by
  induction gives with
  | pure a => exact .pure a
  | @read k next a rs qs _ ih =>
      have here : later k = world k := same (k, world k) List.mem_cons_self
      have rest := ih fun r member => same r (List.mem_cons_of_mem _ member)
      rw [← here] at rest ⊢
      exact .read rest
  | ask _ _ ihReply ihRest =>
      obtain ⟨sameReply, sameRest⟩ := (agrees_append later _ _).mp same
      exact .ask (ihReply sameReply) (ihRest sameRest)

/-- What was not looked at may change: filling in an unknown spoils only the answers that read it. -/
theorem Gives.of_unread [DecidableEq K] (gives : Gives body world p a rs qs) {k : K} (unread : ∀ r ∈ rs, r.1 ≠ k)
    (value : V) : Gives body (Function.update world k value) p a rs qs :=
  gives.transport fun r member => by
    rw [Function.update_of_ne (unread r member)]
    exact gives.agrees r member

/-- A function that answers every question as the question's own program does agrees with every answer. -/
theorem Gives.solution (gives : Gives body world p a rs qs) {f : K ⊕ Q → V} (looks : ∀ k, f (.inl k) = world k)
    (solves : ∀ q, f (.inr q) = (run f (body q)).answer) : (run f p).answer = a := by
  induction gives with
  | pure => rfl
  | read _ ih => simpa only [run, looks] using ih
  | ask _ _ ihReply ihRest => simpa only [run, solves, ihReply] using ihRest

/-- If the replies that a run received are the answers of the questions asked, then the run gives its answer.
Replies to other questions do not matter. -/
theorem Gives.of_run {f : K ⊕ Q → V} (looks : ∀ k, f (.inl k) = world k) : ∀ p : Program (K ⊕ Q) V V,
    (∀ q v, (.inr q, v) ∈ (run f p).reads → ∃ rs qs, Gives body world (body q) v rs qs) →
      ∃ rs qs, Gives body world p (run f p).answer rs qs
  | .pure a, _ => ⟨[], [], .pure a⟩
  | .read (.inl k) next, answers => by
      obtain ⟨rs, qs, gives⟩ := of_run looks (next (f (.inl k))) fun q v member =>
        answers q v (List.mem_cons_of_mem _ member)
      rw [looks k] at gives
      refine ⟨(k, world k) :: rs, qs, ?_⟩
      simp only [run, looks k]
      exact .read gives
  | .read (.inr q) next, answers => by
      obtain ⟨rs, qs, reply⟩ := answers q (f (.inr q)) List.mem_cons_self
      obtain ⟨rs', qs', gives⟩ := of_run looks (next (f (.inr q))) fun q v member =>
        answers q v (List.mem_cons_of_mem _ member)
      exact ⟨_, _, .ask reply gives⟩

/-- Each question that was asked has an answer of its own, for which fewer questions were asked. -/
theorem Gives.asked (gives : Gives body world p a rs qs) :
    ∀ q ∈ qs, ∃ v rs' qs', Gives body world (body q) v rs' qs' ∧ qs'.length < qs.length ∧ qs' ⊆ qs := by
  induction gives with
  | pure => simp
  | read _ ih => exact ih
  | @ask q next v a rs rs' qs qs' reply rest ihReply ihRest =>
      intro r member
      rcases List.mem_cons.mp member with rfl | member
      · refine ⟨v, rs, qs, reply, by simp only [List.length_cons, List.length_append]; omega, ?_⟩
        exact fun x found => List.mem_cons_of_mem _ (List.mem_append_left _ found)
      · rcases List.mem_append.mp member with member | member
        · obtain ⟨v', rs₁, qs₁, gives, shorter, inside⟩ := ihReply r member
          refine ⟨v', rs₁, qs₁, gives, by simp only [List.length_cons, List.length_append]; omega, ?_⟩
          exact fun x found => List.mem_cons_of_mem _ (List.mem_append_left _ (inside found))
        · obtain ⟨v', rs₁, qs₁, gives, shorter, inside⟩ := ihRest r member
          refine ⟨v', rs₁, qs₁, gives, by simp only [List.length_cons, List.length_append]; omega, ?_⟩
          exact fun x found => List.mem_cons_of_mem _ (List.mem_append_right _ (inside found))

/-- A question that has an answer does not come back to itself. -/
theorem Gives.not_self {q : Q} (gives : Gives body world (body q) a rs qs) : q ∉ qs := by
  intro member
  obtain ⟨_, _, _, again, shorter, _⟩ := gives.asked q member
  obtain ⟨_, _, rfl⟩ := gives.unique again
  exact lt_irrefl _ shorter

end Without

/-! ## With a store -/

/-- For each question that is remembered, its answer and the reads that were made for it. -/
abbrev Store (K : Type u) (V : Type v) (Q : Type w) := Q → Option (V × Reads K V)

/-- Every entry is what the question gives in the world. -/
def Right (body : Q → Program (K ⊕ Q) V V) (world : K → V) (s : Store K V Q) : Prop :=
  ∀ q v rs, s q = some (v, rs) → ∃ qs, Gives body world (body q) v rs qs

section Rightness

variable {body : Q → Program (K ⊕ Q) V V} {world later : K → V} {s : Store K V Q}

theorem right_empty : Right body world (fun _ => none) := by
  intro q v rs found
  exact absurd found (by simp)

/-- A store may forget what it likes. -/
theorem Right.forget (right : Right body world s) {t : Store K V Q} (less : ∀ q e, t q = some e → s q = some e) :
    Right body world t :=
  fun q v rs found => right q v rs (less q _ found)

/-- The entries whose reads give the same values in a later world are right there. -/
theorem Right.unchanged (right : Right body world s)
    (same : ∀ q v rs, s q = some (v, rs) → Agrees later rs) : Right body later s := fun q v rs found =>
  let ⟨qs, gives⟩ := right q v rs found
  ⟨qs, gives.transport (same q v rs found)⟩

/-- If only the stable part of the world was read for the entries, it is enough that this part is unchanged. -/
theorem Right.of_stable (right : Right body world s) {stable : K → Prop}
    (kept : ∀ q v rs, s q = some (v, rs) → ∀ r ∈ rs, stable r.1) (same : ∀ k, stable k → later k = world k) :
    Right body later s :=
  right.unchanged fun q v rs found r member => by
    obtain ⟨_, gives⟩ := right q v rs found
    exact (same r.1 (kept q v rs found r member)).trans (gives.agrees r member)

/-- What is left of a store after its entries have been compared with a later world. -/
def compared [DecidableEq V] (later : K → V) (s : Store K V Q) : Store K V Q :=
  fun q => (s q).filter fun e => checkReads later e.2

theorem Right.compared [DecidableEq V] (right : Right body world s) (later : K → V) :
    Right body later (compared later s) := by
  intro q v rs found
  obtain ⟨found, same⟩ := Option.filter_eq_some_iff.mp found
  obtain ⟨qs, gives⟩ := right q v rs found
  exact ⟨qs, gives.transport ((checkReads_iff later rs).mp same)⟩

end Rightness

/-- The answer is stored if its reads are of the kind that is kept. -/
def record [DecidableEq Q] (keep : Reads K V → Bool) (s : Store K V Q) (q : Q) (e : V × Reads K V) : Store K V Q :=
  if keep e.2 then Function.update s q (some e) else s

section With

variable [DecidableEq Q] (body : Q → Program (K ⊕ Q) V V) (keep : Reads K V → Bool)

/-- The program answers `a` with the reads `rs`, turns the store `s` into another one, and runs the bodies of the
listed questions. -/
inductive Runs (world : K → V) : Store K V Q → Program (K ⊕ Q) V V → V → Reads K V → Store K V Q → List Q → Prop
  | pure (s : Store K V Q) (a : V) : Runs world s (.pure a) a [] s []
  | read {s s' : Store K V Q} {k : K} {next : V → Program (K ⊕ Q) V V} {a : V} {rs : Reads K V} {ran : List Q}
      (rest : Runs world s (next (world k)) a rs s' ran) :
      Runs world s (.read (.inl k) next) a ((k, world k) :: rs) s' ran
  | known {s s' : Store K V Q} {q : Q} {next : V → Program (K ⊕ Q) V V} {v a : V} {rs rs' : Reads K V}
      {ran : List Q} (found : s q = some (v, rs)) (rest : Runs world s (next v) a rs' s' ran) :
      Runs world s (.read (.inr q) next) a (rs ++ rs') s' ran
  | new {s s₁ s₂ : Store K V Q} {q : Q} {next : V → Program (K ⊕ Q) V V} {v a : V} {rs rs' : Reads K V}
      {ran ran' : List Q} (absent : s q = none) (reply : Runs world s (body q) v rs s₁ ran)
      (rest : Runs world (record keep s₁ q (v, rs)) (next v) a rs' s₂ ran') :
      Runs world s (.read (.inr q) next) a (rs ++ rs') s₂ (q :: (ran ++ ran'))

variable {body keep} {world : K → V} {s s' : Store K V Q} {p : Program (K ⊕ Q) V V} {a : V} {rs : Reads K V}
  {ran : List Q}

theorem Right.record (right : Right body world s) {q : Q} {v : V} {rs : Reads K V} {qs : List Q}
    (gives : Gives body world (body q) v rs qs) : Right body world (record keep s q (v, rs)) := by
  unfold Recursive.record
  split
  · intro q' v' rs' found
    by_cases same : q' = q
    · subst same
      rw [Function.update_self, Option.some.injEq, Prod.mk.injEq] at found
      obtain ⟨rfl, rfl⟩ := found
      exact ⟨qs, gives⟩
    · rw [Function.update_of_ne same] at found
      exact right q' v' rs' found
  · exact right

/-- With a right store the program gives what it gives without one, runs no more than without one, and leaves a
right store. -/
theorem Runs.sound (runs : Runs body keep world s p a rs s' ran) (right : Right body world s) :
    ∃ qs, Gives body world p a rs qs ∧ ran.Sublist qs ∧ Right body world s' := by
  induction runs with
  | pure s a => exact ⟨[], .pure a, .slnil, right⟩
  | read _ ih =>
      obtain ⟨qs, gives, less, right⟩ := ih right
      exact ⟨qs, .read gives, less, right⟩
  | @known s s' q next v a rs rs' ran found _ ih =>
      obtain ⟨qs, reply⟩ := right q v rs found
      obtain ⟨qs', gives, less, right⟩ := ih right
      exact ⟨q :: (qs ++ qs'), .ask reply gives, (less.trans (List.sublist_append_right qs qs')).cons q, right⟩
  | new _ _ _ ihReply ihRest =>
      obtain ⟨qs, reply, lessReply, right⟩ := ihReply right
      obtain ⟨qs', gives, lessRest, right⟩ := ihRest (right.record reply)
      exact ⟨_, .ask reply gives, (lessReply.append lessRest).cons_cons _, right⟩

theorem Runs.right (runs : Runs body keep world s p a rs s' ran) (right : Right body world s) :
    Right body world s' :=
  (runs.sound right).choose_spec.2.2

/-- What is run with the store is a sublist of what is run without it. -/
theorem Runs.sublist (runs : Runs body keep world s p a rs s' ran) (right : Right body world s) {qs : List Q}
    (gives : Gives body world p a rs qs) : ran.Sublist qs := by
  obtain ⟨_, again, less, _⟩ := runs.sound right
  obtain ⟨_, _, rfl⟩ := gives.unique again
  exact less

theorem Gives.runs {qs : List Q} (gives : Gives body world p a rs qs) :
    ∀ {s : Store K V Q}, Right body world s → ∃ s' ran, Runs body keep world s p a rs s' ran := by
  induction gives with
  | pure a => exact fun {s} _ => ⟨s, [], .pure s a⟩
  | read _ ih =>
      intro s right
      obtain ⟨s', ran, runs⟩ := ih right
      exact ⟨s', ran, .read runs⟩
  | @ask q next v a rs rs' qs qs' reply rest ihReply ihRest =>
      intro s right
      match found : s q with
      | some (v', rs₁) =>
          obtain ⟨_, known⟩ := right q v' rs₁ found
          obtain ⟨rfl, rfl, _⟩ := reply.unique known
          obtain ⟨s', ran, runs⟩ := ihRest right
          exact ⟨s', ran, .known found runs⟩
      | none =>
          obtain ⟨s₁, ran, runs⟩ := ihReply right
          obtain ⟨s₂, ran', runs'⟩ := ihRest ((runs.right right).record reply)
          exact ⟨s₂, _, .new found runs runs'⟩

/-- **From a right store, the answer and the reads are the same with the store as without it.** -/
theorem runs_iff (right : Right body world s) :
    (∃ s' ran, Runs body keep world s p a rs s' ran) ↔ ∃ qs, Gives body world p a rs qs :=
  ⟨fun ⟨_, _, runs⟩ => let ⟨qs, gives, _⟩ := runs.sound right; ⟨qs, gives⟩, fun ⟨_, gives⟩ => gives.runs right⟩

/-! ## The number of questions run -/

theorem record_known {q q' : Q} {e : V × Reads K V} (known : s q' ≠ none) : record keep s q e q' ≠ none := by
  unfold record
  split
  · by_cases same : q' = q
    · subst same; simp
    · rwa [Function.update_of_ne same]
  · exact known

/-- A question that the store knows is not run, and the store goes on knowing it. -/
theorem Runs.known_stays (runs : Runs body keep world s p a rs s' ran) {q : Q} (known : s q ≠ none) :
    s' q ≠ none ∧ q ∉ ran := by
  induction runs with
  | pure => exact ⟨known, by simp⟩
  | read _ ih => exact ih known
  | known _ _ ih => exact ih known
  | @new s s₁ s₂ q' next v a rs rs' ran ran' absent _ _ ihReply ihRest =>
      obtain ⟨knownReply, notReply⟩ := ihReply known
      obtain ⟨knownRest, notRest⟩ := ihRest (record_known knownReply)
      refine ⟨knownRest, ?_⟩
      have different : q ≠ q' := by rintro rfl; exact known absent
      simp [different, notReply, notRest]

/-- The question has an answer whose reads are of the kind that is kept. -/
def Kept (body : Q → Program (K ⊕ Q) V V) (keep : Reads K V → Bool) (world : K → V) (q : Q) : Prop :=
  ∃ v rs qs, Gives body world (body q) v rs qs ∧ keep rs = true

theorem Runs.stored (runs : Runs body keep world s p a rs s' ran) (right : Right body world s) {q : Q}
    (kept : Kept body keep world q) (member : q ∈ ran) : s' q ≠ none := by
  induction runs with
  | pure => simp at member
  | read _ ih => exact ih right member
  | known _ _ ih => exact ih right member
  | @new s s₁ s₂ q' next v a rs rs' ran ran' _ reply rest ihReply ihRest =>
      obtain ⟨_, gives, _, rightReply⟩ := reply.sound right
      rcases List.mem_cons.mp member with rfl | member
      · refine (rest.known_stays ?_).1
        obtain ⟨_, _, _, again, kept⟩ := kept
        obtain ⟨_, rfl, _⟩ := again.unique gives
        simp [record, kept]
      · rcases List.mem_append.mp member with member | member
        · exact (rest.known_stays (record_known (ihReply right member))).1
        · exact ihRest (rightReply.record gives) member

/-- **No kept question is run twice.** -/
theorem Runs.once (runs : Runs body keep world s p a rs s' ran) (right : Right body world s) {q : Q}
    (kept : Kept body keep world q) : ran.count q ≤ 1 := by
  induction runs with
  | pure => simp
  | read _ ih => exact ih right
  | known _ _ ih => exact ih right
  | @new s s₁ s₂ q' next v a rs rs' ran ran' _ reply rest ihReply ihRest =>
      obtain ⟨qs, gives, less, rightReply⟩ := reply.sound right
      have first := ihReply right
      have second := ihRest (rightReply.record gives)
      by_cases same : q = q'
      · subst same
        have notReply : q ∉ ran := fun member => gives.not_self (less.subset member)
        have notRest : q ∉ ran' := by
          refine (rest.known_stays ?_).2
          obtain ⟨_, _, _, again, kept⟩ := kept
          obtain ⟨_, rfl, _⟩ := again.unique gives
          simp [record, kept]
        rw [List.count_cons_self, List.count_append, List.count_eq_zero_of_not_mem notReply,
          List.count_eq_zero_of_not_mem notRest]
      · rw [List.count_cons_of_ne (Ne.symm same), List.count_append]
        by_cases member : q ∈ ran
        · have notRest : q ∉ ran' :=
            (rest.known_stays (record_known (reply.stored right kept member))).2
          rw [List.count_eq_zero_of_not_mem notRest]
          exact first
        · rw [List.count_eq_zero_of_not_mem member, Nat.zero_add]
          exact second

/-- With every question that it knows, the store knows those that were asked for it. -/
def Closed (body : Q → Program (K ⊕ Q) V V) (world : K → V) (s : Store K V Q) : Prop :=
  ∀ q v rs qs, s q = some (v, rs) → Gives body world (body q) v rs qs → ∀ r ∈ qs, s r ≠ none

omit [DecidableEq Q] in
theorem closed_empty : Closed body world (fun _ => none) := by
  intro q v rs qs found
  exact absurd found (by simp)

/-- If everything is kept, the store knows in the end all that was asked. -/
theorem Runs.asked_known (runs : Runs body (fun _ => true) world s p a rs s' ran) (right : Right body world s)
    (closed : Closed body world s) {qs : List Q} (gives : Gives body world p a rs qs) :
    Closed body world s' ∧ ∀ q ∈ qs, s' q ≠ none := by
  induction runs generalizing qs with
  | pure => cases gives; exact ⟨closed, by simp⟩
  | read _ ih => cases gives with | read rest => exact ih right closed rest
  | @known s s' q next v a rs rs' ran found rest ih =>
      obtain ⟨_, knownGives⟩ := right q v rs found
      generalize whole : rs ++ rs' = all at gives
      cases gives with
      | ask reply rest' =>
          obtain ⟨rfl, rfl, rfl⟩ := reply.unique knownGives
          obtain rfl := List.append_cancel_left whole
          obtain ⟨closed', known'⟩ := ih right closed rest'
          refine ⟨closed', fun r member => ?_⟩
          rcases List.mem_cons.mp member with rfl | member
          · exact (rest.known_stays (by simp [found])).1
          · rcases List.mem_append.mp member with member | member
            · exact (rest.known_stays (closed q _ _ _ found reply r member)).1
            · exact known' r member
  | @new s s₁ s₂ q next v a rs rs' ran ran' absent reply rest ihReply ihRest =>
      obtain ⟨qs₁, replyGives, _, rightReply⟩ := reply.sound right
      generalize whole : rs ++ rs' = all at gives
      cases gives with
      | @ask _ _ v₁ _ rs₁ _ _ _ reply' rest' =>
          obtain ⟨rfl, rfl, rfl⟩ := reply'.unique replyGives
          obtain rfl := List.append_cancel_left whole
          obtain ⟨closed₁, known₁⟩ := ihReply right closed reply'
          have closedNew : Closed body world (record (fun _ => true) s₁ q (v₁, rs₁)) := by
            intro q' v' rs₂ qs₂ found gives' r member
            refine record_known ?_
            by_cases same : q' = q
            · subst same
              simp only [record, ite_true, Function.update_self, Option.some.injEq, Prod.mk.injEq] at found
              obtain ⟨rfl, rfl⟩ := found
              obtain ⟨_, _, rfl⟩ := gives'.unique reply'
              exact known₁ r member
            · simp only [record, ite_true, Function.update_of_ne same] at found
              exact closed₁ q' v' rs₂ qs₂ found gives' r member
          obtain ⟨closed₂, known₂⟩ := ihRest (rightReply.record reply') closedNew rest'
          refine ⟨closed₂, fun r member => ?_⟩
          rcases List.mem_cons.mp member with rfl | member
          · exact (rest.known_stays (by simp [record])).1
          · rcases List.mem_append.mp member with member | member
            · exact (rest.known_stays (record_known (known₁ r member))).1
            · exact known₂ r member

/-- What the store knows in the end, it knew before or it was run. -/
theorem Runs.known_or_run (runs : Runs body keep world s p a rs s' ran) {q : Q} (known : s' q ≠ none) :
    s q ≠ none ∨ q ∈ ran := by
  induction runs with
  | pure => exact .inl known
  | read _ ih => exact ih known
  | known _ _ ih => exact ih known
  | @new s s₁ s₂ q' next v a rs rs' ran ran' _ _ _ ihReply ihRest =>
      by_cases same : q = q'
      · exact .inr (same ▸ List.mem_cons_self)
      · rcases ihRest known with known | member
        · have before : s₁ q ≠ none := by
            unfold record at known
            split at known
            · rwa [Function.update_of_ne same] at known
            · exact known
          exact (ihReply before).imp_right fun member =>
            List.mem_cons_of_mem _ (List.mem_append_left _ member)
        · exact .inr (List.mem_cons_of_mem _ (List.mem_append_right _ member))

/-- **If everything is kept, the questions run from an empty store are the different questions asked.**  Without a
store `qs.length` questions are run. -/
theorem Runs.cost (runs : Runs body (fun _ => true) world (fun _ => none) p a rs s' ran) {qs : List Q}
    (gives : Gives body world p a rs qs) : ran.Nodup ∧ ran.toFinset = qs.toFinset ∧ ran.length = qs.toFinset.card := by
  have less := runs.sublist right_empty gives
  have once : ran.Nodup := List.nodup_iff_count_le_one.mpr fun q => by
    by_cases member : q ∈ ran
    · obtain ⟨v, rs', qs', gives', _⟩ := gives.asked q (less.subset member)
      exact runs.once right_empty ⟨v, rs', qs', gives', rfl⟩
    · simp [List.count_eq_zero_of_not_mem member]
  have same : ran.toFinset = qs.toFinset := by
    ext q
    simp only [List.mem_toFinset]
    refine ⟨fun member => less.subset member, fun member => ?_⟩
    exact (runs.known_or_run ((runs.asked_known right_empty closed_empty gives).2 q member)).resolve_left (by simp)
  exact ⟨once, same, by rw [← same, List.toFinset_card_of_nodup once]⟩

/-! ## An evaluator with a bound on its depth -/

/-- Evaluation with a store, to a bounded depth.  If the depth does not suffice there is no answer, and what was
finished stays in the store. -/
def evaluate (body : Q → Program (K ⊕ Q) V V) (keep : Reads K V → Bool) (world : K → V) :
    ℕ → Program (K ⊕ Q) V V → Store K V Q → Option (V × Reads K V) × Store K V Q
  | _, .pure a, s => (some (a, []), s)
  | 0, .read _ _, s => (none, s)
  | n + 1, .read (.inl k) next, s =>
      let rest := evaluate body keep world n (next (world k)) s
      (rest.1.map fun e => (e.1, (k, world k) :: e.2), rest.2)
  | n + 1, .read (.inr q) next, s =>
      match s q with
      | some known =>
          let rest := evaluate body keep world n (next known.1) s
          (rest.1.map fun e => (e.1, known.2 ++ e.2), rest.2)
      | none =>
          let reply := evaluate body keep world n (body q) s
          match reply.1 with
          | none => (none, reply.2)
          | some new =>
              let rest := evaluate body keep world n (next new.1) (record keep reply.2 q new)
              (rest.1.map fun e => (e.1, new.2 ++ e.2), rest.2)

theorem evaluate_runs {n : ℕ} : ∀ {p : Program (K ⊕ Q) V V} {s s' : Store K V Q} {a : V} {rs : Reads K V},
    evaluate body keep world n p s = (some (a, rs), s') → ∃ ran, Runs body keep world s p a rs s' ran := by
  induction n with
  | zero =>
      intro p s s' a rs found
      cases p with
      | pure b =>
          simp only [evaluate, Prod.mk.injEq, Option.some.injEq] at found
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := found
          exact ⟨[], .pure _ _⟩
      | read k next => simp [evaluate] at found
  | succ n ih =>
      intro p s s' a rs found
      match p with
      | .pure b =>
          simp only [evaluate, Prod.mk.injEq, Option.some.injEq] at found
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := found
          exact ⟨[], .pure _ _⟩
      | .read (.inl k) next =>
          simp only [evaluate, Prod.mk.injEq, Option.map_eq_some_iff] at found
          obtain ⟨⟨⟨b, rs'⟩, answered, rfl, rfl⟩, rfl⟩ := found
          obtain ⟨ran, runs⟩ := ih (Prod.ext answered rfl)
          exact ⟨ran, .read runs⟩
      | .read (.inr q) next =>
          match known : s q with
          | some (v, rs₁) =>
              simp only [evaluate, known, Prod.mk.injEq, Option.map_eq_some_iff] at found
              obtain ⟨⟨⟨b, rs'⟩, answered, rfl, rfl⟩, rfl⟩ := found
              obtain ⟨ran, runs⟩ := ih (Prod.ext answered rfl)
              exact ⟨ran, .known known runs⟩
          | none =>
              match replied : (evaluate body keep world n (body q) s).1 with
              | none => simp [evaluate, known, replied] at found
              | some (v, rs₁) =>
                  simp only [evaluate, known, replied, Prod.mk.injEq, Option.map_eq_some_iff] at found
                  obtain ⟨⟨⟨b, rs'⟩, answered, rfl, rfl⟩, rfl⟩ := found
                  obtain ⟨ran, reply⟩ := ih (Prod.ext replied rfl)
                  obtain ⟨ran', runs⟩ := ih (Prod.ext answered rfl)
                  exact ⟨_, .new known reply runs⟩

/-- **The store is right afterwards, also when the depth did not suffice.** -/
theorem evaluate_right {n : ℕ} : ∀ {p : Program (K ⊕ Q) V V} {s : Store K V Q}, Right body world s →
    Right body world (evaluate body keep world n p s).2 := by
  induction n with
  | zero => intro p s right; cases p <;> exact right
  | succ n ih =>
      intro p s right
      match p with
      | .pure b => exact right
      | .read (.inl k) next => exact ih right
      | .read (.inr q) next =>
          match known : s q with
          | some (v, rs₁) => simp only [evaluate, known]; exact ih right
          | none =>
              match replied : (evaluate body keep world n (body q) s).1 with
              | none => simp only [evaluate, known, replied]; exact ih right
              | some (v, rs₁) =>
                  simp only [evaluate, known, replied]
                  obtain ⟨ran, reply⟩ := evaluate_runs (Prod.ext replied rfl)
                  obtain ⟨qs, gives, _⟩ := reply.sound right
                  exact ih ((ih right).record gives)

/-- With enough depth the evaluator finds every answer. -/
theorem Runs.evaluate (runs : Runs body keep world s p a rs s' ran) :
    ∃ n, ∀ m, n ≤ m → evaluate body keep world m p s = (some (a, rs), s') := by
  induction runs with
  | pure s a => exact ⟨0, fun m _ => by cases m <;> rfl⟩
  | read _ ih =>
      obtain ⟨n, enough⟩ := ih
      refine ⟨n + 1, fun m le => ?_⟩
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      simp [Recursive.evaluate, enough m (by omega)]
  | known found _ ih =>
      obtain ⟨n, enough⟩ := ih
      refine ⟨n + 1, fun m le => ?_⟩
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      simp [Recursive.evaluate, found, enough m (by omega)]
  | new absent _ _ ihReply ihRest =>
      obtain ⟨n, enough⟩ := ihReply
      obtain ⟨n', enough'⟩ := ihRest
      refine ⟨max n n' + 1, fun m le => ?_⟩
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      simp [Recursive.evaluate, absent, enough m (by omega), enough' m (by omega)]

end With

/-! ## Questions in progress -/

section InProgress

variable [DecidableEq Q] (body : Q → Program (K ⊕ Q) V V) (keep : Reads K V → Bool) (stand : Q → V)

/-- Evaluation with a store that knows which questions are in progress and gives a stand-in reply to one of them.
The last argument says whether the answer was found without a stand-in, and only such answers are stored. -/
inductive Guarded (world : K → V) :
    List Q → Store K V Q → Program (K ⊕ Q) V V → V → Reads K V → Store K V Q → Bool → Prop
  | pure (active : List Q) (s : Store K V Q) (a : V) : Guarded world active s (.pure a) a [] s true
  | read {active : List Q} {s s' : Store K V Q} {k : K} {next : V → Program (K ⊕ Q) V V} {a : V} {rs : Reads K V}
      {clean : Bool} (rest : Guarded world active s (next (world k)) a rs s' clean) :
      Guarded world active s (.read (.inl k) next) a ((k, world k) :: rs) s' clean
  | known {active : List Q} {s s' : Store K V Q} {q : Q} {next : V → Program (K ⊕ Q) V V} {v a : V}
      {rs rs' : Reads K V} {clean : Bool} (found : s q = some (v, rs))
      (rest : Guarded world active s (next v) a rs' s' clean) :
      Guarded world active s (.read (.inr q) next) a (rs ++ rs') s' clean
  | new {active : List Q} {s s₁ s₂ : Store K V Q} {q : Q} {next : V → Program (K ⊕ Q) V V} {v a : V}
      {rs rs' : Reads K V} {clean clean' : Bool} (absent : s q = none) (idle : q ∉ active)
      (reply : Guarded world (q :: active) s (body q) v rs s₁ clean)
      (rest : Guarded world active (if clean then record keep s₁ q (v, rs) else s₁) (next v) a rs' s₂ clean') :
      Guarded world active s (.read (.inr q) next) a (rs ++ rs') s₂ (clean && clean')
  | again {active : List Q} {s s' : Store K V Q} {q : Q} {next : V → Program (K ⊕ Q) V V} {a : V}
      {rs : Reads K V} {clean : Bool} (absent : s q = none) (member : q ∈ active)
      (rest : Guarded world active s (next (stand q)) a rs s' clean) :
      Guarded world active s (.read (.inr q) next) a rs s' false

variable {body keep stand} {world : K → V} {active : List Q} {s s' : Store K V Q} {p : Program (K ⊕ Q) V V} {a : V}
  {rs : Reads K V} {clean : Bool}

/-- **The store stays right, and an answer found without a stand-in is the real one**, whatever was in progress. -/
theorem Guarded.sound (guarded : Guarded body keep stand world active s p a rs s' clean) (right : Right body world s) :
    Right body world s' ∧ (clean = true → ∃ qs, Gives body world p a rs qs) := by
  induction guarded with
  | pure _ _ a => exact ⟨right, fun _ => ⟨[], .pure a⟩⟩
  | read _ ih => exact ⟨(ih right).1, fun clean => let ⟨qs, gives⟩ := (ih right).2 clean; ⟨qs, .read gives⟩⟩
  | @known active s s' q next v a rs rs' clean found _ ih =>
      obtain ⟨_, reply⟩ := right q v rs found
      exact ⟨(ih right).1, fun clean => let ⟨_, gives⟩ := (ih right).2 clean; ⟨_, .ask reply gives⟩⟩
  | @new active s s₁ s₂ q next v a rs rs' clean clean' _ _ _ _ ihReply ihRest =>
      obtain ⟨rightReply, reply⟩ := ihReply right
      have next : Right body world (if clean then record keep s₁ q (v, rs) else s₁) := by
        split
        · next isClean => exact let ⟨_, gives⟩ := reply isClean; rightReply.record gives
        · exact rightReply
      refine ⟨(ihRest next).1, fun both => ?_⟩
      obtain ⟨cleanReply, cleanRest⟩ := Bool.and_eq_true_iff.mp both
      obtain ⟨_, gives⟩ := reply cleanReply
      obtain ⟨_, gives'⟩ := (ihRest next).2 cleanRest
      exact ⟨_, .ask gives gives'⟩
  | again _ _ _ ih => exact ⟨(ih right).1, fun clean => absurd clean (by simp)⟩

/-- An answer that needs none of the questions in progress is found without a stand-in. -/
theorem Gives.guarded {qs : List Q} (gives : Gives body world p a rs qs) :
    ∀ {active : List Q} {s : Store K V Q}, (∀ q ∈ qs, q ∉ active) → Right body world s →
      ∃ s', Guarded body keep stand world active s p a rs s' true := by
  induction gives with
  | pure a => exact fun {active s} _ _ => ⟨s, .pure active s a⟩
  | read _ ih => exact fun apart right => let ⟨s', guarded⟩ := ih apart right; ⟨s', .read guarded⟩
  | @ask q next v a rs rs' qs qs' reply _ ihReply ihRest =>
      intro active s apart right
      have apartRest : ∀ r ∈ qs', r ∉ active := fun r member =>
        apart r (List.mem_cons_of_mem _ (List.mem_append_right _ member))
      match found : s q with
      | some (v', rs₁) =>
          obtain ⟨_, known⟩ := right q v' rs₁ found
          obtain ⟨rfl, rfl, _⟩ := reply.unique known
          obtain ⟨s', guarded⟩ := ihRest apartRest right
          exact ⟨s', .known found guarded⟩
      | none =>
          obtain ⟨s₁, guarded⟩ := ihReply (active := q :: active) (s := s) (fun r member => by
            rw [List.mem_cons, not_or]
            exact ⟨fun same => reply.not_self (same ▸ member),
              apart r (List.mem_cons_of_mem _ (List.mem_append_left _ member))⟩) right
          obtain ⟨s₂, guarded'⟩ := ihRest apartRest (((guarded.sound right).1).record reply)
          exact ⟨s₂, .new (clean := true) (clean' := true) found (apart q List.mem_cons_self) guarded guarded'⟩

end InProgress

/-! ## Examples -/

namespace Examples

/-- Nothing is read. -/
abbrev nothing {V : Type} : Empty → V := Empty.elim

/-- A question about the number `n + 1` asks for `n`, as the type of `S n` asks for the type of `n`. -/
def chain : ℕ → Program (Empty ⊕ ℕ) ℕ ℕ
  | 0 => .pure 0
  | n + 1 => .read (.inr n) fun v => .pure (v + 1)

/-- Someone asks about `n` and then about each of its parts, as an evaluator does that types every value it passes. -/
def parts : ℕ → Program (Empty ⊕ ℕ) ℕ ℕ
  | 0 => .read (.inr 0) .pure
  | n + 1 => .read (.inr (n + 1)) fun _ => parts n

theorem chain_gives (n : ℕ) :
    ∃ qs, Gives chain nothing (chain n) n [] qs ∧ qs.length = n ∧ qs.toFinset = Finset.range n := by
  induction n with
  | zero => exact ⟨[], .pure 0, rfl, rfl⟩
  | succ n ih =>
      obtain ⟨qs, gives, long, same⟩ := ih
      refine ⟨n :: (qs ++ []), .ask (rs := []) (rs' := []) gives (.pure _), by simp [long], ?_⟩
      rw [List.append_nil, List.toFinset_cons, same, Finset.range_add_one]

theorem parts_gives (n : ℕ) : ∃ qs, Gives chain nothing (parts n) 0 [] qs ∧ 2 * qs.length = (n + 1) * (n + 2) ∧
    qs.toFinset = Finset.range (n + 1) := by
  induction n with
  | zero => exact ⟨[0], .ask (rs := []) (rs' := []) (qs := []) (qs' := []) (.pure 0) (.pure 0), rfl, rfl⟩
  | succ n ih =>
      obtain ⟨qs, gives, long, same⟩ := ih
      obtain ⟨qs', gives', long', same'⟩ := chain_gives (n + 1)
      refine ⟨(n + 1) :: (qs' ++ qs), .ask (rs := []) (rs' := []) gives' gives, ?_, ?_⟩
      · rw [List.length_cons, List.length_append, long']
        linarith
      · rw [List.toFinset_cons, List.toFinset_append, same, same', Finset.union_self]
        exact Finset.range_add_one.symm

/-- Without a store `(n + 1) (n + 2) / 2` questions are run, with a store `n + 1`. -/
theorem parts_cost (n : ℕ) {s : Store Empty ℕ ℕ} {ran : List ℕ}
    (runs : Runs chain (fun _ => true) nothing (fun _ => none) (parts n) 0 [] s ran) : ran.length = n + 1 := by
  obtain ⟨qs, gives, _, same⟩ := parts_gives n
  rw [(runs.cost gives).2.2, same, Finset.card_range]

/-- The two parts of a node are the same, as in a shared tree. -/
def twice : ℕ → Program (Empty ⊕ ℕ) ℕ ℕ
  | 0 => .pure 1
  | n + 1 => .read (.inr n) fun v => .read (.inr n) fun v' => .pure (v + v')

theorem twice_gives (n : ℕ) : ∃ qs, Gives twice nothing (twice n) (2 ^ n) [] qs ∧ qs.length + 2 = 2 ^ (n + 1) ∧
    qs.toFinset = Finset.range n := by
  induction n with
  | zero => exact ⟨[], .pure 1, rfl, rfl⟩
  | succ n ih =>
      obtain ⟨qs, gives, long, same⟩ := ih
      have rest : Gives twice nothing (.read (.inr n) fun v' => .pure (2 ^ n + v')) (2 ^ n + 2 ^ n) []
          (n :: (qs ++ [])) := .ask (rs := []) (rs' := []) gives (.pure _)
      refine ⟨n :: (qs ++ (n :: (qs ++ []))), ?_, ?_, ?_⟩
      · rw [pow_succ, mul_two]
        exact .ask (rs := []) (rs' := []) gives rest
      · simp only [List.length_cons, List.length_append, List.length_nil, pow_succ] at long ⊢
        omega
      · simp only [List.toFinset_cons, List.toFinset_append, List.append_nil, same, Finset.range_add_one]
        ext x
        simp

/-- Without a store `2 ^ (n + 1) - 2` questions are run, with a store `n`. -/
theorem twice_cost (n : ℕ) {s : Store Empty ℕ ℕ} {ran : List ℕ}
    (runs : Runs twice (fun _ => true) nothing (fun _ => none) (twice n) (2 ^ n) [] s ran) : ran.length = n := by
  obtain ⟨qs, gives, _, same⟩ := twice_gives n
  rw [(runs.cost gives).2.2, same, Finset.card_range]

/-- With too little depth there is no answer; `0` or "none" would be wrong. -/
theorem too_shallow : (evaluate chain (fun _ => true) nothing 3 (chain 5) fun _ => none).1 = none ∧
    (evaluate chain (fun _ => true) nothing 6 (chain 5) fun _ => none).1 = some (5, []) :=
  ⟨rfl, rfl⟩

/-- A question that looks at an unknown: `none` says that it is open. -/
def looks : Unit → Program (Unit ⊕ Unit) (Option ℕ) (Option ℕ) :=
  fun _ => .read (.inl ()) fun | none => .pure (some 0) | some v => .pure (some v)

/-- **An answer that was found while an unknown was open is wrong once the unknown is filled in**; its reads show
this, and comparing them removes the entry. -/
theorem open_unknown {s : Store Unit (Option ℕ) Unit} {ran : List Unit}
    (runs : Runs looks (fun _ => true) (fun _ => none) (fun _ => none) (.read (.inr ()) .pure) (some 0)
      [((), none)] s ran) :
    ¬ Right looks (fun _ => some 5) s ∧ compared (fun _ => some 5) s () = none := by
  have right := runs.right right_empty
  have gives : Gives looks (fun _ => none) (.read (.inr ()) .pure) (some 0) [((), none)] [()] :=
    .ask (rs := [((), none)]) (rs' := []) (qs := []) (qs' := []) (.read (.pure _)) (.pure _)
  have known := (runs.asked_known right_empty closed_empty gives).2 () (by simp)
  match found : s () with
  | none => exact absurd found known
  | some (v, rs) =>
      obtain ⟨_, first⟩ := right () v rs found
      obtain ⟨rfl, rfl, _⟩ := first.unique (.read (.pure _) : Gives looks (fun _ => none) (looks ()) (some 0) _ [])
      refine ⟨fun wrong => ?_, by simp [compared, found, checkReads]⟩
      obtain ⟨_, second⟩ := wrong () _ _ found
      have := (second.unique (.read (.pure _) : Gives looks (fun _ => some 5) (looks ()) (some 5) _ [])).1
      simp at this

/-- Two questions that ask for each other; the second one says the opposite. -/
def eachOther : Bool → Program (Empty ⊕ Bool) Bool Bool
  | true => .read (.inr false) .pure
  | false => .read (.inr true) fun v => .pure (!v)

/-- They have no answer. -/
theorem eachOther_no_answer {v : Bool} {rs : Reads Empty Bool} {qs : List Bool} :
    ¬ Gives eachOther nothing (eachOther true) v rs qs := by
  intro gives
  have again := gives.not_self
  cases gives with
  | ask reply rest =>
      cases reply with
      | ask reply' rest' => exact again (by simp)

/-- **With a stand-in reply the answer depends on who asked**: the first question answers `true` when it alone is in
progress, and `false` when the second one has asked it. -/
theorem stand_in_depends_on_the_caller :
    Guarded eachOther (fun _ => true) (fun _ => false) nothing [true] (fun _ => none) (eachOther true) true []
      (fun _ => none) false ∧
    Guarded eachOther (fun _ => true) (fun _ => false) nothing [true, false] (fun _ => none) (eachOther true) false []
      (fun _ => none) false := by
  refine ⟨?_, .again rfl (by simp) (.pure _ _ _)⟩
  exact .new (rs := []) (rs' := []) (clean := false) (clean' := true) rfl (by simp)
    (.again rfl (by simp) (.pure _ _ _)) (.pure _ _ _)

end Examples

end Mettapedia.Machines.ReadOnlyQuery.Recursive
