module

public import Mettapedia.Machines.AssignableArguments.Simulation

/-!
# Collections

`Collected c c'` says what a collection may turn the state `c` into. It moves variables and keeps
their order, replaces some by the term that every reader finds there, forgets what no reader
reaches, and drops records. One clause is new with assignments that last: a record has to stay where
the newer of two readers can assign its variable and the older one reads it, even if both find the
same content there (`KeepsRecords`).

* `collected_runs_alike`: after a collection a program goes on as it would have, as long as what it
  stores for good is settled.
* `SameViews.runs_alike_of_undone`: a program that assigns only so that a retry undoes it does not
  need that clause.
* `Sound.after`, `deref_settles`: every state that such a program makes is sound, and following a
  variable ends at a free one or at a term.

No clause can be left out (`Controls.all_needed`), but three ask for more than is needed.

* `no_new_record` also forbids a record of a variable that no reader reaches, which does no harm
  (`Controls.extra_record_harmless`).
* There is one `Image` for all readers. So a variable that one of them finds free is not replaced
  for the others, which find it bound. As long as locations stay, no random program told such a
  replacement apart; that is a test and not a proof.
* `order` speaks of every two variables that stay. A program can ask for the order of two that are
  free (`Controls.swapped_tells`). It can also ask for that of a bound argument, because it can make
  the argument free again (`Controls.bound_argument_tells`). Of the variables that no reader finds
  free or can assign neither the order nor the number matters, as long as each reader finds the same
  terms: two of them may become one. This is proved where a collection could replace them by their
  content first (`runs_alike_of_common`, `Controls.order_asks_for_more`), and in general where no
  alternative is open and no register is in use (`indistinguishable_iff`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.AssignableArguments

universe u

variable {F : Type u}

/-! ## What a collection may do -/

/-- `r'` is `r` with every variable moved to its new place, or replaced by the one term that every
reader finds there. The arguments of a located term are never replaced. -/
inductive Image (stays : ℕ → Prop) (place : ℕ → ℕ) (term : ℕ → Ref F) : Ref F → Ref F → Prop
  | moved {v : ℕ} : stays v → Image stays place term (.var v) (.var (place v))
  | replaced {v : ℕ} {r' : Ref F} : ¬ stays v → Image stays place term (term v) r' →
      Image stays place term (.var v) r'
  | shared {f : F} {args args' : List (Ref F)} : args.length = args'.length →
      (∀ (i : ℕ) (r r' : Ref F), args[i]? = some r → args'[i]? = some r' →
        Image stays place term r r') →
      Image stays place term (.shared f args) (.shared f args')
  | located {f : F} {cells : List ℕ} : (∀ w ∈ cells, stays w) →
      Image stays place term (.located f cells) (.located f (cells.map place))

/-- Each reader finds what it found before, after the moves, and no record is new. The pairs in
`(readers c).zip (readers c')` are the readers of `c`, newest first, each with what it is
in `c'`. -/
structure SameViews (c c' : State F) (stays : ℕ → Prop) (place : ℕ → ℕ) (term : ℕ → Ref F) :
    Prop where
  /-- Of two variables that stay the older one stays the older. So they also remain two. -/
  order : ∀ v w, stays v → stays w → v < w → place v < place w
  inside : ∀ v, stays v → place v < c'.next
  /-- A variable is replaced only if every reader that reaches it finds the same term there. -/
  uniform : ∀ v, ¬ stays v → ∀ a ∈ readers c, Reads a.1 (.var v) → a.1.heap.store v = some (term v)
  registers : List.Forall₂ (fun a a' => List.Forall₂ (Image stays place term) a.1.regs a'.1.regs)
    (readers c) (readers c')
  kept : ∀ k, Option.Rel (Image stays place term) (c.kept k) (c'.kept k)
  /-- Each reader finds in a variable that stays what it found before. -/
  contents : List.Forall₂ (fun a a' => ∀ v, stays v → Reads a.1 (.var v) →
      Option.Rel (Image stays place term) (a.1.heap.store v) (a'.1.heap.store (place v)))
    (readers c) (readers c')
  /-- Every record between the marks of two readers is one that `c` had. -/
  no_new_record : ((readers c).zip (readers c')).Pairwise fun (a, a') (b, b') =>
    ∀ w', Recorded c'.heap.log b'.2 a'.2 w' →
      ∃ w, stays w ∧ place w = w' ∧ Recorded c.heap.log b.2 a.2 w
  marks : (readers c').Pairwise fun a b => b.2 ≤ a.2

/-- Where the newer of two readers can assign a variable that the older one reads, and `c` has a
record of it between their marks, `c'` has one too. -/
def KeepsRecords (c c' : State F) (place : ℕ → ℕ) : Prop :=
  ((readers c).zip (readers c')).Pairwise fun (a, a') (b, b') =>
    ∀ w, Assigns a.1 w → Reads b.1 (.var w) → Recorded c.heap.log b.2 a.2 w →
      Recorded c'.heap.log b'.2 a'.2 (place w)

/-- **What a collection may turn `c` into.** It moves variables, replaces some by their content,
forgets what no reader reaches, and drops records. -/
structure Collected (c c' : State F) (stays : ℕ → Prop) (place : ℕ → ℕ) (term : ℕ → Ref F) : Prop
    extends SameViews c c' stays place term where
  /-- A later assignment that lasts must not come to an alternative that had the old content. -/
  still_recorded : KeepsRecords c c' place

section Collection

variable {c c' : State F} {stays : ℕ → Prop} {place : ℕ → ℕ} {term : ℕ → Ref F} {r r' : Ref F}
  {a a' : State F × ℕ}

/-- The readers of two states in pairs: the computations, then the alternatives. -/
theorem zip_readers (c c' : State F) : (readers c).zip (readers c') =
    ((c, c.heap.log.length), c', c'.heap.log.length) :: (c.live.zip c'.live).map fun e =>
      ((c.alternative e.1, e.1.mark), c'.alternative e.2, e.2.mark) := by
  rw [readers, readers, List.zip_cons_cons, List.zip_map]
  rfl

/-! ## The proof -/

/-- Where a collection puts what it keeps. -/
def collectedMoves (c : State F) (stays : ℕ → Prop) (place : ℕ → ℕ) (term : ℕ → Ref F) :
    Moves F where
  moved v p := v < c.next ∧ stays v ∧ place v = p
  replaced v t := v < c.next ∧ ¬ stays v ∧ term v = t

theorem SameViews.fits (views : SameViews c c' stays place term) :
    (collectedMoves c stays place term).Fits c.next c'.next where
  moved_lt h := h.1
  place_lt h := h.2.2 ▸ views.inside _ h.2.1
  replaced_lt h := h.1
  inserted_lt := False.elim
  one_place h h' := h.2.2.symm.trans h'.2.2
  order h h' lt := h.2.2 ▸ h'.2.2 ▸ views.order _ _ h.2.1 h'.2.1 lt
  exclusive h h' := h'.2.1 h.2.1
  exclusive' _ := id

/-- Of what a reader reads, the image is where the moves send it. -/
theorem SameViews.sends (views : SameViews c c' stays place term) (sound : Sound c)
    (mem : a ∈ readers c) (image : Image stays place term r r') :
    Reads a.1 r → (collectedMoves c stays place term).Sends (fun _ _ => False) r r' := by
  induction image with
  | moved stay => exact fun read => .moved ⟨(sound.reads a mem _ read).1, stay, rfl⟩
  | @replaced v r' left _ ih =>
    exact fun read => .replaced ⟨(sound.reads a mem v read).1, left, rfl⟩
      (ih (read.trans (.bound (views.uniform v left a mem read) .here)))
  | shared len _ ih =>
    exact fun read => .shared len fun i r r' at_i at_i' =>
      ih i r r' at_i at_i' (read.trans (.part (List.mem_of_getElem? at_i) .here))
  | @located f cells stay =>
    intro read
    refine .located (List.length_map _).symm fun i w p at_i at_i' => ?_
    have mem_w := List.mem_of_getElem? at_i
    rw [List.getElem?_map, at_i] at at_i'
    exact ⟨(sound.reads a mem w (read.trans (.cell mem_w .here))).1, stay w mem_w,
      Option.some.inj at_i'⟩

/-- One reader before and after. -/
theorem SameViews.agrees (views : SameViews c c' stays place term) (sound : Sound c)
    {follow : Follow} (reached : follow ≠ .all) (mem : (a, a') ∈ (readers c).zip (readers c')) :
    Agrees (collectedMoves c stays place term) (fun _ _ => False) follow c.next c.kept
      a.1.heap.store a'.1.heap.store a.1.regs a'.1.regs (fun v => Reads a.1 (.var v))
      (Assigns a.1) := by
  have old := (List.of_mem_zip mem).1
  refine ⟨sound.region reached old, ?_, ?_, fun _ _ => False.elim, ?_⟩
  · rintro v _ read ⟨_, stay, rfl⟩
    have rel := List.forall₂_zip views.contents mem v stay read
    generalize found : a.1.heap.store v = s at rel
    generalize a'.1.heap.store (place v) = s' at rel ⊢
    cases rel with
    | some image => exact .some (views.sends sound old image (read.trans (.bound found .here)))
    | none => exact .none
  · rintro v _ read ⟨_, left, rfl⟩
    exact views.uniform v left a old read
  · obtain ⟨len, images⟩ := List.forall₂_iff_zip.1 (List.forall₂_zip views.registers mem)
    exact List.forall₂_iff_zip.2 ⟨len, fun {r _} at_r => views.sends sound old (images at_r)
      (.inl ⟨r, (List.of_mem_zip at_r).1, .here⟩)⟩

/-- Every argument that a reader can assign stays. -/
theorem SameViews.stays_of_assigns (views : SameViews c c' stays place term) (sound : Sound c)
    (mem : (a, a') ∈ (readers c).zip (readers c')) {w : ℕ} (assigns : Assigns a.1 w) :
    stays w := by
  have old := (List.of_mem_zip mem).1
  have agrees := views.agrees sound (follow := .none) nofun mem
  obtain ⟨f, cells, at_w, read⟩ := assigns
  obtain ⟨t', sends⟩ : ∃ t',
      (collectedMoves c stays place term).Sends (fun _ _ => False) (.located f cells) t' := by
    rcases read with ⟨r, at_r, reaches⟩ | ⟨k, r, found, reaches⟩
    · obtain ⟨len, sends⟩ := forall₂_iff_getElem?.1 agrees.registers
      obtain ⟨j, at_j⟩ := List.mem_iff_getElem?.1 at_r
      obtain ⟨r', at_j'⟩ := getElem?_partner len at_j
      exact (agrees.reaches reaches (agrees.within r at_r)
        (sends j r r' at_j at_j')).imp fun _ => And.right
    · have read : Reads a.1 r := .inr ⟨k, r, found, .here⟩
      have rel := views.kept k
      rw [← readers_kept old, found] at rel
      generalize c'.kept k = s' at rel
      cases rel with
      | some image =>
        exact (agrees.reaches reaches read.within
          (views.sends sound old image read)).imp fun _ => And.right
  cases sends.meets with
  | inserted no => exact no.elim
  | heads heads => cases heads with
    | plain bare => exact bare.elim
    | located len moved =>
      obtain ⟨i, at_i⟩ := List.mem_iff_getElem?.1 at_w
      obtain ⟨p, at_i'⟩ := getElem?_partner len at_i
      exact (moved i w p at_i at_i').2.1

/-- Two readers before and after. -/
theorem SameViews.keeps (views : SameViews c c' stays place term) (sound : Sound c)
    {follow : Follow} (reached : follow ≠ .all)
    (records : follow = .assigned → KeepsRecords c c' place) :
    ((readers c).zip (readers c')).Pairwise fun (a, a') (b, b') =>
      Keeps (collectedMoves c stays place term) follow c.heap.log c'.heap.log a.2 a'.2 b.2 b'.2
        (Assigns a.1) fun v => Reads b.1 (.var v) := by
  have len := views.registers.length_eq
  have marks : ((readers c).zip (readers c')).Pairwise fun a b => b.1.2 ≤ a.1.2 :=
    List.pairwise_map.1 (by rw [List.map_fst_zip (Nat.le_of_eq len)]; exact sound.marks)
  have marks' : ((readers c).zip (readers c')).Pairwise fun a b => b.2.2 ≤ a.2.2 :=
    List.pairwise_map.1 (by rw [List.map_snd_zip (Nat.le_of_eq len.symm)]; exact views.marks)
  have still : ((readers c).zip (readers c')).Pairwise fun a b => ∀ w,
      follow.asks (Assigns a.1.1 w) (Reads b.1.1 (.var w)) →
      Recorded c.heap.log b.1.2 a.1.2 w → stays w ∧ Recorded c'.heap.log b.2.2 a.2.2 (place w) := by
    cases follow with
    | all => exact (reached rfl).elim
    | none => exact List.pairwise_of_forall fun _ _ _ asks => asks.elim
    | assigned =>
      exact (records rfl).imp_of_mem fun mem _ kept w asks recorded =>
        ⟨views.stays_of_assigns sound mem asks.1, kept w asks.1 asks.2 recorded⟩
  refine (views.no_new_record.and (still.and (marks.and marks'))).imp_of_mem
    fun _ mem ⟨no_new, still, le, le'⟩ => ⟨fun p between => ?_, fun v asks between => ?_, le, le'⟩
  · obtain ⟨w, stay, rfl, recorded⟩ := no_new p between
    exact ⟨w, ⟨recorded.lt sound.logged (List.of_mem_zip mem).1, stay, rfl⟩, recorded⟩
  · obtain ⟨stay, recorded⟩ := still v asks between
    exact ⟨place v, ⟨between.lt sound.logged (List.of_mem_zip mem).1, stay, rfl⟩, recorded⟩

/-- **A collection gives a state that runs alike.** -/
theorem SameViews.sim (views : SameViews c c' stays place term) (sound : Sound c) {follow : Follow}
    (reached : follow ≠ .all) (records : follow = .assigned → KeepsRecords c c' place) :
    Sim (collectedMoves c stays place term) (fun _ _ => False) follow c c'
      (fun v => Reads c (.var v)) (Assigns c) ((c.live.zip c'.live).map fun e =>
        ⟨e.1, e.2, fun v => Reads (c.alternative e.1) (.var v), Assigns (c.alternative e.1)⟩) := by
  have len : c.live.length = c'.live.length := by
    simpa [readers] using views.registers.length_eq
  have keeps := views.keeps sound reached records
  have agrees : ∀ p ∈ (readers c).zip (readers c'), Agrees (collectedMoves c stays place term)
      (fun _ _ => False) follow c.next c.kept p.1.1.heap.store p.2.1.heap.store p.1.1.regs p.2.1.regs
      (fun v => Reads p.1.1 (.var v)) (Assigns p.1.1) := fun _ => views.agrees sound reached
  rw [zip_readers] at keeps agrees
  obtain ⟨newest, older⟩ := List.pairwise_cons.1 keeps
  obtain ⟨now, later⟩ := List.forall_mem_cons.1 agrees
  refine ⟨?_, ?_, views.fits, fun k => ?_, now,
    List.forall_mem_map.2 fun e mem => later _ (List.mem_map_of_mem mem),
    List.forall_mem_map.2 fun e mem => newest _ (List.mem_map_of_mem mem),
    List.pairwise_map.2 (List.pairwise_map.1 older),
    List.forall_mem_map.2 fun e mem => sound.logged e.1 (List.of_mem_zip mem).1⟩
  · rw [List.map_map]
    exact (List.map_fst_zip (Nat.le_of_eq len)).symm
  · rw [List.map_map]
    exact (List.map_snd_zip (Nat.le_of_eq len.symm)).symm
  · have rel := views.kept k
    generalize at_k : c.kept k = s at rel
    generalize c'.kept k = s' at rel
    cases rel with
    | some image =>
      exact .some (views.sends sound (List.mem_cons_self (a := (c, c.heap.log.length))) image
        (.inr ⟨k, _, at_k, .here⟩))
    | none => exact .none

/-! ## What follows -/

/-- **From a sound state every program that stores for good only what is settled goes on as it would
have**, whether a retry undoes its assignments or not. -/
theorem Collected.runs_alike (collected : Collected c c' stays place term) (sound : Sound c)
    (ops : List (Op F)) (settled : StoresSettled c ops) : outs c ops = outs c' ops :=
  ((collected.sim sound (follow := .assigned) nofun fun _ => collected.still_recorded).run_same
    nofun settled nofun).1

/-- **Two sound states that can be collected to one state run alike**, for every program that stores
for good only what is settled in both. So the order of two variables does not matter where a
collection could replace both by their content first: where every reader finds the same term in each
of them, and neither is the argument of a term with locations. -/
theorem runs_alike_of_common {d : State F} {stays' : ℕ → Prop} {place' : ℕ → ℕ} {term' : ℕ → Ref F}
    (left : Collected c d stays place term) (right : Collected c' d stays' place' term')
    (sound : Sound c) (sound' : Sound c') (ops : List (Op F)) (settled : StoresSettled c ops)
    (settled' : StoresSettled c' ops) : outs c ops = outs c' ops :=
  (left.runs_alike sound ops settled).trans (right.runs_alike sound' ops settled').symm

/-- **Programs that assign only so that a retry undoes it need no record for this**: it is enough
that each reader finds what it found, and that no record is new. What such a program keeps has to be
settled all the same. -/
theorem SameViews.runs_alike_of_undone (views : SameViews c c' stays place term) (sound : Sound c)
    (ops : List (Op F)) (settled : StoresSettled c ops)
    (undone : ∀ op ∈ ops, ∀ x i y, op ≠ .assign false x i y) : outs c ops = outs c' ops :=
  ((views.sim sound (follow := .none) nofun nofun).run_same nofun settled fun _ => undone).1

/-- The collected state is sound again, whatever it holds that nobody reads. -/
theorem SameViews.sound_after (views : SameViews c c' stays place term) (sound : Sound c) :
    Sound c' :=
  (views.sim sound (follow := .none) nofun nofun).sound_after nofun

/-- What the program stores for good is settled after the collection as well. -/
theorem Collected.settled_after (collected : Collected c c' stays place term) (sound : Sound c)
    {ops : List (Op F)} (settled : StoresSettled c ops) : StoresSettled c' ops := by
  intro first op rest split x stores
  obtain ⟨_, _, _, _, _, _, sim⟩ :=
    (collected.sim sound (follow := .assigned) nofun fun _ => collected.still_recorded).run_same
      nofun (ops := first) (StoresSettled.left (split ▸ settled)) nofun
  exact sim.settled_after (sim.ends nofun).registers (settled first op rest split x stores)

/-! ## When no variable is moved -/

theorem image_self {n : ℕ} {assigns : ℕ → Prop} (inside : r.Within (· < n) assigns) :
    Image (· < n) id term r r := by
  induction inside with
  | var lt => exact .moved lt
  | shared _ ih =>
    refine .shared rfl fun i r r' at_i at_i' => ?_
    obtain rfl := Option.some.inj (at_i.symm.trans at_i')
    exact ih r (List.mem_of_getElem? at_i)
  | @located f cells parts =>
    have image := Image.located (term := term) (place := id) (f := f) fun w mem => (parts w mem).1
    rwa [List.map_id] at image

/-- When no variable is moved, it is enough that each reader finds the same in what it reads, that
it reads only what is still allocated, and that every record was there before and is of a variable
that is still allocated. -/
theorem sameViews_of_same (next : ∀ a ∈ readers c, ∀ v, Reads a.1 (.var v) → v < c'.next)
    (kept : c'.kept = c.kept)
    (same : List.Forall₂ (fun a a' => a'.1.regs = a.1.regs ∧ ∀ v, Reads a.1 (.var v) →
      a'.1.heap.store v = a.1.heap.store v) (readers c) (readers c'))
    (records : ((readers c).zip (readers c')).Pairwise fun (a, a') (b, b') =>
      ∀ w, Recorded c'.heap.log b'.2 a'.2 w → w < c'.next ∧ Recorded c.heap.log b.2 a.2 w)
    (marks : (readers c').Pairwise fun a b => b.2 ≤ a.2) (term : ℕ → Ref F) :
    SameViews c c' (· < c'.next) id term := by
  have image : ∀ a ∈ readers c, ∀ {r : Ref F}, Reads a.1 r → Image (· < c'.next) id term r r :=
    fun a mem _ read => image_self (read.within.mono (next a mem) fun _ _ h => h)
  obtain ⟨len, same⟩ := List.forall₂_iff_zip.1 same
  refine ⟨fun _ _ _ _ lt => lt, fun _ lt => lt,
    fun v out a mem read => (out (next a mem v read)).elim, ?_, fun k => ?_, ?_,
    records.imp fun records w recorded =>
      ⟨w, (records w recorded).1, rfl, (records w recorded).2⟩, marks⟩
  · refine List.forall₂_iff_zip.2 ⟨len, fun {a a'} mem => ?_⟩
    rw [(same mem).1]
    exact List.forall₂_same.2 fun r at_r =>
      image a (List.of_mem_zip mem).1 (.inl ⟨r, at_r, .here⟩)
  · rw [kept]
    cases found : c.kept k with
    | none => exact .none
    | some r =>
      exact .some (image (c, c.heap.log.length) List.mem_cons_self (.inr ⟨k, r, found, .here⟩))
  · refine List.forall₂_iff_zip.2 ⟨len, fun {a a'} mem v _ read => ?_⟩
    rw [show a'.1.heap.store (id v) = a.1.heap.store v from (same mem).2 v read]
    cases found : a.1.heap.store v with
    | none => exact .none
    | some r => exact .some (image a (List.of_mem_zip mem).1 (read.trans (.bound found .here)))

/-- Two states that differ only in the frontier, and in contents that no reader reads: the second
frontier may lie anywhere above what is read and what is recorded. -/
theorem collected_of_frontier (sound : Sound c)
    (read : ∀ a ∈ readers c, ∀ v, Reads a.1 (.var v) → v < c'.next)
    (recorded : ∀ e ∈ c.live, ∀ record ∈ c.heap.log.drop e.mark, record.1 < c'.next)
    (store : ∀ a ∈ readers c, ∀ v, Reads a.1 (.var v) → c'.heap.store v = c.heap.store v)
    (log : c'.heap.log = c.heap.log) (regs : c'.regs = c.regs) (kept : c'.kept = c.kept)
    (live : c'.live = c.live) (term : ℕ → Ref F) : Collected c c' (· < c'.next) id term := by
  have pairs : List.Forall₂ (fun a a' => a'.2 = a.2 ∧ a'.1.regs = a.1.regs ∧
      ∀ v, Reads a.1 (.var v) → a'.1.heap.store v = a.1.heap.store v) (readers c) (readers c') := by
    obtain ⟨now, later⟩ := List.forall_mem_cons.1 store
    rw [readers, readers, live]
    refine .cons ⟨congrArg List.length log, regs, now⟩ ?_
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun e mem => ⟨rfl, rfl, fun v read =>
      seen_congr_at log (later _ (List.mem_map_of_mem mem) v read)⟩
  obtain ⟨len, same⟩ := List.forall₂_iff_zip.1 pairs
  have marks : ((readers c').map (·.2)).Pairwise fun m n => n ≤ m := by
    have marks : ((readers c).map (·.2)).Pairwise fun m n => n ≤ m :=
      List.pairwise_map.2 sound.marks
    simpa only [readers, List.map_cons, List.map_map, log, live, Function.comp_def] using marks
  have above : ∀ {a a' b b' : State F × ℕ}, (a, a') ∈ (readers c).zip (readers c') →
      (b, b') ∈ (readers c).zip (readers c') → ∀ w, Recorded c'.heap.log b'.2 a'.2 w ↔
        Recorded c.heap.log b.2 a.2 w := fun mem mem' w => by
    rw [(same mem).1, (same mem').1, log]
  refine ⟨sameViews_of_same read kept (List.forall₂_iff_zip.2 ⟨len, fun mem => (same mem).2⟩) ?_
    (List.pairwise_map.1 marks) term, ?_⟩
  · exact List.pairwise_of_forall_mem_list fun _ mem _ mem' w found =>
      have found := (above mem mem' w).1 found
      ⟨found.lt recorded (List.of_mem_zip mem').1, found⟩
  · exact List.pairwise_of_forall_mem_list fun _ mem _ mem' w _ _ => (above mem mem' w).2

/-- A state is a collection of itself. -/
theorem collected_self (sound : Sound c) (term : ℕ → Ref F) :
    Collected c c (· < c.next) id term :=
  collected_of_frontier sound (fun a mem v read => (sound.reads a mem v read).1) sound.logged
    (fun _ _ _ _ => rfl) rfl rfl rfl rfl term

/-- A state is sound after every run in which what is stored for good is settled. -/
theorem Sound.after (sound : Sound c) {ops : List (Op F)} (settled : StoresSettled c ops) :
    Sound (after c ops) :=
  have self := collected_self sound Ref.var
  have ⟨_, _, _, _, _, _, sim⟩ :=
    (self.sim sound (follow := .assigned) nofun fun _ => self.still_recorded).run_same nofun settled
      nofun
  sim.sound nofun

/-- So following ends in each state of a run in which what is stored for good is settled. -/
theorem Sound.followingEnds (sound : Sound c) {ops : List (Op F)} (settled : StoresSettled c ops) :
    FollowingEnds c ops := by
  rintro first ⟨rest, rfl⟩
  exact (sound.after settled.left).leads

end Collection

/-- **In the region following ends all through the run.** -/
theorem followingEnds_of_settled (ops : List (Op F)) (settled : StoresSettled {} ops) :
    FollowingEnds {} ops := Sound.empty.followingEnds settled

/-- **In the region the bound on the steps of `deref` is never what stops it**: it ends at a free
variable or at a term. -/
theorem deref_settles (ops : List (Op F)) (settled : StoresSettled {} ops) (r : Ref F) (v : ℕ)
    (mem : r ∈ (after {} ops).regs) (ends : (after {} ops).deref r = .var v) :
    (after {} ops).heap.store v = none := by
  obtain ⟨⟨l, path⟩, _⟩ := (Sound.empty.after settled).deref (.inl ⟨r, mem, .here⟩)
  rw [ends] at path
  exact path.free_end

/-- **After a collection every program in the region goes on as it would have**, assignments to old
locations included, whether a retry undoes them or not. -/
theorem collected_runs_alike (before ops : List (Op F)) (c' : State F) (stays : ℕ → Prop)
    (place : ℕ → ℕ) (term : ℕ → Ref F) (settled : StoresSettled {} (before ++ ops))
    (collected : Collected (after {} before) c' stays place term) :
    outs (after {} before) ops = outs c' ops :=
  collected.runs_alike (Sound.empty.after settled.left) ops settled.right

end Mettapedia.Machines.AssignableArguments
