module

public import Mettapedia.GSLT.Dynamics.ResumptionSearch
public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.ProgramPaths
public import Mathlib.Data.Finset.Sort

/-!
# What the answers of a search rest on

A request can have several replies at a store: a region holds several atoms, a function has several
equations. A search asks for the list of all of them (`StoreHandler.Listing`) and tries them in
their order. So a search is itself a program, its requests are answered by whole regions, and what
its result rests on is the rule of its own path. There are three ways to use what it found.

* **All answers.** The list of all answers rests on the whole search, with every region that was
  listed (`Listing.mem_answers`, `StoreHandler.replay_of_readOnly`). That there is *no* answer is
  the case of the empty list (`Listing.absent_iff`).
* **Some answer.** One answer, chosen freely among those there are, rests on its own path alone,
  whatever became of the others (`StoreHandler.runs_iff_offered`). Of a region it keeps the one
  occurrence that it chose.
* **The first answer** (`StoreHandler.First`). It rests on its own path, and on this, that every
  alternative tried before it still comes to nothing. This is exact: the search finds the answer on
  this path at a store exactly under these two conditions (`Listing.search_iff`,
  `StoreHandler.first_iff`). The second one is again a matter of whole regions, those listed by the
  search through that alternative (`Listing.absent_iff`).

Everything that the search read until it stopped is enough for the first answer
(`Listing.first_of_everything_read`), and may be more than it needs: an alternative can come to
nothing for another reason, and an occurrence that is tried later is no matter. Where the
alternatives before it can never have an answer, being the first asks no more than being some answer
(`StoreHandler.first_iff_runs`); in particular where they came to nothing without reading
(`Listing.comes_to_nothing_everywhere`).

## Alternatives in order

The alternatives of a search can end it: a path comes to a cut, and what would have been tried later
is left out. So an answer rests on its own path, and on this, that no path tried before it comes to
a cut (`Listing.mem_inOrder`, `Listing.uncut_iff`). An alternative that can have no cut is no matter
for the later ones. Of the others it is enough that a search which found no cut would read the same
(`Listing.mem_inOrder_of_loans`). The cuts of its own alternative count too, before the answer: the
path of an answer can still be good, and there is an earlier one that leads to a cut
(`Controls.own_cut_matters`). Several constructs are instances. They differ in what is a cut:

* one answer only: every answer is one;
* a clause with a cut: the first answer of the goals before it, also for the later clauses;
* a condition with a default: the first answer of the condition;
* errors that are caught: an alternative that raises (`caught_iff`). The answers before the error
  stay, and the error is the last one.

Some answer is the case without cuts.

## Alternatives that write

These theorems are about programs that only read. If the alternatives write, then what they wrote
stays, a later alternative is tried at the store that the earlier ones have left, and the search
rests on all its steps in their order. That is `StoreHandler.replay` for the program of the search.
One of its answers, found on a path among the steps of the other alternatives, rests on this path
by `StoreHandler.existsUnique_run_iff`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits

open Mettapedia.GSLT.Dynamics.ResumptionAlgebra

universe u v w x y z

variable {O : Type u} [DecidableEq O] {L : Type v} {Q : Type w} {R : Q → Type x} {A : Type y}
  {B : Type z}

namespace StoreHandler

variable (H : StoreHandler O L R)

/-- The replies that a request can have at a store. -/
def Offered (store : Finset O) (q : Q) (r : R q) : Prop :=
  H.allow q r ∧ Enabled H.label store (H.step q r)

omit [DecidableEq O] in
/-- On all its paths the program only reads. -/
def OnlyReads (p : Computation Q R A) : Prop :=
  ∀ xs a, Authorized H.allow p xs a → ∀ e ∈ xs, (H.step e.1 e.2).ReadOnly

/-- A bound on the requests of a program is enough to know that it only reads. -/
theorem onlyReads_of_within {bound : Q → Grade}
    (bounded : ∀ q r, H.allow q r → (H.step q r).grade ≤ bound q) {p : Computation Q R A}
    (within : Within bound .reads p) : H.OnlyReads p := fun _ _ found e member =>
  Commit.grade_le_reads_iff.mp
    ((bounded _ _ (found.2 e member)).trans (within.request found.1 e member))

variable {H} {store other : Finset O} {p : Computation Q R A} {xs : Transcript R} {a : A}

omit [DecidableEq O] in
theorem OnlyReads.recorded (reads : H.OnlyReads p) : H.OnlyReads (recorded p) := by
  rintro ys ⟨xs, a⟩ ⟨records, allowed⟩
  obtain ⟨rfl, found⟩ := records_recorded.mp records
  exact reads ys a ⟨found, allowed⟩

/-- **Some answer.** At one store a program that only reads has the answer `a` on the path `xs`
exactly when each reply on the path can be had there. -/
theorem runs_iff_offered (reads : H.OnlyReads p) :
    H.Runs store p xs a ↔ Authorized (H.Offered store) p xs a := by
  constructor
  · intro run
    obtain ⟨_, enabled⟩ := (H.runs_iff_of_readOnly (reads xs a run.authorized)).mp run
    exact ⟨run.authorized.1, fun e member => ⟨run.authorized.2 e member, enabled e member⟩⟩
  · rintro ⟨records, offered⟩
    have found : Authorized H.allow p xs a := ⟨records, fun e member => (offered e member).1⟩
    exact (H.runs_iff_of_readOnly (reads xs a found)).mpr
      ⟨found, fun e member => (offered e member).2⟩

/-- **The first answer**: an answer on the path `xs`, while no path that branches off earlier has an
answer. -/
def First (H : StoreHandler O L R) (earlier : ∀ q, R q → R q → Prop) (store : Finset O)
    (p : Computation Q R A) (xs : Transcript R) (a : A) : Prop :=
  H.Runs store p xs a ∧ ∀ ys b, Before earlier ys xs → ¬ H.Runs store p ys b

variable {earlier : ∀ q, R q → R q → Prop}

/-- **What the first answer rests on**: the rule of its own path is enabled, and every alternative
that is tried before it comes to nothing. Without the second condition this is what it rests on as
some answer. -/
theorem first_iff (reads : H.OnlyReads p) (found : Authorized H.allow p xs a) :
    H.First earlier store p xs a ↔ Enabled H.label store (H.rule xs) ∧
      ∀ ys b, Before earlier ys xs → ¬ H.Runs store p ys b := by
  have own := reads xs a found
  rw [First, H.runs_iff_of_readOnly own, H.enabled_rule_iff_of_readOnly own, and_iff_right found]

/-- The conditions for the first answer, request by request: the reply can be had, what follows it
has its first answer on the rest of the path, and what follows an earlier reply has none. -/
theorem first_perform {q : Q} {k : R q → Computation Q R A} {r : R q} :
    H.First earlier store (perform q k) (⟨q, r⟩ :: xs) a ↔
      H.Offered store q r ∧ H.First earlier (fire store (H.step q r)) (k r) xs a ∧
        ∀ s, earlier q s r → H.Offered store q s →
          ∀ ys b, ¬ H.Runs (fire store (H.step q s)) (k s) ys b := by
  simp only [First, runs_perform]
  constructor
  · rintro ⟨⟨_, _, same, allowed, enabled, run⟩, earliest⟩
    simp only [List.cons.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at same
    obtain ⟨rfl, rfl⟩ := same
    refine ⟨⟨allowed, enabled⟩, ⟨run, fun ys b before again => ?_⟩,
      fun s sooner offered ys b again => ?_⟩
    · exact earliest (⟨q, r⟩ :: ys) b (.later _ before) ⟨r, ys, rfl, allowed, enabled, again⟩
    · exact earliest (⟨q, s⟩ :: ys) b (.here _ _ sooner) ⟨s, ys, rfl, offered.1, offered.2, again⟩
  · rintro ⟨⟨allowed, enabled⟩, ⟨run, earliest⟩, nothing⟩
    refine ⟨⟨r, xs, rfl, allowed, enabled, run⟩, ?_⟩
    rintro _ b before ⟨s, ys, rfl, allowed', enabled', again⟩
    rcases before_cons.mp before with sooner | ⟨rfl, branches⟩
    · exact nothing s sooner ⟨allowed', enabled'⟩ ys b again
    · exact earliest ys b branches again

/-- Where no earlier path has an answer, being the first asks no more than being some answer. -/
theorem first_iff_runs (never : ∀ ys b, Before earlier ys xs → ¬ H.Runs store p ys b) :
    H.First earlier store p xs a ↔ H.Runs store p xs a :=
  and_iff_left never

/-! ## Listing the replies -/

/-- **How a search asks the store.** It gets the list of all replies that a request has at the
present store, in the order in which they are tried. The step that comes with the list reads the
regions in which another reply could turn up as a whole. -/
structure Listing (H : StoreHandler O L R) (earlier : ∀ q, R q → R q → Prop) where
  allow : ∀ q, List (R q) → Prop
  step : ∀ q, List (R q) → Commit O L
  reads : ∀ q rs, allow q rs → (step q rs).ReadOnly
  complete : ∀ store q rs, allow q rs → Enabled H.label store (step q rs) →
    ∀ r, r ∈ rs ↔ H.Offered store q r
  sorted : ∀ q rs, allow q rs → rs.Pairwise (earlier q)

namespace Listing

/-- The listing as a handler of the search. -/
def lists (E : H.Listing earlier) : StoreHandler O L (Lists R) := ⟨H.label, E.allow, E.step⟩

/-- Every request has a list at every store. -/
def Total (E : H.Listing earlier) : Prop :=
  ∀ store q, ∃ rs, E.allow q rs ∧ Enabled H.label store (E.step q rs)

omit [DecidableEq O] in
theorem onlyReads (E : H.Listing earlier) (p : Computation Q (Lists R) B) : E.lists.OnlyReads p :=
  fun _ _ found e member => E.reads _ _ (found.2 e member)

variable {E : H.Listing earlier} {zs : Transcript (Lists R)}

/-- At the store of a search each of its lists holds exactly the replies that can be had there. -/
theorem complete_of_runs {p : Computation Q (Lists R) B} {b : B}
    (run : E.lists.Runs store p zs b) : ∀ e ∈ zs, ∀ r, r ∈ e.2 ↔ H.Offered store e.1 r := by
  intro e member
  have offered := ((runs_iff_offered (E.onlyReads p)).mp run).2 e member
  exact E.complete store e.1 e.2 offered.1 offered.2

theorem sorted_of_runs {p : Computation Q (Lists R) B} {b : B}
    (run : E.lists.Runs store p zs b) : ∀ e ∈ zs, e.2.Pairwise (earlier e.1) :=
  fun e member => E.sorted _ _ (run.authorized.2 e member)

/-- **A search finds exactly the answers there are.** -/
theorem mem_answers {as : List A} (reads : H.OnlyReads p)
    (run : E.lists.Runs store (collect p) zs as) (a : A) :
    a ∈ as ↔ ∃ xs, H.Runs store p xs a := by
  simp only [runs_iff_offered reads]
  exact mem_of_records_collect run.authorized.1 (complete_of_runs run) a

private theorem runs_of_offers {q : Computation Q (Lists R) B} {b : B} {offers : ∀ q, List (R q)}
    (offered : ∀ q, E.allow q (offers q) ∧ Enabled H.label store (E.step q (offers q)))
    (records : Records q zs b) (each : ∀ e ∈ zs, e.2 = offers e.1) :
    E.lists.Runs store q zs b := by
  refine (runs_iff_offered (E.onlyReads _)).mpr ⟨records, fun e member => ?_⟩
  have same := each e member
  obtain ⟨q, rs⟩ := e
  change rs = offers q at same
  subst same
  exact offered q

/-- A search can be run at every store, if every request has a list there. -/
theorem exists_answers (total : E.Total) (store : Finset O) (p : Computation Q R A) :
    ∃ zs as, E.lists.Runs store (collect p) zs as := by
  choose offers offered using total store
  obtain ⟨zs, records, each⟩ := records_collect_interpret (V := ℕ) offers p
  exact ⟨zs, _, runs_of_offers offered records each⟩

/-- **Having no answer is collecting nothing.** So it rests on the whole regions that a search
through all alternatives lists. -/
theorem absent_iff (total : E.Total) (reads : H.OnlyReads p) :
    (∀ xs a, ¬ H.Runs store p xs a) ↔ ∃ zs, E.lists.Runs store (collect p) zs [] := by
  constructor
  · intro nothing
    obtain ⟨zs, as, run⟩ := exists_answers total store p
    obtain rfl : as = [] := List.eq_nil_iff_forall_not_mem.mpr fun a member =>
      let ⟨xs, h⟩ := (mem_answers reads run a).mp member
      nothing xs a h
    exact ⟨zs, run⟩
  · rintro ⟨zs, run⟩ xs a h
    exact List.not_mem_nil ((mem_answers reads run a).mpr ⟨xs, h⟩)

/-- **An alternative that came to nothing without reading comes to nothing everywhere.** -/
theorem comes_to_nothing_everywhere (reads : H.OnlyReads p)
    (run : E.lists.Runs store (collect p) zs []) (nothing : ∀ e ∈ zs, E.step e.1 e.2 = .idle)
    (other : Finset O) (xs : Transcript R) (a : A) : ¬ H.Runs other p xs a := fun h => by
  have only := E.onlyReads _ zs [] run.authorized
  have again : E.lists.Runs other (collect p) zs [] := by
    refine (E.lists.runs_iff_of_readOnly only).mpr ⟨run.authorized, fun e member => ?_⟩
    change Enabled H.label other (E.step e.1 e.2)
    rw [nothing e member]
    constructor <;> simp [Commit.idle]
  exact List.not_mem_nil ((mem_answers reads again a).mpr ⟨xs, h⟩)

/-! ## The first answer -/

/-- What a search stops at is the first answer. -/
theorem first_of_search (asymm : ∀ q r s, earlier q r s → ¬ earlier q s r) (reads : H.OnlyReads p)
    (run : E.lists.Runs store (first (recorded p)) zs (some (xs, a))) :
    H.First earlier store p xs a := by
  have := first_of_records run.authorized.1 (complete_of_runs run) (sorted_of_runs run) asymm
  simpa only [First, runs_iff_offered reads] using this

/-- **Everything that the search read is enough for the first answer.** Where the rule of the search
is enabled, the answer is again the first one, on the same path. -/
theorem first_of_everything_read (asymm : ∀ q r s, earlier q r s → ¬ earlier q s r)
    (reads : H.OnlyReads p) (run : E.lists.Runs store (first (recorded p)) zs (some (xs, a)))
    (still : Enabled H.label other (E.lists.rule zs)) : H.First earlier other p xs a :=
  first_of_search asymm reads
    ((E.lists.replay_of_readOnly run (E.onlyReads _ zs _ run.authorized)).mpr ⟨rfl, still⟩)

/-- Two replies in one sorted list are equal, or one of them comes earlier. -/
private theorem apart_of_mem {α : Type*} {rel : α → α → Prop} {l : List α} (sorted : l.Pairwise rel)
    {r s : α} (hr : r ∈ l) (hs : s ∈ l) : r = s ∨ rel r s ∨ rel s r := by
  induction sorted with
  | nil => cases hr
  | cons later _ ih =>
    rcases List.mem_cons.mp hr with rfl | hr' <;> rcases List.mem_cons.mp hs with rfl | hs'
    · exact .inl rfl
    · exact .inr (.inl (later s hs'))
    · exact .inr (.inr (later r hr'))
    · exact ih hr' hs'

/-- Two paths of a program are equal, or one of them branches off earlier. -/
private theorem comparable {offered : ∀ q, R q → Prop}
    (apart : ∀ q r s, offered q r → offered q s → r = s ∨ earlier q r s ∨ earlier q s r)
    {ys : Transcript R} {b : A} (left : Authorized offered p xs a)
    (right : Authorized offered p ys b) :
    (xs = ys ∧ a = b) ∨ Before earlier xs ys ∨ Before earlier ys xs := by
  induction p using program_induction generalizing xs ys with
  | answer c =>
    obtain ⟨rfl, rfl⟩ := (records_pure ..).mp left.1
    obtain ⟨rfl, rfl⟩ := (records_pure ..).mp right.1
    exact .inl ⟨rfl, rfl⟩
  | request q k ih =>
    obtain ⟨r, xs, rfl, here, rest⟩ := authorized_perform.mp left
    obtain ⟨s, ys, rfl, here', rest'⟩ := authorized_perform.mp right
    rcases apart q r s here here' with rfl | sooner | later
    · rcases ih r rest rest' with ⟨rfl, rfl⟩ | h | h
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr (.inl (.later _ h))
      · exact .inr (.inr (.later _ h))
    · exact .inr (.inl (.here _ _ sooner))
    · exact .inr (.inr (.here _ _ later))

/-- There is at most one first answer, and at most one path on which it is found. -/
theorem first_unique (total : E.Total) (reads : H.OnlyReads p) {ys : Transcript R} {b : A}
    (answer : H.First earlier store p xs a) (answer' : H.First earlier store p ys b) :
    xs = ys ∧ a = b := by
  have apart (q : Q) (r s : R q) (hr : H.Offered store q r) (hs : H.Offered store q s) :
      r = s ∨ earlier q r s ∨ earlier q s r := by
    obtain ⟨rs, allowed, enabled⟩ := total store q
    have list := E.complete store q rs allowed enabled
    exact apart_of_mem (E.sorted q rs allowed) ((list r).mpr hr) ((list s).mpr hs)
  rcases comparable apart ((runs_iff_offered reads).mp answer.1)
    ((runs_iff_offered reads).mp answer'.1) with same | h | h
  · exact same
  · exact absurd answer.1 (answer'.2 xs a h)
  · exact absurd answer'.1 (answer.2 ys b h)

/-- **The exact condition for the first answer.** A search at a store stops at the answer `a` found
on the path `xs` if and only if that path runs there and every path that branches off earlier has no
answer there. -/
theorem search_iff (total : E.Total) (asymm : ∀ q r s, earlier q r s → ¬ earlier q s r)
    (reads : H.OnlyReads p) :
    (∃ zs, E.lists.Runs store (first (recorded p)) zs (some (xs, a))) ↔
      H.First earlier store p xs a := by
  refine ⟨fun ⟨zs, run⟩ => first_of_search asymm reads run, fun answer => ?_⟩
  choose offers offered using total store
  obtain ⟨zs, found, records, each⟩ := exists_records (R := Lists R) offers (first (recorded p))
  have run := runs_of_offers (E := E) offered records each
  cases found with
  | none =>
    have nothing : E.lists.Runs store (collect (recorded p)) zs [] :=
      ⟨⟨records_first_none.mp run.authorized.1, run.authorized.2⟩, run.executable⟩
    have again : H.Runs store (recorded p) xs (xs, a) :=
      ⟨⟨records_recorded.mpr ⟨rfl, answer.1.authorized.1⟩, answer.1.authorized.2⟩,
        answer.1.executable⟩
    exact absurd ((mem_answers reads.recorded nothing (xs, a)).mpr ⟨xs, again⟩) List.not_mem_nil
  | some found =>
    obtain ⟨ys, b⟩ := found
    obtain ⟨rfl, rfl⟩ := first_unique total reads answer (first_of_search asymm reads run)
    exact ⟨zs, run⟩

end Listing

/-! ## Alternatives in order -/

section Alternatives

/-- As one answer only, an answer of a program is its first answer. -/
theorem first_iff_found (reads : H.OnlyReads p) :
    H.First earlier store p xs a ↔ Found (H.Offered store) earlier (once p) xs a := by
  simp only [First, runs_iff_offered reads, found_once]

/-- **When errors are caught**, an answer, and also the error that is the last one, rests on its own
path, and on this, that no path tried earlier raises. -/
theorem caught_iff {F : Type*} {p : Computation Q R (Except F A)} (reads : H.OnlyReads p)
    {x : Except F A} : Found (H.Offered store) earlier (catching p) xs x ↔
      H.Runs store p xs x ∧ ∀ ys e, Before earlier ys xs → ¬ H.Runs store p ys (.error e) := by
  simp only [runs_iff_offered reads, found_catching]

namespace Listing

variable {E : H.Listing earlier} {zs : Transcript (Lists R)} {alts : List (Alternative Q R A)}
  {as : List A} {ended : Bool}

/-- **What a search through alternatives in order finds** at a store: the answers that an
alternative has there by itself, for every alternative with no cut before it. For a program that
only reads, a path on which every reply can be had at the store is one that runs there
(`runs_iff_offered`). -/
theorem mem_inOrder (asymm : ∀ q r s, earlier q r s → ¬ earlier q s r)
    (run : E.lists.Runs store (inOrder alts) zs (as, ended)) (a : A) :
    a ∈ as ↔ ∃ before alt after, alts = before ++ alt :: after ∧
      (∀ b ∈ before, ¬ Cuts (H.Offered store) b) ∧
        ∃ xs, Found (H.Offered store) earlier alt xs a :=
  (records_inOrder run.authorized.1 (complete_of_runs run) (sorted_of_runs run) asymm).2 a

/-- **That there is no cut** is found out by a search, and rests on the whole regions that it
lists. -/
theorem uncut_iff (total : E.Total) (asymm : ∀ q r s, earlier q r s → ¬ earlier q s r) :
    (∀ alt ∈ alts, ¬ Cuts (H.Offered store) alt) ↔
      ∃ zs as, E.lists.Runs store (inOrder alts) zs (as, false) := by
  have stops {zs : Transcript (Lists R)} {as : List A} {ended : Bool}
      (run : E.lists.Runs store (inOrder alts) zs (as, ended)) :=
    (records_inOrder run.authorized.1 (complete_of_runs run) (sorted_of_runs run) asymm).1
  constructor
  · intro uncut
    choose offers offered using total store
    obtain ⟨zs, ⟨as, ended⟩, records, each⟩ := exists_records (R := Lists R) offers (inOrder alts)
    have run := runs_of_offers offered records each
    cases ended with
    | false => exact ⟨zs, as, run⟩
    | true =>
      obtain ⟨alt, member, cuts⟩ := (stops run).mp rfl
      exact absurd cuts (uncut alt member)
  · rintro ⟨zs, as, run⟩ alt member cuts
    cases (stops run).mpr ⟨alt, member, cuts⟩

/-- **What an answer in an ordered list rests on.** At another store it is again an answer of the
list, if its alternative has it there by itself, and if for every alternative before it that can
have a cut, a search that found none would read the same. To have the answer by itself is more than
to have its path: no path that the alternative tries earlier may come to a cut (`Found`). Nothing is
asked of the alternatives that have no cut on any path, nor of the later ones. -/
theorem mem_inOrder_of_loans (asymm : ∀ q r s, earlier q r s → ¬ earlier q s r)
    {before after : List (Alternative Q R A)} {alt : Alternative Q R A}
    (loans : ∀ b ∈ before, ¬ Cuts H.allow b ∨
      ∃ zs as, E.lists.Runs store (search b) zs (as, false) ∧
        Enabled H.label other (E.lists.rule zs))
    (own : Found (H.Offered other) earlier alt xs a)
    (run : E.lists.Runs other (inOrder (before ++ alt :: after)) zs (as, ended)) : a ∈ as := by
  refine (mem_inOrder asymm run a).mpr ⟨before, alt, after, rfl, fun b member cuts => ?_, xs, own⟩
  rcases loans b member with never | ⟨us, bs, there, still⟩
  · exact never (cuts.mono fun _ _ offered => offered.1)
  · have again : E.lists.Runs other (search b) us (bs, false) :=
      (E.lists.replay_of_readOnly there (E.onlyReads _ us _ there.authorized)).mpr ⟨rfl, still⟩
    cases (records_search again.authorized.1 (complete_of_runs again) (sorted_of_runs again)
      asymm).1.mpr cuts

end Listing

end Alternatives

/-! ## Regions of occurrences -/

section Regions

variable [LinearOrder O] (label : O → L)

/-- Requests for an occurrence in a region. The reply is one such occurrence, and it is kept. -/
def inRegion : StoreHandler O L (fun _ : L → Bool => O) where
  label := label
  allow region o := region (label o) = true
  step _ o := .keepOne o

/-- The occurrences of a region, listed in the order of their identities, with the region read as a
whole. If identities are given out in increasing order, then this is the order of age, and an
occurrence that is made later is tried later. -/
def listRegion : (inRegion label).Listing (fun _ => (· < ·)) where
  allow region os := (∀ o ∈ os, region (label o) = true) ∧ os.Pairwise (· < ·)
  step region os := ⟨∅, ∅, ∅, [⟨region, os.toFinset⟩]⟩
  reads _ _ _ := ⟨rfl, rfl⟩
  complete store region os allowed enabled o := by
    have whole : regionOf label store region = os.toFinset :=
      enabled.queries_hold ⟨region, os.toFinset⟩ (by simp)
    have member : o ∈ os ↔ o ∈ regionOf label store region := by rw [whole, List.mem_toFinset]
    rw [member, regionOf, Finset.mem_filter]
    constructor
    · rintro ⟨present, inside⟩
      exact ⟨inside, by constructor <;> simp [inRegion, Commit.keepOne, present]⟩
    · rintro ⟨inside, enabled⟩
      exact ⟨enabled.kept_subset (by simp [inRegion]), inside⟩
  sorted _ _ allowed := allowed.2

theorem listRegion_total : (listRegion label).Total := by
  intro store region
  refine ⟨(regionOf label store region).sort (· ≤ ·), ⟨fun o member => ?_, ?_⟩, ?_⟩
  · exact (Finset.mem_filter.mp ((Finset.mem_sort _).mp member)).2
  · exact Finset.sortedLT_sort _ |>.pairwise
  · constructor <;> simp [listRegion, PredicateQuery.Holds]
    rfl

omit [DecidableEq O] [LinearOrder O] in
theorem inRegion_onlyReads (p : Computation (L → Bool) (fun _ => O) A) :
    (inRegion label).OnlyReads p := fun _ _ _ _ _ => ⟨rfl, rfl⟩

variable {label} {region : L → Bool} {a : O}

omit [LinearOrder O] in
/-- The answers of one request for an occurrence in a region are the occurrences there. -/
theorem runs_inRegion {xs : Transcript fun _ : L → Bool => O} :
    (inRegion label).Runs store (perform region pure) xs a ↔
      xs = [⟨region, a⟩] ∧ a ∈ store ∧ region (label a) = true := by
  rw [runs_perform]
  constructor
  · rintro ⟨o, ys, rfl, allowed, enabled, rest⟩
    obtain ⟨rfl, rfl⟩ := (runs_pure _).mp rest
    exact ⟨rfl, enabled.kept_subset (Finset.mem_singleton_self o), allowed⟩
  · rintro ⟨rfl, present, inside⟩
    refine ⟨a, [], rfl, inside, ?_, (runs_pure _).mpr ⟨rfl, rfl⟩⟩
    constructor <;> simp [inRegion, Commit.keepOne, present]

/-- The first answer is the oldest occurrence in the region. -/
theorem first_inRegion :
    (inRegion label).First (fun _ => (· < ·)) store (perform region pure) [⟨region, a⟩] a ↔
      (a ∈ store ∧ region (label a) = true) ∧ ∀ b ∈ store, b < a → region (label b) = false := by
  rw [First, runs_inRegion, and_iff_right rfl]
  refine and_congr_right fun _ => ⟨fun earliest b present older => ?_, fun oldest ys b before run => ?_⟩
  · by_contra inside
    exact earliest [⟨region, b⟩] b (.here [] [] older)
      (runs_inRegion.mpr ⟨rfl, present, by simpa using inside⟩)
  · obtain ⟨rfl, present, inside⟩ := runs_inRegion.mp run
    rcases before_cons.mp before with older | ⟨_, h⟩
    · rw [oldest b present older] at inside
      cases inside
    · cases h

end Regions

end StoreHandler

/-! ## Controls -/

namespace Controls

open StoreHandler

/-- Occurrences are natural numbers, and are given out in this order. The label says whether the
number is odd. -/
def isOdd (n : ℕ) : Bool := n % 2 == 1

/-- **What came later does not matter for the first answer.** The search has read the even numbers
as a whole, and this region has changed. The first answer is still the first. -/
theorem younger_occurrence :
    let even : Bool → Bool := fun b => !b
    (inRegion isOdd).First (fun _ => (· < ·)) {0} (perform even pure) [⟨even, 0⟩] 0 ∧
      (inRegion isOdd).First (fun _ => (· < ·)) {0, 2} (perform even pure) [⟨even, 0⟩] 0 ∧
      ¬ Enabled isOdd {0, 2} ((listRegion isOdd).lists.rule [⟨even, [0]⟩]) := by
  refine ⟨first_inRegion.mpr (by decide), first_inRegion.mpr (by decide), by decide⟩

/-- **What is tried earlier does.** As some answer `2` is good at both stores, as the first answer
only at the store without `0`. -/
theorem older_occurrence :
    let even : Bool → Bool := fun b => !b
    (inRegion isOdd).Runs {0, 2} (perform even pure) [⟨even, 2⟩] 2 ∧
      (inRegion isOdd).First (fun _ => (· < ·)) {2} (perform even pure) [⟨even, 2⟩] 2 ∧
      ¬ (inRegion isOdd).First (fun _ => (· < ·)) {0, 2} (perform even pure) [⟨even, 2⟩] 2 := by
  refine ⟨runs_inRegion.mpr (by decide), first_inRegion.mpr (by decide), fun h => ?_⟩
  exact absurd (first_inRegion.mp h) (by decide)

/-- An odd number, and only if there is none an even one. -/
def oddElseEven : List (Alternative (Bool → Bool) (fun _ => ℕ) ℕ) :=
  [once (perform (fun b => b) pure), once (perform (fun b => !b) pure)]

/-- **The question that found nothing is part of the evidence.** At the store `{0}` the answer is
`0`, after the search for an odd number came to nothing. When `1` has come, the path of this answer
is still good, but it is not an answer of the list any more. So its own path alone would lead to a
wrong replay. -/
theorem refuted_alternative_matters :
    (∀ zs as ended, (listRegion isOdd).lists.Runs {0} (inOrder oddElseEven) zs (as, ended) → 0 ∈ as) ∧
      (inRegion isOdd).Runs {0, 1} (perform (fun b => !b) pure) [⟨fun b => !b, 0⟩] 0 ∧
      ∀ zs as ended,
        (listRegion isOdd).lists.Runs {0, 1} (inOrder oddElseEven) zs (as, ended) → 0 ∉ as := by
  have found {store zs as ended} := Listing.mem_inOrder (store := store) (zs := zs) (as := as)
    (ended := ended) (alts := oddElseEven) (E := listRegion isOdd) fun _ _ _ => lt_asymm
  refine ⟨fun zs as ended run => (found run 0).mpr
    ⟨[_], _, [], rfl, ?_, [⟨fun b => !b, 0⟩], ?_⟩, runs_inRegion.mpr (by decide),
    fun zs as ended run member => ?_⟩
  · simp only [List.mem_singleton, forall_eq]
    intro cuts
    obtain ⟨ys, g, h⟩ := cuts_once.mp cuts
    obtain ⟨_, present, odd⟩ :=
      runs_inRegion.mp ((runs_iff_offered (inRegion_onlyReads isOdd _)).mpr h)
    obtain rfl := Finset.mem_singleton.mp present
    exact absurd odd (by decide)
  · exact (first_iff_found (inRegion_onlyReads isOdd _)).mp (first_inRegion.mpr (by decide))
  · obtain ⟨before, alt, after, split, uncut, xs, h⟩ := (found run 0).mp member
    rcases before with _ | ⟨b, before⟩
    · obtain ⟨rfl, _⟩ := List.cons.inj split
      have first := (first_iff_found (inRegion_onlyReads isOdd _)).mpr h
      exact absurd (runs_inRegion.mp first.1).2.2 (by decide)
    · obtain ⟨rfl, _⟩ := List.cons.inj split
      refine uncut _ List.mem_cons_self (cuts_once.mpr ⟨[⟨fun b => b, 1⟩], 1, ?_⟩)
      exact (runs_iff_offered (inRegion_onlyReads isOdd _)).mp (runs_inRegion.mpr (by decide))

/-- **The cuts of the alternative itself are part of the evidence.** At the store `{2}` the answer is
`2`. When `0` has come, the first alternative reads the same as before, and the path of the answer
`2` is still good. But the second alternative gives one answer only, and this is `0` now. -/
theorem own_cut_matters :
    (∀ zs as ended, (listRegion isOdd).lists.Runs {2} (inOrder oddElseEven) zs (as, ended) → 2 ∈ as) ∧
      Enabled isOdd {2} ((listRegion isOdd).lists.rule [⟨fun b => b, []⟩]) ∧
      Enabled isOdd {0, 2} ((listRegion isOdd).lists.rule [⟨fun b => b, []⟩]) ∧
      (inRegion isOdd).Runs {0, 2} (perform (fun b => !b) pure) [⟨fun b => !b, 2⟩] 2 ∧
      ∀ zs as ended,
        (listRegion isOdd).lists.Runs {0, 2} (inOrder oddElseEven) zs (as, ended) → 2 ∉ as := by
  have found {store zs as ended} := Listing.mem_inOrder (store := store) (zs := zs) (as := as)
    (ended := ended) (alts := oddElseEven) (E := listRegion isOdd) fun _ _ _ => lt_asymm
  refine ⟨fun zs as ended run => (found run 2).mpr
    ⟨[_], _, [], rfl, ?_, [⟨fun b => !b, 2⟩], ?_⟩, by decide, by decide,
    runs_inRegion.mpr (by decide), fun zs as ended run member => ?_⟩
  · simp only [List.mem_singleton, forall_eq]
    intro cuts
    obtain ⟨ys, g, h⟩ := cuts_once.mp cuts
    obtain ⟨_, present, odd⟩ :=
      runs_inRegion.mp ((runs_iff_offered (inRegion_onlyReads isOdd _)).mpr h)
    obtain rfl := Finset.mem_singleton.mp present
    exact absurd odd (by decide)
  · exact (first_iff_found (inRegion_onlyReads isOdd _)).mp (first_inRegion.mpr (by decide))
  · obtain ⟨before, alt, after, split, _, xs, h⟩ := (found run 2).mp member
    have own : alt = once (perform (fun b => b) pure) ∨ alt = once (perform (fun b => !b) pure) := by
      have : alt ∈ oddElseEven := split ▸ List.mem_append_right _ List.mem_cons_self
      simpa [oddElseEven] using this
    rcases own with rfl | rfl <;>
      have first := (first_iff_found (inRegion_onlyReads isOdd _)).mpr h <;>
      obtain ⟨rfl, there⟩ := runs_inRegion.mp first.1
    · exact absurd there (by decide)
    · exact absurd (first_inRegion.mp first) (by decide)

/-- The first alternative raises if there is an odd number, and has no answer otherwise. The second
one is the number `7`. The errors are caught. -/
def raisesIfOdd : List (Alternative (Bool → Bool) (fun _ => ℕ) (Except ℕ ℕ)) :=
  [catching (perform (fun b => b) fun n => pure (.error n)), catching (pure (.ok 7))]

/-- **An alternative that did not raise is part of the evidence, if errors are caught.** The answer
`7` has read nothing itself, so its own path is good at every store. But when `1` has come, the
first alternative raises, and `7` is not an answer any more. -/
theorem caught_error_matters :
    (∀ zs as ended, (listRegion isOdd).lists.Runs {0} (inOrder raisesIfOdd) zs (as, ended) →
        .ok 7 ∈ as) ∧
      (∀ store, (inRegion isOdd).Runs store (pure (.ok 7 : Except ℕ ℕ)) [] (.ok 7)) ∧
      ∀ zs as ended, (listRegion isOdd).lists.Runs {0, 1} (inOrder raisesIfOdd) zs (as, ended) →
        .ok 7 ∉ as ∧ .error 1 ∈ as := by
  have found {store zs as ended} := Listing.mem_inOrder (store := store) (zs := zs) (as := as)
    (ended := ended) (alts := raisesIfOdd) (E := listRegion isOdd) fun _ _ _ => lt_asymm
  have raises {store : Finset ℕ} {xs : Transcript fun _ : Bool → Bool => ℕ} {x : Except ℕ ℕ} :
      (inRegion isOdd).Runs store (perform (fun b => b) fun n => pure (.error n)) xs x ↔
        ∃ n ∈ store, isOdd n = true ∧ xs = [⟨fun b => b, n⟩] ∧ x = .error n := by
    rw [runs_perform]
    constructor
    · rintro ⟨n, ys, rfl, odd, enabled, rest⟩
      obtain ⟨rfl, rfl⟩ := (runs_pure _).mp rest
      exact ⟨n, enabled_keepOne_iff.mp enabled, odd, rfl, rfl⟩
    · rintro ⟨n, present, odd, rfl, rfl⟩
      exact ⟨n, [], rfl, odd, enabled_keepOne_iff.mpr present, (runs_pure _).mpr ⟨rfl, rfl⟩⟩
  have cuts {store : Finset ℕ} : Cuts ((inRegion isOdd).Offered store) (catching
      (perform (fun b => b) fun n => pure (.error n) :
        Computation (Bool → Bool) (fun _ => ℕ) (Except ℕ ℕ))) ↔ ∃ n ∈ store, isOdd n = true := by
    simp only [cuts_catching, ← runs_iff_offered (inRegion_onlyReads isOdd _), raises]
    constructor
    · rintro ⟨_, _, n, present, odd, _⟩
      exact ⟨n, present, odd⟩
    · rintro ⟨n, present, odd⟩
      exact ⟨_, n, n, present, odd, rfl, rfl⟩
  refine ⟨fun zs as ended run => (found run _).mpr ⟨[_], _, [], rfl, ?_, [], ?_⟩,
    fun store => (runs_pure _).mpr ⟨rfl, rfl⟩, fun zs as ended run => ⟨fun member => ?_, ?_⟩⟩
  · simp only [List.mem_singleton, forall_eq]
    exact fun h => absurd (cuts.mp h) (by decide)
  · exact (caught_iff (inRegion_onlyReads isOdd _)).mpr
      ⟨(runs_pure _).mpr ⟨rfl, rfl⟩, fun ys e before => by cases before⟩
  · obtain ⟨before, alt, after, split, uncut, xs, h⟩ := (found run _).mp member
    rcases before with _ | ⟨b, before⟩
    · obtain ⟨rfl, _⟩ := List.cons.inj split
      obtain ⟨n, _, _, _, same⟩ := raises.mp ((caught_iff (inRegion_onlyReads isOdd _)).mp h).1
      cases same
    · obtain ⟨rfl, _⟩ := List.cons.inj split
      exact uncut _ List.mem_cons_self (cuts.mpr (by decide))
  · refine (found run _).mpr ⟨[], _, _, rfl, by simp, [⟨fun b => b, 1⟩], ?_⟩
    refine (caught_iff (inRegion_onlyReads isOdd _)).mpr
      ⟨raises.mpr ⟨1, by decide, by decide, rfl, rfl⟩, fun ys e before h => ?_⟩
    obtain ⟨n, present, odd, rfl, _⟩ := raises.mp h
    rcases before_cons.mp before with older | ⟨_, h⟩
    · have : n = 0 := by change n < 1 at older; omega
      subst this
      exact absurd odd (by decide)
    · cases h

end Controls

end Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits
