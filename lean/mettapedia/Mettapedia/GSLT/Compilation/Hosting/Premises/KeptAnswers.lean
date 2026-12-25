module

public import Mettapedia.GSLT.Compilation.Hosting.Premises.FormedInferences
public import Mathlib.Logic.Relation

/-!
# Answers that are kept while inferences come and go

A session has a list of inferences and a store of atoms. Between two questions an inference can come behind the others,
and the last one can be taken back. Atoms come and go as well. What was found for one question can serve the next ones
as long as it is right. How long this is depends on what was found.

* **An answer** stays one as long as the inferences and the atoms on which it rests are there (`Derives.stays`). Nothing
  that comes can take it away. This is enough where one answer is asked for. In a list of inferences they are there as
  long as it has never been shorter than when the answer was found (`Derives.stays_in_session`).
* **That there is no answer, or no other one,** stays right as long as nothing comes or goes that is for a question
  which was asked on the way (`answers_same`). So it is enough to remember what has been asked: the questions of a table
  that has ended keep their answers while all that comes and goes is for other questions (`table_stays`).
* **What rests on an absence** is never kept. The condition of such an inference is about everything that can be derived
  at the moment. So the inference says something else when something has changed, and the theorems do not count it among
  those that are there. One inference that comes can make the answer wrong (`Examples.absence_lost`).

A search may take what is kept, or a part of it, in place of the inferences for these questions. It finds the same as
without (`derives_iff_kept`). So a session can go on in this way for as long as it likes. It begins with nothing
(`Keeps.start`). What it keeps is right after each change that is not for a question which has been asked
(`Keeps.changes`), with each answer that comes (`Keeps.answers`), and with each table that ends (`Keeps.ends`).

What no inference is for is answered by hypotheses alone. So an inference that asks it can be left out where no
hypothesis is about its input (`Line.ends_unless_assumed`).

Each of the conditions is needed. `Examples` has an answer, a refusal, an answer that is the only one, and an answer
that rests on an absence. They are right at first, and each of them becomes wrong by one change that its theorem does
not allow.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Premises.ModedInferences

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Term)
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme
open CallReturn

variable {K ι : Type}

/-! ## What is there at a moment -/

/-- An inference with its unknowns. -/
structure Line (K : Type) where
  Name : Type
  inference : Inference K Name

/-- The inference at a site. -/
def Inferences.line (F : Inferences K) (s : F.Site) : Line K := ⟨F.Names s, F.inference s⟩

/-- The inferences of some texts. What a text says depends on the moment if its condition is about what can be
derived. -/
def said (texts : Set ι) (meaning : ι → Line K) : Inferences K where
  Site := texts
  Names x := (meaning x).Name
  inference x := (meaning x).inference

/-- The inference is for the question: with some values its conclusion asks it, and its condition holds. -/
def Line.Serves (x : Line K) (q : Question K) : Prop :=
  ∃ v : x.Name → Term K, fill id v 0 x.inference.conclusion.input = q.input ∧ x.inference.condition.holds q v

/-- Used for a question of the set, the inference asks only questions of the set. Its premises are asked in their order,
each of them once those before it have answers. -/
def Line.AsksWithin (x : Line K) (answers : Question K → Term K → Prop) (region : Set (Question K)) : Prop :=
  ∀ q ∈ region, ∀ v : x.Name → Term K, fill id v 0 x.inference.conclusion.input = q.input →
    x.inference.condition.holds q v → ∀ before p after, x.inference.premises = before ++ p :: after →
      (∀ p' ∈ before, answers (p'.question v q) (p'.answer v)) → p.question v q ∈ region

/-- Things are asked one after the other, each of them once those before it have answers. If all that are asked have
answers, then all of them are asked. -/
theorem all_asked {α : Type*} {asked answered : α → Prop} : ∀ {first rest : List α},
    (∀ before p after, first ++ rest = before ++ p :: after → (∀ p' ∈ before, answered p') → asked p) →
      (∀ p ∈ rest, asked p → answered p) → (∀ p ∈ first, answered p) → ∀ p ∈ rest, asked p
  | _, [], _, _, _ => fun _ mem => nomatch mem
  | first, p :: rest, asks, answers, before => by
      have here := asks first p rest rfl before
      refine List.forall_mem_cons.mpr ⟨here, all_asked (first := first ++ [p])
        (fun b q a split => asks b q a (by simpa using split)) (fun q mem => answers q (List.mem_cons_of_mem _ mem))
        fun q mem => ?_⟩
      rcases List.mem_append.mp mem with mem | mem
      · exact before q mem
      · obtain rfl := List.mem_singleton.mp mem
        exact answers q (List.mem_cons_self ..) here

section Asks
variable {x : Line K} {answers answers' : Question K → Term K → Prop} {region : Set (Question K)}

/-- If all premises that are asked have answers, then all of them are asked. -/
theorem Line.AsksWithin.all (asks : x.AsksWithin answers region) {q : Question K} (inside : q ∈ region)
    {v : x.Name → Term K} (input : fill id v 0 x.inference.conclusion.input = q.input)
    (holds : x.inference.condition.holds q v)
    (answered : ∀ p ∈ x.inference.premises, p.question v q ∈ region → answers (p.question v q) (p.answer v)) :
    ∀ p ∈ x.inference.premises, p.question v q ∈ region :=
  all_asked (first := []) (asks q inside v input holds) answered fun _ mem => nomatch mem

/-- It is asked no more if there are no more answers. -/
theorem Line.AsksWithin.fewer (asks : x.AsksWithin answers region)
    (fewer : ∀ q ∈ region, ∀ a, answers' q a → answers q a) : x.AsksWithin answers' region := by
  intro q inside v input holds before p after split answered
  have within := all_asked (first := []) (rest := before) (asked := fun p' => p'.question v q ∈ region)
    (answered := fun p' => answers (p'.question v q) (p'.answer v))
    (fun b p' a split' => asks q inside v input holds b p' (a ++ p :: after)
      (by rw [split, show before = b ++ p' :: a from split', List.append_assoc, List.cons_append]))
    (fun p' mem inside => fewer _ inside _ (answered p' mem)) fun _ mem => nomatch mem
  exact asks q inside v input holds before p after split fun p' mem => fewer _ (within p' mem) _ (answered p' mem)

end Asks

variable {F F' : Inferences K} {facts facts' : Question K → Term K → Prop}

theorem Derives.by_line {x : Line K} (there : ∃ s, F.line s = x) {q : Question K} (v : x.Name → Term K)
    (input : fill id v 0 x.inference.conclusion.input = q.input) (holds : x.inference.condition.holds q v)
    (premises : ∀ p ∈ x.inference.premises, Derives F facts (p.question v q) (p.answer v)) :
    Derives F facts q (fill id v 0 x.inference.conclusion.output) := by
  obtain ⟨s, rfl⟩ := there
  exact .inference s v input holds premises

/-- The last step of a derivation. -/
theorem derives_iff_last {q : Question K} {a : Term K} : Derives F facts q a ↔
    (∃ h ∈ q.hypotheses, h.input = q.input ∧ h.output = a) ∨ facts q a ∨
      ∃ x, (∃ s, F.line s = x) ∧ ∃ v : x.Name → Term K, fill id v 0 x.inference.conclusion.input = q.input ∧
        x.inference.condition.holds q v ∧ fill id v 0 x.inference.conclusion.output = a ∧
          ∀ p ∈ x.inference.premises, Derives F facts (p.question v q) (p.answer v) := by
  constructor
  · intro derived
    cases derived with
    | hypothesis mem same => exact .inl ⟨_, mem, same, rfl⟩
    | fact known => exact .inr (.inl known)
    | inference s v input holds premises => exact .inr (.inr ⟨F.line s, ⟨s, rfl⟩, v, input, holds, rfl, premises⟩)
  · rintro (⟨h, mem, same, rfl⟩ | known | ⟨x, there, v, input, holds, rfl, premises⟩)
    · exact .hypothesis mem same
    · exact .fact known
    · exact .by_line there v input holds premises

/-- A question that no inference is for, and no fact, is answered by its hypotheses alone. -/
theorem derives_iff_assumed {q : Question K} {a : Term K} (none : ∀ s, ¬ (F.line s).Serves q) (nothing : ¬ facts q a) :
    Derives F facts q a ↔ ∃ h ∈ q.hypotheses, h.input = q.input ∧ h.output = a := by
  rw [derives_iff_last]
  refine ⟨?_, .inl⟩
  rintro (assumed | known | ⟨_, ⟨s, rfl⟩, v, input, holds, _, _⟩)
  · exact assumed
  · exact absurd known nothing
  · exact absurd ⟨v, input, holds⟩ (none s)

/-- So an inference with a premise that asks such a question can be left out, unless a hypothesis is about its input. -/
theorem Line.ends_unless_assumed {x : Line K} {q : Question K} {v : x.Name → Term K} {p : Premise K x.Name}
    (mem : p ∈ x.inference.premises) (none : ∀ s, ¬ (F.line s).Serves (p.question v q))
    (nothing : ∀ a, ¬ facts (p.question v q) a)
    (unassumed : ∀ h ∈ (p.question v q).hypotheses, h.input ≠ (p.question v q).input) :
    ¬ ∀ p ∈ x.inference.premises, Derives F facts (p.question v q) (p.answer v) := by
  intro premises
  obtain ⟨h, inside, same, _⟩ := (derives_iff_assumed none (nothing _)).mp (premises p mem)
  exact unassumed h inside same

/-! ## An answer -/

/-- **An answer stays an answer** as long as the inferences and the atoms are there. For `F` one can take those from
which it was derived. -/
theorem Derives.stays (lines : ∀ s, ∃ s', F'.line s' = F.line s) (atoms : ∀ q a, facts q a → facts' q a)
    {q : Question K} {a : Term K} (derived : Derives F facts q a) : Derives F' facts' q a := by
  induction derived with
  | hypothesis mem same => exact .hypothesis mem same
  | fact known => exact .fact (atoms _ _ known)
  | inference s v input holds _ ih => exact .by_line (x := F.line s) (lines s) v input holds ih

/-- One change of a list: an item comes behind the others, or the last one is taken back. -/
inductive Change {α : Type*} : List α → List α → Prop
  | comes (l : List α) (x : α) : Change l (l ++ [x])
  | goes (l : List α) (x : α) : Change (l ++ [x]) l

/-- As long as a list has at least `n` items, its first `n` items stay. -/
theorem take_stays {α : Type*} {n : Nat} {l l' : List α}
    (path : Relation.ReflTransGen (fun a b => Change a b ∧ n ≤ a.length ∧ n ≤ b.length) l l') :
    l'.take n = l.take n := by
  induction path with
  | refl => rfl
  | tail _ step ih =>
      obtain ⟨change, long, long'⟩ := step
      rw [← ih]
      cases change with
      | comes x => exact List.take_append_of_le_length long
      | goes x => exact (List.take_append_of_le_length long').symm

/-- **In a session** an answer stays an answer if the list of inferences has never been shorter than it was when the
answer was found, and if no atom has gone. It must have been derived from inferences that say the same at both
moments. -/
theorem Derives.stays_in_session {l l' : List ι} {was is : ι → Line K} {steady : Set ι}
    (same : ∀ x ∈ steady, is x = was x)
    (path : Relation.ReflTransGen (fun a b => Change a b ∧ l.length ≤ a.length ∧ l.length ≤ b.length) l l')
    (atoms : ∀ q a, facts q a → facts' q a) {q : Question K} {a : Term K}
    (derived : Derives (said {x | x ∈ l ∧ x ∈ steady} was) facts q a) : Derives (said {x | x ∈ l'} is) facts' q a := by
  have first : l'.take l.length = l := (take_stays path).trans l.take_length
  refine Derives.stays (F := said {x | x ∈ l ∧ x ∈ steady} was) (F' := said {x | x ∈ l'} is)
    (fun (x : {x | x ∈ l ∧ x ∈ steady}) => ⟨⟨x.1, ?_⟩, same x.1 x.2.2⟩) atoms derived
  exact List.mem_of_mem_take (i := l.length) (by rw [first]; exact x.2.1)

/-! ## No answer, or no other one -/

/-- **The answers to a question stay the same** if nothing comes or goes that is for a question which is asked on the
way. The set contains the question and whatever is asked for one of its questions. An inference for one of them is there
before and after, and so is an atom. In particular a question without an answer still has none. -/
theorem answers_same {region : Set (Question K)} (closed : ∀ s, (F.line s).AsksWithin (Derives F facts) region)
    (goes : ∀ q ∈ region, ∀ s, (F.line s).Serves q → ∃ s', F'.line s' = F.line s)
    (comes : ∀ q ∈ region, ∀ s', (F'.line s').Serves q → ∃ s, F.line s = F'.line s')
    (atoms : ∀ q ∈ region, ∀ a, facts q a ↔ facts' q a) {q : Question K} (inside : q ∈ region) (a : Term K) :
    Derives F facts q a ↔ Derives F' facts' q a := by
  constructor
  · intro derived
    induction derived with
    | hypothesis mem same => exact .hypothesis mem same
    | fact known => exact .fact ((atoms _ inside _).mp known)
    | @inference q s v input holds premises ih =>
        refine .by_line (x := F.line s) (goes q inside s ⟨v, input, holds⟩) v input holds fun p mem => ih p mem ?_
        obtain ⟨before, after, split⟩ := List.append_of_mem mem
        exact closed s q inside v input holds before p after split fun p' mem =>
          premises p' (split ▸ List.mem_append_left _ mem)
  · intro derived
    induction derived with
    | hypothesis mem same => exact .hypothesis mem same
    | fact known => exact .fact ((atoms _ inside _).mpr known)
    | @inference q s' v input holds _ ih =>
        obtain ⟨s, same⟩ := comes q inside s' ⟨v, input, holds⟩
        have asks := closed s
        rw [same] at asks
        exact .by_line (x := F'.line s') ⟨s, same⟩ v input holds fun p mem =>
          ih p mem (asks.all inside input holds (fun p mem => ih p mem) p mem)

section Table
variable [DecidableEq K]

/-- Where the premises before it have their answers in a table, the body of an inference asks the next one. -/
theorem demands_body {N : Type} [DecidableEq N] {I : Inference K N} {q : Question K} {v : N → Term K}
    {holds : Prop → Prop} {replies : Question K → Term K → Prop} {p : Premise K N} {after : List (Premise K N)} :
    ∀ (before : List (Premise K N)) {found : Found K N} {known : List N}, found.Agrees v → found.Covers known →
      WellModedAfter I.remains known (before ++ p :: after) →
      (∀ p' ∈ before, replies (p'.question v q) (p'.answer v)) →
        CallTableReplay.Demands holds replies (p.question v q) (body I q (before ++ p :: after) found)
  | [], found, known, agrees, covers, moded, _ => by
      rw [List.nil_append, body, p.question_same (agrees.same fun n mem => covers n (moded.1 n mem)) q]
      exact .inl rfl
  | p' :: before, found, known, agrees, covers, moded, answers => by
      obtain ⟨needs, tells, rest⟩ := moded
      obtain ⟨more, matched, agrees'⟩ := Found.matched_instance (depth := p'.binders.length) agrees covers tells
      rw [List.cons_append, body, p'.question_same (agrees.same fun n mem => covers n (needs n mem)) q]
      refine .inr ⟨p'.answer v, answers p' (List.mem_cons_self ..), ?_⟩
      simp only [Premise.answer, matched]
      exact demands_body before agrees' (Found.covers_matched covers matched) rest
        fun p mem => answers p (List.mem_cons_of_mem _ mem)

variable [∀ s, DecidableEq (F.Names s)] [DecidableEq (Question K)] [DecidableEq (Term K)]
  (moded : ∀ s, (F.inference s).WellModed) (plan : SharedCalls.Effective (program F facts))
  {table : CallTableReplay.Snapshot (Question K) (Term K)}
include moded

/-- What is asked for a question of a table that has ended is a question of the table. -/
theorem asksWithin_table (supported : CallTableReplay.Supported (program F facts) table)
    (closed : CallTableReplay.checkClosed plan table = true) (s : F.Site) :
    (F.line s).AsksWithin (Derives F facts) {q | q ∈ table.requests} := by
  suffices asks : (F.line s).AsksWithin (fun q a => a ∈ table.read q) {q | q ∈ table.requests} from
    asks.fewer fun _ asked a => (kept_iff_derives moded plan supported closed asked a).mpr
  intro q inside (v : F.Names s → Term K) input _ before p after split answers
  obtain ⟨found, matched, agrees⟩ := Found.matched_instance (found := []) (ns := []) (v := v) (depth := 0)
    (fun _ _ none => (nomatch none)) (fun _ mem => (List.not_mem_nil mem).elim) (moded s).1
  have rest := (moded s).2
  refine (CallTableReplay.closed_at plan closed inside).1 _ ((CallTableReplay.scan_demand plan _ q _).mpr
    ⟨.inference s, _, ⟨found, input ▸ matched, rfl⟩, ?_⟩)
  rw [show (F.inference s).premises = before ++ p :: after from split] at rest ⊢
  exact demands_body (N := F.Names s) (I := F.inference s) before agrees
    (Found.covers_matched (ns := []) (fun _ mem => (List.not_mem_nil mem).elim) matched) rest answers

/-- **What a table has found stays right while all that comes and goes is for other questions.** The table has ended for
the inferences and the atoms of one moment. For each of its questions the same inferences and atoms are there at another
moment. Then its answers are those of that moment, with none too much and none missing. -/
theorem table_stays (supported : CallTableReplay.Supported (program F facts) table)
    (closed : CallTableReplay.checkClosed plan table = true)
    (goes : ∀ q ∈ table.requests, ∀ s, (F.line s).Serves q → ∃ s', F'.line s' = F.line s)
    (comes : ∀ q ∈ table.requests, ∀ s', (F'.line s').Serves q → ∃ s, F.line s = F'.line s')
    (atoms : ∀ q ∈ table.requests, ∀ a, facts q a ↔ facts' q a) {q : Question K} (asked : q ∈ table.requests)
    (a : Term K) : a ∈ table.read q ↔ Derives F' facts' q a :=
  (kept_iff_derives moded plan supported closed asked a).trans
    (answers_same (region := {q | q ∈ table.requests}) (asksWithin_table moded plan supported closed) goes comes atoms
      asked a)

end Table

/-! ## A search that takes what is kept -/

/-- The inference, but only for these questions. -/
def Line.only (x : Line K) (wanted : Set (Question K)) : Line K where
  Name := x.Name
  inference := { x.inference with condition := {
    needs := x.inference.condition.needs
    holds := fun q v => q ∈ wanted ∧ x.inference.condition.holds q v
    same := fun same held => ⟨held.1, x.inference.condition.same same held.2⟩ } }

/-- The inferences, but only for these questions. -/
def Inferences.only (F : Inferences K) (wanted : Set (Question K)) : Inferences K where
  Site := F.Site
  Names := F.Names
  inference s := ((F.line s).only wanted).inference

section Kept
variable {kept : Question K → Term K → Prop} {asked done : Set (Question K)} {q : Question K} {a : Term K}

/-- With answers that are right a search finds only right ones, whatever it does not look for. -/
theorem Derives.of_kept {wanted : Set (Question K)} (right : ∀ q a, kept q a → Derives F facts q a)
    (derived : Derives (F.only wanted) (fun q a => facts q a ∨ kept q a) q a) : Derives F facts q a := by
  induction derived with
  | hypothesis mem same => exact .hypothesis mem same
  | fact known => exact known.elim .fact (right _ _)
  | inference s v input holds _ ih => exact .inference (F := F) s v input holds.2 ih

/-- **A search may take what is kept.** All answers that are kept are right. For the questions that are `done` none is
missing, and no inference is used for them. Then the search finds what the inferences say. -/
theorem derives_iff_kept (right : ∀ q a, kept q a → Derives F facts q a)
    (whole : ∀ q ∈ done, ∀ a, Derives F facts q a → kept q a) :
    Derives (F.only doneᶜ) (fun q a => facts q a ∨ kept q a) q a ↔ Derives F facts q a := by
  refine ⟨Derives.of_kept right, fun derived => ?_⟩
  induction derived with
  | hypothesis mem same => exact .hypothesis mem same
  | fact known => exact .fact (.inl known)
  | @inference q s v input holds premises ih =>
      by_cases ended : q ∈ done
      · exact .fact (.inr (whole q ended _ (.inference s v input holds premises)))
      · exact .inference (F := F.only doneᶜ) s v input ⟨ended, holds⟩ ih

/-! ## A session -/

/-- **What a session keeps**: answers to some of the questions that have been asked. Each of them was derived from
inferences and atoms for these questions. The questions that are `done` have all their answers, and what is asked for
one of them is done as well. -/
structure Keeps (F : Inferences K) (facts : Question K → Term K → Prop) (asked done : Set (Question K))
    (kept : Question K → Term K → Prop) : Prop where
  right : ∀ q a, kept q a → Derives (F.only asked) (fun q a => q ∈ asked ∧ facts q a) q a
  whole : ∀ q ∈ done, ∀ a, Derives F facts q a → kept q a
  closed : ∀ s, (F.line s).AsksWithin (Derives F facts) done
  known : done ⊆ asked

/-- At first nothing is kept. -/
theorem Keeps.start : Keeps F facts ∅ ∅ fun _ _ => False :=
  ⟨fun _ _ none => none.elim, fun _ none => none.elim, fun _ _ none => none.elim, Set.empty_subset _⟩

/-- What was derived with some inferences and atoms can be derived with more. -/
theorem Derives.with_more {asked' : Set (Question K)} (more : asked ⊆ asked')
    (derived : Derives (F.only asked) (fun q a => q ∈ asked ∧ facts q a) q a) :
    Derives (F.only asked') (fun q a => q ∈ asked' ∧ facts q a) q a := by
  induction derived with
  | hypothesis mem same => exact .hypothesis mem same
  | fact known => exact .fact ⟨more known.1, known.2⟩
  | inference s v input holds _ ih => exact .inference (F := F.only asked') s v input ⟨more holds.1, holds.2⟩ ih

/-- What is kept is right. -/
theorem Keeps.sound (keeps : Keeps F facts asked done kept) (q : Question K) (a : Term K) (mem : kept q a) :
    Derives F facts q a := by
  have derived := keeps.right q a mem
  clear mem
  induction derived with
  | hypothesis mem same => exact .hypothesis mem same
  | fact known => exact .fact known.2
  | inference s v input holds _ ih => exact .inference (F := F) s v input holds.2 ih

/-- **What is kept stays right** when inferences and atoms come and go. Those that go are not for questions that have
been asked, and those that come are not for questions that are done. -/
theorem Keeps.changes (keeps : Keeps F facts asked done kept)
    (goes : ∀ q ∈ asked, ∀ s, (F.line s).Serves q → ∃ s', F'.line s' = F.line s)
    (comes : ∀ q ∈ done, ∀ s', (F'.line s').Serves q → ∃ s, F.line s = F'.line s')
    (gone : ∀ q ∈ asked, ∀ a, facts q a → facts' q a) (come : ∀ q ∈ done, ∀ a, facts' q a → facts q a) :
    Keeps F' facts' asked done kept := by
  have same (q : Question K) (inside : q ∈ done) (a : Term K) : Derives F facts q a ↔ Derives F' facts' q a :=
    answers_same keeps.closed (fun q mem => goes q (keeps.known mem)) comes
      (fun q mem a => ⟨gone q (keeps.known mem) a, come q mem a⟩) inside a
  refine ⟨fun q a mem => ?_, fun q inside a derived => keeps.whole q inside a ((same q inside a).mpr derived), ?_,
    keeps.known⟩
  · have derived := keeps.right q a mem
    clear mem
    induction derived with
    | hypothesis mem same => exact .hypothesis mem same
    | fact known => exact .fact ⟨known.1, gone _ known.1 _ known.2⟩
    | @inference q s v input holds _ ih =>
        obtain ⟨s', there⟩ := goes q holds.1 s ⟨v, input, holds.2⟩
        exact .by_line (F := F'.only asked) (x := (F.line s).only asked) ⟨s', congrArg (Line.only · asked) there⟩
          v input holds ih
  · intro s' q inside v input holds
    obtain ⟨s, there⟩ := comes q inside s' ⟨v, input, holds⟩
    have asks := (keeps.closed s).fewer (answers' := Derives F' facts') fun q inside a => (same q inside a).mpr
    rw [there] at asks
    exact asks q inside v input holds

/-- **More answers are kept.** They were derived from inferences and atoms for questions that have been asked now, and
from answers that were kept before. -/
theorem Keeps.answers (keeps : Keeps F facts asked done kept) {now : Set (Question K)}
    {found : Question K → Term K → Prop}
    (derived : ∀ q a, found q a → Derives (F.only now) (fun q a => (q ∈ now ∧ facts q a) ∨ kept q a) q a) :
    Keeps F facts (asked ∪ now) done fun q a => kept q a ∨ found q a := by
  refine ⟨fun q a mem => ?_, fun q inside a derived => .inl (keeps.whole q inside a derived), keeps.closed,
    keeps.known.trans Set.subset_union_left⟩
  rcases mem with mem | mem
  · exact (keeps.right q a mem).with_more Set.subset_union_left
  have derived := derived q a mem
  clear mem
  induction derived with
  | hypothesis mem same => exact .hypothesis mem same
  | fact known =>
      exact known.elim (fun known => .fact ⟨.inr known.1, known.2⟩) fun mem =>
        (keeps.right _ _ mem).with_more Set.subset_union_left
  | inference s v input holds _ ih => exact .inference (F := F.only (asked ∪ now)) s v input ⟨.inr holds.1, holds.2⟩ ih

end Kept

section Table
variable [DecidableEq K] [names : ∀ s, DecidableEq (F.Names s)] [DecidableEq (Question K)] [DecidableEq (Term K)]
  {kept : Question K → Term K → Prop} {asked done : Set (Question K)}

instance {wanted : Set (Question K)} : ∀ s, DecidableEq ((F.only wanted).Names s) := names

/-- **More questions are done.** A table has ended for the inferences that a search uses beside what was kept. The
answers of its questions are those that all inferences give, and they are kept from now on. -/
theorem Keeps.ends (keeps : Keeps F facts asked done kept) (moded : ∀ s, (F.inference s).WellModed)
    (plan : SharedCalls.Effective (program (F.only doneᶜ) fun q a => facts q a ∨ kept q a))
    {table : CallTableReplay.Snapshot (Question K) (Term K)}
    (supported : CallTableReplay.Supported (program (F.only doneᶜ) fun q a => facts q a ∨ kept q a) table)
    (closed : CallTableReplay.checkClosed plan table = true) :
    (∀ q ∈ table.requests, ∀ a, a ∈ table.read q ↔ Derives F facts q a) ∧
      Keeps F facts (asked ∪ {q | q ∈ table.requests}) (done ∪ {q | q ∈ table.requests})
        fun q a => kept q a ∨ (q ∈ table.requests ∧ a ∈ table.read q) := by
  have all {q : Question K} {a : Term K} := derives_iff_kept (q := q) (a := a) keeps.sound keeps.whole
  have moded' : ∀ s, ((F.only doneᶜ).inference s).WellModed := moded
  have table_iff (q : Question K) (mem : q ∈ table.requests) (a : Term K) :=
    kept_iff_derives moded' plan supported closed mem a
  have asks (s : F.Site) := asksWithin_table moded' plan supported closed s
  refine ⟨fun q mem a => (table_iff q mem a).trans all, fun q a mem => ?_, ?_, ?_,
    Set.union_subset_union_left _ keeps.known⟩
  · rcases mem with mem | ⟨inside, mem⟩
    · exact (keeps.right q a mem).with_more Set.subset_union_left
    · have derived := (table_iff q inside a).mp mem
      clear mem
      induction derived with
      | hypothesis mem same => exact .hypothesis mem same
      | fact known =>
          exact known.elim (fun known => .fact ⟨.inr inside, known⟩) fun mem =>
            (keeps.right _ _ mem).with_more Set.subset_union_left
      | @inference q s v input holds premises ih =>
          have within := (asks s).all inside input holds fun p mem _ => premises p mem
          exact .inference (F := F.only (asked ∪ {q | q ∈ table.requests})) s v input ⟨.inr inside, holds.2⟩
            fun p mem => ih p mem (within p mem)
  · rintro q (inside | inside) a derived
    · exact .inl (keeps.whole q inside a derived)
    · exact .inr ⟨inside, (table_iff q inside a).mpr (all.mpr derived)⟩
  · intro s q inside v input holds before p after split answers
    by_cases ended : q ∈ done
    · exact .inl (keeps.closed s q ended v input holds before p after split answers)
    · exact .inr (asks s q (inside.resolve_left ended) v input ⟨ended, holds⟩ before p after split fun p' mem =>
        all.mpr (answers p' mem))

end Table

/-! ## Examples -/

namespace Examples

/-- An inference without unknowns: a point has some answer if each of some other points is answered by `done`, and if a
condition holds. -/
structure Rule where
  premises : List Op := []
  conclusion : Op
  output : Op := .done
  condition : Condition Op Empty := .none

def Rule.line (r : Rule) : Line Op where
  Name := Empty
  inference := {
    premises := r.premises.map fun o => .plain ⟨.node (.inl o) .nil, .node (.inl .done) .nil⟩
    conclusion := ⟨.node (.inl r.conclusion) .nil, .node (.inl r.output) .nil⟩
    condition := r.condition }

/-- The question for a point. -/
def ask (o : Op) : Question Op := ⟨[], [], point o⟩

/-- What a list of rules says. -/
def ofRules (rules : List Rule) : Inferences Op := said {r | r ∈ rules} Rule.line

/-- The point has this answer. -/
def Answers (rules : List Rule) (o : Op) (a : Op := .done) : Prop :=
  Derives (ofRules rules) (fun _ _ => False) (ask o) (point a)

theorem serves_iff {r : Rule} {o : Op} :
    r.line.Serves (ask o) ↔ r.conclusion = o ∧ r.condition.holds (ask o) Empty.elim := by
  constructor
  · rintro ⟨v, input, holds⟩
    obtain rfl : v = Empty.elim := funext fun n => n.elim
    exact ⟨by injection input, holds⟩
  · rintro ⟨rfl, holds⟩
    exact ⟨Empty.elim, rfl, holds⟩

theorem answers_iff {rules : List Rule} {o a : Op} : Answers rules o a ↔
    ∃ r ∈ rules, r.conclusion = o ∧ r.condition.holds (ask o) Empty.elim ∧ r.output = a ∧
      ∀ p ∈ r.premises, Answers rules p := by
  constructor
  · intro derived
    rcases derives_iff_last.mp derived with ⟨_, mem, _⟩ | no | ⟨_, ⟨⟨r, mem⟩, rfl⟩, v, input, holds, output, premises⟩
    · cases mem
    · exact no.elim
    · obtain rfl : v = Empty.elim := funext fun n => n.elim
      obtain ⟨same, holds⟩ := serves_iff.mp ⟨_, input, holds⟩
      exact ⟨r, mem, same, holds, by injection output, fun p inside => premises _ (List.mem_map.mpr ⟨p, inside, rfl⟩)⟩
  · rintro ⟨r, mem, rfl, holds, rfl, premises⟩
    refine Derives.by_line (F := ofRules rules) (x := r.line) ⟨⟨r, mem⟩, rfl⟩ Empty.elim rfl holds fun p inside => ?_
    obtain ⟨o, mem, rfl⟩ := List.mem_map.mp inside
    exact premises o mem

/-- Zero is answered if one is. -/
def zeroByOne : Rule := { premises := [.one], conclusion := .zero }
/-- One is answered. -/
def one : Rule := { conclusion := .one }
/-- One has another answer. -/
def oneByTwo : Rule := { conclusion := .one, output := .two }
/-- Two is answered. -/
def two : Rule := { conclusion := .two }
/-- Zero is answered if one is not, as the rules say at some moment. -/
def zeroWithoutOne (rules : List Rule) : Rule where
  conclusion := .zero
  condition := .absent (.plain ⟨.node (.inl .one) .nil, .node (.inl .done) .nil⟩) []
    (Derives (ofRules rules) fun _ _ => False)

theorem one_answered {rules : List Rule} (there : one ∈ rules) : Answers rules .one :=
  answers_iff.mpr ⟨one, there, rfl, trivial, rfl, fun _ mem => nomatch mem⟩

/-! ### An answer -/

theorem zero_answered : Answers [zeroByOne, one] .zero := by
  refine answers_iff.mpr ⟨zeroByOne, by simp, rfl, trivial, rfl, fun p mem => ?_⟩
  obtain rfl := List.mem_singleton.mp mem
  exact one_answered (by simp)

/-- **Right**: it stays when an inference comes. -/
theorem answer_stays : Answers [zeroByOne, one, two] .zero :=
  Derives.stays_in_session (l := [zeroByOne, one]) (l' := [zeroByOne, one, two]) (was := Rule.line) (is := Rule.line)
    (steady := Set.univ) (fun _ _ => rfl) (.single ⟨.comes _ two, by simp, by simp⟩) (fun _ _ => id)
    (Derives.stays (F := ofRules [zeroByOne, one]) (F' := said {r | r ∈ [zeroByOne, one] ∧ r ∈ Set.univ} Rule.line)
      (fun (x : {r | r ∈ [zeroByOne, one]}) => ⟨⟨x.1, x.2, trivial⟩, rfl⟩) (fun _ _ => id) zero_answered)

/-- **Wrong**: it is lost when an inference goes on which it rests, though this is not the one that gave it. -/
theorem answer_lost : ¬ Answers [zeroByOne] .zero := by
  intro answered
  obtain ⟨r, mem, _, _, _, premises⟩ := answers_iff.mp answered
  obtain rfl := List.mem_singleton.mp mem
  obtain ⟨r, mem, other, _⟩ := answers_iff.mp (premises .one (by simp [zeroByOne]))
  obtain rfl := List.mem_singleton.mp mem
  cases other

/-! ### No answer, or no other one

With `zeroByOne` alone the question for zero has no answer. On the way the one for one is asked. -/

/-- **Right**: this stays when an inference comes that is for neither of the two. -/
theorem refusal_stays : ¬ Answers [zeroByOne, two] .zero := by
  have asked : ∀ q ∈ ({ask .zero, ask .one} : Set (Question Op)), ¬ two.line.Serves q := by
    rintro _ (rfl | rfl) serves <;> cases (serves_iff.mp serves).1
  refine fun answered => answer_lost ((answers_same (F := ofRules [zeroByOne]) (F' := ofRules [zeroByOne, two])
    (region := {ask .zero, ask .one}) ?_ ?_ ?_ (fun _ _ _ => Iff.rfl) (.inl rfl) _).mpr answered)
  · rintro ⟨r, mem⟩ q inside v _ _ before p after split _
    obtain rfl := List.mem_singleton.mp mem
    have : p ∈ zeroByOne.line.inference.premises := by
      rw [show zeroByOne.line.inference.premises = before ++ p :: after from split]
      exact List.mem_append_right _ (List.mem_cons_self ..)
    obtain rfl := List.mem_singleton.mp this
    rcases inside with rfl | rfl <;> exact .inr rfl
  · rintro q _ ⟨r, mem⟩ _
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨⟨zeroByOne, by simp⟩, rfl⟩
  · rintro q inside ⟨r, mem⟩ serves
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨⟨zeroByOne, by simp⟩, rfl⟩
    · obtain rfl := List.mem_singleton.mp mem
      exact (asked q inside serves).elim

/-- **Wrong**: it is lost when an inference comes for one of them, though not for the question itself. -/
theorem refusal_lost : Answers [zeroByOne, one] .zero := zero_answered

/-- **Wrong**: an answer that was the only one stays an answer, but another one can come. -/
theorem only_lost : (∀ a, Answers [one] .one a → a = .done) ∧ Answers [one, oneByTwo] .one ∧
    Answers [one, oneByTwo] .one .two := by
  refine ⟨fun a answered => ?_, one_answered (by simp),
    answers_iff.mpr ⟨oneByTwo, by simp, rfl, trivial, rfl, fun _ mem => nomatch mem⟩⟩
  obtain ⟨r, mem, _, _, output, _⟩ := answers_iff.mp answered
  obtain rfl := List.mem_singleton.mp mem
  exact output.symm

/-! ### What rests on an absence -/

theorem absent_answered : Answers [zeroWithoutOne []] .zero := by
  refine answers_iff.mpr ⟨zeroWithoutOne [], by simp, rfl, ?_, rfl, fun _ mem => nomatch mem⟩
  rintro ⟨v, _, answered⟩
  have none : Answers [] .one := answered
  obtain ⟨_, mem, _⟩ := answers_iff.mp none
  cases mem

/-- **Wrong**: the answer is lost when an inference comes, though none has gone. The inference that gave it says
something else then, since what it asks to be absent can be derived. -/
theorem absence_lost : ¬ Answers [zeroWithoutOne [one], one] .zero := by
  intro answered
  obtain ⟨r, mem, same, absent, _⟩ := answers_iff.mp answered
  rcases List.mem_cons.mp mem with rfl | mem
  · have there : Answers [one] .one := one_answered (by simp)
    exact absent ⟨Empty.elim, by simp, there⟩
  · obtain rfl := List.mem_singleton.mp mem
    cases same

/-! ### What only a hypothesis answers -/

/-- The question for a point where another one is assumed to have the answer `done`. -/
def askUnder (assumed o : Op) : Question Op := ⟨[], [⟨⟨point assumed, point .done⟩, 0⟩], point o⟩

/-- With `zeroByOne` alone nothing is for one, under any hypotheses. -/
theorem nothing_for_one {q : Question Op} (input : q.input = point .one) (s : (ofRules [zeroByOne]).Site) :
    ¬ ((ofRules [zeroByOne]).line s).Serves q := by
  rintro ⟨v, same, _⟩
  obtain ⟨r, mem⟩ := s
  obtain rfl := List.mem_singleton.mp mem
  rw [input] at same
  cases same

/-- **Right**: zero is answered where one is assumed. -/
theorem zero_where_one_is_assumed :
    Derives (ofRules [zeroByOne]) (fun _ _ => False) (askUnder .one .zero) (point .done) := by
  refine Derives.by_line (F := ofRules [zeroByOne]) (x := zeroByOne.line)
    ⟨⟨zeroByOne, List.mem_singleton.mpr rfl⟩, rfl⟩ Empty.elim rfl trivial ?_
  intro p mem
  obtain rfl := List.mem_singleton.mp mem
  exact (derives_iff_assumed (nothing_for_one rfl) id).mpr ⟨_, List.mem_singleton.mpr rfl, rfl, rfl⟩

/-- **Wrong**: it is not where something else is assumed, so the inference can be left out there. -/
theorem not_where_two_is_assumed (v : zeroByOne.line.Name → Term Op) : ¬ ∀ p ∈ zeroByOne.line.inference.premises,
    Derives (ofRules [zeroByOne]) (fun _ _ => False) (p.question v (askUnder .two .zero)) (p.answer v) := by
  refine Line.ends_unless_assumed (List.mem_singleton.mpr rfl) (nothing_for_one rfl) (fun _ => id) ?_
  rintro h mem same
  obtain rfl := List.mem_singleton.mp mem
  cases same

end Examples

end Mettapedia.GSLT.Compilation.Hosting.Premises.ModedInferences
