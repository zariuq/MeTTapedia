module

public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Data.Set.Lattice.Order
public import Mathlib.Order.FixedPoints

/-!
# A table that its own computation reads

The answers of a call are the least set that its equations close, where the equations may ask for the
answers of the same call.  A computation is a tree (`Tree`): it gives an answer, fails, tries one thing
and then another, or reads: it goes on with each answer of the table, and may read again after that.

The table is computed depth first with one list of answers (`Explore`).  An answer that is in the list
already is dropped.  A reader takes the answers one after another, those included that arrive while it
is reading; it ends when it has come to the end of the list as it then is.  When everything has been
tried and some reader ended before what is now the end of the list, everything is tried once more with
the list as it is; otherwise the table is complete (`Table`).

* `complete`: a completed table holds exactly the least fixed point of the equations.
* `nodup`: it holds each answer once.
* `exists_table`: it is completed whenever the least fixed point is finite, in at most one round more
  than there are answers.
* `one_round`: where the equations first give answers without reading, and then read once and give
  answers without reading again, one round is enough.
* `Control.collecting_is_wrong`: a computation that takes the answers it finds for all that there are
  does not have this property; the same process leaves an answer that the equations do not support.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.SelfReadingTable

variable {A : Type}

/-- What the equations of a call do: give an answer, fail, try one and then another, or go on with each
answer of the call itself. -/
inductive Tree (A : Type) where
  | give (answer : A)
  | fail
  | either (one other : Tree A)
  | read (next : A → Tree A)

/-- The answers of a tree where the call's own answers are `table`. -/
def answers : Tree A → Set A → Set A
  | .give answer, _ => {answer}
  | .fail, _ => ∅
  | .either one other, table => answers one table ∪ answers other table
  | .read next, table => ⋃ answer ∈ table, answers (next answer) table

theorem answers_mono (tree : Tree A) : Monotone (answers tree) := by
  induction tree with
  | give => exact fun _ _ _ => le_rfl
  | fail => exact fun _ _ _ => le_rfl
  | either _ _ one other => exact fun _ _ more => Set.union_subset_union (one more) (other more)
  | read next ih =>
    intro table larger more found inside
    simp only [answers, Set.mem_iUnion] at inside ⊢
    obtain ⟨answer, known, inside⟩ := inside
    exact ⟨answer, more known, ih answer more inside⟩

/-- What the equations give, as a function of the call's own answers. -/
def equations (tree : Tree A) : Set A →o Set A := ⟨answers tree, answers_mono tree⟩

/-- The answers of the call: the least set that the equations close. -/
def meaning (tree : Tree A) : Set A := (equations tree).lfp

theorem answers_meaning (tree : Tree A) : answers tree (meaning tree) = meaning tree :=
  (equations tree).map_lfp

theorem meaning_least {tree : Tree A} {table : Set A} (closed : answers tree table ⊆ table) :
    meaning tree ⊆ table :=
  (equations tree).lfp_le closed

/-! ## The process -/

/-- What is being tried: a tree, or a reader with its place in the list. -/
inductive Work (A : Type) where
  | tree (tree : Tree A)
  | reader (next : A → Tree A) (place : ℕ)

/-- `Explore work list least list' least'`: trying `work` with the answers `list` ends with the answers
`list'`; `least` and `least'` are the smallest places at which a reader has ended before and after. -/
inductive Explore : Work A → List A → ℕ∞ → List A → ℕ∞ → Prop
  | new {answer : A} {list : List A} {least : ℕ∞} (unknown : answer ∉ list) :
      Explore (.tree (.give answer)) list least (list ++ [answer]) least
  | known {answer : A} {list : List A} {least : ℕ∞} (known : answer ∈ list) :
      Explore (.tree (.give answer)) list least list least
  | fail {list : List A} {least : ℕ∞} : Explore (.tree .fail) list least list least
  | either {one other : Tree A} {list list₁ list₂ : List A} {least least₁ least₂ : ℕ∞}
      (first : Explore (.tree one) list least list₁ least₁)
      (second : Explore (.tree other) list₁ least₁ list₂ least₂) :
      Explore (.tree (.either one other)) list least list₂ least₂
  | read {next : A → Tree A} {list list' : List A} {least least' : ℕ∞}
      (reads : Explore (.reader next 0) list least list' least') :
      Explore (.tree (.read next)) list least list' least'
  | ends {next : A → Tree A} {place : ℕ} {list : List A} {least : ℕ∞} (last : list.length ≤ place) :
      Explore (.reader next place) list least list (min least place)
  | goes {next : A → Tree A} {place : ℕ} {list list₁ list₂ : List A} {least least₁ least₂ : ℕ∞}
      (here : place < list.length)
      (this : Explore (.tree (next list[place])) list least list₁ least₁)
      (others : Explore (.reader next (place + 1)) list₁ least₁ list₂ least₂) :
      Explore (.reader next place) list least list₂ least₂

/-- `Table tree rounds list list'`: starting with the answers `list`, the table is completed with the
answers `list'` after so many rounds. -/
inductive Table (tree : Tree A) : ℕ → List A → List A → Prop
  | complete {list list' : List A} {least : ℕ∞} (round : Explore (.tree tree) list ⊤ list' least)
      (all : (list'.length : ℕ∞) ≤ least) : Table tree 1 list list'
  | again {rounds : ℕ} {list list₁ list₂ : List A} {least : ℕ∞}
      (round : Explore (.tree tree) list ⊤ list₁ least) (missed : least < (list₁.length : ℕ∞))
      (rest : Table tree rounds list₁ list₂) : Table tree (rounds + 1) list list₂

/-! ## What a round keeps -/

theorem grows {work : Work A} {list list' : List A} {least least' : ℕ∞}
    (round : Explore work list least list' least') : list <+: list' := by
  induction round with
  | new => exact List.prefix_append _ _
  | known => exact List.prefix_rfl
  | fail => exact List.prefix_rfl
  | either _ _ first second => exact first.trans second
  | read _ ih => exact ih
  | ends => exact List.prefix_rfl
  | goes _ _ _ this others => exact this.trans others

theorem least_falls {work : Work A} {list list' : List A} {least least' : ℕ∞}
    (round : Explore work list least list' least') : least' ≤ least := by
  induction round with
  | new => exact le_rfl
  | known => exact le_rfl
  | fail => exact le_rfl
  | either _ _ first second => exact second.trans first
  | read _ ih => exact ih
  | ends => exact min_le_left _ _
  | goes _ _ _ this others => exact others.trans this

/-- No reader ends before the end of the list with which the round began. -/
theorem least_bounded {work : Work A} {list list' : List A} {least least' : ℕ∞}
    (round : Explore work list least list' least') : min least list.length ≤ least' := by
  induction round with
  | new => exact min_le_left _ _
  | known => exact min_le_left _ _
  | fail => exact min_le_left _ _
  | either first _ one other =>
    exact (le_min one ((min_le_right _ _).trans (ENat.natCast_le_natCast.mpr (grows first).length_le))).trans other
  | read _ ih => exact ih
  | ends last => exact min_le_min_left _ (ENat.natCast_le_natCast.mpr last)
  | goes _ this _ one other =>
    exact (le_min one ((min_le_right _ _).trans (ENat.natCast_le_natCast.mpr (grows this).length_le))).trans other

theorem nodup_explore {work : Work A} {list list' : List A} {least least' : ℕ∞}
    (round : Explore work list least list' least') (once : list.Nodup) : list'.Nodup := by
  induction round with
  | new unknown =>
    refine List.nodup_append.mpr ⟨once, List.nodup_singleton _, ?_⟩
    intro one inside other same equal
    exact unknown (List.mem_singleton.mp same ▸ equal ▸ inside)
  | known => exact once
  | fail => exact once
  | either _ _ first second => exact second (first once)
  | read _ ih => exact ih once
  | ends => exact once
  | goes _ _ _ this others => exact others (this once)

/-- The equations of what is being tried stay inside `table`, when its readers read from there. -/
def Inside (table : Set A) : Work A → Prop
  | .tree tree => answers tree table ⊆ table
  | .reader next _ => ∀ answer ∈ table, answers (next answer) table ⊆ table

theorem sound_explore {table : Set A} {work : Work A} {list list' : List A} {least least' : ℕ∞}
    (round : Explore work list least list' least') (inside : Inside table work)
    (start : ∀ answer ∈ list, answer ∈ table) : ∀ answer ∈ list', answer ∈ table := by
  induction round with
  | new =>
    intro answer found
    rcases List.mem_append.mp found with old | new
    · exact start answer old
    · exact List.mem_singleton.mp new ▸ inside rfl
  | known => exact start
  | fail => exact start
  | either _ _ first second =>
    exact second (Set.subset_union_right.trans inside) (first (Set.subset_union_left.trans inside) start)
  | read _ ih =>
    refine ih (fun answer known found member => inside ?_) start
    simp only [answers, Set.mem_iUnion]
    exact ⟨answer, known, member⟩
  | ends => exact start
  | goes here _ _ this others =>
    exact others inside (this (inside _ (start _ (List.getElem_mem here))) start)

/-! ## The table is right -/

/-- What a round has tried is closed under the final list, where no reader ended before its end. -/
theorem closed_explore {work : Work A} {list list' : List A} {least least' : ℕ∞}
    (round : Explore work list least list' least') {final : List A} (part : list' <+: final)
    (all : (final.length : ℕ∞) ≤ least') :
    match work with
    | .tree tree => answers tree {answer | answer ∈ final} ⊆ {answer | answer ∈ final}
    | .reader next place => ∀ at' (there : at' < final.length), place ≤ at' →
        answers (next final[at']) {answer | answer ∈ final} ⊆ {answer | answer ∈ final} := by
  induction round with
  | new =>
    intro found same
    rw [Set.mem_singleton_iff.mp same]
    exact part.subset (List.mem_append_right _ (List.mem_singleton_self _))
  | known known =>
    intro found same
    rw [Set.mem_singleton_iff.mp same]
    exact part.subset known
  | fail => exact fun _ never => never.elim
  | either _ second first' second' =>
    exact Set.union_subset (first' ((grows second).trans part) (all.trans (least_falls second)))
      (second' part all)
  | read _ ih =>
    intro found inside
    simp only [answers, Set.mem_iUnion] at inside
    obtain ⟨answer, known, inside⟩ := inside
    obtain ⟨at', there, rfl⟩ := List.mem_iff_getElem.mp known
    exact ih part all at' there (Nat.zero_le _) inside
  | ends =>
    intro at' there later
    have : final.length ≤ _ := ENat.natCast_le_natCast.mp (all.trans (min_le_right _ _))
    omega
  | goes here this others this' others' =>
    intro at' there later
    rcases Nat.eq_or_lt_of_le later with rfl | later
    · have same := ((grows this).trans ((grows others).trans part)).getElem here
      rw [← same]
      exact this' ((grows others).trans part) (all.trans (least_falls others))
    · exact others' part all at' there later

/-- **A completed table holds exactly the answers of the call.** -/
theorem complete_from {tree : Tree A} {rounds : ℕ} {list list' : List A}
    (table : Table tree rounds list list') (start : ∀ answer ∈ list, answer ∈ meaning tree) :
    {answer | answer ∈ list'} = meaning tree := by
  induction table with
  | complete round all =>
    exact Set.Subset.antisymm (sound_explore round (answers_meaning tree).le start)
      (meaning_least (closed_explore round List.prefix_rfl all))
  | again round _ _ ih => exact ih (sound_explore round (answers_meaning tree).le start)

theorem complete {tree : Tree A} {rounds : ℕ} {list : List A} (table : Table tree rounds [] list) :
    {answer | answer ∈ list} = meaning tree :=
  complete_from table (by simp)

/-- **It holds each answer once.** -/
theorem nodup {tree : Tree A} {rounds : ℕ} {list list' : List A} (table : Table tree rounds list list')
    (once : list.Nodup) : list'.Nodup := by
  induction table with
  | complete round _ => exact nodup_explore round once
  | again round _ _ ih => exact ih (nodup_explore round once)

/-! ## It is completed -/

theorem length_le {table : Finset A} {list : List A} (once : list.Nodup)
    (inside : ∀ answer ∈ list, answer ∈ table) : list.length ≤ table.card := by
  classical
  rw [← List.toFinset_card_of_nodup once]
  exact Finset.card_le_card fun answer member => inside answer (List.mem_toFinset.mp member)

theorem exists_explore (table : Finset A) (tree : Tree A) (closed : answers tree table ⊆ table)
    (list : List A) (least : ℕ∞) (once : list.Nodup) (inside : ∀ answer ∈ list, answer ∈ table) :
    ∃ list' least', Explore (.tree tree) list least list' least' := by
  classical
  induction tree generalizing list least with
  | give answer =>
    by_cases known : answer ∈ list
    · exact ⟨_, _, .known known⟩
    · exact ⟨_, _, .new known⟩
  | fail => exact ⟨_, _, .fail⟩
  | either one other first second =>
    obtain ⟨list₁, least₁, one'⟩ := first (Set.subset_union_left.trans closed) list least once inside
    have closed₁ : Inside (table : Set A) (.tree one) := Set.subset_union_left.trans closed
    obtain ⟨list₂, least₂, other'⟩ := second (Set.subset_union_right.trans closed) list₁ least₁
      (nodup_explore one' once) (sound_explore one' closed₁ inside)
    exact ⟨_, _, .either one' other'⟩
  | read next ih =>
    have each : ∀ answer ∈ (table : Set A), answers (next answer) table ⊆ table := by
      intro answer known found member
      apply closed
      simp only [answers, Set.mem_iUnion]
      exact ⟨answer, known, member⟩
    have reads : ∀ left place (list : List A) (least : ℕ∞), table.card - place = left → list.Nodup →
        (∀ answer ∈ list, answer ∈ table) →
        ∃ list' least', Explore (.reader next place) list least list' least' := by
      intro left
      induction left using Nat.strong_induction_on with
      | _ left more =>
        intro place list least measure once inside
        by_cases last : list.length ≤ place
        · exact ⟨_, _, .ends last⟩
        · have here : place < list.length := not_le.mp last
          have few := length_le once inside
          have member : list[place] ∈ (table : Set A) := inside _ (List.getElem_mem here)
          obtain ⟨list₁, least₁, this⟩ := ih list[place] (each _ member) list least once inside
          obtain ⟨list₂, least₂, others⟩ := more (table.card - (place + 1)) (by omega) (place + 1) list₁
            least₁ rfl (nodup_explore this once)
            (sound_explore (table := (table : Set A)) this (each _ member) inside)
          exact ⟨_, _, .goes here this others⟩
    obtain ⟨list', least', done⟩ := reads _ 0 list least rfl once inside
    exact ⟨_, _, .read done⟩

/-- **The table is completed when the call has finitely many answers**, in at most one round more than
there are answers. -/
theorem exists_table (tree : Tree A) (finite : (meaning tree).Finite) :
    ∃ rounds list, Table tree rounds [] list ∧ rounds ≤ finite.toFinset.card + 1 := by
  have closed : answers tree finite.toFinset ⊆ finite.toFinset := by
    rw [Set.Finite.coe_toFinset]
    exact (answers_meaning tree).le
  have from' : ∀ left (list : List A), finite.toFinset.card - list.length = left → list.Nodup →
      (∀ answer ∈ list, answer ∈ finite.toFinset) →
      ∃ rounds list', Table tree rounds list list' ∧ rounds ≤ left + 1 := by
    intro left
    induction left using Nat.strong_induction_on with
    | _ left more =>
      intro list measure once inside
      obtain ⟨list₁, least, round⟩ := exists_explore finite.toFinset tree closed list ⊤ once inside
      by_cases all : (list₁.length : ℕ∞) ≤ least
      · exact ⟨1, _, .complete round all, by omega⟩
      · have missed := not_le.mp all
        have once₁ := nodup_explore round once
        have inside₁ : ∀ answer ∈ list₁, answer ∈ finite.toFinset :=
          sound_explore (table := (finite.toFinset : Set A)) round closed inside
        have few := length_le once₁ inside₁
        have longer : list.length < list₁.length := by
          have bound := least_bounded round
          rw [top_inf_eq] at bound
          exact ENat.natCast_lt_natCast.mp (bound.trans_lt missed)
        obtain ⟨rounds, list₂, rest, count⟩ := more (finite.toFinset.card - list₁.length) (by omega) list₁
          rfl once₁ inside₁
        exact ⟨rounds + 1, _, .again round missed rest, by omega⟩
  obtain ⟨rounds, list, table, count⟩ := from' _ [] rfl List.nodup_nil (by simp)
  exact ⟨rounds, list, table, by simpa using count⟩

/-! ## One round -/

/-- A tree that never reads. -/
def Quiet : Tree A → Prop
  | .give _ => True
  | .fail => True
  | .either one other => Quiet one ∧ Quiet other
  | .read _ => False

theorem quiet_explore {tree : Tree A} (quiet : Quiet tree) {list list' : List A} {least least' : ℕ∞}
    (round : Explore (.tree tree) list least list' least') : least' = least := by
  induction tree generalizing list list' least least' with
  | give => cases round <;> rfl
  | fail => cases round; rfl
  | either one other first second =>
    cases round with
    | either one' other' => rw [second quiet.2 other', first quiet.1 one']
  | read => exact quiet.elim

theorem quiet_reader {next : A → Tree A} (quiet : ∀ answer, Quiet (next answer)) {work : Work A}
    {list list' : List A} {least least' : ℕ∞} (round : Explore work list least list' least')
    {place : ℕ} (reads : work = .reader next place) : min least list'.length ≤ least' := by
  induction round generalizing place with
  | new => cases reads
  | known => cases reads
  | fail => cases reads
  | either => cases reads
  | read => cases reads
  | ends last => exact min_le_min_left _ (ENat.natCast_le_natCast.mpr last)
  | goes _ this _ _ others =>
    cases reads
    have same := quiet_explore (quiet _) this
    exact same ▸ others rfl

/-- **One round is enough** where the equations first give answers without reading, and then read once
and give answers without reading again: each answer meets the rest of the equation once. -/
theorem one_round {base : Tree A} {next : A → Tree A} (first : Quiet base)
    (quiet : ∀ answer, Quiet (next answer)) {list list' : List A} {least : ℕ∞}
    (round : Explore (.tree (.either base (.read next))) list ⊤ list' least) :
    Table (.either base (.read next)) 1 list list' := by
  refine .complete round ?_
  cases round with
  | either one other =>
    cases other with
    | read reads =>
      have same := quiet_explore first one
      subst same
      simpa using quiet_reader quiet reads rfl

/-! ## Controls -/

namespace Control

/-- The places that can be reached from 0 where each leads to the next, up to 2. -/
def reach : Tree ℕ := .either (.give 0) (.read fun place => if place < 2 then .give (place + 1) else .fail)

example : Table reach 1 [] [0, 1, 2] := by
  refine one_round (base := .give 0) (least := min ⊤ (3 : ℕ)) trivial (fun place => ?_) ?_
  · by_cases small : place < 2 <;> simp [small, Quiet]
  refine .either (list₁ := [0]) (least₁ := ⊤) (.new (by simp)) (.read ?_)
  refine .goes (list₁ := [0, 1]) (least₁ := ⊤) (by simp) (.new (answer := 1) (list := [0]) (by simp)) ?_
  refine .goes (list₁ := [0, 1, 2]) (least₁ := ⊤) (by simp)
    (.new (answer := 2) (list := [0, 1]) (by simp)) ?_
  exact .goes (list₁ := [0, 1, 2]) (least₁ := ⊤) (by simp) .fail (.ends (by simp))

/-- The recursion first: the reader finds nothing yet, and a second round is needed. -/
def reachLate : Tree ℕ := .either (.read fun place => if place < 1 then .give (place + 1) else .fail) (.give 0)

example : Table reachLate 2 [] [0, 1] := by
  refine .again (list₁ := [0]) (least := min ⊤ (0 : ℕ)) ?_ (by simpa using ENat.natCast_lt_natCast.mpr one_pos) ?_
  · exact .either (list₁ := []) (.read (.ends (by simp))) (.new (answer := 0) (list := []) (by simp))
  refine .complete (least := min ⊤ (2 : ℕ))
    (.either (list₁ := [0, 1]) (.read ?_) (.known (by simp))) (by simp)
  refine .goes (list₁ := [0, 1]) (least₁ := ⊤) (by simp) (.new (answer := 1) (list := [0]) (by simp)) ?_
  exact .goes (list₁ := [0, 1]) (least₁ := ⊤) (by simp) .fail (.ends (by simp))

/-- Equations of which one asks for all answers at once: `false` where there is none, and `true`. -/
def askAll (table : Set Bool) : Set Bool := {answer | (answer = false ∧ table = ∅) ∨ answer = true}

/-- The only set that these equations support is `{true}`. -/
theorem askAll_supported {table : Set Bool} : askAll table = table ↔ table = {true} := by
  constructor
  · intro fixed
    have some' : true ∈ table := fixed ▸ (Or.inr rfl : true ∈ askAll table)
    ext answer
    constructor
    · intro member
      rw [← fixed] at member
      rcases member with ⟨-, never⟩ | is
      · exact absurd some' (never ▸ Set.notMem_empty true)
      · exact is
    · rintro rfl
      exact some'
  · rintro rfl
    ext answer
    simp [askAll]

/-- **A computation that takes the answers it finds for all that there are is wrong**: tried in this
order, the first equation finds none and gives `false`, the second gives `true`, and `false` stays. -/
theorem collecting_is_wrong :
    askAll ∅ ∪ askAll (askAll ∅) ≠ {true} := by
  intro same
  have : false ∈ ({true} : Set Bool) := same ▸ Or.inl (Or.inl ⟨rfl, rfl⟩)
  simp at this

end Control

end Mettapedia.Machines.SelfReadingTable
