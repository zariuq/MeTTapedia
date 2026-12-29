module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.CollectionsOfAnswers
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.DigestsOfThePast
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.OtherGoals

/-!
# Collections beside any other goals

`CollectionsOfAnswers` says what is true of a language in which there are collections. This module adds
them to a language that has none. Take a small language, and any goals beside it (`OtherGoals`), which
write, add clauses, catch errors or run a cleanup. A goal that the small language does not know may ask
for a collection (`Gatherings.asks`), as a call of `findall/3` does. The goals whose answers are
collected are goals of the small language, or any of the others, or ask for collections in their turn.

## What is proved

* `collecting_in`: in the larger language the goals of collections do what they are meant to do. So all
  that `CollectionsOfAnswers` says is true of it.
* `OtherGoals.collectingWith`: collections beside other goals are other goals again. So what is proved of
  a small language beside any goals holds beside collections, too.
* `collecting_nests`: if the other goals keep scopes nested, they do so with collections among them. So
  the search may be run on a stack.
* `collecting_act`, `collecting_stands`, `collecting_catches`, `collecting_ask`: if the other goals cannot
  tell related stores apart, they cannot with collections among them (`SeesNoMore`). So whatever may be
  put in the place of a goal because nobody can tell, may be put there inside a collection, too.
* **`collecting_running`: the search that keeps the state of a collector for each collection, and no
  list, goes on for the search with the whole history**: the same is seen in the same order and number,
  and the end is the same, in the same number of steps.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment

open Mettapedia.Machines.CreditSimulation
open Mettapedia.Algebra.Collections (Collector)

/-- What goals do when others come after them is the same in two languages, if the goals catch the same
errors there. -/
theorem GoalLanguage.andThen_congr {G : Type → Type} [Scoped G] {σ ω ε S : Type}
    {L L' : GoalLanguage G σ ω ε} (catches : L.catches = L'.catches) (K : List (G S))
    (m : Move (Agenda G σ) ω ε S) : L.andThen K m = L'.andThen K m := by
  cases m with
  | raise e => simp only [GoalLanguage.andThen, unwind_congr catches]
  | _ => rfl

/-! ## The goals -/

/-- **The goals of collections, beside the goals `O`.** `Q` says what a collection is asked for. None of
these goals names a scope. -/
inductive Collecting (Q : Type) (O : Type → Type) (S : Type) : Type where
  | other (a : O S)
  | collect (q : Q)
  | gather (n : ℕ) (q : Q)
  | item (n : ℕ) (q : Q)
  | close (n : ℕ) (q : Q)

section Goals

variable {Q T V W W' σ ω ω₀ ε : Type} {G₀ O : Type → Type} [Scoped G₀] [Scoped O]

instance : Scoped (Collecting Q O) where
  rename f
    | .other a => .other (rename f a)
    | .collect q => .collect q
    | .gather n q => .gather n q
    | .item n q => .item n q
    | .close n q => .close n q
  Mentions
    | .other a, s => Mentions a s
    | _, _ => False
  rename_id a := by
    cases a with
    | other a => exact congrArg Collecting.other (Scoped.rename_id a)
    | _ => rfl
  rename_rename g f a := by
    cases a with
    | other a => exact congrArg Collecting.other (Scoped.rename_rename g f a)
    | _ => rfl
  mentions_rename := by
    rintro S S' f a s mentioned
    cases a with
    | other a => exact Scoped.mentions_rename (b := a) mentioned
    | _ => exact mentioned.elim
  restrict a P inside := by
    cases a with
    | other a =>
        obtain ⟨a', same⟩ := Scoped.restrict a P inside
        exact ⟨.other a', congrArg Collecting.other same⟩
    | collect q => exact ⟨.collect q, rfl⟩
    | gather n q => exact ⟨.gather n q, rfl⟩
    | item n q => exact ⟨.item n q, rfl⟩
    | close n q => exact ⟨.close n q, rfl⟩

/-- A goal without collections, read as one beside them. -/
def besides : Reading (EitherForm G₀ O) (EitherForm G₀ (Collecting Q O)) where
  read
    | .inl a => .inl a
    | .inr a => .inr (.other a)
  rename_read f b := by cases b <;> rfl

/-- **What collections there are** beside a small language with the goals `G₀` and other goals `O`; see
`Collections`. `asks S a τ`: the goal `a` of the small language, which the small language does not know,
asks for a collection. -/
structure Gatherings (G₀ O : Type → Type) [Scoped G₀] [Scoped O] (Q T V W σ ε : Type) where
  kind : Q → T
  collector : T → Collector V W ε
  value : Q → σ → V
  body : Q → σ → ∀ S : Type, S → List (EitherForm G₀ O S)
  result : Q → W → σ → Except ε (Option σ)
  asks : ∀ S : Type, G₀ S → σ → Option Q
  body_rename : ∀ (q : Q) (τ : σ) {S S' : Type} (f : S → S') (s : S),
    (body q τ S s).map (rename f) = body q τ S' (f s)
  asks_rename : ∀ {S S' : Type} (f : S → S') (a : G₀ S) (τ : σ),
    asks S' (rename f a) τ = asks S a τ

/-- What is shown besides the notes of collections. -/
def plainly (found : List (ω ⊕ Note T V)) : List ω := found.filterMap Sum.getLeft?

namespace Gatherings

variable (D : Gatherings G₀ O Q T V W σ ε)

variable (ω) in
/-- The collections of the larger language. -/
def collections :
    Collections (EitherForm G₀ (Collecting Q O)) Q T V W σ (ω ⊕ Note T V) ε where
  kind := D.kind
  collector := D.collector
  value := D.value
  body q τ S s := (D.body q τ S s).map besides.read
  result := D.result
  collect q _ := .inr (.collect q)
  gather n q _ := .inr (.gather n q)
  item n q _ := .inr (.item n q)
  close n q _ := .inr (.close n q)
  shown := .inr
  note := Sum.getRight?
  note_shown _ := rfl
  body_rename q τ S S' f s := by
    rw [← D.body_rename q τ f s, List.map_map, List.map_map]
    exact List.map_congr_left fun a _ => besides.rename_read f a
  gather_rename _ _ _ _ _ := rfl
  item_rename _ _ _ _ _ := rfl
  close_rename _ _ _ _ _ := rfl

variable (others : OtherGoals G₀ O σ ω ε)

/-- What the goals beside the small language do, if `past` is what is known of the collections, and
`before` has been shown besides. -/
def act (past : Past Q V σ ε) (before : List ω) {S : Type} :
    Collecting Q O S → σ → Move (Agenda (EitherForm G₀ (Collecting Q O)) σ) (ω ⊕ Note T V) ε S
  | .other a, τ => (others.act before S a τ).map (besides.agenda σ) .inl
  | .collect q, τ => (D.collections ω).opens past q τ
  | .gather n q, τ => (D.collections ω).searches n q τ
  | .item n q, τ => (D.collections ω).takes past n q τ
  | .close n q, τ => past.ends n q τ

/-- What is done in the place of a goal of the small language that raises an error there. -/
def stands (before : List ω) {S : Type} (a : G₀ S) (e : ε) (τ : σ) :
    Move (Agenda (EitherForm G₀ (Collecting Q O)) σ) (ω ⊕ Note T V) ε S :=
  match D.asks S a τ with
  | some q => .next ⟨[.inr (.collect q)], τ⟩
  | none => (others.stands before S a e τ).map (besides.agenda σ) .inl

end Gatherings

/-! ### Scopes are only names to the goals of collections -/

/-- The moves of the four goals are the same whatever the names of the scopes are. -/
theorem Collections.moves_rename {G : Type → Type} [Scoped G] {C : Collections G Q T V W σ ω ε}
    {S S' : Type} (past : Past Q V σ ε) (q : Q) (τ : σ) (f : S → S') :
    C.opens past q τ = (C.opens past q τ : Move (Agenda G σ) ω ε S).rename f ∧
      ∀ n, C.searches n q τ = (C.searches n q τ : Move (Agenda G σ) ω ε S).rename f ∧
        C.takes past n q τ = (C.takes past n q τ : Move (Agenda G σ) ω ε S).rename f ∧
          past.ends n q τ = (past.ends n q τ : Move (Agenda G σ) ω ε S).rename f := by
  refine ⟨?_, fun n => ⟨?_, ?_, ?_⟩⟩
  · simp only [opens, Move.rename, List.map_cons, List.map_nil, renameItem_inl, renameItem_inr,
      rename_agenda, C.gather_rename]
  · simp only [searches, Move.rename, rename_agenda, List.map_append, List.map_cons, List.map_nil,
      C.body_rename, C.item_rename, C.close_rename]
    rfl
  · unfold takes
    rcases past.finds n q (C.value q τ) with _ | _ | e <;> rfl
  · unfold Past.ends
    rcases past.comes n q τ with e | _ | τ' <;> rfl

/-! ## The larger language -/

/-- **Collections beside other goals are other goals again.** `past` and `before` say how the goals read
the past: what is known of the collections, and what has been shown besides. -/
def OtherGoals.collectingWith (others : OtherGoals G₀ O σ ω ε) (D : Gatherings G₀ O Q T V W σ ε)
    (past : List (ω ⊕ Note T V) → Past Q V σ ε) (before : List (ω ⊕ Note T V) → List ω) :
    OtherGoals G₀ (Collecting Q O) σ (ω ⊕ Note T V) ε where
  act found _ a τ := D.act others (past found) (before found) a τ
  stands found _ a e τ := D.stands others (before found) a e τ
  catches S e
    | .other a => (others.catches S e a).map fun r => (r.1, (besides.agenda σ).read r.2)
    | _ => none
  ask S
    | .other a => (others.ask S a).map fun q =>
        (q.1, q.2.1.map besides.read, q.2.2.map besides.read)
    | _ => none
  act_rename found S S' f a τ := by
    have moves := fun q => Collections.moves_rename (C := D.collections ω) (past found) q τ f
    cases a with
    | other a =>
        change (others.act _ S' (rename f a) τ).map _ _ = _
        rw [others.act_rename]
        exact Move.map_rename (besides.agenda σ) Sum.inl f _
    | collect q => exact (moves q).1
    | gather n q => exact ((moves q).2 n).1
    | item n q => exact ((moves q).2 n).2.1
    | close n q => exact ((moves q).2 n).2.2
  stands_rename found S S' f a e τ := by
    unfold Gatherings.stands
    rw [D.asks_rename]
    cases D.asks S a τ with
    | some q => rfl
    | none =>
        dsimp only
        rw [others.stands_rename]
        exact Move.map_rename (besides.agenda σ) Sum.inl f _
  catches_rename := by
    rintro S S' f e (a | q | ⟨n, q⟩ | ⟨n, q⟩ | ⟨n, q⟩)
    · change (others.catches S' e (rename f a)).map _ = ((others.catches S e a).map _).map _
      rw [others.catches_rename]
      cases others.catches S e a with
      | none => rfl
      | some r => exact congrArg (fun b => some (f r.1, b)) ((besides.agenda σ).rename_read f r.2).symm
    all_goals rfl
  ask_rename := by
    rintro S S' f (a | q | ⟨n, q⟩ | ⟨n, q⟩ | ⟨n, q⟩)
    · change (others.ask S' (rename f a)).map _ = ((others.ask S a).map _).map _
      rw [others.ask_rename]
      cases others.ask S a with
      | none => rfl
      | some r =>
          have both : ∀ l : List (EitherForm G₀ O S), (l.map (rename f)).map (besides (Q := Q)).read =
              (l.map besides.read).map (rename f) := fun l => by
            rw [List.map_map, List.map_map]
            exact List.map_congr_left fun a _ => (besides.rename_read f a).symm
          simp only [Option.map_some, both]
    all_goals rfl

/-- **Collections beside other goals**, which read the past off all that has been shown. -/
abbrev OtherGoals.collecting (others : OtherGoals G₀ O σ ω ε)
    (D : Gatherings G₀ O Q T V W σ ε) : OtherGoals G₀ (Collecting Q O) σ (ω ⊕ Note T V) ε :=
  others.collectingWith D
    (fun found => (D.collections ω).past ((D.collections ω).records found)) plainly

section Language

variable (others : OtherGoals G₀ O σ ω ε) (D : Gatherings G₀ O Q T V W σ ε)
  (parts : List ω → GoalLanguage G₀ σ ω₀ ε) (f : ω₀ → ω) (answer : σ → ω)

/-- **The small language with collections and the other goals beside it.** What is shown besides the
notes of collections decides what the small language does. -/
abbrev collectingLanguage : GoalLanguage (EitherForm G₀ (Collecting Q O)) σ (ω ⊕ Note T V) ε :=
  (others.collecting D).language (fun found => parts (plainly found)) (fun o => .inl (f o))
    fun τ => .inl (answer τ)

/-- **The goals of collections do what they are meant to do**, whatever the other goals ask. -/
theorem collecting_in : (D.collections ω).In (collectingLanguage others D parts f answer)
    (others.collecting D).questions where
  collect _ _ _ _ := rfl
  gather _ _ _ _ _ := rfl
  item _ _ _ _ _ := rfl
  close _ _ _ _ _ := rfl
  passes _ _ _ _ := rfl
  collect_silent _ _ := rfl
  gather_silent _ _ _ := rfl
  item_silent _ _ _ := rfl
  close_silent _ _ _ := rfl

variable {parts} in
theorem collecting_natural (natural : ∀ found, (parts found).Natural) :
    (collectingLanguage others D parts f answer).Natural :=
  (others.collecting D).natural fun found => natural (plainly found)

/-! ### Without the lists -/

variable {D}

variable (s : (D.collections ω).Service W') in
/-- **What a machine keeps of the past**, if it runs the collectors of the service `s`: what has been
shown besides the notes, and the state of its collector for each collection. The notes are not seen from
outside. -/
def serviceDigest : Digest (ω ⊕ Note T V) ω (List ω × List s.Running) where
  look := Sum.getLeft?
  start := ([], [])
  add h o := (h.1 ++ o.getLeft?.toList, s.keep h.2 o)

theorem serviceDigest_of (s : (D.collections ω).Service W') (found : List (ω ⊕ Note T V)) :
    (serviceDigest s).of found = (plainly found, found.foldl s.keep []) := by
  induction found using List.reverseRecOn with
  | nil => rfl
  | append_singleton found o ih =>
      have one : (serviceDigest s).of (found ++ [o]) =
          (serviceDigest s).add ((serviceDigest s).of found) o := by
        simp only [Digest.of, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [one, ih, List.foldl_append]
      refine Prod.ext ?_ rfl
      change plainly found ++ o.getLeft?.toList = plainly (found ++ [o])
      rcases o with o | o <;> simp [plainly, List.filterMap_append]

/-- The rules of the larger language, for somebody who knows only what is kept. -/
def keptRules (s : (D.collections ω).Service W') (h : List ω × List s.Running) :
    Rules (Agenda (EitherForm G₀ (Collecting Q O)) σ) (ω ⊕ Note T V) ε :=
  ((others.collectingWith D (fun _ => s.past h.2) fun _ => h.1).language
    (fun _ => parts h.1) (fun o => .inl (f o)) fun τ => .inl (answer τ)).rules []

/-- **The goal knows its collection.** If it asks for one, this is served; and if it has a number, the
collection with this number was opened with the kind of its request, as the `records` say. -/
def Attached (s : (D.collections ω).Service W') (records : List (T × List V)) {S : Type} :
    EitherForm G₀ (Collecting Q O) S → Prop
  | .inl _ => True
  | .inr (.other _) => True
  | .inr (.collect q) => s.serves q
  | .inr (.gather n q) => s.serves q ∧ ∃ xs, records[n]? = some (D.kind q, xs)
  | .inr (.item n q) => s.serves q ∧ ∃ xs, records[n]? = some (D.kind q, xs)
  | .inr (.close n q) => s.serves q ∧ ∃ xs, records[n]? = some (D.kind q, xs)

/-- So do all goals of a branch. -/
def AllAttached (s : (D.collections ω).Service W') (records : List (T × List V)) {S : Type}
    (b : Agenda (EitherForm G₀ (Collecting Q O)) σ S) : Prop := ∀ a ∈ b.goals, Attached s records a

/-- What is kept is enough for a branch whose goals know their collections. -/
theorem collecting_reads (s : (D.collections ω).Service W') (found : List (ω ⊕ Note T V)) {S : Type}
    {b : Agenda (EitherForm G₀ (Collecting Q O)) σ S}
    (knows : AllAttached s ((D.collections ω).records found) b) :
    (collectingLanguage others D parts f answer).rules found S b =
      keptRules others parts f answer s ((serviceDigest s).of found) S b := by
  rw [serviceDigest_of]
  obtain ⟨_ | ⟨a, K⟩, τ⟩ := b
  · rfl
  · have act : (collectingLanguage others D parts f answer).act found S a τ =
        ((others.collectingWith D (fun _ => s.past (found.foldl s.keep []))
          fun _ => plainly found).language (fun _ => parts (plainly found)) (fun o => .inl (f o))
            fun τ => .inl (answer τ)).act [] S a τ := by
      have first := knows a (List.mem_cons_self ..)
      rcases a with p | a | q | ⟨n, q⟩ | ⟨n, q⟩ | ⟨n, q⟩
      · rfl
      · rfl
      · change (D.collections ω).opens _ q τ = (D.collections ω).opens _ q τ
        unfold Collections.opens
        rw [s.past_opened]
      · rfl
      · obtain ⟨served, xs, here⟩ := first
        change (D.collections ω).takes _ n q τ = (D.collections ω).takes _ n q τ
        unfold Collections.takes
        rw [s.past_finds_eq served here]
      · obtain ⟨served, xs, here⟩ := first
        change Past.ends _ n q τ = Past.ends _ n q τ
        unfold Past.ends
        rw [s.past_comes_eq served here]
    change GoalLanguage.andThen _ K ((collectingLanguage others D parts f answer).act found S a τ) =
      GoalLanguage.andThen _ K _
    rw [act]
    refine GoalLanguage.andThen_congr ?_ K _
    rfl

/-! ### Goals know their collections -/

section Occur

variable {s : (D.collections ω).Service W'} {records : List (T × List V)} {S S' : Type}

theorem allAttached_rename (g : S → S') (b : Agenda (EitherForm G₀ (Collecting Q O)) σ S) :
    AllAttached s records (rename g b) ↔ AllAttached s records b := by
  have one : ∀ a : EitherForm G₀ (Collecting Q O) S,
      Attached s records (rename g a) ↔ Attached s records a := by
    rintro (a | a | q | ⟨n, q⟩ | ⟨n, q⟩ | ⟨n, q⟩) <;> exact Iff.rfl
  constructor
  · exact fun all a member => (one a).mp (all _ (List.mem_map_of_mem member))
  · intro all a' member
    obtain ⟨a, inside, rfl⟩ := List.mem_map.mp member
    exact (one a).mpr (all a inside)

/-- What a goal knows of its collection stays true when more is shown. -/
theorem attached_later {found : List (ω ⊕ Note T V)} {a : EitherForm G₀ (Collecting Q O) S}
    (knows : Attached s ((D.collections ω).records found) a) (log : List (ω ⊕ Note T V)) :
    Attached s ((D.collections ω).records (found ++ log)) a := by
  rcases a with a | a | q | ⟨n, q⟩ | ⟨n, q⟩ | ⟨n, q⟩
  · trivial
  · trivial
  · exact knows
  all_goals
    obtain ⟨served, xs, here⟩ := knows
    exact ⟨served, _, Collections.records_getElem here log⟩

/-- Goals without collections have none to know. -/
theorem besides_attached (goals : List (EitherForm G₀ O S)) :
    ∀ a ∈ goals.map (besides (Q := Q)).read, Attached s records a := by
  intro _ member
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp member
  rcases a with a | a <;> trivial

theorem moves_attached (m : Move (Agenda (EitherForm G₀ O) σ) ω ε S) :
    (m.map ((besides (Q := Q)).agenda σ) (Sum.inl (β := Note T V))).All
      (AllAttached s records) := by
  cases m with
  | answer o => trivial
  | raise e => trivial
  | next b => exact besides_attached b.goals
  | commit s b => exact besides_attached b.goals
  | fork b b' => exact ⟨besides_attached b.goals, besides_attached b'.goals⟩
  | split xs =>
      intro b member
      obtain ⟨x, -, shape⟩ := List.mem_map.mp member
      cases x with
      | inl o => cases shape
      | inr b₀ =>
          obtain rfl := Sum.inr.inj shape
          exact besides_attached b₀.goals

variable (closed : ∀ {S : Type} {p : G₀ S} {τ : σ} {q : Q}, D.asks S p τ = some q → s.serves q)

include closed in
/-- **If goals know their collections, so do those that come of them**, but for the one that opens a
collection (`plain`). Calls may ask only for collections that are served (`closed`). -/
theorem collecting_attached (found : List (ω ⊕ Note T V))
    {b : Agenda (EitherForm G₀ (Collecting Q O)) σ S} (knows : AllAttached s records b)
    (plain : ∀ q K, b.goals ≠ .inr (.collect q) :: K) :
    ((collectingLanguage others D parts f answer).rules found S b).All (AllAttached s records) := by
  obtain ⟨_ | ⟨a, K⟩, τ⟩ := b
  · intro b member
    cases List.mem_singleton.mp member
  have first := knows a (List.mem_cons_self ..)
  have rest : ∀ a ∈ K, Attached s records a := fun a member =>
    knows a (List.mem_cons_of_mem _ member)
  -- what the first goal leaves
  have act : ((collectingLanguage others D parts f answer).act found S a τ).All
      (AllAttached s records) := by
    rcases a with p | a | q | ⟨n, q⟩ | ⟨n, q⟩ | ⟨n, q⟩
    · change Move.All _ ((others.collecting D).first (fun o => .inl (f o)) found p τ
        ((parts (plainly found)).act [] S p τ))
      generalize (parts (plainly found)).act [] S p τ = m
      have small : ∀ goals : List (G₀ S), ∀ a ∈ goals.map
          (firstForm (B₂ := Collecting Q O)).read, Attached s records a := by
        intro goals _ member
        obtain ⟨a, -, rfl⟩ := List.mem_map.mp member
        trivial
      cases m with
      | raise e =>
          change Move.All _ (D.stands others (plainly found) p e τ)
          unfold Gatherings.stands
          cases asked : D.asks S p τ with
          | some q =>
              intro a member
              obtain rfl := List.mem_singleton.mp member
              exact closed asked
          | none => exact moves_attached _
      | answer o => trivial
      | next b => exact small b.goals
      | commit s b => exact small b.goals
      | fork b b' =>
          refine ⟨?_, small b'.goals⟩
          intro _ member
          obtain ⟨a, -, rfl⟩ := List.mem_map.mp member
          trivial
      | split xs =>
          intro b member
          obtain ⟨x, -, shape⟩ := List.mem_map.mp member
          cases x with
          | inl o => cases shape
          | inr b₀ =>
              obtain rfl := Sum.inr.inj shape
              intro _ member
              obtain ⟨a, -, rfl⟩ := List.mem_map.mp member
              trivial
    · exact moves_attached _
    · exact absurd rfl (plain q K)
    · refine ⟨fun a member => ?_, fun a member => ?_⟩
      · rcases List.mem_append.mp member with member | member
        · exact besides_attached _ a member
        · obtain rfl := List.mem_singleton.mp member
          exact first
      · obtain rfl := List.mem_singleton.mp member
        exact first
    · change Move.All _ ((D.collections ω).takes _ n q τ)
      unfold Collections.takes
      split
      · intro b member
        cases List.mem_singleton.mp member
      · trivial
      · intro b member
        cases member
    · change Move.All _ (Past.ends _ n q τ)
      unfold Past.ends
      split
      · intro a member
        cases member
      · intro b member
        cases member
      · trivial
  -- and what comes after it
  have after : ∀ {S' : Type} {b : Agenda (EitherForm G₀ (Collecting Q O)) σ S'}
      {K' : List (EitherForm G₀ (Collecting Q O) S')}, AllAttached s records b →
        (∀ a ∈ K', Attached s records a) → AllAttached s records (b.andThen K') := by
    intro S' b K' here there a member
    rcases List.mem_append.mp member with member | member
    · exact here a member
    · exact there a member
  have under : ∀ {S' : Type} (g : S → S'), ∀ a ∈ K.map (rename g), Attached s records a := by
    intro S' g
    exact (allAttached_rename (σ := σ) g ⟨K, τ⟩).mpr rest
  have caught : ∀ (e : ε) (K : List (EitherForm G₀ (Collecting Q O) S)),
      (∀ a ∈ K, Attached s records a) → ∀ c b,
        (collectingLanguage others D parts f answer).unwind e K = some (c, b) →
          AllAttached s records b := by
    intro e K all
    induction K with
    | nil => intro c b none_; cases none_
    | cons a K ih =>
        intro c b some_
        have later := ih fun a member => all a (List.mem_cons_of_mem _ member)
        simp only [GoalLanguage.unwind] at some_
        cases here : (collectingLanguage others D parts f answer).catches S e a with
        | none =>
            rw [here] at some_
            exact later c b some_
        | some r =>
            rw [here] at some_
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj some_)
            refine after ?_ fun a member => all a (List.mem_cons_of_mem _ member)
            rcases a with p | a | q | ⟨n, q⟩ | ⟨n, q⟩ | ⟨n, q⟩
            · cases here
            · obtain ⟨r', -, rfl⟩ := Option.map_eq_some_iff.mp here
              exact besides_attached _
            all_goals cases here
  change Move.All _ ((collectingLanguage others D parts f answer).andThen K _)
  generalize (collectingLanguage others D parts f answer).act found S a τ = m at act ⊢
  cases m with
  | answer o => trivial
  | next b => exact after act rest
  | commit s b => exact after act rest
  | fork b b' => exact ⟨after act.1 (under _), after act.2 rest⟩
  | split xs =>
      intro b member
      obtain ⟨x, inside, shape⟩ := List.mem_map.mp member
      cases x with
      | inl o => cases shape
      | inr b₀ =>
          obtain rfl := Sum.inr.inj shape
          exact after (act b₀ inside) (under _)
  | raise e =>
      simp only [GoalLanguage.andThen]
      cases shape : (collectingLanguage others D parts f answer).unwind e K with
      | none => trivial
      | some r => exact caught e K rest r.1 r.2 shape

/-- What a move shows at once satisfies `P`. -/
def Move.Shows {B : Type → Type} {α : Type} (P : α → Prop) : Move B α ε S → Prop
  | .answer o => P o
  | .split xs => ∀ o, .inl o ∈ xs → P o
  | _ => True

/-- This is no note of an opening. -/
def NoOpening (o : ω ⊕ Note T V) : Prop := ∀ t, o ≠ .inr (.opened t)

theorem moves_show (m : Move (Agenda (EitherForm G₀ O) σ) ω ε S) :
    (m.map ((besides (Q := Q)).agenda σ) (Sum.inl (β := Note T V))).Shows NoOpening := by
  cases m with
  | answer o => exact fun _ same => nomatch same
  | split xs =>
      intro o member
      obtain ⟨x, -, shape⟩ := List.mem_map.mp member
      cases x with
      | inl o₀ =>
          obtain rfl := Sum.inl.inj shape
          exact fun _ same => nomatch same
      | inr b₀ => cases shape
  | _ => trivial

/-- **Only the goal that opens a collection shows an opening.** -/
theorem collecting_shows (found : List (ω ⊕ Note T V))
    {b : Agenda (EitherForm G₀ (Collecting Q O)) σ S}
    (plain : ∀ q K, b.goals ≠ .inr (.collect q) :: K) :
    ((collectingLanguage others D parts f answer).rules found S b).Shows NoOpening := by
  obtain ⟨_ | ⟨a, K⟩, τ⟩ := b
  · intro o member
    obtain rfl := Sum.inl.inj (List.mem_singleton.mp member)
    exact fun _ same => nomatch same
  have act : ((collectingLanguage others D parts f answer).act found S a τ).Shows NoOpening := by
    rcases a with p | a | q | ⟨n, q⟩ | ⟨n, q⟩ | ⟨n, q⟩
    · change Move.Shows _ ((others.collecting D).first (fun o => .inl (f o)) found p τ
        ((parts (plainly found)).act [] S p τ))
      cases (parts (plainly found)).act [] S p τ with
      | raise e =>
          change Move.Shows _ (D.stands others (plainly found) p e τ)
          unfold Gatherings.stands
          cases D.asks S p τ with
          | some q => trivial
          | none => exact moves_show _
      | answer o => exact fun _ same => nomatch same
      | split xs =>
          intro o member
          obtain ⟨x, -, shape⟩ := List.mem_map.mp member
          cases x with
          | inl o₀ =>
              obtain rfl := Sum.inl.inj shape
              exact fun _ same => nomatch same
          | inr b₀ => cases shape
      | _ => trivial
    · exact moves_show _
    · exact absurd rfl (plain q K)
    · trivial
    · change Move.Shows _ ((D.collections ω).takes _ n q τ)
      unfold Collections.takes
      split
      · intro o member
        obtain rfl := Sum.inl.inj (List.mem_singleton.mp member)
        exact fun _ same => nomatch same
      · trivial
      · intro o member
        cases member
    · change Move.Shows _ (Past.ends _ n q τ)
      unfold Past.ends
      split
      · trivial
      · intro o member
        cases member
      · trivial
  change Move.Shows _ ((collectingLanguage others D parts f answer).andThen K _)
  generalize (collectingLanguage others D parts f answer).act found S a τ = m at act ⊢
  cases m with
  | answer o => exact act
  | split xs =>
      intro o member
      obtain ⟨x, inside, shape⟩ := List.mem_map.mp member
      cases x with
      | inl o₀ =>
          obtain rfl := Sum.inl.inj shape
          exact act _ inside
      | inr b₀ => cases shape
  | raise e =>
      simp only [GoalLanguage.andThen]
      cases (collectingLanguage others D parts f answer).unwind e K <;> trivial
  | _ => trivial

end Occur

variable {T' S : Type}

/-- **No opening waits to be shown, and all goals know their collections.** -/
def Settled (s : (D.collections ω).Service W') (found : List (ω ⊕ Note T V))
    (pending : List (T' × ((ω ⊕ Note T V) ⊕ Agenda (EitherForm G₀ (Collecting Q O)) σ S))) : Prop :=
  (∀ t b, (t, .inr b) ∈ pending → AllAttached s ((D.collections ω).records found) b) ∧
    ∀ t o, (t, .inl o) ∈ pending → NoOpening o

theorem Settled.later {s : (D.collections ω).Service W'} {found : List (ω ⊕ Note T V)}
    {pending pending' :
      List (T' × ((ω ⊕ Note T V) ⊕ Agenda (EitherForm G₀ (Collecting Q O)) σ S))}
    (settled : Settled s found pending) (fewer : pending' ⊆ pending) (log : List (ω ⊕ Note T V)) :
    Settled s (found ++ log) pending' :=
  ⟨fun t b member a inside => attached_later (settled.1 t b (fewer member) a inside) log,
    fun t o member => settled.2 t o (fewer member)⟩

/-- **A state of the search in which every goal knows its collection**; or a collection has just been
opened. Then its opening comes first, and next to it the goal that gathers its answers, with the number
that the collection is about to get. -/
inductive InTouch (s : (D.collections ω).Service W') :
    Progress T' (ω ⊕ Note T V) (Agenda (EitherForm G₀ (Collecting Q O)) σ S) ε → Prop
  | settled {x} : Settled s x.found x.pending → InTouch s x
  | opening {found : List (ω ⊕ Note T V)} {t t' : T'} {q : Q}
      {K : List (EitherForm G₀ (Collecting Q O) S)} {τ : σ}
      {rest : List (T' × ((ω ⊕ Note T V) ⊕ Agenda (EitherForm G₀ (Collecting Q O)) σ S))}
      {raised : Option ε} : s.serves q →
      (∀ a ∈ K, Attached s ((D.collections ω).records found) a) → Settled s found rest →
        InTouch s ⟨found, (t, .inl (.inr (.opened (D.kind q)))) ::
          (t', .inr ⟨.inr (.gather ((D.collections ω).records found).length q) :: K, τ⟩) :: rest,
            raised⟩

/-- **Every query begins so**, if its goals ask only for collections that are served: none has a number
yet. -/
theorem InTouch.start {s : (D.collections ω).Service W'} {t : T'}
    {b₀ : Agenda (EitherForm G₀ (Collecting Q O)) σ S} (knows : AllAttached s [] b₀) :
    InTouch (ε := ε) s ⟨[], [(t, .inr b₀)], none⟩ :=
  .settled ⟨fun _ b member => by
    obtain ⟨-, same⟩ := Prod.mk.inj (List.mem_singleton.mp member)
    obtain rfl := Sum.inr.inj same
    exact knows, fun _ _ member => by
      obtain ⟨-, same⟩ := Prod.mk.inj (List.mem_singleton.mp member)
      cases same⟩

/-- A goal that asks whether anything waits goes on with goals that have no number. -/
theorem collecting_asks {s : (D.collections ω).Service W'} {records : List (T × List V)}
    {b yes no : Agenda (EitherForm G₀ (Collecting Q O)) σ S} {u : S}
    (asked : ((others.collecting D).questions.agenda σ).ask S b = some (u, yes, no))
    (knows : AllAttached s records b) : AllAttached s records yes ∧ AllAttached s records no := by
  obtain ⟨_ | ⟨a, K⟩, τ⟩ := b
  · cases asked
  · have rest : ∀ a ∈ K, Attached s records a := fun a member =>
      knows a (List.mem_cons_of_mem _ member)
    rcases a with p | a | q | ⟨n, q⟩ | ⟨n, q⟩ | ⟨n, q⟩
    · cases asked
    · obtain ⟨r, here, same⟩ := Option.map_eq_some_iff.mp asked
      obtain ⟨r₀, -, rfl⟩ := Option.map_eq_some_iff.mp here
      obtain ⟨-, same⟩ := Prod.mk.inj same
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      constructor <;>
        · intro a member
          rcases List.mem_append.mp member with member | member
          · exact besides_attached _ a member
          · exact rest a member
    all_goals cases asked

/-- **Every move keeps it so.** -/
theorem collecting_moves (s : (D.collections ω).Service W')
    (closed : ∀ {S : Type} {p : G₀ S} {τ : σ} {q : Q}, D.asks S p τ = some q → s.serves q)
    (N : Naming T' S) :
    (progressMachine N (collectingLanguage others D parts f answer).rules).Keeps (InTouch s) := by
  rintro x x' good one
  obtain rfl := progressMachine_next one
  cases good with
  | @opening found t t' q K τ rest raised served tail settled =>
      -- the opening is shown, and the collection has its number
      refine .settled ⟨fun u b member => ?_, fun u o member => ?_⟩
      · rcases List.mem_cons.mp member with same | member
        · obtain ⟨-, same⟩ := Prod.mk.inj same
          obtain rfl := Sum.inr.inj same
          intro a inside
          rcases List.mem_cons.mp inside with rfl | inside
          · exact ⟨served, [], Collections.records_new (C := D.collections ω) found (D.kind q)⟩
          · exact attached_later (tail a inside) _
        · exact fun a inside => attached_later (settled.1 u b member a inside) _
      · rcases List.mem_cons.mp member with same | member
        · cases (Prod.mk.inj same).2
        · exact settled.2 u o member
  | @settled x settled =>
      obtain ⟨found, pending, raised⟩ := x
      rcases pending with _ | ⟨⟨t, o | b⟩, rest⟩
      · exact .settled settled
      · exact .settled (settled.later (List.subset_cons_self ..) [o])
      have others_ : Settled s found rest :=
        ⟨fun u b member => settled.1 u b (List.mem_cons_of_mem _ member),
          fun u o member => settled.2 u o (List.mem_cons_of_mem _ member)⟩
      have knows := settled.1 t b (List.mem_cons_self ..)
      by_cases opens : ∃ q K, b.goals = .inr (.collect q) :: K
      · -- a collection is opened
        obtain ⟨q, K, shape⟩ := opens
        obtain ⟨goals, τ⟩ := b
        obtain rfl : goals = _ := shape
        have tail : ∀ a ∈ (K.map (rename some)).map (rename (N.inSplit t)),
            Attached s ((D.collections ω).records found) a :=
          (allAttached_rename (σ := σ) _ ⟨_, τ⟩).mpr ((allAttached_rename (σ := σ) _ ⟨K, τ⟩).mpr
            fun a member => knows a (List.mem_cons_of_mem _ member))
        exact .opening (knows _ (List.mem_cons_self ..)) tail others_
      · -- any other goal
        have plain : ∀ q K, b.goals ≠ .inr (.collect q) :: K := fun q K shape => opens ⟨q, K, shape⟩
        have goes := collecting_attached others parts f answer closed found knows plain
        have shows_ := collecting_shows (D := D) others parts f answer found plain
        change InTouch s (N.act found raised t rest
          ((collectingLanguage others D parts f answer).rules found S b))
        generalize (collectingLanguage others D parts f answer).rules found S b = m at goes shows_ ⊢
        have more : ∀ (u : T') (b : Agenda (EitherForm G₀ (Collecting Q O)) σ S)
            {pending}, AllAttached s ((D.collections ω).records found) b →
              Settled s found pending → Settled s found ((u, .inr b) :: pending) := by
          intro u b pending here there
          refine ⟨fun v c member => ?_, fun v o member => ?_⟩
          · rcases List.mem_cons.mp member with same | member
            · obtain ⟨-, same⟩ := Prod.mk.inj same
              exact Sum.inr.inj same ▸ here
            · exact there.1 v c member
          · rcases List.mem_cons.mp member with same | member
            · cases (Prod.mk.inj same).2
            · exact there.2 v o member
        cases m with
        | answer o => exact .settled (others_.later (List.Subset.refl _) [o])
        | raise e =>
            exact .settled ⟨fun _ _ member => (List.not_mem_nil member).elim,
              fun _ _ member => (List.not_mem_nil member).elim⟩
        | next b' => exact .settled (more t b' goes others_)
        | commit u b' =>
            exact .settled (more _ b' goes ⟨fun v c member =>
              others_.1 v c (List.mem_filter.mp member).1, fun v o member =>
                others_.2 v o (List.mem_filter.mp member).1⟩)
        | fork b₁ b₂ =>
            exact .settled (more _ _ ((allAttached_rename _ b₁).mpr goes.1) (more _ b₂ goes.2 others_))
        | split xs =>
            refine .settled ⟨fun v c member => ?_, fun v o member => ?_⟩
            · rcases List.mem_append.mp member with member | member
              · obtain ⟨j, later, y, inside, -, -, same⟩ := mem_place member
                obtain ⟨-, same⟩ := Prod.mk.inj same
                cases y with
                | inl o => cases same
                | inr b₀ =>
                    obtain rfl := Sum.inr.inj same
                    exact (allAttached_rename _ b₀).mpr (goes b₀ inside)
              · exact others_.1 v c member
            · rcases List.mem_append.mp member with member | member
              · obtain ⟨j, later, y, inside, -, -, same⟩ := mem_place member
                obtain ⟨-, same⟩ := Prod.mk.inj same
                cases y with
                | inl o₀ =>
                    obtain rfl := Sum.inl.inj same
                    exact shows_ _ inside
                | inr b₀ => cases same
              · exact others_.2 v o member

/-- **Every step keeps it so**, whatever the other goals ask. -/
theorem collecting_keeps (s : (D.collections ω).Service W')
    (closed : ∀ {S : Type} {p : G₀ S} {τ : σ} {q : Q}, D.asks S p τ = some q → s.serves q)
    (N : Naming T' S) :
    (askingMachine N ((others.collecting D).questions.agenda σ)
      (collectingLanguage others D parts f answer).rules).Keeps (InTouch s) := by
  rintro ⟨found, _ | ⟨⟨t, o | b⟩, rest⟩, raised⟩ x' good one
  · cases one
  · exact collecting_moves others parts f answer s closed N good one
  · cases asked : ((others.collecting D).questions.agenda σ).ask S b with
    | none =>
        exact collecting_moves others parts f answer s closed N good
          ((asking_move asked).symm.trans one)
    | some q =>
        obtain ⟨u, yes, no⟩ := q
        obtain rfl := Option.some.inj ((asking_question asked).symm.trans one)
        cases good with
        | settled settled =>
            obtain ⟨some_, none_⟩ := collecting_asks others asked (settled.1 t b (List.mem_cons_self ..))
            refine .settled ⟨fun v c member => ?_, fun v o member => ?_⟩
            · rcases List.mem_cons.mp member with same | member
              · obtain ⟨-, same⟩ := Prod.mk.inj same
                obtain rfl := Sum.inr.inj same
                cases rest.any fun e => N.covers u e.1 with
                | true => exact some_
                | false => exact none_
              · exact settled.1 v c (List.mem_cons_of_mem _ member)
            · rcases List.mem_cons.mp member with same | member
              · cases (Prod.mk.inj same).2
              · exact settled.2 v o (List.mem_cons_of_mem _ member)

/-- **The lists of the answers need not be kept.** The search that keeps for each collection the state of
a collector goes on for the search with the whole history: what is seen besides the notes is the same,
in the same order and number, and so are the end and the error, in the same number of steps. The other
goals may ask whether anything waits.

The kind of a collection says which collector is run (`Service.collector`). The collectors have to serve
the requests that occur: those that calls ask for (`closed`), and those with which the search begins
(`start`, see `InTouch.start`). -/
theorem collecting_running (s : (D.collections ω).Service W')
    (closed : ∀ {S : Type} {p : G₀ S} {τ : σ} {q : Q}, D.asks S p τ = some q → s.serves q)
    (N : Naming T' S)
    {x : Progress T' (ω ⊕ Note T V) (Agenda (EitherForm G₀ (Collecting Q O)) σ S) ε}
    (start : InTouch s x) :
    GoesOnFor (digestedMachine N ((others.collecting D).questions.agenda σ) (serviceDigest s)
        (keptRules others parts f answer s))
      ((askingMachine N ((others.collecting D).questions.agenda σ)
        (collectingLanguage others D parts f answer).rules).watch (serviceDigest s).sees) 1 0
          ((serviceDigest s).read x) x := by
  refine digested_goes_on_while (collecting_keeps others parts f answer s closed N)
    (fun {x} good t b rest shape => ?_) start
  cases good with
  | settled settled =>
      exact collecting_reads others parts f answer s x.found
        (settled.1 t b (shape ▸ List.mem_cons_self ..))
  | opening _ _ _ => cases (Prod.mk.inj (List.cons.inj shape).1).2

end Language

/-! ## Scopes stay nested -/

section Nesting

variable {others : OtherGoals G₀ O σ ω ε} {D : Gatherings G₀ O Q T V W σ ε}
  {past : List (ω ⊕ Note T V) → Past Q V σ ε} {before : List (ω ⊕ Note T V) → List ω}
  {uses₀ : ∀ S : Type, G₀ S → List (Use S)} {uses₁ : ∀ S : Type, O S → List (Use S)}

variable (uses₁) in
/-- What the goals may still commit to. Those of collections commit to nothing. -/
def usesCollecting (S : Type) : Collecting Q O S → List (Use S)
  | .other a => uses₁ S a
  | _ => []

/-- What goals may commit to is the same beside collections. -/
theorem uses_besides {S : Type} (goals : List (EitherForm G₀ O S)) :
    (goals.map (besides (Q := Q)).read).flatMap
        (OtherGoals.usesOfBoth uses₀ (usesCollecting uses₁) S) =
      goals.flatMap (OtherGoals.usesOfBoth uses₀ uses₁ S) := by
  induction goals with
  | nil => rfl
  | cons a goals ih =>
      rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, ih]
      rcases a with a | a <;> rfl

/-- A move of a language without collections keeps scopes nested in the one with them. -/
theorem keeps_besides {j : ℕ} {rest : List (Use Height)}
    {m : Move (Agenda (EitherForm G₀ O) σ) ω ε Height} (keeps : m.Keeps (fun j b => Nested j
      (b.goals.flatMap (OtherGoals.usesOfBoth uses₀ uses₁ Height) ++ rest)) j) :
    (m.map ((besides (Q := Q)).agenda σ) (Sum.inl (β := Note T V))).Keeps (fun j b => Nested j
      (b.goals.flatMap (OtherGoals.usesOfBoth uses₀ (usesCollecting uses₁) Height) ++ rest)) j :=
  keeps.map (besides.agenda σ) Sum.inl fun {j b} here => by
    change Nested j ((b.goals.map besides.read).flatMap _ ++ rest)
    rw [uses_besides]
    exact here

/-- The goals of a collection may commit as they like to the scope that is made for them: it holds only
what they make. -/
theorem body_nested (D : Gatherings G₀ O Q T V W σ ε) (nests : others.Nests uses₀ uses₁)
    (renamed₀ : ∀ {S S' : Type} (g : S → S') (a : G₀ S),
      uses₀ S' (rename g a) = (uses₀ S a).map (Use.map g)) (q : Q) (τ : σ) {j : ℕ}
    {rest : List (Use Height)} (nested : Nested j rest) :
    Nested j ((D.body q τ Height (.upFrom j)).flatMap
      (OtherGoals.usesOfBoth uses₀ uses₁ Height) ++ rest) := by
  have uses : (D.body q τ Height (.upFrom j)).flatMap (OtherGoals.usesOfBoth uses₀ uses₁ Height) =
      ((D.body q τ Unit ()).flatMap (OtherGoals.usesOfBoth uses₀ uses₁ Unit)).map
        (Use.map fun _ => .upFrom j) := by
    rw [← D.body_rename q τ (fun _ : Unit => Height.upFrom j) (), List.flatMap_map,
      List.map_flatMap]
    refine congrArg (List.flatMap · _) (funext fun a => ?_)
    rcases a with a | a
    · exact renamed₀ _ a
    · exact nests.renamed _ a
  rw [uses]
  exact Nested.inside (s := .upFrom j) ⟨j, le_rfl, rfl, nested⟩ _

/-- **With collections among them the other goals keep scopes nested, if they did without.** -/
theorem collecting_nests (nests : others.Nests uses₀ uses₁)
    (renamed₀ : ∀ {S S' : Type} (g : S → S') (a : G₀ S),
      uses₀ S' (rename g a) = (uses₀ S a).map (Use.map g)) :
    (others.collectingWith D past before).Nests uses₀ (usesCollecting uses₁) where
  renamed := by
    rintro S S' g (a | q | ⟨n, q⟩ | ⟨n, q⟩ | ⟨n, q⟩)
    · exact nests.renamed g a
    all_goals rfl
  mentions := by
    rintro S (a | q | ⟨n, q⟩ | ⟨n, q⟩ | ⟨n, q⟩) s mentioned
    · exact nests.mentions (a := a) mentioned
    all_goals exact mentioned.elim
  act := by
    rintro found τ j (a | q | ⟨n, q⟩ | ⟨n, q⟩ | ⟨n, q⟩) rest nested
    · exact keeps_besides (nests.act (before found) τ nested)
    · intro b member later
      rcases List.mem_cons.mp member with same | member
      · cases same
      · obtain rfl := Sum.inr.inj (List.mem_singleton.mp member)
        exact nested.mono (Nat.le_add_right j later)
    · refine ⟨?_, nested⟩
      change Nested (j + 1) ((((D.collections ω).body q τ (Inside Height) .first ++
        [(D.collections ω).item n q _]).map (rename (heights.inFork j))).flatMap _ ++ rest)
      rw [List.map_append, (D.collections ω).body_rename, List.flatMap_append]
      change Nested (j + 1) ((((D.body q τ Height (.upFrom (j + 1))).map
        besides.read).flatMap _ ++ []) ++ rest)
      rw [List.append_nil, uses_besides]
      exact body_nested D nests renamed₀ q τ (nested.mono (Nat.le_succ j))
    · change Move.Keeps _ j ((D.collections ω).takes (past found) n q τ)
      unfold Collections.takes
      rcases (past found).finds n q ((D.collections ω).value q τ) with _ | _ | e
      · intro b member
        cases member
      · intro b member
        cases List.mem_singleton.mp member
      · trivial
    · change Move.Keeps _ j ((past found).ends n q τ)
      unfold Past.ends
      rcases (past found).comes n q τ with e | _ | τ'
      · trivial
      · intro b member
        cases member
      · exact nested
  stands := by
    intro found e τ j a rest nested
    change Move.Keeps _ j (D.stands others (before found) a e τ)
    unfold Gatherings.stands
    cases D.asks Height a τ with
    | some q => exact nested.later
    | none => exact keeps_besides (nests.stands (before found) e τ nested)
  catches := by
    rintro e j (a | q | ⟨n, q⟩ | ⟨n, q⟩ | ⟨n, q⟩) s b rest caught nested
    · obtain ⟨⟨s', b'⟩, here, same⟩ := Option.map_eq_some_iff.mp caught
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      have after := nests.catches here nested
      change Nested _ ((b'.goals.map besides.read).flatMap _ ++ rest)
      rw [uses_besides]
      exact after
    all_goals cases caught
  ask := by
    rintro j (a | q | ⟨n, q⟩ | ⟨n, q⟩ | ⟨n, q⟩) s yes no rest asked nested
    · obtain ⟨⟨s', yes', no'⟩, here, same⟩ := Option.map_eq_some_iff.mp asked
      obtain ⟨rfl, both⟩ := Prod.mk.inj same
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj both
      rw [uses_besides, uses_besides]
      exact nests.ask here nested
    all_goals cases asked

end Nesting

/-! ## Goals that can tell nothing apart -/

section Related

variable {I : Type*} [Preorder I] {others : OtherGoals G₀ O σ ω ε}
  {D : Gatherings G₀ O Q T V W σ ε} {A : ω → ω → Prop} {Stores : I → σ → σ → Prop}
  {Goals₀ : I → ∀ S : Type, G₀ S → G₀ S → Prop} {Goals₁ : I → ∀ S : Type, O S → O S → Prop}
  {Asked : I → Q → Q → Prop} {Kinds : T → T → Prop}

variable (Goals₁ Asked) in
/-- Two goals beside the small language are related if they are other goals that are related, or if they
are the same goal of the same collection, asked for related things. -/
def SameCollecting (i : I) (S : Type) : Collecting Q O S → Collecting Q O S → Prop
  | .other a, .other a' => Goals₁ i S a a'
  | .collect q, .collect q' => Asked i q q'
  | .gather n q, .gather n' q' => n = n' ∧ Asked i q q'
  | .item n q, .item n' q' => n = n' ∧ Asked i q q'
  | .close n q, .close n' q' => n = n' ∧ Asked i q q'
  | _, _ => False

variable (A Kinds) in
/-- What is shown is related if it is besides the notes, and related there; or if it is the same note, but
for the kind with which a collection is opened, which may be a related one. -/
def SameShown : ω ⊕ Note T V → ω ⊕ Note T V → Prop
  | .inl o, .inl o' => A o o'
  | .inr (.opened t), .inr (.opened t') => Kinds t t'
  | .inr (.answered n v), .inr (.answered n' v') => n = n' ∧ v = v'
  | _, _ => False

/-- **What two programs come to is related**: the same error, or no store on either side, or related
stores. -/
inductive SameOutcome (R : σ → σ → Prop) :
    Except ε (Option σ) → Except ε (Option σ) → Prop
  | error (e : ε) : SameOutcome R (.error e) (.error e)
  | none : SameOutcome R (.ok none) (.ok none)
  | some {τ τ' : σ} : R τ τ' → SameOutcome R (.ok (some τ)) (.ok (some τ'))

omit [Scoped G₀] [Scoped O] in
theorem plainly_related {found found' : List (ω ⊕ Note T V)}
    (same : List.Forall₂ (SameShown A Kinds) found found') :
    List.Forall₂ A (plainly found) (plainly found') := by
  induction same with
  | nil => exact .nil
  | @cons o o' _ _ here _ ih =>
      rcases o with o | (t | ⟨n, v⟩) <;> rcases o' with o' | (t' | ⟨n', v'⟩) <;>
        try exact here.elim
      · exact .cons here ih
      · exact ih
      · exact ih

/-- What the goals of collections read of the past does not depend on the kinds that have been shown. -/
theorem past_kindless {G : Type → Type} [Scoped G] {C : Collections G Q T V W σ ω ε}
    {records records' : List (T × List V)}
    (same : records.map Prod.snd = records'.map Prod.snd) : C.past records = C.past records' := by
  have each : ∀ n : ℕ, (records[n]?).map Prod.snd = (records'[n]?).map Prod.snd := fun n => by
    rw [← List.getElem?_map, ← List.getElem?_map, same]
  refine Past.ext ?_ (funext fun n => funext fun q => funext fun v => ?_)
    (funext fun n => funext fun q => funext fun τ => ?_)
  · have lengths := congrArg List.length same
    rwa [List.length_map, List.length_map] at lengths
  · have here := congrArg (Option.map fun xs => (C.collector (C.kind q)).raises (xs ++ [v])) (each n)
    rwa [Option.map_map, Option.map_map] at here
  · have here := each n
    simp only [Collections.past]
    cases one : records[n]? with
    | none =>
        rw [one] at here
        cases other : records'[n]? with
        | none => rfl
        | some r' =>
            rw [other] at here
            cases here
    | some r =>
        rw [one] at here
        cases other : records'[n]? with
        | none =>
            rw [other] at here
            cases here
        | some r' =>
            rw [other] at here
            have equal : r.2 = r'.2 := Option.some.inj here
            simp only [equal]

theorem past_related {found found' : List (ω ⊕ Note T V)}
    (same : List.Forall₂ (SameShown A Kinds) found found') :
    (D.collections ω).past ((D.collections ω).records found) =
      (D.collections ω).past ((D.collections ω).records found') := by
  refine past_kindless ?_
  have answers : ∀ start start' : List (T × List V), start.map Prod.snd = start'.map Prod.snd →
      (found.foldl (D.collections ω).add start).map Prod.snd =
        (found'.foldl (D.collections ω).add start').map Prod.snd := by
    induction same with
    | nil => exact fun _ _ both => both
    | @cons o o' _ _ here _ ih =>
        intro start start' both
        rw [List.foldl_cons, List.foldl_cons]
        refine ih _ _ ?_
        rcases o with o | (t | ⟨n, v⟩) <;> rcases o' with o' | (t' | ⟨n', v'⟩) <;>
          try exact here.elim
        · exact both
        · change (start ++ [(t, [])]).map Prod.snd = (start' ++ [(t', [])]).map Prod.snd
          rw [List.map_append, List.map_append, both]
          rfl
        · obtain ⟨rfl, rfl⟩ := here
          have each : ∀ l : List (T × List V),
              (l.modify n fun r => (r.1, r.2 ++ [v])).map Prod.snd =
                (l.map Prod.snd).modify n (· ++ [v]) := by
            intro l
            refine List.ext_getElem? fun i => ?_
            simp only [List.getElem?_map, List.getElem?_modify]
            cases l[i]? with
            | none => rfl
            | some r =>
                by_cases at_ : n = i
                · simp [at_]
                · simp [at_]
          change (start.modify n _).map Prod.snd = (start'.modify n _).map Prod.snd
          rw [each, each, both]
  exact answers [] [] rfl

variable (D Stores Goals₀ Goals₁ Asked Kinds) in
/-- **The collections see no more than the other goals do.** In related stores, collections that are
asked for related things do the same with the answers, read the same of an answer, have related goals,
and put the same result into related stores; and related goals of the small language ask for related
collections. They may be of different kinds, as long as the same collector belongs to these. -/
structure SeesNoMore : Prop where
  later : ∀ {i j : I}, i ≤ j → ∀ {q q' : Q}, Asked i q q' → Asked j q q'
  kind : ∀ {i : I} {q q' : Q}, Asked i q q' → Kinds (D.kind q) (D.kind q')
  collector : ∀ {t t' : T}, Kinds t t' → D.collector t = D.collector t'
  value : ∀ {i : I} {q q' : Q} {τ τ' : σ}, Stores i τ τ' → Asked i q q' →
    D.value q τ = D.value q' τ'
  body : ∀ {i : I} {q q' : Q} {τ τ' : σ}, Stores i τ τ' → Asked i q q' →
    ∃ j, i ≤ j ∧ Stores j τ τ' ∧ ∀ (S : Type) (s : S),
      List.Forall₂ (OtherGoals.BothKinds Goals₀ Goals₁ j S) (D.body q τ S s) (D.body q' τ' S s)
  result : ∀ {i : I} {q q' : Q} {τ τ' : σ} (w : W), Stores i τ τ' → Asked i q q' →
    SameOutcome (fun τ₁ τ₁' => ∃ j, i ≤ j ∧ Stores j τ₁ τ₁') (D.result q w τ) (D.result q' w τ')
  asks : ∀ {i : I} {S : Type} {a a' : G₀ S} {τ τ' : σ}, Stores i τ τ' → Goals₀ i S a a' →
    Option.Rel (Asked i) (D.asks S a τ) (D.asks S a' τ')

omit [Preorder I] in
/-- Related goals without collections are related goals beside them. -/
theorem besides_related {i : I} {S : Type}
    {K K' : List (EitherForm G₀ O S)}
    (same : List.Forall₂ (OtherGoals.BothKinds Goals₀ Goals₁ i S) K K') :
    List.Forall₂ (OtherGoals.BothKinds Goals₀ (SameCollecting Goals₁ Asked) i S)
      (K.map (besides (Q := Q)).read) (K'.map besides.read) := by
  refine List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr (same.imp ?_))
  rintro (a | a) (a' | a') here
  · exact here
  · exact here.elim
  · exact here.elim
  · exact here

/-- Related moves without collections are related moves beside them. -/
theorem moves_besides {i : I} {S : Type} {m m' : Move (Agenda (EitherForm G₀ O) σ) ω ε S}
    (same : m.Related A
      (Agenda.RelatedFrom Stores (OtherGoals.BothKinds Goals₀ Goals₁) i) m') :
    (m.map ((besides (Q := Q)).agenda σ) (Sum.inl (β := Note T V))).Related (SameShown A Kinds)
      (Agenda.RelatedFrom Stores
        (OtherGoals.BothKinds Goals₀ (SameCollecting Goals₁ Asked)) i)
      (m'.map (besides.agenda σ) Sum.inl) :=
  same.map (besides.agenda σ) Sum.inl (fun here => here)
    fun ⟨j, more, stores, goals⟩ => ⟨j, more, stores, besides_related goals⟩

/-- Collections that are asked for related things find the same errors in the answers. -/
theorem finds_related (sees : SeesNoMore D Stores Goals₀ Goals₁ Asked Kinds) {i : I}
    {q q' : Q} (asked : Asked i q q') (records : List (T × List V)) (n : ℕ) (v : V) :
    ((D.collections ω).past records).finds n q v =
      ((D.collections ω).past records).finds n q' v := by
  have equal : (D.collections ω).collector ((D.collections ω).kind q) =
      (D.collections ω).collector ((D.collections ω).kind q') := sees.collector (sees.kind asked)
  simp only [Collections.past, equal]

/-- What the same answers come to is related, too. -/
theorem comesTo_related (sees : SeesNoMore D Stores Goals₀ Goals₁ Asked Kinds) {i : I}
    {q q' : Q} {τ τ' : σ} (stores : Stores i τ τ') (asked : Asked i q q') (xs : List V) :
    SameOutcome (fun τ₁ τ₁' => ∃ j, i ≤ j ∧ Stores j τ₁ τ₁')
      ((D.collections ω).comesTo q xs τ) ((D.collections ω).comesTo q' xs τ') := by
  have equal : (D.collections ω).collector ((D.collections ω).kind q) =
      (D.collections ω).collector ((D.collections ω).kind q') := sees.collector (sees.kind asked)
  unfold Collections.comesTo putResult
  rw [equal]
  rcases ((D.collections ω).collector ((D.collections ω).kind q')).result xs with e | _ | w
  · exact .error e
  · exact .none
  · exact sees.result w stores asked

/-- And they come to related stores. -/
theorem comes_related (sees : SeesNoMore D Stores Goals₀ Goals₁ Asked Kinds) {i : I}
    {q q' : Q} {τ τ' : σ} (stores : Stores i τ τ') (asked : Asked i q q')
    (records : List (T × List V)) (n : ℕ) :
    SameOutcome (fun τ₁ τ₁' => ∃ j, i ≤ j ∧ Stores j τ₁ τ₁')
      (((D.collections ω).past records).comes n q τ)
        (((D.collections ω).past records).comes n q' τ') := by
  simp only [Collections.past]
  cases records[n]? with
  | none => exact .none
  | some r => exact comesTo_related sees stores asked r.2

/-- **What the goals beside the small language do is related**, with collections among them, if it was
without. -/
theorem collecting_act (sees : SeesNoMore D Stores Goals₀ Goals₁ Asked Kinds)
    (act₁ : ∀ {found found' : List ω} {i : I} {S : Type} {a a' : O S} {τ τ' : σ},
      List.Forall₂ A found found' → Stores i τ τ' → Goals₁ i S a a' →
        (others.act found S a τ).Related A
          (Agenda.RelatedFrom Stores (OtherGoals.BothKinds Goals₀ Goals₁) i)
            (others.act found' S a' τ'))
    {found found' : List (ω ⊕ Note T V)} {i : I} {S : Type} {a a' : Collecting Q O S} {τ τ' : σ}
    (before : List.Forall₂ (SameShown A Kinds) found found') (stores : Stores i τ τ')
    (same : SameCollecting Goals₁ Asked i S a a') :
    ((others.collecting D).act found S a τ).Related (SameShown A Kinds)
      (Agenda.RelatedFrom Stores (OtherGoals.BothKinds Goals₀ (SameCollecting Goals₁ Asked)) i)
        ((others.collecting D).act found' S a' τ') := by
  have past := past_related (D := D) before
  change Move.Related _ _
    (D.act others ((D.collections ω).past ((D.collections ω).records found)) (plainly found) a τ)
      (D.act others ((D.collections ω).past ((D.collections ω).records found')) (plainly found')
        a' τ')
  rw [← past]
  rcases a with a | q | ⟨n, q⟩ | ⟨n, q⟩ | ⟨n, q⟩ <;>
    rcases a' with a' | q' | ⟨n', q'⟩ | ⟨n', q'⟩ | ⟨n', q'⟩ <;>
      try exact same.elim
  · exact moves_besides (act₁ (plainly_related before) stores same)
  · have asked : Asked i q q' := same
    exact .split (.cons (.inl (sees.kind asked))
      (.cons (.inr ⟨i, le_rfl, stores, .cons ⟨rfl, asked⟩ .nil⟩) .nil))
  · obtain ⟨rfl, asked⟩ := same
    obtain ⟨j, more, now, goals⟩ := sees.body stores asked
    exact .fork ⟨j, more, now, List.rel_append (besides_related (goals _ _))
      (.cons ⟨rfl, sees.later more asked⟩ .nil)⟩ ⟨i, le_rfl, stores, .cons ⟨rfl, asked⟩ .nil⟩
  · obtain ⟨rfl, asked⟩ := same
    have values : (D.collections ω).value q τ = (D.collections ω).value q' τ' :=
      sees.value stores asked
    change Move.Related _ _ ((D.collections ω).takes _ n q τ) ((D.collections ω).takes _ n q' τ')
    unfold Collections.takes
    rw [values, finds_related sees asked]
    rcases ((D.collections ω).past ((D.collections ω).records found)).finds n q'
      ((D.collections ω).value q' τ') with _ | _ | e
    · exact .split .nil
    · exact .split (.cons (.inl ⟨rfl, rfl⟩) .nil)
    · exact .raise
  · obtain ⟨rfl, asked⟩ := same
    change Move.Related _ _ (Past.ends _ n q τ) (Past.ends _ n q' τ')
    unfold Past.ends
    have outcome := comes_related (ω := ω) sees stores asked ((D.collections ω).records found) n
    generalize ((D.collections ω).past ((D.collections ω).records found)).comes n q τ = one
      at outcome ⊢
    generalize ((D.collections ω).past ((D.collections ω).records found)).comes n q' τ' = other
      at outcome ⊢
    cases outcome with
    | error e => exact .raise
    | none => exact .split .nil
    | some both =>
        obtain ⟨j, more, stores⟩ := both
        exact .next ⟨j, more, stores, .nil⟩

/-- What is done in the place of an error is related, too. -/
theorem collecting_stands (sees : SeesNoMore D Stores Goals₀ Goals₁ Asked Kinds)
    (stands₀ : ∀ {found found' : List ω} {i : I} {S : Type} {a a' : G₀ S} {τ τ' : σ} (e : ε),
      List.Forall₂ A found found' → Stores i τ τ' → Goals₀ i S a a' →
        (others.stands found S a e τ).Related A
          (Agenda.RelatedFrom Stores (OtherGoals.BothKinds Goals₀ Goals₁) i)
            (others.stands found' S a' e τ'))
    {found found' : List (ω ⊕ Note T V)} {i : I} {S : Type} {a a' : G₀ S} {τ τ' : σ} (e : ε)
    (before : List.Forall₂ (SameShown A Kinds) found found') (stores : Stores i τ τ')
    (same : Goals₀ i S a a') :
    ((others.collecting D).stands found S a e τ).Related (SameShown A Kinds)
      (Agenda.RelatedFrom Stores (OtherGoals.BothKinds Goals₀ (SameCollecting Goals₁ Asked)) i)
        ((others.collecting D).stands found' S a' e τ') := by
  have asks := sees.asks stores same
  change Move.Related _ _ (D.stands others (plainly found) a e τ)
    (D.stands others (plainly found') a' e τ')
  unfold Gatherings.stands
  generalize D.asks S a τ = one at asks ⊢
  generalize D.asks S a' τ' = other at asks ⊢
  cases asks with
  | none => exact moves_besides (stands₀ e (plainly_related before) stores same)
  | some asked => exact .next ⟨i, le_rfl, stores, .cons asked .nil⟩

/-- Related goals catch the same errors. -/
theorem collecting_catches
    (catches₁ : ∀ {i : I} {S : Type} {a a' : O S} (e : ε), Goals₁ i S a a' →
      Option.Rel (fun r r' => r.1 = r'.1 ∧
          Agenda.RelatedFrom Stores (OtherGoals.BothKinds Goals₀ Goals₁) i S r.2 r'.2)
        (others.catches S e a) (others.catches S e a'))
    {i : I} {S : Type} {a a' : Collecting Q O S} (e : ε)
    (same : SameCollecting Goals₁ Asked i S a a') :
    Option.Rel (fun r r' => r.1 = r'.1 ∧ Agenda.RelatedFrom Stores
        (OtherGoals.BothKinds Goals₀ (SameCollecting Goals₁ Asked)) i S r.2 r'.2)
      ((others.collecting D).catches S e a) ((others.collecting D).catches S e a') := by
  rcases a with a | q | ⟨n, q⟩ | ⟨n, q⟩ | ⟨n, q⟩ <;>
    rcases a' with a' | q' | ⟨n', q'⟩ | ⟨n', q'⟩ | ⟨n', q'⟩ <;>
      try first | exact same.elim | exact .none
  have here := catches₁ e (same : Goals₁ i S a a')
  change Option.Rel _ ((others.catches S e a).map _) ((others.catches S e a').map _)
  generalize others.catches S e a = one at here ⊢
  generalize others.catches S e a' = other at here ⊢
  cases here with
  | none => exact .none
  | some both =>
      obtain ⟨scope, j, more, stores, goals⟩ := both
      exact .some ⟨scope, j, more, stores, besides_related goals⟩

omit [Preorder I] in
/-- And they ask related questions. -/
theorem collecting_ask
    (ask₁ : ∀ {i : I} {τ τ' : σ} {a a' : O Cover}, Stores i τ τ' → Goals₁ i Cover a a' →
      Option.Rel (fun r r' => r.1 = r'.1 ∧
          List.Forall₂ (OtherGoals.BothKinds Goals₀ Goals₁ i Cover) r.2.1 r'.2.1 ∧
            List.Forall₂ (OtherGoals.BothKinds Goals₀ Goals₁ i Cover) r.2.2 r'.2.2)
        (others.ask Cover a) (others.ask Cover a'))
    {i : I} {τ τ' : σ} {a a' : Collecting Q O Cover} (stores : Stores i τ τ')
    (same : SameCollecting Goals₁ Asked i Cover a a') :
    Option.Rel (fun r r' => r.1 = r'.1 ∧
        List.Forall₂ (OtherGoals.BothKinds Goals₀ (SameCollecting Goals₁ Asked) i Cover)
          r.2.1 r'.2.1 ∧
          List.Forall₂ (OtherGoals.BothKinds Goals₀ (SameCollecting Goals₁ Asked) i Cover)
            r.2.2 r'.2.2)
      ((others.collecting D).ask Cover a) ((others.collecting D).ask Cover a') := by
  rcases a with a | q | ⟨n, q⟩ | ⟨n, q⟩ | ⟨n, q⟩ <;>
    rcases a' with a' | q' | ⟨n', q'⟩ | ⟨n', q'⟩ | ⟨n', q'⟩ <;>
      try first | exact same.elim | exact .none
  have here := ask₁ stores (same : Goals₁ i Cover a a')
  change Option.Rel _ ((others.ask Cover a).map _) ((others.ask Cover a').map _)
  generalize others.ask Cover a = one at here ⊢
  generalize others.ask Cover a' = other at here ⊢
  cases here with
  | none => exact .none
  | some both => exact .some ⟨both.1, besides_related both.2.1, besides_related both.2.2⟩

end Related

end Goals

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment

/-! ## Axioms -/

section Axioms

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment

#print axioms collecting_in
#print axioms collecting_natural
#print axioms collecting_reads
#print axioms collecting_keeps
#print axioms collecting_running
#print axioms collecting_nests
#print axioms collecting_act
#print axioms collecting_stands
#print axioms collecting_catches
#print axioms collecting_ask

end Axioms
