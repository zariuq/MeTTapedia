module

public import Mettapedia.GSLT.Dynamics.ResumptionEvidence

/-!
# Searching a request program

A request may have several replies, and with each of them the program can go on: they are its
alternatives. A *search* asks for the list of all replies and tries the alternatives in the order
of the list. `collect` goes through all of them and joins their answers. `first` stops at the first
answer. Both are request programs with the same requests, whose replies are lists. So a search has
a path like any other program, and that path is the evidence of its result.

## Results

* `collect` finds the answers of the program, no more and no fewer, when every list on the path of
  the search is complete (`mem_of_records_collect`). For a fixed list of replies to each request it
  is the ordered interpretation of the program (`records_collect_interpret`).
* Having no first answer is collecting nothing (`records_first_none`).
* The first answer is found on a path from which no authorized path branches off earlier
  (`exists_first_of_records`).

## Alternatives in order

Often the alternatives are written down as a list: the clauses of a predicate, the equations of a
function, the branches of a case. Besides its requests, such an alternative can *cut*
(`Alternative`). Then the search stays with the path that has led to the cut, and leaves out
everything that would have been tried later on another one. `inOrder` is the search through a list of
alternatives.

**An answer rests on its own path, and on this, that no path tried before it comes to a cut**
(`Found`, `records_inOrder`). What follows a cut is an alternative again. So a path can come to
several cuts, and a cut can stand in one branch and not in the other (`Controls.two_cuts`,
`Controls.nested_cut`, `Controls.cut_in_one_branch`). Several constructs are instances. They differ in
where they cut:

* nowhere, if only the answers count (`plain`, `found_plain`);
* after the goals of a guard (`guarded`, `found_guarded`), as in a clause with a cut, or in a
  condition with a default (`inOrder_conditional`);
* after every answer, if one is wanted (`once`, `found_once`, `inOrder_once`);
* where an error is raised, if the errors of the alternatives are caught (`catching`,
  `found_catching`): the answers come in their order until one alternative raises, and the error is
  the last of them.

A goal that is called and has cuts of its own is searched by itself. Its answers with their paths are
the replies to one request of the caller (`records_search_withPath`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.ResumptionAlgebra

universe u v w x

variable {Q : Type u} {R : Q → Type v} {A : Type w} {B : Type x}

/-- Induction on a program: it is an answer, or a request with a program for each reply. -/
@[elab_as_elim]
theorem program_induction {motive : Computation Q R A → Prop} (answer : ∀ a, motive (pure a))
    (request : ∀ (q : Q) (k : R q → Computation Q R A), (∀ r, motive (k r)) → motive (perform q k))
    (p : Computation Q R A) : motive p := by
  induction p with
  | mk shape next ih =>
    cases shape with
    | inl a =>
      have empty : next = PEmpty.elim := by funext r; exact r.elim
      subst next
      exact answer a
    | inr q => exact request q next ih

/-- A search is answered by the list of all replies. -/
abbrev Lists (R : Q → Type v) : Q → Type v := fun q => List (R q)

/-- Programs run one after the other, with their lists of answers joined. -/
def inTurn : List (Computation Q R (List A)) → Computation Q R (List A)
  | [] => pure []
  | p :: rest => bind p fun xs => bind (inTurn rest) fun ys => pure (xs ++ ys)

/-- Programs run one after the other until one of them has an answer. -/
def firstOf : List (Computation Q R (Option A)) → Computation Q R (Option A)
  | [] => pure none
  | p :: rest => bind p fun
    | some a => pure (some a)
    | none => firstOf rest

/-- **All answers of a program**, in the order in which its alternatives are tried. -/
def collect : Computation Q R A → Computation Q (Lists R) (List A) :=
  fold (fun a => pure [a]) fun q follow => perform q fun rs => inTurn (rs.map follow)

/-- **The first answer of a program**, if it has one. -/
def first : Computation Q R A → Computation Q (Lists R) (Option A) :=
  fold (fun a => pure (some a)) fun q follow => perform q fun rs => firstOf (rs.map follow)

@[simp] theorem collect_pure (a : A) : collect (pure a : Computation Q R A) = pure [a] := rfl

@[simp] theorem collect_perform (q : Q) (k : R q → Computation Q R A) :
    collect (perform q k) = perform q fun rs => inTurn (rs.map fun r => collect (k r)) := rfl

@[simp] theorem first_pure (a : A) : first (pure a : Computation Q R A) = pure (some a) := rfl

@[simp] theorem first_perform (q : Q) (k : R q → Computation Q R A) :
    first (perform q k) = perform q fun rs => firstOf (rs.map fun r => first (k r)) := rfl

/-! ## Paths of a search -/

theorem records_inTurn_cons {p : Computation Q R (List A)} {rest : List (Computation Q R (List A))}
    {zs : Transcript R} {as : List A} :
    Records (inTurn (p :: rest)) zs as ↔
      ∃ us vs xs ys, zs = us ++ vs ∧ as = xs ++ ys ∧ Records p us xs ∧
        Records (inTurn rest) vs ys := by
  simp only [inTurn, records_bind, records_pure]
  constructor
  · rintro ⟨xs, us, _, here, ⟨ys, vs, _, later, ⟨rfl, rfl⟩, rfl⟩, rfl⟩
    exact ⟨us, vs, xs, ys, by rw [List.append_nil], rfl, here, later⟩
  · rintro ⟨us, vs, xs, ys, rfl, rfl, here, later⟩
    exact ⟨xs, us, vs, here, ⟨ys, vs, [], later, ⟨rfl, rfl⟩, (List.append_nil vs).symm⟩, rfl⟩

theorem records_firstOf_cons {p : Computation Q R (Option A)}
    {rest : List (Computation Q R (Option A))} {zs : Transcript R} {o : Option A} :
    Records (firstOf (p :: rest)) zs o ↔
      (o.isSome ∧ Records p zs o) ∨
        ∃ us vs, zs = us ++ vs ∧ Records p us none ∧ Records (firstOf rest) vs o := by
  rw [firstOf, records_bind]
  constructor
  · rintro ⟨_ | a, us, vs, here, later, rfl⟩
    · exact .inr ⟨us, vs, rfl, here, later⟩
    · obtain ⟨rfl, rfl⟩ := (records_pure ..).mp later
      exact .inl ⟨rfl, by rwa [List.append_nil]⟩
  · rintro (⟨found, here⟩ | ⟨us, vs, rfl, here, later⟩)
    · obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.mp found
      exact ⟨some a, zs, [], here, .done _, (List.append_nil zs).symm⟩
    · exact ⟨none, us, vs, here, later, rfl⟩

private theorem records_firstOf_none {ps : List (Computation Q R A)} {zs : Transcript (Lists R)}
    (each : ∀ p ∈ ps, ∀ us, Records (first p) us none ↔ Records (collect p) us []) :
    Records (firstOf (ps.map first)) zs none ↔ Records (inTurn (ps.map collect)) zs [] := by
  induction ps generalizing zs with
  | nil => simp [firstOf, inTurn, records_pure]
  | cons p rest ih =>
    rw [List.map_cons, List.map_cons, records_firstOf_cons, records_inTurn_cons]
    have here := each p List.mem_cons_self
    have later {vs} := ih (zs := vs) fun q member => each q (List.mem_cons_of_mem _ member)
    constructor
    · rintro (⟨found, _⟩ | ⟨us, vs, rfl, h, h'⟩)
      · cases found
      · exact ⟨us, vs, [], [], rfl, rfl, (here us).mp h, later.mp h'⟩
    · rintro ⟨us, vs, xs, ys, rfl, nothing, h, h'⟩
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp nothing.symm
      exact .inr ⟨us, vs, rfl, (here us).mpr h, later.mpr h'⟩

/-- **Having no first answer is collecting nothing**, along the same path. -/
theorem records_first_none {p : Computation Q R A} {zs : Transcript (Lists R)} :
    Records (first p) zs none ↔ Records (collect p) zs [] := by
  induction p using program_induction generalizing zs with
  | answer a => simp [records_pure]
  | request q k ih =>
    rw [first_perform, collect_perform, records_perform, records_perform]
    refine exists_congr fun rs => exists_congr fun vs => and_congr_right fun _ => ?_
    have := records_firstOf_none (ps := rs.map k) (zs := vs) fun p member us => by
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp member
      exact ih r
    rwa [List.map_map, List.map_map] at this

/-! ## What a search finds -/

theorem authorized_perform {allow : ∀ q, R q → Prop} {q : Q} {k : R q → Computation Q R A}
    {xs : Transcript R} {a : A} :
    Authorized allow (perform q k) xs a ↔
      ∃ r ys, xs = ⟨q, r⟩ :: ys ∧ allow q r ∧ Authorized allow (k r) ys a := by
  constructor
  · rintro ⟨records, allowed⟩
    obtain ⟨r, ys, rfl, rest⟩ := (records_perform ..).mp records
    obtain ⟨here, later⟩ := (available_cons ..).mp allowed
    exact ⟨r, ys, rfl, here, rest, later⟩
  · rintro ⟨r, ys, rfl, here, rest, later⟩
    exact ⟨.ask r rest, (available_cons ..).mpr ⟨here, later⟩⟩

private theorem mem_inTurn {allow : ∀ q, R q → Prop} {ps : List (Computation Q R A)}
    {zs : Transcript (Lists R)} {as : List A} (run : Records (inTurn (ps.map collect)) zs as)
    (each : ∀ p ∈ ps, ∀ us, us ⊆ zs → ∀ bs, Records (collect p) us bs →
      ∀ a, a ∈ bs ↔ ∃ xs, Authorized allow p xs a) (a : A) :
    a ∈ as ↔ ∃ p ∈ ps, ∃ xs, Authorized allow p xs a := by
  induction ps generalizing zs as with
  | nil =>
    obtain ⟨_, rfl⟩ := (records_pure ..).mp run
    simp
  | cons p rest ih =>
    rw [List.map_cons, records_inTurn_cons] at run
    obtain ⟨us, vs, xs, ys, rfl, rfl, here, later⟩ := run
    rw [List.mem_append, List.exists_mem_cons_iff,
      each p List.mem_cons_self us (List.subset_append_left ..) xs here a,
      ih later fun q member ws sub => each q (List.mem_cons_of_mem _ member) ws
        (List.subset_append_of_subset_right _ sub)]

/-- **A search finds exactly the answers of the program**, when each list on its path holds exactly
the replies that are allowed. -/
theorem mem_of_records_collect {allow : ∀ q, R q → Prop} {p : Computation Q R A}
    {zs : Transcript (Lists R)} {as : List A} (run : Records (collect p) zs as)
    (complete : ∀ e ∈ zs, ∀ r, r ∈ e.2 ↔ allow e.1 r) (a : A) :
    a ∈ as ↔ ∃ xs, Authorized allow p xs a := by
  induction p using program_induction generalizing zs as a with
  | answer b =>
    obtain ⟨_, rfl⟩ := (records_pure ..).mp run
    simp [Authorized, records_pure, Available, eq_comm]
  | request q k ih =>
    rw [collect_perform, records_perform] at run
    obtain ⟨rs, vs, rfl, run⟩ := run
    have found := mem_inTurn (allow := allow) (ps := rs.map k) (zs := vs) (as := as)
      (by rwa [List.map_map]) (fun p member us sub bs here b => by
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp member
        exact ih r here (fun e inUs => complete e (List.mem_cons_of_mem _ (sub inUs))) b) a
    rw [found]
    have list := complete ⟨q, rs⟩ List.mem_cons_self
    simp only [List.mem_map, authorized_perform]
    constructor
    · rintro ⟨_, ⟨r, member, rfl⟩, xs, h⟩
      exact ⟨_, r, xs, rfl, (list r).mp member, h⟩
    · rintro ⟨_, r, xs, rfl, allowed, h⟩
      exact ⟨_, ⟨r, (list r).mpr allowed, rfl⟩, xs, h⟩

/-! ## The first answer -/

/-- The path `ys` branches off from the path `xs`, at a reply that is tried earlier. -/
inductive Before (earlier : ∀ q, R q → R q → Prop) : Transcript R → Transcript R → Prop
  | here {q : Q} {r s : R q} (ys xs : Transcript R) :
      earlier q r s → Before earlier (⟨q, r⟩ :: ys) (⟨q, s⟩ :: xs)
  | later (e : Sigma R) {ys xs : Transcript R} :
      Before earlier ys xs → Before earlier (e :: ys) (e :: xs)

variable {earlier : ∀ q, R q → R q → Prop}

theorem before_cons {q : Q} {r s : R q} {ys xs : Transcript R} :
    Before earlier (⟨q, r⟩ :: ys) (⟨q, s⟩ :: xs) ↔
      earlier q r s ∨ (r = s ∧ Before earlier ys xs) := by
  constructor
  · intro h
    cases h with
    | here _ _ h => exact .inl h
    | later _ h => exact .inr ⟨rfl, h⟩
  · rintro (h | ⟨rfl, h⟩)
    · exact .here _ _ h
    · exact .later _ h

theorem before_asymm (asymm : ∀ q r s, earlier q r s → ¬ earlier q s r) {xs ys : Transcript R}
    (h : Before earlier ys xs) : ¬ Before earlier xs ys := by
  induction h with
  | here ys xs sooner =>
    intro back
    rcases before_cons.mp back with h | ⟨rfl, _⟩
    · exact asymm _ _ _ sooner h
    · exact asymm _ _ _ sooner sooner
  | later e _ ih =>
    intro back
    rcases before_cons.mp back with h | ⟨_, h⟩
    · exact asymm _ _ _ h h
    · exact ih h

private theorem exists_of_records_firstOf {ps : List (Computation Q R A)}
    {zs : Transcript (Lists R)} {a : A} (run : Records (firstOf (ps.map first)) zs (some a)) :
    ∃ before p after us vs, ps = before ++ p :: after ∧ zs = us ++ vs ∧
      (∀ q ∈ before, ∃ ws, ws ⊆ us ∧ Records (collect q) ws []) ∧
      Records (first p) vs (some a) := by
  induction ps generalizing zs with
  | nil => cases ((records_pure ..).mp run).2
  | cons p rest ih =>
    rw [List.map_cons, records_firstOf_cons] at run
    obtain ⟨_, here⟩ | ⟨us, vs, rfl, here, later⟩ := run
    · exact ⟨[], p, rest, [], zs, rfl, rfl, by simp, here⟩
    · obtain ⟨before, q, after, us', vs', rfl, rfl, nothing, h⟩ := ih later
      refine ⟨p :: before, q, after, us ++ us', vs', rfl, by rw [List.append_assoc],
        fun p' member => ?_, h⟩
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨us, List.subset_append_left .., records_first_none.mp here⟩
      · obtain ⟨ws, sub, h'⟩ := nothing p' member
        exact ⟨ws, List.subset_append_of_subset_right _ sub, h'⟩

/-- **The first answer of a search.** It is an answer of the program, found on a path from which no
authorized path branches off earlier: every alternative that was tried before has no answer. Each
list on the path of the search holds exactly the replies that are allowed, in the order in which
they are tried. -/
theorem exists_first_of_records {allow : ∀ q, R q → Prop} {p : Computation Q R A}
    {zs : Transcript (Lists R)} {a : A} (run : Records (first p) zs (some a))
    (complete : ∀ e ∈ zs, ∀ r, r ∈ e.2 ↔ allow e.1 r)
    (sorted : ∀ e ∈ zs, e.2.Pairwise (earlier e.1))
    (asymm : ∀ q r s, earlier q r s → ¬ earlier q s r) :
    ∃ xs, Authorized allow p xs a ∧
      ∀ ys b, Before earlier ys xs → ¬ Authorized allow p ys b := by
  induction p using program_induction generalizing zs with
  | answer b =>
    obtain ⟨_, same⟩ := (records_pure ..).mp run
    cases same
    exact ⟨[], ⟨.done _, by simp [Available]⟩, fun ys b before => by cases before⟩
  | request q k ih =>
    rw [first_perform, records_perform] at run
    obtain ⟨rs, vs, rfl, run⟩ := run
    obtain ⟨before, p, after, us, ws, split, rfl, nothing, here⟩ :=
      exists_of_records_firstOf (ps := rs.map k) (by rwa [List.map_map])
    obtain ⟨before, rest, rfl, rfl, split'⟩ := List.map_eq_append_iff.mp split
    obtain ⟨r, after, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp split'
    have list := complete _ List.mem_cons_self
    have order := sorted _ List.mem_cons_self
    obtain ⟨xs, found, earliest⟩ := ih r here
      (fun e member => complete e (List.mem_cons_of_mem _ (List.mem_append_right _ member)))
      (fun e member => sorted e (List.mem_cons_of_mem _ (List.mem_append_right _ member)))
    have allowed : allow q r := (list r).mp (by simp)
    refine ⟨⟨q, r⟩ :: xs, authorized_perform.mpr ⟨r, xs, rfl, allowed, found⟩, ?_⟩
    intro ys b earlierPath authorized
    obtain ⟨s, ys, rfl, present, rest⟩ := authorized_perform.mp authorized
    rcases before_cons.mp earlierPath with sooner | ⟨rfl, h⟩
    · rcases List.mem_append.mp ((list s).mpr present) with member | member
      · obtain ⟨ws', sub, refuted⟩ := nothing _ (List.mem_map_of_mem member)
        exact List.not_mem_nil ((mem_of_records_collect refuted (fun e inWs => complete e
          (List.mem_cons_of_mem _ (List.mem_append_left _ (sub inWs)))) b).mpr ⟨ys, rest⟩)
      · rcases List.mem_cons.mp member with rfl | member
        · exact asymm q s s sooner sooner
        · have := List.pairwise_cons.mp (List.pairwise_append.mp order).2.1
          exact asymm q s r sooner (this.1 s member)
    · exact earliest ys b h rest

/-- The recording program runs along the paths that it reports. -/
theorem records_recorded {p : Computation Q R A} {ys xs : Transcript R} {a : A} :
    Records (recorded p) ys (xs, a) ↔ ys = xs ∧ Records p xs a := by
  induction p using program_induction generalizing ys xs with
  | answer b =>
    change Records (pure ([], b)) ys (xs, a) ↔ _
    rw [records_pure, records_pure, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩
  | request q k ih =>
    change Records (perform q fun r => bind (recorded (k r)) fun x =>
      pure (⟨q, r⟩ :: x.1, x.2)) ys (xs, a) ↔ _
    simp only [records_perform, records_bind, records_pure]
    constructor
    · rintro ⟨r, _, rfl, ⟨us, b⟩, _, _, here, ⟨rfl, same⟩, rfl⟩
      cases same
      obtain ⟨rfl, h⟩ := (ih r).mp here
      exact ⟨by rw [List.append_nil], r, _, rfl, h⟩
    · rintro ⟨rfl, r, zs, rfl, h⟩
      exact ⟨r, zs, rfl, (zs, a), zs, [], (ih r).mpr ⟨rfl, h⟩, ⟨rfl, rfl⟩,
        (List.append_nil zs).symm⟩

/-- **The first answer with its own path.** -/
theorem first_of_records {allow : ∀ q, R q → Prop} {p : Computation Q R A}
    {zs : Transcript (Lists R)} {xs : Transcript R} {a : A}
    (run : Records (first (recorded p)) zs (some (xs, a)))
    (complete : ∀ e ∈ zs, ∀ r, r ∈ e.2 ↔ allow e.1 r)
    (sorted : ∀ e ∈ zs, e.2.Pairwise (earlier e.1))
    (asymm : ∀ q r s, earlier q r s → ¬ earlier q s r) :
    Authorized allow p xs a ∧ ∀ ys b, Before earlier ys xs → ¬ Authorized allow p ys b := by
  obtain ⟨us, ⟨records, allowed⟩, earliest⟩ := exists_first_of_records run complete sorted asymm
  obtain ⟨rfl, h⟩ := records_recorded.mp records
  exact ⟨⟨h, allowed⟩, fun ys b before found =>
    earliest ys (ys, b) before ⟨records_recorded.mpr ⟨rfl, found.1⟩, found.2⟩⟩

/-! ## Existence -/

open WeightedResumption in
/-- **A search through fixed lists is the ordered interpretation of the program.** -/
theorem records_collect_interpret {V : Type*} [Monoid V] (offers : ∀ q, List (R q))
    (p : Computation Q R A) :
    ∃ zs, Records (collect p) zs
        ((interpret (fun q => (offers q).map fun r => (r, (1 : V))) p).map Prod.fst) ∧
      ∀ e ∈ zs, e.2 = offers e.1 := by
  induction p using program_induction with
  | answer b => exact ⟨[], .done [b], by simp⟩
  | request q k ih =>
    have each (rs : List (R q)) : ∃ vs, Records (inTurn (rs.map fun r => collect (k r))) vs
        ((WeightedResumption.sequence (rs.map fun r => (r, (1 : V))) fun r =>
          interpret (fun q => (offers q).map fun r => (r, (1 : V))) (k r)).map Prod.fst) ∧
        ∀ e ∈ vs, e.2 = offers e.1 := by
      induction rs with
      | nil => exact ⟨[], .done [], by simp⟩
      | cons r rest ihRest =>
        obtain ⟨us, here, usOffers⟩ := ih r
        obtain ⟨vs, later, vsOffers⟩ := ihRest
        refine ⟨us ++ vs, records_inTurn_cons.mpr ⟨us, vs, _, _, rfl, ?_, here, later⟩, ?_⟩
        · simp [WeightedResumption.sequence]
        · intro e member
          rcases List.mem_append.mp member with h | h
          · exact usOffers e h
          · exact vsOffers e h
    obtain ⟨vs, run, offered⟩ := each (offers q)
    refine ⟨⟨q, offers q⟩ :: vs, (records_perform ..).mpr ⟨offers q, vs, rfl, run⟩, ?_⟩
    intro e member
    rcases List.mem_cons.mp member with rfl | h
    · rfl
    · exact offered e h

/-- **A program comes to an end** for every choice of the replies. -/
theorem exists_records (reply : ∀ q, R q) (p : Computation Q R A) :
    ∃ xs a, Records p xs a ∧ ∀ e ∈ xs, e.2 = reply e.1 := by
  induction p using program_induction with
  | answer a => exact ⟨[], a, .done a, by simp⟩
  | request q k ih =>
    obtain ⟨xs, a, run, chosen⟩ := ih (reply q)
    exact ⟨⟨q, reply q⟩ :: xs, a, .ask _ run, List.forall_mem_cons.mpr ⟨rfl, chosen⟩⟩

/-! ## Alternatives in order -/

/-- The replies to a request `some q`, and to a cut, which is written `none` and has one reply. -/
abbrev WithCut (R : Q → Type v) : Option Q → Type v
  | some q => R q
  | none => PUnit

/-- An alternative of a search: a program that can send requests and can *cut*. After a cut the
search stays with the path that has led there, and leaves out all that would have been tried later
on another one. -/
abbrev Alternative (Q : Type u) (R : Q → Type v) (A : Type w) :=
  Computation (Option Q) (WithCut R) A

/-- Send a request, and go on with its reply. -/
abbrev ask (q : Q) (k : R q → Alternative Q R A) : Alternative Q R A :=
  perform (Response := WithCut R) (some q) k

/-- Cut, and go on. -/
abbrev cut (p : Alternative Q R A) : Alternative Q R A :=
  perform (Response := WithCut R) none fun _ => p

@[elab_as_elim]
theorem alternative_induction {motive : Alternative Q R A → Prop} (answer : ∀ a, motive (pure a))
    (ask : ∀ (q : Q) (k : R q → Alternative Q R A), (∀ r, motive (k r)) → motive (ask q k))
    (cut : ∀ p, motive p → motive (cut p)) (p : Alternative Q R A) : motive p := by
  induction p using program_induction with
  | answer a => exact answer a
  | request o k ih =>
    cases o with
    | some q => exact ask q k ih
    | none => exact cut (k ⟨⟩) (ih ⟨⟩)

/-- Searches run one after the other, until one of them has come to a cut. The result are the answers
that were found, and whether there was a cut. -/
def untilCut : List (Computation Q R (List A × Bool)) → Computation Q R (List A × Bool)
  | [] => pure ([], false)
  | p :: rest => bind p fun
    | (as, true) => pure (as, true)
    | (as, false) => bind (untilCut rest) fun x => pure (as ++ x.1, x.2)

/-- **The search through the paths of an alternative**, in their order. After a cut it goes on with
the paths that begin like the present one, up to the next cut, and tries no other. -/
def search : Alternative Q R A → Computation Q (Lists R) (List A × Bool) :=
  fold (fun a => pure ([a], false)) fun
    | some q, follow => perform q fun rs => untilCut (rs.map follow)
    | none, follow => bind (follow ⟨⟩) fun x => pure (x.1, true)

/-- **The search through several alternatives**, in their order, up to the first one with a cut. -/
def inOrder (alts : List (Alternative Q R A)) : Computation Q (Lists R) (List A × Bool) :=
  untilCut (alts.map search)

@[simp] theorem search_pure (a : A) : search (pure a : Alternative Q R A) = pure ([a], false) := rfl

@[simp] theorem search_ask (q : Q) (k : R q → Alternative Q R A) :
    search (ask q k) = perform q fun rs => untilCut (rs.map fun r => search (k r)) := rfl

@[simp] theorem search_cut (p : Alternative Q R A) :
    search (cut p) = bind (search p) fun x => pure (x.1, true) := rfl

theorem records_untilCut_cons {p : Computation Q R (List A × Bool)}
    {rest : List (Computation Q R (List A × Bool))} {zs : Transcript R} {as : List A}
    {ended : Bool} :
    Records (untilCut (p :: rest)) zs (as, ended) ↔
      (ended = true ∧ Records p zs (as, true)) ∨
        ∃ us vs xs ys, zs = us ++ vs ∧ as = xs ++ ys ∧ Records p us (xs, false) ∧
          Records (untilCut rest) vs (ys, ended) := by
  rw [untilCut, records_bind]
  constructor
  · rintro ⟨⟨xs, _ | _⟩, us, vs, here, later, rfl⟩
    · obtain ⟨⟨ys, o⟩, vs, _, later', last, rfl⟩ := (records_bind ..).mp later
      obtain ⟨rfl, same⟩ := (records_pure ..).mp last
      cases same
      exact .inr ⟨us, vs, xs, ys, by rw [List.append_nil], rfl, here, later'⟩
    · obtain ⟨rfl, same⟩ := (records_pure ..).mp later
      cases same
      exact .inl ⟨rfl, by rwa [List.append_nil]⟩
  · rintro (⟨rfl, here⟩ | ⟨us, vs, xs, ys, rfl, rfl, here, later⟩)
    · exact ⟨(as, true), zs, [], here, .done _, (List.append_nil zs).symm⟩
    · refine ⟨(xs, false), us, vs, here, ?_, rfl⟩
      exact (records_bind ..).mpr ⟨(ys, ended), vs, [], later, .done _, (List.append_nil vs).symm⟩

section Alternatives

variable {allow : ∀ q, R q → Prop} {p : Alternative Q R A} {zs : Transcript (Lists R)}
  {as : List A} {ended : Bool} {xs : Transcript R} {a : A}

/-- Some path of the alternative comes to a cut. So nothing is tried after this alternative. -/
inductive Cuts (allow : ∀ q, R q → Prop) : Alternative Q R A → Prop
  | here (k : PUnit → Alternative Q R A) : Cuts allow (perform (Response := WithCut R) none k)
  | ask {q : Q} {k : R q → Alternative Q R A} (r : R q) :
      allow q r → Cuts allow (k r) → Cuts allow (ask q k)

/-- **An answer that an alternative has by itself**, and what it rests on: its own path, and that at
no request on it a reply that is tried earlier leads to a cut. A cut on the path itself is no
condition. -/
inductive Found (allow : ∀ q, R q → Prop) (earlier : ∀ q, R q → R q → Prop) :
    Alternative Q R A → Transcript R → A → Prop
  | answer (a : A) : Found allow earlier (pure a) [] a
  | ask {q : Q} {k : R q → Alternative Q R A} {xs : Transcript R} {a : A} (r : R q) :
      allow q r → (∀ s, earlier q s r → allow q s → ¬ Cuts allow (k s)) →
        Found allow earlier (k r) xs a → Found allow earlier (ask q k) (⟨q, r⟩ :: xs) a
  | cut {k : PUnit → Alternative Q R A} {xs : Transcript R} {a : A} :
      Found allow earlier (k ⟨⟩) xs a →
        Found allow earlier (perform (Response := WithCut R) none k) xs a

theorem not_cuts_pure : ¬ Cuts allow (pure a : Alternative Q R A) := by
  intro h
  cases h

theorem cuts_cut : Cuts allow (cut p) := .here _

theorem cuts_ask {q : Q} {k : R q → Alternative Q R A} :
    Cuts allow (ask q k) ↔ ∃ r, allow q r ∧ Cuts allow (k r) := by
  constructor
  · intro h
    cases h with
    | ask r allowed h => exact ⟨r, allowed, h⟩
  · rintro ⟨r, allowed, h⟩
    exact .ask r allowed h

/-- With more replies there are more cuts. -/
theorem Cuts.mono {allow' : ∀ q, R q → Prop} (h : Cuts allow p) (more : ∀ q r, allow q r → allow' q r) :
    Cuts allow' p := by
  induction h with
  | here k => exact .here k
  | ask r allowed _ ih => exact .ask r (more _ _ allowed) ih

theorem found_pure {b : A} :
    Found allow earlier (pure b : Alternative Q R A) xs a ↔ xs = [] ∧ b = a := by
  constructor
  · intro h
    cases h
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact .answer _

theorem found_ask {q : Q} {k : R q → Alternative Q R A} :
    Found allow earlier (ask q k) xs a ↔
      ∃ r ys, xs = ⟨q, r⟩ :: ys ∧ allow q r ∧
        (∀ s, earlier q s r → allow q s → ¬ Cuts allow (k s)) ∧ Found allow earlier (k r) ys a := by
  constructor
  · intro h
    cases h with
    | ask r allowed uncut h => exact ⟨r, _, rfl, allowed, uncut, h⟩
  · rintro ⟨r, ys, rfl, allowed, uncut, h⟩
    exact .ask r allowed uncut h

theorem found_cut : Found allow earlier (cut p) xs a ↔ Found allow earlier p xs a := by
  constructor
  · intro h
    cases h with
    | cut h => exact h
  · exact fun h => .cut (k := fun _ => p) h

private theorem exists_split_cons {α : Type*} {stops found : α → Prop} {x : α} {rest : List α} :
    (∃ before y after, x :: rest = before ++ y :: after ∧ (∀ b ∈ before, ¬ stops b) ∧ found y) ↔
      found x ∨ ¬ stops x ∧
        ∃ before y after, rest = before ++ y :: after ∧ (∀ b ∈ before, ¬ stops b) ∧ found y := by
  constructor
  · rintro ⟨_ | ⟨b, before⟩, y, after, split, none_before, h⟩
    · obtain ⟨rfl, rfl⟩ := List.cons.inj split
      exact .inl h
    · obtain ⟨rfl, rfl⟩ := List.cons.inj split
      obtain ⟨here, later⟩ := List.forall_mem_cons.mp none_before
      exact .inr ⟨here, before, y, after, rfl, later, h⟩
  · rintro (h | ⟨here, before, y, after, rfl, later, h⟩)
    · exact ⟨[], x, rest, rfl, by simp, h⟩
    · exact ⟨x :: before, y, after, rfl, List.forall_mem_cons.mpr ⟨here, later⟩, h⟩

private theorem records_untilCut {ps : List (Alternative Q R A)}
    (run : Records (untilCut (ps.map search)) zs (as, ended))
    (each : ∀ p ∈ ps, ∀ us, us ⊆ zs → ∀ bs o, Records (search p) us (bs, o) →
      (o = true ↔ Cuts allow p) ∧ ∀ a, a ∈ bs ↔ ∃ xs, Found allow earlier p xs a) :
    (ended = true ↔ ∃ p ∈ ps, Cuts allow p) ∧
      ∀ a, a ∈ as ↔ ∃ before p after, ps = before ++ p :: after ∧ (∀ b ∈ before, ¬ Cuts allow b) ∧
        ∃ xs, Found allow earlier p xs a := by
  induction ps generalizing zs as ended with
  | nil =>
    obtain ⟨_, same⟩ := (records_pure ..).mp run
    cases same
    simp
  | cons p rest ih =>
    simp only [exists_split_cons, List.exists_mem_cons_iff]
    rw [List.map_cons, records_untilCut_cons] at run
    obtain ⟨rfl, here⟩ | ⟨us, vs, xs, ys, rfl, rfl, here, later⟩ := run
    · obtain ⟨stops, found⟩ := each p List.mem_cons_self zs (List.Subset.refl zs) as true here
      have cuts := stops.mp rfl
      exact ⟨iff_of_true rfl (.inl cuts), fun a =>
        (found a).trans (or_iff_left fun h => h.1 cuts).symm⟩
    · obtain ⟨stops, found⟩ := each p List.mem_cons_self us (List.subset_append_left ..) xs false here
      have uncut : ¬ Cuts allow p := fun h => by cases stops.mpr h
      obtain ⟨stops', found'⟩ := ih later fun q member ws sub => each q
        (List.mem_cons_of_mem _ member) ws (List.subset_append_of_subset_right _ sub)
      exact ⟨stops'.trans (or_iff_right uncut).symm, fun a => by
        rw [List.mem_append, found a, found' a, and_iff_right uncut]⟩

/-- **The search through one alternative.** It comes to a cut exactly if some path of the alternative
does, and it finds exactly the answers that the alternative has by itself. Each list on the path of
the search holds exactly the replies that are allowed, in the order in which they are tried. -/
theorem records_search (run : Records (search p) zs (as, ended))
    (complete : ∀ e ∈ zs, ∀ r, r ∈ e.2 ↔ allow e.1 r)
    (sorted : ∀ e ∈ zs, e.2.Pairwise (earlier e.1))
    (asymm : ∀ q r s, earlier q r s → ¬ earlier q s r) :
    (ended = true ↔ Cuts allow p) ∧ ∀ a, a ∈ as ↔ ∃ xs, Found allow earlier p xs a := by
  induction p using alternative_induction generalizing zs as ended with
  | answer b =>
    obtain ⟨_, same⟩ := (records_pure ..).mp run
    cases same
    exact ⟨iff_of_false (by simp) not_cuts_pure, fun a => by simp [found_pure, eq_comm]⟩
  | cut p ih =>
    rw [search_cut, records_bind] at run
    obtain ⟨⟨bs, o⟩, us, vs, here, last, rfl⟩ := run
    obtain ⟨rfl, same⟩ := (records_pure ..).mp last
    cases same
    rw [List.append_nil] at complete sorted
    refine ⟨iff_of_true rfl cuts_cut, fun a => ?_⟩
    simp only [found_cut]
    exact (ih here complete sorted).2 a
  | ask q k ih =>
    rw [search_ask, records_perform] at run
    obtain ⟨rs, vs, rfl, run⟩ := run
    have list := complete ⟨q, rs⟩ List.mem_cons_self
    have order : rs.Pairwise (earlier q) := sorted ⟨q, rs⟩ List.mem_cons_self
    obtain ⟨stops, found⟩ := records_untilCut (allow := allow) (earlier := earlier) (ps := rs.map k)
      (by rwa [List.map_map]) fun p member us sub bs o here => by
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp member
        exact ih r here (fun e inUs => complete e (List.mem_cons_of_mem _ (sub inUs)))
          fun e inUs => sorted e (List.mem_cons_of_mem _ (sub inUs))
    refine ⟨stops.trans ?_, fun a => (found a).trans ?_⟩
    · rw [cuts_ask]
      simp only [List.mem_map]
      constructor
      · rintro ⟨_, ⟨r, member, rfl⟩, h⟩
        exact ⟨r, (list r).mp member, h⟩
      · rintro ⟨r, allowed, h⟩
        exact ⟨_, ⟨r, (list r).mpr allowed, rfl⟩, h⟩
    · simp only [found_ask]
      constructor
      · rintro ⟨before, p, after, split, uncut, ys, h⟩
        obtain ⟨before, rest, rfl, rfl, split'⟩ := List.map_eq_append_iff.mp split
        obtain ⟨r, after, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp split'
        refine ⟨_, r, ys, rfl, (list r).mp (by simp), fun s sooner offered => ?_, h⟩
        rcases List.mem_append.mp ((list s).mpr offered) with member | member
        · exact uncut _ (List.mem_map_of_mem member)
        · rcases List.mem_cons.mp member with rfl | member
          · exact absurd sooner (asymm q s s sooner)
          · have := List.pairwise_cons.mp (List.pairwise_append.mp order).2.1
            exact absurd sooner (asymm q r s (this.1 s member))
      · rintro ⟨_, r, ys, rfl, allowed, uncut, h⟩
        obtain ⟨before, after, split⟩ := List.append_of_mem ((list r).mpr allowed)
        change rs = _ at split
        refine ⟨before.map k, k r, after.map k, by simp [split], fun b member => ?_, ys, h⟩
        obtain ⟨s, inBefore, rfl⟩ := List.mem_map.mp member
        rw [split] at order
        refine uncut s ((List.pairwise_append.mp order).2.2 s inBefore r List.mem_cons_self)
          ((list s).mp ?_)
        change s ∈ rs
        exact split ▸ List.mem_append_left _ inBefore

/-- **The search through alternatives in order.** It comes to a cut exactly if some alternative has
one, and it finds exactly the answers that an alternative has by itself, for every alternative with
no cut before it. -/
theorem records_inOrder {alts : List (Alternative Q R A)}
    (run : Records (inOrder alts) zs (as, ended))
    (complete : ∀ e ∈ zs, ∀ r, r ∈ e.2 ↔ allow e.1 r)
    (sorted : ∀ e ∈ zs, e.2.Pairwise (earlier e.1))
    (asymm : ∀ q r s, earlier q r s → ¬ earlier q s r) :
    (ended = true ↔ ∃ p ∈ alts, Cuts allow p) ∧
      ∀ a, a ∈ as ↔ ∃ before p after, alts = before ++ p :: after ∧
        (∀ b ∈ before, ¬ Cuts allow b) ∧ ∃ xs, Found allow earlier p xs a :=
  records_untilCut run fun _ _ _ sub _ _ here => records_search here
    (fun e inUs => complete e (sub inUs)) (fun e inUs => sorted e (sub inUs)) asymm

/-! ### Instances -/

variable {G : Type*} {E : Type*}

/-- A program as an alternative without cuts: the search goes on after each of its answers. -/
def plain : Computation Q R A → Alternative Q R A := fold pure ask

@[simp] theorem plain_pure (a : A) : plain (pure a : Computation Q R A) = pure a := rfl

@[simp] theorem plain_perform (q : Q) (k : R q → Computation Q R A) :
    plain (perform q k) = ask q fun r => plain (k r) := rfl

/-- A cut between `guard` and `body`: the search stays with the first answer of the guard, and goes on
with the body for it. The body can cut again. -/
def guarded (guard : Computation Q R G) (body : G → Alternative Q R A) : Alternative Q R A :=
  bind (plain guard) fun g => cut (body g)

/-- One answer only: there is a cut after each answer. -/
def once (p : Computation Q R A) : Alternative Q R A := guarded p pure

/-- Errors are caught: there is a cut when an error is raised, and the error is itself the last
answer. -/
def catching (p : Computation Q R (Except E A)) : Alternative Q R (Except E A) :=
  bind (plain p) fun
    | .ok a => pure (.ok a)
    | .error e => cut (pure (.error e))

/-! How these searches run: an alternative without cuts is collected, and of a guard the first answer
is looked for. -/

theorem search_plain_bind (p : Computation Q R B) (f : B → Alternative Q R A) :
    search (bind (plain p) f) = fold (fun b => search (f b))
      (fun q follow => perform q fun rs => untilCut (rs.map follow)) p := by
  induction p using program_induction with
  | answer b => rfl
  | request q k ih =>
    rw [plain_perform, perform_bind, search_ask, fold_perform]
    exact congrArg (perform q) (funext fun rs => congrArg (fun g => untilCut (rs.map g)) (funext ih))

theorem search_plain (p : Computation Q R A) :
    search (plain p) = bind (collect p) fun as => pure (as, false) := by
  have each (ps : List (Computation Q (Lists R) (List A))) :
      untilCut (ps.map fun p => bind p fun as => pure (as, false)) =
        bind (inTurn ps) fun as => pure (as, false) := by
    induction ps with
    | nil => rfl
    | cons p rest ih =>
      rw [List.map_cons, untilCut, inTurn, bind_assoc, bind_assoc, ih]
      simp only [pure_bind, bind_assoc]
  induction p using program_induction with
  | answer a => rfl
  | request q k ih =>
    rw [plain_perform, search_ask, collect_perform, perform_bind]
    congr 1
    funext rs
    rw [← each, List.map_map]
    exact congrArg (fun g => untilCut (rs.map g)) (funext ih)

theorem search_guarded (guard : Computation Q R G) (body : G → Alternative Q R A) :
    search (guarded guard body) = bind (first guard) fun
      | some g => bind (search (body g)) fun x => pure (x.1, true)
      | none => pure ([], false) := by
  have each (ps : List (Computation Q (Lists R) (Option G)))
      (h : Option G → Computation Q (Lists R) (List A × Bool)) (stops : h none = pure ([], false))
      (goes : ∀ g, ∃ c : Computation Q (Lists R) (List A × Bool),
        h (some g) = bind c fun x => pure (x.1, true)) :
      untilCut (ps.map fun p => bind p h) = bind (firstOf ps) h := by
    induction ps with
    | nil => exact stops.symm
    | cons p rest ih =>
      rw [List.map_cons, untilCut, firstOf, bind_assoc, bind_assoc]
      congr 1
      funext o
      cases o with
      | some g =>
        obtain ⟨c, same⟩ := goes g
        simp only [same, bind_assoc, pure_bind]
      | none => simp only [stops, pure_bind, List.nil_append, Prod.mk.eta, bind_pure, ih]
  rw [guarded, search_plain_bind]
  induction guard using program_induction with
  | answer g => rfl
  | request q k ih =>
    rw [fold_perform, first_perform, perform_bind]
    congr 1
    funext rs
    rw [← each _ _ rfl fun g => ⟨search (body g), rfl⟩, List.map_map]
    exact congrArg (fun g => untilCut (rs.map g)) (funext ih)

/-- **One answer only.** The search gives the first answer of the first alternative that has one. -/
theorem inOrder_once (ps : List (Computation Q R A)) :
    inOrder (ps.map once) =
      bind (firstOf (ps.map first)) fun o => pure (o.toList, o.isSome) := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    rw [inOrder] at ih ⊢
    rw [List.map_cons, List.map_cons, List.map_cons, untilCut, firstOf, bind_assoc, ih, once,
      search_guarded, bind_assoc]
    congr 1
    funext o
    cases o <;> simp

/-- **A condition with a default.** The default is tried only because the condition has no answer. -/
theorem inOrder_conditional (condition : Computation Q R G) (yes : G → Alternative Q R A)
    (no : Alternative Q R A) :
    inOrder [guarded condition yes, no] = bind (first condition) fun
      | some g => bind (search (yes g)) fun x => pure (x.1, true)
      | none => search no := by
  simp only [inOrder, List.map_cons, List.map_nil, untilCut, search_guarded, bind_assoc]
  congr 1
  funext o
  cases o with
  | some g => simp only [bind_assoc, pure_bind]
  | none =>
    simp only [pure_bind, List.nil_append, Prod.mk.eta, bind_pure]
    refine (congrArg (bind (search no)) (funext ?_)).trans (bind_pure _)
    rintro ⟨as, _ | _⟩ <;> simp

/-! What an answer of each of them rests on. -/

private theorem authorized_pure {a b : A} {xs : Transcript R} :
    Authorized allow (pure a) xs b ↔ xs = [] ∧ a = b := by
  rw [Authorized, records_pure]
  exact ⟨fun h => h.1, fun h => ⟨h, by simp [h.1, Available]⟩⟩

/-- A program without cuts, and then an alternative: there is a cut if the program has an answer with
one after it. -/
theorem cuts_plain_bind {p : Computation Q R B} {f : B → Alternative Q R A} :
    Cuts allow (bind (plain p) f) ↔ ∃ ys b, Authorized allow p ys b ∧ Cuts allow (f b) := by
  induction p using program_induction with
  | answer b =>
    simp only [plain_pure, pure_bind, authorized_pure]
    exact ⟨fun h => ⟨[], b, ⟨rfl, rfl⟩, h⟩, fun ⟨_, _, ⟨_, same⟩, h⟩ => same ▸ h⟩
  | request q k ih =>
    rw [plain_perform, perform_bind, cuts_ask]
    simp only [ih, authorized_perform]
    constructor
    · rintro ⟨r, allowed, ys, b, own, h⟩
      exact ⟨_, b, ⟨r, ys, rfl, allowed, own⟩, h⟩
    · rintro ⟨_, b, ⟨r, ys, rfl, allowed, own⟩, h⟩
      exact ⟨r, allowed, ys, b, own, h⟩

/-- **A program without cuts, and then an alternative.** The answer rests on its path in both, on this,
that no answer that the program has on an earlier path is followed by a cut, and on what it rests on
in the alternative. -/
theorem found_plain_bind {p : Computation Q R B} {f : B → Alternative Q R A} :
    Found allow earlier (bind (plain p) f) xs a ↔ ∃ us b vs, xs = us ++ vs ∧
      Authorized allow p us b ∧
      (∀ ys c, Before earlier ys us → Authorized allow p ys c → ¬ Cuts allow (f c)) ∧
      Found allow earlier (f b) vs a := by
  induction p using program_induction generalizing xs with
  | answer b =>
    simp only [plain_pure, pure_bind, authorized_pure]
    constructor
    · exact fun h => ⟨[], b, xs, rfl, ⟨rfl, rfl⟩, fun ys c before => (by cases before), h⟩
    · rintro ⟨_, _, vs, rfl, ⟨rfl, rfl⟩, _, h⟩
      exact h
  | request q k ih =>
    rw [plain_perform, perform_bind, found_ask]
    simp only [ih, cuts_plain_bind, authorized_perform]
    constructor
    · rintro ⟨r, _, rfl, allowed, uncut, us, b, vs, rfl, own, first, h⟩
      refine ⟨⟨q, r⟩ :: us, b, vs, rfl, ⟨r, us, rfl, allowed, own⟩, ?_, h⟩
      rintro _ c before ⟨s, ys, rfl, offered, found⟩ cuts
      rcases before_cons.mp before with sooner | ⟨rfl, branches⟩
      · exact uncut s sooner offered ⟨ys, c, found, cuts⟩
      · exact first ys c branches found cuts
    · rintro ⟨_, b, vs, rfl, ⟨r, us, rfl, allowed, own⟩, first, h⟩
      refine ⟨r, us ++ vs, rfl, allowed, ?_, us, b, vs, rfl, own, fun ys c before found =>
        first (⟨q, r⟩ :: ys) c (.later _ before) ⟨r, ys, rfl, allowed, found⟩, h⟩
      rintro s sooner offered ⟨ys, c, found, cuts⟩
      exact first (⟨q, s⟩ :: ys) c (.here _ _ sooner) ⟨s, ys, rfl, offered, found⟩ cuts

theorem not_cuts_plain {p : Computation Q R A} : ¬ Cuts allow (plain p) := by
  rw [← bind_pure (plain p), cuts_plain_bind]
  rintro ⟨_, _, _, h⟩
  exact not_cuts_pure h

/-- An answer of an alternative without cuts rests on its own path alone. -/
theorem found_plain {p : Computation Q R A} :
    Found allow earlier (plain p) xs a ↔ Authorized allow p xs a := by
  rw [← bind_pure (plain p), found_plain_bind]
  constructor
  · rintro ⟨us, b, vs, rfl, own, _, h⟩
    obtain ⟨rfl, rfl⟩ := found_pure.mp h
    rwa [List.append_nil]
  · exact fun h => ⟨xs, a, [], (List.append_nil xs).symm, h, fun _ _ _ _ => not_cuts_pure,
      .answer a⟩

theorem cuts_guarded {guard : Computation Q R G} {body : G → Alternative Q R A} :
    Cuts allow (guarded guard body) ↔ ∃ ys g, Authorized allow guard ys g := by
  simp only [guarded, cuts_plain_bind, cuts_cut, and_true]

/-- **After a cut**: the answer rests on the path of the guard's first answer, and on what it rests on
from there. No path of the guard that is tried earlier has an answer. -/
theorem found_guarded {guard : Computation Q R G} {body : G → Alternative Q R A} :
    Found allow earlier (guarded guard body) xs a ↔ ∃ us g vs, xs = us ++ vs ∧
      (Authorized allow guard us g ∧ ∀ ys h, Before earlier ys us → ¬ Authorized allow guard ys h) ∧
      Found allow earlier (body g) vs a := by
  simp only [guarded, found_plain_bind, found_cut, cuts_cut, not_true_eq_false, imp_false, and_assoc]

theorem cuts_once {p : Computation Q R A} :
    Cuts allow (once p) ↔ ∃ ys b, Authorized allow p ys b := cuts_guarded

/-- **One answer only**: it rests on its own path, and no path tried earlier has an answer. -/
theorem found_once {p : Computation Q R A} :
    Found allow earlier (once p) xs a ↔
      Authorized allow p xs a ∧ ∀ ys b, Before earlier ys xs → ¬ Authorized allow p ys b := by
  rw [once, found_guarded]
  constructor
  · rintro ⟨us, g, vs, rfl, h, last⟩
    obtain ⟨rfl, rfl⟩ := found_pure.mp last
    rwa [List.append_nil]
  · exact fun h => ⟨xs, a, [], (List.append_nil xs).symm, h, .answer a⟩

theorem cuts_catching {p : Computation Q R (Except E A)} :
    Cuts allow (catching p) ↔ ∃ ys e, Authorized allow p ys (.error e) := by
  rw [catching, cuts_plain_bind]
  constructor
  · rintro ⟨ys, e | b, own, h⟩
    · exact ⟨ys, e, own⟩
    · exact absurd h not_cuts_pure
  · rintro ⟨ys, e, own⟩
    exact ⟨ys, _, own, cuts_cut⟩

/-- **When errors are caught**, an answer, and also the error that is the last one, rests on its own
path, and no path tried earlier raises. -/
theorem found_catching {p : Computation Q R (Except E A)} {x : Except E A} :
    Found allow earlier (catching p) xs x ↔ Authorized allow p xs x ∧
      ∀ ys e, Before earlier ys xs → ¬ Authorized allow p ys (.error e) := by
  rw [catching, found_plain_bind]
  constructor
  · rintro ⟨us, e | b, vs, rfl, own, first, h⟩
    · obtain ⟨rfl, rfl⟩ := found_pure.mp (found_cut.mp h)
      rw [List.append_nil]
      exact ⟨own, fun ys e' before other => first ys _ before other cuts_cut⟩
    · obtain ⟨rfl, rfl⟩ := found_pure.mp h
      rw [List.append_nil]
      exact ⟨own, fun ys e' before other => first ys _ before other cuts_cut⟩
  · rintro ⟨own, first⟩
    refine ⟨xs, x, [], (List.append_nil xs).symm, own, fun ys c before other => ?_, ?_⟩
    · cases c with
      | error e => exact absurd other (first ys e before)
      | ok b => exact not_cuts_pure
    · cases x with
      | error e => exact .cut (.answer _)
      | ok b => exact .answer _

/-! ### Goals with cuts of their own

A program can call a goal that is searched by itself, with alternatives and cuts that are no matter of
the caller. For the caller this is one more kind of request. A reply to it is an answer of the goal
together with its path. It is allowed if the goal has this answer by itself, and the replies are
tried in the order of their paths. -/

/-- The alternative, with its path added to each answer. -/
def withPath : Alternative Q R A → Alternative Q R (Transcript R × A) :=
  fold (fun a => pure ([], a)) fun
    | some q, follow => ask q fun r => bind (follow r) fun x => pure (⟨q, r⟩ :: x.1, x.2)
    | none, follow => cut (follow ⟨⟩)

private theorem search_map (p : Alternative Q R A) (f : A → B) :
    search (bind p fun a => pure (f a)) = bind (search p) fun x => pure (x.1.map f, x.2) := by
  have each (ps : List (Computation Q (Lists R) (List A × Bool))) :
      untilCut (ps.map fun p => bind p fun x => pure (x.1.map f, x.2)) =
        bind (untilCut ps) fun x => pure (x.1.map f, x.2) := by
    induction ps with
    | nil => rfl
    | cons p rest ih =>
      rw [List.map_cons, untilCut, untilCut, bind_assoc, bind_assoc, ih]
      congr 1
      funext ⟨as, ended⟩
      cases ended <;> simp [bind_assoc]
  induction p using alternative_induction with
  | answer a => rfl
  | cut p ih =>
    change search (cut (bind p fun a => pure (f a))) = _
    simp only [search_cut, ih, bind_assoc, pure_bind]
  | ask q k ih =>
    change search (ask q fun r => bind (k r) fun a => pure (f a)) = _
    rw [search_ask, search_ask, perform_bind]
    congr 1
    funext rs
    rw [← each, List.map_map]
    exact congrArg (fun g => untilCut (rs.map g)) (funext ih)

private theorem cuts_map {f : A → B} : Cuts allow (bind p fun a => pure (f a)) ↔ Cuts allow p := by
  induction p using alternative_induction with
  | answer a => exact iff_of_false not_cuts_pure not_cuts_pure
  | cut p ih => exact iff_of_true cuts_cut cuts_cut
  | ask q k ih =>
    refine (cuts_ask (k := fun r => bind (k r) fun a => pure (f a))).trans ?_
    rw [cuts_ask]
    exact exists_congr fun r => and_congr_right fun _ => ih r

private theorem found_map {f : A → B} {b : B} :
    Found allow earlier (bind p fun a => pure (f a)) xs b ↔
      ∃ a, Found allow earlier p xs a ∧ f a = b := by
  induction p using alternative_induction generalizing xs with
  | answer a =>
    simp only [pure_bind, found_pure]
    exact ⟨fun h => ⟨a, ⟨h.1, rfl⟩, h.2⟩, fun ⟨_, ⟨nothing, same⟩, h⟩ => ⟨nothing, same ▸ h⟩⟩
  | cut p ih =>
    refine (found_cut (p := bind p fun a => pure (f a))).trans ?_
    simp only [found_cut, ih]
  | ask q k ih =>
    refine (found_ask (k := fun r => bind (k r) fun a => pure (f a))).trans ?_
    simp only [found_ask, cuts_map, ih]
    constructor
    · rintro ⟨r, ys, rfl, allowed, uncut, a, h, same⟩
      exact ⟨a, ⟨r, ys, rfl, allowed, uncut, h⟩, same⟩
    · rintro ⟨a, ⟨r, ys, rfl, allowed, uncut, h⟩, same⟩
      exact ⟨r, ys, rfl, allowed, uncut, a, h, same⟩

private theorem cuts_withPath : Cuts allow (withPath p) ↔ Cuts allow p := by
  induction p using alternative_induction with
  | answer a => exact iff_of_false not_cuts_pure not_cuts_pure
  | cut p ih => exact iff_of_true cuts_cut cuts_cut
  | ask q k ih =>
    refine (cuts_ask (k := fun r => bind (withPath (k r)) _)).trans ?_
    rw [cuts_ask]
    exact exists_congr fun r => and_congr_right fun _ => cuts_map.trans (ih r)

private theorem found_withPath {ys : Transcript R} {x : Transcript R × A} :
    Found allow earlier (withPath p) ys x ↔ ys = x.1 ∧ Found allow earlier p x.1 x.2 := by
  obtain ⟨xs, a⟩ := x
  induction p using alternative_induction generalizing ys xs with
  | answer b =>
    refine found_pure.trans ?_
    rw [found_pure, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩
  | cut p ih => exact found_cut.trans ((ih ..).trans (and_congr_right fun _ => found_cut.symm))
  | ask q k ih =>
    refine (found_ask (k := fun r => bind (withPath (k r)) _)).trans ?_
    simp only [found_ask, cuts_map, cuts_withPath, found_map]
    constructor
    · rintro ⟨r, us, rfl, allowed, uncut, ⟨vs, b⟩, h, same⟩
      cases same
      obtain ⟨rfl, h⟩ := (ih r _).mp h
      exact ⟨rfl, r, _, rfl, allowed, uncut, h⟩
    · rintro ⟨rfl, r, us, rfl, allowed, uncut, h⟩
      exact ⟨r, us, rfl, allowed, uncut, (us, a), (ih r _).mpr ⟨rfl, h⟩, rfl⟩

/-- The answers of a search come in the order of their paths. -/
private theorem pairwise_of_search {xs : List (Transcript R × A)}
    (run : Records (search (withPath p)) zs (xs, ended))
    (sorted : ∀ e ∈ zs, e.2.Pairwise (earlier e.1)) :
    xs.Pairwise fun x y => Before earlier x.1 y.1 := by
  induction p using alternative_induction generalizing zs xs ended with
  | answer a =>
    obtain ⟨_, same⟩ := (records_pure ..).mp run
    cases same
    exact List.pairwise_singleton ..
  | cut p ih =>
    obtain ⟨⟨ys, o⟩, us, vs, here, last, rfl⟩ := (records_bind ..).mp run
    obtain ⟨rfl, same⟩ := (records_pure ..).mp last
    cases same
    exact ih here fun e member => sorted e (List.mem_append_left _ member)
  | ask q k ih =>
    change Records (perform q fun rs => untilCut (rs.map fun r =>
      search (bind (withPath (k r)) fun x => pure (⟨q, r⟩ :: x.1, x.2)))) zs (xs, ended) at run
    rw [records_perform] at run
    obtain ⟨rs, vs, rfl, run⟩ := run
    have order : rs.Pairwise (earlier q) := sorted ⟨q, rs⟩ List.mem_cons_self
    replace sorted := fun e member => sorted e (List.mem_cons_of_mem _ member)
    suffices h : xs.Pairwise (fun x y => Before earlier x.1 y.1) ∧
        ∀ x ∈ xs, ∃ r ∈ rs, ∃ ys, x.1 = ⟨q, r⟩ :: ys from h.1
    change List (R q) at rs
    induction rs generalizing vs xs ended with
    | nil =>
      obtain ⟨_, same⟩ := (records_pure ..).mp run
      cases same
      simp
    | cons r rest ihRest =>
      obtain ⟨later, order⟩ := List.pairwise_cons.mp order
      have own {us : Transcript (Lists R)} {ys : List (Transcript R × A)} {o : Bool}
          (here : Records (search (bind (withPath (k r)) fun x =>
            pure (⟨q, r⟩ :: x.1, x.2))) us (ys, o))
          (sorted : ∀ e ∈ us, e.2.Pairwise (earlier e.1)) :
          ys.Pairwise (fun x y => Before earlier x.1 y.1) ∧
            ∀ x ∈ ys, ∃ ts, x.1 = ⟨q, r⟩ :: ts := by
        rw [search_map, records_bind] at here
        obtain ⟨⟨ws, o'⟩, us, _, here, last, rfl⟩ := here
        obtain ⟨rfl, same⟩ := (records_pure ..).mp last
        cases same
        rw [List.append_nil] at sorted
        refine ⟨List.pairwise_map.mpr ((ih r here sorted).imp fun h => .later _ h), fun x member => ?_⟩
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp member
        exact ⟨y.1, rfl⟩
      rw [List.map_cons, records_untilCut_cons] at run
      obtain ⟨_, here⟩ | ⟨us, vs, ys, ws, rfl, rfl, here, run⟩ := run
      · obtain ⟨pairs, form⟩ := own here sorted
        exact ⟨pairs, fun x member => ⟨r, List.mem_cons_self, form x member⟩⟩
      · obtain ⟨pairs, form⟩ := own here fun e member => sorted e (List.mem_append_left _ member)
        obtain ⟨pairs', form'⟩ := ihRest vs
          (fun e member => sorted e (List.mem_append_right _ member)) run order
        refine ⟨List.pairwise_append.mpr ⟨pairs, pairs', fun x first y second => ?_⟩,
          fun x member => ?_⟩
        · obtain ⟨ts, eq⟩ := form x first
          obtain ⟨s, inRest, ts', eq'⟩ := form' y second
          rw [eq, eq']
          exact .here _ _ (later s inRest)
        · rcases List.mem_append.mp member with first | second
          · exact ⟨r, List.mem_cons_self, form x first⟩
          · obtain ⟨s, inRest, h⟩ := form' x second
            exact ⟨s, List.mem_cons_of_mem _ inRest, h⟩

/-- **The answers of a goal are a list of replies as a search expects it**: complete, and in the order
in which they are tried (`before_asymm`). So `records_search` holds for the caller too, with a call
as a request. An answer of the caller then rests on its own path, on which each called goal has the
answer by itself, and on this, that nothing tried earlier comes to a cut of the caller. -/
theorem records_search_withPath {xs : List (Transcript R × A)}
    (run : Records (search (withPath p)) zs (xs, ended))
    (complete : ∀ e ∈ zs, ∀ r, r ∈ e.2 ↔ allow e.1 r)
    (sorted : ∀ e ∈ zs, e.2.Pairwise (earlier e.1))
    (asymm : ∀ q r s, earlier q r s → ¬ earlier q s r) :
    (∀ x, x ∈ xs ↔ Found allow earlier p x.1 x.2) ∧
      xs.Pairwise fun x y => Before earlier x.1 y.1 := by
  refine ⟨fun x => ?_, pairwise_of_search run sorted⟩
  rw [(records_search run complete sorted asymm).2 x]
  simp only [found_withPath, exists_eq_left]

end Alternatives

/-! ## Controls -/

namespace Controls

/-- What a search finds if the request `n` has the replies `replies n`, in this order. -/
def searchWith (replies : ℕ → List ℕ) (alts : List (Alternative ℕ (fun _ => ℕ) A)) :
    List A × Bool := fold id (fun q follow => follow (replies q)) (inOrder alts)

/-- **Errors are caught.** The error is the last answer, and what would have been tried later is left
out. Without this an error is an answer among the others. -/
theorem error_ends_the_search : let ps : List (Computation ℕ (fun _ => ℕ) (Except Unit ℕ)) :=
      [pure (.ok 1), pure (.error ()), pure (.ok 3)]
    searchWith (fun _ => []) (ps.map catching) = ([.ok 1, .error ()], true) ∧
      searchWith (fun _ => []) (ps.map plain) = ([.ok 1, .error (), .ok 3], false) :=
  ⟨rfl, rfl⟩

/-- A test, with a cut in one of its two branches only. -/
def branches : Alternative ℕ (fun _ => ℕ) ℕ :=
  ask 0 fun b => if b = 1 then cut (pure 10) else pure 20

/-- **A cut in a branch that is not taken does nothing.** The next clause is tried unless the test has
the reply `1`; then the answers that came before the cut stay. -/
theorem cut_in_one_branch :
    searchWith (fun _ => [0]) [branches, pure 30] = ([20, 30], false) ∧
      searchWith (fun _ => [0, 1, 0]) [branches, pure 30] = ([20, 10], true) ∧
      ∀ allow : ∀ _ : ℕ, ℕ → Prop, Cuts allow branches ↔ allow 0 1 := by
  refine ⟨rfl, rfl, fun allow => ?_⟩
  rw [branches, cuts_ask]
  constructor
  · rintro ⟨b, allowed, h⟩
    split_ifs at h with one
    · exact one ▸ allowed
    · exact absurd h not_cuts_pure
  · exact fun allowed => ⟨1, allowed, cuts_cut⟩

/-- **Two cuts in a row are not one cut after both goals.** The goal `0` has the replies `1` and `2`,
and only for `2` the second goal has one. After the first cut the search stays with `1` and finds
nothing. With a single cut after both goals it goes back to `2`. -/
theorem two_cuts :
    let replies : ℕ → List ℕ := fun n => if n = 0 then [1, 2] else if n = 2 then [5, 6] else []
    let goal (n : ℕ) : Computation ℕ (fun _ => ℕ) ℕ := perform n pure
    searchWith replies [guarded (goal 0) fun x => guarded (goal x) pure, pure 30] = ([], true) ∧
      searchWith replies [guarded (bind (goal 0) goal) pure, pure 30] = ([5], true) :=
  ⟨rfl, rfl⟩

/-- A cut, and after it a choice, which is the request `1`. Its first branch cuts again after the goal
`2`, its second branch is the answer `30`. -/
def nested : Alternative ℕ (fun _ => ℕ) ℕ :=
  guarded (perform 0 pure) fun _ => ask 1 fun branch =>
    if branch = 0 then guarded (perform 2 pure) pure else pure 30

/-- **A cut after a cut.** The second cut leaves out the other branch of the choice as well. If the
search does not come to it, that branch is tried, and nothing from before the first cut. -/
theorem nested_cut :
    let replies (last : List ℕ) : ℕ → List ℕ := fun n => if n = 2 then last else [0, 1]
    searchWith (replies [7, 8]) [nested, pure 40] = ([7], true) ∧
      searchWith (replies []) [nested, pure 40] = ([30], true) :=
  ⟨rfl, rfl⟩

/-- **A cut in a called goal is no cut of the caller.** The goal gives the first of two replies only.
As an alternative of the list it leaves out the next one, `40`. When it is called, its answer is the
one reply to a request, and `40` is tried. -/
theorem cut_in_a_called_goal :
    let goal : Alternative ℕ (fun _ => ℕ) ℕ := once (perform 0 pure)
    let answers := (searchWith (fun _ => [1, 2]) [withPath goal]).1.map Prod.snd
    searchWith (fun _ => [1, 2]) [goal, pure 40] = ([1], true) ∧
      searchWith (fun _ => answers) [ask 0 pure, pure 40] = ([1, 40], false) :=
  ⟨rfl, rfl⟩

end Controls

end Mettapedia.GSLT.Dynamics.ResumptionAlgebra
