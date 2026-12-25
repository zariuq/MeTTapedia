module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mettapedia.GSLT.Compilation.Hosting.Premises.SharedCalls
public import Mettapedia.GSLT.Compilation.Hosting.Premises.LeastModel

/-!
# Evaluation with a loop check

Evaluation can answer the premises of an inference one after the other, each to its end before the next one begins.
Then a request may be asked again while it is still being evaluated. A loop check says that it has no answer at this
place, and goes on.

For the request itself this is right. If it has an answer at all, then it has one for which it is not asked again
(`answered_iff`). For the requests between the two it is not: such a request may have been refused only because
of the place at which it was asked. So a refusal has to say which open requests it has met.

* `Program.without P O` is the program in which nothing answers the requests in `O`.
* `Refused P O q` says that `q` has no answer if the requests in `O` have none.
* **A request leaves the refusal of its own bodies** (`Refused.close`). If they fail when `q` and the requests in `O`
  have no answer, then `q` is refused when those in `O` have none. When no open request is left, it has no answer
  (`refused_empty_iff`), and the refusal can be kept for every later question.
* **What was refused because of a request that is refused in the end is refused as well** (`Refused.resolve`).

`run` is such an evaluation. It takes the first answer of each request. It keeps every answer, and every refusal that
met nothing open. The other refusals are pending. A pending refusal is used as long as the requests are open on which
it rests. When one of them is refused, the refusal rests on what that one has met. When one of them has an answer, it
is forgotten. For that everything is forgotten that became pending since this request began.

What `run` answers is an answer, and what it refuses without an open request has none (`run_right`). If each request
has at most one answer and there are finitely many, then it decides all of them, with whatever was kept from earlier
questions (`run_iff`).

A refusal may say that it rests on more requests than it has met. So one number is enough, the depth of the lowest
open request that was met (`fromLowest`). But it is not enough to look at the end of that one alone: a request between
the two can have an answer (`Examples.every_open_request_matters`).

The loop check keeps the question whether there is an answer. It does not keep the set of answers
(`Examples.answers_lost`), so a request whose answers are all wanted needs a table that is completed
(`Tabling.Finite`).

## References

* R. Bol, K. R. Apt, J. W. Klop, *An analysis of loop checking mechanisms for logic programs*, 1991
* A. Van Gelder, K. A. Ross, J. S. Schlipf, *The well-founded semantics for general logic programs*, 1991
  (unfounded sets)
* K. Sagonas, T. Swift, *An abstract machine for tabled execution of fixed-order stratified logic programs*, 1998
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Premises.CallReturn

/-! ## Programs in which some requests have no answer -/

section Refusals

universe u
variable {Request Value Test RuleId : Type u}

/-- The program in which nothing answers the requests in `O`. -/
def Program.without (P : Program Request Value Test RuleId) (O : Set Request) : Program Request Value Test RuleId where
  entry q r b := q ∉ O ∧ P.entry q r b
  holds := P.holds
  opensNames := P.opensNames

variable {P : Program Request Value Test RuleId} {O U : Set Request} {q : Request} {v : Value}

theorem Program.leastModel_iff :
    P.leastModel q v ↔ ∃ r b, P.entry q r b ∧ (P.scopedBody b).holdsIn P.holds P.leastModel v := by
  conv_lhs => rw [← P.consequence_leastModel]
  exact Iff.rfl

theorem Program.without_leastModel_iff : (P.without O).leastModel q v ↔
    q ∉ O ∧ ∃ r b, P.entry q r b ∧ (P.scopedBody b).holdsIn P.holds (P.without O).leastModel v := by
  rw [Program.leastModel_iff]
  constructor
  · rintro ⟨r, b, ⟨outside, entry⟩, holds⟩
    exact ⟨outside, r, b, entry, holds⟩
  · rintro ⟨outside, r, b, entry, holds⟩
    exact ⟨r, b, ⟨outside, entry⟩, holds⟩

theorem Program.without_le (fewer : O ⊆ U) : (P.without U).leastModel ≤ (P.without O).leastModel := by
  apply Program.leastModel_le
  rintro q v ⟨r, b, ⟨outside, entry⟩, holds⟩
  exact Program.without_leastModel_iff.2 ⟨fun inside => outside (fewer inside), r, b, entry, holds⟩

@[simp] theorem Program.without_empty : (P.without ∅).leastModel = P.leastModel := by
  have same : P.without ∅ = P := by simp [Program.without]
  rw [same]

theorem Program.without_le_leastModel : (P.without O).leastModel ≤ P.leastModel := by
  simpa using Program.without_le (P := P) (Set.empty_subset O)

variable (P O) in
/-- `q` has no answer if the requests in `O` have none. -/
def Refused (q : Request) : Prop := ∀ v, ¬ (P.without O).leastModel q v

variable (P O) in
/-- The body `b` gives no answer if the requests in `O` have none. -/
def Fails (b : Body Request Value Test) : Prop :=
  ∀ v, ¬ (P.scopedBody b).holdsIn P.holds (P.without O).leastModel v

theorem refused_empty_iff : Refused P ∅ q ↔ ∀ v, ¬ P.leastModel q v := by simp [Refused]

theorem Refused.mono (more : O ⊆ U) (refused : Refused P O q) : Refused P U q :=
  fun v answer => refused v (Program.without_le more q v answer)

/-- A request that is open is refused at once. -/
theorem Refused.of_mem (inside : q ∈ O) : Refused P O q :=
  fun _ answer => (Program.without_leastModel_iff.1 answer).1 inside

theorem Fails.mono {b : Body Request Value Test} (more : O ⊆ U) (fails : Fails P O b) : Fails P U b :=
  fun v holds => fails v (Body.holdsIn_mono (Program.without_le more) _ v holds)

/-- **A request leaves the refusal of its own bodies.** If each body fails when `q` and the requests in `O` have no
answer, then `q` has no answer when the requests in `O` have none: the model in which `q` has no answer is closed. -/
theorem Refused.close (fails : ∀ r b, P.entry q r b → Fails P (insert q O) b) : Refused P O q := by
  have least : (P.without O).leastModel ≤ (P.without (insert q O)).leastModel := by
    apply Program.leastModel_le
    rintro p v ⟨r, b, ⟨outside, entry⟩, holds⟩
    by_cases same : p = q
    · subst same
      exact absurd holds (fails r b entry v)
    · exact Program.without_leastModel_iff.2 ⟨by simp [same, outside], r, b, entry, holds⟩
  exact fun v answer => Refused.of_mem (Set.mem_insert q O) v (least q v answer)

/-- **What was refused because of requests that are refused in the end is refused as well.** -/
theorem Refused.resolve (none : ∀ p ∈ U, Refused P O p) (refused : Refused P (O ∪ U) q) : Refused P O q := by
  have least : (P.without O).leastModel ≤ (P.without (O ∪ U)).leastModel := by
    apply Program.leastModel_le
    rintro p v ⟨r, b, ⟨outside, entry⟩, holds⟩
    refine Program.without_leastModel_iff.2 ⟨?_, r, b, entry, holds⟩
    rintro (inside | inside)
    · exact outside inside
    · exact none p inside v (Program.without_leastModel_iff.2 ⟨outside, r, b, entry,
        Body.holdsIn_mono (Program.without_le Set.subset_union_left) _ v holds⟩)
  exact fun v answer => refused v (least q v answer)

/-- **The loop check keeps the question whether there is an answer.** -/
theorem answered_iff : (∃ v, P.leastModel q v) ↔
    ∃ r b, P.entry q r b ∧ ∃ v, (P.scopedBody b).holdsIn P.holds (P.without {q}).leastModel v := by
  constructor
  · rintro ⟨v, answer⟩
    by_contra none
    refine refused_empty_iff.1 (Refused.close (O := ∅) ?_) v answer
    rintro r b entry w holds
    exact none ⟨r, b, entry, w, by simpa using holds⟩
  · rintro ⟨r, b, entry, v, holds⟩
    exact ⟨v, Program.leastModel_iff.2 ⟨r, b, entry, Body.holdsIn_mono Program.without_le_leastModel _ v holds⟩⟩

/-! ### Bodies -/

theorem Program.scopedBody_check (g : Test) (b : Body Request Value Test) :
    P.scopedBody (.check g b) = .check g (P.scopedBody b) := by
  cases on : P.opensNames <;> simp [Program.scopedBody, on, withoutFresh]

theorem Program.scopedBody_invoke (p : Request) (resume : Value → Body Request Value Test) :
    P.scopedBody (.invoke p resume) = .invoke p fun v => P.scopedBody (resume v) := by
  cases on : P.opensNames <;> simp [Program.scopedBody, on, withoutFresh]

theorem Fails.refuse : Fails P O .refuse := by
  intro v
  cases on : P.opensNames <;> simp [Program.scopedBody, on, withoutFresh, Body.holdsIn]

theorem Fails.fresh (closed : P.opensNames = false) {branch : Nat → Body Request Value Test}
    {rest : Body Request Value Test} : Fails P O (.fresh branch rest) := by
  intro v
  simp [Program.scopedBody, closed, withoutFresh, Body.holdsIn]

theorem Fails.check {g : Test} {b : Body Request Value Test} (fails : P.holds g → Fails P O b) :
    Fails P O (.check g b) := by
  intro v holds
  rw [Program.scopedBody_check] at holds
  exact fails holds.1 v holds.2

/-- A premise fails if nothing follows from any of its answers, so in particular if it has none. -/
theorem Fails.invoke {p : Request} {resume : Value → Body Request Value Test}
    (fails : ∀ v, (P.without O).leastModel p v → Fails P O (resume v)) : Fails P O (.invoke p resume) := by
  intro v holds
  rw [Program.scopedBody_invoke] at holds
  obtain ⟨w, answer, holds⟩ := holds
  exact fails w answer v holds

end Refusals

/-! ## The evaluation -/

section Evaluation

variable {Request Value Test RuleId : Type} [DecidableEq Request]

/-- What an evaluation says of a request: an answer, or that there is none if the requests in `met` have none, or
neither of the two. -/
inductive Outcome (Request Value : Type) where
  | answer (v : Value)
  | refused (met : Finset Request)
  | undecided
  deriving DecidableEq

/-- What a body says behind the answer of a request. If this request can have a second answer, then nothing is known
when the first one does not lead further. -/
def Outcome.behind (single : Bool) : Outcome Request Value → Outcome Request Value
  | .refused met => if single then .refused met else .undecided
  | found => found

/-- What two bodies say together: an answer of one of them, or that both are refused. -/
def Outcome.or : Outcome Request Value → Outcome Request Value → Outcome Request Value
  | .answer v, _ => .answer v
  | .refused met, .refused more => .refused (met ∪ more)
  | _, .answer v => .answer v
  | _, _ => .undecided

/-- What is known between the requests. `kept` has the answers, and the refusals that hold whatever is open. `pending`
has the other refusals, each with the open requests on which it rests. -/
structure Store (Request Value : Type) where
  kept : Request → Option (Option Value)
  pending : List (Request × Finset Request)

/-- `q` is refused because of the requests in `met`. What was refused because of `q` is refused because of them as well,
and what rests on nothing is kept. -/
def Store.refuse (s : Store Request Value) (q : Request) (met : Finset Request) : Store Request Value :=
  let all := (q, met) :: s.pending.map fun e => (e.1, if q ∈ e.2 then e.2.erase q ∪ met else e.2)
  ⟨fun p => (s.kept p).or (if (p, ∅) ∈ all then some none else none), all.filter fun e => e.2 ≠ ∅⟩

variable {P : Program Request Value Test RuleId} (plan : SharedCalls.Effective P) (single : Request → Bool)
  (round : List Request → Finset Request → Finset Request)

/-- The body, premise by premise. `ask` evaluates a request. -/
def runBody (ask : Store Request Value → Request → Outcome Request Value × Store Request Value) :
    Body Request Value Test → Store Request Value → Outcome Request Value × Store Request Value
  | .refuse, s => (.refused ∅, s)
  | .fresh _ _, s => (.refused ∅, s)
  | .yield v, s => (.answer v, s)
  | .check g b, s => if plan.test g then runBody ask b s else (.refused ∅, s)
  | .invoke q resume, s =>
    match ask s q with
    | (.answer v, t) => ((runBody ask (resume v) t).1.behind (single q), (runBody ask (resume v) t).2)
    | (other, t) => (other, t)

/-- The bodies in their order, until one has an answer. -/
def runBodies (ask : Store Request Value → Request → Outcome Request Value × Store Request Value) :
    List (Body Request Value Test) → Store Request Value → Outcome Request Value × Store Request Value
  | [], s => (.refused ∅, s)
  | b :: rest, s =>
    match runBody plan single ask b s with
    | (.answer v, t) => (.answer v, t)
    | (found, t) => (found.or (runBodies ask rest t).1, (runBodies ask rest t).2)

/-- The evaluation of a request below the open requests `O`, the last one first, to a depth of `n` requests. With an
answer everything is forgotten that became pending since the request began. `round` can replace the open requests on
which a refusal rests by more of them. -/
def run : Nat → List Request → Store Request Value → Request → Outcome Request Value × Store Request Value
  | 0, _, s, _ => (.undecided, s)
  | n + 1, O, s, q =>
    if q ∈ O then (.refused {q}, s)
    else match s.kept q, s.pending.lookup q with
      | some (some v), _ => (.answer v, s)
      | some none, _ => (.refused ∅, s)
      | none, some met => (.refused met, s)
      | none, none =>
        match runBodies plan single (run n (q :: O)) ((plan.entries q).map Prod.snd) s with
        | (.answer v, t) => (.answer v, ⟨Function.update t.kept q (some (some v)), s.pending⟩)
        | (.refused met, t) => (.refused (round O (met.erase q)), t.refuse q (round O (met.erase q)))
        | (.undecided, t) => (.undecided, ⟨t.kept, s.pending⟩)

/-! ### What is said is right -/

variable (P) in
/-- The requests that are called `single` have at most one answer. -/
def AtMostOne (single : Request → Bool) : Prop :=
  ∀ q, single q = true → ∀ v w, P.leastModel q v → P.leastModel q w → v = w

omit [DecidableEq Request] in
/-- Open requests are replaced by more of them, and they are open too. -/
def Rounds : Prop := ∀ O met, (∀ p ∈ met, p ∈ O) → met ⊆ round O met ∧ ∀ p ∈ round O met, p ∈ O

variable (P) in
/-- What is said of `q` below the open requests `O` is right. -/
structure Outcome.Right (O : List Request) (q : Request) (o : Outcome Request Value) : Prop where
  answer : ∀ {v}, o = .answer v → P.leastModel q v
  refused : ∀ {met}, o = .refused met → (∀ p ∈ met, p ∈ O) ∧ Refused P (met : Set Request) q

variable (P) in
/-- What is said of the body `b` below the open requests `O` is right. -/
structure Outcome.RightFor (O : List Request) (b : Body Request Value Test) (o : Outcome Request Value) : Prop where
  answer : ∀ {v}, o = .answer v → (P.scopedBody b).holdsIn P.holds P.leastModel v
  refused : ∀ {met}, o = .refused met → (∀ p ∈ met, p ∈ O) ∧ Fails P (met : Set Request) b

variable (P) in
/-- What is known below the open requests `O` is right. -/
structure Store.Right (O : List Request) (s : Store Request Value) : Prop where
  answer : ∀ {q v}, s.kept q = some (some v) → P.leastModel q v
  none : ∀ {q}, s.kept q = some none → Refused P ∅ q
  pending : ∀ e ∈ s.pending, (∀ p ∈ e.2, p ∈ O) ∧ Refused P (e.2 : Set Request) e.1

omit [DecidableEq Request] in
/-- With nothing known everything is right. -/
theorem Store.Right.nothing (O : List Request) : (⟨fun _ => .none, []⟩ : Store Request Value).Right P O :=
  ⟨nofun, nofun, nofun⟩

omit [DecidableEq Request] in
theorem Store.Right.below {O : List Request} {s : Store Request Value} (right : s.Right P O) (q : Request) :
    s.Right P (q :: O) :=
  ⟨right.answer, right.none, fun e member =>
    ⟨fun p inside => List.mem_cons_of_mem _ ((right.pending e member).1 p inside), (right.pending e member).2⟩⟩

omit [DecidableEq Request] in
private theorem behind_answer {o : Outcome Request Value} {alone : Bool} {v : Value}
    (same : o.behind alone = .answer v) : o = .answer v := by
  cases o <;> cases alone <;> simp_all [Outcome.behind]

omit [DecidableEq Request] in
private theorem behind_refused {o : Outcome Request Value} {alone : Bool} {met : Finset Request}
    (same : o.behind alone = .refused met) : alone = true ∧ o = .refused met := by
  cases o <;> cases alone <;> simp_all [Outcome.behind]

private theorem or_answer {o x : Outcome Request Value} {v : Value} (same : o.or x = .answer v) :
    o = .answer v ∨ x = .answer v := by
  cases o <;> cases x <;> simp_all [Outcome.or]

private theorem or_refused {o x : Outcome Request Value} {all : Finset Request} (same : o.or x = .refused all) :
    ∃ met more, o = .refused met ∧ x = .refused more ∧ all = met ∪ more := by
  cases o <;> cases x <;> simp_all [Outcome.or]

/-- **When `q` is refused, what rested on `q` rests on what `q` has met.** -/
theorem Store.Right.refuse {O : List Request} {s : Store Request Value} {q : Request} {met : Finset Request}
    (right : s.Right P (q :: O)) (inside : ∀ p ∈ met, p ∈ O) (refused : Refused P (met : Set Request) q) :
    (s.refuse q met).Right P O := by
  have all : ∀ e ∈ (q, met) :: s.pending.map fun e => (e.1, if q ∈ e.2 then e.2.erase q ∪ met else e.2),
      (∀ p ∈ e.2, p ∈ O) ∧ Refused P (e.2 : Set Request) e.1 := by
    intro e member
    rcases List.mem_cons.1 member with rfl | member
    · exact ⟨inside, refused⟩
    · obtain ⟨⟨p, rests⟩, was, rfl⟩ := List.mem_map.1 member
      obtain ⟨within, because⟩ := right.pending _ was
      by_cases self : q ∈ rests
      · simp only [self, ite_true]
        constructor
        · intro r member
          rcases Finset.mem_union.1 member with member | member
          · rw [Finset.mem_erase] at member
            exact (List.mem_cons.1 (within r member.2)).resolve_left member.1
          · exact inside r member
        · refine Refused.resolve (U := {q}) ?_ (because.mono ?_)
          · rintro _ rfl
            exact refused.mono fun r member => by simp [Finset.mem_coe.1 member]
          · intro r member
            by_cases same : r = q
            · exact .inr same
            · exact .inl (by simp [same, Finset.mem_coe.1 member])
      · simp only [self, ite_false]
        exact ⟨fun r member => (List.mem_cons.1 (within r member)).resolve_left fun same => self (same ▸ member),
          because⟩
  refine ⟨fun {p v} same => ?_, fun {p} same => ?_, fun e member => all e (List.mem_filter.1 member).1⟩
  · simp only [Store.refuse] at same
    cases before : s.kept p with
    | some found => exact right.answer (by simpa [before] using same)
    | none =>
      rw [before, Option.none_or] at same
      split at same <;> simp at same
  · simp only [Store.refuse] at same
    cases before : s.kept p with
    | some found => exact right.none (by simpa [before] using same)
    | none =>
      rw [before, Option.none_or] at same
      split at same
      · next member => simpa using (all _ member).2
      · simp at same

section Right

variable {plan single round} {O : List Request}
  {ask : Store Request Value → Request → Outcome Request Value × Store Request Value}

omit [DecidableEq Request] in
theorem runBody_right (one : AtMostOne P single)
    (asked : ∀ s q, s.Right P O → (ask s q).1.Right P O q ∧ (ask s q).2.Right P O) :
    ∀ b s, s.Right P O →
      (runBody plan single ask b s).1.RightFor P O b ∧ (runBody plan single ask b s).2.Right P O := by
  intro b
  induction b with
  | refuse => exact fun s right => ⟨⟨nofun, by rintro met ⟨⟩; exact ⟨by simp, Fails.refuse⟩⟩, right⟩
  | fresh => exact fun s right => ⟨⟨nofun, by rintro met ⟨⟩; exact ⟨by simp, Fails.fresh plan.opensNames⟩⟩, right⟩
  | yield v =>
    refine fun s right => ⟨⟨?_, nofun⟩, right⟩
    rintro w ⟨⟩
    simp [Program.scopedBody, plan.opensNames, withoutFresh, Body.holdsIn]
  | check g b ih =>
    intro s right
    by_cases holds : plan.test g = true
    · simp only [runBody, holds, ite_true]
      obtain ⟨said, known⟩ := ih s right
      refine ⟨⟨fun same => ?_, fun same => ?_⟩, known⟩
      · rw [Program.scopedBody_check]
        exact ⟨plan.test_iff.1 holds, said.answer same⟩
      · exact ⟨(said.refused same).1, Fails.check fun _ => (said.refused same).2⟩
    · simp only [runBody, holds]
      refine ⟨⟨nofun, ?_⟩, right⟩
      rintro met ⟨⟩
      exact ⟨by simp, Fails.check fun holds' => absurd (plan.test_iff.2 holds') holds⟩
  | invoke q resume ih =>
    intro s right
    obtain ⟨here, known⟩ := asked s q right
    simp only [runBody]
    rcases found : ask s q with ⟨o, t⟩
    rw [found] at here known
    cases o with
    | undecided => exact ⟨⟨nofun, nofun⟩, known⟩
    | refused met =>
      refine ⟨⟨nofun, ?_⟩, known⟩
      rintro more ⟨⟩
      exact ⟨(here.refused rfl).1, Fails.invoke fun v answer => absurd answer ((here.refused rfl).2 v)⟩
    | answer v =>
      obtain ⟨next, later⟩ := ih v t known
      refine ⟨⟨fun same => ?_, fun same => ?_⟩, later⟩
      · rw [Program.scopedBody_invoke]
        exact ⟨v, here.answer rfl, next.answer (behind_answer same)⟩
      · obtain ⟨alone, same⟩ := behind_refused same
        refine ⟨(next.refused same).1, Fails.invoke fun w answer => ?_⟩
        rw [← one q alone v w (here.answer rfl) (Program.without_le_leastModel q w answer)]
        exact (next.refused same).2

theorem runBodies_right (one : AtMostOne P single)
    (asked : ∀ s q, s.Right P O → (ask s q).1.Right P O q ∧ (ask s q).2.Right P O) :
    ∀ bs s, s.Right P O →
      (∀ v, (runBodies plan single ask bs s).1 = .answer v →
        ∃ b ∈ bs, (P.scopedBody b).holdsIn P.holds P.leastModel v) ∧
      (∀ met, (runBodies plan single ask bs s).1 = .refused met →
        (∀ p ∈ met, p ∈ O) ∧ ∀ b ∈ bs, Fails P (met : Set Request) b) ∧
      (runBodies plan single ask bs s).2.Right P O := by
  intro bs
  induction bs with
  | nil => exact fun s right => ⟨nofun, by rintro met ⟨⟩; simp, right⟩
  | cons b rest ih =>
    intro s right
    obtain ⟨here, known⟩ := runBody_right (plan := plan) one asked b s right
    simp only [runBodies]
    rcases found : runBody plan single ask b s with ⟨o, t⟩
    rw [found] at here known
    obtain ⟨answers, refusals, later⟩ := ih t known
    have both : (∀ v, (o.or (runBodies plan single ask rest t).1) = .answer v →
          ∃ b' ∈ b :: rest, (P.scopedBody b').holdsIn P.holds P.leastModel v) ∧
        (∀ met, (o.or (runBodies plan single ask rest t).1) = .refused met →
          (∀ p ∈ met, p ∈ O) ∧ ∀ b' ∈ b :: rest, Fails P (met : Set Request) b') := by
      refine ⟨fun v same => ?_, fun all same => ?_⟩
      · rcases or_answer same with same | same
        · exact ⟨b, by simp, here.answer same⟩
        · obtain ⟨b', member, holds⟩ := answers v same
          exact ⟨b', List.mem_cons_of_mem _ member, holds⟩
      · obtain ⟨met, more, first, second, rfl⟩ := or_refused same
        obtain ⟨within, fails⟩ := here.refused first
        obtain ⟨within', fails'⟩ := refusals more second
        refine ⟨fun p member => (Finset.mem_union.1 member).elim (within p) (within' p), fun b' member => ?_⟩
        rcases List.mem_cons.1 member with rfl | member
        · exact fails.mono (by simp)
        · exact (fails' b' member).mono (by simp)
    cases o with
    | answer v => exact ⟨by rintro w ⟨⟩; exact ⟨b, by simp, here.answer rfl⟩, nofun, known⟩
    | refused met => exact ⟨both.1, both.2, later⟩
    | undecided => exact ⟨both.1, both.2, later⟩

/-- **What the evaluation says is right, and what it keeps is right**, below any open requests and with everything that
was known before. -/
theorem run_right (one : AtMostOne P single) (rounds : Rounds round) : ∀ n O s q, s.Right P O →
    (run plan single round n O s q).1.Right P O q ∧ (run plan single round n O s q).2.Right P O := by
  intro n
  induction n with
  | zero => exact fun O s q right => ⟨⟨nofun, nofun⟩, right⟩
  | succ n ih =>
    intro O s q right
    by_cases inside : q ∈ O
    · simp only [run, inside, ite_true]
      refine ⟨⟨nofun, ?_⟩, right⟩
      rintro met ⟨⟩
      exact ⟨by simpa using inside, Refused.of_mem (by simp)⟩
    simp only [run, inside, ite_false]
    cases before : s.kept q with
    | some found =>
      cases found with
      | some v => exact ⟨⟨by rintro w ⟨⟩; exact right.answer before, nofun⟩, right⟩
      | none => exact ⟨⟨nofun, by rintro met ⟨⟩; exact ⟨by simp, by simpa using right.none before⟩⟩, right⟩
    | none =>
      cases waiting : s.pending.lookup q with
      | some met =>
        have member : (q, met) ∈ s.pending := by
          obtain ⟨first, rest, same, _⟩ := List.lookup_eq_some_iff.1 waiting
          simp [same]
        exact ⟨⟨nofun, by rintro more ⟨⟩; exact right.pending _ member⟩, right⟩
      | none =>
        obtain ⟨answers, refusals, known⟩ := runBodies_right (plan := plan) one (ih (q :: O))
          ((plan.entries q).map Prod.snd) s (right.below q)
        dsimp only
        rcases found : runBodies plan single (run plan single round n (q :: O)) ((plan.entries q).map Prod.snd) s
          with ⟨o, t⟩
        rw [found] at answers refusals known
        cases o with
        | undecided => exact ⟨⟨nofun, nofun⟩, known.answer, known.none, right.pending⟩
        | answer v =>
          have answer : P.leastModel q v := by
            obtain ⟨b, member, holds⟩ := answers v rfl
            obtain ⟨⟨r, b⟩, entry, rfl⟩ := List.mem_map.1 member
            exact Program.leastModel_iff.2 ⟨r, b, plan.entry_iff.1 entry, holds⟩
          refine ⟨⟨by rintro w ⟨⟩; exact answer, nofun⟩, fun {p w} same => ?_, fun {p} same => ?_, right.pending⟩
          · by_cases self : p = q
            · subst self
              obtain rfl : v = w := by simpa using same
              exact answer
            · exact known.answer (by simpa [self] using same)
          · by_cases self : p = q
            · subst self
              simp at same
            · exact known.none (by simpa [self] using same)
        | refused met =>
          obtain ⟨within, fails⟩ := refusals met rfl
          obtain ⟨more, open'⟩ := rounds O (met.erase q) fun p member => by
            rw [Finset.mem_erase] at member
            exact (List.mem_cons.1 (within p member.2)).resolve_left member.1
          have refused : Refused P (round O (met.erase q) : Set Request) q := by
            refine Refused.mono (O := (met.erase q : Set Request)) (fun p member => more member) ?_
            refine Refused.close fun r b entry => ?_
            refine (fails b (List.mem_map.2 ⟨(r, b), plan.entry_iff.2 entry, rfl⟩)).mono fun p member => ?_
            by_cases self : p = q
            · exact .inl self
            · exact .inr (by simp [self, Finset.mem_coe.1 member])
          exact ⟨⟨nofun, by rintro _ ⟨⟩; exact ⟨open', refused⟩⟩, known.refuse open' refused⟩

/-- **What is refused without an open request has no answer.** -/
theorem run_refused (one : AtMostOne P single) (rounds : Rounds round) {n : Nat} {s : Store Request Value}
    {q : Request} (right : s.Right P O) (said : (run plan single round n O s q).1 = .refused ∅) :
    ∀ v, ¬ P.leastModel q v :=
  refused_empty_iff.1 (by simpa using ((run_right (plan := plan) one rounds n O s q right).1.refused said).2)

end Right

/-! ### Finitely many requests with at most one answer -/

section Decides

variable {plan round} {ask : Store Request Value → Request → Outcome Request Value × Store Request Value}

omit [DecidableEq Request] in
private theorem runBody_decides (asked : ∀ s q, (ask s q).1 ≠ .undecided) :
    ∀ b s, (runBody plan (fun _ => true) ask b s).1 ≠ .undecided := by
  intro b
  induction b with
  | refuse | fresh | yield => simp [runBody]
  | check g b ih => intro s; simp only [runBody]; split <;> simp_all
  | invoke q resume ih =>
    intro s
    have here := asked s q
    simp only [runBody]
    rcases found : ask s q with ⟨o, t⟩
    rw [found] at here
    cases o with
    | undecided => exact absurd rfl here
    | refused met => simp
    | answer v =>
      have next := ih v t
      dsimp only
      cases said : (runBody plan (fun _ => true) ask (resume v) t).1 <;> simp_all [Outcome.behind]

private theorem runBodies_decides (asked : ∀ s q, (ask s q).1 ≠ .undecided) :
    ∀ bs s, (runBodies plan (fun _ => true) ask bs s).1 ≠ .undecided := by
  intro bs
  induction bs with
  | nil => simp [runBodies]
  | cons b rest ih =>
    intro s
    have here := runBody_decides (plan := plan) asked b s
    simp only [runBodies]
    rcases found : runBody plan (fun _ => true) ask b s with ⟨o, t⟩
    rw [found] at here
    have later := ih t
    cases o with
    | undecided => exact absurd rfl here
    | answer v => simp
    | refused met =>
      dsimp only
      cases said : (runBodies plan (fun _ => true) ask rest t).1 <;> simp_all [Outcome.or]

/-- **Finitely many requests with at most one answer are all decided.** Each request that is entered is a new open one,
so the depth is at most their number. -/
theorem run_decides [Fintype Request] : ∀ (n : Nat) (O : List Request) (s : Store Request Value) (q : Request),
    (Finset.univ \ O.toFinset).card < n → (run plan (fun _ => true) round n O s q).1 ≠ .undecided := by
  intro n
  induction n with
  | zero => intro O s q small; exact absurd small (Nat.not_lt_zero _)
  | succ n ih =>
    intro O s q small
    by_cases inside : q ∈ O
    · simp [run, inside]
    simp only [run, inside, ite_false]
    cases s.kept q with
    | some found => cases found <;> simp
    | none =>
      cases s.pending.lookup q with
      | some met => simp
      | none =>
        have fewer : (Finset.univ \ (q :: O).toFinset).card < n := by
          have smaller : (Finset.univ \ (q :: O).toFinset).card < (Finset.univ \ O.toFinset).card := by
            apply Finset.card_lt_card
            rw [List.toFinset_cons]
            refine ⟨Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (Finset.subset_insert q _), fun more => ?_⟩
            have member := more (Finset.mem_sdiff.2 ⟨Finset.mem_univ q, by simpa using inside⟩)
            exact (Finset.mem_sdiff.1 member).2 (Finset.mem_insert_self q _)
          omega
        have decided := runBodies_decides (plan := plan) (fun t p => ih (q :: O) t p fewer)
          ((plan.entries q).map Prod.snd) s
        dsimp only
        rcases found : runBodies plan (fun _ => true) (run plan (fun _ => true) round n (q :: O))
          ((plan.entries q).map Prod.snd) s with ⟨o, t⟩
        rw [found] at decided
        cases o with
        | undecided => exact absurd rfl decided
        | answer v => simp
        | refused met => simp

/-- **For finitely many requests with at most one answer the evaluation is the least model**, whatever is known from
earlier questions. -/
theorem run_iff [Fintype Request] (one : AtMostOne P fun _ => true) (rounds : Rounds round)
    {s : Store Request Value} (right : s.Right P []) (q : Request) (v : Value) :
    (run plan (fun _ => true) round (Fintype.card Request + 1) [] s q).1 = .answer v ↔ P.leastModel q v := by
  have said := (run_right (plan := plan) one rounds (Fintype.card Request + 1) [] s q right).1
  have decided := run_decides (plan := plan) (round := round) (Fintype.card Request + 1) [] s q (by simp)
  refine ⟨said.answer, fun answer => ?_⟩
  cases outcome : (run plan (fun _ => true) round (Fintype.card Request + 1) [] s q).1 with
  | undecided => exact absurd outcome decided
  | answer w => rw [one q rfl w v (said.answer outcome) answer]
  | refused met =>
    obtain ⟨none, refused⟩ := said.refused outcome
    obtain rfl : met = ∅ := Finset.eq_empty_of_forall_notMem fun p member => by simpa using none p member
    exact absurd answer (refused_empty_iff.1 (by simpa using refused) v)

end Decides

/-! ### One number for the open requests that were met -/

/-- The open requests from the last one down to the lowest one in `met`. So one number says which they are, the depth of
that one. -/
def fromLowest (O : List Request) (met : Finset Request) : Finset Request :=
  (O.reverse.dropWhile fun p => p ∉ met).toFinset

private theorem mem_dropWhile {met : Finset Request} {p : Request} (member : p ∈ met) :
    ∀ {l : List Request}, p ∈ l → p ∈ l.dropWhile fun r => r ∉ met := by
  intro l
  induction l with
  | nil => simp
  | cons r rest ih =>
    intro inside
    by_cases here : r ∈ met
    · simpa [List.dropWhile, here] using inside
    · have other : p ≠ r := fun same => here (same ▸ member)
      simpa [List.dropWhile, here] using ih ((List.mem_cons.1 inside).resolve_left other)

theorem fromLowest_rounds : Rounds (fromLowest (Request := Request)) := by
  refine fun O met inside => ⟨fun p member => ?_, fun p member => ?_⟩
  · exact List.mem_toFinset.2 (mem_dropWhile member (List.mem_reverse.2 (inside p member)))
  · exact List.mem_reverse.1 ((List.dropWhile_sublist _).subset (List.mem_toFinset.1 member))

omit [DecidableEq Request] in
/-- The other choice: exactly the requests that were met. -/
theorem exact_rounds : Rounds fun (_ : List Request) met => met := fun _ _ inside => ⟨Finset.Subset.refl _, inside⟩

end Evaluation

/-! ## Examples -/

namespace Examples

/-- The program with these bodies. It has no tests. -/
def listed {Request Value : Type} (bodies : Request → List (Body Request Value Empty)) :
    Program Request Value Empty Unit where
  entry q _ b := b ∈ bodies q
  holds := fun t => t.elim

def listedPlan {Request Value : Type} (bodies : Request → List (Body Request Value Empty)) :
    SharedCalls.Effective (listed bodies) where
  entries q := (bodies q).map fun b => ((), b)
  entry_iff := by simp [listed]
  test := fun t => t.elim
  test_iff := fun {t} => t.elim

/-- The evaluation of a program without outputs. -/
def asked {n : Nat} (bodies : Fin n → List (Body (Fin n) Unit Empty)) (O : List (Fin n)) (s : Store (Fin n) Unit)
    (q : Fin n) : Outcome (Fin n) Unit × Store (Fin n) Unit :=
  run (listedPlan bodies) (fun _ => true) fromLowest (n + 1) O s q

/-- Nothing is known. -/
def start {n : Nat} : Store (Fin n) Unit := ⟨fun _ => none, []⟩

theorem asked_right {n : Nat} (bodies : Fin n → List (Body (Fin n) Unit Empty)) (O : List (Fin n)) (q : Fin n) :
    (asked bodies O start q).1.Right (listed bodies) O q :=
  (run_right (fun _ _ _ _ _ _ => rfl) fromLowest_rounds _ O start q (Store.Right.nothing O)).1

/-- `0` follows from `1`, and also by itself; `1` follows from `0`. -/
def circle : Fin 2 → List (Body (Fin 2) Unit Empty)
  | 0 => [.invoke 1 fun _ => .yield (), .yield ()]
  | 1 => [.invoke 0 fun _ => .yield ()]

/-- `0` has an answer, although it comes back to itself below `1`. -/
example : (asked circle [] start 0).1 = .answer () := by decide

/-- On the way `1` was refused, because `0` was open. This refusal is not kept, and so `1` has an answer afterwards. -/
example : (asked circle [0] start 1).1 = .refused {0} ∧ (asked circle [] start 0).2.kept 1 = none ∧
    (asked circle [] (asked circle [] start 0).2 1).1 = .answer () := by decide

/-- **A refusal below an open request must not be kept**: `1` has an answer. -/
theorem refusal_not_kept : Refused (listed circle) {0} 1 ∧ ¬ Refused (listed circle) ∅ 1 := by
  refine ⟨by simpa using ((asked_right circle [0] 1).refused (met := {0}) (by decide)).2, fun refused => ?_⟩
  exact refused_empty_iff.1 refused () ((asked_right circle [] 1).answer (by decide))

/-- A circle without another way: both are refused, and both refusals are kept. -/
def closedCircle : Fin 2 → List (Body (Fin 2) Unit Empty) := fun q => [.invoke (1 - q) fun _ => .yield ()]

example : (asked closedCircle [] start 0).1 = .refused ∅ ∧ (asked closedCircle [] start 0).2.kept 0 = some none ∧
    (asked closedCircle [] start 0).2.kept 1 = some none := by decide

/-- `0` asks `1` and has no answer; `1` asks `2`, and has an answer of its own; `2` asks both. -/
def nested : Fin 3 → List (Body (Fin 3) Unit Empty)
  | 0 => [.invoke 1 fun _ => .refuse]
  | 1 => [.invoke 2 fun _ => .refuse, .yield ()]
  | 2 => [.invoke 0 fun _ => .yield (), .invoke 1 fun _ => .yield ()]

/-- `0` is refused. On the way `2` was refused as well, below both, but this is forgotten when `1` has its answer. -/
example : (asked nested [] start 0).1 = .refused ∅ ∧ (asked nested [1, 0] start 2).1 = .refused {0, 1} ∧
    (asked nested [] start 0).2.kept 2 = none := by decide

/-- **Every open request that was met matters, not only the lowest one.** `2` was refused below `0`, and `0` is refused
in the end, but `2` has an answer, because `1` has one. -/
theorem every_open_request_matters : Refused (listed nested) {0, 1} 2 ∧ Refused (listed nested) ∅ 0 ∧
    ¬ Refused (listed nested) ∅ 2 := by
  refine ⟨?_, ?_, fun refused => ?_⟩
  · simpa using ((asked_right nested [1, 0] 2).refused (met := {0, 1}) (by decide)).2
  · simpa using ((asked_right nested [] 0).refused (met := ∅) (by decide)).2
  · exact refused_empty_iff.1 refused () ((asked_right nested [] 2).answer (by decide))

/-- One request: it has the answer 0, and with each answer below 2 the next one. -/
def counting : Unit → List (Body Unit (Fin 3) Empty) :=
  fun _ => [.yield 0, .invoke () fun n => if n = 0 then .yield 1 else if n = 1 then .yield 2 else .refuse]

/-- **The loop check loses answers**: 1 is an answer, but not when the request is open below itself. -/
theorem answers_lost : (listed counting).leastModel () 1 ∧
    ¬ ∃ r b, (listed counting).entry () r b ∧ ((listed counting).scopedBody b).holdsIn (listed counting).holds
      ((listed counting).without {()}).leastModel 1 := by
  have zero : (listed counting).leastModel () 0 := by
    refine Program.leastModel_iff.2 ⟨(), .yield 0, by simp [listed, counting], ?_⟩
    simp [Program.scopedBody, listed, withoutFresh, Body.holdsIn]
  constructor
  · refine Program.leastModel_iff.2 ⟨(), _, List.mem_cons_of_mem _ (List.mem_singleton_self _), ?_⟩
    exact ⟨0, zero, by simp [withoutFresh, Body.holdsIn]⟩
  · rintro ⟨r, b, entry, holds⟩
    have cases : b = .yield 0 ∨
        b = .invoke () fun n => if n = 0 then .yield 1 else if n = 1 then .yield 2 else .refuse := by
      simpa [listed, counting] using entry
    rcases cases with rfl | rfl
    · simp [Program.scopedBody, listed, withoutFresh, Body.holdsIn] at holds
    · obtain ⟨n, answer, _⟩ := holds
      exact Refused.of_mem (P := listed counting) (O := {()}) rfl n answer

end Examples

end Mettapedia.GSLT.Compilation.Hosting.Premises.CallReturn
