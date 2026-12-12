module

public import Mettapedia.GSLT.Control.Shapes
public import Mettapedia.Logic.Supervaluation

/-!
# Dispatch groups: first match lowered to positive rules by complement

A dispatch group is a list of arms over one input sort. An arm has a label, a linear shape, premises and a result. A
premise asks a question built from the bindings so far and gives the shape its answer must fit, at the answer's sort;
the holes of that shape extend the bindings. A premise is a step premise `question ~> answer` with the answer matched
against a pattern. Repeated variables, pinned values, literals over opaque sorts and guards are premises whose answers
are decisions, so there is no negation.

* `firstMatch` is the specification. An arm fires iff its shape fits, every answer fits, and no earlier arm fires. An
  arm passes the input on where its shape or an answer does not fit. An arm whose question has no answer yet leaves the
  input pending, and the outcome carries the label of the arm.
* `Lowered`: the positive rules of a group. An arm fires where its shape and its answers fit. It passes the input on
  where an answer fits a member of its answer shape's complement, and where the input fits a member of its shape's
  complement. A group answers one question constructor, its head, so the complement of an arm's shape keeps that head
  (`headComplement`). A question's arguments and its answers are values, so both complements are taken in the value
  view of the signature (`SortedSignature.values`), the constructors an evaluation declaration declares values.
* `lowered_iff` is the one generic theorem: on conforming inputs, with sound arms, the lowered rules answer exactly the
  decided outcomes of first match. `loweredRuleCount_le` bounds the rule count by the source.
* Exclusive groups (pairwise apart shapes) need no order (`firstMatch_perm`). They lower without input complements
  (`exclusiveLowered_iff`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control

open Mettapedia.Logic.Supervaluation (kleeneAnd kleeneAnd_eq_some_false)

variable {V : TermView} [DecidableEq V.Con]

/-- **A premise**: a question asked from the bindings it reads, and the shape its answer must fit, at the answer's
sort. The holes of the shape extend the bindings. The positions it reads are data, so which premises it depends on is
part of its form: it reads only the shape's bindings and those of premises listed before it. -/
structure Premise (sig : SortedSignature V) (Question : Type) where
  reads : List Nat
  askOn : List (Option V.Term) → Question
  sort : sig.Sorts
  shape : Shape V.Con

/-- The question of a premise, from all the bindings. -/
def Premise.ask {sig : SortedSignature V} {Question : Type} (p : Premise sig Question) (σ : List V.Term) : Question :=
  p.askOn (p.reads.map (σ[·]?))

/-- **An arm of a dispatch group**: its label, its shape, its premises, and its result from all its bindings. -/
structure Arm (sig : SortedSignature V) (Label Question Result : Type) where
  label : Label
  shape : Shape V.Con
  premises : List (Premise sig Question)
  result : List V.Term → Result

/-- The outcome of dispatch: an arm fired, with its result; an arm's question has no answer yet; or no arm fired. The
label is part of the outcome, so two arms with the same result are told apart. -/
inductive Resolution (Label Result : Type) where
  | dispatched (label : Label) (result : Result)
  | pending (label : Label)
  | exhausted

/-- An outcome that is not pending. -/
def Resolution.decided {Label Result : Type} : Resolution Label Result → Bool
  | .pending _ => false
  | _ => true

/-- The outcome of an arm's premises: all answers fit, with the bindings; an answer does not fit; or a question has no
answer yet. -/
inductive Run (V : TermView) where
  | fires (bindings : List V.Term)
  | fails
  | waits

/-- An outcome of premises that is not waiting. -/
def Run.decided : Run V → Bool
  | .waits => false
  | _ => true

variable {sig : SortedSignature V} (d : Declaration V) {Label Question Result : Type}
  (answer : Question → Option V.Term)

/-- A position whose binding is not known yet: one that a premise without an answer would bind. -/
def unknownAt (known : List (Option V.Term)) (i : Nat) : Bool :=
  match known[i]? with
  | some none => true
  | _ => false

/-- The question of a premise from the bindings known so far; none while a position it reads is not known. -/
def Premise.question? (p : Premise sig Question) (known : List (Option V.Term)) : Option Question :=
  if p.reads.any (unknownAt known) then none else some (p.askOn (p.reads.map fun i => known[i]?.join))

/-- A premise asked of the bindings known so far: its verdict, and the bindings it adds (unknown unless it fits). -/
def stepPremise (p : Premise sig Question) (known : List (Option V.Term)) : Option Bool × List (Option V.Term) :=
  match p.question? known with
  | none => (none, List.replicate p.shape.holeCount none)
  | some q =>
      match answer q with
      | none => (none, List.replicate p.shape.holeCount none)
      | some a =>
          match p.shape.binds a with
          | some σ' => (some true, σ'.map some)
          | none => (some false, List.replicate p.shape.holeCount none)

/-- The premises in the order they are listed, each asked as soon as the bindings it reads are known, their verdicts
combined in no order. -/
def runKnown : List (Premise sig Question) → List (Option V.Term) → Option Bool × List (Option V.Term)
  | [], known => (some true, known)
  | p :: ps, known =>
      let step := stepPremise answer p known
      let rest := runKnown ps (known ++ step.2)
      (kleeneAnd step.1 rest.1, rest.2)

/-- **The premises' outcome**: all fit, with the bindings; one whose question is determined does not fit; or a
question without an answer leaves the outcome open. -/
def run (ps : List (Premise sig Question)) (σ : List V.Term) : Run V :=
  match runKnown answer ps (σ.map some) with
  | (some true, final) => .fires (final.filterMap id)
  | (some false, _) => .fails
  | (none, _) => .waits

/-- **A closed premise**: its answer shape has no holes, so its answer only decides. -/
def Premise.Closed (p : Premise sig Question) : Prop := p.shape.holeCount = 0

/-- A premise asked of the bindings from position `n` on. -/
def Premise.shift (n : Nat) (p : Premise sig Question) : Premise sig Question :=
  ⟨p.reads.map (· + n), p.askOn, p.sort, p.shape⟩

omit [DecidableEq V.Con] in
theorem Premise.ask_shift (n : Nat) (p : Premise sig Question) (σ : List V.Term) :
    (p.shift n).ask σ = p.ask (σ.drop n) := by
  simp only [Premise.ask, Premise.shift, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp [List.getElem?_drop, Nat.add_comm]

omit [DecidableEq V.Con] in
theorem Premise.ask_take {k : Nat} {p : Premise sig Question} (below : ∀ i ∈ p.reads, i < k) (σ : List V.Term) :
    p.ask (σ.take k) = p.ask σ := by
  simp only [Premise.ask]
  congr 1
  apply List.map_congr_left
  intro i member
  simp [below i member]

omit [DecidableEq V.Con] in
/-- Known bindings ask what all the bindings ask. -/
theorem Premise.question?_map_some (p : Premise sig Question) (σ : List V.Term) :
    p.question? (σ.map some) = some (p.ask σ) := by
  have unblocked : p.reads.any (unknownAt (σ.map some)) = false := by
    simp only [List.any_eq_false, unknownAt, List.getElem?_map]
    intro i _
    cases σ[i]? <;> simp
  simp only [Premise.question?, unblocked, Bool.false_eq_true, ↓reduceIte, Premise.ask, Option.some.injEq]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [List.getElem?_map]
  cases σ[i]? <;> rfl

/-- The verdict of premises on all the bindings. -/
def verdict (ps : List (Premise sig Question)) (σ : List V.Term) : Option Bool := (runKnown answer ps (σ.map some)).1

/-- The outcome of a verdict, with the bindings. -/
def Run.ofVerdict (σ : List V.Term) : Option Bool → Run V
  | some true => .fires σ
  | some false => .fails
  | none => .waits

@[simp] theorem kleeneAnd_true_left (v : Option Bool) : kleeneAnd (some true) v = v := by
  rcases v with _ | (_ | _) <;> rfl

@[simp] theorem kleeneAnd_true_right (v : Option Bool) : kleeneAnd v (some true) = v := by
  rcases v with _ | (_ | _) <;> rfl

@[simp] theorem kleeneAnd_false_left (v : Option Bool) : kleeneAnd (some false) v = some false := by
  rcases v with _ | (_ | _) <;> rfl

@[simp] theorem kleeneAnd_false_right (v : Option Bool) : kleeneAnd v (some false) = some false := by
  rcases v with _ | (_ | _) <;> rfl

theorem kleeneAnd_assoc (u v w : Option Bool) : kleeneAnd (kleeneAnd u v) w = kleeneAnd u (kleeneAnd v w) := by
  rcases u with _ | (_ | _) <;> rcases v with _ | (_ | _) <;> rcases w with _ | (_ | _) <;> rfl

/-- **Closed premises decide**: they add no bindings, so their outcome is their verdict. -/
theorem runKnown_closed : ∀ {ps : List (Premise sig Question)}, (∀ p ∈ ps, p.Closed) → ∀ known : List (Option V.Term),
    (runKnown answer ps known).2 = known
  | [], _, _ => rfl
  | p :: ps, closed, known => by
      have rest := runKnown_closed (ps := ps) (fun q member => closed q (List.mem_cons_of_mem _ member))
      have added : (stepPremise answer p known).2 = [] := by
        have holes : p.shape.holeCount = 0 := closed p (List.mem_cons_self ..)
        unfold stepPremise
        split
        · simp [holes]
        · split
          · simp [holes]
          · split
            · rename_i σ' bound
              have := (Shape.binds_length p.shape bound).trans holes
              simp [List.eq_nil_of_length_eq_zero this]
            · simp [holes]
      simp only [runKnown, added, List.append_nil]
      exact rest known

theorem run_closed {ps : List (Premise sig Question)} (closed : ∀ p ∈ ps, p.Closed) (σ : List V.Term) :
    run answer ps σ = Run.ofVerdict σ (verdict answer ps σ) := by
  unfold run verdict
  have final := runKnown_closed answer closed (σ.map some)
  rcases h : runKnown answer ps (σ.map some) with ⟨v, k⟩
  rw [h] at final
  simp only at final
  subst final
  rcases v with _ | (_ | _) <;> simp [Run.ofVerdict, List.filterMap_map]

/-- **First match**, the specification. -/
def firstMatch : List (Arm sig Label Question Result) → V.Term → Resolution Label Result
  | [], _ => .exhausted
  | arm :: rest, t =>
      match arm.shape.binds t with
      | none => firstMatch rest t
      | some σ =>
          match run answer arm.premises σ with
          | .fires σ' => .dispatched arm.label (arm.result σ')
          | .fails => firstMatch rest t
          | .waits => .pending arm.label

/-! ### Computing first match step by step -/

theorem run_nil (σ : List V.Term) : run answer ([] : List (Premise sig Question)) σ = .fires σ := by
  simp [run, runKnown, List.filterMap_map]

theorem run_fit {p : Premise sig Question} {ps : List (Premise sig Question)} {σ : List V.Term} {a : V.Term}
    {σ' : List V.Term} (answered : answer (p.ask σ) = some a) (bound : p.shape.binds a = some σ') :
    run answer (p :: ps) σ = run answer ps (σ ++ σ') := by
  have step : stepPremise answer p (σ.map some) = (some true, σ'.map some) := by
    simp [stepPremise, Premise.question?_map_some, answered, bound]
  simp only [run, runKnown, step, kleeneAnd_true_left, ← List.map_append]

theorem run_misfit {p : Premise sig Question} {ps : List (Premise sig Question)} {σ : List V.Term} {a : V.Term}
    (answered : answer (p.ask σ) = some a) (unbound : p.shape.binds a = none) :
    run answer (p :: ps) σ = .fails := by
  have step : (stepPremise answer p (σ.map some)).1 = some false := by
    simp [stepPremise, Premise.question?_map_some, answered, unbound]
  simp only [run, runKnown, step, kleeneAnd_false_left]

theorem run_waits {p : Premise sig Question} {ps : List (Premise sig Question)} {σ : List V.Term}
    (unanswered : answer (p.ask σ) = none)
    (restOpen : (runKnown answer ps (σ.map some ++ List.replicate p.shape.holeCount none)).1 ≠ some false) :
    run answer (p :: ps) σ = .waits := by
  have step : stepPremise answer p (σ.map some) = (none, List.replicate p.shape.holeCount none) := by
    simp [stepPremise, Premise.question?_map_some, unanswered]
  simp only [run, runKnown, step]
  rcases h : (runKnown answer ps (σ.map some ++ List.replicate p.shape.holeCount none)).1 with _ | (_ | _)
  · simp [kleeneAnd]
  · exact absurd h restOpen
  · simp [kleeneAnd]

theorem firstMatch_skip {arm : Arm sig Label Question Result} {rest : List (Arm sig Label Question Result)}
    {t : V.Term} (unbound : arm.shape.binds t = none) : firstMatch answer (arm :: rest) t = firstMatch
        answer rest t := by
  simp [firstMatch, unbound]

theorem firstMatch_fire {arm : Arm sig Label Question Result} {rest : List (Arm sig Label Question Result)}
    {t : V.Term} {σ σ' : List V.Term} (bound : arm.shape.binds t = some σ)
    (ran : run answer arm.premises σ = .fires σ') :
    firstMatch answer (arm :: rest) t = .dispatched arm.label (arm.result σ') := by
  simp [firstMatch, bound, ran]

theorem firstMatch_pass {arm : Arm sig Label Question Result} {rest : List (Arm sig Label Question Result)}
    {t : V.Term} {σ : List V.Term} (bound : arm.shape.binds t = some σ) (ran : run answer arm.premises σ = .fails) :
    firstMatch answer (arm :: rest) t = firstMatch answer rest t := by
  simp [firstMatch, bound, ran]

theorem firstMatch_wait {arm : Arm sig Label Question Result} {rest : List (Arm sig Label Question Result)}
    {t : V.Term} {σ : List V.Term} (bound : arm.shape.binds t = some σ) (ran : run answer arm.premises σ = .waits) :
    firstMatch answer (arm :: rest) t = .pending arm.label := by
  simp [firstMatch, bound, ran]

/-- The graph of an answer function, the relation its rules answer. -/
def graph (answer : Question → Option V.Term) (q : Question) (a : V.Term) : Prop := answer q = some a

theorem binds_none {p : Shape V.Con} {t : V.Term} : p.binds t = none ↔ p.fits t = false := by
  rw [← Shape.binds_isSome]
  cases p.binds t <;> simp

theorem binds_some_of_fits {p : Shape V.Con} {t : V.Term} (fitted : p.fits t = true) :
    ∃ bindings, p.binds t = some bindings := by
  rw [← Shape.binds_isSome] at fitted
  exact Option.isSome_iff_exists.mp fitted

theorem fits_of_binds {p : Shape V.Con} {t : V.Term} {bindings : List V.Term} (bound : p.binds t = some bindings) :
    p.fits t = true := by
  rw [← Shape.binds_isSome, bound]
  rfl

/-! ### Knowledge, and why the premises' verdicts combine in no order

The lowered rules of an arm are positive rules matched independently: the rule rejecting at a premise fires on that
premise's answer, whatever the other premises answer, as soon as the bindings it reads are known. So the lowered rules
evaluate the premises in parallel, and the strong Kleene conjunction, where a question without an answer is the third
value and a no beats it, is what they compute. Waiting at the first unanswered premise is the other, sequential, point;
it decides less (`runStaged_informs`), and on questions that are always answered the two coincide. -/

/-- `k'` knows less than `k`: the same positions, and every binding `k'` knows is known in `k`. -/
def Informs (k' k : List (Option V.Term)) : Prop :=
  k'.length = k.length ∧ ∀ (i : Nat) (x : V.Term), k'[i]? = some (some x) → k[i]? = some (some x)

omit [DecidableEq V.Con] in
theorem Informs.refl (k : List (Option V.Term)) : Informs k k := ⟨rfl, fun _ _ h => h⟩

omit [DecidableEq V.Con] in
theorem Informs.append {k' k l' l : List (Option V.Term)} (first : Informs k' k) (second : Informs l' l) :
    Informs (k' ++ l') (k ++ l) := by
  refine ⟨by simp [first.1, second.1], fun i x known => ?_⟩
  rw [List.getElem?_append] at known ⊢
  by_cases below : i < k'.length
  · have below' : i < k.length := first.1 ▸ below
    simp only [below, below', ↓reduceIte] at known ⊢
    exact first.2 i x known
  · have below' : ¬ i < k.length := first.1 ▸ below
    simp only [below, below', ↓reduceIte] at known ⊢
    rw [← first.1]
    exact second.2 _ x known

omit [DecidableEq V.Con] in
theorem Informs.unknown (l : List (Option V.Term)) : Informs (List.replicate l.length none) l :=
  ⟨by simp, fun i x known => by simp [List.getElem?_replicate] at known⟩

/-- Knowledge in the Kleene order: no verdict, or the same one. -/
def Below (v' v : Option Bool) : Prop := v' = none ∨ v' = v

theorem kleeneAnd_below {a' a b' b : Option Bool} (first : Below a' a) (second : Below b' b) :
    Below (kleeneAnd a' b') (kleeneAnd a b) := by
  unfold Below at first second ⊢
  rcases a' with _ | (_ | _) <;> rcases a with _ | (_ | _) <;> rcases b' with _ | (_ | _) <;>
    rcases b with _ | (_ | _) <;> simp_all [kleeneAnd]

theorem kleeneAnd_false_of_left {a b : Option Bool} (both : kleeneAnd a b = some false) (first : a ≠ some false) :
    b = some false :=
  (kleeneAnd_eq_some_false.mp both).resolve_left first

omit [DecidableEq V.Con] in
theorem Premise.question?_informs {p : Premise sig Question} {k' k : List (Option V.Term)} (informs : Informs k' k)
    {q : Question} (asked : p.question? k' = some q) : p.question? k = some q := by
  have unblocked : p.reads.any (unknownAt k') = false := by
    unfold Premise.question? at asked
    split at asked
    · cases asked
    · rename_i blocked
      exact Bool.eq_false_iff.mpr blocked
  have same : ∀ i ∈ p.reads, k[i]? = k'[i]? := by
    intro i member
    have open_ : unknownAt k' i = false := by
      simp only [List.any_eq_false] at unblocked
      simpa using unblocked i member
    cases known : k'[i]? with
    | none =>
        rw [List.getElem?_eq_none_iff] at known ⊢
        exact informs.1 ▸ known
    | some o =>
        cases o with
        | none => simp [unknownAt, known] at open_
        | some x => exact informs.2 i x known
  have anyEq : ∀ l : List Nat, (∀ i ∈ l, k[i]? = k'[i]?) → l.any (unknownAt k) = l.any (unknownAt k') := by
    intro l agree
    induction l with
    | nil => rfl
    | cons i l ih =>
        simp only [List.any_cons]
        rw [ih fun j member => agree j (List.mem_cons_of_mem _ member)]
        unfold unknownAt
        rw [agree i (List.mem_cons_self ..)]
  have mapEq : p.reads.map (fun i => k[i]?.join) = p.reads.map (fun i => k'[i]?.join) :=
    List.map_congr_left fun i member => by rw [same i member]
  unfold Premise.question? at asked ⊢
  rw [anyEq p.reads same, mapEq]
  exact asked

omit [DecidableEq V.Con] in
theorem Premise.question?_askOn {p : Premise sig Question} {k : List (Option V.Term)} {q : Question}
    (asked : p.question? k = some q) : ∃ xs, q = p.askOn xs := by
  unfold Premise.question? at asked
  split at asked
  · cases asked
  · exact ⟨_, (Option.some.inj asked).symm⟩

theorem stepPremise_length (p : Premise sig Question) (k : List (Option V.Term)) :
    (stepPremise answer p k).2.length = p.shape.holeCount := by
  unfold stepPremise
  split
  · simp
  · split
    · simp
    · split
      · rename_i σ' bound
        simp [Shape.binds_length p.shape bound]
      · simp

theorem stepPremise_informs (p : Premise sig Question) {k' k : List (Option V.Term)} (informs : Informs k' k) :
    Below (stepPremise answer p k').1 (stepPremise answer p k).1 ∧
      Informs (k' ++ (stepPremise answer p k').2) (k ++ (stepPremise answer p k).2) := by
  cases asked : p.question? k' with
  | none =>
      have step : stepPremise answer p k' = (none, List.replicate p.shape.holeCount none) := by
        simp [stepPremise, asked]
      rw [step]
      refine ⟨.inl rfl, informs.append ?_⟩
      have := Informs.unknown (stepPremise answer p k).2
      rwa [stepPremise_length] at this
  | some q =>
      have asked' := p.question?_informs informs asked
      have same : stepPremise answer p k' = stepPremise answer p k := by
        simp only [stepPremise, asked, asked']
      rw [same]
      exact ⟨.inr rfl, informs.append (.refl _)⟩

/-- **More knowledge decides no less**: the verdict is monotone in the known bindings. -/
theorem runKnown_informs : ∀ (ps : List (Premise sig Question)) {k' k : List (Option V.Term)}, Informs k' k →
    Below (runKnown answer ps k').1 (runKnown answer ps k).1
  | [], _, _, _ => .inr rfl
  | p :: ps, k', k, informs => by
      obtain ⟨first, rest⟩ := stepPremise_informs answer p informs
      exact kleeneAnd_below first (runKnown_informs ps rest)

/-- The verdict of a premise on all the bindings. -/
def Premise.verdictOn (σ : List V.Term) (p : Premise sig Question) : Option Bool :=
  (answer (p.ask σ)).map p.shape.fits

theorem stepPremise_known (p : Premise sig Question) (σ : List V.Term) :
    (stepPremise answer p (σ.map some)).1 = p.verdictOn answer σ := by
  simp only [stepPremise, Premise.question?_map_some, Premise.verdictOn]
  cases answer (p.ask σ) with
  | none => rfl
  | some a =>
      cases bound : p.shape.binds a with
      | some σ' => simp [fits_of_binds bound, bound]
      | none => simp [binds_none.mp bound, bound]

theorem stepPremise_fit {p : Premise sig Question} {σ σ' : List V.Term} {a : V.Term}
    (answered : answer (p.ask σ) = some a) (bound : p.shape.binds a = some σ') :
    stepPremise answer p (σ.map some) = (some true, σ'.map some) := by
  simp [stepPremise, Premise.question?_map_some, answered, bound]

theorem stepPremise_misfit {p : Premise sig Question} {σ : List V.Term} {a : V.Term}
    (answered : answer (p.ask σ) = some a) (unbound : p.shape.binds a = none) :
    stepPremise answer p (σ.map some) = (some false, List.replicate p.shape.holeCount none) := by
  simp [stepPremise, Premise.question?_map_some, answered, unbound]

theorem stepPremise_closed {p : Premise sig Question} (closed : p.Closed) (k : List (Option V.Term)) :
    (stepPremise answer p k).2 = [] :=
  List.eq_nil_of_length_eq_zero ((stepPremise_length answer p k).trans closed)

theorem verdict_cons_closed {p : Premise sig Question} (closed : p.Closed) (ps : List (Premise sig Question))
    (σ : List V.Term) : verdict answer (p :: ps) σ = kleeneAnd (p.verdictOn answer σ) (verdict answer ps σ) := by
  simp only [verdict, runKnown, stepPremise_closed answer closed, List.append_nil, stepPremise_known]

/-- **Closed premises combine their verdicts in no order.** -/
theorem verdict_append_closed {qs : List (Premise sig Question)} (closed : ∀ q ∈ qs, q.Closed)
    (rs : List (Premise sig Question)) (σ : List V.Term) :
    verdict answer (qs ++ rs) σ = kleeneAnd (verdict answer qs σ) (verdict answer rs σ) := by
  induction qs with
  | nil => simp [verdict, runKnown, kleeneAnd_true_left]
  | cons q qs ih =>
      have closedRest := fun r member => closed r (List.mem_cons_of_mem _ member)
      rw [List.cons_append, verdict_cons_closed answer (closed q (List.mem_cons_self ..)),
        verdict_cons_closed answer (closed q (List.mem_cons_self ..)), ih closedRest, kleeneAnd_assoc]

theorem verdict_shift (n : Nat) (qs : List (Premise sig Question)) (closed : ∀ q ∈ qs, q.Closed) (σ : List V.Term) :
    verdict answer (qs.map (Premise.shift n)) σ = verdict answer qs (σ.drop n) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
      have closedRest := fun r member => closed r (List.mem_cons_of_mem _ member)
      have closedHead : (q.shift n).Closed := closed q (List.mem_cons_self ..)
      rw [List.map_cons, verdict_cons_closed answer closedHead, verdict_cons_closed answer
        (closed q (List.mem_cons_self ..)), ih closedRest]
      simp only [Premise.verdictOn]
      rw [Premise.ask_shift]
      rfl

theorem verdict_take {k : Nat} (qs : List (Premise sig Question)) (closed : ∀ q ∈ qs, q.Closed)
    (below : ∀ q ∈ qs, ∀ i ∈ q.reads, i < k) (σ : List V.Term) :
    verdict answer qs (σ.take k) = verdict answer qs σ := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
      have closedRest := fun r member => closed r (List.mem_cons_of_mem _ member)
      rw [verdict_cons_closed answer (closed q (List.mem_cons_self ..)), verdict_cons_closed answer
        (closed q (List.mem_cons_self ..)), ih closedRest fun r member => below r (List.mem_cons_of_mem _ member)]
      simp only [Premise.verdictOn, Premise.ask_take (below q (List.mem_cons_self ..))]

/-! ### The premises as positive rules -/

variable (answers : Question → V.Term → Prop)

/-- **All premises fit**, as positive rules: each answer fits its shape, and its bindings extend the bindings. -/
inductive Fits : List (Premise sig Question) → List V.Term → List V.Term → Prop
  | done {σ : List V.Term} : Fits [] σ σ
  | fit {p : Premise sig Question} {ps : List (Premise sig Question)} {σ σ' σ'' : List V.Term} {a : V.Term} :
      answers (p.ask σ) a → p.shape.binds a = some σ' → Fits ps (σ ++ σ') σ'' → Fits (p :: ps) σ σ''

/-- **A premise rejects**, as positive rules: the premises it reads from fit, its question is then determined, and its
answer fits a member of the complement of its shape. A premise it does not read from is skipped: its bindings stay
unknown, and its answer does not matter. -/
inductive Rejects : List (Premise sig Question) → List (Option V.Term) → Prop
  | here {p : Premise sig Question} {ps : List (Premise sig Question)} {known : List (Option V.Term)} {q : Question}
      {a : V.Term} {r : Shape V.Con} : p.question? known = some q → answers q a →
      r ∈ complement (sig.values d) p.sort p.shape → r.fits a = true → Rejects (p :: ps) known
  | fit {p : Premise sig Question} {ps : List (Premise sig Question)} {known : List (Option V.Term)} {q : Question}
      {a : V.Term} {σ' : List V.Term} : p.question? known = some q → answers q a → p.shape.binds a = some σ' →
      Rejects ps (known ++ σ'.map some) → Rejects (p :: ps) known
  | skip {p : Premise sig Question} {ps : List (Premise sig Question)} {known : List (Option V.Term)} :
      Rejects ps (known ++ List.replicate p.shape.holeCount none) → Rejects (p :: ps) known

/-- **The premises as positive rules**: all fit, with the bindings; or one rejects. -/
inductive Runs (ps : List (Premise sig Question)) (σ : List V.Term) : Run V → Prop
  | fires {σ' : List V.Term} : Fits answers ps σ σ' → Runs ps σ (.fires σ')
  | fails : Rejects d answers ps (σ.map some) → Runs ps σ .fails

/-- **A sound premise**: an answer shape well-sorted in the value view, and answers that are values of its sort, for
whatever its question reads. -/
def Premise.Sound (p : Premise sig Question) : Prop :=
  WellSorted (sig.values d) p.sort p.shape ∧ ∀ xs a, answer (p.askOn xs) = some a → Conforms (sig.values d) p.sort a

/-- **A sound arm** of a group with head `c`: a shape headed by `c`, and sound premises. -/
def Arm.Sound (c : V.Con) (arm : Arm sig Label Question Result) : Prop :=
  Headed (sig.values d) c arm.shape ∧ ∀ p ∈ arm.premises, p.Sound d answer

theorem run_fails_iff (ps : List (Premise sig Question)) (σ : List V.Term) :
    run answer ps σ = .fails ↔ (runKnown answer ps (σ.map some)).1 = some false := by
  unfold run
  rcases runKnown answer ps (σ.map some) with ⟨_ | (_ | _), k⟩ <;> simp

theorem rejects_false : ∀ {ps : List (Premise sig Question)} {known : List (Option V.Term)},
    Rejects d (graph answer) ps known → (runKnown answer ps known).1 = some false
  | _, _, .here (p := p) (known := known) asked answered member fitted => by
      have unbound := binds_none.mpr (complement_apart _ p.shape member fitted)
      have answered : answer _ = some _ := answered
      have step : (stepPremise answer p known).1 = some false := by simp [stepPremise, asked, answered, unbound]
      simp only [runKnown, step, kleeneAnd_false_left]
  | _, _, .fit (p := p) (known := known) (σ' := σ') asked answered bound rest => by
      have answered : answer _ = some _ := answered
      have step : stepPremise answer p known = (some true, σ'.map some) := by
        simp [stepPremise, asked, answered, bound]
      simp only [runKnown, step, kleeneAnd_true_left]
      exact rejects_false rest
  | _, _, .skip (p := p) (ps := ps) (known := known) rest => by
      have informs : Informs (known ++ List.replicate p.shape.holeCount none)
          (known ++ (stepPremise answer p known).2) :=
        (Informs.refl known).append (by have := Informs.unknown (stepPremise answer p known).2
                                        rwa [stepPremise_length] at this)
      have later : (runKnown answer ps (known ++ (stepPremise answer p known).2)).1 = some false := by
        rcases runKnown_informs answer ps informs with unknown | same
        · rw [rejects_false rest] at unknown; cases unknown
        · rw [← same]; exact rejects_false rest
      simp only [runKnown]
      rw [later]
      rcases (stepPremise answer p known).1 with _ | (_ | _) <;> rfl

theorem false_rejects : ∀ {ps : List (Premise sig Question)}, (∀ p ∈ ps, p.Sound d answer) →
    ∀ {known : List (Option V.Term)}, (runKnown answer ps known).1 = some false → Rejects d (graph answer) ps known
  | [], _, _, decided => by cases decided
  | p :: ps, sound, known, decided => by
      have soundRest : ∀ q ∈ ps, q.Sound d answer := fun q member => sound q (List.mem_cons_of_mem _ member)
      have soundHead := sound p (List.mem_cons_self ..)
      simp only [runKnown] at decided
      have restFalse (first : (stepPremise answer p known).1 ≠ some false) :
          Rejects d (graph answer) ps (known ++ (stepPremise answer p known).2) :=
        false_rejects soundRest (kleeneAnd_false_of_left decided first)
      cases asked : p.question? known with
      | none =>
          have step : stepPremise answer p known = (none, List.replicate p.shape.holeCount none) := by
            simp [stepPremise, asked]
          rw [step] at restFalse
          exact .skip (restFalse (by simp))
      | some q =>
          cases answered : answer q with
          | none =>
              have step : stepPremise answer p known = (none, List.replicate p.shape.holeCount none) := by
                simp [stepPremise, asked, answered]
              rw [step] at restFalse
              exact .skip (restFalse (by simp))
          | some a =>
              cases bound : p.shape.binds a with
              | some σ' =>
                  have step : stepPremise answer p known = (some true, σ'.map some) := by
                    simp [stepPremise, asked, answered, bound]
                  rw [step] at restFalse
                  exact .fit asked answered bound (restFalse (by simp))
              | none =>
                  obtain ⟨xs, rfl⟩ := Premise.question?_askOn asked
                  obtain ⟨r, member, fitted⟩ := complement_cover p.shape soundHead.1 (soundHead.2 xs a answered)
                    (binds_none.mp bound)
                  exact .here asked answered member fitted

theorem run_fires_head {p : Premise sig Question} {ps : List (Premise sig Question)} {σ σ'' : List V.Term}
    (fired : run answer (p :: ps) σ = .fires σ'') :
    ∃ a σ', answer (p.ask σ) = some a ∧ p.shape.binds a = some σ' := by
  cases answered : answer (p.ask σ) with
  | none =>
      have step : stepPremise answer p (σ.map some) = (none, List.replicate p.shape.holeCount none) := by
        simp [stepPremise, Premise.question?_map_some, answered]
      unfold run at fired
      simp only [runKnown, step] at fired
      generalize (runKnown answer ps (σ.map some ++ List.replicate p.shape.holeCount none)) = r at fired
      rcases r with ⟨_ | (_ | _), _⟩ <;> simp [kleeneAnd] at fired
  | some a =>
      cases bound : p.shape.binds a with
      | some σ' => exact ⟨a, σ', rfl, bound⟩
      | none => rw [run_misfit answer answered bound] at fired; cases fired

theorem fits_iff : ∀ {ps : List (Premise sig Question)} {σ σ'' : List V.Term},
    Fits (graph answer) ps σ σ'' ↔ run answer ps σ = .fires σ''
  | [], σ, σ'' => by
      rw [run_nil]
      constructor
      · intro fits; cases fits; rfl
      · intro fired; cases fired; exact .done
  | p :: ps, σ, σ'' => by
      constructor
      · intro fits
        cases fits with
        | fit answered bound rest => rw [run_fit answer answered bound]; exact fits_iff.mp rest
      · intro fired
        obtain ⟨a, σ', answered, bound⟩ := run_fires_head answer fired
        rw [run_fit answer answered bound] at fired
        exact .fit answered bound (fits_iff.mpr fired)

/-- **The premises' rules are the premises' outcome**, where it is decided. -/
theorem runs_iff {ps : List (Premise sig Question)} (sound : ∀ p ∈ ps, p.Sound d answer) {σ : List V.Term}
    {outcome : Run V} : Runs d (graph answer) ps σ outcome ↔ run answer ps σ = outcome ∧ outcome.decided = true := by
  constructor
  · intro runs
    cases runs with
    | fires fits => exact ⟨(fits_iff answer).mp fits, rfl⟩
    | fails rejects => exact ⟨(run_fails_iff answer ps σ).mpr (rejects_false d answer rejects), rfl⟩
  · rintro ⟨ran, decided⟩
    cases outcome with
    | fires σ' => exact .fires ((fits_iff answer).mpr ran)
    | fails => exact .fails (false_rejects d answer sound ((run_fails_iff answer ps σ).mp ran))
    | waits => cases decided

/-! ### Staged evaluation, the sequential point -/

/-- **Premises in authored stages**: the premises of a stage combine in no order; a stage is asked only once every
earlier stage fits. -/
def runStaged : List (List (Premise sig Question)) → List (Option V.Term) → Option Bool × List (Option V.Term)
  | [], known => (some true, known)
  | stage :: stages, known =>
      match runKnown answer stage known with
      | (some true, known') => runStaged stages known'
      | other => other

/-- **Premises in order**: one premise per stage, so a question without an answer stops the premises after it. -/
def sequential (ps : List (Premise sig Question)) (σ : List V.Term) : Option Bool :=
  (runStaged answer (ps.map fun p => [p]) (σ.map some)).1

theorem runKnown_append (qs rs : List (Premise sig Question)) (known : List (Option V.Term)) :
    runKnown answer (qs ++ rs) known =
      ((kleeneAnd (runKnown answer qs known).1 (runKnown answer rs (runKnown answer qs known).2).1),
        (runKnown answer rs (runKnown answer qs known).2).2) := by
  induction qs generalizing known with
  | nil => simp [runKnown, kleeneAnd_true_left]
  | cons q qs ih => simp only [List.cons_append, runKnown, ih, kleeneAnd_assoc]

/-- **Every staging decides no more than the premises in parallel**: where stages decide, the parallel verdict is the
same, and it may decide where the stages wait. -/
theorem runStaged_informs : ∀ (stages : List (List (Premise sig Question))) (known : List (Option V.Term)),
    Below (runStaged answer stages known).1 (runKnown answer stages.flatten known).1
  | [], _ => .inr rfl
  | stage :: stages, known => by
      rw [List.flatten_cons, runKnown_append]
      simp only [runStaged]
      rcases h : runKnown answer stage known with ⟨_ | (_ | _), known'⟩
      · exact .inl rfl
      · exact .inr (by simp [kleeneAnd_false_left])
      · simp only [kleeneAnd_true_left]
        exact runStaged_informs stages known'

theorem sequential_informs (ps : List (Premise sig Question)) (σ : List V.Term) :
    Below (sequential answer ps σ) (verdict answer ps σ) := by
  have := runStaged_informs answer (ps.map fun p => [p]) (σ.map some)
  have flat : ∀ l : List (Premise sig Question), (l.map fun p => [p]).flatten = l := by
    intro l
    induction l with
    | nil => rfl
    | cons p l ih => simp only [List.map_cons, List.flatten_cons, ih, List.singleton_append]
  rwa [flat] at this

/-- **On answered questions the two points coincide**: when every question has an answer, premises in order decide
what the premises in parallel decide. -/
theorem sequential_total (total : ∀ q, (answer q).isSome) :
    ∀ (ps : List (Premise sig Question)) (σ : List V.Term), sequential answer ps σ = verdict answer ps σ
  | [], _ => rfl
  | p :: ps, σ => by
      obtain ⟨a, answered⟩ := Option.isSome_iff_exists.mp (total (p.ask σ))
      cases bound : p.shape.binds a with
      | some σ' =>
          have step : stepPremise answer p (σ.map some) = (some true, σ'.map some) := by
            simp [stepPremise, Premise.question?_map_some, answered, bound]
          have ih := sequential_total total ps (σ ++ σ')
          simp only [sequential, verdict, List.map_append] at ih
          simp only [sequential, verdict, List.map_cons, runStaged, runKnown, step, kleeneAnd_true_right,
            kleeneAnd_true_left, ← List.map_append]
          rw [List.map_append]
          exact ih
      | none =>
          have step : (stepPremise answer p (σ.map some)).1 = some false := by
            simp [stepPremise, Premise.question?_map_some, answered, bound]
          simp only [sequential, verdict, List.map_cons, runStaged, runKnown]
          rw [step, kleeneAnd_false_left]
          generalize (stepPremise answer p (σ.map some)).2 = added
          simp [kleeneAnd]

/-- **The lowered rules of a dispatch group.** Every rule is positive: its premises are answers matched by shapes, and
its left side is a shape. -/
inductive Lowered : List (Arm sig Label Question Result) → V.Term → Resolution Label Result → Prop
  | fire {arm : Arm sig Label Question Result} {rest : List (Arm sig Label Question Result)} {t : V.Term}
      {σ σ' : List V.Term} : arm.shape.binds t = some σ → Runs d answers arm.premises σ (.fires σ') →
      Lowered (arm :: rest) t (.dispatched arm.label (arm.result σ'))
  | reject {arm : Arm sig Label Question Result} {rest : List (Arm sig Label Question Result)} {t : V.Term}
      {σ : List V.Term} {r : Resolution Label Result} : arm.shape.binds t = some σ →
      Runs d answers arm.premises σ .fails → Lowered rest t r → Lowered (arm :: rest) t r
  | miss {arm : Arm sig Label Question Result} {rest : List (Arm sig Label Question Result)} {t : V.Term}
      {q : Shape V.Con} {r : Resolution Label Result} : q ∈ headComplement (sig.values d) arm.shape → q.fits t = true →
      Lowered rest t r → Lowered (arm :: rest) t r
  | exhausted {t : V.Term} : Lowered [] t .exhausted

/-- **The lowered rules are first match.** On a question with the group's head and conforming arguments, with sound
arms, the lowered rules answer exactly the decided outcomes of first match, and nothing where first match is pending. -/
theorem lowered_iff {c : V.Con} {t : V.Term} {ts : List V.Term} (viewed : V.view t = some (c, ts))
    (conforming : ConformsArgs (sig.values d) ((sig.values d).arguments c) ts) :
    ∀ {arms : List (Arm sig Label Question Result)}, (∀ arm ∈ arms, arm.Sound d answer c) →
      ∀ {r : Resolution Label Result},
        Lowered d (graph answer) arms t r ↔ firstMatch answer arms t = r ∧ r.decided = true
  | [], _, r => by
      constructor
      · intro lowered
        cases lowered
        exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, _⟩
        exact .exhausted
  | arm :: rest, sound, r => by
      have restSound : ∀ a ∈ rest, a.Sound d answer c := fun a member => sound a (List.mem_cons_of_mem _ member)
      have armSound := sound arm (List.mem_cons_self ..)
      constructor
      · intro lowered
        cases lowered with
        | fire bound runs =>
            have ran := ((runs_iff d answer armSound.2).mp runs).1
            simp [firstMatch, bound, ran, Resolution.decided]
        | reject bound runs next =>
            have ran := ((runs_iff d answer armSound.2).mp runs).1
            simp only [firstMatch, bound, ran]
            exact (lowered_iff viewed conforming restSound).mp next
        | miss member fitted next =>
            have unbound := binds_none.mpr (headComplement_apart member fitted)
            simp only [firstMatch, unbound]
            exact (lowered_iff viewed conforming restSound).mp next
      · rintro ⟨resolved, decided⟩
        cases bound : arm.shape.binds t with
        | none =>
            simp only [firstMatch, bound] at resolved
            obtain ⟨q, member, fitted⟩ := headComplement_cover armSound.1 viewed conforming (binds_none.mp bound)
            exact .miss member fitted ((lowered_iff viewed conforming restSound).mpr ⟨resolved, decided⟩)
        | some σ =>
            simp only [firstMatch, bound] at resolved
            cases ran : run answer arm.premises σ with
            | waits =>
                simp only [ran] at resolved
                subst resolved
                cases decided
            | fails =>
                simp only [ran] at resolved
                exact .reject bound ((runs_iff d answer armSound.2).mpr ⟨ran, rfl⟩)
                  ((lowered_iff viewed conforming restSound).mpr ⟨resolved, decided⟩)
            | fires σ' =>
                simp only [ran] at resolved
                subst resolved
                exact .fire bound ((runs_iff d answer armSound.2).mpr ⟨ran, rfl⟩)

/-- The lowered rules are deterministic. -/
theorem lowered_deterministic {c : V.Con} {t : V.Term} {ts : List V.Term} (viewed : V.view t = some (c, ts))
    (conforming : ConformsArgs (sig.values d) ((sig.values d).arguments c) ts)
    {arms : List (Arm sig Label Question Result)} (sound : ∀ arm ∈ arms, arm.Sound d answer c)
    {r r' : Resolution Label Result} (first : Lowered d (graph answer) arms t r)
    (second : Lowered d (graph answer) arms t r') :
    r = r' :=
  ((lowered_iff d answer viewed conforming sound).mp first).1.symm.trans
    ((lowered_iff d answer viewed conforming sound).mp second).1

/-! ## The size of the lowered rules -/

/-- The lowered rules of an arm: one firing rule, one rule per complement member of each answer shape, and one rule per
member of its shape's head complement. -/
def Arm.ruleCount (arm : Arm sig Label Question Result) : Nat :=
  1 + (arm.premises.map fun p => (complement (sig.values d) p.sort p.shape).length).sum +
    (headComplement (sig.values d) arm.shape).length

/-- The lowered rules of a group: those of its arms, and the exhausted rule. -/
def loweredRuleCount (arms : List (Arm sig Label Question Result)) : Nat :=
  (arms.map (Arm.ruleCount d)).sum + 1

/-- The constructor nodes of an arm: those of its shape and of its answer shapes. -/
def Arm.nodes (arm : Arm sig Label Question Result) : Nat :=
  arm.shape.nodes + (arm.premises.map fun p => p.shape.nodes).sum

theorem Arm.ruleCount_le {bound : Nat} (bounded : ∀ s, (sig.constructors s).length ≤ bound)
    (arm : Arm sig Label Question Result) : arm.ruleCount d ≤ 1 + arm.nodes * bound := by
  unfold Arm.ruleCount Arm.nodes
  have valueBounded : ∀ s, ((sig.values d).constructors s).length ≤ bound := fun s =>
    (List.length_filter_le _ _).trans (bounded s)
  have premises : (arm.premises.map fun p => (complement (sig.values d) p.sort p.shape).length).sum ≤
      (arm.premises.map fun p => p.shape.nodes).sum * bound := by
    rw [← List.sum_map_mul_right]
    exact List.sum_le_sum fun p _ => complement_length_le valueBounded p.sort p.shape
  have shape := headComplement_length_le valueBounded arm.shape
  rw [Nat.add_mul]
  omega

/-- **The lowered rules are proportional to the source**: one per arm, and at most the largest constructor list per
constructor node of its shape and answer shapes, and one more. -/
theorem loweredRuleCount_le {bound : Nat} (bounded : ∀ s, (sig.constructors s).length ≤ bound)
    (arms : List (Arm sig Label Question Result)) :
    loweredRuleCount d arms ≤ (arms.map fun arm => 1 + arm.nodes * bound).sum + 1 := by
  unfold loweredRuleCount
  have := List.sum_le_sum (l := arms) (f := Arm.ruleCount d) (g := fun arm => 1 + arm.nodes * bound)
    fun arm _ => arm.ruleCount_le d bounded
  omega

/-! ## Exclusive groups -/

/-- **An exclusive group**: arms whose shapes are pairwise apart, so no input fits two of them. -/
def Exclusive (arms : List (Arm sig Label Question Result)) : Prop := arms.Pairwise fun a b => Apart a.shape b.shape

instance [Inhabited V.Term] (arms : List (Arm sig Label Question Result)) : Decidable (Exclusive arms) := by
  unfold Exclusive
  infer_instance

/-- Arms whose shape does not fit the input play no part in first match. -/
theorem firstMatch_fitting (t : V.Term) : ∀ arms : List (Arm sig Label Question Result),
    firstMatch answer arms t = firstMatch answer (arms.filter fun arm => arm.shape.fits t) t
  | [] => rfl
  | arm :: rest => by
      have ih := firstMatch_fitting t rest
      cases fit : arm.shape.fits t
      · simp only [List.filter_cons, fit, Bool.false_eq_true, ↓reduceIte]
        simp only [firstMatch, binds_none.mpr fit]
        exact ih
      · simp only [List.filter_cons, fit, ↓reduceIte]
        simp only [firstMatch]
        split
        · exact ih
        · split
          · rfl
          · exact ih
          · rfl

theorem exclusive_fitting {arms : List (Arm sig Label Question Result)} (exclusive : Exclusive arms) (t : V.Term) :
    ∀ (a b : Arm sig Label Question Result) (rest : List (Arm sig Label Question Result)),
      arms.filter (fun arm => arm.shape.fits t) ≠ a :: b :: rest := by
  intro a b rest same
  have pairwise : (arms.filter fun arm => arm.shape.fits t).Pairwise fun a b => Apart a.shape b.shape :=
    exclusive.filter _
  rw [same] at pairwise
  have fitA : a.shape.fits t = true :=
    (List.mem_filter.mp (show a ∈ arms.filter (fun arm => arm.shape.fits t) by rw [same]; simp)).2
  have fitB : b.shape.fits t = true :=
    (List.mem_filter.mp (show b ∈ arms.filter (fun arm => arm.shape.fits t) by rw [same]; simp)).2
  exact (List.pairwise_cons.mp pairwise).1 b (by simp) t ⟨fitA, fitB⟩

/-- **Exclusive groups need no order**: first match over any rearrangement of an exclusive group is the same. -/
theorem firstMatch_perm {arms arms' : List (Arm sig Label Question Result)} (exclusive : Exclusive arms)
    (perm : arms.Perm arms') (t : V.Term) : firstMatch answer arms t = firstMatch answer arms' t := by
  rw [firstMatch_fitting answer t arms, firstMatch_fitting answer t arms']
  have filtered := perm.filter (fun arm => arm.shape.fits t)
  have short := exclusive_fitting exclusive t
  generalize arms.filter (fun arm => arm.shape.fits t) = fitting at filtered short
  generalize arms'.filter (fun arm => arm.shape.fits t) = fitting' at filtered
  match fitting, filtered, short with
  | [], filtered, _ => rw [List.Perm.eq_nil filtered.symm]
  | [_], filtered, _ => rw [List.perm_singleton.mp filtered.symm]
  | _ :: _ :: _, _, short => exact absurd rfl (short _ _ _)

/-- **The lowered rules of an exclusive group**, without order and without input complements: each arm fires where its
shape and answers fit, and leaves the input exhausted where an answer does not fit. -/
inductive ExclusiveLowered (arms : List (Arm sig Label Question Result)) : V.Term → Resolution Label Result → Prop
  | fire {arm : Arm sig Label Question Result} {t : V.Term} {σ σ' : List V.Term} : arm ∈ arms →
      arm.shape.binds t = some σ → Runs d answers arm.premises σ (.fires σ') →
      ExclusiveLowered arms t (.dispatched arm.label (arm.result σ'))
  | reject {arm : Arm sig Label Question Result} {t : V.Term} {σ : List V.Term} : arm ∈ arms →
      arm.shape.binds t = some σ → Runs d answers arm.premises σ .fails → ExclusiveLowered arms t .exhausted

theorem fitting_eq {arms : List (Arm sig Label Question Result)} (exclusive : Exclusive arms) {t : V.Term}
    {arm : Arm sig Label Question Result} (member : arm ∈ arms) (fitted : arm.shape.fits t = true) :
    arms.filter (fun a => a.shape.fits t) = [arm] := by
  have mem : arm ∈ arms.filter (fun a => a.shape.fits t) := List.mem_filter.mpr ⟨member, fitted⟩
  have short := exclusive_fitting exclusive t
  generalize arms.filter (fun a => a.shape.fits t) = fitting at mem short
  match fitting, mem, short with
  | [_], mem, _ => rw [List.mem_singleton.mp mem]
  | _ :: _ :: _, _, short => exact absurd rfl (short _ _ _)

/-- **The lowered rules of an exclusive group are first match** on every input some sound arm fits. -/
theorem exclusiveLowered_iff {c : V.Con} {arms : List (Arm sig Label Question Result)} (exclusive : Exclusive arms)
    (sound : ∀ arm ∈ arms, arm.Sound d answer c) {t : V.Term} {arm : Arm sig Label Question Result}
    (member : arm ∈ arms) (fitted : arm.shape.fits t = true) {r : Resolution Label Result} :
    ExclusiveLowered d (graph answer) arms t r ↔ firstMatch answer arms t = r ∧ r.decided = true := by
  have only := fitting_eq exclusive member fitted
  have unique : ∀ other ∈ arms, other.shape.fits t = true → other = arm := fun other otherMember otherFits =>
    List.mem_singleton.mp (only ▸ List.mem_filter.mpr ⟨otherMember, otherFits⟩)
  rw [firstMatch_fitting answer t arms, only]
  obtain ⟨σ, bound⟩ := binds_some_of_fits fitted
  have armSound := (sound arm member).2
  constructor
  · intro lowered
    cases lowered with
    | fire otherMember otherBound runs =>
        obtain rfl := unique _ otherMember (fits_of_binds otherBound)
        have ran := ((runs_iff d answer armSound).mp runs).1
        simp [firstMatch, otherBound, ran, Resolution.decided]
    | reject otherMember otherBound runs =>
        obtain rfl := unique _ otherMember (fits_of_binds otherBound)
        have ran := ((runs_iff d answer armSound).mp runs).1
        simp [firstMatch, otherBound, ran, Resolution.decided]
  · rintro ⟨resolved, decided⟩
    simp only [firstMatch, bound] at resolved
    cases ran : run answer arm.premises σ with
    | waits =>
        simp only [ran] at resolved
        subst resolved
        cases decided
    | fails =>
        simp only [ran] at resolved
        subst resolved
        exact .reject member bound ((runs_iff d answer armSound).mpr ⟨ran, rfl⟩)
    | fires σ' =>
        simp only [ran] at resolved
        subst resolved
        exact .fire member bound ((runs_iff d answer armSound).mpr ⟨ran, rfl⟩)

/-- An exhaustive group of arms without premises dispatches every conforming input. -/
theorem firstMatch_dispatched {s : sig.Sorts} {arms : List (Arm sig Label Question Result)}
    (unconditional : ∀ arm ∈ arms, arm.premises = [])
    (exhaustive : Exhaustive sig s (arms.map Arm.shape)) {t : V.Term} (conforms : Conforms sig s t) :
    ∃ label result, firstMatch answer arms t = .dispatched label result := by
  obtain ⟨p, member, fitted⟩ := exhaustive t conforms
  obtain ⟨arm, armMember, rfl⟩ := List.mem_map.mp member
  clear member exhaustive
  induction arms with
  | nil => cases armMember
  | cons first rest ih =>
      cases bound : first.shape.binds t with
      | none =>
          rcases List.mem_cons.mp armMember with rfl | later
          · rw [binds_none.mp bound] at fitted
            cases fitted
          · obtain ⟨label, result, resolved⟩ :=
              ih (fun a member => unconditional a (List.mem_cons_of_mem _ member)) later
            exact ⟨label, result, by simp only [firstMatch, bound]; exact resolved⟩
      | some σ =>
          refine ⟨first.label, first.result σ, ?_⟩
          rw [firstMatch_fire answer bound (by rw [unconditional first (List.mem_cons_self ..), run_nil])]

end Mettapedia.GSLT.Control
