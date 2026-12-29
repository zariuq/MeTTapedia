module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.GoalsThatAreLeft
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.EvaluationsAmongAnyGoals
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.LastCallsInPlace

/-!
# Evaluations in pieces

An evaluation that runs as a loop (`LastCallsInPlace`) may be long, and hold much. This module says that
it may stop between any two turns and hand over what it has: the results as far as they are made, with a
new variable at each open place, and the call that is still to be made, with these variables as its
outputs. The search goes on from there, and at this call the next piece may begin.

## The idea

The search itself comes by there. In each turn it has done what the evaluation has done, and then it
makes the last call of the clause, with nothing after it but what came after the first call. So this call
may take the place of the first one. What the search has left waiting on the way are clauses and
alternatives that were refuted; the mark says whether there are any, and one branch that fails stands for
all of them.

The store of the search is full of the variables of the clauses. The one that is handed over is the store
at the first call, with a few new variables, and the outputs bound to what was made of them. Seen from the
first call the two say the same (`HandedOn`), so nobody who sees only the values of terms can tell them
apart.

## What is proved

* `Leads.gets_to`, `Turns.comes_by`, **`Loops.comes_by`**: the search comes by at every call to which the
  loop comes, after at least as many steps as the loop counts.
* `HandedOn.sameValues`: any two stores that say the same of the first call are as good as each other.
  `HandedOn.called`: the call that is handed over is made with known inputs and free outputs again, so the
  next piece needs no new test.
* **`Loops.among_any_goals`**, **`Loops.on_a_stack`**: what a piece hands over may take the place of the
  call, in a search with any other goals, over the tree and on a stack. The same is shown in the same
  order and number, the end is the same, errors included, and whoever asks whether anything waits gets the
  same answer, at every moment in between. The state is in order again, so the next piece may begin.
* `hands_over`, `hands_over_with`: such a store can always be made, by new variables and one unification
  that never fails. An output around which nothing has been made yet may be handed on as it is.
* **`pieces_among_any_goals`**, `query_in_pieces`, `query_in_pieces_ends`, `query_in_pieces_shows`: a whole
  search with pieces, on credit. When a piece begins, when it stops and how it goes on may depend on
  everything that has happened before. What a run was still doing when it gave up is all that is lost:
  the pieces before have paid for themselves (`Loops.piece_work`, `Loops.whole_work`,
  `Loops.still_on_a_stack`).

## What is assumed

As for a whole evaluation (`EvaluationsAmongAnyGoals`): the other goals see only the values of terms. So
the new variables are seen as what they are, terms that may have any value, but not by their names or
ages. An output on which a goal waits, or which occurs in an input, is not free (`Called.free`), and no
such call is evaluated, in one piece or in several.

## What is not covered

* Clauses with an equation after the last call. Their value is found with the equation made first
  (`Evaluates.equation_last`), but the search does not come by there: it makes the equation later.
* A loop inside a call that is not the last goal of its clause. What would have to be handed over there
  are the goals after this call, too.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

namespace ISOProlog.ClausesWithControl

open Mettapedia.GSLT.LanguageDef.DefunctionalizedEquationBodies
  (TemplateLanguage StoreAlgebra instArgs unifyAll)
open Mettapedia.GSLT.LanguageDef.DestinationPassing (ExactStore TermValues)
open Mettapedia.Machines.CreditSimulation
  (Machine Simulates GoesOnFor Tariff Attempt WithAccount Covers remembering_simulates_self)
open Search.Commitment

/-! ## What is handed over -/

section Stores

variable {Term Store Rel Op ε Ω : Type} {L : TemplateLanguage Term} {S : StoreAlgebra Term Store Op}
  {X : ExactStore S} (V : TermValues L X) {D : Set Ω} (world : X.Valuation → Ω)

/-- **The store `σ'` is as good as that of the search at the next call.** `σ` is the store at the first
call, which has the arguments `args`. Seen from there, the arguments `args'` of the next call may have
exactly the values with which this call can be made (`as'`), and from which `K` makes the values of
`args`; and nothing else is known. -/
abbrev HandedOn (σ : Store) (args : List Term) (as' : Pattern Ω V.Value)
    (K : Ω → List V.Value → List V.Value) (args' : List Term) (σ' : Store) : Prop :=
  V.Says σ args'.get (fun v l => Meets as' (world v) (List.ofFn l) ∧
    args.map (V.value v) = K (world v) (List.ofFn l)) σ'

variable {V world} {σ σ' σ₁ σ₂ : Store} {args args' args₁ args₂ : List Term}
  {as as' as₁ as₂ : Pattern Ω V.Value} {K K' : Ω → List V.Value → List V.Value}

theorem values_get (v : X.Valuation) (ts : List Term) :
    (List.ofFn fun i => V.value v (ts.get i)) = ts.map (V.value v) :=
  List.ofFn_getElem_eq_map ts (V.value v)

/-- Terms at the same place in two lists have the same values, if the lists have. -/
theorem zip_values {f g : Term → V.Value} {l l' : List Term} (same : l.map f = l'.map g) {t t' : Term}
    (member : (t, t') ∈ l.zip l') : f t = g t' := by
  induction l generalizing l' with
  | nil => simp at member
  | cons a l ih =>
      cases l' with
      | nil => simp at member
      | cons a' l' =>
          obtain ⟨first, rest⟩ := List.cons.inj same
          rcases List.mem_cons.mp member with here | later
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj here
            exact first
          · exact ih rest later

theorem HandedOn.solution (handed : HandedOn V world σ args as' K args' σ') :
    ∃ v ∈ X.solutions σ', v ∈ X.solutions σ ∧ Meets as' (world v) (args'.map (V.value v)) ∧
      args.map (V.value v) = K (world v) (args'.map (V.value v)) := by
  obtain ⟨v, member⟩ := X.wellFormed_nonempty (V.wellFormed handed.good)
  obtain ⟨start, meets, same⟩ := handed.sound v member
  rw [values_get] at meets same
  exact ⟨v, member, start, meets, same⟩

theorem HandedOn.length (handed : HandedOn V world σ args as' K args' σ') :
    args'.length = as'.length := by
  obtain ⟨v, -, -, meets, -⟩ := handed.solution
  have same := meets.length_eq
  rw [List.length_map] at same
  exact same.symm

/-- Any values with which the next call can be made, and which fit the first one, are there. -/
theorem HandedOn.reach (handed : HandedOn V world σ args as' K args' σ') {v₀ : X.Valuation}
    (member : v₀ ∈ X.solutions σ) {l : List V.Value} (meets : Meets as' (world v₀) l)
    (same : args.map (V.value v₀) = K (world v₀) l) :
    ∃ v ∈ X.solutions σ', V.Alike σ v v₀ ∧ args'.map (V.value v) = l := by
  have lengths : l.length = args'.length := meets.length_eq.symm.trans handed.length.symm
  have whole : (List.ofFn fun i : Fin args'.length => l[i.val]) = l :=
    List.ext_getElem (by rw [List.length_ofFn, lengths]) fun i here there => List.getElem_ofFn ..
  obtain ⟨v, inside, alike, values⟩ := handed.complete v₀ member (fun i => l[i.val])
    ⟨by rw [whole]; exact meets, by rw [whole]; exact same⟩
  refine ⟨v, inside, alike, ?_⟩
  rw [← values_get, funext values, whole]

/-- **The next call can be made.** -/
theorem HandedOn.called (handed : HandedOn V world σ args as' K args' σ')
    (called : Called V D world σ args as)
    (fits : ∀ ω ∈ D, ∀ l, Meets as' ω l → Meets as ω (K ω l)) :
    Called V D world σ' args' as' where
  good := handed.good
  known a member := by
    obtain ⟨i, rfl⟩ := List.get_of_mem member
    exact handed.knows i
  inside v member := by
    obtain ⟨start, meets, -⟩ := handed.sound v member
    rw [values_get] at meets
    exact ⟨(called.inside v start).1, meets⟩
  free v member l meets := by
    have start := (handed.sound v member).1
    obtain ⟨v₀, there, same, values⟩ :=
      called.free v start _ (fits _ (called.inside v start).1 l meets)
    rw [← same] at meets values
    obtain ⟨v', inside, alike, values'⟩ := handed.reach there meets values
    exact ⟨v', inside, (called.stable _ _ alike).trans same, values'⟩
  stable v v' alike := called.stable v v' fun t known => alike t (handed.keeps t known)

/-- At the first call nothing has been handed on yet. -/
theorem Called.handedOn (called : Called V D world σ args as) :
    HandedOn V world σ args as (fun _ l => l) args σ where
  good := called.good
  keeps _ known := known
  knows i := called.known _ (List.get_mem ..)
  sound v member := by
    rw [values_get]
    exact ⟨member, (called.inside v member).2, rfl⟩
  complete v₀ member l allowed :=
    ⟨v₀, member, fun _ _ => rfl, fun i => congrFun (List.ofFn_injective
      ((values_get v₀ args).trans allowed.2)) i⟩

/-- **What is handed on twice.** -/
theorem HandedOn.trans (first : HandedOn V world σ args as₁ K args₁ σ₁)
    (second : HandedOn V world σ₁ args₁ as₂ K' args₂ σ₂) (called : Called V D world σ args as)
    (fits : ∀ ω ∈ D, ∀ l, Meets as₂ ω l → Meets as₁ ω (K' ω l)) :
    HandedOn V world σ args as₂ (fun ω l => K ω (K' ω l)) args₂ σ₂ where
  good := second.good
  keeps t known := second.keeps t (first.keeps t known)
  knows := second.knows
  sound v member := by
    obtain ⟨before, meets, same⟩ := second.sound v member
    obtain ⟨start, -, same₁⟩ := first.sound v before
    rw [values_get] at same₁
    exact ⟨start, meets, same₁.trans (congrArg (K (world v)) same)⟩
  complete v₀ member l allowed := by
    obtain ⟨meets, same⟩ := allowed
    obtain ⟨v₁, inside₁, alike₁, values₁⟩ :=
      first.reach member (fits _ (called.inside v₀ member).1 _ meets) same
    have sameWorld := called.stable _ _ alike₁
    obtain ⟨v₂, inside₂, alike₂, values₂⟩ := second.complete v₁ inside₁ l
      ⟨sameWorld ▸ meets, sameWorld ▸ values₁⟩
    exact ⟨v₂, inside₂, fun t known => (alike₂ t (first.keeps t known)).trans (alike₁ t known), values₂⟩

/-- **What a clause hands on** when it comes to its last call. -/
theorem Tells.handedOn {k : ℕ} {params targs : List (L.Tmpl k)} {frame : Fin k → Term}
    {env : Knowledge Ω V.Value k}
    (tells : Tells V D world σ (fun v f => valuesAt V params f = args.map (V.value v)) frame env σ')
    (asks : Asks V D env targs as') (made : MadeOf D env params targs K) :
    HandedOn V world σ args as' K (instArgs L targs frame) σ' := by
  have read : ∀ v : X.Valuation, (instArgs L targs frame).map (V.value v) =
      valuesAt V targs fun i => V.value v (frame i) := fun v => V.values_inst v targs frame
  refine ⟨tells.told.good, tells.told.keeps, fun i =>
    V.knows_instArgs targs tells.told.knows _ (List.get_mem ..), fun v member => ?_,
      fun v₀ member l allowed => ?_⟩
  · obtain ⟨start, fits, same⟩ := tells.told.sound v member
    have inside := tells.linked.inside v start
    rw [values_get, read]
    exact ⟨start, (asks _ inside _).mp ⟨_, fits, rfl⟩, same.symm.trans (made _ inside _ fits)⟩
  · obtain ⟨meets, same⟩ := allowed
    have inside := tells.linked.inside v₀ member
    obtain ⟨f, fits, values⟩ := (asks _ inside _).mpr meets
    obtain ⟨v, there, alike, same'⟩ := tells.told.complete v₀ member f ⟨fits, by
      rw [made _ inside f fits, values]
      exact same.symm⟩
    have all : (List.ofFn fun i => V.value v ((instArgs L targs frame).get i)) = List.ofFn l := by
      rw [values_get, read, funext same', values]
    exact ⟨v, there, alike, congrFun (List.ofFn_injective all)⟩

/-! ### Two stores that were handed over -/

variable (V σ) in
/-- Terms that stand for each other in two stores that were handed over from the store `σ`: those that `σ`
knows stand for themselves, and the arguments of the next call for each other. -/
def Counterparts (args₂ args₁ : List Term) (t t' : Term) : Prop :=
  (t = t' ∧ V.Knows σ t) ∨ (t, t') ∈ args₂.zip args₁

theorem HandedOn.forth (one : HandedOn V world σ args as' K args₁ σ₁)
    (other : HandedOn V world σ args as' K args₂ σ₂) {v : X.Valuation} (member : v ∈ X.solutions σ₂) :
    ∃ v' ∈ X.solutions σ₁, V.Alike σ v' v ∧ args₁.map (V.value v') = args₂.map (V.value v) := by
  obtain ⟨start, meets, same⟩ := other.sound v member
  rw [values_get] at meets same
  exact one.reach start meets same

/-- **Two stores that were handed over are as good as each other**, however they were made: for everybody
who knows what the first store knew, and the arguments of the next call. -/
theorem HandedOn.sameValues (one : HandedOn V world σ args as' K args₁ σ₁)
    (other : HandedOn V world σ args as' K args₂ σ₂) :
    V.SameValues σ₂ σ₁ (Counterparts V σ args₂ args₁) := by
  have known : ∀ {args' : List Term} {τ : Store}, HandedOn V world σ args as' K args' τ →
      ∀ t ∈ args', V.Knows τ t := fun handed t member => by
    obtain ⟨i, rfl⟩ := List.get_of_mem member
    exact handed.knows i
  refine ⟨other.good, one.good, ?_, ?_, fun v member => ?_, fun v' member => ?_⟩
  · rintro t t' (⟨rfl, before⟩ | member)
    · exact other.keeps t before
    · exact known other t (List.of_mem_zip member).1
  · rintro t t' (⟨rfl, before⟩ | member)
    · exact one.keeps t before
    · exact known one t' (List.of_mem_zip member).2
  · obtain ⟨v', inside, alike, values⟩ := one.forth other member
    refine ⟨v', inside, ?_⟩
    rintro t t' (⟨rfl, before⟩ | paired)
    · exact (alike t before).symm
    · exact zip_values values.symm paired
  · obtain ⟨v, inside, alike, values⟩ := other.forth one member
    refine ⟨v, inside, ?_⟩
    rintro t t' (⟨rfl, before⟩ | paired)
    · exact alike t before
    · exact zip_values values paired

/-- The arguments of the two calls stand for each other, one by one. -/
theorem counterparts_args (length : args₂.length = args₁.length) :
    List.Forall₂ (Counterparts V σ args₂ args₁) args₂ args₁ := by
  have all : ∀ {l₂ l₁ : List Term}, l₂.length = l₁.length → (∀ p ∈ l₂.zip l₁, p ∈ args₂.zip args₁) →
      List.Forall₂ (Counterparts V σ args₂ args₁) l₂ l₁ := by
    intro l₂
    induction l₂ with
    | nil =>
        intro l₁ same _
        obtain rfl := List.length_eq_zero_iff.mp same.symm
        exact .nil
    | cons t l₂ ih =>
        intro l₁ same inside
        cases l₁ with
        | nil => cases same
        | cons t' l₁ =>
            exact .cons (.inr (inside _ (List.mem_cons_self ..)))
              (ih (Nat.succ.inj same) fun p member => inside p (List.mem_cons_of_mem _ member))
  exact all length fun _ member => member

end Stores

/-! ## The search comes by -/

section GetsTo

variable {Term Store Rel Op ε Ω : Type} {ι : Type*} {L : TemplateLanguage Term}
  {S : StoreAlgebra Term Store Op} {X : ExactStore S} (V : TermValues L X) (D : Set Ω)
  (world : X.Valuation → Ω) (moments : ι → Atomic (Atom Rel Op Term) Store ε) (precise : Prop)

/-- **The search comes from the goals `text` of a clause to its goals `text'`**, after at least `n` steps,
and then `env'` is known. What else waits in the scope of the clause comes to nothing whenever its turn
comes, or a cut takes it away (`passed`). Then all that waits when the search comes there comes to
nothing, too, and `b` says whether anything of it is new. -/
def GetsTo (i : ι) (n : ℕ) (b : Bool) {k : ℕ} (text : Text L Rel Op k) (env : Knowledge Ω V.Value k)
    (passed : Bool) (text' : Text L Rel Op k) (env' : Knowledge Ω V.Value k) : Prop :=
  ∀ (σ₀ σ : Store) (C : X.Valuation → (Fin k → V.Value) → Prop) (frame : Fin k → Term)
    (s w : List ℕ) (others : Waiting (Branch (Atom Rel Op Term) Store) Store),
    Tells V D world σ₀ C frame env σ → Beside s w others →
      (passed = false → Whenever (fun j => moment (moments j)) s others []) →
        ∃ m w' σ' left, n ≤ m ∧ Tells V D world σ₀ C frame env' σ' ∧ w <+: w' ∧ Beside s w' left ∧
          Goes (moments i) s m ((w, .inr ⟨textGoals frame s text, σ⟩) :: others)
              ((w', .inr ⟨textGoals frame s text', σ'⟩) :: left) ∧
            Whenever (fun j => moment (moments j)) s left [] ∧
              (left ≠ [] → b = true ∨ passed = false ∧ others ≠ []) ∧
                (precise → b = true ∨ passed = false ∧ others ≠ [] → left ≠ [])

variable {V D world moments precise} {i i₀ : ι} {n n' k m : ℕ} {b b' passed : Bool}
  {text text₁ text' rest l r : Text L Rel Op k} {env env₁ env' : Knowledge Ω V.Value k}

theorem GetsTo.here : GetsTo V D world moments precise i 0 false text env false text env := by
  intro σ₀ σ C frame s w others tells beside nothing
  exact ⟨0, w, σ, others, le_rfl, tells, List.prefix_rfl, beside, .same _, nothing rfl,
    fun some_ => .inr ⟨rfl, some_⟩, fun _ some_ => some_.elim nofun And.right⟩

theorem GetsTo.counted (comes : GetsTo V D world moments precise i n b text env passed text' env')
    (marks : b' = b) (steps : m ≤ n) :
    GetsTo V D world moments precise i m b' text env passed text' env' := by
  subst marks
  intro σ₀ σ C frame s w others tells beside nothing
  obtain ⟨k, w', σ', left, enough, more⟩ := comes σ₀ σ C frame s w others tells beside nothing
  exact ⟨k, w', σ', left, steps.trans enough, more⟩

/-- **From where the search has arrived, it goes on.** What was left on the way comes to nothing, or a cut
takes it away. -/
theorem Arrives.gets_to {asked : Demand}
    (arrives : Arrives V D world moments precise i n b asked text env text₁ env₁)
    (after : GetsTo V D world moments precise i n' b' text₁ env₁ passed text' env')
    (why : asked = .only ∨ passed = true) :
    GetsTo V D world moments precise i (n + n') (b' || (!passed && b)) text env passed text' env' := by
  intro σ₀ σ C frame s w others tells beside nothing
  obtain ⟨m, w₁, σ₁, left₁, enough, tells₁, below, goes, later, seen, truly⟩ :=
    arrives σ₀ σ C frame s w others tells beside
  have only_ : passed = false → asked = .only := fun open_ =>
    why.resolve_right fun cut => Bool.false_ne_true (open_.symm.trans cut)
  obtain ⟨m', w', σ', left, enough', tells', below', beside', goes', later', seen', truly'⟩ :=
    after σ₀ σ₁ C frame s w₁ (left₁ ++ others) tells₁ (below.join beside) fun open_ =>
      (later (only_ open_)).trans (nothing open_)
  refine ⟨m + m', w', σ', left, by omega, tells', below.above.trans below', beside', goes.trans goes',
    later', fun some_ => ?_, fun sharp some_ => ?_⟩
  · rcases seen' some_ with marked | ⟨open_, some₁⟩
    · exact .inl (by rw [marked, Bool.true_or])
    · by_cases own : left₁ = []
      · rw [own, List.nil_append] at some₁
        exact .inr ⟨open_, some₁⟩
      · exact .inl (by simp [open_, seen (only_ open_) own])
  · refine truly' sharp ?_
    rcases some_ with marked | ⟨open_, some₁⟩
    · rcases (Bool.or_eq_true _ _).mp marked with marked | marked
      · exact .inl marked
      · rw [Bool.and_eq_true, Bool.not_eq_true'] at marked
        exact .inr ⟨marked.1, fun none_ => truly (only_ marked.1) sharp marked.2
          (List.append_eq_nil_iff.mp none_).1⟩
    · exact .inr ⟨open_, fun none_ => some₁ (List.append_eq_nil_iff.mp none_).2⟩

/-- A cut takes away all that waits in the scope of the clause. -/
theorem GetsTo.cut (after : GetsTo V D world moments precise i n b rest env passed text' env') :
    GetsTo V D world moments precise i (n + 1) b (.cut rest) env true text' env' := by
  intro σ₀ σ C frame s w others tells beside _
  have first := goes_commit (does := moments i) (u := s) (w := w) (s := s)
    (K := textGoals frame s rest) (τ := σ) (others := others) List.prefix_rfl
  rw [filter_inside beside.inside] at first
  obtain ⟨m, w', σ', left, enough, tells', below, beside', goes, later, seen, truly⟩ :=
    after σ₀ σ C frame s w [] tells (Beside.nil beside.above) fun _ _ => ⟨0, .same _⟩
  exact ⟨1 + m, w', σ', left, by omega, tells', below, beside', first.trans goes, later,
    fun some_ => .inl ((seen some_).resolve_right fun both => both.2 rfl),
    fun sharp some_ => truly sharp (some_.imp_right fun both => absurd both.1 nofun)⟩

/-- The left part of a disjunction, while the right part, which is refuted, waits. -/
theorem GetsTo.onlyLeft {d : Demand}
    (first : GetsTo V D world moments precise i n b (l.append rest) env false text' env')
    (refuted : ∀ j, BodyHolds V D world moments precise j n' b' d (r.append rest) env passed none) :
    GetsTo V D world moments precise i (n + 1) true (.disj l r rest) env passed text' env' := by
  intro σ₀ σ C frame s w others tells beside nothing
  have second := beside_second (B := Branch (Atom Rel Op Term) Store) (α := Store) w
    (.inr ⟨textGoals frame s (r.append rest), σ⟩)
  obtain ⟨m, w', σ', left, enough, tells', below, beside', goes, later, seen, truly⟩ :=
    first σ₀ σ C frame s (w ++ [0]) _ tells (second.join beside) fun _ j => by
      obtain ⟨m, -, steps⟩ := refuted j σ₀ σ C frame s (w ++ [1]) others tells
        (beside.down (List.prefix_append ..))
      cases passed with
      | true => exact ⟨m, steps⟩
      | false =>
          obtain ⟨m', more⟩ := nothing rfl j
          exact ⟨m + m', steps.trans more⟩
  exact ⟨1 + m, w', σ', left, by omega, tells', (List.prefix_append ..).trans below, beside',
    opens_disj.trans goes, later, fun _ => .inl rfl,
    fun sharp _ => truly sharp (.inr ⟨rfl, List.cons_ne_nil _ _⟩)⟩

variable {R : Errors Term Store Rel Op ε} {tries : ClausesTried Rel Ω V} {d : Demand} {rel : Rel}
  {args : List (L.Tmpl k)}

/-- A goal before a last call is asked for its only answer, unless a cut comes in between. -/
theorem Leads.why (leads : Leads V D R tries d (.atom (.call rel args) .nil) env' m n b text env passed) :
    text.demand d = .only ∨ passed = true := by
  cases leads with
  | cut _ => exact .inr rfl
  | _ => exact .inl rfl

/-- **Where the evaluation of a clause comes to its last call, the search does**, after at least as many
steps as are counted. -/
theorem Leads.gets_to (does : Does V D world R tries moments i₀ precise)
    (leads : Leads V D R tries d (.atom (.call rel args) .nil) env' m n b text env passed) :
    GetsTo V D world moments precise i₀ n b text env passed (.atom (.call rel args) .nil) env' := by
  have holds : ∀ {c b : Bool} {m n : ℕ} {claim : Claim Rel Ω V}, Evaluates V D R tries c m n b claim →
      claim.Holds V D world moments precise i₀ n b := fun eval => eval.holds does i₀ fun _ => rfl
  have none_left : ∀ {b passed : Bool}, b = (b || (!passed && false)) := by
    intro b passed
    rw [Bool.and_false, Bool.or_false]
  induction leads with
  | here => exact .here
  | cut _ ih => exact ih.cut
  | goal did _ ih =>
      exact ((Arrives.goal (does.op i₀) did).gets_to ih (.inl rfl)).counted none_left (by omega)
  | call known asks tried callee adds after ih =>
      exact ((Arrives.returned (does.call known tried) asks (holds callee) adds).gets_to ih
        after.why).counted rfl (by omega)
  | leftCuts _ ih => exact (Arrives.left.gets_to ih (.inr rfl)).counted none_left (by omega)
  | onlyLeft _ refuted ih => exact ih.onlyLeft fun j => refuted.holds does j nofun
  | right failed _ ih =>
      exact ((Arrives.right (holds failed)).gets_to ih (.inl rfl)).counted none_left (by omega)
  | ifThen test _ ih =>
      exact ((Arrives.ifThen (holds test)).gets_to ih (.inl rfl)).counted none_left (by omega)
  | thenBranch test _ ih =>
      exact ((Arrives.thenBranch (holds test)).gets_to ih (.inl rfl)).counted none_left (by omega)
  | elseBranch test _ ih =>
      exact ((Arrives.elseBranch (holds test)).gets_to ih (.inl rfl)).counted none_left (by omega)
  | softThenBranch test after ih =>
      exact ((Arrives.softThenBranch (holds test)).gets_to ih after.why).counted rfl (by omega)
  | softElseBranch test _ ih =>
      exact ((Arrives.softElseBranch (holds test)).gets_to ih (.inl rfl)).counted none_left (by omega)

end GetsTo

/-! ### From call to call -/

section ComesBy

variable {Term Store Rel Op ε Ω : Type} {ι : Type*} {L : TemplateLanguage Term}
  {S : StoreAlgebra Term Store Op} {X : ExactStore S} {V : TermValues L X} {D : Set Ω}
  {world : X.Valuation → Ω} (moments : ι → Atomic (Atom Rel Op Term) Store ε) (i₀ : ι) (precise : Prop)

/-- **The search comes by at a call.** The branches `c` wait at the node `u` or below. After at least `n`
steps of their own they have come to the call `rel args'` in the store `σ'`, at the node `w`, with nothing
after it. What is left waiting besides (`left`) comes to nothing whenever its turn comes, and the mark `b`
says whether there is anything. -/
structure ComesBy (u : List ℕ) (n : ℕ) (b : Bool) (c : Waiting (Branch (Atom Rel Op Term) Store) Store)
    (rel : Rel) (args' : List Term) (σ' : Store) (w : List ℕ)
    (left : Waiting (Branch (Atom Rel Op Term) Store) Store) : Prop where
  steps : ∃ m, n ≤ m ∧
    Goes (moments i₀) u m c ((w, .inr ⟨[.atom (.call rel args')], σ'⟩) :: left)
  beside : Beside u w left
  nothing : Whenever (fun j => moment (moments j)) u left []
  seen : left ≠ [] → b = true
  truly : precise → b = true → left ≠ []

variable {moments i₀ precise} {u w w₂ : List ℕ} {n n' : ℕ} {b b' : Bool}
  {c c' left left₂ : Waiting (Branch (Atom Rel Op Term) Store) Store} {rel rel₂ : Rel}
  {args args' args₂ : List Term} {σ σ' σ₂ : Store}

theorem ComesBy.after {m : ℕ} (first : Goes (moments i₀) u n c c')
    (comes : ComesBy moments i₀ precise u n' b c' rel args' σ' w left) (total : m ≤ n + n') :
    ComesBy moments i₀ precise u m b c rel args' σ' w left := by
  obtain ⟨k, enough, steps⟩ := comes.steps
  exact { comes with steps := ⟨n + k, by omega, first.trans steps⟩ }

/-- **The call is made, and its clauses come by at the next one.** What the two have left waits
together. -/
theorem ComesBy.goes_on (first : ComesBy moments i₀ precise u n b c rel args' σ' w left)
    {bodies : List (Body (Atom Rel Op Term) × Store)}
    (step : moments i₀ (.call rel args') σ' = .ok bodies)
    (second : ComesBy moments i₀ precise w n' b' (addresses.place w 0 (branches bodies)) rel₂ args₂ σ₂
      w₂ left₂) :
    ComesBy moments i₀ precise u (n + n' + 1) (b || b') c rel₂ args₂ σ₂ w₂ (left₂ ++ left) := by
  obtain ⟨m, enough, goes⟩ := first.steps
  obtain ⟨m', enough', goes'⟩ := second.steps
  have outside : ∀ e ∈ left, ¬ w <+: e.1 := fun e member => (first.beside.apart e member).1
  have one := goes_atom (u := u) (w := w) (K := []) (others := left) step
  have more := goes'.within first.beside.above [] outside
  have later := Whenever.within first.beside.above second.nothing [] outside
  rw [continued_nil] at one
  rw [continued_nil, continued_nil] at more
  simp only [continued_nil, List.map_nil, List.nil_append] at later
  refine ⟨⟨m + 1 + m', by omega, (goes.trans one).trans more⟩, second.beside.join first.beside,
    later.trans first.nothing, fun some_ => ?_, fun sharp marked none_ => ?_⟩
  · by_cases own : left₂ = []
    · rw [own, List.nil_append] at some_
      rw [first.seen some_, Bool.true_or]
    · rw [second.seen own, Bool.or_true]
  · obtain ⟨none₂, none₁⟩ := List.append_eq_nil_iff.mp none_
    rcases (Bool.or_eq_true _ _).mp marked with marked | marked
    · exact first.truly sharp marked none₁
    · exact second.truly sharp marked none₂

variable {R : Errors Term Store Rel Op ε} {tries : ClausesTried Rel Ω V} {d : Demand}
  {as as' as₀ : Pattern Ω V.Value} {rules rules₀ : List (Rule L (Text L Rel Op))}
  {K K' : Ω → List V.Value → List V.Value} {m m' : ℕ}

/-- **One turn**: the search of the clauses comes by at the last call to which the evaluation of them
comes. -/
theorem Turns.comes_by (does : Does V D world R tries moments i₀ precise)
    (turn : Turns V D R tries d rel as' m n b rules as K) {j : ℕ}
    {bodies : List (Body (Atom Rel Op Term) × Store)} (called : Called V D world σ args as)
    (tried : Tried S args σ rules bodies) (all : precise → bodies.length = rules.length) :
    ∃ args' σ' w left, HandedOn V world σ args as' K args' σ' ∧
      ComesBy moments i₀ precise u n b (addresses.place u j (branches bodies)) rel args' σ' w left := by
  induction turn generalizing j bodies with
  | misses none_ _ ih =>
      cases tried with
      | enters entered _ => exact absurd ((called.misses none_).symm.trans entered) nofun
      | fails _ rest =>
          rw [place_branch]
          obtain ⟨args', σ', w, left, handed, comes⟩ := ih (j := j + 1) called rest fun sharp =>
            Nat.succ_injective (all sharp)
          exact ⟨args', σ', w, left, handed, comes.after goes_fail (by omega)⟩
      | nothing _ rest =>
          refine ih (j := j) called rest fun sharp => ?_
          have := all sharp
          have := rest.length_le
          simp only [List.length_cons] at *
          omega
  | nextClause enters failed _ ih =>
      obtain ⟨frame, σ₁, entersOne, tells⟩ := called.enters enters
      obtain ⟨bodies, rfl, rest⟩ := tried.entered entersOne
      rw [entering, place_branch]
      obtain ⟨k, enough, gone⟩ := (failed.holds does i₀ fun _ => rfl) _ _ _ _ _ _ _ tells
        (Beside.place u j (branches bodies))
      obtain ⟨args', σ', w, left, handed, comes⟩ := ih (j := j + 1) called rest fun sharp =>
        Nat.succ_injective (all sharp)
      exact ⟨args', σ', w, left, handed, comes.after gone (by omega)⟩
  | jump enters leads asks made =>
      obtain ⟨frame, σ₁, entersOne, tells⟩ := called.enters enters
      obtain ⟨bodies, rfl, -⟩ := tried.entered entersOne
      rw [entering, place_branch]
      obtain ⟨k, w, σ', left, enough, tells', -, beside, goes, later, seen, truly⟩ :=
        leads.gets_to does _ _ _ _ _ _ _ tells (Beside.place u j (branches bodies)) nofun
      exact ⟨_, σ', w, left, tells'.handedOn asks made, ⟨k, enough, goes⟩, beside, later,
        fun some_ => (seen some_).resolve_right fun both => absurd both.1 nofun,
        fun sharp marked => truly sharp (.inl marked)⟩
  | @jumpOnly _ _ _ _ _ _ rule rules _ _ _ _ _ enters leads refuted asks made =>
      obtain ⟨frame, σ₁, entersOne, tells⟩ := called.enters enters
      obtain ⟨bodies, rfl, rest⟩ := tried.entered entersOne
      have lengths : precise → bodies.length = rules.length := fun sharp =>
        Nat.succ_injective (all sharp)
      rw [entering, place_branch]
      obtain ⟨k, w, σ', left, enough, tells', -, beside, goes, later, seen, truly⟩ :=
        leads.gets_to does _ _ _ _ _ _ _ tells (Beside.place u j (branches bodies)) fun _ i => by
          obtain ⟨k, -, steps⟩ :=
            (refuted.holds does i nofun) σ args u (j + 1) bodies called rest lengths
          exact ⟨k, steps⟩
      refine ⟨_, σ', w, left, tells'.handedOn asks made, ⟨k, enough, goes⟩, beside, later,
        fun some_ => ?_, fun sharp marked => truly sharp ?_⟩
      · rcases seen some_ with marked | ⟨-, others⟩
        · rw [marked, Bool.true_or]
        · have less := rest.length_le
          cases rules with
          | nil =>
              exact absurd (List.length_eq_zero_iff.mp (Nat.le_zero.mp less)) (place_ne_nil.mp others)
          | cons _ _ => exact Bool.or_true _
      · rcases (Bool.or_eq_true _ _).mp marked with marked | marked
        · exact .inl marked
        · refine .inr ⟨rfl, place_ne_nil.mpr fun none_ => ?_⟩
          have same := lengths sharp
          rw [none_, List.length_nil, eq_comm, List.length_eq_zero_iff] at same
          rw [same] at marked
          cases marked

/-- **A loop**: the search comes by at every call to which it comes. Several turns (`loops`) and one more
(`turn`) have come from the clauses for the first call to the call `rel`; so does the search, after at
least as many steps as are counted. The marks of the turns add up. -/
theorem Loops.comes_by (any : ∀ k, Fin k → V.Value) (does : Does V D world R tries moments i₀ precise)
    (loops : Loops V D R tries d rules₀ as₀ m n b rules as K)
    (turn : Turns V D R tries d rel as' m' n' b' rules as K') {j : ℕ}
    {bodies : List (Body (Atom Rel Op Term) × Store)} (called : Called V D world σ args as₀)
    (tried : Tried S args σ rules₀ bodies) (all : precise → bodies.length = rules₀.length) :
    ∃ args' σ' w left, HandedOn V world σ args as' (fun ω l => K ω (K' ω l)) args' σ' ∧
      ComesBy moments i₀ precise u (n + n') (b || b') (addresses.place u j (branches bodies)) rel args' σ'
        w left := by
  induction loops generalizing rel as' m' n' b' K' with
  | start =>
      obtain ⟨args', σ', w, left, handed, comes⟩ := turn.comes_by does (u := u) (j := j) called tried all
      exact ⟨args', σ', w, left, handed, comes.after (.same _) (by omega)⟩
  | turn loops₁ turn₁ known tried₁ ih =>
      obtain ⟨args₁, σ₁, w, left, handed₁, comes₁⟩ := ih turn₁
      have called₁ := handed₁.called called fun ω inside l meets =>
        loops₁.meets any ω inside _ (turn₁.meets any ω inside l meets)
      obtain ⟨bodies₁, step, led, every⟩ := does.call known tried₁ called₁
      obtain ⟨args₂, σ₂, w₂, left₂, handed₂, comes₂⟩ :=
        turn.comes_by does (u := w) (j := 0) called₁ led every
      exact ⟨args₂, σ₂, w₂, left₂ ++ left, handed₁.trans handed₂ called (turn.meets any),
        (comes₁.goes_on step comes₂).after (.same _) (by omega)⟩

/-- The same from the first call. The step that makes it counts, too. -/
theorem Loops.comes_by_call (any : ∀ k, Fin k → V.Value)
    (does : Does V D world R tries moments i₀ precise)
    (loops : Loops V D R tries d rules₀ as₀ m n b rules as K)
    (turn : Turns V D R tries d rel as' m' n' b' rules as K') {rel₀ : Rel}
    (known : R.unknown rel₀ = none) (tried : tries.now rel₀ as₀ rules₀)
    (called : Called V D world σ args as₀) (u : List ℕ) :
    ∃ args' σ' w left, HandedOn V world σ args as' (fun ω l => K ω (K' ω l)) args' σ' ∧
      ComesBy moments i₀ precise u (n + n' + 1) (b || b')
        [(u, .inr ⟨[.atom (.call rel₀ args)], σ⟩)] rel args' σ' w left := by
  obtain ⟨bodies, step, led, all⟩ := does.call known tried called
  obtain ⟨args', σ', w, left, handed, comes⟩ :=
    loops.comes_by any does turn (u := u) (j := 0) called led all
  have first := goes_atom (u := u) (w := u) (K := []) (others := []) step
  rw [continued_nil, List.append_nil] at first
  exact ⟨args', σ', w, left, handed, comes.after first (by omega)⟩

end ComesBy

/-! ## The work of a loop -/

section Work

variable {Term Store Rel Op ε Ω : Type} {L : TemplateLanguage Term} {S : StoreAlgebra Term Store Op}
  {X : ExactStore S} {V : TermValues L X} {D : Set Ω} {R : Errors Term Store Rel Op ε}
  {tries : ClausesTried Rel Ω V} {d : Demand} {m n m' n' : ℕ} {b passed : Bool} {rel : Rel}
  {as as' as₀ : Pattern Ω V.Value} {rules rules₀ : List (Rule L (Text L Rel Op))}
  {K K' : Ω → List V.Value → List V.Value} {T : ℕ}

/-- The work up to a last call. What the rest of the text can cost is still there. -/
theorem Leads.work_le (costs : tries.Costs T) {k : ℕ} {text text' : Text L Rel Op k}
    {env env' : Knowledge Ω V.Value k} (leads : Leads V D R tries d text' env' m n b text env passed) :
    m + inspectCost T tries.depth * text'.cost 1 ≤
      (T * inspectCost T tries.depth + 1) * n + inspectCost T tries.depth * text.cost 1 := by
  have own := inspectCost_pos T tries.depth
  induction leads with
  | here => omega
  | cut _ ih =>
      simp only [Body.cost, Nat.mul_add, Nat.mul_one] at *
      omega
  | goal _ _ ih =>
      simp only [Body.cost, Nat.mul_add, Nat.mul_one] at *
      omega
  | call _ _ tried callee _ _ ih =>
      have fits := Nat.mul_le_mul_left (inspectCost T tries.depth) (costs.now _ _ _ tried)
      have work := callee.work_le costs
      rw [Nat.mul_comm _ T] at fits
      simp only [Claim.cost, Body.cost, Bool.cond_true, Nat.mul_add, Nat.mul_one] at *
      omega
  | leftCuts _ ih =>
      simp only [Body.cost, Body.cost_append, Nat.mul_add, Nat.mul_one] at *
      omega
  | onlyLeft _ refuted ih =>
      have work := refuted.work_le costs
      simp only [Claim.cost, Body.cost, Body.cost_append, Bool.cond_false, Nat.zero_mul, Nat.mul_add,
        Nat.mul_one] at *
      omega
  | right eval _ ih | ifThen eval _ ih | thenBranch eval _ ih | elseBranch eval _ ih
  | softThenBranch eval _ ih | softElseBranch eval _ ih =>
      have work := eval.work_le costs
      simp only [Claim.cost, Body.cost, Body.cost_append, Bool.cond_true, Nat.mul_add,
        Nat.mul_one] at *
      omega

/-- The work of one turn, the call that comes after it and its return included. -/
theorem Turns.work_le (costs : tries.Costs T) (turn : Turns V D R tries d rel as' m n b rules as K) :
    m + 2 ≤ (T * inspectCost T tries.depth + 1) * n + inspectCost T tries.depth * rulesCost rules := by
  have own := inspectCost_pos T tries.depth
  induction turn with
  | misses _ _ ih =>
      simp only [rulesCost, Nat.mul_add, Nat.mul_one] at *
      omega
  | nextClause _ failed _ ih =>
      have work := failed.work_le costs
      simp only [Claim.cost, rulesCost, Bool.cond_true, Nat.mul_add, Nat.mul_one] at *
      omega
  | jump _ leads _ _ =>
      have work := leads.work_le costs
      simp only [Body.cost, rulesCost, Nat.mul_add, Nat.mul_one] at *
      omega
  | jumpOnly _ leads refuted _ _ =>
      have work := leads.work_le costs
      have more := refuted.work_le costs
      simp only [Claim.cost, Body.cost, rulesCost, Bool.cond_false, Nat.zero_mul, Nat.mul_add,
        Nat.mul_one] at *
      omega

/-- Each turn is some work. -/
theorem Turns.work_pos (turn : Turns V D R tries d rel as' m n b rules as K) : 0 < m := by
  cases turn <;> omega

/-- The clauses to which a loop comes are tried for a call, too. -/
theorem Loops.costs (costs : tries.Costs T)
    (loops : Loops V D R tries d rules₀ as₀ m n b rules as K) (first : rulesCost rules₀ ≤ T) :
    rulesCost rules ≤ T := by
  cases loops with
  | start => exact first
  | turn _ _ _ tried => exact costs.now _ _ _ tried

/-- **Each step of the search that a loop has got through pays for a constant number of units of its
work**, also if only the first answer is asked for. -/
theorem Loops.work_le {bound : ℕ} (within : tries.Within bound)
    (loops : Loops V D R tries d rules₀ as₀ m n b rules as K) {rel₀ : Rel}
    (tried : tries.now rel₀ as₀ rules₀) : m ≤ (bound + 1) * n := by
  obtain ⟨T, costs, fits⟩ := within
  induction loops with
  | start => omega
  | @turn _ _ _ n' _ _ _ _ _ _ _ _ _ loops turn _ _ ih =>
      have once := Nat.mul_le_mul_left (inspectCost T tries.depth)
        (loops.costs costs (costs.now _ _ _ tried))
      have work := turn.work_le costs
      have pays : (T * inspectCost T tries.depth + 1) * n' ≤ (bound + 1) * n' :=
        Nat.mul_le_mul_right n' (by omega)
      rw [Nat.mul_comm _ T] at once
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
      omega

/-- The same with one more turn, after which the loop hands over. -/
theorem Loops.piece_work {bound : ℕ} (within : tries.Within bound)
    (loops : Loops V D R tries d rules₀ as₀ m n b rules as K) {b' : Bool}
    (turn : Turns V D R tries d rel as' m' n' b' rules as K') {rel₀ : Rel}
    (tried : tries.now rel₀ as₀ rules₀) : m + m' ≤ (bound + 1) * (n + n' + 1) := by
  have before := loops.work_le within tried
  obtain ⟨T, costs, fits⟩ := within
  have once := Nat.mul_le_mul_left (inspectCost T tries.depth)
    (loops.costs costs (costs.now _ _ _ tried))
  have work := turn.work_le costs
  have pays : (T * inspectCost T tries.depth + 1) * n' ≤ (bound + 1) * n' :=
    Nat.mul_le_mul_right n' (by omega)
  rw [Nat.mul_comm _ T] at once
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
  omega

/-- And with an evaluation of the call to which the loop has come, whether this has ended or not. -/
theorem Loops.whole_work {bound : ℕ} (within : tries.Within bound)
    (loops : Loops V D R tries d rules₀ as₀ m n b rules as K) {rel₀ : Rel}
    (tried : tries.now rel₀ as₀ rules₀) {c : Bool}
    (begun : Begun V D R tries c m' n' (.clauses rules as)) :
    m + m' ≤ (bound + 1) * (n + n' + 1) := by
  have before := loops.work_le within tried
  obtain ⟨rel₁, tried₁⟩ : ∃ rel₁, tries.now rel₁ as rules := by
    cases loops with
    | start => exact ⟨rel₀, tried⟩
    | turn _ _ _ tried₁ => exact ⟨_, tried₁⟩
  have after := begun.work_within within tried₁
  rw [Nat.add_assoc, Nat.mul_add]
  omega

end Work

/-! ## Making the store that is handed over -/

section Making

variable {Term Store Op Ω : Type} {L : TemplateLanguage Term} {S : StoreAlgebra Term Store Op}
  {X : ExactStore S} {V : TermValues L X} {D : Set Ω} {world : X.Valuation → Ω} {σ : Store}
  {args : List Term} {as as' : Pattern Ω V.Value} {K : Ω → List V.Value → List V.Value}

/-- **What is handed over can always be made.** There are `p` open places. At each of them stands a
variable: a new one, or, if nothing has been made around the place yet, the output of the first call that
it still is (`own`). `results` are the outputs of the first call as far as they are made, with these
variables at the open places, and `args'` are the arguments of the next call: its inputs, which are
known, and these variables as its outputs. Then unify the outputs of the first call with `results`. This
never fails, and the store is one that may be handed over. -/
theorem hands_over_with {p : ℕ} (called : Called V D world σ args as) {results args' : List Term}
    {own : Fin p → Option Term} (knownResults : ∀ t ∈ results, V.Knows (S.fresh σ p).2 t)
    (knownArgs : ∀ t ∈ args', V.Knows (S.fresh σ p).2 t)
    (inputs : ∀ v ∈ X.solutions σ, Meets as' (world v) (args'.map (V.value v)))
    (outputs : outputsOf as' args' = List.ofFn fun j => (own j).getD ((S.fresh σ p).1 j))
    (kept : ∀ j s, own j = some s → V.Knows σ s ∧ ∀ v ∈ X.solutions σ, ∀ l, Meets as' (world v) l →
      args.map (V.value v) = K (world v) l → (outputsOf as' l)[j.val]? = some (V.value v s))
    (made : ∀ v ∈ X.solutions σ,
      results.map (V.value v) = outputsOf as (K (world v) (args'.map (V.value v))))
    (fits : ∀ ω ∈ D, ∀ l, Meets as' ω l → Meets as ω (K ω l)) :
    ∃ σ', unifyAll S (outputsOf as args) results (S.fresh σ p).2 = some σ' ∧
      HandedOn V world σ args as' K args' σ' := by
  obtain ⟨good, new, keeps⟩ := V.fresh_good p called.good
  have same : ∀ v ∈ X.solutions (S.fresh σ p).2,
      args.map (V.value v) = K (world v) (args'.map (V.value v)) ↔
        (outputsOf as args).map (V.value v) = results.map (V.value v) := fun v member => by
    rw [X.fresh_solutions] at member
    obtain ⟨inside, meets⟩ := called.inside v member
    rw [meets.eq_iff (fits _ inside _ (inputs v member)), outputsOf_map, made v member]
  -- the variables may have any values that fit, whatever the store knew
  have reach : ∀ v₀ ∈ X.solutions σ, ∀ l, Meets as' (world v₀) l →
      args.map (V.value v₀) = K (world v₀) l →
        ∃ v ∈ X.solutions σ, V.Alike σ v v₀ ∧ args'.map (V.value v) = l := by
    intro v₀ member l meets same₀
    have lengths : (outputsOf as' l).length = p := by
      have first := meets.length_eq
      have second := (inputs v₀ member).length_eq
      rw [List.length_map] at second
      rw [outputsOf_length as' (l' := args') (first.symm.trans second), outputs, List.length_ofFn]
    obtain ⟨v, inside, alike, values⟩ :=
      V.fresh_free p called.good member fun j => (outputsOf as' l)[j.val]
    have sameWorld := called.stable _ _ alike
    refine ⟨v, inside, alike, ((inputs v inside).eq_iff (sameWorld ▸ meets)).mpr ?_⟩
    rw [outputsOf_map, outputs, List.map_ofFn]
    have stands : (V.value v ∘ fun j => (own j).getD ((S.fresh σ p).1 j)) =
        fun j : Fin p => (outputsOf as' l)[j.val] := funext fun j => by
      change V.value v ((own j).getD ((S.fresh σ p).1 j)) = _
      cases untouched : own j with
      | none => exact values j
      | some s =>
          obtain ⟨known, value⟩ := kept j s untouched
          have there := value v₀ member l meets same₀
          rw [List.getElem?_eq_getElem (by omega)] at there
          exact (alike s known).trans (Option.some.inj there).symm
    rw [stands]
    exact List.ext_getElem (by rw [List.length_ofFn, lengths]) fun j here there => List.getElem_ofFn ..
  have holds : ∀ {v v₀ : X.Valuation} {l : List V.Value}, V.Alike σ v v₀ →
      args'.map (V.value v) = l → args.map (V.value v₀) = K (world v₀) l →
        args.map (V.value v) = K (world v) (args'.map (V.value v)) := by
    intro v v₀ l alike values same₀
    rw [TermValues.Alike.values alike called.known, values, called.stable _ _ alike]
    exact same₀
  obtain ⟨accept, reject⟩ := TermValues.says_unifyAll good
    (fun t member => keeps t (called.known t (mem_of_outputsOf member))) knownResults same Fin.elim0
  cases unified : unifyAll S (outputsOf as args) results (S.fresh σ p).2 with
  | some σ' =>
      have told := accept σ' unified
      refine ⟨σ', rfl, told.good, fun t known => told.keeps t (keeps t known),
        fun i => told.keeps _ (knownArgs _ (List.get_mem ..)), fun v member => ?_,
          fun v₀ member l allowed => ?_⟩
      · obtain ⟨before, same'⟩ := told.sound v member
        rw [X.fresh_solutions] at before
        rw [values_get]
        exact ⟨before, inputs v before, same'⟩
      · obtain ⟨v₁, inside₁, alike₁, values₁⟩ := reach v₀ member _ allowed.1 allowed.2
        obtain ⟨v₂, inside₂, alike₂, -⟩ := told.complete v₁ (by rw [X.fresh_solutions]; exact inside₁)
          (fun i => i.elim0) (holds alike₁ values₁ allowed.2)
        refine ⟨v₂, inside₂, fun t known => (alike₂ t (keeps t known)).trans (alike₁ t known),
          fun i => ?_⟩
        rw [alike₂ _ (knownArgs _ (List.get_mem ..))]
        exact congrFun (List.ofFn_injective ((values_get v₁ args').trans values₁)) i
  | none =>
      obtain ⟨v₀, member⟩ := X.wellFormed_nonempty (V.wellFormed called.good)
      have inside := (called.inside v₀ member).1
      obtain ⟨v₁, inside₁, sameWorld, values₁⟩ :=
        called.free v₀ member _ (fits _ inside _ (inputs v₀ member))
      have same₁ : args.map (V.value v₁) = K (world v₁) (args'.map (V.value v₀)) :=
        values₁.trans (by rw [sameWorld])
      obtain ⟨v₂, inside₂, alike₂, values₂⟩ :=
        reach v₁ inside₁ _ (sameWorld ▸ inputs v₀ member) same₁
      exact absurd (holds alike₂ values₂ same₁)
        (reject unified v₂ (by rw [X.fresh_solutions]; exact inside₂))

/-- **With a new variable at each open place** this can always be done. -/
theorem hands_over {p : ℕ} (called : Called V D world σ args as) {results args' : List Term}
    (knownResults : ∀ t ∈ results, V.Knows (S.fresh σ p).2 t)
    (knownArgs : ∀ t ∈ args', V.Knows (S.fresh σ p).2 t)
    (inputs : ∀ v ∈ X.solutions σ, Meets as' (world v) (args'.map (V.value v)))
    (outputs : outputsOf as' args' = List.ofFn (S.fresh σ p).1)
    (made : ∀ v ∈ X.solutions σ,
      results.map (V.value v) = outputsOf as (K (world v) (args'.map (V.value v))))
    (fits : ∀ ω ∈ D, ∀ l, Meets as' ω l → Meets as ω (K ω l)) :
    ∃ σ', unifyAll S (outputsOf as args) results (S.fresh σ p).2 = some σ' ∧
      HandedOn V world σ args as' K args' σ' :=
  hands_over_with (own := fun _ => none) called knownResults knownArgs inputs outputs nofun made fits

end Making

/-! ## A piece in the place of the call -/

section Among

variable {Term Store Rel Op ε ω ω' Ω : Type} [DecidableEq Rel] {L : TemplateLanguage Term}
  {S : StoreAlgebra Term Store Op} {X : ExactStore S} {V : TermValues L X} {query : List Term}
  {now : Present L Store Rel Op ε ω} {O : Type → Type} [Scoped O]
  {others : OtherGoals (Pending (Atom Rel Op Term)) O Store ω ε} {shows : Store → ω}
  {A : ω → ω → Prop} {Same : (Term → Term → Prop) → ∀ T : Type, O T → O T → Prop}
  {terms : ∀ T : Type, O T → List Term} {uses : ∀ T : Type, O T → List (Use T)} {look : ω → ω'}
  {D : Set Ω} {world : X.Valuation → Ω} {tries : ClausesTried Rel Ω V} {d : Demand} {b b' : Bool}
  {m m' n n' : ℕ} {rel rel₀ : Rel} {as as' as₀ : Pattern Ω V.Value}
  {rules rules₀ : List (Rule L (Text L Rel Op))} {K K' : Ω → List V.Value → List V.Value}
  {args args₂ : List Term} {σ σ₂ : Store} {found : List ω}

/-- **What a piece hands over may take the place of the call, among any other goals, and nobody can
tell.** `found` is what has been shown before; `goals` are the goals after the call, of any kind; `rest` is
all that waits.

The loop has made the turns `loops` and one more (`turn`), and has come to the call of `rel`. `σ₂` is a
store that is as good as the one of the search there (`handed`), and `args₂` are the arguments of this call
in it. Then the search may go on with this call in the place of the first one, whatever the loop would
have found later, and whether it would have found anything. If the mark is set, one alternative that fails
waits beside it; if not, none. The search shows the same in the same order and number, and has the same
end, whatever the other goals do and whatever they ask. At least `n + n' + 1` steps are saved. -/
theorem Loops.among_any_goals (any : ∀ k, Fin k → V.Value)
    (sees : SeesValuesAmong now others shows V query A Same) (agree : ∀ o o', A o o' → look o = look o')
    (same : ∀ o, A o o)
    (steady : ∀ found', found <+: found' → (now.errors found').prim = (now.errors found).prim ∧
      (now.errors found').test = (now.errors found).test)
    (looked : now.Looked V D world tries found) (tried : tries.now rel₀ as₀ rules₀)
    (loops : Loops V D (now.errors found) tries d rules₀ as₀ m n b rules as K)
    (turn : Turns V D (now.errors found) tries d rel as' m' n' b' rules as K')
    (known : (now.errors found).unknown rel₀ = none) (called : Called V D world σ args as₀)
    {u : List ℕ} {goals : List (EitherForm (Pending (Atom Rel Op Term)) O (List ℕ))}
    {rest : Waiting (Agenda (EitherForm (Pending (Atom Rel Op Term)) O) Store) ω}
    (apart : Apart ((u, .inr ⟨.inl (.atom (.call rel₀ args)) :: goals, σ⟩) :: rest))
    (handed : HandedOn V world σ args as' (fun ω l => K ω (K' ω l)) args₂ σ₂)
    (asked : ∀ t ∈ query, V.Knows σ t)
    (related : ∀ a ∈ goals, SameGoals Same (fun t t' => t = t' ∧ V.Knows σ t) (List ℕ) a a)
    (waiting : ∀ v b, (v, .inr b) ∈ rest →
      Agenda.Related (SameStores V query) (SameGoals Same) (List ℕ) b b) (raised : Option ε) :
    ((askingTree (others.questions.agenda Store) (prologAmong S now others shows).rules).watch
        (shownAs look)).Saves (n + n' + 1)
      ⟨found, (u, .inr ⟨.inl (.atom (.call rel₀ args)) :: goals, σ⟩) :: rest, raised⟩
      ⟨found, leftBelow u (b || b') ⟨.inl (.atom (.call rel args₂)) :: goals, σ₂⟩
        ⟨.inl .fail :: goals, σ⟩ ++ rest, raised⟩ := by
  obtain ⟨args₁, σ₁, w, left, handed₁, comes⟩ :=
    loops.comes_by_call any (now.does (S := S) steady looked) turn known tried called u
  obtain ⟨k, enough, steps⟩ := comes.steps
  have language := prologAmong_related (S := S) sees
  have part := fun later : {found' // found <+: found'} =>
    others.part (parts := fun found => moment (now.atomics S found)) (f := shows) (answer := shows)
      (fun _ _ _ _ => rfl) later
  have wider : (fun t t' : Term => t = t' ∧ V.Knows σ t) ≤ Counterparts V σ args₂ args₁ :=
    fun _ _ => .inl
  have call_ : SameGoals (Rel := Rel) (Op := Op) Same (Counterparts V σ args₂ args₁) (List ℕ)
      (.inl (.atom (.call rel args₂))) (.inl (.atom (.call rel args₁))) :=
    .atom (.call (counterparts_args (handed.length.trans handed₁.length.symm)))
  refine (goals_among_others (r := firstForm) (f := shows)
    (prologAmong_natural S now others shows) language (prologAmong_questions sees) agree same part steps
    comes.beside comes.nothing ⟨comes.truly trivial, comes.seen⟩
    (J' := [.inl (.atom (.call rel args₂))]) apart
    ⟨_, ⟨handed₁.sameValues handed, fun q member => .inl ⟨rfl, asked q member⟩⟩, .cons call_
      (List.forall₂_same.mpr fun a member => language.later wider (related a member))⟩ ?_ waiting
    (fails := ⟨.inl .fail :: goals, σ⟩) (fun found' later => ?_) ?_ ?_
    ⟨_, ⟨.refl called.good, fun q member => ⟨rfl, asked q member⟩⟩,
      .cons .fail (List.forall₂_same.mpr related)⟩ raised).fewer enough
  · intro a member s named
    have atomic : ∀ x : Atom Rel Op Term,
        ¬ Mentions (firstForm (B₂ := O) |>.read (.atom x : Pending (Atom Rel Op Term) (List ℕ))) s := by
      intro x named
      have none_ : (none : Option (List ℕ)) = some s := Reading.mentions _ named
      cases none_
    rcases List.mem_append.mp member with member | member
    · obtain rfl := List.mem_singleton.mp member
      exact (atomic _ named).elim
    · obtain rfl := List.mem_singleton.mp member
      exact (atomic _ named).elim
  · change (prologAmong S now others shows).andThen goals
      ((prologAmong S now others shows).act found' (List ℕ) (.inl .fail) σ) = _
    rw [show ((prologAmong S now others shows).act found' (List ℕ) (.inl .fail) σ) = _ from
      (part ⟨found', later⟩).act _ _ _ (fail_is_calm _ _ _)]
    rfl
  · have silent := (part ⟨found, List.prefix_rfl⟩).silent (List ℕ) .fail
    simp only [GoalQuestions.agenda]
    rw [show others.questions.ask (List ℕ) (.inl .fail) = none from silent]
    rfl
  · rintro s ⟨a, member, named⟩
    rcases List.mem_cons.mp member with rfl | member
    · have none_ : (none : Option (List ℕ)) = some s :=
        Reading.mentions (firstForm (B₂ := O)) (b := (.fail : Pending (Atom Rel Op Term) (List ℕ))) named
      cases none_
    · exact ⟨a, member, named⟩

variable {j : ℕ} {goals : List (EitherForm (Pending (Atom Rel Op Term)) O Height)}
  {rest : List (ℕ × (ω ⊕ Agenda (EitherForm (Pending (Atom Rel Op Term)) O) Store Height))}
  {raised : Option ε}

omit [DecidableEq Rel] [Scoped O] in
/-- A branch that begins with the call that was handed over is in order. -/
theorem HandedOn.inOrder {T : Type} {a : EitherForm (Pending (Atom Rel Op Term)) O T}
    {goals : List (EitherForm (Pending (Atom Rel Op Term)) O T)}
    (handed : HandedOn V world σ args as' K args₂ σ₂)
    (first : BranchInOrder V query terms ⟨a :: goals, σ⟩) :
    BranchInOrder V query terms
      (⟨.inl (.atom (.call rel args₂)) :: goals, σ₂⟩ :
        Agenda (EitherForm (Pending (Atom Rel Op Term)) O) Store T) := by
  refine ⟨handed.good, fun t member => handed.keeps t (first.asked t member), fun a' inside t member => ?_⟩
  rcases List.mem_cons.mp inside with rfl | inside
  · obtain ⟨i, rfl⟩ := List.get_of_mem (show t ∈ args₂ from member)
    exact handed.knows i
  · exact handed.keeps t (first.knows a' (List.mem_cons_of_mem _ inside) t member)

/-- **On a stack, too, a piece may take the place of the call.** If the mark is set, a goal that fails takes
the place of the call, and the search goes on above it, with the call that is left; if not, that call takes
the place of the first one. The new state is in order again, so the next piece may begin at this call, or
the search may make it. -/
theorem Loops.on_a_stack (any : ∀ k, Fin k → V.Value)
    (sees : SeesValuesAmong now others shows V query A Same) (agree : ∀ o o', A o o' → look o = look o')
    (same : ∀ o, A o o) (written : TermsWritten Same terms)
    (nests : others.Nests (fun _ => Pending.uses) uses)
    (steady : ∀ found', found <+: found' → (now.errors found').prim = (now.errors found).prim ∧
      (now.errors found').test = (now.errors found).test)
    (looked : now.Looked V D world tries found) (tried : tries.now rel₀ as₀ rules₀)
    (loops : Loops V D (now.errors found) tries d rules₀ as₀ m n b rules as K)
    (turn : Turns V D (now.errors found) tries d rel as' m' n' b' rules as K')
    (known : (now.errors found).unknown rel₀ = none) (called : Called V D world σ args as₀)
    (handed : HandedOn V world σ args as' (fun ω l => K ω (K' ω l)) args₂ σ₂)
    (inOrder : StackInOrder V query terms uses
      ⟨found, (j, .inr ⟨.inl (.atom (.call rel₀ args)) :: goals, σ⟩) :: rest, raised⟩) :
    ((onStack S now others shows).watch (shownAs look)).Saves (n + n' + 1)
        ⟨found, (j, .inr ⟨.inl (.atom (.call rel₀ args)) :: goals, σ⟩) :: rest, raised⟩
        ⟨found, answerOn j (b || b') ⟨.inl (.atom (.call rel args₂)) :: goals, σ₂⟩
          ⟨.inl .fail :: goals, σ⟩ ++ rest, raised⟩ ∧
      StackInOrder V query terms uses
        ⟨found, answerOn j (b || b') ⟨.inl (.atom (.call rel args₂)) :: goals, σ₂⟩
          ⟨.inl .fail :: goals, σ⟩ ++ rest, raised⟩ := by
  obtain ⟨stacked, here, x, apart, looks, tidy⟩ := inOrder
  obtain ⟨u, goals₀, rest₀, rfl, -, -⟩ := looks_like_call looks
  have nested : (prologAmong S now others shows).Nests
      (OtherGoals.usesOfBoth (fun _ => Pending.uses) uses) :=
    nests.language fun _ => prologLanguage_nests _
  have first := tidy u _ (List.mem_cons_self ..)
  have mine := here j _ (List.mem_cons_self ..)
  have besides : ∀ v b, (v, .inr b) ∈ rest₀ → BranchInOrder V query terms b := fun v b member =>
    tidy v b (List.mem_cons_of_mem _ member)
  have closed : ∀ {S T : Type} (g : S → T),
      rename (B := EitherForm (Pending (Atom Rel Op Term)) O) g (.inl .fail) = .inl .fail :=
    fun _ => rfl
  have plain : ∀ {S T : Type} (g : S → T),
      ([.inl (.atom (.call rel args₂))] : List (EitherForm (Pending (Atom Rel Op Term)) O S)).map
        (rename g) = [.inl (.atom (.call rel args₂))] := fun _ => rfl
  have fits : ∀ {i : ℕ} {s : Height} {tail : List (Use Height)},
      Nested i (.cut s :: tail) → Nested i tail :=
    fun {_} {s} {tail} h => Nested.later (uses := [.cut s]) (rest := tail) h
  obtain ⟨apart', stacked', looks'⟩ := goals_look (f := fun _ => .inl .fail)
    (J := fun _ _ => [.inl (.atom (.call rel args₂))]) closed (fun g _ => plain g)
      nested (fun _ => rfl) fits (b || b') σ₂ apart stacked looks
  refine ⟨GoalLanguage.goals_on_a_stack (f := fun _ => .inl .fail)
    (J := fun _ _ => [.inl (.atom (.call rel args₂))]) closed (fun g _ => plain g)
    (prologAmong_natural S now others shows) nested nests.questions (fun _ => rfl) fits look
      apart stacked looks (loops.among_any_goals any sees agree same steady looked tried turn known called
        apart handed first.asked (fun a member => written.goal_iff.mpr fun t inside =>
          ⟨rfl, first.knows a (List.mem_cons_of_mem _ member) t inside⟩)
            (fun v b member => written.related_iff.mpr (besides v b member)) raised), stacked', ?_, _,
              apart', looks', ?_⟩
  · exact all_after_answer (handed.inOrder mine) mine.fails fun v b member =>
      here v b (List.mem_cons_of_mem _ member)
  · have branches := all_after_answer (t₀ := u ++ [0]) (t₁ := u ++ [1]) (t₂ := u ++ [0])
      (waits := b || b') (goes := ⟨.inl (.atom (.call rel args₂)) :: goals₀, σ₂⟩)
      (handed.inOrder first) first.fails besides
    cases h : b || b' <;> rw [h] at branches <;> exact branches

/-- **A loop that is still going on has not got through more than the search has to do.** Several turns
have come to a call, and the evaluation of this call has begun. -/
theorem Loops.still_on_a_stack (any : ∀ k, Fin k → V.Value)
    (nests : others.Nests (fun _ => Pending.uses) uses)
    (steady : ∀ found', found <+: found' → (now.errors found').prim = (now.errors found).prim ∧
      (now.errors found').test = (now.errors found).test)
    (looked : now.Looked V D world tries found) (tried : tries.now rel₀ as₀ rules₀)
    (loops : Loops V D (now.errors found) tries d rules₀ as₀ m n b rules as K) {c : Bool}
    (begun : Begun V D (now.errors found) tries c m' n' (.clauses rules as))
    (known : (now.errors found).unknown rel₀ = none) (called : Called V D world σ args as₀)
    (inOrder : StackInOrder V query terms uses
      ⟨found, (j, .inr ⟨.inl (.atom (.call rel₀ args)) :: goals, σ⟩) :: rest, raised⟩) :
    ((onStack S now others shows).watch (shownAs look)).Still (n + n' + 1)
      ⟨found, (j, .inr ⟨.inl (.atom (.call rel₀ args)) :: goals, σ⟩) :: rest, raised⟩ := by
  obtain ⟨stacked, -, x, apart, looks, -⟩ := inOrder
  obtain ⟨u, goals₀, rest₀, rfl, -, -⟩ := looks_like_call looks
  have natural := prologAmong_natural S now others shows
  have nested : (prologAmong S now others shows).Nests
      (OtherGoals.usesOfBoth (fun _ => Pending.uses) uses) :=
    nests.language fun _ => prologLanguage_nests _
  have does := now.does (S := S) steady looked
  obtain ⟨k, e, enough, steps⟩ : ∃ k e, n + n' + 1 ≤ k ∧
      Goes (now.atomics S found) u k [(u, .inr ⟨[.atom (.call rel₀ args)], σ⟩)] e := by
    cases loops with
    | start =>
        obtain ⟨k, e, enough, steps⟩ := begun.steps does tried known called u
        exact ⟨k, e, by omega, steps⟩
    | turn loops₁ turn₁ known₁ tried₁ =>
        obtain ⟨args₁, σ₁, w, left, handed, comes⟩ :=
          loops₁.comes_by_call any does turn₁ known tried called u
        have called₁ := handed.called called fun ω inside l meets =>
          loops₁.meets any ω inside _ (turn₁.meets any ω inside l meets)
        obtain ⟨k₁, enough₁, goes₁⟩ := comes.steps
        obtain ⟨k₂, e, enough₂, goes₂⟩ := begun.steps does tried₁ known₁ called₁ w
        have more := goes₂.within comes.beside.above [] fun e member =>
          (comes.beside.apart e member).1
        rw [continued_nil] at more
        exact ⟨k₁ + k₂, _, by omega, goes₁.trans more⟩
  have ran := steps.asked (others.part (parts := fun found => moment (now.atomics S found))
    (f := shows) (answer := shows) (fun _ _ _ _ => rfl) found) goals₀ (apart_cons.mp apart).1 raised
  have still : ((askingTree (others.questions.agenda Store)
      (prologAmong S now others shows).rules).watch (shownAs look)).Still (n + n' + 1)
        ⟨found, (u, .inr ⟨.inl (.atom (.call rel₀ args)) :: goals₀, σ⟩) :: rest₀, raised⟩ :=
    ⟨k, _, enough, (Machine.watch_run ..).trans ran, rfl⟩
  exact still.between
    (GoalLanguage.asking_on_heights natural nested nests.questions look apart stacked looks).2

end Among

/-! ## The whole search -/

section Whole

variable {Term Store Rel Op ε ω ω' : Type} [DecidableEq Rel] {L : TemplateLanguage Term}
  {S : StoreAlgebra Term Store Op} {X : ExactStore S} (V : TermValues L X) {query : List Term}
  {O : Type → Type} [Scoped O] {Same : (Term → Term → Prop) → ∀ T : Type, O T → O T → Prop}
  {terms : ∀ T : Type, O T → List Term} {uses : ∀ T : Type, O T → List (Use T)}
  (now : Present L Store Rel Op ε ω) {others : OtherGoals (Pending (Atom Rel Op Term)) O Store ω ε}
  {shows : Store → ω} {A : ω → ω → Prop} {look : ω → ω'}

/-- **What may come of a loop at a state of the search on a stack**, and how long it may take. Until the
moment `i` it has copied `copied i`; the rest of its time was used for its turns, and for the evaluation
of the call to which it has come, of which one unit of work takes at most `rate` units of time. The first
turns may be none: then this is an evaluation as in `EvaluationAmong`. -/
inductive PieceAmong (rate bound : ℕ) :
    Progress ℕ ω (Agenda (EitherForm (Pending (Atom Rel Op Term)) O) Store Height) ε →
      Attempt (Progress ℕ ω (Agenda (EitherForm (Pending (Atom Rel Op Term)) O) Store Height) ε) →
        Prop
  /-- **It hands over what it has**, between two turns. The call to which it has come takes the place of
  the first one. If the mark is set, a goal that fails stands below it. -/
  | part {k : ℕ} {tries : ClausesTried Rel (Fin k → V.Value) V}
      {rules₀ rules : List (Rule L (Text L Rel Op))} {found : List ω} {rel₀ rel : Rel}
      {args args' : List Term} {σ σ' : Store} {parts : Fin k → Term} {places : List (Option (L.Tmpl k))}
      {as as' : Pattern (Fin k → V.Value) V.Value} {K K' : (Fin k → V.Value) → List V.Value → List V.Value}
      {j : ℕ} {goals : List (EitherForm (Pending (Atom Rel Op Term)) O Height)}
      {rest : List (ℕ × (ω ⊕ Agenda (EitherForm (Pending (Atom Rel Op Term)) O) Store Height))}
      {raised : Option ε} {d : Demand} {b b' : Bool} {m m' n n' saved : ℕ} {work : ℕ∞}
      {copied : ℕ → ℕ} :
      EvaluableAmong V now bound tries found rel₀ args σ parts places rules₀ →
      Loops V Set.univ (now.errors found) tries d rules₀ (patternOf V places) m n b rules as K →
      Turns V Set.univ (now.errors found) tries d rel as' m' n' b' rules as K' →
      HandedOn V (fun v i => V.value v (parts i)) σ args as' (fun ω l => K ω (K' ω l)) args' σ' →
      saved ≤ n + n' + 1 → (∀ i : ℕ, i ≤ work → i ≤ rate * (m + m') + copied (i + 1)) →
      PieceAmong rate bound
        ⟨found, (j, .inr ⟨.inl (.atom (.call rel₀ args)) :: goals, σ⟩) :: rest, raised⟩
        ⟨work, copied, some (⟨found, answerOn j (b || b') ⟨.inl (.atom (.call rel args')) :: goals, σ'⟩
          ⟨.inl .fail :: goals, σ⟩ ++ rest, raised⟩, saved)⟩
  /-- It has come to its end, and has found the only answer. The store `σ'` says that the arguments have
  the values that the turns make of what the last call has returned. -/
  | only {k : ℕ} {tries : ClausesTried Rel (Fin k → V.Value) V}
      {rules₀ rules : List (Rule L (Text L Rel Op))} {found : List ω} {rel₀ : Rel}
      {args : List Term} {σ σ' : Store} {parts : Fin k → Term} {places : List (Option (L.Tmpl k))}
      {as : Pattern (Fin k → V.Value) V.Value} {K : (Fin k → V.Value) → List V.Value → List V.Value}
      {out : List ((Fin k → V.Value) → V.Value)} {j : ℕ}
      {goals : List (EitherForm (Pending (Atom Rel Op Term)) O Height)}
      {rest : List (ℕ × (ω ⊕ Agenda (EitherForm (Pending (Atom Rel Op Term)) O) Store Height))}
      {raised : Option ε} {c b b' : Bool} {m m' n n' saved : ℕ} {work : ℕ∞} {copied : ℕ → ℕ} :
      EvaluableAmong V now bound tries found rel₀ args σ parts places rules₀ →
      Loops V Set.univ (now.errors found) tries .only rules₀ (patternOf V places) m n b rules as K →
      Evaluates V Set.univ (now.errors found) tries c m' n' b' (.clauses .only rules as (some out)) →
      V.Says σ (Fin.elim0 : Fin 0 → Term) (fun v _ => args.map (V.value v) =
        K (fun i => V.value v (parts i)) (out.map fun x => x fun i => V.value v (parts i))) σ' →
      saved ≤ n + n' + 1 → (∀ i : ℕ, i ≤ work → i ≤ rate * (m + m') + copied (i + 1)) →
      PieceAmong rate bound
        ⟨found, (j, .inr ⟨.inl (.atom (.call rel₀ args)) :: goals, σ⟩) :: rest, raised⟩
        ⟨work, copied, some (⟨found, answerOn j (b' || b) ⟨goals, σ'⟩ ⟨.inl .fail :: goals, σ⟩ ++ rest,
          raised⟩, saved)⟩
  /-- It has found the first answer, and a commitment to a scope that holds the call comes next. It is
  made. -/
  | first {k : ℕ} {tries : ClausesTried Rel (Fin k → V.Value) V}
      {rules₀ rules : List (Rule L (Text L Rel Op))} {found : List ω} {rel₀ : Rel}
      {args : List Term} {σ σ' : Store} {parts : Fin k → Term} {places : List (Option (L.Tmpl k))}
      {as : Pattern (Fin k → V.Value) V.Value} {K : (Fin k → V.Value) → List V.Value → List V.Value}
      {out : List ((Fin k → V.Value) → V.Value)} {j : ℕ} {s : Height}
      {goals : List (EitherForm (Pending (Atom Rel Op Term)) O Height)}
      {rest : List (ℕ × (ω ⊕ Agenda (EitherForm (Pending (Atom Rel Op Term)) O) Store Height))}
      {raised : Option ε} {c b b' : Bool} {m m' n n' saved : ℕ} {work : ℕ∞} {copied : ℕ → ℕ} :
      EvaluableAmong V now bound tries found rel₀ args σ parts places rules₀ →
      heights.covers s j = true →
      Loops V Set.univ (now.errors found) tries .first rules₀ (patternOf V places) m n b rules as K →
      Evaluates V Set.univ (now.errors found) tries c m' n' b' (.clauses .first rules as (some out)) →
      V.Says σ (Fin.elim0 : Fin 0 → Term) (fun v _ => args.map (V.value v) =
        K (fun i => V.value v (parts i)) (out.map fun x => x fun i => V.value v (parts i))) σ' →
      saved ≤ n + n' + 1 → (∀ i : ℕ, i ≤ work → i ≤ rate * (m + m') + copied (i + 1)) →
      PieceAmong rate bound
        ⟨found, (j, .inr ⟨.inl (.atom (.call rel₀ args)) :: .inl (.commit s) :: goals, σ⟩) :: rest,
          raised⟩
        ⟨work, copied, some (⟨found, (heights.kept j s, .inr ⟨goals, σ'⟩) ::
          rest.filter fun e => !heights.covers s e.1, raised⟩, saved)⟩
  /-- It has found that there is no answer. -/
  | none {k : ℕ} {tries : ClausesTried Rel (Fin k → V.Value) V}
      {rules₀ rules : List (Rule L (Text L Rel Op))} {found : List ω} {rel₀ : Rel}
      {args : List Term} {σ : Store} {parts : Fin k → Term} {places : List (Option (L.Tmpl k))}
      {as : Pattern (Fin k → V.Value) V.Value} {K : (Fin k → V.Value) → List V.Value → List V.Value}
      {j : ℕ} {goals : List (EitherForm (Pending (Atom Rel Op Term)) O Height)}
      {rest : List (ℕ × (ω ⊕ Agenda (EitherForm (Pending (Atom Rel Op Term)) O) Store Height))}
      {raised : Option ε} {c b b' : Bool} {d : Demand} {m m' n n' saved : ℕ} {work : ℕ∞}
      {copied : ℕ → ℕ} :
      EvaluableAmong V now bound tries found rel₀ args σ parts places rules₀ →
      Loops V Set.univ (now.errors found) tries d rules₀ (patternOf V places) m n b rules as K →
      Evaluates V Set.univ (now.errors found) tries c m' n' b' (.clauses d rules as .none) →
      saved ≤ n + n' + 1 → (∀ i : ℕ, i ≤ work → i ≤ rate * (m + m') + copied (i + 1)) →
      PieceAmong rate bound
        ⟨found, (j, .inr ⟨.inl (.atom (.call rel₀ args)) :: goals, σ⟩) :: rest, raised⟩
        ⟨work, copied, some (⟨found, rest, raised⟩, saved)⟩
  /-- Nothing: it declines, or it is interrupted, or it goes on for ever. At every moment of it some turns
  have come to a call, and the evaluation of this call has begun. -/
  | lost {k : ℕ} {tries : ClausesTried Rel (Fin k → V.Value) V}
      {rules₀ : List (Rule L (Text L Rel Op))} {found : List ω} {rel₀ : Rel} {args : List Term}
      {σ : Store} {parts : Fin k → Term} {places : List (Option (L.Tmpl k))} {j : ℕ}
      {goals : List (EitherForm (Pending (Atom Rel Op Term)) O Height)}
      {rest : List (ℕ × (ω ⊕ Agenda (EitherForm (Pending (Atom Rel Op Term)) O) Store Height))}
      {raised : Option ε} {work : ℕ∞} {copied : ℕ → ℕ} :
      EvaluableAmong V now bound tries found rel₀ args σ parts places rules₀ →
      (∀ i : ℕ, i < work → ∃ (d : Demand) (c b : Bool) (m m' n n' : ℕ)
        (rules : List (Rule L (Text L Rel Op))) (as : Pattern (Fin k → V.Value) V.Value)
        (K : (Fin k → V.Value) → List V.Value → List V.Value),
          Loops V Set.univ (now.errors found) tries d rules₀ (patternOf V places) m n b rules as K ∧
            Begun V Set.univ (now.errors found) tries c m' n' (.clauses rules as) ∧
              i ≤ rate * (m + m') + copied (i + 1)) →
      PieceAmong rate bound
        ⟨found, (j, .inr ⟨.inl (.atom (.call rel₀ args)) :: goals, σ⟩) :: rest, raised⟩
        ⟨work, copied, .none⟩
  /-- It has not even begun. This may happen anywhere. -/
  | refused {y : Progress ℕ ω (Agenda (EitherForm (Pending (Atom Rel Op Term)) O) Store Height) ε}
      {work : ℕ∞} {copied : ℕ → ℕ} :
      (∀ i : ℕ, i < work → i < copied (i + 1)) → PieceAmong rate bound y ⟨work, copied, .none⟩

variable {V now} {rate bound : ℕ} {T : Tariff}

/-- **A loop is an attempt that is right**, at every state that is in order: whether it comes to its end,
hands over on the way, or is lost. -/
theorem PieceAmong.right (any : ∀ k, Fin k → V.Value)
    (sees : SeesValuesAmong now others shows V query A Same)
    (agree : ∀ o o', A o o' → look o = look o') (same : ∀ o, A o o) (written : TermsWritten Same terms)
    (nests : others.Nests (fun _ => Pending.uses) uses) (enough : rate * (bound + 1) < T.pace)
    {y : Progress ℕ ω (Agenda (EitherForm (Pending (Atom Rel Op Term)) O) Store Height) ε}
    {t : Attempt (Progress ℕ ω (Agenda (EitherForm (Pending (Atom Rel Op Term)) O) Store Height) ε)}
    (piece : PieceAmong (S := S) V now rate bound y t) (inOrder : StackInOrder V query terms uses y) :
    t.Right ((onStack S now others shows).watch (shownAs look)) T (fun _ a x => a = x)
      (StackInOrder V query terms uses) y := by
  cases piece with
  | part here loops turn handed earned time =>
      obtain ⟨saves, later⟩ := loops.on_a_stack any sees agree same written nests here.steady here.looked
        here.tried turn here.known here.read.called handed inOrder
      exact found_is_right enough later saves (loops.piece_work here.bounded turn here.tried) earned time
  | only here loops callee told earned time =>
      obtain ⟨out₀, values, m₂, b₂, -, marks, eval⟩ := loops.evaluates any callee.more
      obtain rfl := marks rfl
      obtain ⟨saves, later⟩ := eval.only_on_a_stack sees agree same written nests here.steady
        here.looked here.tried here.known here.read.called
          (told.iff fun v _ _ => by rw [values _ (Set.mem_univ _)]) inOrder
      exact found_is_right enough later saves (loops.whole_work here.bounded here.tried callee.begun)
        earned time
  | first here within loops callee told earned time =>
      obtain ⟨out₀, values, m₂, b₂, -, -, eval⟩ := loops.evaluates any callee.more
      obtain ⟨saves, later⟩ := eval.first_on_a_stack sees agree same written nests within here.steady
        here.looked here.tried here.known here.read.called
          (told.iff fun v _ _ => by rw [values _ (Set.mem_univ _)]) inOrder
      exact found_is_right enough later (saves.fewer (Nat.le_succ _))
        (loops.whole_work here.bounded here.tried callee.begun) earned time
  | none here loops callee earned time =>
      obtain ⟨m₂, n₂, b₂, -, more, eval⟩ := loops.fails callee.more
      obtain ⟨saves, later⟩ := eval.none_on_a_stack (look := look) nests here.steady here.looked
        here.tried here.known here.read.called inOrder
      exact found_is_right enough later (saves.fewer (by omega))
        (loops.whole_work here.bounded here.tried callee.begun) earned time
  | lost here time =>
      refine lost_is_right enough fun i more => ?_
      obtain ⟨d, c, b, m, m', n, n', rules, as, K, loops, begun, le⟩ := time i more
      exact ⟨m + m', n + n', loops.still_on_a_stack any nests here.steady here.looked here.tried begun
        here.known here.read.called inOrder, loops.whole_work here.bounded here.tried begun, le⟩
  | refused time => exact refused_is_right time

variable {N : Type} {allowed : N → ℤ → ℕ → Bool}
  {plan : N → Progress ℕ ω (Agenda (EitherForm (Pending (Atom Rel Op Term)) O) Store Height) ε →
    Option (Attempt (Progress ℕ ω (Agenda (EitherForm (Pending (Atom Rel Op Term)) O) Store
      Height) ε))}
  {learn : N → WithAccount (Progress ℕ ω (Agenda (EitherForm (Pending (Atom Rel Op Term)) O) Store
      Height) ε) → WithAccount (Progress ℕ ω (Agenda (EitherForm (Pending (Atom Rel Op Term)) O)
        Store Height) ε) → N}

/-- **Calls may be evaluated in pieces, beside a search with any other goals, on credit.** The same is
shown in the same order and number, and the end is the same. The search with pieces is not slower than by
the factor `pace + share + step` and by what the account holds in the beginning. -/
theorem pieces_among_any_goals (any : ∀ k, Fin k → V.Value)
    (sees : SeesValuesAmong now others shows V query A Same)
    (agree : ∀ o o', A o o' → look o = look o') (same : ∀ o, A o o) (written : TermsWritten Same terms)
    (nests : others.Nests (fun _ => Pending.uses) uses) (positive : 0 < T.step)
    (holds : ∀ {n b c}, allowed n b c = true → (c : ℤ) ≤ b)
    (enough : rate * (bound + 1) < T.pace)
    (right : ∀ {n y t}, StackInOrder V query terms uses y → plan n y = some t →
      PieceAmong (S := S) V now rate bound y t) :
    Simulates (stackEvaluating S now others shows look T allowed plan learn)
      ((onStack S now others shows).watch (shownAs look)) T.factor fun k z y =>
        (StackInOrder V query terms uses z.1.place ∧ z.1.Follows (plan z.2)) ∧
          Covers ((onStack S now others shows).watch (shownAs look)) T 1 (fun _ a x => a = x) k z.1
            y :=
  remembering_simulates_self (asking_onward_map look)
    (fun _ _ inOrder one => stack_keeps sees same written nests inOrder one) positive holds
      fun inOrder planned =>
        (right inOrder planned).right any sees agree same written nests enough inOrder

variable {b₀ : Agenda (EitherForm (Pending (Atom Rel Op Term)) O) Store Unit}

/-- **Every query may be asked with its calls evaluated in pieces or without**, whatever its other goals
do and whatever they ask. `b` is what the account holds in the beginning, and `n₀` what is remembered
then. -/
theorem query_in_pieces (any : ∀ k, Fin k → V.Value)
    (sees : SeesValuesAmong now others shows V query A Same)
    (agree : ∀ o o', A o o' → look o = look o') (same : ∀ o, A o o) (written : TermsWritten Same terms)
    (nests : others.Nests (fun _ => Pending.uses) uses) (positive : 0 < T.step)
    (holds : ∀ {n b c}, allowed n b c = true → (c : ℤ) ≤ b)
    (enough : rate * (bound + 1) < T.pace)
    (right : ∀ {n y t}, StackInOrder V query terms uses y → plan n y = some t →
      PieceAmong (S := S) V now rate bound y t)
    (start : BranchInOrder V query terms b₀) (n₀ : N) (b : ℕ) :
    GoesOnFor (stackEvaluating S now others shows look T allowed plan learn)
      ((onStack S now others shows).watch (shownAs look)) T.factor b
        (⟨fromBottom b₀, 0, 0, b⟩, n₀) (fromBottom b₀) :=
  (pieces_among_any_goals any sees agree same written nests positive holds enough right).goesOnFor
    ⟨⟨fromBottom_inOrder now shows nests written start, .inl rfl⟩, Covers.start (κ := 0) rfl b⟩

/-- **In time**: if the search alone ends after `m` steps, the search with pieces ends after at most
`b + (pace + share + step) * m` units of time, having shown the same, with the same error if there is
one. -/
theorem query_in_pieces_ends (any : ∀ k, Fin k → V.Value)
    (sees : SeesValuesAmong now others shows V query A Same)
    (agree : ∀ o o', A o o' → look o = look o') (same : ∀ o, A o o) (written : TermsWritten Same terms)
    (nests : others.Nests (fun _ => Pending.uses) uses) (positive : 0 < T.step)
    (holds : ∀ {n b c}, allowed n b c = true → (c : ℤ) ≤ b)
    (enough : rate * (bound + 1) < T.pace)
    (right : ∀ {n y t}, StackInOrder V query terms uses y → plan n y = some t →
      PieceAmong (S := S) V now rate bound y t)
    (start : BranchInOrder V query terms b₀) (n₀ : N) (b : ℕ) {m : ℕ}
    {y : Progress ℕ ω (Agenda (EitherForm (Pending (Atom Rel Op Term)) O) Store Height) ε}
    (ran : (onStack S now others shows).run m (fromBottom b₀) = some y)
    (stopped : (onStack S now others shows).next y = none) :
    ∃ n ≤ b + T.factor * m, ∃ z,
      (stackEvaluating S now others shows look T allowed plan learn).run n
          (⟨fromBottom b₀, 0, 0, b⟩, n₀) = some z ∧
        (stackEvaluating S now others shows look T allowed plan learn).next z = none ∧
          z.1.place.found.map look = y.found.map look ∧ z.1.place.raised = y.raised := by
  obtain ⟨n, inTime, z, ranZ, stoppedZ, shown⟩ := (query_in_pieces (learn := learn) any sees agree same
    written nests positive holds enough right start n₀ b).ends_within
      ((Machine.watch_run ..).trans ran) stopped
  exact ⟨n, inTime, z, ranZ, stoppedZ, (Prod.mk.inj shown).1, (Prod.mk.inj shown).2⟩

/-- **Everything is shown in time**, whether the search ever ends or not. -/
theorem query_in_pieces_shows (any : ∀ k, Fin k → V.Value)
    (sees : SeesValuesAmong now others shows V query A Same)
    (agree : ∀ o o', A o o' → look o = look o') (same : ∀ o, A o o) (written : TermsWritten Same terms)
    (nests : others.Nests (fun _ => Pending.uses) uses) (positive : 0 < T.step)
    (holds : ∀ {n b c}, allowed n b c = true → (c : ℤ) ≤ b)
    (enough : rate * (bound + 1) < T.pace)
    (right : ∀ {n y t}, StackInOrder V query terms uses y → plan n y = some t →
      PieceAmong (S := S) V now rate bound y t)
    (start : BranchInOrder V query terms b₀) (n₀ : N) (b : ℕ) {m : ℕ}
    {y : Progress ℕ ω (Agenda (EitherForm (Pending (Atom Rel Op Term)) O) Store Height) ε}
    (ran : (onStack S now others shows).run m (fromBottom b₀) = some y) :
    ∃ n ≤ b + T.factor * m, ∃ z,
      (stackEvaluating S now others shows look T allowed plan learn).run n
          (⟨fromBottom b₀, 0, 0, b⟩, n₀) = some z ∧
        y.found.map look <+: z.1.place.found.map look :=
  (query_in_pieces (learn := learn) any sees agree same written nests positive holds enough right start
    n₀ b).sees_within ((Nat.zero_le _).trans_lt (enough.trans_le T.pace_le))
      (asking_answers_last_map look (y.found.map look)) ((Machine.watch_run ..).trans ran)
        List.prefix_rfl

end Whole

end ISOProlog.ClausesWithControl

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

/-! ## Axioms -/

section Axioms

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

#print axioms ISOProlog.ClausesWithControl.HandedOn.sameValues
#print axioms ISOProlog.ClausesWithControl.HandedOn.called
#print axioms ISOProlog.ClausesWithControl.Loops.comes_by
#print axioms ISOProlog.ClausesWithControl.hands_over_with
#print axioms ISOProlog.ClausesWithControl.hands_over
#print axioms ISOProlog.ClausesWithControl.Loops.among_any_goals
#print axioms ISOProlog.ClausesWithControl.Loops.on_a_stack
#print axioms ISOProlog.ClausesWithControl.Loops.still_on_a_stack
#print axioms ISOProlog.ClausesWithControl.PieceAmong.right
#print axioms ISOProlog.ClausesWithControl.pieces_among_any_goals
#print axioms ISOProlog.ClausesWithControl.query_in_pieces
#print axioms ISOProlog.ClausesWithControl.query_in_pieces_ends
#print axioms ISOProlog.ClausesWithControl.query_in_pieces_shows

end Axioms
