module

public import Mettapedia.GSLT.Coordination.InteractionLaws.WaitingRules

/-!
# Whether the transform or the atom comes first

A program leaves a waiting transform and adds an atom, in this order or in the other. Transforms fire between its acts
and after them. Does the order matter?

* **It doesn't matter for what can happen**, if no transform asks for an absence and the program is told nothing
  (`puts_iff_run`, `puts_perm`). What can happen while a program puts things into the store one after another is what
  can happen when all of them are there at once: the same firings, with what each takes and makes, and the same end. So
  a waiting transform and an atom may be put in either order (`transform_or_atom_first`), whatever else is there and
  whoever else fires.
* **It matters for who wins** where everything fires as early as it can. All that happens there can happen
  (`Eagerly.puts`), so what can never happen doesn't happen there either. But of two that want one ticket that one gets
  it which has all it needs when the ticket comes (`Controls.the_ticket`), and a transform that fires once and takes no
  atom sees the atom that came first (`Controls.the_first_seen`).
* **It matters for a program that is told whether its transform has fired** (`told_the_order`). If the transform can
  fire with the atom and not without it, the program hears "fired" in one order and "waits" in the other, and nothing
  that happens later takes that back.
* **It doesn't matter for a program that waits for the answer.** That program puts the rest of itself into what the
  transform makes, and is then a program that is told nothing (`Controls.rest_has_the_answer`).
* **A transform that asks for an absence asks about a moment** (`Controls.absence_tells_the_order`). It can say "no
  letter" before the letter and not after it. This belongs to the question and not to the way in which the transform is
  left.

So a form that leaves a transform and goes on answers the same whether or not the transform could fire at once, and a
form that has an answer waits for it. It is so for processes beside each other: `P | Q` has no answer of `P` for `Q`,
and a receiver has the rest of the program as its body (R. Milner, *Communicating and Mobile Systems: the π-Calculus*,
1999).

These are laws of the model. That an engine keeps them is a question about its code.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Coordination.InteractionLaws.BeforeOrAfter

open Interaction
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Equivalence (Rule)
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Equivalence.Agents

universe u v

section Programs

variable {Thing : Type v} [DecidableEq Thing] {rules : Rule Thing → Prop}

/-- What can happen while a program puts the things `xs` into the store, one after another: before each of them and
after the last there are any number of firings. The program is told nothing, so what it puts depends on nothing. -/
inductive Puts (rules : Rule Thing → Prop) :
    Multiset Thing → List Thing → List (Rule Thing) → Multiset Thing → Prop
  | rest {s t : Multiset Thing} {steps : List (Rule Thing)} :
      (ofRules rules).Run s steps t → Puts rules s [] steps t
  | put {s u t : Multiset Thing} {x : Thing} {xs : List Thing} {before after : List (Rule Thing)} :
      (ofRules rules).Run s before u → Puts rules (x ::ₘ u) xs after t → Puts rules s (x :: xs) (before ++ after) t

/-- **Firings go on beside more things** if none asks for an absence, and leave the others as they are. -/
theorem run_beside (positive : ∀ ρ, rules ρ → ρ.Positive) {s t : Multiset Thing} {steps : List (Rule Thing)}
    (run : (ofRules rules).Run s steps t) (more : Multiset Thing) :
    (ofRules rules).Run (s + more) steps (t + more) := by
  induction run with
  | nil s => exact .nil _
  | @cons s m t ρ steps step _ ih =>
      obtain ⟨rule, enabled, rfl⟩ := step
      refine .cons ⟨rule, ?_, ?_⟩ ih
      · exact (Rule.enabled_iff_of_positive (positive ρ rule) _).mpr
          (enabled.1.trans (Multiset.le_add_right _ _))
      · ext x
        have there := Multiset.le_iff_count.mp ((Rule.take_le_redex ρ).trans enabled.1) x
        simp only [Rule.result, Multiset.count_add, Multiset.count_sub]
        omega

/-- **Putting things in one after another is putting them in at once**: the same firings can happen, and lead to the
same end. -/
theorem puts_iff_run (positive : ∀ ρ, rules ρ → ρ.Positive) {s t : Multiset Thing} {xs : List Thing}
    {steps : List (Rule Thing)} : Puts rules s xs steps t ↔ (ofRules rules).Run (s + xs) steps t := by
  constructor
  · intro puts
    induction puts with
    | rest run => simpa using run
    | @put s u t x xs before after run _ ih =>
        refine Run.append_iff.mpr ⟨u + (x :: xs : List Thing), run_beside positive run _, ?_⟩
        have same : u + ((x :: xs : List Thing) : Multiset Thing) = x ::ₘ u + (xs : Multiset Thing) := by
          rw [← Multiset.cons_coe, Multiset.add_cons, Multiset.cons_add]
        rw [same]
        exact ih
  · intro run
    induction xs generalizing s with
    | nil => exact .rest (by simpa using run)
    | cons x xs ih =>
        have same : s + ((x :: xs : List Thing) : Multiset Thing) = x ::ₘ s + (xs : Multiset Thing) := by
          rw [← Multiset.cons_coe, Multiset.add_cons, Multiset.cons_add]
        rw [same] at run
        exact Puts.put (before := []) (.nil s) (ih run)

/-- **The order doesn't matter.** Whatever fires in between and afterwards, in one order the same can happen as in the
other. -/
theorem puts_perm (positive : ∀ ρ, rules ρ → ρ.Positive) {s t : Multiset Thing} {xs ys : List Thing}
    (same : xs.Perm ys) {steps : List (Rule Thing)} : Puts rules s xs steps t ↔ Puts rules s ys steps t := by
  rw [puts_iff_run positive, puts_iff_run positive, Multiset.coe_eq_coe.mpr same]

/-- The same where everything fires as early as it can: the program puts in the next thing when no more firing is
possible, and that is so at the end, too. -/
inductive Eagerly (rules : Rule Thing → Prop) :
    Multiset Thing → List Thing → List (Rule Thing) → Multiset Thing → Prop
  | rest {s t : Multiset Thing} {steps : List (Rule Thing)} :
      (ofRules rules).Run s steps t → (∀ ρ u, ¬ (ofRules rules).Step t ρ u) → Eagerly rules s [] steps t
  | put {s u t : Multiset Thing} {x : Thing} {xs : List Thing} {before after : List (Rule Thing)} :
      (ofRules rules).Run s before u → (∀ ρ v, ¬ (ofRules rules).Step u ρ v) → Eagerly rules (x ::ₘ u) xs after t →
        Eagerly rules s (x :: xs) (before ++ after) t

/-- **What happens there can happen.** So whatever is so in all that can happen is so there. -/
theorem Eagerly.puts {s t : Multiset Thing} {xs : List Thing} {steps : List (Rule Thing)}
    (eagerly : Eagerly rules s xs steps t) : Puts rules s xs steps t := by
  induction eagerly with
  | rest run _ => exact .rest run
  | put run _ _ ih => exact .put run ih

/-- What a program is told that puts in the thing `x` and hears whether one of the firings `mine` could go at once. If
it can, it goes, and otherwise `x` is left. -/
inductive Hears (rules mine : Rule Thing → Prop) (x : Thing) : Multiset Thing → Bool → Multiset Thing → Prop
  | fired {s t : Multiset Thing} {ρ : Rule Thing} :
      mine ρ → (ofRules rules).Step (x ::ₘ s) ρ t → Hears rules mine x s true t
  | waits {s : Multiset Thing} :
      (∀ ρ t, mine ρ → ¬ (ofRules rules).Step (x ::ₘ s) ρ t) → Hears rules mine x s false (x ::ₘ s)

/-- **Who is told whether the transform has fired can tell the order.** The transform `x` can fire beside the atom `d`
and can't without it. Then the program hears `false` if it leaves the transform first, and `true` if the atom was there
before. -/
theorem told_the_order {mine : Rule Thing → Prop} {x d : Thing} {s : Multiset Thing}
    (without : ∀ ρ t, mine ρ → ¬ (ofRules rules).Step (x ::ₘ s) ρ t)
    (beside : ∃ ρ t, mine ρ ∧ (ofRules rules).Step (x ::ₘ d ::ₘ s) ρ t) :
    (∀ heard t, Hears rules mine x s heard t → heard = false) ∧
      ∀ heard t, Hears rules mine x (d ::ₘ s) heard t → heard = true := by
  constructor
  · intro heard t hears
    cases hears with
    | fired is step => exact absurd step (without _ _ is)
    | waits _ => rfl
  · intro heard t hears
    cases hears with
    | fired _ _ => rfl
    | waits none =>
        obtain ⟨ρ, t, is, step⟩ := beside
        exact absurd step (none ρ t is)

end Programs

/-! ## Waiting transforms -/

section Waiting

variable {D : Type v} {T : Type u} {rows : T → Rule (Lbl D T) → Prop}

/-- A firing of an `await`, a `whenever` or a `choose` asks for no absence if its transforms ask for none. -/
theorem fires_positive (positive : ∀ t r, rows t r → r.Positive) {ρ : Rule (Lbl D T)} (fires : Fires rows ρ) :
    ρ.Positive := by
  cases fires with
  | await row => exact fun x => positive _ _ row x
  | whenever row => exact fun x => positive _ _ row x
  | choose _ row => exact fun x => positive _ _ row x

variable [DecidableEq D] [DecidableEq T]

/-- **The transform first or the atom first.** Whatever else is in the store and fires, the same can happen. -/
theorem transform_or_atom_first (positive : ∀ t r, rows t r → r.Positive) (waits : Agent T) (atom : D)
    {s t : Multiset (Lbl D T)} {steps : List (Rule (Lbl D T))} :
    Puts (Fires rows) s [.agent waits, .data atom] steps t ↔ Puts (Fires rows) s [.data atom, .agent waits] steps t :=
  puts_perm (fun _ fires => fires_positive positive fires) (List.Perm.swap _ _ _)

end Waiting

/-! ## Small programs -/

namespace Controls

/-- A letter with a number, somebody who wants one, what they do with it, somebody who asks whether there is none, and
what they say. -/
inductive Post where
  | letter (n : ℕ)
  | wants
  | goesOn (n : ℕ)
  | asks
  | none
  deriving DecidableEq

def isLetter : Post → Bool
  | .letter _ => true
  | _ => false

/-- Whoever wants a letter takes one, and the rest of the program goes on with its number. -/
def has (n : ℕ) : Rule Post := ⟨{.wants, .letter n}, 0, {.goesOn n}, fun _ => false⟩

def receives (ρ : Rule Post) : Prop := ∃ n, ρ = has n

theorem receives_positive (ρ : Rule Post) (is : receives ρ) : ρ.Positive := by
  obtain ⟨n, rfl⟩ := is
  exact fun _ => rfl

theorem has_enabled (n : ℕ) (s : Multiset Post) : (has n).Enabled ({.wants, .letter n} + s) :=
  (Rule.enabled_iff_of_positive (receives_positive _ ⟨n, rfl⟩) _).mpr (by simp [Rule.redex, has])

/-- **The rest of the program has the answer in both orders**: if nothing more can happen, it goes on with the letter,
whether that was there first or came later. -/
theorem rest_has_the_answer (n : ℕ) {xs : List Post} (both : xs.Perm [.wants, .letter n]) {steps : List (Rule Post)}
    {t : Multiset Post} (puts : Puts receives 0 xs steps t) (atRest : ∀ ρ u, ¬ (ofRules receives).Step t ρ u) :
    t = {.goesOn n} := by
  have run := (puts_iff_run receives_positive).mp ((puts_perm receives_positive both).mp puts)
  have start : (0 : Multiset Post) + ([.wants, .letter n] : List Post) = {.wants, .letter n} := by
    rw [zero_add]; rfl
  rw [start] at run
  cases run with
  | nil =>
      refine absurd ⟨⟨n, rfl⟩, ?_, rfl⟩ (atRest (has n) ((has n).result {.wants, .letter n}))
      simpa using has_enabled n 0
  | @cons _ m _ ρ steps step rest =>
      obtain ⟨⟨k, rfl⟩, enabled, rfl⟩ := step
      have there : Post.letter k ∈ ({.wants, .letter n} : Multiset Post) :=
        Multiset.mem_of_le enabled.1 (by simp [Rule.redex, has])
      have same : k = n := by simpa using there
      subst same
      have after : (has k).result {.wants, .letter k} = {.goesOn k} := by simp [Rule.result, has]
      rw [after] at rest
      cases rest with
      | nil => rfl
      | @cons _ m _ ρ steps step rest =>
          obtain ⟨⟨j, rfl⟩, enabled, _⟩ := step
          have wants : Post.wants ∈ ({.goesOn k} : Multiset Post) :=
            Multiset.mem_of_le enabled.1 (by simp [Rule.redex, has])
          simp at wants

/-- "No letter is there": it takes the question and wants every letter absent. -/
def saysNone : Rule Post := ⟨{.asks}, 0, {.none}, isLetter⟩

/-- **A question for an absence tells the order.** Asked before the letter comes it can be answered with "none", and
after it never. -/
theorem absence_tells_the_order : Puts (· = saysNone) 0 [.asks, .letter 1] [saysNone] {.letter 1, .none} ∧
    ∀ steps t, Puts (· = saysNone) 0 [.letter 1, .asks] steps t → Post.none ∉ t := by
  constructor
  · have first : (ofRules (· = saysNone)).Run {.asks} [saysNone] {.none} :=
      .cons ⟨rfl, ⟨by simp [Rule.redex, saysNone], fun x member => by simp [Rule.redex, saysNone] at member⟩, rfl⟩
        (by
          have made : saysNone.result {.asks} = {.none} := by simp [Rule.result, saysNone]
          rw [made]; exact .nil _)
    exact .put (before := []) (.nil _) (.put (before := [saysNone]) (after := []) first (.rest (.nil _)))
  · have still : ∀ {s t : Multiset Post} {steps : List (Rule Post)}, (ofRules (· = saysNone)).Run s steps t →
        (Post.asks ∈ s → Post.letter 1 ∈ s) → t = s := by
      intro s t steps run kept
      cases run with
      | nil => rfl
      | cons step _ =>
          obtain ⟨rfl, enabled, _⟩ := step
          have asked : Post.asks ∈ s := Multiset.mem_of_le enabled.1 (by simp [Rule.redex, saysNone])
          have letter : Post.letter 1 ∈ s - saysNone.redex := by
            rw [Multiset.mem_sub]
            simpa [Rule.redex, saysNone, Multiset.count_pos] using kept asked
          exact absurd (enabled.2 _ letter) (by simp [saysNone, isLetter])
    intro steps t puts
    cases puts with
    | put run puts =>
        cases still run (by simp)
        cases puts with
        | put run puts =>
            cases still run (by simp)
            cases puts with
            | rest run =>
                cases still run (by simp)
                simp

/-! ### Who wins -/

/-- A desk with one ticket. The older transform wants the ticket and a sign to go, the newer one only the ticket. A
camera takes one picture, of a guest. -/
inductive Desk where
  | ticket
  | go
  | older
  | newer
  | olderHasIt
  | newerHasIt
  | camera
  | guest (n : ℕ)
  | picture (n : ℕ)
  deriving DecidableEq

def older : Rule Desk := ⟨{.older, .ticket, .go}, 0, {.olderHasIt}, fun _ => false⟩
def newer : Rule Desk := ⟨{.newer, .ticket}, 0, {.newerHasIt}, fun _ => false⟩
def shot (n : ℕ) : Rule Desk := ⟨{.camera}, {.guest n}, {.picture n}, fun _ => false⟩

def wantTheTicket (ρ : Rule Desk) : Prop := ρ = older ∨ ρ = newer
def takesPictures (ρ : Rule Desk) : Prop := ∃ n, ρ = shot n

theorem wantTheTicket_positive (ρ : Rule Desk) (is : wantTheTicket ρ) : ρ.Positive := by
  rcases is with rfl | rfl <;> exact fun _ => rfl

theorem takesPictures_positive (ρ : Rule Desk) (is : takesPictures ρ) : ρ.Positive := by
  obtain ⟨n, rfl⟩ := is
  exact fun _ => rfl

theorem ticket_step {s t : Multiset Desk} {ρ : Rule Desk} (step : (ofRules wantTheTicket).Step s ρ t) :
    (ρ = older ∧ older.redex ≤ s ∧ t = older.result s) ∨ (ρ = newer ∧ newer.redex ≤ s ∧ t = newer.result s) := by
  obtain ⟨is, enabled, rfl⟩ := step
  rcases is with rfl | rfl
  · exact .inl ⟨rfl, enabled.1, rfl⟩
  · exact .inr ⟨rfl, enabled.1, rfl⟩

/-- Nobody has got the ticket yet and nobody can: the older one misses the ticket or the sign, the newer one the
ticket. -/
theorem no_ticket {s : Multiset Desk} (noOlder : ¬ older.redex ≤ s) (noNewer : ¬ newer.redex ≤ s) :
    ∀ ρ t, ¬ (ofRules wantTheTicket).Step s ρ t := by
  intro ρ t step
  rcases ticket_step step with ⟨_, le, _⟩ | ⟨_, le, _⟩
  · exact noOlder le
  · exact noNewer le

theorem stays {s t : Multiset Desk} {steps : List (Rule Desk)} {rules : Rule Desk → Prop}
    (none : ∀ ρ t, ¬ (ofRules rules).Step s ρ t) (run : (ofRules rules).Run s steps t) : t = s ∧ steps = [] := by
  cases run with
  | nil => exact ⟨rfl, rfl⟩
  | cons step _ => exact absurd step (none _ _)

/-- **One ticket for two takers.** Both orders have the same possibilities (`puts_perm`). But where everything fires as
early as it can, the newer transform always has the ticket if it comes before the sign, and the older one can have it if
the sign comes first. -/
theorem the_ticket :
    (∀ steps t, Eagerly wantTheTicket {.older, .newer} [.ticket, .go] steps t → t = {.go, .newerHasIt, .older}) ∧
      Eagerly wantTheTicket {.older, .newer} [.go, .ticket] [older] {.olderHasIt, .newer} := by
  constructor
  · intro steps t eagerly
    cases eagerly with
    | put run _ eagerly =>
        obtain ⟨rfl, rfl⟩ := stays (no_ticket (by decide) (by decide)) run
        cases eagerly with
        | put run done eagerly =>
            have got : ∀ {steps u}, (ofRules wantTheTicket).Run ({.ticket, .older, .newer} : Multiset Desk) steps u →
                (∀ ρ v, ¬ (ofRules wantTheTicket).Step u ρ v) → u = {.newerHasIt, .older} := by
              intro steps u run done
              cases run with
              | nil => exact absurd ⟨.inr rfl, ⟨by decide, fun _ _ => rfl⟩, rfl⟩ (done newer _)
              | cons step run =>
                  rcases ticket_step step with ⟨_, le, _⟩ | ⟨_, _, rfl⟩
                  · exact absurd le (by decide)
                  · have made : newer.result ({.ticket, .older, .newer} : Multiset Desk) = {.newerHasIt, .older} := by
                      decide
                    rw [made] at run
                    exact (stays (no_ticket (by decide) (by decide)) run).1
            obtain rfl := got run done
            cases eagerly with
            | rest run _ => exact (stays (no_ticket (by decide) (by decide)) run).1
  · have fired : (ofRules wantTheTicket).Run ({.ticket, .go, .older, .newer} : Multiset Desk) [older]
        {.olderHasIt, .newer} := by
      refine .cons ⟨.inl rfl, ⟨by decide, fun _ _ => rfl⟩, rfl⟩ ?_
      have made : older.result ({.ticket, .go, .older, .newer} : Multiset Desk) = {.olderHasIt, .newer} := by decide
      rw [made]
      exact .nil _
    exact .put (before := []) (.nil _) (no_ticket (by decide) (by decide))
      (.put (before := []) (after := [older]) (.nil _) (no_ticket (by decide) (by decide))
        (.rest fired (no_ticket (by decide) (by decide))))

/-- **A transform that fires once sees the one that came first**, though it takes no guest: where everything fires as
early as it can, the picture shows the first of two. -/
theorem the_first_seen (n k : ℕ) {steps : List (Rule Desk)} {t : Multiset Desk}
    (eagerly : Eagerly takesPictures {.camera} [.guest n, .guest k] steps t) :
    t = {.guest k, .guest n, .picture n} := by
  have need : ∀ {s : Multiset Desk} {ρ t}, (ofRules takesPictures).Step s ρ t →
      ∃ m, ρ = shot m ∧ .camera ∈ s ∧ .guest m ∈ s ∧ t = (shot m).result s := by
    rintro s ρ t ⟨⟨m, rfl⟩, enabled, rfl⟩
    exact ⟨m, rfl, Multiset.mem_of_le enabled.1 (by simp [Rule.redex, shot]),
      Multiset.mem_of_le enabled.1 (by simp [Rule.redex, shot]), rfl⟩
  have noGuest : ∀ ρ t, ¬ (ofRules takesPictures).Step ({.camera} : Multiset Desk) ρ t := by
    intro ρ t step
    obtain ⟨m, _, _, there, _⟩ := need step
    simp at there
  have noCamera : ∀ {s : Multiset Desk}, .camera ∉ s → ∀ ρ t, ¬ (ofRules takesPictures).Step s ρ t := by
    intro s none ρ t step
    obtain ⟨m, _, there, _, _⟩ := need step
    exact none there
  cases eagerly with
  | put run _ eagerly =>
      obtain ⟨rfl, rfl⟩ := stays noGuest run
      cases eagerly with
      | put run done eagerly =>
          have seen : ∀ {steps u}, (ofRules takesPictures).Run (.guest n ::ₘ {.camera}) steps u →
              (∀ ρ v, ¬ (ofRules takesPictures).Step u ρ v) → u = {.guest n, .picture n} := by
            intro steps u run done
            cases run with
            | nil =>
                refine absurd ⟨⟨n, rfl⟩, ?_, rfl⟩ (done (shot n) _)
                exact (Rule.enabled_iff_of_positive (takesPictures_positive _ ⟨n, rfl⟩) _).mpr
                  (by simp [Rule.redex, shot, ← Multiset.singleton_add, add_comm])
            | cons step run =>
                obtain ⟨m, rfl, _, there, rfl⟩ := need step
                have same : m = n := by simpa using there
                subst same
                have made : (shot m).result (.guest m ::ₘ {.camera}) = {.guest m, .picture m} := by
                  simp [Rule.result, shot, ← Multiset.singleton_add]
                rw [made] at run
                exact (stays (noCamera (by simp)) run).1
          obtain rfl := seen run done
          cases eagerly with
          | rest run _ => exact (stays (noCamera (by simp)) run).1

end Controls

#print axioms run_beside
#print axioms Eagerly.puts
#print axioms Controls.the_ticket
#print axioms Controls.the_first_seen
#print axioms puts_iff_run
#print axioms puts_perm
#print axioms told_the_order
#print axioms transform_or_atom_first
#print axioms Controls.rest_has_the_answer
#print axioms Controls.absence_tells_the_order

end Mettapedia.GSLT.Coordination.InteractionLaws.BeforeOrAfter
