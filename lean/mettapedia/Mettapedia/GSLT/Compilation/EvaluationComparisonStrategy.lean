module

public import Mettapedia.GSLT.Compilation.EvaluationComparison
public import Mettapedia.GSLT.Control.LocalStrategyRuns

/-!
# The evaluation of a derived comparison is the strategy's

`EvaluationComparison` derives a comparison of two terms from an authored theory. Its evaluation of one term reads the
strategy's local words, with frames that can be compared. `Control.LocalStrategy.Evaluates` is the meaning of a local
strategy, and the refocusing machine derived from it has exactly its runs (`LocalStrategy.machine_iff`).

* **What the comparison finds, the strategy gives** (`evaluates_of_ends`): when the comparison's evaluation of a term ends
  at a value, the strategy evaluates the term to that value.
* **And conversely** (`ends_of_evaluates`), when the strategy visits fields plainly and at most one rewrite fires at a
  root.

Both ask that the comparison finds a visited field where the strategy does (`Follows`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.EvaluationComparison.Theory

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Control.LocalStrategy (Evaluates Offers Item Word Place)
open Control.Comparison

variable {S : Theory}

/-- The strategy evaluates a term to a value, from a point of its local word. -/
abbrev Gives (S : Theory) (t : Pattern) (word : Word) (v : Pattern) : Prop :=
  ∃ events, Evaluates S.program.interface S.mode t word events v

/-- **The comparison finds a visited field where the strategy does.** -/
def Follows (S : Theory) : Prop :=
  ∀ {t : Pattern} {f : String} {mode : Option String} (rest : Word),
    .field f mode ∈ S.program.interface.word S.mode t →
    Option.Rel (fun (x : Place Pattern) (found : Pattern × Frame Pattern Key) =>
      x.child = found.1 ∧ ∀ v, x.put v = fill found.2 v) (S.program.interface.locate t f) (S.focus t f rest)

/-- What is left to do at a frame. -/
def rest (f : Frame Pattern Key) : Word := f.1.hole.elim [] Prod.snd

/-- A point of the local word of a term: what is left to do there is part of the word. -/
def OnWord (S : Theory) (t : Pattern) (word : Word) : Prop := ∀ item ∈ word, item ∈ S.program.interface.word S.mode t

/-- A frame is at a point of the word of its constructor, whatever term stands in it. -/
def Placed (S : Theory) (f : Frame Pattern Key) : Prop := ∀ v, S.OnWord (fill f v) (rest f)

/-- A value goes back through frames to a value. -/
inductive Returns (S : Theory) : List (Frame Pattern Key) → Pattern → Pattern → Prop
  /-- No frame. -/
  | nil (v : Pattern) : Returns S [] v v
  /-- The innermost frame goes on with its word, then the others. -/
  | cons {f : Frame Pattern Key} {fs : List (Frame Pattern Key)} {v x a : Pattern} : S.Gives (fill f v) (rest f) x →
      Returns S fs x a → Returns S (f :: fs) v a

theorem focus_rest {t : Pattern} {f : String} {word : Word} {found : Pattern × Frame Pattern Key}
    (at_ : S.focus t f word = some found) : rest found.2 = word := by
  cases t with
  | apply c args =>
      simp only [focus, Option.map_eq_some_iff] at at_
      obtain ⟨_, _, rfl⟩ := at_
      rfl
  | _ => cases at_

theorem focus_word {t : Pattern} {f : String} {word : Word} {found : Pattern × Frame Pattern Key}
    (at_ : S.focus t f word = some found) (v : Pattern) :
    S.program.interface.word S.mode (fill found.2 v) = S.program.interface.word S.mode t := by
  cases t with
  | apply c args =>
      simp only [focus, Option.map_eq_some_iff] at at_
      obtain ⟨_, _, rfl⟩ := at_
      rfl
  | _ => cases at_

/-- A root attempt that finds nothing goes on with the word. -/
theorem Gives.pass {t v : Pattern} {word : Word} (gives : S.Gives t word v) (empty : S.program.interface.roots t = []) :
    S.Gives t (.root :: word) v := by
  obtain ⟨events, gives⟩ := gives
  refine ⟨events, ?_⟩
  cases gives with
  | value selected => exact .value (.pass empty rfl selected)
  | contract selected member next => exact .contract (.pass empty rfl selected) member next
  | field selected child remaining => exact .field (.pass empty rfl selected) child remaining

/-- A finished word leaves a value. -/
theorem gives_of_finished {t : Pattern} {word : Word} (finished : S.offer t word = .finished)
    (accepted : S.program.interface.accepts S.mode t = true) : S.Gives t word t := by
  induction word with
  | nil => exact ⟨[], .value (.value accepted)⟩
  | cons item word ih =>
      cases item with
      | root =>
          simp only [offer] at finished
          cases roots : S.program.interface.roots t with
          | nil => rw [roots] at finished; exact (ih finished).pass roots
          | cons found more => rw [roots] at finished; cases finished
      | guarded _ _ _ => cases finished
      | field f mode =>
          cases mode with
          | some _ => cases finished
          | none =>
              simp only [offer] at finished
              cases found : S.focus t f word <;> rw [found] at finished <;> cases finished

/-- What the evaluation goes on with gives what the strategy gives. -/
theorem gives_of_go (follows : Follows S) {t u x a : Pattern} {word : Word} {gs fs : List (Frame Pattern Key)}
    (inside : S.OnWord t word) (offered : S.offer t word = .go u gs)
    (goes : S.Gives u (S.program.interface.word S.mode u) x) (returns : Returns S (gs ++ fs) x a) :
    ∃ v, S.Gives t word v ∧ Returns S fs v a := by
  induction word with
  | nil => cases offered
  | cons item word ih =>
      cases item with
      | root =>
          simp only [offer] at offered
          cases roots : S.program.interface.roots t with
          | nil =>
              rw [roots] at offered
              obtain ⟨v, gives, returns⟩ := ih (fun item member => inside item (List.mem_cons_of_mem _ member)) offered
              exact ⟨v, gives.pass roots, returns⟩
          | cons found more =>
              rw [roots] at offered
              cases offered
              obtain ⟨events, goes⟩ := goes
              exact ⟨x, ⟨_, .contract (e := found.1) (v := found.2) (.fire roots) List.mem_cons_self goes⟩, returns⟩
      | guarded _ _ _ => cases offered
      | field f mode =>
          cases mode with
          | some _ => cases offered
          | none =>
              simp only [offer] at offered
              cases found : S.focus t f word with
              | none => rw [found] at offered; cases offered
              | some pair =>
                  rw [found] at offered
                  cases offered
                  have place := follows word (inside _ List.mem_cons_self)
                  rw [found] at place
                  generalize located : S.program.interface.locate t f = x' at place
                  cases place with
                  | some same =>
                      obtain ⟨child, put⟩ := same
                      cases returns with
                      | cons remaining returns =>
                          obtain ⟨events, goes⟩ := goes
                          obtain ⟨more, remaining⟩ := remaining
                          rw [focus_rest found, ← put] at remaining
                          rw [← child] at goes
                          exact ⟨_, ⟨_, .field (.child located) goes remaining⟩, returns⟩

/-- A value that goes back through frames does what the strategy does there. -/
theorem returns_of_back (follows : Follows S) {fs : List (Frame Pattern Key)} (placed : ∀ f ∈ fs, S.Placed f) :
    ∀ {t : Pattern}, (∀ {u x a gs}, S.back t fs = .inl (u, gs) → S.Gives u (S.program.interface.word S.mode u) x →
      Returns S gs x a → Returns S fs t a) ∧
      ∀ {k ps}, S.back t fs = .inr (.value k ps) → Returns S fs t (k.form ps) := by
  induction fs with
  | nil =>
      intro t
      constructor
      · intro u x a gs moved
        cases t <;> cases moved
      · intro k ps moved
        cases t with
        | apply c args =>
            cases moved
            simp only [Key.form, join_split]
            exact .nil _
        | _ => cases moved
  | cons f fs ih =>
      intro t
      have later {t : Pattern} := ih (fun g member => placed g (List.mem_cons_of_mem _ member)) (t := t)
      simp only [back]
      cases offered : S.offer (fill f t) (f.1.hole.elim [] Prod.snd) with
      | go u gs =>
          constructor
          · intro u x a gs moved goes returns
            cases moved
            obtain ⟨v, gives, returns⟩ := gives_of_go follows (placed f List.mem_cons_self t) offered goes returns
            exact .cons gives returns
          · intro k ps moved
            cases moved
      | stuck =>
          constructor
          · intro u x a gs moved
            cases moved
          · intro k ps moved
            cases moved
      | finished =>
          cases accepted : S.program.interface.accepts S.mode (fill f t) with
          | false =>
              constructor
              · intro u x a gs moved
                cases moved
              · intro k ps moved
                cases moved
          | true =>
              have gives := gives_of_finished offered accepted
              exact ⟨fun moved goes returns => .cons gives (later.1 moved goes returns),
                fun moved => .cons gives (later.2 moved)⟩

/-- The frames of an evaluation are at points of the words of their constructors. -/
theorem placed_of_offer {t u : Pattern} {word : Word} {gs : List (Frame Pattern Key)} (inside : S.OnWord t word)
    (offered : S.offer t word = .go u gs) : ∀ f ∈ gs, S.Placed f := by
  induction word with
  | nil => cases offered
  | cons item word ih =>
      have inner : S.OnWord t word := fun item member => inside item (List.mem_cons_of_mem _ member)
      cases item with
      | root =>
          simp only [offer] at offered
          cases roots : S.program.interface.roots t with
          | nil => rw [roots] at offered; exact ih inner offered
          | cons found more => rw [roots] at offered; cases offered; simp
      | guarded _ _ _ => cases offered
      | field f mode =>
          cases mode with
          | some _ => cases offered
          | none =>
              simp only [offer] at offered
              cases found : S.focus t f word with
              | none => rw [found] at offered; cases offered
              | some pair =>
                  rw [found] at offered
                  cases offered
                  intro g member v item here
                  obtain rfl := List.mem_singleton.mp member
                  rw [focus_word found]
                  exact inner item (by rwa [focus_rest found] at here)

theorem placed_of_back {t : Pattern} {fs : List (Frame Pattern Key)} (placed : ∀ f ∈ fs, S.Placed f) :
    ∀ {u gs}, S.back t fs = .inl (u, gs) → ∀ f ∈ gs, S.Placed f := by
  induction fs generalizing t with
  | nil => intro u gs moved; cases t <;> cases moved
  | cons f fs ih =>
      have rest := fun g member => placed g (List.mem_cons_of_mem _ member)
      intro u gs moved
      simp only [back] at moved
      cases offered : S.offer (fill f t) (f.1.hole.elim [] Prod.snd) with
      | go v hs =>
          rw [offered] at moved
          cases moved
          intro g member
          rcases List.mem_append.mp member with new | old
          · exact placed_of_offer (placed f List.mem_cons_self t) offered g new
          · exact rest g old
      | stuck => rw [offered] at moved; cases moved
      | finished =>
          rw [offered] at moved
          cases accepted : S.program.interface.accepts S.mode (fill f t) with
          | false => simp [accepted] at moved
          | true => simp only [accepted, ite_true] at moved; exact ih rest moved

/-- **What the comparison's evaluation finds, the strategy gives**: here under frames. -/
theorem returns_of_ends (follows : Follows S) {t : Pattern} {fs : List (Frame Pattern Key)} {e : End Pattern Key}
    (ends : S.language.Ends t fs e) : (∀ f ∈ fs, S.Placed f) → ∀ {k ps}, e = .value k ps →
      ∃ v, S.Gives t (S.program.interface.word S.mode t) v ∧ Returns S fs v (k.form ps) := by
  have whole (t : Pattern) : S.OnWord t (S.program.interface.word S.mode t) := fun _ member => member
  induction ends with
  | @here t fs e moved =>
      rintro placed k ps rfl
      change S.move t fs = _ at moved
      unfold move at moved
      cases offered : S.offer t (S.program.interface.word S.mode t) with
      | go u gs => rw [offered] at moved; cases moved
      | stuck => rw [offered] at moved; cases moved
      | finished =>
          rw [offered] at moved
          cases accepted : S.program.interface.accepts S.mode t with
          | false => simp [accepted] at moved
          | true =>
              simp only [accepted, ite_true] at moved
              exact ⟨t, gives_of_finished offered accepted, (returns_of_back follows placed).2 moved⟩
  | @there t u fs gs e moved _ ih =>
      rintro placed k ps rfl
      change S.move t fs = _ at moved
      unfold move at moved
      cases offered : S.offer t (S.program.interface.word S.mode t) with
      | go v hs =>
          rw [offered] at moved
          cases moved
          obtain ⟨x, goes, returns⟩ := ih (fun g member => by
            rcases List.mem_append.mp member with new | old
            · exact placed_of_offer (whole t) offered g new
            · exact placed g old) rfl
          exact gives_of_go follows (whole t) offered goes returns
      | stuck => rw [offered] at moved; cases moved
      | finished =>
          rw [offered] at moved
          cases accepted : S.program.interface.accepts S.mode t with
          | false => simp [accepted] at moved
          | true =>
              simp only [accepted, ite_true] at moved
              obtain ⟨x, goes, returns⟩ := ih (placed_of_back placed moved) rfl
              exact ⟨t, gives_of_finished offered accepted, (returns_of_back follows placed).1 moved goes returns⟩

/-- **What the comparison's evaluation finds, the strategy gives.** -/
theorem evaluates_of_ends (follows : Follows S) {t : Pattern} {k : Key} {ps : List Pattern}
    (ends : S.language.Ends t [] (.value k ps)) :
    ∃ events, Evaluates S.program.interface S.mode t (S.program.interface.word S.mode t) events (k.form ps) := by
  obtain ⟨_, gives, returns⟩ := returns_of_ends follows ends (by simp) rfl
  cases returns
  exact gives

/-! ## Conversely -/

/-- The strategy visits fields plainly, without guards and without other strategies. -/
def Plain (S : Theory) : Prop :=
  ∀ t, ∀ item ∈ S.program.interface.word S.mode t, item = .root ∨ ∃ f, item = .field f none

/-- At most one rewrite fires at a root. -/
def Single (S : Theory) : Prop := ∀ t, (S.program.interface.roots t).length ≤ 1

/-- A value that goes back through frames leads to the end `e`. -/
def EndsBack (S : Theory) (v : Pattern) (fs : List (Frame Pattern Key)) (e : End Pattern Key) : Prop :=
  match S.back v fs with
  | .inl c => S.language.Ends c.1 c.2 e
  | .inr w => e = w

/-- The evaluation goes on from a point of a word, and ends at `e`. -/
def EndsAt (S : Theory) (t : Pattern) (word : Word) (fs : List (Frame Pattern Key)) (e : End Pattern Key) : Prop :=
  match S.offer t word with
  | .go u gs => S.language.Ends u (gs ++ fs) e
  | .finished => S.program.interface.accepts S.mode t = true ∧ S.EndsBack t fs e
  | .stuck => False

theorem ends_of_endsAt {t : Pattern} {fs : List (Frame Pattern Key)} {e : End Pattern Key}
    (ends : S.EndsAt t (S.program.interface.word S.mode t) fs e) : S.language.Ends t fs e := by
  have move : S.language.move t fs = S.move t fs := rfl
  unfold EndsAt at ends
  cases offered : S.offer t (S.program.interface.word S.mode t) with
  | go u gs => rw [offered] at ends; exact .there (by simp [move, Theory.move, offered]) ends
  | stuck => rw [offered] at ends; exact ends.elim
  | finished =>
      rw [offered] at ends
      obtain ⟨accepted, ends⟩ := ends
      unfold EndsBack at ends
      cases back : S.back t fs with
      | inl c =>
          rw [back] at ends
          exact .there (u := c.1) (gs := c.2) (by simp [move, Theory.move, offered, accepted, back]) ends
      | inr v =>
          rw [back] at ends
          subst ends
          exact .here (by simp [move, Theory.move, offered, accepted, back])

/-- What the strategy offers at a point of a plain word is what the comparison does there. -/
theorem offer_of_offers (follows : Follows S) (plain : Plain S) (single : Single S) {t : Pattern} {word : Word}
    (inside : S.OnWord t word) {out : Control.LocalStrategy.Offer Pattern String String Witness}
    (offers : Offers S.program.interface S.mode t word out) :
    match out with
    | .value => S.offer t word = .finished ∧ S.program.interface.accepts S.mode t = true
    | .root first more => more = [] ∧ S.offer t word = .go first.2 []
    | .child sub x rest => sub = S.mode ∧ S.OnWord t rest ∧ ∃ frame, S.offer t word = .go x.child [frame] ∧
        EvaluationComparison.Theory.rest frame = rest ∧ ∀ v, x.put v = fill frame v
    | _ => True := by
  induction offers with
  | value ready => exact ⟨rfl, ready⟩
  | stuck _ | missing _ | guardFieldMissing _ _ | guardMissing _ | wait _ _ => trivial
  | @child f mode x rest selected =>
      rcases plain t _ (inside _ List.mem_cons_self) with root | ⟨g, eq⟩
      · cases root
      · cases eq
        have place := follows rest (inside _ List.mem_cons_self)
        rw [selected] at place
        generalize found : S.focus t f rest = y at place
        cases place with
        | some same =>
            exact ⟨rfl, fun item member => inside item (List.mem_cons_of_mem _ member), _, by simp [offer, found, same.1],
              focus_rest found, same.2⟩
  | guardHit _ _ | guardSkip _ _ _ =>
      rcases plain t _ (inside _ List.mem_cons_self) with root | ⟨_, eq⟩
      · cases root
      · cases eq
  | @fire first more rest found =>
      have one := single t
      rw [found] at one
      obtain rfl : more = [] := List.length_eq_zero_iff.mp (by simpa using one)
      exact ⟨rfl, by simp [offer, found]⟩
  | @pass rest out empty _ _ ih =>
      have later := ih fun item member => inside item (List.mem_cons_of_mem _ member)
      have same : S.offer t (.root :: rest) = S.offer t rest := by simp [offer, empty]
      cases out with
      | value | root | child => simpa only [same] using later
      | stuck | pending => trivial

theorem endsAt_of_evaluates (follows : Follows S) (plain : Plain S) (single : Single S) {m : String} {t v : Pattern}
    {word : Word} {events : List Witness} (gives : Evaluates S.program.interface m t word events v) : m = S.mode →
      S.OnWord t word → ∀ {fs : List (Frame Pattern Key)} {e : End Pattern Key}, S.EndsBack v fs e →
        S.EndsAt t word fs e := by
  have whole (t : Pattern) : S.OnWord t (S.program.interface.word S.mode t) := fun _ member => member
  induction gives with
  | value selected =>
      rintro rfl inside fs e ends
      obtain ⟨finished, accepted⟩ := offer_of_offers follows plain single inside selected
      simpa only [EndsAt, finished] using ⟨accepted, ends⟩
  | @contract m t word event v first more w a selected member _ ih =>
      rintro rfl inside fs e ends
      obtain ⟨rfl, go⟩ := offer_of_offers follows plain single inside selected
      obtain rfl := List.mem_singleton.mp member
      simp only [EndsAt, go, List.nil_append]
      exact ends_of_endsAt (ih rfl (whole _) ends)
  | @field m t word sub x rest w v z a selected _ _ child remaining =>
      rintro rfl inside fs e ends
      obtain ⟨rfl, inner, frame, go, left, put⟩ := offer_of_offers follows plain single inside selected
      simp only [EndsAt, go, List.cons_append, List.nil_append]
      refine ends_of_endsAt (child rfl (whole _) ?_)
      have same : S.OnWord (x.put v) rest := by
        intro item member
        have placed := placed_of_offer inside go frame List.mem_cons_self v item (by rwa [left])
        rwa [← put] at placed
      have later := remaining rfl same ends
      rw [put] at later
      unfold EndsBack
      simp only [back, show frame.1.hole.elim [] Prod.snd = rest from left]
      unfold EndsAt at later
      cases offered : S.offer (fill frame v) rest with
      | go u gs => simpa only [offered] using later
      | stuck => rw [offered] at later; exact later.elim
      | finished =>
          rw [offered] at later
          obtain ⟨accepted, later⟩ := later
          simpa only [accepted, ite_true, EndsBack] using later

/-- **What the strategy gives, the comparison's evaluation finds**, when the strategy visits fields plainly and at most
one rewrite fires at a root. -/
theorem ends_of_evaluates (follows : Follows S) (plain : Plain S) (single : Single S) {t : Pattern} {c : String}
    {args : List Pattern} {events : List Witness}
    (gives : Evaluates S.program.interface S.mode t (S.program.interface.word S.mode t) events (.apply c args)) :
    ∃ k ps, S.language.Ends t [] (.value k ps) ∧ k.form ps = .apply c args := by
  refine ⟨⟨c, (split (S.fields c) args).1, none⟩, (split (S.fields c) args).2, ?_, by simp [Key.form, join_split]⟩
  exact ends_of_endsAt (endsAt_of_evaluates follows plain single gives rfl (fun _ member => member) rfl)

#print axioms evaluates_of_ends
#print axioms ends_of_evaluates

end Mettapedia.GSLT.Compilation.EvaluationComparison.Theory
