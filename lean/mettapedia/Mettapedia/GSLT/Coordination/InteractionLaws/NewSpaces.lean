module

public import Mettapedia.GSLT.Coordination.InteractionLaws.WaitingRules
public import Mettapedia.GSLT.Coordination.InteractionLaws.PrivateNames

/-!
# A new space is private until it is told

`(new-space)` makes a space that is named in no text. Whoever made it leaves atoms and waiting rules there as in any
other space, and nobody else finds them. This is `PrivateNames` for our waiting rules, where the names are those of
spaces. An atom carries the name of a space if it lies there or if the space is named in it, and a waiting rule if the
space is named in its text (`Spaces.Names`).

A rule **goes by its text** (`Spaces.GoesByText`): it uses and excludes only what is found in spaces that it gets to
know, which are those in its text and those that are named in what it uses there (`Spaces.Learns`), and it names no
other spaces in what it makes. So a rule may find the name of a space in public and use what lies there in the same
firing (`NewSpaceControls.in_one_firing`).

* **Private until told** (`space_private_until_told`): as long as nothing that is found in another space names the
  space, a rule whose text doesn't name it uses nothing that lies there, and doesn't get the name.
* **From the beginning** (`new_space_private`): the firing that makes the space excludes everything that names it, so
  the law holds whatever was there before. The new space is another than those in use (`new_is_another`).
* **Nobody else notices** (`stranger_notices_nothing`): with or without the new space, the other rules can do the same.
* What tells the name depends on what rules can use. Where they use only atoms, a waiting rule tells nothing, wherever
  it waits (`private_among_atoms`). But the rules that wait at a space can be listed, and a rule can read this list.
  Then a rule that waits in public tells every space that is named in its text (`NewSpaceControls.listed`).

In the program at the end every private talk ends, and in every run the stranger hears nothing, as long as nobody
discloses the space (`NewSpaceControls.stranger_hears_nothing`).

These are laws of the model, `Equivalence.Agents.Fires`. What an engine must do for them is to give a new space a name
that nothing uses yet, and to let a rule reach a space only by its name.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Coordination.InteractionLaws.WaitingRules

open Interaction
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Equivalence (Rule Avoids)
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Equivalence.Agents

universe u v w

section NewSpaces

variable {D : Type v} {T : Type u} {N : Type w}

/-- **Spaces**: in which space an atom lies, at which spaces a rule with some text waits, and which spaces are named in
an atom and in a text. -/
structure Spaces (D : Type v) (T : Type u) (N : Type w) where
  liesIn : D → N
  waitsAt : T → N → Prop
  inAtom : D → N → Prop
  inText : T → N → Prop
  waits_named : ∀ {t p}, waitsAt t p → inText t p

/-- The texts of a waiting rule: its own, or those of its alternatives. -/
def texts : Agent T → List T
  | .await t => [t]
  | .whenever t => [t]
  | .choose ts => ts

namespace Spaces

variable (sp : Spaces D T N)

/-- It is found in this space: an atom that lies there, or a rule that waits there. -/
def FoundIn : Lbl D T → N → Prop
  | .data d, p => sp.liesIn d = p
  | .agent a, p => ∃ t ∈ texts a, sp.waitsAt t p

/-- It carries the name of the space: it is found there, or the space is named in it. -/
def Names : Lbl D T → N → Prop
  | .data d, n => sp.liesIn d = n ∨ sp.inAtom d n
  | .agent a, n => ∃ t ∈ texts a, sp.inText t n

theorem names_of_found {sp : Spaces D T N} {x : Lbl D T} {p : N} (found : sp.FoundIn x p) : sp.Names x p := by
  cases x with
  | data d => exact Or.inl found
  | agent a => exact found.imp fun _ waits => ⟨waits.1, sp.waits_named waits.2⟩

/-- **The spaces that a firing gets to know**: those in its text, and those that are named in what it uses, if it finds
that in a space that it knows. -/
inductive Learns (t : T) (r : Rule (Lbl D T)) : N → Prop
  | text {n : N} : sp.inText t n → Learns t r n
  | found {x : Lbl D T} {p n : N} : x ∈ r.redex → sp.FoundIn x p → Learns t r p → sp.Names x n → Learns t r n

/-- **A rule goes by its text.** It uses and excludes only what is found in spaces that it gets to know, and names no
other spaces in what it makes. -/
structure GoesByText (t : T) (r : Rule (Lbl D T)) : Prop where
  uses : ∀ x ∈ r.redex, ∃ p, sp.FoundIn x p ∧ sp.Learns t r p
  makes : ∀ x ∈ r.make, ∀ n, sp.Names x n → sp.Learns t r n
  asks : ∀ x, r.closed x = true → ∃ p, sp.FoundIn x p ∧ sp.Learns t r p

/-- It can be seen without the name of the space `n`: it is something that rules can use, and it is found in another
space. -/
def SeenWithout (usable : Lbl D T → Prop) (n : N) (x : Lbl D T) : Prop := usable x ∧ ∃ p, sp.FoundIn x p ∧ p ≠ n

end Spaces

/-- `ρ` is a firing of the waiting rule `a`, with the text `t` and the row `r`. -/
structure FiringOf (a : Agent T) (t : T) (r ρ : Rule (Lbl D T)) : Prop where
  text : t ∈ texts a
  redex : ρ.redex = .agent a ::ₘ r.redex
  make : ρ.make = r.make
  closed : ρ.closed = r.closed

/-- Every firing is one of a waiting rule with one of its texts. -/
theorem firing_of_fires {rows : T → Rule (Lbl D T) → Prop} {ρ : Rule (Lbl D T)} (fires : Fires rows ρ) :
    ∃ a t r, rows t r ∧ FiringOf a t r ρ := by
  cases fires with
  | @await t r row => exact ⟨.await t, t, r, row, List.mem_singleton_self t, linearRule_redex (.await t) r, rfl, rfl⟩
  | @whenever t r row => exact ⟨.whenever t, t, r, row, List.mem_singleton_self t, wheneverRule_redex t r, rfl, rfl⟩
  | @choose ts t r member row => exact ⟨.choose ts, t, r, row, member, linearRule_redex (.choose ts) r, rfl, rfl⟩

variable {sp : Spaces D T N} {usable : Lbl D T → Prop} {a : Agent T} {t : T} {r ρ : Rule (Lbl D T)} {n : N}

/-- What a firing gets to know is in its text, or something that it uses tells it. -/
theorem Spaces.Learns.text_or_told (uses : ∀ x ∈ r.redex, usable x) {m : N} (learns : sp.Learns t r m) :
    sp.inText t m ∨ ∃ x ∈ r.redex, Told (sp.Names · m) (sp.SeenWithout usable m) x := by
  induction learns with
  | text named => exact Or.inl named
  | @found x p m used found _ named ih =>
      by_cases same : p = m
      · exact same ▸ ih
      · exact Or.inr ⟨x, used, named, uses x used, p, found, same⟩

/-- **Somebody whose text doesn't name the space** is one who doesn't know it. -/
theorem stranger_uninformed (firing : FiringOf a t r ρ) (byText : sp.GoesByText t r) (uses : ∀ x ∈ r.redex, usable x)
    (stranger : ¬ sp.Names (.agent a) n) : Uninformed (sp.Names · n) (sp.SeenWithout usable n) ρ := by
  have learned : sp.Learns t r n → ∃ x ∈ r.redex, Told (sp.Names · n) (sp.SeenWithout usable n) x := fun learns =>
    (learns.text_or_told uses).resolve_left fun named => stranger ⟨t, firing.text, named⟩
  have inFiring : ∀ x ∈ r.redex, x ∈ ρ.redex := fun x used => firing.redex ▸ Multiset.mem_cons_of_mem used
  refine ⟨fun ⟨x, used, named⟩ => ?_, fun none x makes named => ?_⟩
  · rcases Multiset.mem_cons.mp (firing.redex ▸ used) with rfl | used
    · exact absurd named stranger
    · obtain ⟨p, found, learns⟩ := byText.uses x used
      by_cases same : p = n
      · obtain ⟨y, used, told⟩ := learned (same ▸ learns)
        exact ⟨y, inFiring y used, told⟩
      · exact ⟨x, inFiring x used, named, uses x used, p, found, same⟩
  · obtain ⟨y, used, told⟩ := learned (byText.makes x (firing.make ▸ makes) n named)
    exact none y (inFiring y used) told.1

variable [DecidableEq D] [DecidableEq T] {rows : T → Rule (Lbl D T) → Prop} {M M' : Multiset (Lbl D T)}
  {before after : List (Rule (Lbl D T))}

/-- **A space is private until it is told.** At the start nothing that can be seen without the space `n` names it, and
no firing before made such a thing. Then a rule whose text doesn't name `n` uses nothing in it, and names it in nothing
that it makes. -/
theorem space_private_until_told (run : (stores rows).Run M (before ++ ρ :: after) M')
    (start : ∀ x ∈ M, sp.Names x n → ¬ sp.SeenWithout usable n x)
    (silent : ∀ σ ∈ before, ∀ x ∈ σ.make, sp.Names x n → ¬ sp.SeenWithout usable n x) (firing : FiringOf a t r ρ)
    (byText : sp.GoesByText t r) (uses : ∀ x ∈ r.redex, usable x) (stranger : ¬ sp.Names (.agent a) n) :
    (∀ x ∈ ρ.redex, ¬ sp.Names x n) ∧ ∀ x ∈ ρ.make, ¬ sp.Names x n := by
  classical
  exact private_until_told (waiting_exact rows).finds ((waiting_exact rows).spends _) run
    (fun x there told => start x there told.1 told.2)
    (fun σ member ⟨x, makes, told⟩ => silent σ member x makes told.1 told.2)
    (stranger_uninformed firing byText uses stranger)

/-- **Where rules use only atoms**, it is enough that no atom in another space names it. A rule may then wait in public
with the name in its text, and tells it to nobody. -/
theorem private_among_atoms (data : DataRows rows) (run : (stores rows).Run M (before ++ ρ :: after) M')
    (start : ∀ d, .data d ∈ M → sp.liesIn d ≠ n → ¬ sp.inAtom d n)
    (silent : ∀ σ ∈ before, ∀ d, .data d ∈ σ.make → sp.liesIn d ≠ n → ¬ sp.inAtom d n) (row : rows t r)
    (firing : FiringOf a t r ρ) (byText : sp.GoesByText t r) (stranger : ¬ sp.Names (.agent a) n) :
    (∀ x ∈ ρ.redex, ¬ sp.Names x n) ∧ ∀ x ∈ ρ.make, ¬ sp.Names x n := by
  have quiet : ∀ things : Multiset (Lbl D T), (∀ d, .data d ∈ things → sp.liesIn d ≠ n → ¬ sp.inAtom d n) →
      ∀ x ∈ things, sp.Names x n → ¬ sp.SeenWithout Lbl.IsData n x := by
    rintro things none (d | a) member named ⟨atom, p, found, other⟩
    · have elsewhere : sp.liesIn d ≠ n := fun same => other (Eq.trans (Eq.symm found) same)
      exact none d member elsewhere (named.resolve_left elsewhere)
    · exact atom
  exact space_private_until_told run (quiet M start) (fun σ member => quiet σ.make (silent σ member)) firing byText
    (data t r row).1 stranger

/-- **A new space is private until it is told.** `opens` excludes everything that names the space `n`, so nothing did.
From then on the law holds, whatever was there before. -/
theorem new_space_private {opens : Rule (Lbl D T)} (run : (stores rows).Run M (opens :: (before ++ ρ :: after)) M')
    (new : ∀ x, sp.Names x n → Excludes opens x)
    (silent : ∀ σ ∈ opens :: before, ∀ x ∈ σ.make, sp.Names x n → ¬ sp.SeenWithout usable n x)
    (firing : FiringOf a t r ρ) (byText : sp.GoesByText t r) (uses : ∀ x ∈ r.redex, usable x)
    (stranger : ¬ sp.Names (.agent a) n) : (∀ x ∈ ρ.redex, ¬ sp.Names x n) ∧ ∀ x ∈ ρ.make, ¬ sp.Names x n := by
  classical
  exact new_name_private (waiting_exact rows).asksNow (waiting_exact rows).finds
    (fun x _ => (waiting_exact rows).spends (x = ·)) run new
    (fun σ member ⟨x, makes, told⟩ => silent σ member x makes told.1 told.2)
    (stranger_uninformed firing byText uses stranger)

/-- **Nobody else notices.** As long as the space isn't told, a rule whose text doesn't name it can fire or can't, with
and without all that names the space. -/
theorem stranger_notices_nothing (untold : ∀ x ∈ M, sp.Names x n → ¬ sp.SeenWithout usable n x)
    (firing : FiringOf a t r ρ) (byText : sp.GoesByText t r) (uses : ∀ x ∈ r.redex, usable x)
    (asks : ∀ x, r.closed x = true → usable x) (stranger : ¬ sp.Names (.agent a) n)
    [DecidablePred fun x : Lbl D T => sp.Names x n] : ρ.Enabled M ↔ ρ.Enabled (M.filter (¬ sp.Names · n)) := by
  refine enabled_without (fun x there told => untold x there told.1 told.2)
    (stranger_uninformed firing byText uses stranger) fun none x closes _ => ?_
  have closes' : r.closed x = true := firing.closed ▸ closes
  obtain ⟨p, found, learns⟩ := byText.asks x closes'
  refine ⟨asks x closes', p, found, fun same => ?_⟩
  rcases (same ▸ learns).text_or_told uses with named | ⟨y, used, told⟩
  · exact stranger ⟨t, firing.text, named⟩
  · exact none y (firing.redex ▸ Multiset.mem_cons_of_mem used) told.1

/-- **A new space is another than those that are in use.** -/
theorem new_is_another {opens : Rule (Lbl D T)} (step : (stores rows).Step M opens M')
    (new : ∀ x, sp.Names x n → Excludes opens x) {x : Lbl D T} (there : x ∈ M) {m : N} (named : sp.Names x m) :
    n ≠ m := by
  rintro rfl
  exact (waiting_exact rows).asksNow.absent step (new x named) there

end NewSpaces

/-! ## The program

`private-talk` makes a new space, leaves a message there and waits there for it. A stranger waits in public. `disclose`
makes a new space, leaves a message there, and tells the space in public. -/

namespace NewSpaceControls

/-- Atoms: `(msg m)` in the space `p`, `(chan c)` in the space `p`, and `(heard m)` in the space `1`, that is `&o`. The
space `0` is `&pub`. -/
inductive Item where
  | msg (p m : ℕ)
  | chan (p c : ℕ)
  | heard (m : ℕ)
  deriving DecidableEq

/-- Texts of rules. -/
inductive Text where
  /-- `(let $c (new-space) (par (add-atom $c (msg m)) (await ...)))`, where the rule waits at `$c` for the message. -/
  | talk (m : ℕ)
  /-- `(let $c (new-space) (par (add-atom &pub (chan $c)) (add-atom $c (msg m))))` -/
  | disclose (m : ℕ)
  /-- `(transform p (take (msg $x)) (add-atom &o (heard $x)))` -/
  | listen (p : ℕ)
  /-- `(transform &pub (take (chan $c)) (await (transform $c (take (msg $x)) (add-atom &o (heard $x)))))` -/
  | learn
  /-- `(transform &pub (, (take (chan $c)) (take $c (msg $x))) (add-atom &o (heard $x)))` -/
  | fetch
  /-- `(let $c (new-space) (await (transform &pub (take go) (add-atom $c go))))`, a rule that waits in public. -/
  | watch
  /-- That waiting rule, which names the space `c`. -/
  | watching (c : ℕ)
  /-- `(transform (waiting &pub) (read (await (transform &pub (take go) (add-atom $c go)))) (add-atom $c (msg 7)))` -/
  | look
  deriving DecidableEq

open Item Text

/-- Where they are, and which spaces are named in them. -/
def places : Spaces Item Text ℕ where
  liesIn
    | msg p _ => p
    | chan p _ => p
    | heard _ => 1
  waitsAt
    | listen p, q => q = p
    | learn, q => q = 0
    | fetch, q => q = 0
    | watching _, q => q = 0
    | _, _ => False
  inAtom
    | chan _ c, n => n = c
    | _, _ => False
  inText
    | listen p, n => n = p ∨ n = 1
    | learn, n => n = 0 ∨ n = 1
    | fetch, n => n = 0 ∨ n = 1
    | watching c, n => n = 0 ∨ n = c
    | talk _, n => n = 1
    | _, n => n = 0
  waits_named {t p} waits := by cases t <;> simp_all

instance (d : Item) (n : ℕ) : Decidable (places.inAtom d n) := by
  cases d <;> simp only [places] <;> infer_instance

instance (t : Text) (n : ℕ) : Decidable (places.inText t n) := by
  cases t <;> simp only [places] <;> infer_instance

instance (x : Lbl Item Text) (n : ℕ) : Decidable (places.Names x n) := by
  cases x with
  | data d => exact inferInstanceAs (Decidable (_ ∨ _))
  | agent a => exact inferInstanceAs (Decidable (∃ t ∈ texts a, _))

/-- A row that makes the space `n`: nothing may name it yet. -/
def opening (n : ℕ) (body : Multiset (Lbl Item Text)) : Rule (Lbl Item Text) :=
  ⟨0, 0, body, fun x => decide (places.Names x n)⟩

/-- What each text does. -/
def does : Text → Rule (Lbl Item Text) → Prop
  | talk m, r => ∃ n, r = opening n {.data (msg n m), .agent (.await (listen n))}
  | disclose m, r => ∃ n, r = opening n {.data (chan 0 n), .data (msg n m)}
  | listen p, r => ∃ m, r = ⟨{.data (msg p m)}, 0, {.data (heard m)}, fun _ => false⟩
  | learn, r => ∃ c, r = ⟨{.data (chan 0 c)}, 0, {.agent (.await (listen c))}, fun _ => false⟩
  | fetch, r => ∃ c m, r = ⟨{.data (chan 0 c), .data (msg c m)}, 0, {.data (heard m)}, fun _ => false⟩
  | watch, r => ∃ n, r = opening n {.agent (.await (watching n))}
  | watching _, _ => False
  | look, r => ∃ c, r = ⟨0, {.agent (.await (watching c))}, {.data (msg c 7)}, fun _ => false⟩

/-- A rule waits once with this text. -/
abbrev waits (t : Text) : Lbl Item Text := .agent (.await t)

/-- The firing of a rule that waits once. -/
abbrev fires (t : Text) (r : Rule (Lbl Item Text)) : Rule (Lbl Item Text) := linearRule (.await t) r

abbrev hears (p m : ℕ) : Rule (Lbl Item Text) := ⟨{.data (msg p m)}, 0, {.data (heard m)}, fun _ => false⟩

/-- **Each hears its own.** Two private talks and a stranger who listens in public: both talks end, and the stranger
waits. -/
theorem two_private_talks : (stores does).Run {waits (talk 1), waits (talk 2), waits (listen 0)}
    [fires (talk 1) (opening 2 {.data (msg 2 1), waits (listen 2)}),
      fires (talk 2) (opening 3 {.data (msg 3 2), waits (listen 3)}), fires (listen 2) (hears 2 1),
      fires (listen 3) (hears 3 2)] {.data (heard 1), .data (heard 2), waits (listen 0)} := by
  refine .cons (m := {.data (msg 2 1), waits (listen 2), waits (talk 2), waits (listen 0)})
      ⟨.await ⟨2, rfl⟩, by decide, by decide⟩
    (.cons (m := {.data (msg 2 1), waits (listen 2), .data (msg 3 2), waits (listen 3), waits (listen 0)})
      ⟨.await ⟨3, rfl⟩, by decide, by decide⟩
      (.cons (m := {.data (heard 1), .data (msg 3 2), waits (listen 3), waits (listen 0)})
        ⟨.await ⟨1, rfl⟩, by decide, by decide⟩
        (.cons ⟨.await ⟨2, rfl⟩, by decide, by decide⟩ (.nil _))))

/-- **After the disclosure the stranger hears.** He takes the name of the new space in public, and waits there. -/
theorem after_disclosure : (stores does).Run {waits (disclose 3), waits learn}
    [fires (disclose 3) (opening 2 {.data (chan 0 2), .data (msg 2 3)}),
      fires learn ⟨{.data (chan 0 2)}, 0, {waits (listen 2)}, fun _ => false⟩, fires (listen 2) (hears 2 3)]
    {.data (heard 3)} := by
  refine .cons (m := {.data (chan 0 2), .data (msg 2 3), waits learn}) ⟨.await ⟨2, rfl⟩, by decide, by decide⟩
    (.cons (m := {.data (msg 2 3), waits (listen 2)}) ⟨.await ⟨2, rfl⟩, by decide, by decide⟩
      (.cons ⟨.await ⟨3, rfl⟩, by decide, by decide⟩ (.nil _)))

/-- **He may also find the name and use it in one firing.** -/
theorem in_one_firing : (stores does).Run {waits (disclose 3), waits fetch}
    [fires (disclose 3) (opening 2 {.data (chan 0 2), .data (msg 2 3)}),
      fires fetch ⟨{.data (chan 0 2), .data (msg 2 3)}, 0, {.data (heard 3)}, fun _ => false⟩] {.data (heard 3)} :=
  .cons (m := {.data (chan 0 2), .data (msg 2 3), waits fetch}) ⟨.await ⟨2, rfl⟩, by decide, by decide⟩
    (.cons ⟨.await ⟨2, 3, rfl⟩, by decide, by decide⟩ (.nil _))

theorem firing_once (t : Text) (r : Rule (Lbl Item Text)) : FiringOf (.await t) t r (fires t r) :=
  ⟨List.mem_singleton_self t, linearRule_redex (.await t) r, rfl, rfl⟩

/-- Who listens at a space goes by his text. -/
theorem listen_byText {p : ℕ} {r : Rule (Lbl Item Text)} (row : does (listen p) r) :
    places.GoesByText (listen p) r := by
  obtain ⟨m, rfl⟩ := row
  refine ⟨fun x uses => ?_, fun x makes n names => ?_, fun x no => by cases no⟩
  · obtain rfl : x = .data (msg p m) := by simpa [Rule.redex] using uses
    exact ⟨p, rfl, .text (Or.inl rfl)⟩
  · obtain rfl := Multiset.mem_singleton.mp makes
    exact .text (Or.inr (names.elim Eq.symm False.elim))

/-- So does the one who takes a name and listens there, though his text doesn't say where. -/
theorem learn_byText {r : Rule (Lbl Item Text)} (row : does learn r) : places.GoesByText learn r := by
  obtain ⟨c, rfl⟩ := row
  have found : ∀ n, places.Names (.data (chan 0 c)) n →
      places.Learns learn ⟨{.data (chan 0 c)}, 0, {waits (listen c)}, fun _ => false⟩ n := fun n =>
    .found (x := .data (chan 0 c)) (p := 0) (by simp [Rule.redex]) rfl (.text (Or.inl rfl))
  refine ⟨fun x uses => ?_, fun x makes n names => ?_, fun x no => by cases no⟩
  · obtain rfl : x = .data (chan 0 c) := by simpa [Rule.redex] using uses
    exact ⟨0, rfl, .text (Or.inl rfl)⟩
  · obtain rfl := Multiset.mem_singleton.mp makes
    obtain ⟨_, only, named⟩ := names
    obtain rfl := List.mem_singleton.mp only
    rcases named with rfl | rfl
    · exact found _ (Or.inr rfl)
    · exact .text (Or.inr rfl)

/-- And the one who does both in one firing: the second atom lies in the space that the first one names. -/
theorem fetch_byText {r : Rule (Lbl Item Text)} (row : does fetch r) : places.GoesByText fetch r := by
  obtain ⟨c, m, rfl⟩ := row
  refine ⟨fun x uses => ?_, fun x makes n names => ?_, fun x no => by cases no⟩
  · rcases (by simpa [Rule.redex] using uses : x = .data (chan 0 c) ∨ x = .data (msg c m)) with rfl | rfl
    · exact ⟨0, rfl, .text (Or.inl rfl)⟩
    · exact ⟨c, rfl, .found (x := .data (chan 0 c)) (p := 0) (by simp [Rule.redex]) rfl (.text (Or.inl rfl))
        (Or.inr rfl)⟩
  · obtain rfl := Multiset.mem_singleton.mp makes
    exact .text (Or.inr (names.elim Eq.symm False.elim))

/-- **The stranger hears what is said in public**, and that he gets nothing of the new space is the law: a private talk
makes the space `2` and ends, and he hears `9`. -/
theorem public_word : (stores does).Run {waits (talk 1), waits (listen 0), .data (msg 0 9)}
      (fires (talk 1) (opening 2 {.data (msg 2 1), waits (listen 2)}) ::
        ([fires (listen 2) (hears 2 1)] ++ fires (listen 0) (hears 0 9) :: [])) {.data (heard 1), .data (heard 9)} ∧
    (∀ x ∈ (fires (listen 0) (hears 0 9)).redex, ¬ places.Names x 2) ∧
      ∀ x ∈ (fires (listen 0) (hears 0 9)).make, ¬ places.Names x 2 := by
  have run : (stores does).Run {waits (talk 1), waits (listen 0), .data (msg 0 9)}
      (fires (talk 1) (opening 2 {.data (msg 2 1), waits (listen 2)}) ::
        ([fires (listen 2) (hears 2 1)] ++ fires (listen 0) (hears 0 9) :: [])) {.data (heard 1), .data (heard 9)} :=
    .cons (m := {.data (msg 2 1), waits (listen 2), waits (listen 0), .data (msg 0 9)})
      ⟨.await ⟨2, rfl⟩, by decide, by decide⟩
      (.cons (m := {.data (heard 1), waits (listen 0), .data (msg 0 9)}) ⟨.await ⟨1, rfl⟩, by decide, by decide⟩
        (.cons ⟨.await ⟨9, rfl⟩, by decide, by decide⟩ (.nil _)))
  refine ⟨run, new_space_private (sp := places) (usable := fun _ => True) (n := 2) run (fun x named => ?_) ?_
    (firing_once (listen 0) (hears 0 9)) (listen_byText ⟨9, rfl⟩) (fun _ _ => trivial) (by decide)⟩
  · refine ⟨decide_eq_true named, fun member => ?_⟩
    rw [linearRule_redex] at member
    obtain rfl : x = waits (talk 1) := by simpa [opening, Rule.redex] using member
    exact absurd named (by decide)
  · rintro σ member x makes named ⟨-, p, found, other⟩
    rcases (by simpa using member : σ = fires (talk 1) (opening 2 {.data (msg 2 1), waits (listen 2)}) ∨
      σ = fires (listen 2) (hears 2 1)) with rfl | rfl
    · replace makes : x ∈ ({.data (msg 2 1), waits (listen 2)} : Multiset (Lbl Item Text)) := makes
      rcases (by simpa using makes : x = .data (msg 2 1) ∨ x = waits (listen 2)) with rfl | rfl
      · exact other (Eq.symm found)
      · obtain ⟨_, only, at_⟩ := found
        obtain rfl := List.mem_singleton.mp only
        exact other at_
    · obtain rfl := Multiset.mem_singleton.mp (show x ∈ ({.data (heard 1)} : Multiset (Lbl Item Text)) from makes)
      exact absurd named (by decide)

/-- What there is as long as nobody discloses anything: the stranger, private talks, rules that wait elsewhere, messages
elsewhere, and what was heard. -/
def Private : Lbl Item Text → Prop
  | .agent (.await (listen _)) => True
  | .agent (.await (talk _)) => True
  | .data (msg p _) => p ≠ 0
  | .data (heard _) => True
  | _ => False

/-- The stranger is there, and otherwise only private talks. -/
def Quiet (M : Multiset (Lbl Item Text)) : Prop := waits (listen 0) ∈ M ∧ ∀ x ∈ M, Private x

/-- What isn't taken stays. -/
theorem still_there {x : Lbl Item Text} {M taken : Multiset (Lbl Item Text)} (there : x ∈ M) (not : x ∉ taken) :
    x ∈ M - taken := by
  rw [Multiset.mem_sub, Multiset.count_eq_zero.mpr not]
  exact Multiset.count_pos.mpr there

theorem quiet_step {M M' : Multiset (Lbl Item Text)} {ρ : Rule (Lbl Item Text)} (quiet : Quiet M)
    (step : (stores does).Step M ρ M') : Quiet M' ∧ waits (listen 0) ∉ ρ.take := by
  obtain ⟨firing, ⟨needs, avoids⟩, rfl⟩ := step
  obtain ⟨stranger, others⟩ := quiet
  have used : ∀ x ∈ ρ.redex, Private x := fun x uses => others x (Multiset.mem_of_le needs uses)
  have goesOn : waits (listen 0) ∉ ρ.take → (∀ x ∈ ρ.make, Private x) →
      Quiet (ρ.result M) ∧ waits (listen 0) ∉ ρ.take := fun other makes =>
    have old : ∀ x ∈ M - ρ.take, Private x := fun x there =>
      others x (Multiset.mem_of_le (Multiset.sub_le_self _ _) there)
    ⟨⟨Multiset.mem_add.mpr (Or.inl (still_there stranger other)), fun x member =>
      (Multiset.mem_add.mp member).elim (old x) (makes x)⟩, other⟩
  cases firing with
  | @await t r row =>
      have own := used (waits t) (by simp [Rule.redex])
      cases t with
      | listen p =>
          obtain ⟨m, rfl⟩ := row
          have away : p ≠ 0 := used (.data (msg p m)) (by simp [Rule.redex])
          exact goesOn (by simp [away.symm]) (by simp [Private])
      | talk m =>
          obtain ⟨n, rfl⟩ := row
          have away := avoids (waits (listen 0)) (by
            simpa [Rule.redex, opening] using still_there (taken := {waits (talk m)}) stranger (by simp))
          have other : n ≠ 0 := by
            rintro rfl
            have named : decide (places.Names (waits (listen 0)) 0) = true := by decide
            exact Bool.false_ne_true (away.symm.trans named)
          exact goesOn (by simp [opening]) (by simp [opening, Private, other])
      | _ => exact own.elim
  | @whenever t r row => exact (used (.agent (.whenever t)) (by simp [Rule.redex])).elim
  | @choose ts t r member row => exact (used (.agent (.choose ts)) (by simp [Rule.redex])).elim

/-- **In every run the stranger hears nothing**: as long as nobody discloses anything, he waits. -/
theorem stranger_hears_nothing {M M' : Multiset (Lbl Item Text)} {steps : List (Rule (Lbl Item Text))}
    (run : (stores does).Run M steps M') (quiet : Quiet M) :
    waits (listen 0) ∈ M' ∧ ∀ ρ ∈ steps, waits (listen 0) ∉ ρ.take := by
  induction run with
  | nil => exact ⟨quiet.1, fun _ member => absurd member List.not_mem_nil⟩
  | cons step _ ih =>
      obtain ⟨still, other⟩ := quiet_step quiet step
      obtain ⟨waiting, rest⟩ := ih still
      exact ⟨waiting, fun ρ member => (List.mem_cons.mp member).elim (fun same => same ▸ other) (rest ρ)⟩

/-- The two private talks and the stranger are such a start. -/
theorem talks_are_quiet : Quiet {waits (talk 1), waits (talk 2), waits (listen 0)} := by
  refine ⟨by decide, fun x member => ?_⟩
  rcases (by simpa using member : x = waits (talk 1) ∨ x = waits (talk 2) ∨ x = waits (listen 0)) with
    rfl | rfl | rfl <;> trivial

/-! ### Who waits in public tells what is in his text

The rules that wait at a space are listed there, and a rule can read such a list. -/

/-- **A stranger finds the new space in the text of a waiting rule.** Nobody put its name into an atom: the owner only
waits in public for something that he will answer in the new space. The stranger reads the list, and leaves a message in
the new space. -/
theorem listed : (stores does).Run {waits watch, waits look}
    [fires watch (opening 2 {waits (watching 2)}),
      fires look ⟨0, {waits (watching 2)}, {.data (msg 2 7)}, fun _ => false⟩] {waits (watching 2), .data (msg 2 7)} ∧
    places.GoesByText look ⟨0, {waits (watching 2)}, {.data (msg 2 7)}, fun _ => false⟩ ∧
      ¬ places.Names (waits look) 2 := by
  refine ⟨.cons (m := {waits (watching 2), waits look}) ⟨.await ⟨2, rfl⟩, by decide, by decide⟩
    (.cons ⟨.await ⟨2, rfl⟩, by decide, by decide⟩ (.nil _)),
    ⟨fun x uses => ?_, fun x makes n names => ?_, fun x no => by cases no⟩, by decide⟩
  · obtain rfl : x = waits (watching 2) := by simpa [Rule.redex] using uses
    exact ⟨0, ⟨_, List.mem_singleton_self _, rfl⟩, .text rfl⟩
  · obtain rfl := Multiset.mem_singleton.mp makes
    obtain rfl : 2 = n := names.elim id False.elim
    exact .found (x := waits (watching 2)) (p := 0) (by simp [Rule.redex]) ⟨_, List.mem_singleton_self _, rfl⟩
      (.text rfl) ⟨_, List.mem_singleton_self _, Or.inr rfl⟩

end NewSpaceControls

#print axioms space_private_until_told
#print axioms private_among_atoms
#print axioms new_space_private
#print axioms stranger_notices_nothing
#print axioms new_is_another
#print axioms NewSpaceControls.two_private_talks
#print axioms NewSpaceControls.after_disclosure
#print axioms NewSpaceControls.in_one_firing
#print axioms NewSpaceControls.learn_byText
#print axioms NewSpaceControls.fetch_byText
#print axioms NewSpaceControls.public_word
#print axioms NewSpaceControls.stranger_hears_nothing
#print axioms NewSpaceControls.talks_are_quiet
#print axioms NewSpaceControls.listed

end Mettapedia.GSLT.Coordination.InteractionLaws.WaitingRules
