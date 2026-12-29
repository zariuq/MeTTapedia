module

public import Mettapedia.Languages.MeTTa.Relay.OpenAnswers

/-!
# Combining answers with open conditions

A continuation can be run separately for each proposed argument. Its
solver need not be the one that proposed the argument. A pair of results
can be used together exactly when one lawful world extends both records.
Even disjoint records may be incompatible under the laws.

For existence, a careful solver suffices. For multiplicities the exact
local test is to offer the actual reply once in each compatible world.
Duplicate branches of the program itself still contribute separately.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.AllResults

open Handler

variable {Q A B : Type} {R : Q → Type} {law : Set (∀ q, R q)}

/-- Worlds that can still witness this record of replies. -/
def completions (law : Set (∀ q, R q)) (record : Known R) : Set (∀ q, R q) :=
  {w | w ∈ law ∧ Extends record w}

/-- Two records can be identified for every later strengthening of the
laws exactly when they have the same lawful completions. A law allowing
one world separates any two different sets of completions. -/
theorem completions_eq_iff (left right : Known R) :
    completions law left = completions law right ↔
      ∀ more, Possible (law ∩ more) left ↔ Possible (law ∩ more) right := by
  constructor
  · intro eq more
    constructor
    · rintro ⟨w, ⟨ok, extra⟩, goes⟩
      have h : w ∈ completions law left := ⟨ok, goes⟩
      rw [eq] at h
      exact ⟨w, ⟨ok, extra⟩, h.2⟩
    · rintro ⟨w, ⟨ok, extra⟩, goes⟩
      have h : w ∈ completions law right := ⟨ok, goes⟩
      rw [← eq] at h
      exact ⟨w, ⟨ok, extra⟩, h.2⟩
  · intro same
    ext w
    simpa [completions, Possible, and_assoc] using same {w}

theorem observe_continue_ok (w : ∀ q, R q) (p : Program Q R A)
    (k : A → Program Q R B) (b : B) :
    Verdict.ok b ∈ observe (fixed w) (continueWith k p) ↔
      ∃ a, Verdict.ok a ∈ observe (fixed w) p ∧ Verdict.ok b ∈ observe (fixed w) (k a) := by
  rw [observe_bind, Multiset.mem_bind]
  constructor
  · rintro ⟨response, hit, next⟩
    cases response with
    | ok a => exact ⟨a, hit, next⟩
    | bad | waiting => simp [dispatch] at next
  · rintro ⟨a, hit, next⟩
    exact ⟨.ok a, hit, next⟩

variable [DecidableEq Q] {maybe₁ maybe₂ : Known R → Prop}
    {p : Program Q R A} {known : Known R} {a : A}

/-- In a specified lawful world, asking the solver for all proposals
and retaining those witnessed here recovers the original observation. -/
theorem openAnswer_in_world (careful : Careful law maybe₁) {w : ∀ q, R q}
    (lawful : w ∈ law) :
    (Extends known w ∧ Verdict.ok a ∈ observe (fixed w) p) ↔
      ∃ after, OpenAnswer maybe₁ p known a after ∧ Extends after w := by
  constructor
  · rintro ⟨start, hit⟩
    obtain ⟨after, run, endAt⟩ := byNeed_of_world lawful start hit
    exact ⟨after, ((openAnswer_iff careful).mpr ⟨run, w, lawful, start⟩).1, endAt⟩
  · rintro ⟨after, run, endAt⟩
    have accepted := ((openAnswer_iff careful).mp ⟨run, w, lawful, endAt⟩).1
    exact accepted.holds endAt

/-- Independent proposals for a call and its continuation can be joined
by intersecting their conditions. Both runs start with the original
information. The second program is chosen by the first result. -/
theorem joint_answers_iff (first : Careful law maybe₁) (second : Careful law maybe₂)
    (k : A → Program Q R B) (b : B) :
    (∃ w ∈ law, Extends known w ∧ Verdict.ok b ∈ observe (fixed w) (continueWith k p)) ↔
      ∃ a left right, OpenAnswer maybe₁ p known a left ∧
        OpenAnswer maybe₂ (k a) known b right ∧
        (completions law left ∩ completions law right).Nonempty := by
  constructor
  · rintro ⟨w, ok, start, hit⟩
    obtain ⟨a, got, next⟩ := (observe_continue_ok w p k b).mp hit
    obtain ⟨left, one, leftAt⟩ := (openAnswer_in_world first ok).mp ⟨start, got⟩
    obtain ⟨right, two, rightAt⟩ := (openAnswer_in_world second ok).mp ⟨start, next⟩
    exact ⟨a, left, right, one, two, w, ⟨ok, leftAt⟩, ok, rightAt⟩
  · rintro ⟨a, left, right, one, two, w, ⟨ok, leftAt⟩, _, rightAt⟩
    obtain ⟨start, got⟩ := (openAnswer_in_world first ok).mpr ⟨left, one, leftAt⟩
    have next := (openAnswer_in_world second ok).mpr ⟨right, two, rightAt⟩
    exact ⟨w, ok, start, (observe_continue_ok w p k b).mpr ⟨a, got, next.2⟩⟩

namespace Occurrences

open scoped Classical

/-- Candidate replies can depend on all answers remembered on this path. -/
abbrev Offers (R : Q → Type) := Known R → (q : Q) → Multiset (R q)

/-- Each occurrence retains the equations it needs. Even an impossible
record can survive locally until a later observation rules it out. -/
noncomputable def rows (offer : Offers R) : Program Q R A → Known R → Multiset (A × Known R)
  | .ret a, h => {(a, h)}
  | .fail, _ => 0
  | .choose p q, h => rows offer p h + rows offer q h
  | .ask q k, h => (offer h q).bind fun r =>
      if ∀ s, h q = some s → s = r then rows offer (k r) (learn h q r) else 0

noncomputable def resolve (w : ∀ q, R q) (xs : Multiset (A × Known R)) : Multiset A :=
  xs.bind fun row => if Extends row.2 w then {row.1} else 0

/-- Alternatives refuted by every permitted completion cost work but
contribute no multiplicity. The reply type itself may be infinite. -/
def OncePerWorld (law : Set (∀ q, R q)) (offer : Offers R) : Prop :=
  ∀ h q, ∀ w ∈ law, Extends h w → (offer h q).filter (fun r => w q = r) = {w q}

variable {offer other : Offers R} {w : ∀ q, R q}

private theorem discard (p : Program Q R A) {h : Known R} (impossible : ¬ Extends h w) :
    resolve w (rows offer p h) = 0 := by
  induction p generalizing h with
  | ret | fail => simp [rows, resolve, impossible]
  | choose p q ip iq =>
    simp only [rows, resolve, Multiset.add_bind]
    exact (congrArg₂ (· + ·) (ip impossible) (iq impossible)).trans (zero_add _)
  | ask q k ih =>
    rw [rows, resolve, Multiset.bind_assoc]
    refine (Multiset.bind_congr (g := fun _ => 0) ?_).trans (Multiset.bind_zero _)
    intro r _
    split
    · rename_i same
      exact ih r fun ok => impossible ((extends_learn same).mp ok).2
    · exact Multiset.zero_bind _

/-- Refining the retained answers is a filter on the offers at the
current question. The same completion selects every subsequent reply. -/
theorem ask (q : Q) (k : R q → Program Q R A) (goes : Extends known w) :
    resolve w (rows offer (.ask q k) known) =
      ((offer known q).filter (fun r => w q = r)).bind fun r =>
        resolve w (rows offer (k r) (learn known q r)) := by
  rw [rows, resolve, Multiset.bind_assoc, Multiset.bind_filter]
  apply Multiset.bind_congr
  intro r _
  by_cases e : w q = r
  · have agrees : ∀ s, known q = some s → s = r := fun s hs => (goes q s hs).symm.trans e
    rw [ite_eq_left agrees, ite_eq_left e]
    rfl
  · rw [ite_eq_right e]
    split
    · rename_i same
      exact discard (k r) fun ok => e ((extends_learn same).mp ok).1
    · exact Multiset.zero_bind _

theorem OncePerWorld.realizes (one : OncePerWorld law offer) (ok : w ∈ law)
    (goes : Extends known w) (p : Program Q R A) (past : Past R) :
    resolve w (rows offer p known) = play (fun _ => w) p past := by
  induction p generalizing known past with
  | ret | fail => simp [rows, resolve, play, goes]
  | choose p q ip iq =>
    rw [rows, resolve, Multiset.add_bind, play]
    exact congrArg₂ (· + ·) (ip goes past) (iq goes past)
  | ask q k ih =>
    rw [ask q k goes, one known q w ok goes, Multiset.singleton_bind, play]
    have same : ∀ s, known q = some s → s = w q := fun s hs => (goes q s hs).symm
    exact ih _ ((extends_learn same).mpr ⟨rfl, goes⟩) _

/-- Asking one question and returning its reply detects every missing
or duplicated candidate that any program can observe. -/
theorem exact_iff :
    (∀ (A : Type) (p : Program Q R A) h, ∀ w ∈ law, Extends h w →
       resolve w (rows offer p h) = play (fun _ => w) p []) ↔ OncePerWorld law offer := by
  refine ⟨?_, fun one _ p _ _ ok goes => one.realizes ok goes p []⟩
  intro all h q v ok goes
  have hit := all (R q) (.ask q .ret) h v ok goes
  rw [ask q .ret goes, play, play] at hit
  rw [← hit]
  symm
  refine (Multiset.bind_congr (g := fun r => {r}) ?_).trans ?_
  · intro r hr
    have e := (Multiset.mem_filter.mp hr).2
    have same : ∀ s, h q = some s → s = r := fun s hs => (goes q s hs).symm.trans e
    have extends' := (extends_learn same).mpr ⟨e, goes⟩
    simp [rows, resolve, extends']
  · exact (Multiset.bind_singleton _ id).trans (Multiset.map_id _)

/-- Producer and consumer may enumerate independently from the original
context. A common world joins their rows with all occurrence counts. -/
theorem joint (first : OncePerWorld law offer) (second : OncePerWorld law other)
    (ok : w ∈ law) (goes : Extends known w) (p : Program Q R A) (k : A → Program Q R B) :
    ((resolve w (rows offer p known)).bind fun x =>
      resolve w (rows other (k x) known)) = play (fun _ => w) (continueWith k p) [] := by
  simp only [first.realizes ok goes _ [], second.realizes ok goes _ []]
  suffices ∀ past : Past R, ((play (fun _ => w) p past).bind fun x =>
      play (fun _ => w) (k x) []) = play (fun _ => w) (continueWith k p) past from this []
  intro past
  induction p generalizing past with
  | ret x =>
    rw [play, Multiset.singleton_bind, continueWith]
    apply Multiset.map_injective (f := Verdict.ok) (fun _ _ h => Verdict.ok.inj h)
    rw [play_fixed, play_fixed]
  | fail => simp [play, continueWith]
  | choose p q ip iq => rw [play, Multiset.add_bind, continueWith, play, ip, iq]
  | ask q f ih => rw [play, continueWith, play, ih]

/-- On finite reply types a careful test supplies an exact enumerator.
The test need not recognize every impossible assignment. -/
noncomputable def candidates [∀ q, Fintype (R q)] (maybe : Known R → Prop) : Offers R :=
  fun h q => (Finset.univ.filter fun r => maybe (learn h q r)).val

theorem candidates_exact [∀ q, Fintype (R q)] (safe : Careful law maybe₁) :
    OncePerWorld law (candidates maybe₁) := by
  intro h q v ok goes
  have same : ∀ s, h q = some s → s = v q := fun s hs => (goes q s hs).symm
  have allowed := safe (learn h q (v q)) ⟨v, ok, (extends_learn same).mpr ⟨rfl, goes⟩⟩
  let xs := Finset.univ.filter fun r => maybe₁ (learn h q r)
  have one : xs.filter (fun r => v q = r) = {v q} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun p => p.2.symm, fun e => e.symm ▸ ⟨by simp [xs, allowed], rfl⟩⟩
  exact congrArg Finset.val one

/-- Two occurrences from the source and two copies of a solver reply
give the same visible bag. Only the former has the right multiplicity. -/
theorem double_reply (one : OncePerWorld law offer) (ok : w ∈ law)
    (goes : Extends known w) (q : Q) :
    let twice : Offers R := fun h i => offer h i + offer h i
    let read : Program Q R (R q) := .ask q .ret
    resolve w (rows twice read known) = resolve w (rows offer (.choose read read) known) ∧
      ¬ OncePerWorld law twice := by
  intro twice read
  have doubles : (twice known q).filter (fun r => w q = r) = {w q} + {w q} := by
    rw [show twice known q = _ + _ from rfl, Multiset.filter_add, one known q w ok goes]
  constructor
  · rw [one.realizes ok goes _ [], play, play, play, show read = .ask q .ret from rfl,
        ask q .ret goes, doubles]
    have same : ∀ s, known q = some s → s = w q := fun s hs => (goes q s hs).symm
    have extended := (extends_learn same).mpr ⟨rfl, goes⟩
    simp [rows, resolve, extended]
  · intro valid
    rw [valid known q w ok goes] at doubles
    have counts := congrArg Multiset.card doubles
    simp at counts

end Occurrences

namespace Controls

def seat (guest chair : Fin 3) : Known (fun _ : Fin 3 => Fin 3) :=
  learn (fun _ => none) guest chair

private theorem has_seat (w : Fin 3 → Fin 3) (i j : Fin 3) :
    Extends (seat i j) w ↔ w i = j := by
  rw [seat, extends_learn (by simp)]
  exact and_iff_left (extends_nothing w)

/-- Either of the first two guests can take the first chair. The records
address different questions. Their combination cannot be seated. -/
theorem competing_seats :
    Possible seats (seat 0 0) ∧ Possible seats (seat 1 0) ∧
      ¬ (completions seats (seat 0 0) ∩ completions seats (seat 1 0)).Nonempty ∧
      (completions seats (seat 0 0) ∩ completions seats (seat 1 1)).Nonempty := by
  have one : ![0,1,2] ∈ seats := by change (∀ i j, _) ∧ _; decide
  have two : ![1,0,2] ∈ seats := by change (∀ i j, _) ∧ _; decide
  refine ⟨⟨_, one, (has_seat _ _ _).mpr rfl⟩, ⟨_, two, (has_seat _ _ _).mpr rfl⟩, ?_,
    ![0,1,2], ⟨one, (has_seat _ _ _).mpr rfl⟩, one, (has_seat _ _ _).mpr rfl⟩
  rintro ⟨w, ⟨ok, left⟩, _, right⟩
  exact ok.1 0 1 (by decide) (((has_seat w _ _).mp left).trans ((has_seat w _ _).mp right).symm)

end Controls
end Mettapedia.Languages.MeTTa.Relay.AllResults
