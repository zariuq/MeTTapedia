module

public import Mettapedia.Languages.MeTTa.Relay.RequestFrontier
public import Mettapedia.GSLT.Core.NonFactorization

/-!
# What the open answer bag remembers

The four frontier rules observe answers and unanswered questions with
multiplicity. They forget order, histories, failed leaves and continuations.
Recovery of the next bag under an available reply has a separate criterion.
The result concerns this request language and a fixed future reply table.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.Relay.OpenBag

open Handler AllResults RetainedAnswers RequestFrontier
open Mettapedia.GSLT.Core.NonFactorization

variable {Q A : Type} {R : Q → Type}

inductive Seen : Tree Q R A → Multiset (A ⊕ Q) → Prop where
  | answer {a r} : Seen (.answer a r) {Sum.inl a}
  | asked {q k r} : Seen (.wait q k r) {Sum.inr q}
  | failure {r} : Seen (.noneLeft r) 0
  | both {l h a b} : Seen l a → Seen h b → Seen (.both l h) (a + b)

def project : Branch Q R A → A ⊕ Q
  | .answer a => .inl a
  | .wait q _ => .inr q

/-- A certificate enriches every return, including returns under a
still unanswered request. Forgetting the payload of the proof keeps
each occurrence of both kinds of result. -/
theorem forget_reasons {P : A → Type} (w : Known R) (p : Program Q R A) (h : Reasons P p) :
    ((run w (certify P p h)).map project).map (Sum.map Sigma.fst id) =
      (run w p).map project := by
  induction p with
  | ret | fail => simp [certify, run, project]
  | choose p q ip iq => simp [certify, run, ip, iq]
  | ask q k ih =>
    cases e : w q with
    | none => simp [certify, run, e, project]
    | some a => simpa only [certify, run, e] using ih a (h a)

theorem seen_iff (t : Tree Q R A) (b : Multiset (A ⊕ Q)) :
    Seen t b ↔ (visible t).map project = b := by
  constructor
  · intro h
    induction h with
    | both _ _ l r => simp [visible, l, r]
    | _ => simp [visible, project]
  · rintro rfl
    induction t with
    | answer => simpa [visible, project] using (Seen.answer (R := R))
    | wait => simpa [visible, project] using (Seen.asked (R := R))
    | noneLeft => simpa [visible] using (Seen.failure (R := R))
    | both _ _ l r => simpa [visible] using Seen.both l r

/-- The order-independent reading of every complete or partial derivation
agrees with projection of the request semantics. -/
theorem reading {w : Known R} {r : Reads R} {p : Program Q R A} {t : Tree Q R A}
    (h : Runs w r p t) (b : Multiset (A ⊕ Q)) :
    Seen t b ↔ (run w p).map project = b := by
  rw [seen_iff, h.visible_eq]

theorem unique (t : Tree Q R A) : ∃! b, Seen t b := by
  exact ⟨_, (seen_iff t _).mpr rfl, fun _ h => ((seen_iff _ _).mp h).symm⟩

/-- A completed column may be empty. Every returned value must be in
the receiving domain. No branch may still wait. This judgment says
nothing about ownership or the current validity of earlier reads. -/
inductive Column (accept : A → Prop) : Tree Q R A → Prop where
  | row {x r} : accept x → Column accept (.answer x r)
  | empty {r} : Column accept (.noneLeft r)
  | join {f g} : Column accept f → Column accept g → Column accept (.both f g)

theorem column_iff (accept : A → Prop) {t : Tree Q R A} {b : Multiset (A ⊕ Q)}
    (s : Seen t b) :
    Column accept t ↔ ∀ z ∈ b, Sum.elim accept (fun _ => False) z := by
  induction s with
  | answer =>
    simp
    exact ⟨fun h => by cases h; assumption, .row⟩
  | asked =>
    simp
    intro h
    cases h
  | failure => simp; exact .empty
  | both _ _ l r =>
    simp only [Multiset.mem_add, or_imp, forall_and, ← l, ← r]
    exact ⟨fun h => by cases h; constructor <;> assumption, fun h => .join h.1 h.2⟩

/-- A receiver observes the answers through a map and keeps the questions.
Exactly which such maps still allow it to decide the column condition? -/
def viewed {B : Type} (read : A → B) (t : Tree Q R A) : Multiset (B ⊕ Q) :=
  ((visible t).map project).map (Sum.map read id)

theorem column_view_iff {B : Type} (read : A → B) (accept : A → Prop) :
    Factors (viewed (R := R) read) (Column accept) ↔ Factors read accept := by
  constructor
  · rintro ⟨test, correct⟩
    refine ⟨fun b => test {Sum.inl b}, fun a => ?_⟩
    have h := correct (.answer a [])
    have one : Column accept (Tree.answer (R := R) a []) ↔ accept a := by
      simpa using column_iff accept (Seen.answer (R := R) (a := a) (r := []))
    simpa [viewed, visible, project, one] using h
  · rintro ⟨test, correct⟩
    refine ⟨fun rows => ∀ z ∈ rows, Sum.elim test (fun _ => False) z, fun t => ?_⟩
    apply propext
    rw [column_iff accept ((seen_iff t _).mpr rfl)]
    have same (z : A ⊕ Q) :
        Sum.elim test (fun _ => False) (Sum.map read id z) =
          Sum.elim accept (fun _ => False) z := by
      cases z <;> simp [correct]
    constructor
    · intro h z hz
      rw [← same z]
      exact h _ (Multiset.mem_map.mpr ⟨z, hz, rfl⟩)
    · intro h z hz
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hz
      rw [same]
      exact h x hx

/-- Observing just the answer count cannot tell a residual apart from
a deliverable value. -/
theorem mixed_values {a b : A} (accept : A → Prop) (ok : accept a) (bad : ¬ accept b) :
    ¬ Factors (viewed (R := R) (fun _ : A => ())) (Column accept) := by
  rw [column_view_iff]
  intro h
  exact bad ((h.constantOnFibers a b rfl) ▸ ok)

-- Any allowed pending continuation may occur alone or with other branches.
variable (allowed : (q : Q) → (R q → Program Q R A) → Prop)

def permitted : Branch Q R A → Prop
  | .answer _ => True
  | .wait q k => allowed q k

abbrev Leaf := {b : Branch Q R A // permitted allowed b}

def observation (m : Multiset (Leaf allowed)) : Multiset (A ⊕ Q) :=
  m.map fun x => project x.val

def after (more : Known R) (m : Multiset (Leaf allowed)) : Multiset (A ⊕ Q) :=
  (m.bind fun x => wake more x.val).map project

/-- Sharing a question label suffices to reconstruct the next observation
exactly when no permitted continuation can distinguish the supplied reply
in that observation. Unanswered questions impose no such restriction. -/
theorem after_iff (more : Known R) :
    Factors (observation allowed) (after allowed more) ↔
      ∀ q a, more q = some a →
        ∀ k l, allowed q k → allowed q l →
          (run more (k a)).map project = (run more (l a)).map project := by
  constructor
  · intro h q a reply k l hk hl
    have same := h.constantOnFibers {⟨.wait q k, hk⟩} {⟨.wait q l, hl⟩}
      (by simp [observation, project])
    simpa [after, wake, run, reply] using same
  · intro agree
    have perLeaf : Factors (fun x : Leaf allowed => project x.val)
        (fun x => (wake more x.val).map project) := by
      apply (factors_iff_constantOnFibers_of_nonempty _ _).mpr
      rintro ⟨(x | ⟨q,k⟩),hk⟩ ⟨(y | ⟨r,l⟩),hl⟩ eq
      · simp [project] at eq
        simp [eq]
      · cases eq
      · cases eq
      · simp [project] at eq
        subst r
        cases e : more q with
        | none => simp [wake, run, e, project]
        | some a => simpa [wake, run, e] using agree q a e k l hk hl
    obtain ⟨update, h⟩ := perLeaf
    refine ⟨fun b => b.bind update, fun m => ?_⟩
    simp only [observation, after, Multiset.bind_map, Multiset.map_bind]
    exact Multiset.bind_congr fun x _ => h x

theorem waiting_only :
    Factors (observation allowed) (after allowed (fun _ => none)) := by
  rw [after_iff]
  intro q a h
  cases h

/-- Two waiting branches can ask the same question and use its answer
differently. One publishes it, the other discards the branch. -/
theorem reply_separates :
    let permits := fun (_ : Unit) (k : Bool → Program Unit (fun _ => Bool) Bool) =>
      k = Program.ret ∨ k = (fun _ => .fail)
    ¬ Factors (observation permits) (after permits (fun _ => some true)) := by
  intro permits h
  have eq := (after_iff permits _).mp h () true rfl Program.ret (fun _ => .fail)
    (Or.inl rfl) (Or.inr rfl)
  simp [run] at eq

/-- The observer can count equal answers, even with no equality test on A. -/
theorem duplicate (a : A) (w : Known R) :
    (run w (.choose (.ret a) (.ret a))).map project ≠ (run w (.ret a)).map project := by
  intro eq
  have := congrArg Multiset.card eq
  simp [run] at this

/-- Allow the observer to keep the entire old tree, including histories,
failed leaves and every continuation that is still waiting. Discard the
program and the continuations of calls that have already received replies.
Which changes still allow recovery for *all* programs? A single available
answer suffices to separate the alternatives. -/
theorem recovery_iff (old more : Known R) (answer : A) :
    (∃ update : Tree Q R A → Multiset (A ⊕ Q),
      ∀ p t, Runs old [] p t → update t = (run more p).map project) ↔
      Refines old more := by
  classical
  constructor
  · rintro ⟨update, correct⟩ q a found
    let history : Reads R := [⟨q, a⟩]
    cases reply : more q with
    | none =>
      -- Asking once before a fork and twice after it has the same old
      -- tree. Withdrawal leaves one unanswered occurrence versus two.
      let first : Program Q R A := .ask q fun _ => .choose .fail .fail
      let again : Program Q R A := .ask q fun _ => .fail
      let t : Tree Q R A := .both (.noneLeft history) (.noneLeft history)
      have once : Runs old [] first t := .reply found (.fork .failed .failed)
      have repeated : Runs old [] (.choose again again) t :=
        .fork (.reply found .failed) (.reply found .failed)
      have same := congrArg Multiset.card
        ((correct _ _ once).symm.trans (correct _ _ repeated))
      simp [first, again, run, reply] at same
    | some b =>
      by_cases eq : b = a
      · exact congrArg some eq
      -- Both calls read the same value and fail. Only the first ever
      -- changes its mind if a different value arrives.
      let changed : Program Q R A := .ask q fun x => if x = a then .fail else .ret answer
      let fixed : Program Q R A := .ask q fun _ => .fail
      let t : Tree Q R A := .noneLeft history
      have l : Runs old [] changed t := by
        apply Runs.reply found
        simp only [ite_true]
        exact .failed
      have r : Runs old [] fixed t := .reply found .failed
      have same := congrArg Multiset.card ((correct _ _ l).symm.trans (correct _ _ r))
      simp [changed, fixed, run, reply, eq] at same
  · intro refines
    refine ⟨fun t => ((visible t).bind (wake more)).map project, fun p t h => ?_⟩
    simp only [h.visible_eq, RetainedAnswers.resume p (refines.preserves p)]

#print axioms recovery_iff
#print axioms seen_iff
#print axioms forget_reasons
#print axioms reading
#print axioms unique
#print axioms column_iff
#print axioms column_view_iff
#print axioms mixed_values
#print axioms after_iff
#print axioms reply_separates
#print axioms duplicate

end Mettapedia.Languages.MeTTa.Relay.OpenBag
