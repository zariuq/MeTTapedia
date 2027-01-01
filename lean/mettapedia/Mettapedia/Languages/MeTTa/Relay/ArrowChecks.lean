module

public import Mettapedia.Languages.MeTTa.Relay.RequestFrontier
public import Mettapedia.GSLT.Core.NonFactorization

/-!
# Ordinary arrow checks on Relay replies

A declaration can type a symbolic application for an ordinary client.
The client receives that very application. The original judgment remains
open, so it cannot use this permission as a proof of an inhabitant.

The clause test concerns the whole application both before and after the
input checks. These two forms can have different matching clauses.
The following results separate a change of clauses from a change of the
declaration, the operand checks or the producer itself.

For a client with an explicit fallback, a successful producer can
still leave no results after its arm runs. We characterize when that
distinction can be recovered, and how to preserve it across alternatives.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.ArrowChecks

open Handler

variable {Q A B X : Type} {R : Q → Type}

/-- An established ordinary arrow with checked operands supplies the
written and effective calls together. The range comparison concerns
the declared result and the caller's domain. It carries no authority
to change the direct verdict about a proof. -/
structure Reading (A X : Type) where
  direct : A → Verdict Unit
  calls : A → Option (X × X)
  compareRange : A → Verdict Unit

abbrev Clause (X : Type) := X → Verdict Bool

/-- Only definite mismatches rule a clause out. -/
def apart (r : Clause X) (p : X × X) : Bool :=
  decide (r p.1 = .ok false ∧ r p.2 = .ok false)

def check (d : Reading A X) (rules : List (Clause X)) (a : A) : Verdict Unit :=
  match d.direct a with
  | .waiting =>
    match d.calls a with
    | none => .waiting
    | some p => if rules.all (fun r => apart r p) then d.compareRange a else .waiting
  | v => v

def Supported (d : Reading A X) (rules : List (Clause X)) (a : A) : Prop :=
  d.direct a = .ok () ∨
    (d.direct a = .waiting ∧ d.compareRange a = .ok () ∧ ∃ x y, d.calls a = some (x, y) ∧
      ∀ r ∈ rules, r x = .ok false ∧ r y = .ok false)

private theorem decided_iff (d : Reading A X) (rules : List (Clause X)) (a : A)
    (v : Verdict Unit) (decided : v ≠ .waiting) :
    check d rules a = v ↔ d.direct a = v ∨
      (d.direct a = .waiting ∧ d.compareRange a = v ∧
        ∃ x y, d.calls a = some (x, y) ∧
          ∀ r ∈ rules, r x = .ok false ∧ r y = .ok false) := by
  cases h : d.direct a with
  | bad | ok => simp [check, h]
  | waiting =>
    cases hc : d.calls a with
    | none => simp [check, h, hc, Ne.symm decided]
    | some p =>
      obtain ⟨x, y⟩ := p
      simp [check, h, hc, Ne.symm decided, List.all_eq_true, apart]
      split
      · exact ⟨fun ok => ⟨ok, ‹∀ r ∈ rules, _›⟩, And.left⟩
      · exact iff_of_false (Ne.symm decided) (fun ok => ‹¬∀ r ∈ rules, _› ok.2)

theorem check_iff (d : Reading A X) (rules : List (Clause X)) (a : A) :
    check d rules a = .ok () ↔ Supported d rules a :=
  decided_iff d rules a _ (by decide)

/-- In the absence of a direct refutation, a disagreement between
the types can reach the caller only when the two forms both miss
every clause. In particular a missing comparison cannot reject. -/
theorem rejection_iff (d : Reading A X) (rules : List (Clause X)) (a : A) :
    check d rules a = .bad ↔ d.direct a = .bad ∨
      (d.direct a = .waiting ∧ d.compareRange a = .bad ∧
        ∃ x y, d.calls a = some (x, y) ∧
          ∀ r ∈ rules, r x = .ok false ∧ r y = .ok false) :=
  decided_iff d rules a _ (by decide)

/-- A failed arrow check returns its own diagnostic. Neither kind of
diagnostic supplies a successful operand to the continuation. -/
def screen (g : A → Verdict Unit) : Verdict A → Verdict A
  | .ok a => match g a with
    | .ok _ => .ok a
    | .bad => .bad
    | .waiting => .waiting
  | .bad => .bad
  | .waiting => .waiting

theorem ordered_iff (g : A → Verdict Unit) (xs : List (Verdict A)) :
    xs.map (screen g) = xs ↔ ∀ a, .ok a ∈ xs → g a = .ok () := by
  have fixed : xs.map (screen g) = xs ↔ ∀ v ∈ xs, screen g v = v := by
    simpa only [List.map_id, id_eq] using
      (List.map_inj_left (l := xs) (f := screen g) (g := id))
  rw [fixed]
  constructor
  · intro h a ha
    have same := h (.ok a) ha
    cases e : g a <;> simp [screen, e] at same ⊢
  · intro h v hv
    cases v with
    | bad | waiting => rfl
    | ok a => simp [screen, h a hv]

theorem bag_iff (g : A → Verdict Unit) (xs : Multiset (Verdict A)) :
    xs.map (screen g) = xs ↔ ∀ a, .ok a ∈ xs → g a = .ok () := by
  constructor
  · intro same a ha
    rw [← same, Multiset.mem_map] at ha
    obtain ⟨v, _, h⟩ := ha
    cases v with
    | bad | waiting => contradiction
    | ok b =>
      cases e : g b <;> simp [screen, e] at h
      subst a
      exact e
  · intro h
    induction xs using Quotient.inductionOn with
    | _ ys =>
      change (↑(ys.map (screen g)) : Multiset (Verdict A)) = ↑ys
      rw [(ordered_iff g ys).mpr h]

/-- One possible observer runs a fallback once on an empty producer.
The value arms are arbitrary, including arms with no results. -/
def casesOf (k : A → Multiset (Verdict B)) (empty : Multiset (Verdict B))
    (xs : Multiset (Verdict A)) : Multiset (Verdict B) :=
  if xs.card = 0 then empty else xs.bind (dispatch k)

theorem rejected_arm (k : A → Multiset (Verdict B)) (empty : Multiset (Verdict B))
    (xs : Multiset (Verdict A)) :
    casesOf k empty (.bad ::ₘ xs) = .bad ::ₘ xs.bind (dispatch k) := by
  simp [casesOf, dispatch]

theorem waiting_arm (k : A → Multiset (Verdict B)) (empty : Multiset (Verdict B))
    (xs : Multiset (Verdict A)) :
    casesOf k empty (.waiting ::ₘ xs) = .waiting ::ₘ xs.bind (dispatch k) := by
  simp [casesOf, dispatch]

section Selection
open Mettapedia.GSLT.Core.NonFactorization

/-- No input in this part, or the combined results of the arms reached.
`some 0` still records a hit. Only a closed collection can trigger a fallback. -/
def selected (k : A → Multiset (Verdict B)) (xs : Multiset (Verdict A)) :
    Option (Multiset (Verdict B)) :=
  if xs.card = 0 then none else some (xs.bind (dispatch k))

/-- Summaries from two alternatives can be merged before choosing a fallback. -/
theorem selected_add (k : A → Multiset (Verdict B)) (xs ys : Multiset (Verdict A)) :
    selected k (xs + ys) = Option.merge (· + ·) (selected k xs) (selected k ys) := by
  by_cases hx : xs.card = 0
  · rw [Multiset.card_eq_zero.mp hx, zero_add]
    simp [selected]
  by_cases hy : ys.card = 0
  · rw [Multiset.card_eq_zero.mp hy, add_zero]
    simp [selected]
  simp [selected, hx, hy, Nat.add_eq_zero_iff, Multiset.add_bind]

theorem finish_selected (k : A → Multiset (Verdict B)) (empty : Multiset (Verdict B))
    (xs : Multiset (Verdict A)) :
    (selected k xs).getD empty = casesOf k empty xs := by
  unfold selected casesOf
  split <;> rfl

/-- Equality of these summaries is precisely indistinguishability by every
fallback. Two probes suffice, even when the value type has no inhabitants. -/
theorem selected_iff (k : A → Multiset (Verdict B)) (xs ys : Multiset (Verdict A)) :
    selected k xs = selected k ys ↔ ∀ d, casesOf k d xs = casesOf k d ys := by
  simp only [← finish_selected]
  constructor
  · intro h d
    rw [h]
  intro h
  have zero := h 0
  have wait := h {.waiting}
  cases a : selected k xs <;> cases b : selected k ys <;>
    simp [a, b] at zero wait ⊢
  · exact (Multiset.singleton_ne_zero _ (wait.trans zero.symm)).elim
  · exact (Multiset.singleton_ne_zero _ (wait.symm.trans zero)).elim
  · exact zero

private theorem kept (k : A → Multiset (Verdict B)) (total : ∀ a, k a ≠ 0)
    (xs : Multiset (Verdict A)) :
    (xs.bind (dispatch k)).card = 0 ↔ xs.card = 0 := by
  induction xs using Multiset.induction with
  | empty => simp
  | cons v xs _ =>
    have nonempty : (dispatch k v).card ≠ 0 := by
      rw [Ne, Multiset.card_eq_zero]
      cases v <;> simp [dispatch, total]
    simp [Multiset.cons_bind, Nat.add_eq_zero_iff, nonempty]

/-- With a fixed reply service, the bag after an ordinary continuation
determines the fallback observation exactly in these two cases. Waiting
and rejected replies remain visible. No order or effect trace is asserted. -/
theorem continuation_iff (s : Server R) (k : A → Program Q R B)
    (d : Multiset (Verdict B)) :
    Factors (fun p => observe s (continueWith k p))
      (fun p => casesOf (fun a => observe s (k a)) d (observe s p)) ↔
      d = 0 ∨ ∀ a, observe s (k a) ≠ 0 := by
  constructor
  · intro recover
    refine or_iff_not_imp_left.mpr fun visible a lost => visible ?_
    have same := recover.constantOnFibers .fail (.ret a)
      (by simp [observe_bind, observe, dispatch, lost])
    simpa [observe, casesOf, dispatch, lost] using same
  · rintro (rfl | total)
    · refine ⟨id, fun p => ?_⟩
      simp only [id_eq, observe_bind, casesOf]
      split
      · rename_i h
        rw [Multiset.card_eq_zero.mp h, Multiset.zero_bind]
      · rfl
    · refine ⟨fun ys => if ys.card = 0 then d else ys, fun p => ?_⟩
      simp only [observe_bind, casesOf, kept _ total]

-- A waiting consumer always leaves a visible verdict.
example (s : Server R) (q : Q) (blocked : s q = {.waiting})
    (d : Multiset (Verdict B)) (h : A → R q → Program Q R B) :
    let k := fun a => Program.ask q (h a)
    Factors (fun p => observe s (continueWith k p))
      (fun p => casesOf (fun a => observe s (k a)) d (observe s p)) := by
  intro k
  apply (continuation_iff s k d).mpr
  right
  intro a
  simp [k, observe, blocked, dispatch]

-- A single discarded value prevents recovery for a visible fallback.
example (s : Server R) (b : B) :
    let k := fun _ : Bool => (Program.fail : Program Q R B)
    ¬ Factors (fun p => observe s (continueWith k p))
      (fun p => casesOf (fun a => observe s (k a)) {.ok b} (observe s p)) := by
  intro k h
  rcases (continuation_iff s k _).mp h with gone | total
  · exact Multiset.singleton_ne_zero _ gone
  · exact total true rfl

end Selection

private theorem probe_case (xs : Multiset (Verdict A)) :
    casesOf (fun a => {.ok a}) 0 xs = xs := by
  have act : dispatch (fun a : A => {Verdict.ok a}) = fun v => {v} := by
    funext v
    cases v <;> rfl
  unfold casesOf
  split
  · exact (Multiset.card_eq_zero.mp ‹_›).symm
  · rw [act]
    change (xs.bind fun v => {id v}) = xs
    rw [Multiset.bind_singleton, Multiset.map_id]

def Transparent (g : A → Verdict Unit) (p : Program Q R A) : Prop :=
  ∀ (s : Server R) (B : Type) (k : A → Multiset (Verdict B)) (empty : Multiset (Verdict B)),
    casesOf k empty ((observe s p).map (screen g)) = casesOf k empty (observe s p)

theorem clients_iff (g : A → Verdict Unit) (p : Program Q R A) :
    Transparent g p ↔ ∀ (s : Server R) (a : A), .ok a ∈ observe s p → g a = .ok () := by
  constructor
  · intro h s
    have once := h s A (fun a => {.ok a}) 0
    rw [probe_case, probe_case] at once
    exact (bag_iff ..).mp once
  · intro h s B k empty
    rw [(bag_iff ..).mpr (h s)]

/-- An arrow check can be erased for all case clients precisely when a
reason can be attached at every possible return, including returns after
different replies to repeated requests. -/
theorem erasure_iff (d : Reading A X) (rules : List (Clause X)) (p : Program Q R A) :
    Transparent (check d rules) p ↔
      Nonempty (AllResults.Reasons (fun a => PLift (Supported d rules a)) p) := by
  rw [clients_iff, AllResults.exact_reasons]
  simp [check_iff]

/-- A new rule matters exactly at the exposed, unresolved calls.
An added match on either reading invalidates the permission. -/
theorem extension_iff (d : Reading A X) (rules extra : List (Clause X))
    (p : Program Q R A) (old : Transparent (check d rules) p) :
    Transparent (check d (rules ++ extra)) p ↔
      ∀ (s : Server R) (a : A), .ok a ∈ observe s p → d.direct a = .waiting →
        ∀ x y, d.calls a = some (x,y) → ∀ r ∈ extra, r x = .ok false ∧ r y = .ok false := by
  rw [clients_iff] at old ⊢
  constructor
  · intro h s a ha pending x y read
    have ok := (check_iff ..).mp (h s a ha)
    rcases ok with ready | ⟨_,_,u,v,seen,no⟩
    · simp [ready] at pending
    · rw [read] at seen
      cases seen
      exact fun r hr => no r (List.mem_append_right _ hr)
  · intro h s a ha
    apply (check_iff ..).mpr
    rcases (check_iff ..).mp (old s a ha) with ready | ⟨pending,agree,x,y,read,no⟩
    · exact .inl ready
    · refine .inr ⟨pending,agree,x,y,read,?_⟩
      intro r hr
      exact (List.mem_append.mp hr).elim (no r) (h s a ha pending x y read r)

/-- A runtime permission can justify erasing a mathematical check only
if no reachable reply still needed the symbolic reading. -/
theorem direct_iff (d : Reading A X) (rules : List (Clause X))
    (p : Program Q R A) (old : Transparent (check d rules) p) :
    Transparent d.direct p ↔
      ∀ (s : Server R) (a : A), .ok a ∈ observe s p → d.direct a ≠ .waiting := by
  rw [clients_iff] at old ⊢
  constructor
  · intro yes s a ha
    rw [yes s a ha]
    simp
  · intro no s a ha
    exact ((check_iff ..).mp (old s a ha)).resolve_right fun h => no s a ha h.1

section Live

open AllResults RetainedAnswers RequestFrontier

/-- In a fixed context a request asks for permission to pass an already
evaluated value. Absence of a decision leaves the request suspended. -/
def decisions (g : A → Verdict Unit) : Known (fun _ : A => Bool) := fun a =>
  match g a with
  | .ok _ => some true
  | .bad => some false
  | .waiting => none

abbrev Client (A B : Type) := A → Program A (fun _ => Bool) (Verdict B)

def guarded (k : Client A B) (a : A) : Program A (fun _ => Bool) (Verdict B) :=
  .ask a fun pass => if pass then k a else .ret .bad

/-- Resuming an interrupted check directly in its client is safe for
every client exactly at a supported return. Even a client with no
further requests can distinguish early entry from a proper pause. -/
theorem enter_iff (d : Reading A X) (rules : List (Clause X)) (a : A) :
    (∀ (B : Type) (k : Client A B),
      run (decisions (check d rules)) (guarded k a) =
        run (decisions (check d rules)) (k a)) ↔ Supported d rules a := by
  rw [← check_iff]
  constructor
  · intro test
    specialize test A (fun x => .ret (.ok x))
    cases h : check d rules a <;> simp [guarded, run, decisions, h] at test ⊢
  · intro ok B k
    simp [guarded, run, decisions, ok]

/-- The old reads include failed paths. A check that was already
answered must keep its decision. Only a positive reply can have made
additional reads inside the client. -/
theorem reuse_iff (old more : A → Verdict Unit) (k : Client A B) (a : A)
    {r : Reads (fun _ : A => Bool)} {f : Tree A (fun _ => Bool) (Verdict B)}
    (h : Runs (decisions old) r (guarded k a) f) :
    (∃ next, Resumes (decisions more) f next) ↔
      Current (decisions more) r ∧
      (old a ≠ .waiting → more a = old a) ∧
      (old a = .ok () → Preserves (decisions old) (decisions more) (k a)) := by
  rw [h.reusable]
  cases ho : old a <;> cases hn : more a <;>
    simp [guarded, Preserves, decisions, ho, hn]

/-- When a missing declaration arrives, only the saved question and its
unentered client remain. A refused check emits one rejection, even if the
client would have failed or yielded several answers. -/
theorem deliver (old more : A → Verdict Unit) (k : Client A B) (a : A)
    (openAt : old a = .waiting) :
    (pending (run (decisions old) (guarded k a))).bind (wake (decisions more)) =
      match more a with
      | .ok _ => run (decisions more) (k a)
      | .bad => {.answer .bad}
      | .waiting => {.wait a (fun pass => if pass then k a else .ret .bad)} := by
  cases h : more a <;> simp [guarded, pending, run, wake, decisions, openAt, h]

/-- The two whole calls whose neutrality was used by each completed
symbolic check. A direct judgment owes no absence check. -/
def exposed (d : Reading A X) (f : Tree A (fun _ => Bool) B) : Set X :=
  {x | ∃ i ∈ f.consumed, d.direct i.1 = .waiting ∧
    ∃ u v, d.calls i.1 = some (u, v) ∧ (x = u ∨ x = v)}

/-- The missing declaration may arrive. Only the readings that supplied
an earlier decision are fixed. -/
def SameInputs (d e : Reading A X) (f : Tree A (fun _ => Bool) B) : Prop :=
  ∀ i ∈ f.consumed, e.direct i.1 = d.direct i.1 ∧
    (d.direct i.1 = .waiting →
      e.calls i.1 = d.calls i.1 ∧ e.compareRange i.1 = d.compareRange i.1)

private theorem kept_iff {d e : Reading A X} {rs : List (Clause X)}
    {a : A} {b : Bool} (had : decisions (check d rs) a = some b)
    (same : e.direct a = d.direct a ∧
      (d.direct a = .waiting → e.calls a = d.calls a ∧ e.compareRange a = d.compareRange a))
    (now : List (Clause X)) :
    decisions (check e now) a = some b ↔
      (d.direct a = .waiting → ∀ u v, d.calls a = some (u, v) →
        ∀ rule ∈ now, rule u = .ok false ∧ rule v = .ok false) := by
  cases h : d.direct a with
  | bad | ok => simp [decisions, check, same.1, h] at had ⊢; exact had
  | waiting =>
    obtain ⟨eq, range⟩ := same.2 h
    cases ht : d.calls a with
    | none => simp [decisions, check, h, ht] at had
    | some p =>
      obtain ⟨x, y⟩ := p
      simp only [decisions, check, h, ht] at had
      by_cases was : rs.all (fun r => apart r (x, y)) = true
      · rw [ite_eq_left was] at had
        simp only [decisions, check, same.1, h, eq, ht, range]
        by_cases clear : now.all (fun r => apart r (x, y)) = true
        · rw [ite_eq_left clear]
          simp [had]
          simpa [apart] using clear
        · rw [ite_eq_right clear]
          simp
          simpa [apart] using clear
      · rw [ite_eq_right was] at had
        contradiction

/-- An arbitrary replacement of the list of clauses preserves the
entire saved search precisely when each replacement clause definitely
misses every exposed operand. A suspended question is then retried,
even when the old search had no successful answers. -/
theorem revise_iff {d e : Reading A X} {rs : List (Clause X)}
    {f : Tree A (fun _ => Bool) B}
    (had : Current (decisions (check d rs)) f.consumed) (same : SameInputs d e f)
    (now : List (Clause X)) :
    (∃ next, Resumes (decisions (check e now)) f next) ↔
      ∀ x ∈ exposed d f, ∀ rule ∈ now, rule x = .ok false := by
  rw [Tree.resume_iff]
  constructor
  · rintro ok x ⟨i, hi, wait, u, v, eq, alt⟩ rule member
    have both := (kept_iff (had i hi) (same i hi) now).mp (ok i hi) wait u v eq rule member
    rcases alt with rfl | rfl
    · exact both.1
    · exact both.2
  · intro ok i hi
    apply (kept_iff (had i hi) (same i hi) now).mpr
    intro wait u v eq rule member
    exact ⟨ok u ⟨i, hi, wait, u, v, eq, .inl rfl⟩ rule member,
           ok v ⟨i, hi, wait, u, v, eq, .inr rfl⟩ rule member⟩

/-- A waiting check stores a continuation at both possible replies.
The successful path includes its positive reply even if the client
itself fails, so a rejection cannot stand in for entering that path. -/
def waiting (r : Reads (fun _ : A => Bool)) (k : Client A B) (a : A) :
    Tree A (fun _ => Bool) (Verdict B) :=
  .wait a (fun pass => if pass then k a else .ret .bad) r

theorem enter_after_edit_iff {d e : Reading A X} {rs : List (Clause X)}
    {r : Reads (fun _ : A => Bool)} {k : Client A B} {a : A}
    {p : Program A (fun _ => Bool) (Verdict B)}
    (origin : Runs (decisions (check d rs)) [] p (waiting r k a))
    (same : SameInputs d e (waiting r k a)) (now : List (Clause X)) :
    (∃ next, Resumes (decisions (check e now)) (waiting r k a) next ∧
      Runs (decisions (check e now)) (⟨a, true⟩ :: r) (k a) next) ↔
      (∀ x ∈ exposed d (waiting r k a), ∀ rule ∈ now, rule x = .ok false) ∧
      Supported e now a := by
  have resume := revise_iff (origin.current (by simp [Current])) same now
  constructor
  · rintro ⟨next, visit, entered⟩
    refine ⟨resume.mp ⟨_, visit⟩, (check_iff ..).mp ?_⟩
    have reads : Current (decisions (check e now)) next.consumed := by
      cases visit with | wake current run => exact run.current current
    have ok : decisions (check e now) a = some true :=
      reads ⟨a, true⟩ (entered.keeps_read _ (List.mem_cons_self ..))
    cases h : check e now a <;> simp [decisions, h] at ok ⊢
  · rintro ⟨clear, supported⟩
    have current := (Tree.resume_iff ..).mp (resume.mpr clear)
    have ok : decisions (check e now) a = some true := by
      simp [decisions, (check_iff ..).mpr supported]
    obtain ⟨next, entered⟩ := realizes (decisions (check e now)) (⟨a,true⟩ :: r) (k a)
    exact ⟨next, .wake current (.reply ok entered), entered⟩

/-- The least set of heads to watch for arbitrary edits outside it.
Here the observation is a neutrality check only. An old clause may
disappear, be repeated or change position. A new named clause can do
anything on its own head. New open clauses require a separate check. -/
theorem protect_iff {H : Type} [DecidableEq H] (key : X → H) (watched : Set H)
    {d : Reading A X} {rs : List (Clause X)}
    {f : Tree A (fun _ => Bool) B} {p : Program A (fun _ => Bool) B}
    (run : Runs (decisions (check d rs)) [] p f) :
    (∀ now : List (Clause X),
      (∀ r ∈ now, r ∈ rs ∨ ∃ h ∉ watched, ∀ x, key x ≠ h → r x = .ok false) →
      ∃ next, Resumes (decisions (check d now)) f next) ↔
      ∀ x ∈ exposed d f, key x ∈ watched := by
  have current := run.current (by simp [Current])
  have same : SameInputs d d f := fun _ _ => ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩
  have old := (revise_iff current same rs).mp ((Tree.resume_iff ..).mpr current)
  constructor
  · intro keeps x hx
    by_contra miss
    let hit : Clause X := fun y => .ok (decide (key y = key x))
    have allowed : ∀ r ∈ [hit], r ∈ rs ∨
        ∃ h ∉ watched, ∀ y, key y ≠ h → r y = .ok false := by
      intro r hr
      obtain rfl := List.mem_singleton.mp hr
      exact .inr ⟨key x, miss, fun y ne => by simp [hit, ne]⟩
    have impossible := (revise_iff current same [hit]).mp
      (keeps [hit] allowed) x hx hit (by simp)
    simp [hit] at impossible
  · intro cover now edits
    apply (revise_iff current same now).mpr
    intro x hx r hr
    rcases edits r hr with prior | ⟨h, away, localRule⟩
    · exact old x hx r prior
    · exact localRule x (fun eq => away (eq ▸ cover x hx))

end Live

section
-- At input zero the two presentations differ in both positions.
-- The client can observe the two occurrences independently.
private def numeral : Reading Nat (Nat × Nat) where
  direct := fun _ => .waiting
  calls := fun n => some ((n, n), (n+1, n+1))
  compareRange := fun _ => .ok ()

private def atPair (x y : Nat) : Clause (Nat × Nat) :=
  fun p => .ok (p == (x,y))

private def twice : Program Unit (fun _ => Bool) Nat := .choose (.ret 0) (.ret 0)

example : Transparent (check numeral [atPair 0 1]) twice ∧
    ¬Transparent (check numeral [atPair 0 1, atPair 1 1]) twice ∧
    ¬Transparent numeral.direct twice := by
  have previous : Transparent (check numeral [atPair 0 1]) twice := by
    rw [clients_iff]
    intro s a hit
    simp [twice, observe] at hit
    subst a
    decide +kernel
  have hit : Verdict.ok 0 ∈ observe (fun _ => 0) twice := by simp [twice, observe]
  refine ⟨previous, ?_, ?_⟩
  · intro next
    have clipped := (extension_iff numeral [atPair 0 1] [atPair 1 1] twice previous).mp next
    have no := clipped _ 0 hit rfl _ _ rfl (atPair 1 1) (by simp)
    exact (by decide +kernel : atPair 1 1 (1,1) ≠ .ok false) no.2
  · intro direct
    exact (direct_iff _ _ _ previous).mp direct _ 0 hit rfl

example (k : Nat → Multiset (Verdict Nat)) (empty : Multiset (Verdict Nat)) :
    casesOf k empty ((observe (fun _ => 0) twice).map
      (screen (check numeral [atPair 1 1]))) = {.waiting, .waiting} := by
  have blocked : screen (check numeral [atPair 1 1]) (.ok 0) = .waiting := by decide +kernel
  simp [twice, observe, casesOf, blocked, dispatch]

-- The producer passed its type check and then failed. Its collector
-- observed no rows. Adding a rule for either spelling spoils its
-- earlier read. A disjoint clause leaves the empty answer valid.
open RequestFrontier in
example :
    let p : Program Nat (fun _ => Bool) Nat := .ask 0 fun _ => .fail
    let f : Tree Nat (fun _ => Bool) Nat := .noneLeft [⟨0, true⟩]
    let reading := fun rules => decisions (check numeral rules)
    Runs (reading []) [] p f ∧ visible f = 0 ∧
      Resumes (reading [atPair 0 1]) f f ∧
      (¬ ∃ next, Resumes (reading [atPair 0 0]) f next) ∧
      (¬ ∃ next, Resumes (reading [atPair 1 1]) f next) := by
  intro p f reading
  refine ⟨.reply (a := true) rfl .failed, rfl, .still ?_, ?_, ?_⟩
  · simp [Current, reading, decisions, check, numeral, atPair, apart]
  · rw [Tree.resume_iff]
    simp [f, Tree.consumed, Current, reading, decisions, check, numeral, atPair, apart]
  · rw [Tree.resume_iff]
    simp [f, Tree.consumed, Current, reading, decisions, check, numeral, atPair, apart]

-- A suspended match must not be interpreted as a known mismatch.
example : check numeral [fun _ => .waiting] 0 = .waiting := by decide +kernel

example : check {numeral with compareRange := fun _ => .bad} [atPair 0 1] 0 = .bad ∧
    check {numeral with compareRange := fun _ => .bad} [atPair 1 1] 0 = .waiting ∧
    check {numeral with compareRange := fun _ => .waiting} [] 0 = .waiting := by decide +kernel
end

end Mettapedia.Languages.MeTTa.Relay.ArrowChecks

#print axioms Mettapedia.Languages.MeTTa.Relay.ArrowChecks.erasure_iff
#print axioms Mettapedia.Languages.MeTTa.Relay.ArrowChecks.selected_add
#print axioms Mettapedia.Languages.MeTTa.Relay.ArrowChecks.selected_iff
#print axioms Mettapedia.Languages.MeTTa.Relay.ArrowChecks.continuation_iff
#print axioms Mettapedia.Languages.MeTTa.Relay.ArrowChecks.rejection_iff
#print axioms Mettapedia.Languages.MeTTa.Relay.ArrowChecks.extension_iff
#print axioms Mettapedia.Languages.MeTTa.Relay.ArrowChecks.enter_iff
#print axioms Mettapedia.Languages.MeTTa.Relay.ArrowChecks.reuse_iff
#print axioms Mettapedia.Languages.MeTTa.Relay.ArrowChecks.deliver
#print axioms Mettapedia.Languages.MeTTa.Relay.ArrowChecks.revise_iff
#print axioms Mettapedia.Languages.MeTTa.Relay.ArrowChecks.protect_iff
#print axioms Mettapedia.Languages.MeTTa.Relay.ArrowChecks.enter_after_edit_iff
#print axioms Mettapedia.Languages.MeTTa.Relay.RequestFrontier.Runs.closed_iff
