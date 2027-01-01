module

public import Mettapedia.Languages.MeTTa.Relay.RequestFrontier
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fintype.Pi

/-!
# Gradual decisions on a family of interpretations

A question has its own reply type. A partial interpretation fixes some
of those replies. A proof for a whole region is a function at *every*
extension. A partial decision tree can stop with a positive proof, a
refutation or no claim. The proof and refutation cases carry different
data even if their printed counts agree.

Asking a new question separates disjoint sets of completions. Reusing an
already fixed address as a fresh split would invalidate the division law.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.PartialInterpretation

open Handler AllResults RetainedAnswers

variable {Q : Type} {R : Q → Type}

abbrev World (R : Q → Type) := ∀ q, R q
abbrev Region (w : Known R) := {u : World R // Extends w u}
abbrev Slice (w : Known R) (p : World R → Prop) := {u : World R // Extends w u ∧ p u}

variable [DecidableEq Q] {w : Known R} {q : Q}

theorem fresh (free : w q = none) (v : R q) (u : World R) :
    Extends (learn w q v) u ↔ u q = v ∧ Extends w u :=
  extends_learn fun _ h => by rw [free] at h; contradiction

def partition (free : w q = none) (p : World R → Prop) :
    Slice w p ≃ Σ v, Slice (learn w q v) p where
  toFun x := ⟨x.1 q,x.1,(fresh free _ _).mpr ⟨rfl,x.2.1⟩,x.2.2⟩
  invFun x := ⟨x.2.1,((fresh free _ _).mp x.2.2.1).2,x.2.2.2⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨v,u,h,b⟩
    obtain rfl := ((fresh free v u).mp h).1
    rfl

def withReply (free : w q = none) (v : R q) (u : World R) (ok : Extends w u) :
    Region (learn w q v) :=
  ⟨Function.update u q v, (fresh free _ _).mpr ⟨by simp, by
    intro i a eq
    by_cases same : i = q
    · subst i; rw [free] at eq; contradiction
    · rw [Function.update_of_ne same, ok i a eq]⟩⟩

def replaceReply (free : w q = none) (a b : R q) :
    Region (learn w q a) ≃ Region (learn w q b) where
  toFun u := withReply free b u.1 (((fresh free a u.1).mp u.2).2)
  invFun u := withReply free a u.1 (((fresh free b u.1).mp u.2).2)
  left_inv u := by
    apply Subtype.ext
    have eq := ((fresh free a u.1).mp u.2).1
    simp [withReply, ← eq]
  right_inv u := by
    apply Subtype.ext
    have eq := ((fresh free b u.1).mp u.2).1
    simp [withReply, ← eq]

variable {P : World R → Type}

/-- A total function inhabiting the evidence family at every extension
or a way of refuting each such inhabitant. Splits bind the reply. -/
inductive Study (P : World R → Type) : Known R → Type where
  | pending {w : Known R} : Study P w
  | accept {w : Known R} : ((u : Region w) → P u.val) → Study P w
  | exclude {w : Known R} : ((u : Region w) → P u.val → Empty) → Study P w
  | split {w : Known R} (q : Q) : w q = none → ((a : R q) → Study P (learn w q a)) → Study P w

inductive Status where
  | yes | no | waiting
  deriving DecidableEq

namespace Study

def observe : {w : Known R} → Study P w → World R → Status
  | _, .pending, _ => .waiting
  | _, .accept _, _ => .yes
  | _, .exclude _, _ => .no
  | _, .split q _ k, u => (k (u q)).observe u

def program : {w : Known R} → Study P w → Program Q R Status
  | _, .pending => .ret .waiting
  | _, .accept _ => .ret .yes
  | _, .exclude _ => .ret .no
  | _, .split q _ k => .ask q fun v => (k v).program

theorem execute (t : Study P w) (u : World R) :
    run (fun i => some (u i)) t.program = {.answer (t.observe u)} := by
  induction t with
  | pending | accept | exclude => rfl
  | split q _ k ih =>
    rw [program, run, observe]
    exact ih _

/-- A partially inspected tree retains the exact request continuation.
Learning more about the world is independent of when that inspection stopped. -/
theorem resumed (t : Study P w) {u : World R} {prior : Known R} (agree : Extends prior u) :
    (run prior t.program).bind (wake (fun i => some (u i))) = {.answer (t.observe u)} := by
  have more : Refines prior (fun i => some (u i)) := fun i v eq => congrArg some (agree i v eq)
  rw [resume _ (more.preserves _), execute]

def prove : {w : Known R} → (t : Study P w) → (u : World R) →
    Extends w u → t.observe u = .yes → P u
  | _, .accept h, u, ok, _ => h ⟨u,ok⟩
  | _, .split q free k, u, ok, yes =>
      (k (u q)).prove u ((fresh free _ _).mpr ⟨rfl,ok⟩) yes
  | _, .exclude _, _, _, h | _, .pending, _, _, h => by cases h

def refute : {w : Known R} → (t : Study P w) → (u : World R) →
    Extends w u → t.observe u = .no → P u → Empty
  | _, .exclude h, u, ok, _ => h ⟨u,ok⟩
  | _, .split q free k, u, ok, no =>
      (k (u q)).refute u ((fresh free _ _).mpr ⟨rfl,ok⟩) no
  | _, .accept _, _, _, h | _, .pending, _, _, h => by cases h

theorem decides (t : Study P w) (u : World R) (ok : Extends w u)
    (done : t.observe u ≠ .waiting) : t.observe u = .yes ↔ Nonempty (P u) := by
  refine ⟨fun h => ⟨t.prove u ok h⟩, ?_⟩
  rintro ⟨v⟩
  cases h : t.observe u with
  | yes => rfl
  | no => exact (t.refute u ok h v).elim
  | waiting => contradiction

end Study


def children (free : w q = none) :
    Region w ≃ Σ v, Region (learn w q v) where
  toFun x := ⟨x.1 q,x.1,(fresh free _ _).mpr ⟨rfl,x.2⟩⟩
  invFun x := ⟨x.2.1,((fresh free _ _).mp x.2.2).2⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨v,u,h⟩
    obtain rfl := ((fresh free v u).mp h).1
    rfl

section Finite
variable [Fintype Q] [∀ q, Fintype (R q)]

theorem width (free : w q = none) (v : R q) :
    Nat.card (Region (learn w q v)) = Nat.card (Region w) / Fintype.card (R q) := by
  have pos : 0 < Fintype.card (R q) := Fintype.card_pos_iff.mpr ⟨v⟩
  have same (a : R q) :
      Nat.card (Region (learn w q a)) = Nat.card (Region (learn w q v)) :=
    Nat.card_congr (replaceReply free a v)
  rw [Nat.card_congr (children free), Nat.card_sigma]
  simp_rw [same]
  rw [Finset.sum_const, Finset.card_univ]
  exact (Nat.mul_div_cancel_left _ pos).symm

omit [DecidableEq Q] in
theorem root :
    Nat.card (Region (R := R) (fun _ => none)) = ∏ q, Fintype.card (R q) := by
  let e : Region (R := R) (fun _ => none) ≃ World R :=
    ⟨Subtype.val, fun u => ⟨u,extends_nothing u⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_pi]
  simp [Nat.card_eq_fintype_card]

namespace Study

/-- Count by passing one integer down the tree. At no point does
this evaluation enumerate all completions of a region. -/
def count (wanted : Status) : {w : Known R} → Study P w → Nat → Nat
  | _, .pending, n => if .waiting = wanted then n else 0
  | _, .accept _, n => if .yes = wanted then n else 0
  | _, .exclude _, n => if .no = wanted then n else 0
  | _, .split key _ k, n => ∑ a, count wanted (k a) (n / Fintype.card (R key))

theorem count_exact (t : Study P w) (wanted : Status) :
    t.count wanted (Nat.card (Region w)) =
      Nat.card (Slice w fun u => t.observe u = wanted) := by
  induction t with
  | @split w q free k ih =>
    rw [count, Nat.card_congr (partition free _), Nat.card_sigma]
    apply Finset.sum_congr rfl
    intro v _
    rw [← width free v, ih v]
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro u
    apply and_congr_right
    intro sub
    change (k v).observe u = wanted ↔ (k (u q)).observe u = wanted
    rw [((fresh free v u).mp sub).1]
  | _ =>
    rw [count]
    split
    next same =>
      symm
      apply Nat.card_congr
      apply Equiv.subtypeEquivRight
      intro u
      simp only [observe, same, and_true]
    next diff =>
      symm
      apply Nat.card_eq_zero.mpr
      left
      exact ⟨fun ⟨u,_,h⟩ => diff h⟩

end Study
end Finite


namespace Study

def Finished (t : Study P w) : Prop :=
  ∀ u, Extends w u → t.observe u ≠ .waiting

variable {V : World R → Type}

/-- "Same" includes the requests at which execution could pause.
The old and new proofs may be completely different. -/
theorem reuse_iff (t : Study P w) :
    (∃ next : Study V w, next.program = t.program) ↔
      ∀ u, Extends w u →
        (t.observe u = .yes → Nonempty (V u)) ∧ (t.observe u = .no → IsEmpty (V u)) := by
  constructor
  · rintro ⟨next,h⟩ u ok
    have same : next.observe u = t.observe u := by
      have eq := next.execute u
      rw [h, execute] at eq
      simpa using eq.symm
    rw [← same]
    exact ⟨fun y => ⟨next.prove u ok y⟩,
      fun n => ⟨fun v => (next.refute u ok n v).elim⟩⟩
  · induction t with
    | pending => exact fun _ => ⟨.pending,rfl⟩
    | accept =>
      intro valid
      exact ⟨.accept (fun u => Classical.choice ((valid u.val u.property).1 rfl)), rfl⟩
    | exclude =>
      intro valid
      exact ⟨.exclude (fun u v => (((valid u.val u.property).2 rfl).false v).elim), rfl⟩
    | @split w q free k ih =>
      intro valid
      have child (v : R q) : ∃ t : Study V (learn w q v), t.program = (k v).program := by
        apply ih v
        intro u ext
        obtain ⟨eq,ok⟩ := (fresh free v u).mp ext
        have h := valid u ok
        rw [observe, eq] at h
        exact h
      choose next same using child
      exact ⟨.split q free next, congrArg (Program.ask q) (funext same)⟩

/-- For a closed tree the criterion reduces to equality of solution
sets on the region. An open tree may ignore changes inside the gap. -/
theorem reuse_finished (t : Study P w) (closed : t.Finished) :
    (∃ next : Study V w, next.program = t.program) ↔
      ∀ u, Extends w u → (Nonempty (P u) ↔ Nonempty (V u)) := by
  rw [reuse_iff]
  constructor
  · intro valid u ok
    have h := valid u ok
    have decide := t.decides u ok (closed u ok)
    refine ⟨fun p => h.1 (decide.mpr p), ?_⟩
    rintro ⟨v⟩
    apply decide.mp
    cases e : t.observe u with
    | yes => rfl
    | no => exact ((h.2 e).false v).elim
    | waiting => exact (closed u ok e).elim
  · intro valid u ok
    refine ⟨fun y => (valid u ok).mp ⟨t.prove u ok y⟩, fun n => ⟨fun v => ?_⟩⟩
    obtain ⟨p⟩ := (valid u ok).mpr ⟨v⟩
    exact (t.refute u ok n p).elim

/-- Resume every open region, leaving both kinds of settled evidence
in place. Different open regions can need completely different jobs. -/
def resumeWith (work : ∀ s, Study P s) : {w : Known R} → Study P w → Study P w
  | w, .pending => work w
  | _, .accept h => .accept h
  | _, .exclude h => .exclude h
  | _, .split q free k => .split q free fun v => resumeWith work (k v)

theorem retains (work : ∀ s, Study P s) (t : Study P w) (u : World R)
    (prior : t.observe u ≠ .waiting) : (t.resumeWith work).observe u = t.observe u := by
  induction t with
  | pending => exact (prior rfl).elim
  | accept | exclude => rfl
  | split _ _ _ ih => exact ih _ prior

theorem finishes (work : ∀ s, Study P s) (total : ∀ s, (work s).Finished) (t : Study P w) :
    (t.resumeWith work).Finished := by
  induction t with
  | pending => exact total _
  | accept | exclude => intro u _; simp [resumeWith,observe]
  | split q free k ih =>
    intro u ok
    exact ih (u q) u ((fresh free _ _).mpr ⟨rfl,ok⟩)

theorem same_decision (t : Study P w) (s : Study V w)
    (a : t.Finished) (b : s.Finished) (u : World R) (ok : Extends w u)
    (equivalent : Nonempty (P u) ↔ Nonempty (V u)) :
    t.observe u = s.observe u := by
  have yes := ((t.decides u ok (a u ok)).trans equivalent).trans (s.decides u ok (b u ok)).symm
  have ht := a u ok
  have hs := b u ok
  revert yes ht hs
  cases t.observe u <;> cases s.observe u <;> simp

section
variable [Fintype Q] [∀ q, Fintype (R q)]

theorem finished_iff (t : Study P w) :
    t.Finished ↔ t.count .waiting (Nat.card (Region w)) = 0 := by
  rw [count_exact, Nat.card_eq_zero]
  constructor
  · exact fun h => .inl ⟨fun ⟨u,ok,eq⟩ => h u ok eq⟩
  · rintro (empty | inf) u ok wait
    · exact empty.false ⟨u,ok,wait⟩
    · exact inf.not_finite inferInstance

theorem exact_result (t : Study P w) (closed : t.Finished) :
    t.count .yes (Nat.card (Region w)) =
       Nat.card (Slice w fun u => Nonempty (P u)) := by
  rw [count_exact]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro u
  exact and_congr_right fun ok => t.decides u ok (closed u ok)

end
end Study

end Mettapedia.Languages.MeTTa.Relay.PartialInterpretation
