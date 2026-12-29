module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.QuantifiedQuotient
public import Mathlib.Order.Setoid.Basic

/-!
# Open evidence for dependent quantification

A positive lower bound needs that many distinct keys with actual
witnesses. A negative answer needs a sealed sort and fewer possible
keys than requested. Keys are computed after asking the dependent body
at the original tuple. Duplicates and alternate representations do
not increase a count, and a pending question is never a negative vote.

Every result holds for every compatible completion of the partial data.
A sealed list may represent infinitely many concrete values.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.Quantified

open Mettapedia.OSLF.MeTTaIL.Syntax

universe u v w

variable {X : Type u} {K : Type v} {S : Reading X} {key : X → K} {k n : ℕ}

namespace Reading

theorem many_weaken {p q : X → Prop} (subset : ∀ x, p x → q x) (h : S.many k p) : S.many k q := by
  induction k generalizing p q with
  | zero => exact True.intro
  | succ k ih =>
    obtain ⟨x,yes,tail⟩ := h
    exact ⟨x,subset x yes,ih (fun _ z => ⟨subset _ z.1,z.2⟩) tail⟩

theorem many_less {p : X → Prop} (h : S.many (k+1) p) : S.many k p := by
  obtain ⟨x,_,tail⟩ := h
  exact many_weaken (fun _ yes => yes.1) tail

theorem many_le {m : ℕ} {p : X → Prop} (le : k ≤ m) (h : S.many m p) : S.many k p := by
  induction le with
  | refl => exact h
  | step _ ih => exact ih (many_less h)

variable (identifies : ∀ x y, S.same x y ↔ key x = key y)
include identifies

theorem many_of_keys {p : X → Prop} {keys : List K} (distinct : keys.Nodup)
    (witness : ∀ a ∈ keys, ∃ x, p x ∧ key x = a) : S.many keys.length p := by
  induction keys generalizing p with
  | nil => exact True.intro
  | cons a rest ih =>
    obtain ⟨x,yes,rfl⟩ := witness a List.mem_cons_self
    obtain ⟨fresh,unique⟩ := List.nodup_cons.mp distinct
    refine ⟨x,yes,ih unique ?_⟩
    intro b mem
    obtain ⟨y,hit,rfl⟩ := witness b (List.mem_cons_of_mem _ mem)
    exact ⟨y,⟨hit,fun eq => fresh (((identifies _ _).mp eq).symm ▸ mem)⟩,rfl⟩

theorem le_of_keys [DecidableEq K] {p : X → Prop} {keys : List K}
    (covers : ∀ x, p x → key x ∈ keys) (h : S.many k p) : k ≤ keys.length := by
  induction k generalizing p keys with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    obtain ⟨x,yes,more⟩ := h
    have present := covers x yes
    have left := ih (keys := keys.erase (key x)) (fun y hy =>
      (List.mem_erase_of_ne (show key y ≠ key x from fun eq => hy.2 ((identifies _ _).mpr eq.symm))).mpr
        (covers y hy.1)) more
    rw [List.length_erase_of_mem present] at left
    have : 0 < keys.length := List.length_pos_of_mem present
    omega

end Reading

/-- A partial answer commits to only the claims it actually makes. -/
def Sound (answer : Option Bool) (p : Prop) : Prop :=
  (answer = some true → p) ∧ (answer = some false → ¬ p)

theorem Sound.settled {v : Option Bool} {p : Prop} {b : Bool} (ok : Sound v p) (h : v = some b) :
    p ↔ b = true := by
  cases b
  · exact iff_of_false (ok.2 h) (by decide)
  · exact iff_of_true (ok.1 h) rfl

theorem Sound.decide {v : Bool} {p : Prop} (ok : v = true ↔ p) : Sound (some v) p := by
  simp [Sound,← ok]

def conjunction : Option Bool → Option Bool → Option Bool
  | some false,_ | _,some false => some false
  | some true,some true => some true
  | _,_ => none

theorem Sound.both {a b : Option Bool} {p q : Prop} (x : Sound a p) (y : Sound b q) :
    Sound (conjunction a b) (p ∧ q) := by
  rcases a with _ | (_|_) <;> rcases b with _ | (_|_) <;> simp_all [Sound,conjunction]

theorem Sound.neg {a : Option Bool} {p : Prop} (x : Sound a p) : Sound (a.map (!·)) (¬p) := by
  cases a with
  | none => simp [Sound]
  | some z => cases z <;> simp_all [Sound]

structure Survey (X : Type u) (K : Type v) where
  key : X → K
  members : TypeExpr → List X
  sealed : TypeExpr → Bool
  test : Formula 0 → X → Option Bool
  step : X → StepLabel → X → Option Bool

namespace Survey

/-- A completion can add answers to open sorts and decide pending
questions. Closing a sort commits only to covering its eligible classes. -/
structure Completion (A : Survey X K) (S : Reading X) : Prop where
  exactKey : ∀ x y, S.same x y ↔ A.key x = A.key y
  compatible : Compatible S (Setoid.ker A.key)
  present : ∀ t x, x ∈ A.members t → S.eligible t x
  cover : ∀ t, A.sealed t → ∀ x, S.eligible t x → ∃ y ∈ A.members t, A.key x = A.key y
  tests : ∀ f x, Sound (A.test f x) (S.test f x)
  edges : ∀ x l y, Sound (A.step x l y) (S.step x l y)

variable [DecidableEq K] (A : Survey X K)

def keys (selected : Option Bool → Bool) (votes : List (K × Option Bool)) : List K :=
  ((votes.filter (fun row => selected row.2)).map Prod.fst).dedup

theorem mem_keys {selected : Option Bool → Bool} {votes : List (K × Option Bool)} {a : K} :
    a ∈ keys selected votes ↔ ∃ v, (a,v) ∈ votes ∧ selected v = true := by
  simp only [keys,List.mem_dedup,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨⟨x,v⟩,⟨mem,yes⟩,rfl⟩
    exact ⟨v,mem,yes⟩
  · rintro ⟨v,mem,yes⟩
    exact ⟨(a,v),⟨mem,yes⟩,rfl⟩

def threshold (k : ℕ) (sealed : Bool) (votes : List (K × Option Bool)) : Option Bool :=
  if k ≤ (keys (· == some true) votes).length then some true
  else if sealed && decide ((keys (· != some false) votes).length < k) then some false
  else none

def evaluate : {n : ℕ} → Law n → Tuple X n → Option Bool
  | _,.test i f,a => A.test f (a i)
  | _,.equal i j,a => some (decide (A.key (a i) = A.key (a j)))
  | _,.edge i l j,a => A.step (a i) l (a j)
  | _,.both f g,a => conjunction (evaluate f a) (evaluate g a)
  | _,.neg f,a => (evaluate f a).map (!·)
  | _,.count k t f,a =>
    threshold k (A.sealed t) ((A.members t).map fun x => (A.key x,evaluate f (extend a x)))

variable {A} {a : Tuple X n} {q : Law (n+1)} {t : TypeExpr}

theorem Completion.threshold_sound (h : A.Completion S)
    (ok : ∀ x, Sound (A.evaluate q (extend a x)) (S.holds q (extend a x))) :
    Sound (threshold k (A.sealed t) ((A.members t).map fun x => (A.key x,A.evaluate q (extend a x))))
      (S.many k fun x => S.eligible t x ∧ S.holds q (extend a x)) := by
  let votes := (A.members t).map fun x => (A.key x,A.evaluate q (extend a x))
  let p := fun x => S.eligible t x ∧ S.holds q (extend a x)
  change Sound (threshold k _ votes) (S.many k p)
  unfold threshold
  split
  · rename_i lower
    refine ⟨fun _ => Reading.many_le lower (Reading.many_of_keys h.exactKey (List.nodup_dedup _) ?_),
      fun e => by contradiction⟩
    intro key mem
    obtain ⟨v,seen,yes⟩ := mem_keys.mp mem
    obtain ⟨x,member,eq⟩ := List.mem_map.mp seen
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨x,⟨h.present t x member,(ok x).1 (beq_iff_eq.mp yes)⟩,rfl⟩
  · split
    · rename_i upper
      obtain ⟨closed,few⟩ := Bool.and_eq_true_iff.mp upper
      refine ⟨fun e => by contradiction,fun _ many =>
        Nat.not_le.mpr (of_decide_eq_true few) (Reading.le_of_keys h.exactKey ?_ many)⟩
      intro x yes
      obtain ⟨y,member,eq⟩ := h.cover t closed x yes.1
      have related : Related (Setoid.ker A.key).r a a := fun _ => rfl
      have holds := (h.compatible.congr q (related.extend (x := x) (y := y) eq)).mp yes.2
      rw [eq]
      exact mem_keys.mpr ⟨_,List.mem_map_of_mem member,
        bne_iff_ne.mpr (fun bad => (ok y).2 bad holds)⟩
    · simp [Sound]

theorem Completion.sound (h : A.Completion S) (q : Law n) (a : Tuple X n) :
    Sound (A.evaluate q a) (S.holds q a) := by
  induction q with
  | test i f => exact h.tests f (a i)
  | equal i j => exact Sound.decide (decide_eq_true_iff.trans (h.exactKey _ _).symm)
  | edge i l j => exact h.edges _ _ _
  | both _ _ ih jh => exact (ih a).both (jh a)
  | neg _ ih => exact (ih a).neg
  | count _ _ _ ih => exact h.threshold_sound (fun x => ih (extend a x))

theorem Completion.no_conflict {B : Survey X K} (h : A.Completion S) (g : B.Completion S)
    {q : Law n} {a : Tuple X n} (yes : A.evaluate q a = some true) :
    B.evaluate q a ≠ some false := fun no => (g.sound q a).2 no ((h.sound q a).1 yes)

structure Sealed (A : Survey X K) : Prop where
  closed : ∀ t, A.sealed t
  tests : ∀ p x, (A.test p x).isSome
  edges : ∀ x l y, (A.step x l y).isSome

private theorem threshold_decided {votes : List (K × Option Bool)}
    (assigned : ∀ pair ∈ votes, pair.2.isSome = true) :
    (threshold k true votes).isSome = true := by
  have eq : votes.filter (fun row => row.2 != some false) =
      votes.filter (fun row => row.2 == some true) := by
    refine List.filter_congr fun pair mem => ?_
    obtain ⟨b,h⟩ := Option.isSome_iff_exists.mp (assigned pair mem)
    rw [h]
    cases b <;> rfl
  unfold threshold keys
  rw [eq]
  split
  · rfl
  · rename_i above
    simp [Nat.lt_of_not_ge above]

theorem Sealed.decided (h : A.Sealed) (q : Law n) (a : Tuple X n) : (A.evaluate q a).isSome = true := by
  induction q with
  | test i f => exact h.tests _ _
  | equal => rfl
  | edge => exact h.edges _ _ _
  | both _ _ ih jh =>
    obtain ⟨u,first⟩ := Option.isSome_iff_exists.mp (ih a)
    obtain ⟨v,second⟩ := Option.isSome_iff_exists.mp (jh a)
    rw [evaluate,first,second]
    cases u <;> cases v <;> rfl
  | neg _ ih => simp only [evaluate,Option.isSome_map,ih]
  | count _ _ _ ih =>
    rw [evaluate,h.closed]
    refine threshold_decided ?_
    intro pair mem
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp mem
    exact ih _

theorem Sealed.exact (h : A.Sealed) (model : A.Completion S) (q : Law n) (a : Tuple X n) :
    A.evaluate q a = some true ↔ S.holds q a := by
  obtain ⟨b,answer⟩ := Option.isSome_iff_exists.mp (h.decided q a)
  rw [answer,Option.some.injEq]
  exact ((model.sound q a).settled answer).symm

end Survey
end Mettapedia.OSLF.NativeTypes.GeneratedLogic.Quantified
