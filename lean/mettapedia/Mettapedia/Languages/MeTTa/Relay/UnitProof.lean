module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.SuperpositionAddresses

/-!
# Checking ground instances of unit superposition in Relay

An occurrence in the program is an address. The prover discovers a
one-hole context. The checker descends an address and tests the actual
instance against the current premises. The premises may be universally
quantified; the interface below asks about their ground instances.

The exact search property here is joining two unit predicate literals
by descending rewrites, not unrestricted superposition saturation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.UnitProof

open Mettapedia.Logic.LP
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition
open Address

variable {sig : LPSignature} {Key : Type}

structure Evidence (sig : LPSignature) (Key : Type) where
  equation : Key → GroundTerm sig → GroundTerm sig → Bool
  fact : Bool → Key → GroundTerm sig → Bool

structure Edit (sig : LPSignature) (Key : Type) where
  law : Key
  backwards : Bool
  atPath : List ℕ
  old : GroundTerm sig
  newTerm : GroundTerm sig
  proposed : GroundTerm sig

variable (db : Evidence sig Key)

def supported (e : Edit sig Key) :=
  if e.backwards then db.equation e.law e.newTerm e.old else db.equation e.law e.old e.newTerm

variable [LinearOrder (GroundTerm sig)]

def replayStep (t : GroundTerm sig) (e : Edit sig Key) : Option (GroundTerm sig) := do
  let (ctx,focus) ← follow e.atPath t
  if e.atPath ≠ [] ∧ supported db e ∧ e.newTerm < e.old ∧ focus = e.old ∧
     ctx.fill e.newTerm = e.proposed then some e.proposed else none

def Legal (t : GroundTerm sig) (e : Edit sig Key) (u : GroundTerm sig) :=
  e.atPath ≠ [] ∧ supported db e = true ∧ e.newTerm < e.old ∧ e.proposed = u ∧
  ∃ ctx, (ctx, e.old) ∈ positions t ∧ path ctx = e.atPath ∧ ctx.fill e.newTerm = u

theorem replayStep_iff (t u : GroundTerm sig) (e : Edit sig Key) :
    replayStep db t e = some u ↔ Legal db t e u := by
  constructor
  · intro step
    unfold replayStep at step
    cases h : follow e.atPath t with
    | none => simp [h] at step
    | some pair =>
      obtain ⟨ctx,x⟩ := pair
      simp only [h, Option.bind_eq_bind, Option.bind] at step
      split at step
      · rename_i ok
        obtain ⟨proper, support, lt, rfl, claim⟩ := ok
        cases step
        exact ⟨proper, support, lt, rfl, ctx, (decoded h).2, (decoded h).1, claim⟩
      · contradiction
  · rintro ⟨proper, support, lt, rfl, ctx, mem, here, fill⟩
    have read := (exact_at ..).mpr ⟨here, mem⟩
    simp [replayStep, read, proper, support, lt, fill]

def Descends (t u : GroundTerm sig) := ∃ e, Legal db t e u

def replay : GroundTerm sig → List (Edit sig Key) → Option (GroundTerm sig)
  | t, [] => some t
  | t, e :: es => (replayStep db t e).bind (fun v => replay v es)

theorem replay_append (t : GroundTerm sig) (xs ys : List (Edit sig Key)) :
    replay db t (xs ++ ys) = (replay db t xs).bind (fun v => replay db v ys) := by
  induction xs generalizing t with
  | nil => rfl
  | cons e xs ih => simp [replay, ih, Option.bind_assoc]

theorem supported_path (t u : GroundTerm sig) :
    (∃ es, replay db t es = some u) ↔ Relation.ReflTransGen (Descends db) t u := by
  constructor
  · rintro ⟨es,ok⟩
    induction es generalizing t with
    | nil => cases ok; exact .refl
    | cons e es ih =>
      rw [replay] at ok
      obtain ⟨v,step,tail⟩ := Option.bind_eq_some_iff.mp ok
      exact (ih v tail).head ⟨e, (replayStep_iff ..).mp step⟩
  · intro path
    induction path with
    | refl => exact ⟨[],rfl⟩
    | tail _ step ih =>
      obtain ⟨es,h⟩ := ih
      obtain ⟨e,ok⟩ := step
      refine ⟨es ++ [e], ?_⟩
      rw [replay_append, h]
      simp [replay,(replayStep_iff ..).mpr ok]

structure Root (sig : LPSignature) (Key : Type) where
  name : Key
  atom : GroundTerm sig

def verify (left right : Root sig Key) (pos neg : List (Edit sig Key)) :=
  db.fact true left.name left.atom && db.fact false right.name right.atom &&
  match replay db left.atom pos, replay db right.atom neg with
  | some l, some r => decide (l = r)
  | _, _ => false

theorem verify_iff (p q : Root sig Key) (xs ys : List (Edit sig Key)) :
    verify db p q xs ys = true ↔
      db.fact true p.name p.atom = true ∧ db.fact false q.name q.atom = true ∧
      ∃ c, replay db p.atom xs = some c ∧ replay db q.atom ys = some c := by
  unfold verify
  cases replay db p.atom xs <;> cases replay db q.atom ys <;> simp [and_assoc]
  tauto

theorem checkable_iff (p q : Root sig Key) :
    (∃ xs ys, verify db p q xs ys = true) ↔
      db.fact true p.name p.atom = true ∧ db.fact false q.name q.atom = true ∧
      ∃ c, Relation.ReflTransGen (Descends db) p.atom c ∧
           Relation.ReflTransGen (Descends db) q.atom c := by
  constructor
  · rintro ⟨xs,ys,ok⟩
    obtain ⟨pos,neg,c,left,right⟩ := (verify_iff ..).mp ok
    exact ⟨pos,neg,c,(supported_path ..).mp ⟨xs,left⟩,(supported_path ..).mp ⟨ys,right⟩⟩
  · rintro ⟨pos,neg,c,u,v⟩
    obtain ⟨xs,left⟩ := (supported_path ..).mpr u
    obtain ⟨ys,right⟩ := (supported_path ..).mpr v
    exact ⟨xs,ys,(verify_iff ..).mpr ⟨pos,neg,c,left,right⟩⟩

/-- A common model of all admitted equation instances and predicate facts.
The orientation and strategy play no part in this definition. -/
structure Model where
  eqn : Congruence sig
  predicate : GroundTerm sig → Prop
  congruent : ∀ {l r}, eqn.rel l r → (predicate l ↔ predicate r)
  equality : ∀ name l r, db.equation name l r = true → eqn.rel l r
  positive : ∀ name t, db.fact true name t = true → predicate t
  negative : ∀ name t, db.fact false name t = true → ¬predicate t

theorem preserves (M : Model db) {t u : GroundTerm sig}
    (chain : Relation.ReflTransGen (Descends db) t u) : M.eqn.rel t u := by
  induction chain with
  | refl => exact M.eqn.equivalence.refl _
  | @tail x y _ step ih =>
    obtain ⟨e, _, live, _, _, ctx, atX, _, target⟩ := step
    have same : M.eqn.rel e.old e.newTerm := by
      unfold supported at live
      split at live
      · exact M.eqn.equivalence.symm (M.equality _ _ _ live)
      · exact M.equality _ _ _ live
    have edge := M.eqn.compatible ctx same
    rw [target, fill_of_mem_positions _ atX] at edge
    exact M.eqn.equivalence.trans ih edge

theorem refutation {p q : Root sig Key} {xs ys : List (Edit sig Key)}
    (accepted : verify db p q xs ys = true) : IsEmpty (Model db) := by
  constructor
  intro M
  obtain ⟨pos,neg,c,left,right⟩ := (checkable_iff db p q).mp ⟨xs,ys,accepted⟩
  have toward := (M.congruent (preserves db M left)).mp (M.positive _ _ pos)
  exact M.negative _ _ neg ((M.congruent (preserves db M right)).mpr toward)

theorem decreasing [GroundSimplification sig] {t u : GroundTerm sig} (h : Descends db t u) :
    u < t := by
  obtain ⟨e, _, _, lt, _, c, mem, _, rfl⟩ := h
  have dec := c.fill_lt_fill lt
  rwa [fill_of_mem_positions _ mem] at dec

end Mettapedia.Languages.MeTTa.Relay.UnitProof
