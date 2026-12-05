module

meta import Mettapedia.Tools.ExposedRepr
public import Mathlib.Data.List.Permutation
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RoundPrefixView

/-! # Checked replay on a changing round prefix
The solver and dialect supply the interpretation of a selected action.
The specification rewrites an explicit occurrence list; the provider
retains entry postings and stages erasures and makes separately. Both
check the current interpretation, including on an empty action prefix.
A failed attempt publishes nothing; staged data is not a new space. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RoundPrefixReplay
open RoundPrefixView
variable {I A Q S E : Type} [DecidableEq I] {width : Nat}

structure Semantics (I A Q S E : Type) where
  solve : S → E → Option S
  selected : E → Firing I A
  closeMade : S → A → A
  test : S → Q → A → Bool
  admits : S → E → (Q → Nat) → Bool

structure Provider (A Q S : Type) (width : Nat) where
  key : A → Option (Fin width)
  request : S → Q → Option (Fin width)

def observation (sem : Semantics I A Q S E) (s : S) (live : Live I A) (q : Q) :=
  (scan (sem.test s q) live).length

def indexed (sem : Semantics I A Q S E) (p : Provider A Q S width)
    (base : Entries I A) (table : Array (List (I × A))) (s : S) (d : Delta I A) (q : Q) :=
  match p.request s q with
  | none => observation sem s (materialize base d) q
  | some k => (probe table k (sem.test s q) d).length

def Covered (sem : Semantics I A Q S E) (p : Provider A Q S width) (base : Entries I A) :=
  ∀ s q k, p.request s q = some k → Covers p.key k (sem.test s q) base

theorem indexed_exact (sem : Semantics I A Q S E) (p : Provider A Q S width) (base : Entries I A)
    (safe : Covered sem p base) (s : S) (d : Delta I A) :
    indexed sem p base (prepare p.key base) s d = observation sem s (materialize base d) := by
  funext q; unfold indexed
  split
  · rfl
  · rename_i k hit; exact (probe_exact p.key base k (sem.test s q) d (safe s q k hit)).length_eq

inductive Stop where | complete | budget | noSolution | staleSelection | guard
  deriving DecidableEq

derive_exposed_repr _root_.Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RoundPrefixReplay.Stop

structure Result (W S : Type) where
  stop : Stop
  state : W
  solver : S
  attempted : Nat
  deriving DecidableEq

derive_exposed_repr _root_.Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RoundPrefixReplay.Result

def Result.lift (f : W → V) (r : Result W S) : Result V S := ⟨r.stop,f r.state,r.solver,r.attempted⟩

/-- Fuel here counts selected attempts in this replay. It is not the
explorer's expansion budget, nor does it bound the cost of a probe. -/
def replay {W : Type} (sem : Semantics I A Q S E) (present : W → I → Bool)
    (read_ : S → W → Q → Nat) (write_ : W → Firing I A → W) :
    Nat → S → W → List E → Result W S
  | _,s,w,[] => ⟨.complete,w,s,0⟩
  | 0,s,w,_::_ => ⟨.budget,w,s,0⟩
  | n+1,s,w,i::is_ =>
    let f := sem.selected i
    if !selectable f (present w) then ⟨.staleSelection,w,s,1⟩ else
      match sem.solve s i with
      | none => ⟨.noSolution,w,s,1⟩
      | some next =>
        if !sem.admits next i (read_ next w) then ⟨.guard,w,s,1⟩ else
          let action := {f with makes := f.makes.map (sem.closeMade next)}
          let r := replay sem present read_ write_ n next (write_ w action) is_
          {r with attempted := r.attempted+1}

def full (sem : Semantics I A Q S E) := replay sem fullPresent (observation sem) fullWrite

def staged (sem : Semantics I A Q S E) (p : Provider A Q S width) (base : Entries I A) :=
  replay sem (prefixPresent base) (indexed sem p base (prepare p.key base)) prefixWrite

theorem replay_exact (sem : Semantics I A Q S E) (p : Provider A Q S width)
    (base : Entries I A) (safe : Covered sem p base) (n : Nat) (s : S) (d : Delta I A) (es : List E) :
    (staged sem p base n s d es).lift (materialize base) = full sem n s (materialize base d) es := by
  induction es generalizing n s d with
  | nil => cases n <;> rfl
  | cons i rest ih =>
    cases n with
    | zero => rfl
    | succ n =>
      have peq : fullPresent (materialize base d) = prefixPresent base d := funext (present_exact base d)
      unfold staged full; simp only [replay]
      rw [peq]; split
      · rfl
      · cases hs : sem.solve s i with
        | none => rfl
        | some next =>
          dsimp only
          rw [indexed_exact sem p base safe next d]
          split
          · rfl
          · let event := {sem.selected i with makes := (sem.selected i).makes.map (sem.closeMade next)}
            have eq := ih n next (prefixWrite d event)
            rw [write_exact] at eq
            unfold staged full at eq
            rw [← eq]; rfl

/-- All orders of a bag are checked from the same entry state. A failed
speculative order cannot supply a projected state to its sibling order. -/
def orders {W : Type} (trial : List E → Result W S) (normalize : W → B)
    (target : B) [DecidableEq B] (schedules : List (List E)) :=
  schedules.all fun order => let r := trial order; r.stop == .complete && decide (normalize r.state = target)

theorem orders_exact {B : Type} [DecidableEq B] (sem : Semantics I A Q S E) (p : Provider A Q S width)
    (base : Entries I A) (safe : Covered sem p base) (n : Nat) (s : S) (observe : Live I A → B) (target : B)
    (schedules : List (List E)) :
    orders (staged sem p base n s empty) (observe ∘ materialize base) target schedules =
      orders (full sem n s ⟨base,[]⟩) observe target schedules := by
  apply List.all_congr rfl; intro order
  have eq := replay_exact sem p base safe n s empty order
  rw [entry] at eq; rw [← eq]; rfl

theorem all_orders_exact {B : Type} [DecidableEq B] (sem : Semantics I A Q S E) (p : Provider A Q S width)
    (base : Entries I A) (safe : Covered sem p base) (n : Nat) (s : S) (observe : Live I A → B) (target : B) (batch : List E) :
    orders (staged sem p base n s empty) (observe ∘ materialize base) target batch.permutations = true ↔
      ∀ order, order.Perm batch → (full sem n s ⟨base,[]⟩ order).stop = .complete ∧
        observe (full sem n s ⟨base,[]⟩ order).state = target := by
  rw [orders_exact sem p base safe]; simp [orders,List.mem_permutations]

def publish (original : Live I A) (run : Result (Live I A) S) :=
  if run.stop == .complete then run.state else original

omit [DecidableEq I] in
theorem refusal_keeps_entry (original : Live I A) (run : Result (Live I A) S) (h : run.stop ≠ .complete) :
    publish original run = original := by simp [publish,h]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RoundPrefixReplay
