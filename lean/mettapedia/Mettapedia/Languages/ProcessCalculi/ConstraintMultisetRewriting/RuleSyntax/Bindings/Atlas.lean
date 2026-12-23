module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Capsule
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.BindingIntegrationSyntax
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.FrameContinuationControls

/-!
# An atlas that builds a room around each new map

A laboratory stores an actual contextual value, a list of subsequent
rules and its evidence. Each application supplies a recorded list of
arguments at a particular ambient scope and binder depth. The lab records
the answer before installing the next law. A policy can permit another
private step, grant a limited number of steps or seal the room.

The growing example uses a law with an object binder. Each publication
adds a new layer to both the map and its habitat. The example uses one
type, one rule site, and finite terms throughout.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Atlas

open Mettapedia.OSLF.MeTTaIL
open Syntax (Pattern)
open RuleBinding (ContextualValue instantiateValue?)
open FrameContinuation.Controls (X entryFrame)
open Capsule (Payload Reply)

inductive Right
  | standing
  | visits (number : ℕ)
  deriving DecidableEq, Repr

def permit : Right → Option Right
  | .standing => some .standing
  | .visits 0 => none
  | .visits (n+1) => some (.visits n)

structure Script where
  current : ContextualValue
  later : List ContextualValue
  enclosure : Option Right
  deriving DecidableEq, Repr

def Script.advance (c : Script) :=
  match c.later with
  | [] => c
  | x :: xs => { c with current := x, later := xs }

structure Entry where
  code : ContextualValue
  arguments : List Pattern
  result : Pattern
  deriving DecidableEq, Repr

structure Book where
  ambient : ℕ
  below : ℕ
  evidence : List Entry
  deriving DecidableEq, Repr

def Book.save (k : Book) (c : Script) (xs : List Pattern) (p : Pattern) : Book :=
  {k with evidence := ⟨c.current,xs,p⟩ :: k.evidence}

abbrev Room := Payload Script Book (List Pattern) Right
abbrev World := ℕ × Room

def apply (c : Script) (k : Book) (xs : List Pattern) :
    List (Reply Script Book (List Pattern) Right) :=
  ((instantiateValue? c.current k.ambient k.below xs).map fun out =>
    ⟨c.advance,k.save c xs out,[out],c.enclosure⟩).toList

def program : Capsule.Program Script Book (List Pattern) Right := ⟨apply,permit⟩

abbrev Step := Capsule.Step program X entryFrame
abbrev stage := Capsule.approximation program X entryFrame
abbrev run := Capsule.compute program

theorem application (c : Script) (k : Book) (args : List Pattern) (p : Pattern) :
    Presentation.Binding.instantiateContextual? c.current k.ambient k.below args =
      some (Presentation.Binding.lowerPattern p) ↔
      ∃ source, (⟨c.advance,k.save c args source,[source],c.enclosure⟩ :
        Reply Script Book (List Pattern) Right) ∈ apply c k args ∧ source.AlphaEquiv p := by
  rw [BindingIntegration.Syntax.authored_application_exact]
  refine exists_congr fun x => and_congr_left fun _ => ?_
  cases q : instantiateValue? c.current k.ambient k.below args <;> simp [apply,q,eq_comm]
  rintro rfl; rfl

theorem refuses (slot : ℕ) (c : Script) (k : Book) (args : List Pattern) :
    (¬ ∃ y, Step (slot,.lab c k args) y) ↔
    Presentation.Binding.instantiateContextual? c.current k.ambient k.below args = none := by
  rw [← Capsule.exhausted,BindingIntegration.Syntax.authored_application_refusal]
  simp [Capsule.compute,Capsule.run,program,apply]

theorem barrier (slot addr : ℕ) (child : Room) :
    ¬ ∃ y, Step (slot,.room (.visits 0) addr child) y :=
  (Capsule.exhausted ..).mp rfl

theorem enter (slot addr : ℕ) (child newer : Room) (g g' : Right)
    (allowed : permit g = some g') (ok : Step (addr,child) (addr+1,newer)) :
    Step (slot,.room g addr child) (slot+1,.room g' (addr+1) newer) :=
  (Capsule.unfolds ..).mpr ⟨rfl,g',addr+1,newer,allowed,ok,rfl⟩

def blank : Book := ⟨0,0,[]⟩
def seed : Pattern := .apply "home" []
def grower : Script :=
  ⟨⟨[.base "Expr"],0,
    .lambda (some "island") (.apply "view" [.bvar 0,.bvar 1])⟩,[],some .standing⟩

def surround (p : Pattern) : Pattern :=
  .lambda (some "island") (.apply "view" [.bvar 0,p])

def chart : ℕ → Pattern
  | 0 => seed
  | n+1 => surround (chart n)

theorem closed (n depth : ℕ) : (chart n).isWellScopedAt depth = true := by
  induction n generalizing depth with
  | zero => rfl
  | succ n ih =>
    simp [chart,surround,Pattern.isWellScopedAt,Pattern.isWellScopedListAt,ih]

theorem grows (n : ℕ) :
    instantiateValue? grower.current 0 0 [chart n] = some (chart (n+1)) := by
  have shift : Substitution.liftBVars 0 1 (chart n) = chart n :=
    Substitution.liftBVars_eq_self_of_isWellScopedAt (closed n 0)
  rw [chart]
  simp [grower,instantiateValue?,RuleBinding.occurrenceAssignment,
    ContextSubstitution.substitute, ContextSubstitution.substituteList,ContextSubstitution.lift,
    Pattern.isWellScopedAt,Pattern.isWellScopedListAt,shift,surround,closed]

def journal : ℕ → Book
  | 0 => blank
  | n+1 => (journal n).save grower [chart n] (chart (n+1))

theorem record_count (n : ℕ) :
    (journal n).ambient = 0 ∧ (journal n).below = 0 ∧ (journal n).evidence.length = n := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih => simp [journal,Book.save,ih]

def station (n : ℕ) : Room := .lab grower (journal n) [chart n]

def house : ℕ → Room → Room
  | 0, x => x
  | n+1, x => .room .standing n (house n x)

def epoch (n : ℕ) : World := (n,house n (station n))

theorem under (levels n : ℕ) :
    Capsule.run program (house levels (station n)) = [house (levels+1) (station (n+1))] := by
  induction levels with
  | zero =>
    obtain ⟨amb,d,_⟩ := record_count n
    simp only [house,station,Capsule.run,program,apply,amb,d,grows]
    rfl
  | succ levels ih =>
    rw [house,Capsule.run,ih]
    rfl

theorem each (n : ℕ) : run (epoch n) = [epoch (n+1)] := by
  unfold run Capsule.compute epoch
  rw [under]
  rfl

theorem goes (n : ℕ) : Step (epoch n) (epoch (n+1)) :=
  (Capsule.correct ..).mpr (by rw [show Capsule.compute program (epoch n) = _ from each n]; simp)

theorem reachable (n : ℕ) : Relation.ReflTransGen Step (epoch 0) (epoch n) := by
  induction n with
  | zero => exact .refl
  | succ n ih => exact ih.tail (goes n)

theorem height (n : ℕ) : Capsule.depth (epoch n).2 = n+1 := by
  change Capsule.depth (house n (station n)) = n+1
  suffices h : ∀ l x, Capsule.depth (house l x) = Capsule.depth x + l by
    rw [h]
    simp [station,Capsule.depth,Nat.add_comm]
  intro l
  induction l with
  | zero => exact fun _ => rfl
  | succ l ih => intro x; simp [house,Capsule.depth,ih,Nat.add_assoc]

theorem no_fixed_tower (n : ℕ) :
    Relation.ReflTransGen Step (epoch 0) (epoch n) ∧
    ¬ stage n (epoch n) (epoch (n+1)) ∧ stage (n+1) (epoch n) (epoch (n+1)) := by
  have e := Capsule.stage_iff program X entryFrame (epoch n) (epoch (n+1))
  refine ⟨reachable n,fun h => ?_,(e _).mpr ⟨(height n).le,goes n⟩⟩
  have impossible := (e _).mp h
  exact Nat.not_succ_le_self n ((height n).ge.trans impossible.1)

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Atlas
