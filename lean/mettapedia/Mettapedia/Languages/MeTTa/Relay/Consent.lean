module

public import Mettapedia.Ethics.RecipientCenteredCare
public import Mettapedia.Machines.VersionedValidation.DeferredStep

/-!
# An executable consent policy for one scoped proposal

A session represents its declared participants, not an alleged universe
of all affected people. Each supplies a nonempty finite menu of acceptable
choices. The joint action requires actual replies, not a prediction that
the proposal will be accepted. A changed vote invalidates an old offer.
The ownership assumption is private delivery of the response capabilities.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.Consent

open Mettapedia.Ethics.RecipientCenteredCare
open Mettapedia.Cybernetics.StructurePreservingRepair
open Mettapedia.Machines.VersionedValidation.DeferredStep

inductive Reply where
  | invited | agrees | declines
  deriving DecidableEq

structure Position (Choice : Type) where
  present : Bool
  lineage : ℕ
  value : ℕ
  menu : Finset Choice
  needs : Finset ℕ

variable {P : Type} {C : P → Type}

abbrev Scene (C : P → Type) := (p : P) → Position (C p)

structure Session (C : P → Type) where
  current : Scene C
  reply : P → Reply
  pending : Bool

structure Card (C : P → Type) where
  participant : P
  fromState : Scene C
  toState : Scene C

structure Change (a b : Scene C) where
  replies : P → Reply

def care (C : P → Type) : Problem (Scene C) (P → Bool × ℕ × ℕ) (P × ℕ) where
  valuedObservation := {observe := fun s p => ((s p).present, (s p).lineage, (s p).value)}
  HasMisfit s x := x.2 ∈ (s x.1).needs
  Change := Change

def clients (C : P → Type) : Interface (Scene C) P C (Card C) where
  Present s p := (s p).present
  available s p := (s p).menu
  Accepts s p x := x ∈ (s p).menu
  Authenticates p d := d.participant = p
  Approves d a b := d.fromState = a ∧ d.toState = b

def event (s : Session C) (t : Scene C) : Event (care C) P (Card C) s.current t where
  change := (⟨s.reply⟩ : Change s.current t)
  received p := if s.reply p = .agrees then [⟨p, s.current, t⟩] else []

theorem participated (s : Session C) (t : Scene C) :
    (clients C).Participates Set.univ (event s t) ↔ ∀ p, s.reply p = .agrees := by
  constructor
  · intro h p
    have := h p (Set.mem_univ _)
    by_contra no
    simp [event, no] at this
  · intro h p _
    exact ⟨⟨p, s.current, t⟩, by simp [event, h], rfl, rfl, rfl⟩

def keeps {D : Type} (x y : Position D) : Prop :=
  x.present ∧ y.present ∧ x.lineage = y.lineage ∧ x.value = y.value ∧
  x.menu.Nonempty ∧ x.menu ⊆ y.menu ∧ y.needs ⊆ x.needs

instance {D : Type} [DecidableEq D] (x y : Position D) : Decidable (keeps x y) := by
  unfold keeps
  infer_instance

def eligible (s : Session C) (t : Scene C) : Prop :=
  s.pending ∧ (∀ p, s.reply p = .agrees ∧ keeps (s.current p) (t p)) ∧
  ∃ p, ¬ (s.current p).needs ⊆ (t p).needs

theorem certified (s : Session C) (t : Scene C) (ok : eligible s t) :
    Nonempty (CertifiedRepair (clients C) Set.univ (event s t)) := by
  obtain ⟨_, each, p, lost⟩ := ok
  have invariant : (care C).valuedObservation.observe t =
      (care C).valuedObservation.observe s.current := by
    funext j
    obtain ⟨_, h1, h2, h3, h4, _⟩ := each j
    simp [care, h1, h2, h3, h4]
  have change : (care C).misfits t ⊂ (care C).misfits s.current := by
    constructor
    · exact fun ⟨i,_⟩ h => (each i).2.2.2.2.2.2.2 h
    · intro rev
      exact lost (fun i hi => rev (a := (p,i)) hi)
  refine ⟨⟨⟨p, Set.mem_univ _⟩, ⟨⟨_, invariant, change⟩, rfl⟩,
    (participated s t).mpr (fun j => (each j).1), ?_, ?_⟩⟩
  · intro i _
    obtain ⟨_, a,b,_,_,_,h,_⟩ := each i
    exact ⟨a,b,h⟩
  · intro i _
    obtain ⟨_,_,_,_,_,⟨c,h⟩,sub,_⟩ := each i
    exact ⟨c, sub h, sub h⟩

variable [Fintype P] [∀ p, DecidableEq (C p)]

instance (s : Session C) (t : Scene C) : Decidable (eligible s t) := by
  unfold eligible
  infer_instance

def publishPlan (t : Scene C) (s : Session C) : Option ((P → Reply) × Session C) :=
  if eligible s t then some (s.reply, ⟨t, s.reply, false⟩) else none

theorem at_publish {s u v : State (Session C)} {t : Scene C}
    {g k owner : ℕ} {ticket : Offer (Session C) (P → Reply)} {seen : P → Reply}
    (issue : prepare (publishPlan t) s g k = some ticket)
    (later : Later s u) (done : publish u owner ticket = some (seen, v)) :
    Nonempty (CertifiedRepair (clients C) Set.univ (event u.data t)) ∧
      (∀ p, seen p = .agrees) ∧ v.data.current = t ∧ v.data.pending = false ∧ k ∈ v.spent := by
  obtain ⟨_,_,_,fresh,spent,_⟩ := current issue later done
  unfold publishPlan at fresh
  split at fresh
  · rename_i ok
    obtain ⟨rfl, outcome⟩ := Prod.mk.inj (Option.some.inj fresh)
    exact ⟨certified u.data t ok, fun p => (ok.2.1 p).1,
           congrArg Session.current outcome.symm, congrArg Session.pending outcome.symm, spent⟩
  · contradiction

theorem no_consent {s u : State (Session C)} {t : Scene C} {g k owner : ℕ}
    {ticket : Offer (Session C) (P → Reply)}
    (issue : prepare (publishPlan t) s g k = some ticket)
    (later : Later s u) (p : P) (withdrawn : u.data.reply p ≠ .agrees) :
    publish u owner ticket = none := by
  cases h : publish u owner ticket with
  | none => rfl
  | some pair =>
    obtain ⟨replies, v⟩ := pair
    have hc := (at_publish issue later h).1
    exact (withdrawn ((participated _ _).mp hc.some.recipientCentered.1 p)).elim

namespace Controls

abbrev Options (_ : Bool) := Bool

def before : Scene Options := fun p =>
  ⟨true, if p then 13 else 31, if p then 1 else 2, {p}, {3, 5}⟩

def after : Scene Options := fun p =>
  {before p with menu := {false, true}, needs := if p then {3} else {5}}

def start : Session Options := ⟨before, fun _ => .agrees, true⟩

theorem available : eligible start after := by decide

theorem authorized :
    Nonempty (CertifiedRepair (clients Options) Set.univ (event start after)) :=
  certified start after available

theorem silence :
    ¬ eligible { start with reply := fun p => if p then .agrees else .invited } after := by
  decide

theorem retained_choice :
    ¬ eligible start (fun p => {after p with menu := {!p}}) := by
  decide

theorem erasure :
    ¬ eligible start (fun p => {after p with present := !p, needs := ∅}) := by
  decide

theorem substitution :
    ¬ eligible start (fun p => {after p with lineage := (before (!p)).lineage}) := by
  decide

theorem smaller_but_new_problem :
    ¬ eligible start (fun p => {after p with needs := {9}}) := by
  decide

end Controls

end Mettapedia.Languages.MeTTa.Relay.Consent
