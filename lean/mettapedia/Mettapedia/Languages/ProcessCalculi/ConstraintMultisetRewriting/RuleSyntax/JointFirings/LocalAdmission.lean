module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.OneLearner

/-!
# Factoring joint admission at open states

Checks may precede the tells or follow them. In either case all tells
must be jointly consistent. Separability of the matching information
alone would not guarantee this.

The forward implication is the important one when discarding a candidate
that failed on its own. For each of its private solutions we construct
a joint solution reproducing every equality and predicate observation.
The reverse implication constructs a common model for all the members.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Separation

open Interface (Frames)
open MeTTaCalculus.OccurrenceCommits (Enabled)

universe u v w z k

variable {Obj : Type u} {Tm : Obj → Type v} {Hom : Obj → Obj → Type w}
    {O : Type z} {E : Extensions.{u,w,k} Hom} {P : Program Tm}
    {X : Frames Tm Hom} {s : State Tm O} {x : E.Ext s.frame}
    {m : Member O E P x} {l : List (Member O E P x)} {b c : Obj}

variable {p : Phase}

theorem Phase.restrict {σ : Hom (E.target x) b}
    (full : X.Models σ (Phase.informed.joint X s l)) : X.Models σ (p.joint X s l) := by
  cases p with
  | informed => exact full
  | matching => exact Bag.models_ask X s ⟨x,l⟩ full

/-- Zero or one effective sources of new information. In the first
case no one tells, and each matching substitution can be changed to
accommodate any possible initial value. -/
inductive Separate (X : Frames Tm Hom) (s : State Tm O) {y : E.Ext s.frame}
    (rows : List (Member O E P y)) : Prop where
  | none (all : ∀ i ∈ rows,
        (i.firing.opened X).tell = [] ∧ Neutral .matching X s i)
  | one (lead : Member O E P y) (apart : ∀ i ∈ rows, i ≠ lead → Insensitive X s i)

theorem Separate.atPhase (free : Separate X s l) (p : Phase) :
    Independent p X s l := by
  cases free with
  | one lead apart => exact .one lead apart
  | none all =>
    refine .none fun i inside => ?_
    obtain ⟨silent,ok⟩ := all i inside
    cases p with
    | matching => exact ok
    | informed =>
      simpa only [Neutral,full_info,fitting_info,Firing.information_eq_ask,silent,
        List.append_nil] using ok

theorem Separate.restrict {rows : List (Member O E P x)}
    (free : Separate X s l) (sub : rows ⊆ l) : Separate X s rows := by
  cases free with
  | none all => exact .none fun i mem => all i (sub mem)
  | one lead apart => exact .one lead fun i mem => apart i (sub mem)

variable [DecidableEq O]

def Phase.solo (p : Phase) (X : Frames Tm Hom) (s : State Tm O) (f : Firing O E P s.frame) :=
  match p with
  | .informed => f.Admits X s
  | .matching => f.AdmitsBeforeTells X s

def Phase.admits (p : Phase) (X : Frames Tm Hom) (s : State Tm O) (f : Bag O E P s.frame) :=
  match p with
  | .informed => f.Admits X s
  | .matching => f.AdmitsBeforeTells X s

theorem Phase.solo_iff :
    p.solo X s m.firing ↔
      m.firing.Shapes X s ∧ Enabled (fun _ : O => ()) s.present (m.selection.commit (T := Unit)) ∧
      X.Solvable (Phase.informed.information X s m) ∧
      X.Entails (p.information X s m) (fun _ σ => m.firing.Holds X s σ) := by
  cases p <;> simp only [fitting_info,full_info] <;> rfl

theorem Phase.admits_iff :
    p.admits X s (Bag.mk x l) ↔
      (Bag.mk x l).Fits X s ∧
      Enabled (fun _ : O => ()) s.present ((Bag.mk x l).selection.commit (T := Unit)) ∧
      X.Solvable (Phase.informed.joint X s l) ∧
      X.Entails (p.joint X s l) (fun _ σ => (Bag.mk x l).Holds X s σ) := by
  cases p <;> rfl

theorem Independent.entails (ind : Independent p X s l)
    (room : Common X) (fresh : (Bag.mk x l).Fresh X s)
    (ready : ∀ i ∈ l, Enabled (fun _ : O => ()) s.present (i.selection.commit (T := Unit)))
    (someModel : X.Solvable (p.joint X s l))
    (all : X.Entails (p.joint X s l) (fun _ σ => (Bag.mk x l).Holds X s σ))
    (inside : m ∈ l) :
    X.Entails (p.information X s m) (fun _ σ => m.firing.Holds X s σ) := by
  intro b σ own
  obtain ⟨c,τ,found⟩ := someModel
  obtain ⟨d,j,faithful,⟨k⟩⟩ := room b c
  have rest (i : Member O E P x) (hi : i ∈ l) : Has p X s i d :=
    ⟨_,Frames.models_comp (Phase.member hi found) k⟩
  obtain ⟨joint,sol,compare⟩ := ind.project fresh ready rest inside (Frames.models_comp own j)
  exact faithful.observes.holds.mp (compare.holds.mp (all d joint sol m inside))

theorem Independent.consistent (ind : Independent p X s l)
    (room : Common X) (fresh : (Bag.mk x l).Fresh X s)
    (ready : ∀ i ∈ l, Enabled (fun _ : O => ()) s.present (i.selection.commit (T := Unit)))
    (active : l ≠ []) (each : ∀ i ∈ l, X.Solvable (p.information X s i)) :
    X.Solvable (p.joint X s l) := by
  obtain ⟨b,rest⟩ := room.solutions each
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil l active
  obtain ⟨σ,sol⟩ := rest i hi
  obtain ⟨joint,all,_⟩ := ind.project fresh ready rest hi sol
  exact ⟨b,joint,all⟩

/-- Every legal *individual* opening must be fresh. This follows from
joint freshness when the rule frames can always map to the target.
For typed frames individual freshness can instead be proved directly
by the opening construction. -/
theorem local_iff (room : Common X) (active : l ≠ [])
    (whole : Independent .informed X s l) (atCheck : Independent p X s l)
    (proper : ∀ i ∈ l, i.firing.Fresh X s) :
    p.admits X s (Bag.mk x l) ↔
      (Bag.mk x l).Fresh X s ∧ (Bag.mk x l).selection.taken.Nodup ∧
      (Bag.mk x l).selection.made.Nodup ∧
      Enabled (fun _ : O => ()) s.present ((Bag.mk x l).selection.commit (T := Unit)) ∧
      ∀ i ∈ l, p.solo X s i.firing := by
  rw [Phase.admits_iff]
  constructor
  · rintro ⟨⟨fresh,took,made,lengths⟩,enabled,⟨b,τ,sol⟩,asked⟩
    have ready (i : Member O E P x) (hi : i ∈ l) :=
      Bag.enabled_member (g := Bag.mk x l) (m := i) enabled hi
    refine ⟨fresh,took,made,enabled,fun i hi => Phase.solo_iff.mpr ⟨?_,ready i hi,
      ⟨b,τ,Phase.member hi sol⟩,
      atCheck.entails room fresh ready ⟨b,τ,Phase.restrict sol⟩ asked hi⟩⟩
    exact ⟨proper i hi,(List.nodup_flatMap.mp took).1 i hi,
      (List.nodup_flatMap.mp made).1 i hi,lengths i hi⟩
  · rintro ⟨fresh,took,made,enabled,each⟩
    have single (i : Member O E P x) (hi : i ∈ l) := Phase.solo_iff.mp (each i hi)
    exact ⟨⟨fresh,took,made,fun i hi => (single i hi).1.2.2.2⟩,enabled,
      whole.consistent room fresh (fun i hi => (single i hi).2.1) active
        (fun i hi => (single i hi).2.2.1),
      fun b σ sol i hi => (single i hi).2.2.2 b σ (Phase.member hi sol)⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Separation
