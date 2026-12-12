module

public import Mettapedia.Logic.TierZero.PresentationPushout
public import Mettapedia.Logic.TierZero.ScopedTransform

/-! # Publishing an interpreted judgment by Transform

The input port reads an established source judgment; the output is a fresh
occurrence in the target space. Meaning is supplied by implementation of each
source primitive in the target calculus. The two-stage route has exactly one
additional intermediate occurrence when compared at the level of label bags.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Logic.TierZero.InterpretationFiring
open PresentationTransport Scoped.Physical
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open IndexedOccurrences (label)

universe u
variable {P Q R : Presentation.{u}}

inductive Cell (X Y Z : Type u) where
  | source (j : X) | middle (j : Y) | target (j : Z)
  deriving DecidableEq

abbrev Space (P Q R : Presentation) := Store (Cell P.J Q.J R.J)

def Publish {X : Type u} [DecidableEq X] (input output : X) (s t : Store X) :=
  Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step (GroundAtomEffects.action X) label (firing [input] output) s t

theorem publish_iff {X : Type u} [DecidableEq X] (a b : X) (s : Store X)
    (ok : (GroundAtomEffects.action X).Consistent s.equations) (result : Multiset X) :
    (∃ t, Publish a b s t ∧ bag t = result) ↔ a ∈ bag s ∧ result = bag s + {b} := by
  simpa [Publish] using one_firing s ok [a] b result

def compose (f : Pushout.Translation P Q) (g : Pushout.Translation Q R) : Pushout.Translation P R :=
  ⟨g.val ∘ f.val, fun Γ j h => by simpa [List.map_map] using g.property (Γ.map f.val) (f.val j) (f.property Γ j h)⟩

/-- An interpretation can expand a single source rule into a target proof. -/
def ofRules (f : P.J → Q.J) (licensed : Implements P Q f) : Pushout.Translation P Q :=
  ⟨f,(implements_iff_preserves f).mp licensed⟩

variable [DecidableEq P.J] [DecidableEq Q.J] [DecidableEq R.J]

theorem triangle (f : Pushout.Translation P Q) (g : Pushout.Translation Q R)
    (j : P.J) (s : Space P Q R) (ok : (GroundAtomEffects.action _).Consistent s.equations)
    (present : Cell.source j ∈ bag s) :
    ∃ mid via direct : Space P Q R,
      Publish (.source j) (.middle (f.val j)) s mid ∧
      Publish (.middle (f.val j)) (.target (g.val (f.val j))) mid via ∧
      Publish (.source j) (.target ((compose f g).val j)) s direct ∧
      bag via = bag direct + {.middle (f.val j)} := by
  obtain ⟨mid,fst,hm⟩ := (publish_iff _ (Cell.middle (f.val j)) s ok _).mpr ⟨present,rfl⟩
  have ready : Cell.middle (f.val j) ∈ bag mid := by simp [hm]
  obtain ⟨via,snd,hv⟩ := (publish_iff _ (Cell.target (g.val (f.val j))) mid fst.consistent _).mpr ⟨ready,rfl⟩
  obtain ⟨direct,one,hd⟩ := (publish_iff _ (Cell.target ((compose f g).val j)) s ok _).mpr ⟨present,rfl⟩
  exact ⟨mid,via,direct,fst,snd,one,by rw [hv,hm,hd]; exact add_right_comm ..⟩

omit [DecidableEq P.J] [DecidableEq Q.J] [DecidableEq R.J] in
/-- Both routes deliver a target derivation in the translated open context. -/
theorem target_derivable (f : Pushout.Translation P Q) (g : Pushout.Translation Q R)
    {Γ : List P.J} {j : P.J} (checked : Derivable P Γ j) :
    Derivable R ((Γ.map f.val).map g.val) (g.val (f.val j)) :=
  g.property _ _ (f.property _ _ checked)

inductive Route (f : Pushout.Translation P Q) (g : Pushout.Translation Q R)
    (s t : Space P Q R) : Prop
  | first (j) : Publish (.source j) (.middle (f.val j)) s t → Route f g s t
  | second (j) : Publish (.middle j) (.target (g.val j)) s t → Route f g s t
  | direct (j) : Publish (.source j) (.target (g.val (f.val j))) s t → Route f g s t

def Licensed (f : Pushout.Translation P Q) (g : Pushout.Translation Q R) (Γ : List P.J) :
    Cell P.J Q.J R.J → Prop
  | .source j => Derivable P Γ j
  | .middle j => Derivable Q (Γ.map f.val) j
  | .target j => Derivable R ((Γ.map f.val).map g.val) j

private theorem publish_safe {X : Type u} [DecidableEq X] (safe : X → Prop)
    {s t : Store X} {a b : X} (ok : (GroundAtomEffects.action X).Consistent s.equations)
    (step : Publish a b s t) (valid : ∀ c ∈ bag s, safe c) (license : safe a → safe b) :
    ∀ c ∈ bag t, safe c := by
  obtain ⟨got,effect⟩ := (publish_iff a b s ok (bag t)).mp ⟨t,step,rfl⟩
  intro c mem
  rw [effect, Multiset.mem_add, Multiset.mem_singleton] at mem
  rcases mem with old | rfl
  · exact valid c old
  · exact license (valid a got)

theorem reachable_licensed (f : Pushout.Translation P Q) (g : Pushout.Translation Q R)
    (Γ : List P.J) {s t : Space P Q R}
    (ok : (GroundAtomEffects.action _).Consistent s.equations)
    (safe : ∀ x ∈ bag s, Licensed f g Γ x) (path : Relation.ReflTransGen (Route f g) s t) :
    (GroundAtomEffects.action _).Consistent t.equations ∧ ∀ x ∈ bag t, Licensed f g Γ x := by
  induction path with
  | refl => exact ⟨ok,safe⟩
  | tail _ step ih =>
    cases step with
    | first j fired => exact ⟨fired.consistent, publish_safe _ ih.1 fired ih.2 (f.property Γ j)⟩
    | second j fired => exact ⟨fired.consistent, publish_safe _ ih.1 fired ih.2 (g.property _ j)⟩
    | direct j fired => exact ⟨fired.consistent, publish_safe _ ih.1 fired ih.2 (target_derivable f g)⟩

end Mettapedia.Logic.TierZero.InterpretationFiring
