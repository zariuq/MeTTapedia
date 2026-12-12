module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PartialTermComparison
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.OccurrenceComparison

/-! # When the stored comparison is a frame equality
The carrier restriction belongs to an optional logical interpretation,
not to the space. The raw-space observer below still scans incomparable
atoms and preserves the order and identities of matching occurrences. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ComparableFiringFrame
open Mettapedia.Logic.LP PartialTermComparison
variable {σ : LPSignature.{0,0,0,0}} {K : Type} [DecidableEq σ.vars]
abbrev Carrier (key : σ.constants → Option K) := {t : Term σ // Good key t}
abbrev Assignment (key : σ.constants → Option K) := {θ : Subst σ // ∀ x, Good key (θ x)}

theorem assignment_exact (key : σ.constants → Option K) (θ : Subst σ) :
    (∀ a b, Rel key a b → Rel key (θ.applyTerm a) (θ.applyTerm b)) ↔ ∀ x, Good key (θ x) := by
  constructor
  · intro all x; exact (self_iff _).mp (all (.var x) (.var x) (.var x))
  · intro defined a b h; exact (related_subst_iff h θ).mpr (fun x _ => defined x)

def act {key : σ.constants → Option K} (θ : Assignment key) (t : Carrier key) : Carrier key :=
  ⟨θ.val.applyTerm t.val,(good_subst ..).mpr ⟨t.property,fun x _ => θ.property x⟩⟩

def action (key : σ.constants → Option K) : SubstitutionAction (Carrier key) (Assignment key) where
  E a b := Rel key a.val b.val
  equivalence := ⟨fun a => (self_iff _).mpr a.property,fun {_ _} => symmetric,fun {_ _ _} => transitive⟩
  apply := act
  identity := ⟨Subst.id σ,fun _ => trivial⟩
  compose η θ := ⟨η.val ∘ₛ θ.val,fun x => (good_subst ..).mpr ⟨θ.property x,fun v _ => η.property v⟩⟩
  apply_identity := fun t => Subtype.ext (Subst.applyTerm_id t.val)
  apply_compose := fun η θ t => Subtype.ext (Subst.applyTerm_comp η.val θ.val t.val)
  preserves := fun θ {_ _} h => (assignment_exact key θ.val).mpr θ.property _ _ h

omit [DecidableEq σ.vars] in
/-- No equivalence on a larger subcarrier can agree pairwise with this
literal comparison while retaining even one term outside its support. -/
theorem maximal_carrier (key : σ.constants → Option K) (allowed : Term σ → Prop)
    (e : Setoid {t : Term σ // allowed t})
    (observes : ∀ a b, e.r a b ↔ Rel key a.val b.val) : ∀ t, allowed t → Good key t :=
  fun t h => (self_iff t).mp ((observes ⟨t,h⟩ ⟨t,h⟩).mp (e.refl _))

theorem frame_check (key : σ.constants → Option K) (a b : Carrier key) (θ : Assignment key) :
    checkHolds (OneFrame.frames (action key)) (a := PUnit.unit) (b := PUnit.unit) θ
        (fun _ : Unit => a) ∅ (.equal a b) ↔
      Rel key (θ.val.applyTerm a.val) (θ.val.applyTerm b.val) := Iff.rfl

/-- Executable self test, independent of the term's other possible
representations. A successful self test cannot by itself justify a
negative answer at two different handles. -/
def good? (key : σ.constants → Option K) : Term σ → Bool
  | .var _ => true
  | .const c => (key c).isSome
  | .app _ args => (List.finRange _).all fun i => good? key (args i)

omit [DecidableEq σ.vars] in
theorem good_exact (key : σ.constants → Option K) (t : Term σ) : good? key t = true ↔ Good key t := by
  induction t with
  | var | const => simp [good?,Good]
  | app f a ih => simp [good?,Good,ih]

variable [DecidableEq σ.functionSymbols] [DecidableEq K]

local instance : DecidableEq (imageSig σ K).vars := inferInstanceAs (DecidableEq σ.vars)
local instance : DecidableEq (imageSig σ K).constants := inferInstanceAs (DecidableEq (Option K))
local instance : DecidableEq (imageSig σ K).functionSymbols := inferInstanceAs (DecidableEq σ.functionSymbols)

def accepts (key : σ.constants → Option K) (a b : Term σ) : Bool :=
  good? key a && @decide (image key a = image key b)
    (@Mettapedia.Logic.LP.instDecidableEqTerm (imageSig σ K)
      (inferInstanceAs (DecidableEq σ.vars)) (inferInstanceAs (DecidableEq (Option K)))
      (inferInstanceAs (DecidableEq σ.functionSymbols)) _ _)

theorem matches_exact (key : σ.constants → Option K) (a b : Term σ) :
    accepts key a b = true ↔ Rel key a b := by simp [accepts,good_exact,comparison_exact]

/-- Class-based keys may collide, even completely. They prune candidates,
not successful matches; there is no quotient of the occurrence bag. -/
theorem ordered_probe {I H : Type} [DecidableEq H] (key : σ.constants → Option K)
    (bucket : Term (imageSig σ K) → Option H) (q : Term σ) (label : I → Term σ) (occs : List I) :
    OccurrenceComparison.indexed (accepts key) (fun t => bucket (image key t))
       (fun t => bucket (image key t)) q label occs =
    OccurrenceComparison.scan (accepts key) q label occs := by
  apply OccurrenceComparison.exact_at_handles
  intro t u i j hit hi hj
  rw [((comparison_exact ..).mp ((matches_exact ..).mp hit)).2, hj] at hi
  exact (Option.some.inj hi).symm

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ComparableFiringFrame
