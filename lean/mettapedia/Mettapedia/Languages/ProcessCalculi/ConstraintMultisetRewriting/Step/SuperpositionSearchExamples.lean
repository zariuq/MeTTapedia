module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.SuperpositionGivenClause
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.SuperpositionKBOComparison
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.SuperpositionLiftingControls
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.SuperpositionSelection

/-!
# Executing scheduled non-ground superposition

Use the earlier signature and clauses, this time with a decidable
Knuth--Bendix comparison and explicit lane choices. The two positive
policies have a completeness proof; the single-equation case has a
model and cannot generate the empty clause with any schedule.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.SearchExamples

open Mettapedia.Logic.LP
open Mettapedia.GSLT.Core WeightedOccurrenceControl GivenClauseLoop Generation
open LiftingControls

def params : KBOParams csig where
  weight _ := 1
  weight_pos _ := by decide
  prec := Sum.elim (fun c => 2 * c.val) (fun f => 2 * fnCode f + 1)
  prec_injective := by
    rintro (c|f) (d|g) e <;> simp only [Sum.elim_inl, Sum.elim_inr] at e
    · exact congrArg Sum.inl (Fin.ext (by omega))
    · omega
    · omega
    exact congrArg Sum.inr (fnCode_injective (by omega))

local instance : LinearOrder (GroundTerm csig) := params.order
local instance : WellFoundedLT (GroundTerm csig) := params.order_wellFounded
local instance : GroundSimplification csig := params.order_simplification

abbrev C := NClause csig
abbrev Job := Entry C

def freshNames : Agenda.Renamings csig := Agenda.Renamings.evenOdd (Equiv.refl ℕ)

def calculus : Rules C := Agenda.rules params.grounded.toStableOrder freshNames

def observe (c : C) (_ : List C) := if c = [] then some () else none

def score (e : Job) := (e.clause.map fun l => params.w l.lhs + params.w l.rhs).sum

def weight := Timed.sorted score

def weighted : Fin 2 → QueueDiscipline Job := pair score weight

def rotation (i : Fin 2) := if i = 0 then fifo C else weight

def input := [pxx,pbNeB]

def probe (goals : List C) (lanes : Fin 2 → QueueDiscipline Job)
    (clock : ℕ → Fin 2) (n : ℕ) :=
  let s := search calculus observe goals lanes clock n
  (s.processed.map (fun x => (x.height,x.batch,x.slot,x.clause.length)),
    s.passive.live.map (fun x => x.clause.length))

/-- A unit equation and its denial, independent of how the sides
are sorted for display by the chosen ground order. -/
theorem incompatible :
    ¬ ∃ I : Congruence csig, ∀ c ∈ input, ∀ θ : Grounding csig,
      Models I.rel (NClause.ground θ c) := by
  rintro ⟨I,h⟩
  have symmetry : ∀ s t, I.rel s t → I.rel t s := fun _ _ e => I.equivalence.symm e
  have eq : Models I.rel (Lit.make false (gp gb) gb ::ₘ 0) := h pxx (by simp [input]) θb
  have ne : Models I.rel (Lit.make true (gp gb) gb ::ₘ 0) := h pbNeB (by simp [input]) θb
  simp only [models_cons,Lit.holds_make symmetry,not_models_zero,
    Bool.false_eq_true,↓reduceIte,or_false] at eq ne
  exact ne eq

theorem balanced_refutes {a : ℕ} (w : ℕ) (pos : 0 < a) :
    ∃ n, [] ∈ Generation.clauses calculus observe input weighted (Clock.Balance.clock a w) n :=
  (Agenda.age_weight params.grounded freshNames observe input θb score weight w pos).mpr incompatible

theorem blocks_refute :
    ∃ n, [] ∈ Generation.clauses calculus observe input rotation Clock.Controls.blocked n :=
  (Agenda.block_rotation params.grounded freshNames observe input rotation θb
    Clock.Controls.quota (by decide) (i := 0) (w := 2) (by decide) (by decide) rfl).mpr incompatible

/-- Distinguish the three constants, interpret p as identity and the
other function symbols as constant zero. -/
def colour : GroundTerm csig → Fin 4
  | .const c => c
  | .app .p children => colour (children 0)
  | .app .q _ | .app (.lit _) _ | .app .cons _ => 0

def quotientModel : Congruence csig where
  rel x y := colour x = colour y
  equivalence := ⟨fun _ => rfl,Eq.symm,Eq.trans⟩
  compatible c := by
    intro x y he
    induction c with
    | hole => exact he
    | app f args i sub ih =>
      cases f with
      | p =>
        have zero : i = (0 : Fin 1) := Subsingleton.elim ..
        rw [zero]
        simp only [Ctx.fill,colour,Function.update_self,ih]
      | q | lit | cons => rfl

theorem consistent (θ : Grounding csig) :
    Models quotientModel.rel (NClause.ground θ pxx) := by
  rw [pxx,NClause.ground_cons,models_cons]
  left
  rw [NLit.ground,Lit.holds_make (fun _ _ h => quotientModel.equivalence.symm h)]
  rfl

theorem no_false_positive {k : ℕ} [NeZero k] (views : Fin k → QueueDiscipline Job)
    (turns : ℕ → Fin k) (n : ℕ) :
    [] ∉ Generation.clauses calculus observe [pxx] views turns n := by
  intro h
  have wrong := Agenda.sound params.grounded freshNames observe [pxx] views turns n h θb
  apply not_models_zero quotientModel.rel
  apply wrong quotientModel
  rintro _ ⟨D,here,θ,rfl⟩
  have e : D = pxx := List.mem_singleton.mp here
  rw [e]
  exact consistent θ

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.SearchExamples
