module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Locality

/-!
# Modal observation and races on the same admitted events

Live states identify label changes on unoccupied slots. A visible
action may distinguish any components of the site, caller, history
and edit. The coefficient is the same execution-dependent quantity
used by preference. A modal observer takes a join of strengths. A
finite race counts the rates of individual occurrences before
normalizing. The two projections have different aggregation laws.
-/
@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Readouts

open Interface (Frames)
open Locality (Same Choice Action observed)
open LocalProgram (Policy Pricing evaluate)
open Mettapedia.Logic.ModalQuantaleSemantics
open Mettapedia.Logic.ModalMuCalculus (Formula)
open Mettapedia.Algebra.QuantaleWeakness (IsCommQuantale)

universe uO uOp uLabel uTruth
variable {Obj : Type uO} {Tm : Obj → Type} {Hom : Obj → Obj → Type}
  {O Q : Type} {Local : Obj → Type → Type → Type uOp}

def liveEq (Tm : Obj → Type) (O Q : Type) : Setoid (Snapshot Tm O Q) where
  r := Same
  iseqv := by
    refine ⟨fun s => ⟨s.label,fun _ _ => rfl,rfl⟩,fun h => h.symm,?_⟩
    rintro s t u ⟨l,h,rfl⟩ ⟨k,g,rfl⟩
    exact ⟨k,fun i hi => (g i hi).trans (h i hi),rfl⟩

abbrev Live (Tm : Obj → Type) (O Q : Type) := Quotient (liveEq Tm O Q)

def visible (s : Snapshot Tm O Q) : Live Tm O Q := Quotient.mk _ s

theorem visible_iff {s t : Snapshot Tm O Q} : visible s = visible t ↔ Same s t :=
  ⟨Quotient.exact,@Quotient.sound _ (liveEq Tm O Q) s t⟩

variable [DecidableEq O] (X : Frames Tm Hom) (P : Policy Tm Q)
  (L : LocalProgram.System Local Tm Hom O Q)
  {V : Type} [Monoid V] (W : Pricing L V)
  {Act : Type uLabel} (label : Action L → Act)

def read {B : Type*} (atom : ∀ a, Access.Readout (Tm a) O Q → B) : Live Tm O Q → B :=
  Quotient.lift (fun s => atom s.frame (Access.atCut s)) (by
    rintro s _ ⟨l,h,rfl⟩
    exact congrArg (atom s.frame) (Access.erased s l h).symm)

def value (action : Action L) : V :=
  W.start (L.prior action.1 action.2.1) *
    Mettapedia.GSLT.Dynamics.ResumptionAlgebra.score (W.answer action.1) action.2.2.2.1

theorem same_score {s : Snapshot Tm O Q} (c : Choice X P L s) :
    value L W ((observed X P L).action s c) = evaluate L s W c.val := rfl

def mark {s : Snapshot Tm O Q} (c : Choice X P L s) : Act × Live Tm O Q × V :=
  (label ((observed X P L).action s c),
   visible ((observed X P L).next s c), evaluate L s W c.val)

/-- A live change of representative gives a bijection of physical
choices preserving the observation, live result and price together. -/
theorem match_events {s t : Snapshot Tm O Q} (same : Same s t) :
    ∃ e : Choice X P L s ≃ Choice X P L t,
      ∀ c, mark X P L W label c = mark X P L W label (e c) := by
  obtain ⟨e,align⟩ := Locality.comparison X P L same
  refine ⟨e,fun c => ?_⟩
  obtain ⟨action,states⟩ := align c
  unfold mark
  rw [← same_score X P L W c, ← same_score X P L W (e c), action,
    visible_iff.mpr states]

section Modal

variable {D : Type uTruth} [CompleteLattice D] (strength : V → D)

noncomputable def incoming (s : Snapshot Tm O Q) (a : Act) (y : Live Tm O Q) : D :=
  ⨆ c : {c : Choice X P L s //
      (mark X P L W label c).1 = a ∧ (mark X P L W label c).2.1 = y},
    strength (mark X P L W label c.val).2.2

theorem incoming_le {s t : Snapshot Tm O Q} (same : Same s t) (a : Act) (y : Live Tm O Q) :
    incoming X P L W label strength s a y ≤ incoming X P L W label strength t a y := by
  obtain ⟨e,eq⟩ := match_events X P L W label same
  unfold incoming
  refine iSup_le fun ⟨c,h⟩ => le_iSup_of_le ⟨e c,?_⟩ ?_
  · simpa only [← eq] using h
  · exact le_of_eq (congrArg (fun p => strength p.2.2) (eq c))

noncomputable def graph : QLTS D (Live Tm O Q) Act where
  trans := Quotient.lift (incoming X P L W label strength) (by
    intro s t h
    funext a y
    exact le_antisymm (incoming_le X P L W label strength h a y)
      (incoming_le X P L W label strength (Locality.Same.symm h) a y))

theorem support (s : Snapshot Tm O Q) (a : Act) (y : Live Tm O Q) :
    (graph X P L W label strength).trans (visible s) a y ≠ ⊥ ↔
      ∃ c : Choice X P L s, (mark X P L W label c).1 = a ∧
        (mark X P L W label c).2.1 = y ∧ strength (mark X P L W label c).2.2 ≠ ⊥ := by
  change incoming X P L W label strength s a y ≠ ⊥ ↔ _
  simp [incoming,ne_eq,iSup_eq_bot,not_forall]

variable [CommMonoid D] [IsCommQuantale D] {n : ℕ}

/-- The environment supplies atoms of the state language, including
tests on scoped live terms. Fixed point variables extend this environment. -/
noncomputable def observe (atoms : Fin n → Live Tm O Q → D)
    (formula : Formula Act n) (s : Snapshot Tm O Q) :=
  qSatisfies (graph X P L W label strength) atoms formula (visible s)

omit [IsCommQuantale D] in
theorem insensitive (atoms : Fin n → Live Tm O Q → D)
    (formula : Formula Act n) {s t : Snapshot Tm O Q} (same : Same s t) :
    observe X P L W label strength atoms formula s =
    observe X P L W label strength atoms formula t := by
  unfold observe
  rw [visible_iff.mpr same]

theorem diamond (atoms : Fin n → Live Tm O Q → D) (formula : Formula Act n)
    (s : Snapshot Tm O Q) (a : Act) :
    observe X P L W label strength atoms (.diamond a formula) s =
      ⨆ c : {c : Choice X P L s // (mark X P L W label c).1 = a},
        strength (mark X P L W label c.val).2.2 *
          observe X P L W label strength atoms formula ((observed X P L).next s c.val) := by
  let sat := qSatisfies (graph X P L W label strength) atoms formula
  change (⨆ y, incoming X P L W label strength s a y * sat y) = _
  simp only [incoming,Quantale.iSup_mul_distrib]
  apply le_antisymm
  · refine iSup_le fun y => iSup_le fun ⟨c,ha,hy⟩ => le_iSup_of_le ⟨c,ha⟩ ?_
    subst y
    exact le_rfl
  · refine iSup_le fun ⟨c,ha⟩ => le_iSup_of_le (mark X P L W label c).2.1 ?_
    exact le_iSup_of_le ⟨c,ha,rfl⟩ le_rfl
end Modal

/-- The caller supplies a finite enumeration of the races in view.
Multiplicity is physical. A repeated entry is another contestant.
Completeness of the enumeration is a separate premise for a global race. -/
noncomputable def race {s : Snapshot Tm O Q} (events : List (Choice X P L s))
    (rate : V → ℝ) (accept : Act → Live Tm O Q → Prop) : Option ℝ :=
  Weights.chance (events.map (mark X P L W label))
    (fun row => rate row.2.2) (fun row => accept row.1 row.2.1)

/-- The same bijection preserves every race from every finite list,
even at rate zero, across a change to the labels of dead cells. -/
theorem races {s t : Snapshot Tm O Q} (same : Same s t) :
    ∃ move : Choice X P L s ≃ Choice X P L t,
      ∀ (events : List (Choice X P L s)) rate accept,
        race X P L W label events rate accept =
          race X P L W label (events.map move) rate accept := by
  obtain ⟨e,good⟩ := match_events X P L W label same
  refine ⟨e,fun events rate accept => ?_⟩
  have used : events.map (mark X P L W label) = (events.map e).map (mark X P L W label) := by
    rw [List.map_map]
    exact List.map_congr_left (fun f _ => good f)
  unfold race
  rw [used]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Readouts
