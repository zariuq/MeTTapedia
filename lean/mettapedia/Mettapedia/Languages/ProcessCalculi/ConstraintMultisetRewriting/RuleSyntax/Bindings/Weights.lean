module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Admission
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.RaceProbability
public import Mettapedia.Logic.ModalQuantaleSemantics

/-!
# One source of annotations, several observations

The annotated equation store and the rule closure are ordinary data.
A preference order, a quantale interpretation and a rate interpretation
can agree on those data without identifying their different laws.
Races count each admitted occurrence. The modal projection uses joins.
-/
@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Weights

open Interface (Frames)
open GradedAdmission
open Mettapedia.Logic.ModalQuantaleSemantics

variable {Obj O Q A V : Type} {Tm : Obj → Type} {Hom : Obj → Obj → Type}
  {Ops : Obj → Type → Type → Type 1}
  (X : Frames Tm Hom) (L : Language Ops Tm Hom O Q A) (s : Snapshot Tm O Q)

section Facts

variable {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type}
  (X : Frames Tm Hom) (s : Snapshot Tm O Q)
  [CommMonoid Q] (κ : Sameness Tm Q)

/-- Multiplicative evidence. At neutral annotation the old reading is recovered. -/
def assess {b : Obj} (σ : Hom s.frame b) : Q :=
  (s.facts.map fun x => x.2 * κ b (X.act σ x.1.1) (X.act σ x.1.2)).prod

theorem separate {b : Obj} (σ : Hom s.frame b) :
    assess X s κ σ = (s.facts.map Prod.snd).prod * storeDegree X κ σ s.erase.knowledge := by
  simp only [assess,storeDegree,Snapshot.erase,List.map_map,Function.comp_def]
  induction s.facts with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons,List.prod_cons,ih]; ac_rfl

theorem extends_store [DecidableEq O] (p : Change Tm Hom O Q s.frame)
    {b : Obj} (σ : Hom p.target b) :
    assess X (publish X s p) κ σ =
      assess X s κ (X.comp σ p.along) *
      (p.tell.map fun x => x.2 * κ b (X.act σ x.1.1) (X.act σ x.1.2)).prod := by
  simp [assess,publish,Change.facts,List.map_map,Function.comp_def,X.act_comp]

end Facts

variable [DecidableEq O]

abbrev Event (L : Language Ops Tm Hom O Q A) (s : Snapshot Tm O Q) :=
  {f : Occurrence L s // f.change.Legal s}

def outcome (e : Event L s) := publish X s e.val.change

theorem events (t : Snapshot Tm O Q) :
    (∃ e : Event L s, outcome X L s e = t) ↔ (L.execution X).Moves s t :=
  ⟨fun ⟨⟨f,h⟩,eq⟩ => ⟨f,h,eq⟩,fun ⟨f,h,eq⟩ => ⟨⟨f,h⟩,eq⟩⟩

def compete [Preorder V] (conflict : (x : Snapshot Tm O Q) → Occurrence L x → Occurrence L x → Prop)
    (priority : Q → V) :=
  Admission.prefer (L.execution X) conflict (fun _ f => priority f.weight)

section Modal

variable [CompleteLattice V]

noncomputable def graph (degree : Q → V) : QLTS V (Snapshot Tm O Q) Unit where
  trans x _ y := ⨆ e : Event L x, ⨆ _ : outcome X L x e = y, degree e.val.weight

theorem support (degree : Q → V) (positive : ∀ q, degree q ≠ ⊥) (t : Snapshot Tm O Q) :
    (graph X L degree).trans s () t ≠ ⊥ ↔ (L.execution X).Moves s t := by
  rw [← events]
  constructor
  · intro nonzero
    by_contra absent
    apply nonzero
    exact le_bot_iff.mp (iSup_le fun e => iSup_le fun h => (absent ⟨e,h⟩).elim)
  · rintro ⟨e,h⟩ zero
    apply positive e.val.weight
    apply le_bot_iff.mp
    rw [← zero]
    exact le_iSup_of_le e (le_iSup_of_le h le_rfl)

end Modal

open Classical in
/-- An outcome requested of a finite list of admitted choices.
Normalization is defined only for nonnegative rates with positive total. -/
noncomputable def chance {B : Type*} (rows : List B) (rate : B → ℝ)
    (ask : B → Prop) : Option ℝ :=
  if (∀ x ∈ rows, 0 ≤ rate x) ∧ 0 < (rows.map rate).sum then
    some (((rows.filter fun x => decide (ask x)).map rate).sum / (rows.map rate).sum)
  else none

theorem mass {B : Type*} (rows : List B) (rate : B → ℝ) (safe : ∀ x ∈ rows, 0 ≤ rate x)
    (pos : 0 < (rows.map rate).sum) :
    chance rows rate (fun x => x ∈ rows) = some 1 := by
  classical
  have keep : rows.filter (fun x => @decide (x ∈ rows) (Classical.propDecidable _)) = rows :=
    List.filter_eq_self.mpr fun x hx => @decide_eq_true _ (Classical.propDecidable _) hx
  unfold chance
  rw [ite_eq_left ⟨safe,pos⟩]
  congr 1
  convert div_self pos.ne' using 2
  exact congrArg (fun l : List B => (l.map rate).sum) keep

noncomputable def race (entries : List (Event L s)) (rate : Q → ℝ) (target : Set (Snapshot Tm O Q)) :=
  chance entries (fun e => rate e.val.weight) (fun e => outcome X L s e ∈ target)

open Classical in
theorem all_zero {B : Type*} (rows : List B) (ask : B → Prop) :
    chance rows (fun _ => 0) ask = none := by simp [chance]

open Classical in
theorem filter_sum {B : Type*} (xs : List B) (w : B → ℝ) (p : B → Prop) :
    ((xs.filter fun x => decide (p x)).map w).sum =
      (xs.map fun x => if p x then w x else 0).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases h : p x <;> simp [h,ih]

/-- Comparison with the existing probabilistic step on its admitted list. -/
theorem race_agrees {T S Name : Type} (action : SubstitutionAction T S) (label : O → T)
    (menu : List (AnnotatedRuns.Firing T S O)) (name : AnnotatedRuns.Firing T S O → Name)
    (weight : AnnotatedRuns.Firing T S O → ℝ) (C : Configuration T O)
    (ℓ : Name) (D : Set (Configuration T O))
    (safe : ∀ f ∈ Race.admitted action label menu C, 0 ≤ weight f)
    (total : 0 < Race.total action label menu weight C) :
    chance (Race.admitted action label menu C) weight
      (fun f => name f = ℓ ∧ f.result label C ∈ D) =
      some (Race.prob action label menu name weight C ℓ D) := by
  unfold chance
  rw [ite_eq_left ⟨safe,total⟩,filter_sum]
  unfold Race.prob Race.total
  congr 4
  funext x
  split <;> simp_all

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Weights
