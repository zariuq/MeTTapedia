module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.LocalProgram
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.EventMultiplicity

/-!
# Changing the labels of unoccupied slots

For request-local programs changing a dead label preserves the whole
event fibre. The action includes the chosen site, caller argument,
ordered transcript and proposed change. Labels of atoms made later
come from their derivation. No side condition about a particular program
or predicate is needed.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Locality

open Interface (Frames)
open LocalProgram (Policy execute Event issued)
open MeTTaCalculus.OccurrenceCommits

variable {Obj : Type*} {O Q : Type} {Tm : Obj → Type} {Hom : Obj → Obj → Type}
  {Local : Obj → Type → Type → Type*} [DecidableEq O]
  (X : Frames Tm Hom) (P : Policy Tm Q) (L : LocalProgram.System Local Tm Hom O Q)

def Same (s t : Snapshot Tm O Q) : Prop :=
  ∃ lab : O → Tm s.frame, (∀ o ∈ s.present, lab o = s.label o) ∧ {s with label := lab} = t

omit [DecidableEq O] in
theorem Same.symm {s t : Snapshot Tm O Q} (h : Same s t) : Same t s := by
  obtain ⟨lab,live,rfl⟩ := h
  exact ⟨s.label,fun i hi => (live i hi).symm,rfl⟩

abbrev Choice (s : Snapshot Tm O Q) := {e : Event L s // (execute X P L).allows e}

abbrev Action := (a : Obj) × L.Site a × L.Input a ×
  Adaptive.History (LocalProgram.Questions Tm O Q Local a) × Change Tm Hom O Q a

def observed : Interface.EventMultiplicity.System (Snapshot Tm O Q) (Action L) where
  Choice := Choice X P L
  action s f := ⟨s.frame,f.val.site,f.val.input,f.val.log,f.val.change⟩
  next s f := publish X s f.val.change

variable (s : Snapshot Tm O Q) (lab : O → Tm s.frame)
  (live : ∀ i ∈ s.present, lab i = s.label i)

include live in
theorem legal (p : Change Tm Hom O Q s.frame) :
    p.Legal {s with label := lab} ↔ p.Legal s := by
  rw [Change.legal_iff, Change.legal_iff]
  have region (q : PredicateQuery O (Tm s.frame)) :
      q.Holds lab s.present ↔ q.Holds s.label s.present := by
    have same := congrArg (fun x => x.region q.region) (Access.erased s lab live)
    exact iff_of_eq (congrArg (· = q.seen) same)
  simp only [region]

include live in
theorem after (p : Change Tm Hom O Q s.frame) (allowed : p.Legal s) :
    Same (publish X s p) (publish X {s with label := lab} p) := by
  refine ⟨_,?_,rfl⟩
  intro o present
  rcases mem_fire.mp present with ⟨old,_⟩ | new
  · have absent : o ∉ p.selection.made :=
      fun h => Finset.disjoint_left.mp allowed.2.2.2.fresh (List.mem_toFinset.mpr h) old
    simp only [publish,Firing.relabel_of_not_mem _ _ _ absent,live o old]
  · have ins : o ∈ p.selection.made := List.mem_toFinset.mp new
    rw [← List.map_fst_zip (l₂ := p.produce) allowed.2.2.1.le] at ins
    obtain ⟨⟨a,t⟩,member,rfl⟩ := List.mem_map.mp ins
    exact (Firing.relabel_zip _ _ _ allowed.2.1 allowed.2.2.1 (a,t) member).trans
      (Firing.relabel_zip _ _ _ allowed.2.1 allowed.2.2.1 (a,t) member).symm

def lift (live : ∀ i ∈ s.present, lab i = s.label i) (f : Choice X P L s) :
    Choice X P L {s with label := lab} := by
  refine ⟨⟨f.val.site,f.val.input,f.val.log,f.val.change,?_⟩,
    ⟨(legal s lab live _).mpr f.property.1,f.property.2⟩⟩
  unfold issued
  rw [Access.erased s lab live]
  exact f.val.proof

def choices (live : ∀ i ∈ s.present, lab i = s.label i) :
    Choice X P L s ≃ Choice X P L {s with label := lab} where
  toFun := lift X P L s lab live
  invFun := lift X P L {s with label := lab} s.label (fun i hi => (live i hi).symm)
  left_inv _ := rfl
  right_inv _ := rfl

theorem comparison {x y : Snapshot Tm O Q} (h : Same x y) :
    ∃ e : Choice X P L x ≃ Choice X P L y,
      ∀ c, (observed X P L).action x c = (observed X P L).action y (e c) ∧
        Same ((observed X P L).next x c) ((observed X P L).next y (e c)) := by
  obtain ⟨l,h,rfl⟩ := h
  exact ⟨choices X P L x l h,fun c => ⟨rfl,after X x l h c.val.change c.property.1⟩⟩

noncomputable def bisimulation :
    Interface.EventMultiplicity.Bisimulation (observed X P L) (observed X P L) Same where
  choices h := (comparison X P L h).choose
  actions h c := ((comparison X P L h).choose_spec c).1
  successors h c := ((comparison X P L h).choose_spec c).2

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Locality
