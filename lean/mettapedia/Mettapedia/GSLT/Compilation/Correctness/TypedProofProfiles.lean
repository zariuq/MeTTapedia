module

public import Mettapedia.GSLT.Compilation.Correctness.TypedProofSupport
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Finite

/-!
# Simultaneous restriction to finite free contexts

Two typed proof occurrences may have different contexts even when
their proofs never inspect the differing entry. Restricting only
to the names used in the proofs can invent a meeting of endpoints.
Each disagreement has a finite witness. Include the witnesses of
all comparisons in the finite family, also after changing sorts.

The result holds for every sufficiently large finite set of names.
A particular finite set need not suffice to decide equality of two
arbitrary assignments.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages

open Filter
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext)
open Roots (Record profile free_profile)
open ReplacementInterpretations

namespace Roots

theorem detects (F G : FreeTypeContext) :
    ∀ᶠ s : Finset String in atTop, F.restrictTo s.toList = G.restrictTo s.toList ↔ F = G := by
  by_cases same : F = G
  · subst G
    exact Eventually.of_forall (fun _ => iff_of_true rfl rfl)
  · obtain ⟨x,miss⟩ := Classical.not_forall.mp (fun h => same (funext h))
    filter_upwards [eventually_ge_atTop ({x} : Finset String)] with s included
    have mem : x ∈ s.toList :=
      Finset.mem_toList.mpr (included (Finset.mem_singleton_self _))
    constructor
    · intro h
      have atX := congrFun h x
      rw [FreeTypeContext.restrictTo_apply_of_mem _ _ _ mem,
        FreeTypeContext.restrictTo_apply_of_mem _ _ _ mem] at atX
      exact (miss atX).elim
    · rintro rfl
      rfl

theorem map_profile (f : Interpretation) (F : FreeTypeContext) (xs : List String) :
    (F.restrictTo xs).map f.types = (F.map f.types).restrictTo xs := by
  funext x
  by_cases h : x ∈ xs <;> simp [FreeTypeContext.map,FreeTypeContext.restrictTo,h]

end Roots

namespace Stage.Visit

variable {A B : Stage} (p : A.Visit) (q : B.Visit)

theorem detects_observation :
    ∀ᶠ s : Finset String in atTop, (p.onNames s.toList).observed ↔ p.observed := by
  by_cases h : p.observed
  · obtain ⟨xs,move⟩ := p.finite_iff.mp h
    filter_upwards [eventually_ge_atTop xs.toFinset] with s inc
    exact iff_of_true (move _ (fun _ mem => Finset.mem_toList.mpr
      (inc (List.mem_toFinset.mpr mem)))) h
  · exact Eventually.of_forall (fun _ => ⟨p.lift,fun ok => (h ok).elim⟩)

def state (b : Bool) : Typed.State :=
  if b then ⟨p.question.free,p.question.ambient,p.question.output,p.after⟩
  else ⟨p.question.free,p.question.ambient,p.question.input,p.before⟩

theorem detects_state :
    ∀ᶠ s : Finset String in atTop, ∀ b c,
      (p.onNames s.toList).state b = (q.onNames s.toList).state c ↔ p.state b = q.state c := by
  filter_upwards [Roots.detects p.question.free q.question.free] with s names
  intro b c
  cases b <;> cases c <;> simp only [state,onNames,under,ite_true,Bool.false_eq_true,ite_false,
    Typed.State.mk.injEq,names]

theorem detects_action (f : Roots.Interpretation) :
    ∀ᶠ s : Finset String in atTop,
      f.carries (p.onNames s.toList) (q.onNames s.toList) ↔ f.carries p q := by
  filter_upwards [p.detects_observation,q.detects_observation,
    Roots.detects q.question.free (p.question.free.map f.types)] with s left right names
  simp only [Roots.Interpretation.carries,Readback.sends,left,right]
  have question : (q.onNames s.toList).question = f.question (p.onNames s.toList).question ↔
      q.question = f.question p.question := by
    have fields (x y : ContextualReduction.Judgment) :
        x = y ↔ x.free = y.free ∧ x.ambient = y.ambient ∧ x.input = y.input ∧
          x.output = y.output := by cases x; cases y; simp
    rw [fields,fields q.question]
    simp only [Roots.Interpretation.question,onNames,under,Roots.map_profile,names]
  rw [question]
  rfl

end Stage.Visit

namespace Roots

variable {I M : Type*} [Finite I] [Finite M] {A : I → Stage}
  (p : ∀ i, (A i).Visit) (maps : M → Interpretation)

def accepts (s : Finset String) (rows : ∀ i, Record (A i)) :=
  (∀ i, (rows i).data = (p i).onNames s.toList) ∧
  (∀ i j b c, (rows i).data.state b = (rows j).data.state c ↔
    (p i).state b = (p j).state c) ∧
  (∀ i j m, Record.check (maps m) (rows i) (rows j) ↔
    (maps m).carries (p i) (p j)) ∧
  ∀ᶠ n : Nat in atTop, ∀ i, (A i).Offered n (A i).result ∧
    (rows i).data.verify n ∧ rows i ∈ ((p i).request s.toList).issue (A i) n

theorem submitted (valid : ∀ i, (p i).observed) :
    ∀ᶠ s : Finset String in atTop, ∃ rows, accepts p maps s rows := by
  have observed : ∀ᶠ s : Finset String in atTop, ∀ i, ((p i).onNames s.toList).observed :=
    eventually_all.mpr fun i => (p i).detects_observation.mono fun _ eq => eq.mpr (valid i)
  have comparisons : ∀ᶠ s : Finset String in atTop, ∀ i j b c,
      ((p i).onNames s.toList).state b = ((p j).onNames s.toList).state c ↔
      (p i).state b = (p j).state c :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => (p i).detects_state (p j)
  have actions : ∀ᶠ s : Finset String in atTop, ∀ i j m,
      (maps m).carries ((p i).onNames s.toList) ((p j).onNames s.toList) ↔
      (maps m).carries (p i) (p j) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_all.mpr fun m => (p i).detects_action (p j) (maps m)
  filter_upwards [observed,comparisons,actions] with s active ends applied
  let rows (i : I) : Record (A i) :=
    ⟨profile (p i).question.free s.toList,(p i).onNames s.toList,(free_profile ..).symm,active i⟩
  refine ⟨rows,fun _ => rfl,ends,fun i j m => (Record.check_iff ..).trans (applied i j m),
    eventually_all.mpr (fun i => ?_)⟩
  let r := rows i
  let request := (p i).request s.toList
  have selected : request.names r := r.submitted
  obtain ⟨d,seen⟩ := (A i).supplied request.judgment request.before request.proof request.after
    r.data ⟨selected.2.1,selected.2.2.1,selected.2.2.2.1,selected.2.2.2.2,r.valid⟩
  obtain ⟨k,ready⟩ := ((A i).joint (fun _ : Unit => r.data)).mp (fun _ => r.valid)
  filter_upwards [eventually_ge_atTop d,eventually_ge_atTop k] with n enough built
  exact ⟨(ready n built).1,(ready n built).2 (),List.mem_map.mpr
    ⟨⟨r.data,seen n enough⟩,List.mem_attach _ _,rfl⟩⟩

theorem accepted_iff :
    (∀ i, (p i).observed) ↔ ∀ᶠ s : Finset String in atTop, ∃ rows, accepts p maps s rows := by
  refine ⟨submitted p maps,fun h => ?_⟩
  obtain ⟨s,rows,ready⟩ := h.exists
  exact fun i => (p i).lift (keys := s.toList) ((ready.1 i) ▸ (rows i).valid)

#print axioms detects
#print axioms Stage.Visit.detects_action
#print axioms accepted_iff

end Roots
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages
