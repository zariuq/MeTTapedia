module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.GuardReadings
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.AskTiming

/-!
# Which solutions can be combined?

The public frame carries the entry knowledge. The private assignments
interpret the local terms of the individual matches. Joint freshness
can put the public assignment and all private assignments into a single
solution if each match agrees on the public data it needs. Explicit reads
and takes need their rows. A guard may also inspect rows it never selects.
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

/-- Guards can be read after matching, or after the tells as well.
Consistency always uses the latter. -/
inductive Phase where
  | matching
  | informed

def Phase.added (p : Phase) (X : Frames Tm Hom) (s : State Tm O) {y : E.Ext s.frame}
    (m : Member O E P y) : EquationStore (Tm (E.target y)) :=
  match p with
  | .matching => m.matchingInformation X s
  | .informed => m.own X s

def Phase.information (p : Phase) (X : Frames Tm Hom) (s : State Tm O) {y : E.Ext s.frame}
    (m : Member O E P y) : EquationStore (Tm (E.target y)) :=
  X.applyStore (E.weaken y) s.knowledge ++ p.added X s m

def Phase.joint (p : Phase) (X : Frames Tm Hom) (s : State Tm O) {y : E.Ext s.frame}
    (rows : List (Member O E P y)) : EquationStore (Tm (E.target y)) :=
  X.applyStore (E.weaken y) s.knowledge ++ rows.flatMap (p.added X s)

@[simp] theorem full_info (X : Frames Tm Hom) (s : State Tm O) {y : E.Ext s.frame}
    (m : Member O E P y) :
    Phase.informed.information X s m = m.firing.information X s :=
  (Member.information_eq X s m).symm

@[simp] theorem fitting_info (X : Frames Tm Hom) (s : State Tm O) {y : E.Ext s.frame}
    (m : Member O E P y) :
    Phase.matching.information X s m = m.firing.askInformation X s := by
  simp only [Phase.information,Phase.added,Member.matchingInformation,
    Firing.askInformation,List.append_assoc]

variable {p : Phase}

theorem Phase.member {u : Hom (E.target x) b} (inside : m ∈ l)
    (sol : X.Models u (p.joint X s l)) : X.Models u (p.information X s m) := by
  obtain ⟨entry,all⟩ := (Frames.models_append _ _ _).mp sol
  exact (Frames.models_append _ _ _).mpr ⟨entry,fun e h =>
    all e (List.mem_flatMap.mpr ⟨m,inside,h⟩)⟩

variable {u v w' : Hom (E.target x) b}

theorem Entry.refl {a : Obj} {f : Hom s.frame a} {g : Hom a b} : Entry X s f g g :=
  fun _ _ => (X.equivalence _).refl _

theorem Entry.symm {a : Obj} {f : Hom s.frame a} {g h : Hom a b} (same : Entry X s f g h) :
    Entry X s f h g := fun t mem => (X.equivalence _).symm (same t mem)

theorem Entry.trans {a : Obj} {f : Hom s.frame a} {g h i : Hom a b}
    (gh : Entry X s f g h) (hi : Entry X s f h i) :
    Entry X s f g i :=
  fun t mem => (X.equivalence _).trans (gh t mem) (hi t mem)

theorem Entry.models {a : Obj} {f : Hom s.frame a} {g h : Hom a b}
    (same : Entry X s f g h) (given : X.Models h (X.applyStore f s.knowledge)) :
    X.Models g (X.applyStore f s.knowledge) := by
  intro e mem
  obtain ⟨pq,inside,rfl⟩ := List.mem_map.mp mem
  exact (congruent (same pq.1 (.inl (List.mem_map_of_mem inside)))
    (same pq.2 (.inr (.inl (List.mem_map_of_mem inside))))).mpr
      (given _ (List.mem_map_of_mem inside))

theorem inherited (sol : X.Models u (p.information X s m)) :
    X.Models u (X.applyStore (E.weaken x) s.knowledge) := by
  exact ((Frames.models_append _ _ _).mp sol).1

theorem Compatible.change (change : Entry X s (E.weaken x) u v)
    (fit : Compatible X s m v w') : Compatible X s m u w' :=
  fit.imp_left change.trans

variable [DecidableEq O]

theorem Compatible.chosen (fit : Compatible X s m u v)
    (ready : Enabled (fun _ : O => ()) s.present (m.selection.commit (T := Unit)))
    (o : O) (used : o ∈ m.selection.taken ∨ o ∈ m.selection.read) :
    X.E (X.act u (m.firing.row X s o)) (X.act v (m.firing.row X s o)) := by
  rcases fit with same | rigid
  · have here : o ∈ s.present := used.elim
      (fun h => ready.taken_subset (List.mem_toFinset.mpr h))
      (fun h => ready.kept_subset (List.mem_toFinset.mpr h))
    exact same _ (.inr (.inr ⟨_,here,rfl⟩))
  · exact rigid.uses o used _ u v

/-- The guarded member may also tell equations. A tell mentions only
opened terms, while a positive match connects one to an entry row. -/
theorem Local.models (localEq : Local X m u v) (fit : Compatible X s m u v)
    (ready : Enabled (fun _ : O => ()) s.present (m.selection.commit (T := Unit)))
    (sol : X.Models v (p.information X s m)) :
    X.Models u (p.added X s m) := by
  have own := ((Frames.models_append _ _ _).mp sol).2
  intro e mem
  have holds := own e mem
  have mem : e ∈ m.own X s := by
    cases p with
    | matching => exact List.mem_append_left _ mem
    | informed => exact mem
  unfold Member.own at mem
  simp only [List.mem_append] at mem
  rcases mem with (took|read) | told
  · unfold Firing.matching at took
    rw [← List.map_uncurry_zip_eq_zipWith] at took
    obtain ⟨⟨p,o⟩,inside,rfl⟩ := List.mem_map.mp took
    obtain ⟨term,source,rfl⟩ := List.mem_map.mp (List.of_mem_zip inside).1
    exact (congruent (localEq _ (Scope.take_mem_terms source))
      (fit.chosen ready o (.inl (List.of_mem_zip inside).2))).mpr holds
  · unfold Firing.matching at read
    rw [← List.map_uncurry_zip_eq_zipWith] at read
    obtain ⟨⟨p,o⟩,inside,rfl⟩ := List.mem_map.mp read
    obtain ⟨term,source,rfl⟩ := List.mem_map.mp (List.of_mem_zip inside).1
    exact (congruent (localEq _ (Scope.read_mem_terms source))
      (fit.chosen ready o (.inr (List.of_mem_zip inside).2))).mpr holds
  · obtain ⟨eqn,inside,rfl⟩ := List.mem_map.mp told
    exact (congruent (localEq _ (Scope.tell_mem_terms inside).1)
      (localEq _ (Scope.tell_mem_terms inside).2)).mpr holds

/-- Joint realization at any common target, without deciding that
there is a unique principal solution. -/
theorem combine (base : Hom (E.target x) b) (pick : Member O E P x → Hom (E.target x) b)
    (fresh : (Bag.mk x l).Fresh X s)
    (known : X.Models base (X.applyStore (E.weaken x) s.knowledge))
    (ready : ∀ i ∈ l, Enabled (fun _ : O => ()) s.present (i.selection.commit (T := Unit)))
    (solves : ∀ i ∈ l, X.Models (pick i) (p.information X s i))
    (fit : ∀ i ∈ l, Compatible X s i base (pick i)) :
    ∃ joint : Hom (E.target x) b, X.Models joint (p.joint X s l) ∧
      ∀ i ∈ l, Observes X s i joint (pick i) := by
  obtain ⟨joint,publicEq,ruleEq⟩ := Realized.pick X
    (fun m => X.comp (pick m) m.opening) l (fresh b (X.comp base (E.weaken x)))
  have same : Entry X s (E.weaken x) joint base := by
    intro t ht
    rw [← X.act_comp base]
    exact publicEq _ ht
  have localEq (i : Member O E P x) (hi : i ∈ l) : Local X i joint (pick i) := by
    intro t ht
    rw [← X.act_comp (pick i)]
    exact ruleEq i hi t ht
  refine ⟨joint,(Frames.models_append _ _ _).mpr ⟨same.models known,?_⟩,
    fun i hi => (localEq i hi).observes ((fit i hi).change same)⟩
  intro e mem
  obtain ⟨i,hi,inside⟩ := List.mem_flatMap.mp mem
  exact (localEq i hi).models ((fit i hi).change same) (ready i hi) (solves i hi) e inside

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Separation
