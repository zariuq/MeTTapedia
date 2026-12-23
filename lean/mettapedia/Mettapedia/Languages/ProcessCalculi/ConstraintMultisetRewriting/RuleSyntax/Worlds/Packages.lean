module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.GradedRuns
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.RuleOccurrences.Step

/-!
# Receiving a world at an outer Transform firing

A package is a value of an inner state type. Its frame is carried inside
the value. The outer action has no authority to open that frame. A private
path supplies the evidence for one permitted interaction. A read observes
the path's outcome, a move installs it at one fresh occurrence. Neither
operation grants the right to duplicate a resource.

The program below has a site for each witnessed experiment. This is a
semantic presentation. It need not be finite or effectively enumerable.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Worlds.Packages

open Interface (Frames Execution)
open MeTTaCalculus.OccurrenceCommits (Enabled fire)
universe uO uH uT uW uI uE uSlot uP
variable {Obj : Type uO} {Tm : Obj → Type uT} {Hom : Obj → Obj → Type uH}
  (X : Frames Tm Hom) {W : Type uW} {I : Type uI} [DecidableEq I] {F : W → Type uE}
  {Slot : Type uSlot}

/-- A sealed world is inert under every outer substitution. -/
abbrev Term (Tm : Obj → Type uT) (W : Type uW) (a : Obj) := Tm a ⊕ W

def extend (W : Type uW) : Frames (Term Tm W) Hom where
  E := fun x y => match x,y with
    | .inl a, .inl b => X.E a b
    | .inr a, .inr b => a = b
    | _, _ => False
  equivalence := by
    intro a
    refine ⟨?_,?_,?_⟩
    · rintro (t|w)
      · exact (X.equivalence a).refl t
      · rfl
    · rintro (t|w) (u|v) h
      · exact (X.equivalence a).symm h
      · contradiction
      · contradiction
      · exact Eq.symm h
    · rintro (t|w) (u|v) (l|r) h k
      · exact (X.equivalence a).trans h k
      all_goals first | contradiction | exact Eq.trans h k
  act σ := Sum.map (X.act σ) id
  id := X.id
  comp := X.comp
  act_id := by rintro _ (t|w) <;> simp [X.act_id]
  act_comp := by rintro _ _ _ _ _ (t|w) <;> simp [X.act_comp]
  preserves := by
    rintro a b σ (t|w) (u|v) h
    · exact X.preserves σ h
    · contradiction
    · contradiction
    · exact h

theorem sealed {a b : Obj} (σ : Hom a b) (w : W) :
    (extend X W).act σ (.inr w) = .inr w := rfl

inductive Access where
  | inspect
  | move

/-- A policy may inspect the whole private history, including which
held rule occurred. No negative conclusion follows from a missing path. -/
abbrev Policy (A : Execution X I W F) :=
  (mode : Access) → (before after : W) → A.Path before after → Type uP

variable {X}

structure Trial (A : Execution X I W F) (permit : Policy X A) where
  mode : Access
  before : W
  after : W
  trace : A.Path before after
  permitted : permit mode before after trace

variable {A : Execution X I W F} {permit : Policy X A}

def rule (a : Obj) (p : Trial A permit) : Rule (Term Tm W) :=
  ⟨a, (match p.mode with
    | .inspect => ⟨[], [.inr p.before], [], [], []⟩
    | .move => ⟨[.inr p.before], [], [], [], [.inr p.after]⟩), []⟩

def program (A : Execution X I W F) (permit : Policy X A) (a : Obj) :
    Program (Term Tm W) := ⟨Trial A permit, rule a⟩

def plan (mode : Access) (i j : Slot) : Selection Slot :=
  match mode with
  | .inspect => ⟨[],[i],[]⟩
  | .move => ⟨[i],[],[j]⟩

def offer (a : Obj) (p : Trial A permit) (i j : Slot) :
    Firing Slot (show Extensions.{uO,uH,0} Hom from Extensions.identity (extend X W))
      (program A permit a) a :=
  ⟨rule a p, ⟨p,rfl⟩, PUnit.unit, X.id a, plan p.mode i j, []⟩

variable (s : State (Term Tm W) Slot) (p : Trial A permit) (i j : Slot)

theorem info :
    (offer s.frame p i j).information (extend X W) s =
      s.knowledge ++ [(.inr p.before, s.label i)] := by
  unfold Firing.information
  change (extend X W).applyStore ((extend X W).id s.frame) s.knowledge ++ _ ++ _ ++ _ = _
  rw [Frames.applyStore_id]
  cases p with
  | mk mode before after trace passed =>
    cases mode <;> simp [offer,rule,plan,Firing.matching,Firing.opened,
      Firing.row,RuleInstance.map,Extensions.identity,Frames.act_id,sealed]

theorem shaped : (offer s.frame p i j).Shapes (extend X W) s := by
  cases p with
  | mk mode before after trace passed =>
    cases mode <;> refine ⟨?_, by simp [offer,plan], by simp [offer,plan], rfl,rfl,rfl,rfl⟩
    all_goals
      intro b g h
      refine ⟨g, ?_, ?_⟩
      · intro t _
        change (extend X W).E
          ((extend X W).act g ((extend X W).act ((extend X W).id _) t)) ((extend X W).act g t)
        rw [Frames.act_id]
        exact ((extend X W).equivalence b).refl _
      · intro t member
        have only : ∀ l : List W, t ∈ l.map (Sum.inr : W → Term Tm W s.frame) →
            ∃ w, t = Sum.inr w := by
          intro l mem
          obtain ⟨w,_,rfl⟩ := List.mem_map.mp mem
          exact ⟨w,rfl⟩
        have rigid : ∃ w, t = Sum.inr w := by
          first | exact only [before] member | exact only [before,after] member
        obtain ⟨w,rfl⟩ := rigid
        rfl

theorem possible :
    (extend X W).Solvable ((offer s.frame p i j).information (extend X W) s) ↔
      (extend X W).Solvable s.knowledge ∧ s.label i = .inr p.before := by
  rw [info]
  constructor
  · rintro ⟨b, σ, models⟩
    refine ⟨⟨b,σ,fun e h => models e (List.mem_append_left _ h)⟩,?_⟩
    have h := models (.inr p.before, s.label i) (List.mem_append_right _ List.mem_cons_self)
    cases e : s.label i with
    | inl t => rw [e] at h; exact False.elim h
    | inr w => rw [e] at h; exact congrArg Sum.inr (Eq.symm h)
  · rintro ⟨⟨b, σ, models⟩, eq⟩
    refine ⟨b,σ,?_⟩
    rw [eq]
    intro e mem
    rcases List.mem_append.mp mem with old | new
    · exact models e old
    · have h := List.mem_singleton.mp new
      subst e
      rfl

variable [DecidableEq Slot]

/-- Exact enabling at the commit point. The package can have arbitrarily
many private rows and rules. Only the outer slot and its fresh destination
participate in the outer resource test. -/
theorem admits_iff :
    (offer s.frame p i j).Admits (extend X W) s ↔
      (extend X W).Solvable s.knowledge ∧ s.label i = .inr p.before ∧
        i ∈ s.present ∧ (p.mode = .move → j ∉ s.present) := by
  have en :
      Enabled (fun _ : Slot => ()) s.present ((plan p.mode i j).commit (T := Unit)) ↔
      i ∈ s.present ∧ (p.mode = .move → j ∉ s.present) := by
    cases p.mode <;> constructor
    · intro h
      exact ⟨h.kept_subset (by simp [plan,Selection.commit]), by simp⟩
    · rintro ⟨hi,_⟩
      refine ⟨?_,?_,?_,?_,?_⟩ <;> simp [plan,Selection.commit,hi]
    · intro h
      exact ⟨h.taken_subset (by simp [plan,Selection.commit]),
        fun _ => Finset.disjoint_left.mp h.fresh (by simp [plan,Selection.commit])⟩
    · rintro ⟨hi,hj⟩
      refine ⟨?_,?_,?_,?_,?_⟩ <;> simp [plan,Selection.commit,hi,hj rfl]
  constructor
  · rintro ⟨_,enabled,ok,_⟩
    exact ⟨((possible s p i j).mp ok).1, ((possible s p i j).mp ok).2, (en.mp enabled)⟩
  · rintro ⟨good, label, enabled⟩
    refine ⟨shaped s p i j, en.mpr enabled, (possible s p i j).mpr ⟨good,label⟩, ?_⟩
    intro b σ _
    cases p with
    | mk mode before after trace passed =>
      cases mode <;> constructor <;> intro _ h <;> exact (List.not_mem_nil h).elim

def commit := (offer s.frame p i j).result (extend X W) s

theorem moved (write : p.mode = .move) :
    (commit s p i j).present = (s.present \ {i}) ∪ {j} ∧
    (commit s p i j).label j = (Sum.inr p.after : Term Tm W s.frame) := by
  cases p with
  | mk mode before after trace passed =>
    cases mode
    · contradiction
    · simp [commit, offer, rule, plan, Firing.result, fire, Selection.commit, relabel,
        Firing.opened, RuleInstance.map]
      rfl

theorem other (k : Slot) (different : k ≠ j) :
    (commit s p i j).label k = s.label k := by
  cases p with
  | mk mode before after trace passed =>
    cases mode <;> simp [commit,offer,plan,rule,Firing.opened,RuleInstance.map,
      Firing.result,relabel,different,Firing.row,
      Extensions.identity,Frames.act_id]

theorem inspected (read : p.mode = .inspect) :
    (commit s p i j).present = s.present ∧
    ∀ k, (commit s p i j).label k = s.label k := by
  cases p with
  | mk mode before after trace passed =>
    cases mode
    · simp [commit,offer,plan,Firing.result,relabel,Firing.row,Extensions.identity,
        Frames.act_id,fire,Selection.commit]
    · contradiction

/-- Matching adds a reflexive equation. Even an inspection need not
leave a syntactically identical log of knowledge. -/
theorem models_iff (ok : (offer s.frame p i j).Admits (extend X W) s)
    {b : Obj} (σ : Hom s.frame b) :
    (extend X W).Models σ (commit s p i j).knowledge ↔ (extend X W).Models σ s.knowledge := by
  change (extend X W).Models σ ((offer s.frame p i j).information (extend X W) s) ↔ _
  rw [info, ((admits_iff s p i j).mp ok).2.1]
  constructor
  · exact fun h e m => h e (List.mem_append_left _ m)
  · intro h e m
    rcases List.mem_append.mp m with old | new
    · exact h e old
    · have eq := List.mem_singleton.mp new
      subst e
      rfl

theorem solvable_iff (ok : (offer s.frame p i j).Admits (extend X W) s) :
    (extend X W).Solvable (commit s p i j).knowledge ↔ (extend X W).Solvable s.knowledge :=
  exists_congr fun _ => exists_congr fun σ => models_iff s p i j ok σ

variable {B : Execution X I W F} {permit' : Policy X B}
  (q : Trial B permit') (k l : Slot)

/-- A read preserves the admission of every other transaction in this
language, including another read at the same identity. -/
theorem after_read (ok : (offer s.frame p i j).Admits (extend X W) s)
    (read : p.mode = .inspect) :
    (offer s.frame q k l).Admits (extend X W) (commit s p i j) ↔
      (offer s.frame q k l).Admits (extend X W) s := by
  obtain ⟨same,labels⟩ := inspected s p i j read
  exact (admits_iff (commit s p i j) q k l).trans (by
    rw [admits_iff s q k l, solvable_iff s p i j ok, same, labels]
    rfl)

/-- An installation invalidates a second use of its consumed occurrence.
This holds even when the new payload is equal to the old one. -/
theorem after_move_same (ok : (offer s.frame p i j).Admits (extend X W) s)
    (write : p.mode = .move) :
    ¬ (offer s.frame q i l).Admits (extend X W) (commit s p i j) := by
  obtain ⟨_,_,hi,hj⟩ := (admits_iff s p i j).mp ok
  have diff : i ≠ j := by rintro rfl; exact hj write hi
  intro valid
  have present := ((admits_iff (commit s p i j) q i l).mp valid).2.2.1
  rw [(moved s p i j write).1] at present
  simp [diff] at present

/-- The frame law. Different transactions may share the same inner
interpreter. Their disjoint slots are sufficient for admission stability. -/
theorem after_move_away (ok : (offer s.frame p i j).Admits (extend X W) s)
    (write : p.mode = .move) (ki : k ≠ i) (kj : k ≠ j) (li : l ≠ i) (lj : l ≠ j) :
    (offer s.frame q k l).Admits (extend X W) (commit s p i j) ↔
      (offer s.frame q k l).Admits (extend X W) s := by
  apply (admits_iff (commit s p i j) q k l).trans
  rw [admits_iff s q k l, solvable_iff s p i j ok, (moved s p i j write).1, other s p i j k kj]
  simp [ki,kj,li,lj]
  intros
  rfl

/-- Every admitted offer contains a real internal path, and the live
source of that path is the value at the selected slot. -/
theorem realizes (ok : (offer s.frame p i j).Admits (extend X W) s) :
    s.label i = .inr p.before ∧ Relation.ReflTransGen A.Moves p.before p.after :=
  ⟨((admits_iff s p i j).mp ok).2.1, p.trace.reaches⟩

/-- Two moves on disjoint slots can run in either order. The results
agree on live identities, all labels and every solution of knowledge.
The order of the two log entries remains observable to a log reader. -/
theorem interchange
    (pOK : (offer s.frame p i j).Admits (extend X W) s)
    (qOK : (offer s.frame q k l).Admits (extend X W) s)
    (wp : p.mode = .move) (wq : q.mode = .move)
    (ki : k ≠ i) (kj : k ≠ j) (li : l ≠ i) (lj : l ≠ j) :
    let pq := commit (commit s p i j) q k l
    let qp := commit (commit s q k l) p i j
    (offer s.frame q k l).Admits (extend X W) (commit s p i j) ∧
    (offer s.frame p i j).Admits (extend X W) (commit s q k l) ∧
    pq.present = qp.present ∧
    (∀ o, pq.label o = qp.label o) ∧
    (∀ {b : Obj} (σ : Hom s.frame b),
      (extend X W).Models σ pq.knowledge ↔ (extend X W).Models σ qp.knowledge) := by
  have pq := (after_move_away s p i j q k l pOK wp ki kj li lj).mpr qOK
  have qp := (after_move_away s q k l p i j qOK wq ki.symm li.symm kj.symm lj.symm).mpr pOK
  refine ⟨pq,qp,?_,?_,?_⟩
  · rw [(moved _ q k l wq).1, (moved _ p i j wp).1, (moved _ p i j wp).1, (moved _ q k l wq).1]
    ext o
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
    grind
  · intro o
    by_cases oj : o = j
    · subst o
      exact (other _ q k l j lj.symm).trans
        ((moved s p i j wp).2.trans (moved (commit s q k l) p i j wp).2.symm)
    by_cases ol : o = l
    · subst o
      exact (moved _ q k l wq).2.trans
        (((other (commit s q k l) p i j l lj).trans (moved s q k l wq).2).symm)
    exact ((other _ q k l o ol).trans (other s p i j o oj)).trans
      ((other _ p i j o oj).trans (other s q k l o ol)).symm
  · intro b σ
    exact ((models_iff _ q k l pq σ).trans (models_iff s p i j pOK σ)).trans
      ((models_iff _ p i j qp σ).trans (models_iff s q k l qOK σ)).symm

#print axioms interchange
#print axioms after_move_same
#print axioms after_read

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Worlds.Packages
