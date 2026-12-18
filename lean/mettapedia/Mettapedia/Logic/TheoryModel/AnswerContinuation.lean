module

public import Mettapedia.Logic.TheoryModel.DisjunctiveAnswers
public import Mathlib.Data.Set.BoolIndicator

/-!
# When taking certain answers commutes with a continuation

Fix a set of possible worlds. Does the caller need a single answer
justified before it continues, or only a justified final result?
For a pure return map this compares image of intersection with
intersection of images. A continuation that consults the world again
has a stricter law. These are semantic statements about entailment;
they do not turn an existential proof into an algorithm.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TheoryModel.AnswerContinuation

open DisjunctiveAnswers CommitmentFrontier Set

variable {W A B : Type*} (sat : W → A → Prop) (K : Set W)

/-- The return value of a pure map must be justified in every world. -/
def returns (f : A → B) : Set B :=
  theoryOf (fun w b => b ∈ f '' profile sat w) K

theorem sound (f : A → B) :
    f '' theoryOf sat K ⊆ returns sat K f := by
  rintro _ ⟨a,ok,rfl⟩ _ seen
  exact ⟨a,ok seen,rfl⟩

theorem map_exact (real : materializable sat K) (f : A → B) :
    f '' theoryOf sat K = returns sat K f := by
  refine Set.Subset.antisymm (sound ..) ?_
  obtain ⟨w,seen,eq⟩ := real
  intro b yes
  rw [← eq]
  exact yes seen

/-- Boolean observations already detect every lost consequence. -/
theorem boolean_iff :
    (∀ f : A → Bool, f '' theoryOf sat K = returns sat K f) ↔
      materializable sat K := by
  constructor
  · intro test
    apply (materializable_iff ..).mpr
    intro S valid
    have positive : true ∈ returns sat K S.boolIndicator := by
      intro w hw
      obtain ⟨a,ma,ok⟩ := valid w hw
      exact ⟨a,ok,(S.mem_iff_boolIndicator _).mp ma⟩
    rw [← test] at positive
    obtain ⟨a,ok,ma⟩ := positive
    exact ⟨a,(S.mem_iff_boolIndicator _).mpr ma,ok⟩
  exact fun h => map_exact sat K h

/-- A world-sensitive acceptance test can make the choice of witness
matter even when no pure return map can do so. -/
theorem sensitive_iff (live : K.Nonempty) (total : ∀ w ∈ K, ∃ a, sat w a) :
    (∀ p : W → A → Prop, (∀ w ∈ K, ∃ a, sat w a ∧ p w a) →
      ∃ a, ∀ w ∈ K, sat w a ∧ p w a) ↔
    ∀ x ∈ K, ∀ y ∈ K, x ≠ y → ∀ a b, sat x a → sat y b → a = b := by
  constructor
  · intro commute x hx y hy diff a b h k
    let p (w : W) (c : A) := (w = x → c = a) ∧ (w = y → c = b)
    have each (w : W) (hw : w ∈ K) : ∃ c, sat w c ∧ p w c := by
      by_cases ex : w = x
      · subst w
        exact ⟨a,h,fun _ => rfl,fun e => (diff e).elim⟩
      by_cases ey : w = y
      · subst w
        exact ⟨b,k,fun e => (ex e).elim,fun _ => rfl⟩
      obtain ⟨c,ok⟩ := total _ hw
      exact ⟨c,ok,fun e => (ex e).elim,fun e => (ey e).elim⟩
    obtain ⟨c,all⟩ := commute p each
    exact ((all x hx).2.1 rfl).symm.trans ((all y hy).2.2 rfl)
  intro rigid p each
  obtain ⟨x,hx⟩ := live
  obtain ⟨a,yes,ha⟩ := each x hx
  refine ⟨a,?_⟩
  intro y hy
  by_cases eq : x = y
  · exact eq ▸ (And.intro yes ha)
  obtain ⟨b,ok,hb⟩ := each y hy
  rw [rigid x hx y hy eq a b yes ok]
  exact ⟨ok,hb⟩

namespace Unary

/- The signature of Witness.p and Disjunction.p: a,b,f,entry,valid.
Each ground term is f iterated n times on one of the two constants.
This checks satisfaction, not parsing or the prover's search algorithm. -/

structure Model where
  D : Type
  a : D
  b : D
  f : D → D
  entry : D → Prop
  valid : D → Prop

abbrev Name := ℕ × Bool

def direct : Name := (3,false)
def derived : Name := (0,true)

def denote (w : Model) (t : Name) : w.D :=
  w.f^[t.1] (if t.2 then w.b else w.a)

def accepts (w : Model) (t : Name) := w.valid (denote w t)

def separate : Set Model :=
  {w | w.valid (w.f (w.f (w.f w.a))) ∧ w.entry w.b ∧
    (∀ x, w.entry x → w.valid x) ∧ w.f (w.f (w.f w.a)) ≠ w.b}

def disjunctive : Set Model :=
  {w | (w.valid (w.f (w.f (w.f w.a))) ∨ w.valid w.b) ∧
    w.f (w.f (w.f w.a)) ≠ w.b}

def free (good : Set Name) : Model where
  D := Name
  a := (0,false)
  b := (0,true)
  f := fun t => (t.1+1,t.2)
  entry := fun t => t = derived
  valid := fun t => t ∈ good

theorem interpret (good : Set Name) (t : Name) :
    denote (free good) t = (show (free good).D from t) := by
  rcases t with ⟨n,k⟩
  induction n with
  | zero => cases k <;> rfl
  | succ n ih =>
    change (free good).f^[n+1] _ = _
    rw [Function.iterate_succ_apply']
    exact congrArg (free good).f ih

theorem answers (good : Set Name) : profile accepts (free good) = good := by
  ext t
  change (free good).valid (denote (free good) t) ↔ _
  rw [interpret]
  rfl

theorem accepted (w : Model) (h : w ∈ separate) :
    accepts w direct ∧ accepts w derived ∧ denote w direct ≠ denote w derived :=
  ⟨h.1,h.2.2.1 w.b h.2.1,h.2.2.2⟩

theorem feasible : free {direct,derived} ∈ separate := by
  refine ⟨Or.inl rfl,rfl,?_,?_⟩
  · intro t h
    exact Or.inr h
  exact (by decide : direct ≠ derived)

theorem exact_witnesses : theoryOf accepts separate = {direct,derived} := by
  refine Set.Subset.antisymm ?_ ?_
  · intro t ht
    rw [← answers {direct,derived}]
    exact ht feasible
  rintro t (rfl|rfl) w hw
  · exact (accepted w hw).1
  exact (accepted w hw).2.1

theorem extremes : free {direct} ∈ disjunctive ∧ free {derived} ∈ disjunctive :=
  ⟨⟨Or.inl rfl,(by decide : direct ≠ derived)⟩,⟨Or.inr rfl,(by decide : direct ≠ derived)⟩⟩

theorem returns_separate (f : Name → B) :
    returns accepts separate f = {f direct, f derived} := by
  have real : materializable accepts separate :=
    ⟨_,feasible,(answers _).trans exact_witnesses.symm⟩
  rw [← map_exact _ _ real,exact_witnesses,image_insert_eq,image_singleton]

theorem cases_iff (S : Set Name) :
    covers accepts disjunctive S ↔ direct ∈ S ∧ derived ∈ S := by
  constructor
  · intro covered
    have force (a : Name) (h : free {a} ∈ disjunctive) : a ∈ S := by
      obtain ⟨t,mt,ok⟩ := covered _ h
      have arg : t ∈ profile accepts (free {a}) := ok
      rw [answers,mem_singleton_iff] at arg
      exact arg ▸ mt
    exact ⟨force _ extremes.1,force _ extremes.2⟩
  rintro ⟨l,r⟩ w ⟨h,_⟩
  exact h.elim (fun yes => ⟨direct,l,yes⟩) (fun yes => ⟨derived,r,yes⟩)

theorem no_ground_answer : theoryOf accepts disjunctive = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨e,g⟩ := (cases_iff {t}).mp ((single t).mpr ht)
  exact (by decide : direct ≠ derived) ((mem_singleton_iff.mp e).trans
    (mem_singleton_iff.mp g).symm)

theorem consequence_iff (f : Name → B) (b : B) :
    b ∈ returns accepts disjunctive f ↔ f direct = b ∧ f derived = b := by
  have test := cases_iff {t | f t = b}
  constructor
  · intro h
    apply test.mp
    intro w hw
    obtain ⟨a,ma,eq⟩ := h hw
    exact ⟨a,eq,ma⟩
  intro both w hw
  obtain ⟨a,eq,ok⟩ := test.mpr both w hw
  exact ⟨a,ok,eq⟩

/-- A second observation of the same model: if a itself is valid,
ask for the direct answer, otherwise ask for the derived one. -/
def request (w : Model) (t : Name) :=
  (w.valid w.a → t = direct) ∧ (¬ w.valid w.a → t = derived)

theorem each_model :
    ∀ w ∈ separate, ∃ t, accepts w t ∧ request w t := by
  intro w h
  by_cases yes : w.valid w.a
  · exact ⟨direct,(accepted w h).1,fun _ => rfl,fun no => (no yes).elim⟩
  exact ⟨derived,(accepted w h).2.1,fun ok => (yes ok).elim,fun _ => rfl⟩

theorem no_fixed_choice :
    ¬ ∃ t, ∀ w ∈ separate, accepts w t ∧ request w t := by
  have full : free univ ∈ separate := ⟨mem_univ _,rfl,fun _ _ => mem_univ _,
    (by decide : direct ≠ derived)⟩
  have absent : ¬ (free {direct,derived}).valid (free {direct,derived}).a := by
    change (0,false) ∉ ({direct,derived} : Set Name)
    simp [direct,derived]
  rintro ⟨t,all⟩
  exact (by decide : direct ≠ derived) (((all _ full).2.1 (mem_univ _)).symm.trans
    ((all _ feasible).2.2 absent))

end Unary

end Mettapedia.Logic.TheoryModel.AnswerContinuation
