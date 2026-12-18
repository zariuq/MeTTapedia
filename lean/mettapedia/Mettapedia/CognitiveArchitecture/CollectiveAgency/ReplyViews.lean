module

public import Mettapedia.GSLT.Scope.DependentInterfaces
public import Mettapedia.CognitiveArchitecture.CollectiveAgency.AnonymousReplies

/-!
# Memory for changing views of a finite roster

Every report identifies the current view, publishes a bag of all
replies and shows named entries in the current window. Changing view
never edits replies. A revision carries an expected old reply; its
issuer must independently satisfy the authorization relation. Being
able to *test* the availability of such a revision is a different
observation from supplying a well-typed request.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CognitiveArchitecture.CollectiveAgency.ReplyViews

open Mettapedia.GSLT.Scope.DependentInterfaces AnonymousReplies

variable {V I A : Type*} [Fintype I]

abbrev State (V I A : Type*) := V × (I → A)

inductive Move (V I A : Type*) where
  | visit (next : V)
  | edit (who : I) (old new : A)

variable (visible : V → Finset I) (gate : V → V → Prop) (allows : I → A → A → Prop)

def enabled (s : State V I A) : Move V I A → Prop
  | .visit w => gate s.1 w
  | .edit i old new => allows i old new ∧ s.2 i = old

def step [DecidableEq I] : Move V I A → State V I A → State V I A
  | .visit w, s => (w,s.2)
  | .edit i _ a, s => (s.1,Function.update s.2 i a)

abbrev Message (visible : V → Finset I) (A : Type*) :=
  Σ v, Multiset A × (↥(visible v) → A)

def read (s : State V I A) : Message visible A :=
  ⟨s.1,report Finset.univ s.2,fun i => s.2 i⟩

def reports (s : State V I A) (q : Message visible A) := read visible s = q

theorem agrees_iff {v : V} {x y : I → A} :
    read visible (v,x) = read visible (v,y) ↔ agree (visible v) x y := by
  simp only [read,Sigma.mk.injEq,heq_eq_eq,true_and,Prod.mk.injEq,funext_iff,agree]
  constructor
  · exact fun h => ⟨h.1,fun i mem => h.2 ⟨i,mem⟩⟩
  exact fun h => ⟨h.1,fun i => h.2 i i.property⟩

noncomputable def exposed (v : V) : Finset I := by
  classical
  exact Finset.univ.filter (fun i => ∃ w, Relation.ReflTransGen gate v w ∧ i ∈ visible w)

theorem exposed_iff {i : I} {v : V} :
    i ∈ exposed visible gate v ↔ ∃ w, Relation.ReflTransGen gate v w ∧ i ∈ visible w := by
  classical
  simp [exposed]

theorem present (v : V) : visible v ⊆ exposed visible gate v :=
  fun _ mem => (exposed_iff ..).mpr ⟨v,.refl,mem⟩

theorem shrink {v w : V} (move : gate v w) : exposed visible gate w ⊆ exposed visible gate v := by
  intro i mem
  obtain ⟨z,tail,here⟩ := (exposed_iff ..).mp mem
  exact (exposed_iff ..).mpr ⟨z,tail.head move,here⟩

/-- A semantic sufficient statistic; computing reachability on an
    arbitrary transition system is not assumed decidable. -/
noncomputable def memory := read (A := A) (exposed visible gate)

theorem memory_answers :
    Answers (reports visible) (memory (A := A) visible gate) := by
  rintro ⟨v,x⟩ ⟨w,y⟩ same q
  obtain rfl : v = w := congrArg Sigma.fst same
  have cmp := (agrees_iff _).mp same
  have eq : read visible (v,x) = read visible (v,y) :=
    (agrees_iff _).mpr ⟨cmp.1,fun i mem => cmp.2 i (present _ _ v mem)⟩
  simp only [reports,eq]

variable [DecidableEq I]

theorem edit {x y : I → A} {i : I} (a : A)
    (bag : report Finset.univ x = report Finset.univ y) (same : x i = y i) :
    report Finset.univ (Function.update x i a) = report Finset.univ (Function.update y i a) := by
  have known : agree {i} x y := ⟨bag,by simpa⟩
  have away (z : I → A) :
      report (Finset.univ \ {i}) (Function.update z i a) = report (Finset.univ \ {i}) z := by
    refine Multiset.map_congr rfl ?_
    intro j mem
    have ne := (Finset.mem_sdiff.mp mem).2
    exact Function.update_of_ne (by simpa using ne) _ _
  rw [← split (Finset.subset_univ {i}) (Function.update x i a),
    ← split (Finset.subset_univ {i}) (Function.update y i a),away,away,unseen known]
  simp [report]

theorem memory_updates :
    SupportsTyped (enabled gate allows) step (memory (A := A) visible gate) := by
  rintro ⟨v,x⟩ ⟨w,y⟩ same op l r
  obtain rfl : v = w := congrArg Sigma.fst same
  have cmp := (agrees_iff _).mp same
  cases op with
  | visit u =>
    exact (agrees_iff _).mpr ⟨cmp.1,fun i mem => cmp.2 i (shrink _ _ l mem)⟩
  | edit i old new =>
    refine (agrees_iff _).mpr ⟨edit new cmp.1 (l.2.trans r.2.symm),?_⟩
    intro j mem
    by_cases ne : j = i
    · subst j; simp
    rw [Function.update_of_ne ne,Function.update_of_ne ne]
    exact cmp.2 j mem

variable {M : Type*} {key : State V I A → M}
    (ans : Answers (reports visible) key)
    (actions : SupportsTyped (enabled gate allows) step key)

omit [DecidableEq I] in
include ans in
theorem immediate {s t : State V I A} (eq : key s = key t) :
    read visible s = read visible t :=
  (ans eq (read visible t)).mpr rfl

omit [Fintype I] in
theorem travel (allowed : SupportsTyped (enabled gate allows) step key)
    {v w : V} {x y : I → A} (same : key (v,x) = key (v,y))
    (path : Relation.ReflTransGen gate v w) : key (w,x) = key (w,y) := by
  induction path with
  | refl => exact same
  | tail _ enter ih => exact allowed ih (.visit _) enter enter

include ans actions in
theorem coarsest {s t : State V I A} (eq : key s = key t) :
    memory visible gate s = memory visible gate t := by
  rcases s with ⟨v,x⟩
  rcases t with ⟨w,y⟩
  have now := immediate visible ans eq
  obtain rfl : v = w := congrArg Sigma.fst now
  refine (agrees_iff _).mpr ⟨((agrees_iff _).mp now).1,?_⟩
  intro i known
  obtain ⟨u,path,hit⟩ := (exposed_iff ..).mp known
  have reached := travel gate allows actions eq path
  exact ((agrees_iff _).mp (immediate visible ans reached)).2 i hit

theorem identifiable_iff {v : V} {x : I → A} (i : I) :
    (∀ y : I → A, memory visible gate (v,x) = memory visible gate (v,y) → y i = x i) ↔
      i ∈ exposed visible gate v ∨ ∀ j ∉ exposed visible gate v, x j = x i := by
  simp only [memory,agrees_iff]
  exact determined_iff _ x i

/-- Exactly the old-to-new moves that could be requested by name,
    not a log of requests made. -/
def offers (x : I → A) : Set (I × A × A) :=
  {z | allows z.1 z.2.1 z.2.2 ∧ x z.1 = z.2.1}

noncomputable def named (s : State V I A) :=
  (memory visible gate s, offers allows s.2)

omit [DecidableEq I] in
theorem named_answers : Answers (reports visible) (named visible gate allows) :=
  fun _ _ h => memory_answers visible gate (congrArg Prod.fst h)

theorem named_updates :
    SupportsNamed (enabled gate allows) step (named visible gate allows) := by
  rintro ⟨v,x⟩ ⟨w,y⟩ same op
  have eq : memory visible gate (v,x) = memory visible gate (w,y) := congrArg Prod.fst same
  obtain rfl : v = w := congrArg Sigma.fst eq
  have avail : offers allows x = offers allows y := congrArg Prod.snd same
  have equiv : enabled gate allows (v,x) op ↔ enabled gate allows (v,y) op := by
    cases op with
    | visit => exact Iff.rfl
    | edit i old new => exact Set.ext_iff.mp avail (i,old,new)
  refine ⟨equiv,fun happens => Prod.ext
    (memory_updates visible gate allows eq op happens (equiv.mp happens)) ?_⟩
  cases op with
  | visit => exact avail
  | edit i old new =>
    change offers allows (Function.update x i new) = offers allows (Function.update y i new)
    ext ⟨j,b,c⟩
    by_cases who : j = i
    · simp [offers,who]
    simpa [offers,who] using Set.ext_iff.mp avail (j,b,c)

theorem named_coarsest (answers : Answers (reports visible) key)
    (legal : SupportsNamed (enabled gate allows) step key)
    {s t : State V I A} (eq : key s = key t) :
    named visible gate allows s = named visible gate allows t := by
  refine Prod.ext (coarsest visible gate allows answers
    (SupportsNamed.typed _ _ legal) eq) ?_
  ext ⟨i,a,b⟩
  exact (legal eq (.edit i a b)).1

omit [DecidableEq I] in
theorem named_injective (canChange : ∀ i a, ∃ b, allows i a b) :
    Function.Injective (named visible gate allows) := by
  intro s t eq
  have cmp : memory visible gate s = memory visible gate t := congrArg Prod.fst eq
  have seen : offers allows s.2 = offers allows t.2 := congrArg Prod.snd eq
  refine Prod.ext (congrArg Sigma.fst cmp) ?_
  funext i
  obtain ⟨b,ok⟩ := canChange i (s.2 i)
  exact ((Set.ext_iff.mp seen (i,s.2 i,b)).mp ⟨ok,rfl⟩).2.symm

theorem named_theory {s t : State V I A} :
    named visible gate allows s = named visible gate allows t ↔
      typedTheory (enabled gate allows) step (reports visible) s =
        typedTheory (enabled gate allows) step (reports visible) t :=
  ⟨typedTheory_coarsest _ _ _ (named_answers ..) (named_updates ..),
   named_coarsest _ _ _ (typedTheory_answers ..) (typedTheory_supportsNamed ..)⟩

namespace Controls

/-- Only the first slot can ever be opened. -/
def window (detailed : Bool) : Finset (Fin 3) := if detailed then {0} else ∅

def access (v w : Bool) := v = w ∨ w = true

def revision (_ : Fin 3) (a b : Bool) := b = !a

def replies (i : Fin 3) := decide (i ≠ 1)
def exchanged := replies ∘ Equiv.swap (1 : Fin 3) 2
def changed := replies ∘ Equiv.swap (0 : Fin 3) 1

theorem window_union : exposed window access false = {0} := by
  ext i
  rw [exposed_iff]
  constructor
  · rintro ⟨_|_,_,h⟩
    · simp [window] at h
    exact h
  · exact fun h => ⟨true,Relation.ReflTransGen.single (.inr rfl),h⟩

theorem views :
    read window (false,replies) = read window (false,changed) ∧
    memory window access (false,replies) ≠ memory window access (false,changed) ∧
    memory window access (false,replies) = memory window access (false,exchanged) ∧
    named window access revision (false,replies) ≠ named window access revision (false,exchanged) := by
  simp only [ne_eq,memory,agrees_iff,window_union]
  refine ⟨⟨(permute replies _).symm,by simp [window]⟩,?_,
    ⟨(permute replies _).symm,?_⟩,?_⟩
  · intro h
    exact (by decide : replies 0 ≠ changed 0) (h.2 _ (Finset.mem_singleton_self _))
  · intro i mem
    rw [Finset.mem_singleton.mp mem]
    decide
  intro eq
  have same := named_injective window access revision (fun _ x => ⟨!x,rfl⟩) eq
  exact (by decide : replies 1 ≠ exchanged 1) (congrFun (congrArg Prod.snd same) 1)

theorem by_elimination :
    (1 : Fin 3) ∉ exposed window access false ∧
    ∀ y, memory window access (false,fun _ => false) = memory window access (false,y) →
       y (1 : Fin 3) = false := by
  refine ⟨by rw [window_union]; decide,?_⟩
  exact (identifiable_iff window access (v := false) (x := fun _ => false) 1).mpr
    (.inr (fun _ _ => rfl))

end Controls

end Mettapedia.CognitiveArchitecture.CollectiveAgency.ReplyViews
