module

public import Mettapedia.Cybernetics.ObservedVariety
public import Mettapedia.GSLT.Causality.HistoryPolicy

/-!
# Which coalitions have enough information for a decision?

A contract may allow several responses. A coalition pools the views
of its members, not the hidden state. Its exact test uses every set
of worlds with no common response; pairs suffice for single-valued
targets but fail in general. Loss tolerance counts the members who
can break each such conflict. Actions themselves are not granted here.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CognitiveArchitecture.CollectiveAgency.TeamInformation

open Mettapedia.Cybernetics
open Mettapedia.GSLT.Causality.HistoryPolicy

variable {W A K I : Type*} {V : I → Type*}

def possible (read : Observer W K) (good : W → A → Prop) :=
  ∃ policy : read.Variety → A, ∀ w, good w (policy (read.toVariety w))

variable (views : ∀ i, Observer W (V i))

def pool (S : Set I) : Observer W (∀ i : S, V i.val) :=
  ⟨fun w i => (views i.val).observe w⟩

theorem pooled_eq (S : Set I) (x y : W) :
    (pool views S).observe x = (pool views S).observe y ↔
      ∀ i ∈ S, (views i).observe x = (views i).observe y :=
  ⟨fun h i m => congrFun h ⟨i,m⟩,fun h => funext fun i => h i.val i.property⟩

def distinguishes (T : Set W) (i : I) :=
  ∃ x ∈ T, ∃ y ∈ T, (views i).Distinguishes x y

def conflict (good : W → A → Prop) (T : Set W) :=
  T.Nonempty ∧ ¬∃ a, ∀ x ∈ T, good x a

variable (good : W → A → Prop) {S T : Set I}

theorem pooling_iff :
    possible (pool views S) good ↔
      ∀ C, conflict good C → ∃ i ∈ S, distinguishes views C i := by
  refine (decision_exists_iff (pool views S).observe good).trans ?_
  constructor
  · intro solve C bad
    obtain ⟨x,hx⟩ := bad.1
    obtain ⟨a,ok⟩ := solve _ ⟨x,rfl⟩
    by_contra! no
    apply bad.2
    refine ⟨a,fun y hy => ok y ((pooled_eq ..).mpr ?_)⟩
    exact fun i hi => by_contra fun neq => no i hi ⟨y,hy,x,hx,neq⟩
  rintro cover _ ⟨x,rfl⟩
  let C := {y | (pool views S).observe y = (pool views S).observe x}
  by_contra bad
  obtain ⟨i,hi,y,hy,z,hz,ne⟩ := cover C ⟨⟨x,rfl⟩,bad⟩
  exact ne (((pooled_eq ..).mp hy i hi).trans ((pooled_eq ..).mp hz i hi).symm)

theorem enlarge (can : possible (pool views S) good) (sub : S ⊆ T) :
    possible (pool views T) good := by
  rw [pooling_iff] at can ⊢
  intro C hC
  obtain ⟨i,h,hit⟩ := can C hC
  exact ⟨i,sub h,hit⟩

theorem single_answer (target : W → A) :
    possible (pool views S) (fun w a => a = target w) ↔
      ∀ x y, target x ≠ target y → ∃ i ∈ S, (views i).Distinguishes x y := by
  constructor
  · rintro ⟨policy,ok⟩ x y diff
    by_contra! none
    apply diff
    have e : (pool views S).toVariety x = (pool views S).toVariety y :=
      Subtype.ext ((pooled_eq ..).mpr fun i hi => by_contra (none i hi))
    exact (ok x).symm.trans ((congrArg policy e).trans (ok y))
  intro separate
  apply (decision_exists_iff (pool views S).observe (fun w a => a = target w)).mpr
  rintro _ ⟨x,rfl⟩
  refine ⟨target x,fun y same => ?_⟩
  by_contra diff
  obtain ⟨i,hi,ne⟩ := separate x y diff
  exact ne ((pooled_eq ..).mp same.symm i hi)

/-- Each member of a minimal coalition has a private conflict:
one which no other member can resolve by adding their signal. -/
theorem minimal_iff :
    Minimal (fun U : Set I => possible (pool views U) good) S ↔
      possible (pool views S) good ∧
        ∀ i ∈ S, ∃ C, conflict good C ∧
          ∀ j ∈ S, distinguishes views C j ↔ j = i := by
  constructor
  · intro min
    refine ⟨min.1,fun i hi => ?_⟩
    have lost : ¬ possible (pool views (S \ {i})) good :=
      fun h => (min.2 h Set.sdiff_subset hi).2 rfl
    rw [pooling_iff] at lost
    push Not at lost
    obtain ⟨C,bad,alone⟩ := lost
    obtain ⟨j,hj,sees⟩ := (pooling_iff ..).mp min.1 C bad
    have eq : j = i := by_contra fun ne => alone j ⟨hj,ne⟩ sees
    subst j
    exact ⟨C,bad,fun l hl => ⟨fun h => by_contra fun ne => alone l ⟨hl,ne⟩ h,
      fun h => h.symm ▸ sees⟩⟩
  rintro ⟨ok,alone⟩
  refine ⟨ok,fun U can sub i hi => ?_⟩
  obtain ⟨C,bad,privateAt⟩ := alone i hi
  obtain ⟨j,hj,looks⟩ := (pooling_iff ..).mp can C bad
  exact (privateAt j (sub hj)).mp looks ▸ hj

/-- It is enough to check conflicts with at most as many worlds as
there are actions: choose a counterexample to each action. An empty
action type is deliberately excluded. -/
theorem finite_test [Fintype A] [Nonempty A] :
    possible (pool views S) good ↔
      ∀ C : Finset W, C.card ≤ Fintype.card A → conflict good C →
        ∃ i ∈ S, distinguishes views C i := by
  rw [pooling_iff]
  refine ⟨fun all U _ => all U,?_⟩
  classical
  intro small T bad
  have witnesses : ∀ a, ∃ w ∈ T, ¬good w a := by
    intro a
    by_contra! h
    exact bad.2 ⟨a,h⟩
  choose x inT fails using witnesses
  let C := Finset.univ.image x
  have sub : (C : Set W) ⊆ T := by
    intro w hw
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hw
    exact inT a
  have inside (a) : x a ∈ (C : Set W) := Finset.mem_image_of_mem x (Finset.mem_univ _)
  have conflictC : conflict good C := by
    obtain ⟨a⟩ := ‹Nonempty A›
    exact ⟨⟨_,inside a⟩,fun ⟨b,hb⟩ => fails b (hb _ (inside b))⟩
  obtain ⟨i,hi,y,hy,z,hz,ne⟩ := small C (Finset.card_image_le.trans (Finset.card_univ.le)) conflictC
  exact ⟨i,hi,y,sub hy,z,sub hz,ne⟩

open scoped Classical

/-- After an announced loss one can choose a fresh policy. This is
not a guarantee against undetected corruptions. -/
def resilient (members : Finset I) (loss : ℕ) :=
  ∀ D : Finset I, D.card ≤ loss → possible (pool views (↑members \ ↑D)) good

theorem resilient_iff (members : Finset I) (loss : ℕ) :
    resilient views good members loss ↔
      ∀ C, conflict good C → loss < (members.filter (distinguishes views C)).card := by
  constructor
  · intro survive C bad
    by_contra! tooFew
    obtain ⟨i,hi,yes⟩ := (pooling_iff ..).mp (survive _ tooFew) C bad
    exact hi.2 (Finset.mem_filter.mpr ⟨hi.1,yes⟩)
  intro robust D cap
  rw [pooling_iff]
  intro C bad
  obtain ⟨i,mem,out⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt cap (robust C bad))
  exact ⟨i,⟨(Finset.mem_filter.mp mem).1,out⟩,(Finset.mem_filter.mp mem).2⟩

namespace Avoid

/-- Each world vetoes exactly its own option. The only conflict is
the full set. Hence the finite bound can be sharp at every arity. -/
theorem conflict_iff [Nonempty W] (C : Set W) :
    conflict (fun x a : W => a ≠ x) C ↔ C = Set.univ := by
  constructor
  · intro h
    apply Set.eq_univ_of_forall
    intro w
    by_contra out
    exact h.2 ⟨w,fun _ m e => out (e.symm ▸ m)⟩
  rintro rfl
  exact ⟨Set.univ_nonempty,fun ⟨a,h⟩ => h a (Set.mem_univ _) rfl⟩

theorem solve_iff [Nonempty W] :
    possible (pool views S) (fun x a : W => a ≠ x) ↔
      ∃ i ∈ S, distinguishes views Set.univ i := by
  rw [pooling_iff]
  exact ⟨fun h => h _ ((conflict_iff _).mpr rfl), fun h _ bad => (conflict_iff _).mp bad ▸ h⟩

theorem pairwise : ∀ i j : Fin 3, ∃ a : Fin 3, a ≠ i ∧ a ≠ j := by decide

def first : Observer (Fin 3) Bool := ⟨fun a => decide (a = 0)⟩

theorem one_bit :
    possible first (fun x a => a ≠ x) := by
  refine ⟨fun b => if b.val then 1 else 0,?_⟩
  intro w
  change (if decide (w = 0) then (1 : Fin 3) else 0) ≠ w
  split
  · rename_i h
    rw [of_decide_eq_true h]
    decide
  rename_i h
  exact fun eq => h (decide_eq_true eq.symm)

end Avoid

end Mettapedia.CognitiveArchitecture.CollectiveAgency.TeamInformation
