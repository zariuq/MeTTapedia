module

public import Mettapedia.GSLT.Core.StoppingMonitor

/-! # Administrative moves, macro steps and stopping

A language implementation may expose zero or several observations per
source step. Substituting a word for each letter preserves verdicts at
the ends of blocks. A transient success inside a block can be retained by
recording acceptance before abstracting the block.
-/


@[expose] public section

namespace Mettapedia.GSLT.StoppingMonitor.WordTransport

variable {A B C Q : Type*}

def along (m : DFA B Q) (emit : A → List B) : DFA A Q where
  start := m.start
  step q a := m.evalFrom q (emit a)
  accept := m.accept

theorem eval_along (m : DFA B Q) (emit : A → List B) (q : Q) (xs : List A) :
    (along m emit).evalFrom q xs = m.evalFrom q (xs.flatMap emit) := by
  induction xs generalizing q with
  | nil => rfl
  | cons a xs ih =>
    rw [DFA.evalFrom_cons, List.flatMap_cons, DFA.evalFrom_of_append]
    exact ih (m.evalFrom q (emit a))

theorem along_comp (m : DFA C Q) (emit : A → List B) (later : B → List C) :
    along (along m later) emit = along m (fun a => (emit a).flatMap later) := by
  have eq : (fun q a => (along m later).evalFrom q (emit a)) =
      (fun q a => m.evalFrom q ((emit a).flatMap later)) := funext fun q => funext fun a => eval_along m later q _
  exact congrArg (fun step => DFA.mk step m.start m.accept) eq

theorem along_singleton (m : DFA A Q) : along m (fun a => [a]) = m := by cases m; rfl

def Hits (m : DFA A Q) (q : Q) (xs : List A) : Prop :=
  ∃ earlier later, xs = earlier ++ later ∧ m.evalFrom q earlier ∈ m.accept

theorem hits_nil (m : DFA A Q) (q : Q) : Hits m q [] ↔ q ∈ m.accept := by
  constructor
  · rintro ⟨xs,ys,eq,ok⟩
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp eq.symm
    exact ok
  · exact fun ok => ⟨[],[],rfl,ok⟩

theorem hits_cons (m : DFA A Q) (q : Q) (a : A) (xs : List A) :
    Hits m q (a::xs) ↔ q ∈ m.accept ∨ Hits m (m.step q a) xs := by
  constructor
  · rintro ⟨past,rest,eq,accepted⟩
    cases past with
    | nil => exact .inl accepted
    | cons b bs =>
      obtain ⟨rfl,suffix⟩ := List.cons.inj eq
      exact .inr ⟨bs,rest,suffix,accepted⟩
  · rintro (ok | ⟨past,rest,eq,accepted⟩)
    · exact ⟨[],a::xs,rfl,ok⟩
    · exact ⟨a::past,rest,congrArg (a::·) eq,accepted⟩

def Stable (m : DFA A Q) := ∀ q ∈ m.accept, ∀ a, m.step q a ∈ m.accept

private theorem stable_run (m : DFA A Q) (stable : Stable m) (q : Q) (xs : List A) (ok : q ∈ m.accept) :
    m.evalFrom q xs ∈ m.accept := by
  induction xs generalizing q with
  | nil => exact ok
  | cons a xs ih => exact ih _ (stable q ok a)

theorem hits_iff_end (m : DFA A Q) (stable : Stable m) (q : Q) (xs : List A) :
    Hits m q xs ↔ m.evalFrom q xs ∈ m.accept := by
  constructor
  · rintro ⟨past,later,rfl,ok⟩
    rw [DFA.evalFrom_of_append]
    exact stable_run m stable _ _ ok
  · exact fun ok => ⟨xs,[],(List.append_nil xs).symm,ok⟩

theorem stable_hits_transport (m : DFA B Q) (stable : Stable m) (emit : A → List B) (q : Q) (xs : List A) :
    Hits (along m emit) q xs ↔ Hits m q (xs.flatMap emit) := by
  have blockStable : Stable (along m emit) := fun s ok a => stable_run m stable s (emit a) ok
  rw [hits_iff_end _ blockStable, eval_along, hits_iff_end _ stable]
  rfl

/-- The Boolean remembers any prior acceptance, including at initialization. -/
def remember (m : DFA A Q) [DecidablePred (· ∈ m.accept)] : DFA A (Q × Bool) where
  start := (m.start, decide (m.start ∈ m.accept))
  step state a :=
    let next := m.step state.1 a
    (next,state.2 || decide (next ∈ m.accept))
  accept := {s | s.2 = true}

theorem remember_stable (m : DFA A Q) [DecidablePred (· ∈ m.accept)] : Stable (remember m) := by
  intro s ok a
  change s.2 = true at ok
  simp [remember, ok]

theorem remember_correct (m : DFA A Q) [DecidablePred (· ∈ m.accept)] (q : Q) (xs : List A) :
    (remember m).evalFrom (q,decide (q ∈ m.accept)) xs ∈ (remember m).accept ↔ Hits m q xs := by
  induction xs generalizing q with
  | nil => simp [hits_nil,remember]
  | cons a xs ih =>
    rw [hits_cons]
    by_cases already : q ∈ m.accept
    · have stored : (q,decide (q ∈ m.accept)) ∈ (remember m).accept := by simp [remember,already]
      exact iff_of_true (stable_run _ (remember_stable m) _ _ stored) (.inl already)
    · simpa only [DFA.evalFrom_cons, remember, decide_eq_false already, Bool.false_or, false_or,
        or_iff_right already] using ih (m.step q a)

theorem remembers_internal_hit (m : DFA B Q) [DecidablePred (· ∈ m.accept)]
    (emit : A → List B) (xs : List A) :
    xs ∈ (along (remember m) emit).accepts ↔ Hits m m.start (xs.flatMap emit) := by
  change (along (remember m) emit).evalFrom (remember m).start xs ∈ (remember m).accept ↔ _
  rw [eval_along]
  exact remember_correct m _ _

/-- Success occurs at the first of two target steps. Sampling only the
macro-step boundary loses it. -/
example : let m : DFA Bool Bool := ⟨fun _ a => a,false,{true}⟩
    Hits m false [true,false] ∧ ¬Hits (along m (fun _ : Unit => [true,false])) false [()] := by
  dsimp only
  simp [hits_cons,hits_nil,along]

end Mettapedia.GSLT.StoppingMonitor.WordTransport
