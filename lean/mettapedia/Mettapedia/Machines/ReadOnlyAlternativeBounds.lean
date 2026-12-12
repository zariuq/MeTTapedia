module

public import Mettapedia.Machines.ReadOnlyAlternativeConvergence

/-! Local shape bounds layer-by-layer imply a finite closed table. A
request is accounted for even when its read returns no answers. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ReadOnlyAlternatives

open ReadOnlyQuery (run run_bind run_map run_flatTraverse_reads)

variable {Key Value : Type*}

namespace Layer

def Bounded (keyOK : Key → Prop) (answerOK : Value → Prop) : Layer Key Value → Prop
  | .reject => True
  | .give answer => answerOK answer
  | .either first second => first.Bounded keyOK answerOK ∧ second.Bounded keyOK answerOK
  | .ask key rest => keyOK key ∧ ∀ answer, answerOK answer → (rest answer).Bounded keyOK answerOK

theorem bounded_choose {A : Type*} (keyOK : Key → Prop) (answerOK : Value → Prop) (items : List A)
    (next : A → Layer Key Value) (each : ∀ a ∈ items, (next a).Bounded keyOK answerOK) :
    (choose next items).Bounded keyOK answerOK := by
  induction items with
  | nil => exact trivial
  | cons first rest ih =>
    exact ⟨each first List.mem_cons_self, ih (fun item earlier => each item (List.mem_cons_of_mem _ earlier))⟩

theorem yielded_bound {keyOK : Key → Prop} {answerOK : Value → Prop} {R : Key → Value → Prop}
    (reads : ∀ key, keyOK key → ∀ answer, R key answer → answerOK answer)
    (layer : Layer Key Value) (bound : layer.Bounded keyOK answerOK) {answer : Value}
    (witnessed : layer.Yields R answer) : answerOK answer := by
  induction layer with
  | reject => exact witnessed.elim
  | give value => exact (show answer = value from witnessed).symm ▸ bound
  | either first second ihFirst ihSecond =>
    exact witnessed.elim (fun seen => ihFirst bound.1 seen) (fun seen => ihSecond bound.2 seen)
  | ask key rest ih =>
    obtain ⟨reply, found, reached⟩ := witnessed
    exact ih reply (bound.2 reply (reads key bound.1 reply found)) reached

theorem read_bound {keyOK : Key → Prop} {answerOK : Value → Prop} (store : Key → List Value)
    (readable : ∀ key, keyOK key → ∀ reply ∈ store key, answerOK reply)
    (layer : Layer Key Value) (bound : layer.Bounded keyOK answerOK) :
    ∀ read ∈ (run store layer.lower).reads, keyOK read.1 := by
  induction layer with
  | reject | give _ => intro _ missing; cases missing
  | either first second ihFirst ihSecond =>
    intro read encountered
    simp only [lower, run_bind, run_map, List.mem_append] at encountered
    exact encountered.elim (ihFirst bound.1 read) (ihSecond bound.2 read)
  | ask key rest ih =>
    intro read encountered
    simp only [lower, ReadOnlyQuery.run, run_flatTraverse_reads, List.mem_cons, List.mem_flatMap] at encountered
    rcases encountered with rfl | ⟨reply, picked, later⟩
    · exact bound.1
    · exact ih reply (bound.2 reply (readable key bound.1 reply picked)) read later

end Layer

theorem evaluate_bound (body : Key → Layer Key Value) (keyOK : Key → Prop) (answerOK : Value → Prop)
    (branches : ∀ key, keyOK key → (body key).Bounded keyOK answerOK) :
    ∀ depth key, keyOK key → ∀ answer ∈ evaluate body depth key, answerOK answer := by
  intro depth
  induction depth with
  | zero => intro _ _ _ missing; cases missing
  | succ depth ih =>
    intro key registered answer seen
    exact (body key).yielded_bound (fun k placed reply read => ih k placed reply read) (branches key registered)
      ((Layer.mem_lower (evaluate body depth) (body key) answer).mp seen)

theorem closed_eventually_of_bounds [DecidableEq Key] [DecidableEq Value] (body : Key → Layer Key Value)
    (keys : List Key) (values : List Value)
    (branches : ∀ key ∈ keys, (body key).Bounded (· ∈ keys) (· ∈ values)) :
    ∃ bound, ∀ depth, bound ≤ depth → closed body keys depth = true := by
  have seen := evaluate_bound body (· ∈ keys) (· ∈ values) branches
  exact closed_eventually body keys values (fun depth key present =>
    (body key).read_bound _ (fun req placed reply mem =>
      seen depth req placed reply (sample_only_witnessed body keys depth req mem)) (branches key present)) seen

end Mettapedia.Machines.ReadOnlyAlternatives
