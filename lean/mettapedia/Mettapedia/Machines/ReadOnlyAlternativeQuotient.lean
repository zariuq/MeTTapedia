module

public import Mettapedia.Machines.ReadOnlyAlternativeClosure

/-! Recode finite read layers by idempotent keys. The coupling checks the
continuation on every pair of related replies, not only on equal replies.
A recoded witness has an exact preimage at the same search depth. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ReadOnlyAlternatives

variable {Key Value : Type*}

namespace Layer

def recode (keys : Key → Key) (values : Value → Value) : Layer Key Value → Layer Key Value
  | .reject => .reject
  | .give answer => .give (values answer)
  | .either left right => .either (recode keys values left) (recode keys values right)
  | .ask requested rest => .ask (keys requested) (fun answer => recode keys values (rest answer))

inductive Coupled (keys : Key → Key) (values : Value → Value) : Layer Key Value → Layer Key Value → Prop where
  | reject : Coupled keys values .reject .reject
  | give {first second : Value} (same : values first = values second) :
      Coupled keys values (.give first) (.give second)
  | either {a b c d : Layer Key Value} (first : Coupled keys values a c) (second : Coupled keys values b d) :
      Coupled keys values (.either a b) (.either c d)
  | ask {first second : Key} {left right : Value → Layer Key Value} (same : keys first = keys second)
      (continues : ∀ one two, values one = values two → Coupled keys values (left one) (right two)) :
      Coupled keys values (.ask first left) (.ask second right)

namespace Coupled

variable {keys : Key → Key} {values : Value → Value}

theorem choose {A : Type*} {left right : A → Layer Key Value} (items : List A)
    (every : ∀ item ∈ items, Coupled keys values (left item) (right item)) :
    Coupled keys values (Layer.choose left items) (Layer.choose right items) := by
  induction items with
  | nil => exact .reject
  | cons first rest ih =>
    exact .either (every first List.mem_cons_self)
      (ih (fun x mem => every x (List.mem_cons_of_mem _ mem)))

theorem to_recode (fixed : ∀ v, values (values v) = values v) {R S : Key → Value → Prop}
    (read : ∀ q q', keys q = keys q' → ∀ v, R q v → S (keys q') (values v))
    {left right : Layer Key Value} (paired : Coupled keys values left right)
    {out : Value} (produced : left.Yields R out) : (right.recode keys values).Yields S (values out) := by
  induction paired generalizing out with
  | reject => exact produced.elim
  | give same => exact (congrArg values (show out = _ from produced)).trans same
  | either _ _ first second => exact produced.elim (fun h => .inl (first h)) (fun h => .inr (second h))
  | ask same next ih =>
    obtain ⟨reply, fetched, after⟩ := produced
    exact ⟨values reply, read _ _ same _ fetched, ih reply (values reply) (fixed reply).symm after⟩

theorem from_recode (fixed : ∀ v, values (values v) = values v) {R S : Key → Value → Prop}
    (read : ∀ q q', keys q = keys q' → ∀ v, S (keys q') v → ∃ original, R q original ∧ values original = v)
    {left right : Layer Key Value} (paired : Coupled keys values left right)
    {out : Value} (produced : (right.recode keys values).Yields S out) :
    ∃ original, left.Yields R original ∧ values original = out := by
  induction paired generalizing out with
  | reject => exact produced.elim
  | give same =>
    have forward : out = _ := produced
    exact ⟨_, rfl, same.trans forward.symm⟩
  | either _ _ first second =>
    rcases produced with selected | selected
    · obtain ⟨answer, legal, recorded⟩ := first selected
      exact ⟨answer, .inl legal, recorded⟩
    · obtain ⟨answer, legal, recorded⟩ := second selected
      exact ⟨answer, .inr legal, recorded⟩
  | ask same next ih =>
    obtain ⟨reply, fetched, after⟩ := produced
    obtain ⟨original, legal, recordedReply⟩ := read _ _ same reply fetched
    have follows : values original = values reply := by rw [← recordedReply, fixed]
    obtain ⟨answer, reached, recorded⟩ := ih original reply follows after
    exact ⟨answer, ⟨original, legal, reached⟩, recorded⟩

end Coupled

end Layer

def recodedBody (keys : Key → Key) (values : Value → Value) (body : Key → Layer Key Value)
    (key : Key) : Layer Key Value := (body (keys key)).recode keys values

/-- The recoded table has exactly the images of witnessed raw results at
every finite depth. This does not claim that a key is a raw result. -/
theorem evaluate_recode (keys : Key → Key) (values : Value → Value) (body : Key → Layer Key Value)
    (key_fixed : ∀ k, keys (keys k) = keys k) (value_fixed : ∀ v, values (values v) = values v)
    (couples : ∀ q q', keys q = keys q' → Layer.Coupled keys values (body q) (body q')) :
    ∀ depth key value, value ∈ evaluate (recodedBody keys values body) depth key ↔
      ∃ original ∈ evaluate body depth key, values original = value := by
  intro depth
  induction depth with
  | zero => simp [evaluate]
  | succ depth ih =>
    intro key value
    let R : Key → Value → Prop := fun k v => v ∈ evaluate body depth k
    let S : Key → Value → Prop := fun k v => v ∈ evaluate (recodedBody keys values body) depth k
    have paired := couples key (keys key) (key_fixed key).symm
    have addressed (q q' : Key) (same : keys q = keys q') :
        evaluate (recodedBody keys values body) depth (keys q') = evaluate (recodedBody keys values body) depth q := by
      cases depth <;> simp only [evaluate, recodedBody, key_fixed, same]
    have forward q q' (same : keys q = keys q') v (seen : R q v) : S (keys q') (values v) := by
      change values v ∈ evaluate (recodedBody keys values body) depth (keys q')
      rw [addressed q q' same]
      exact (ih q (values v)).mpr ⟨v, seen, rfl⟩
    have backward q q' (same : keys q = keys q') v (seen : S (keys q') v) : ∃ original, R q original ∧ values original = v := by
      change v ∈ evaluate (recodedBody keys values body) depth (keys q') at seen
      rw [addressed q q' same] at seen
      exact (ih q v).mp seen
    simp only [evaluate, Layer.mem_lower, recodedBody]
    constructor
    · exact paired.from_recode value_fixed backward
    · rintro ⟨original, captured, rfl⟩
      exact paired.to_recode value_fixed forward captured

end Mettapedia.Machines.ReadOnlyAlternatives
