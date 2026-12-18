module

public import Mettapedia.Languages.MeTTa.Relay.EquationMethod

/-!
# Finite observations of binary natural recursion

For these equations only, the first three depths determine the whole
function. If a call drops the parameter, its outermost occurrence
absorbs everything inside. If it passes the parameter through, folding
the step is iteration of an affine map on offsets. Neither case needs
a bound on the number of nested calls in the source.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.EquationObservation

open EquationRecursion EquationMethod

/-- Either there are no recursive calls, or the outer call on a
constant discards its argument together with all inner calls. -/
theorem outer {step : Bool} (s : Body step) :
    (∃ a b c : ℕ, ∀ k p, summarize k p s = ⟨a,b*k+c⟩) ∨
    (∃ d : ℕ, ∀ k v, summarize k ⟨0,v⟩ s = ⟨0,v+d⟩) := by
  induction s with
  | argument => exact .inl ⟨1,0,0,by simp [summarize]⟩
  | zero => exact .inl ⟨0,0,0,by simp [summarize]⟩
  | previous => exact .inl ⟨0,1,0,by simp [summarize]⟩
  | call u _ => exact .inr ⟨0, by simp [summarize,compose]⟩
  | succ u ih =>
    rcases ih with ⟨a,b,c,h⟩ | ⟨d,h⟩
    · exact .inl ⟨a,b,c+1,by simp [summarize,h,Nat.add_assoc]⟩
    · exact .inr ⟨d+1,by simp [summarize,h,Nat.add_assoc]⟩

/-- With a translation as predecessor, each call adds exactly one
copy of its offset, unless the body ignores the parameter altogether. -/
theorem shift {step : Bool} (s : Body step) :
    (∃ r t : ℕ, ∀ k v, summarize k ⟨1,v⟩ s = ⟨1,r*v+t⟩) ∨
    (∀ k v, (summarize k ⟨1,v⟩ s).gain = 0) := by
  induction s with
  | argument => exact .inl ⟨0,0,by simp [summarize]⟩
  | zero | previous => exact .inr (by simp [summarize])
  | succ u ih =>
    rcases ih with ⟨r,t,h⟩ | h
    · exact .inl ⟨r,t+1,by simp [summarize,h,Nat.add_assoc]⟩
    · exact .inr (by simp [summarize,h])
  | call u ih =>
    rcases ih with ⟨r,t,h⟩ | h
    · refine .inl ⟨r+1,t,fun k v => ?_⟩
      simp [summarize,h,compose,Nat.add_mul,Nat.add_right_comm]
    · exact .inr (by simp [summarize,compose,h])

variable (z : Body false) (s : Body true)

theorem bound (n : ℕ) : (atDepth z s n).gain ≤ 1 := by
  induction n with
  | zero => exact gain_bound _ z _ (by decide)
  | succ k ih => exact gain_bound k s _ ih

theorem drops (h : (atDepth z s 1).gain = 0) :
    ∃ d : ℕ, ∀ n : ℕ, atDepth z s (n+2) = ⟨0,(atDepth z s (n+1)).offset + d⟩ := by
  rcases outer s with ⟨a,b,c,law⟩ | ⟨d,law⟩
  · rw [atDepth, law] at h
    change a = 0 at h
    refine ⟨b,fun n => ?_⟩
    rw [atDepth, law, atDepth, law]
    simp [Nat.mul_add,h,Nat.add_right_comm]
  · have all : ∀ n, (atDepth z s (n+1)).gain = 0 := by
      intro n
      induction n with
      | zero => exact h
      | succ n ih =>
        rw [atDepth]
        generalize atDepth z s (n+1) = t at *
        obtain ⟨g,b⟩ := t
        change g = 0 at ih
        rw [ih,law]
    refine ⟨d,fun n => ?_⟩
    have e := all n
    rw [atDepth]
    generalize atDepth z s (n+1) = t at *
    obtain ⟨g,b⟩ := t
    change g = 0 at e
    rw [e,law]

theorem translates (h : (atDepth z s 1).gain = 1) :
    ∃ r t : ℕ, ∀ n : ℕ,
      atDepth z s (n+1) = ⟨1,r * (atDepth z s n).offset + t⟩ := by
  have split := Nat.le_one_iff_eq_zero_or_eq_one.mp (bound z s 0)
  rw [atDepth] at h
  rcases split with h0 | h0
  · rcases outer s with ⟨a,b,c,law⟩ | ⟨d,law⟩
    · rw [law] at h
      change a = 1 at h
      rcases shift s with ⟨r,t,eq⟩ | off
      · refine ⟨0,t,fun n => ?_⟩
        rw [atDepth, law, ← law n ⟨1,0⟩,eq]
        simp
      · have bad := off 0 0
        simp [law,h] at bad
    · generalize atDepth z s 0 = base at h h0
      obtain ⟨g,b⟩ := base
      change g = 0 at h0
      simp [h0,law] at h
  · rcases shift s with ⟨r,t,eq⟩ | off
    · have step : ∀ n, (atDepth z s n).gain = 1 →
          atDepth z s (n+1) = ⟨1,r * (atDepth z s n).offset + t⟩ := by
        intro n g
        rw [atDepth]
        generalize atDepth z s n = prior at g ⊢
        obtain ⟨a,b⟩ := prior
        change a = 1 at g
        rw [g,eq]
      refine ⟨r,t,fun n => step n ?_⟩
      induction n with
      | zero => exact h0
      | succ n ih => rw [step n ih]
    · generalize atDepth z s 0 = base at h h0
      obtain ⟨g,b⟩ := base
      change g = 1 at h0
      simp [h0,off] at h

theorem affine_or_fixed {r t R T a b c : ℕ}
    (h₁ : b = r*a+t) (h₂ : b = R*a+T)
    (h₃ : c = r*b+t) (h₄ : c = R*b+T) :
    (r = R ∧ t = T) ∨ a = b := by
  by_cases same : a = b
  · exact .inr same
  have prod : ((r : ℤ) - R) * ((a : ℤ) - b) = 0 := by
    rw [sub_mul,mul_sub,mul_sub,← Int.natCast_mul,← Int.natCast_mul,
        ← Int.natCast_mul,← Int.natCast_mul]
    omega
  rcases mul_eq_zero.mp prod with eq | eq
  · have hr : r = R := by omega
    subst r
    exact .inl ⟨rfl,by omega⟩
  · omega

variable {z s} {u : Body false} {v : Body true}

theorem three (e₀ : atDepth z s 0 = atDepth u v 0)
    (e₁ : atDepth z s 1 = atDepth u v 1)
    (e₂ : atDepth z s 2 = atDepth u v 2) :
    ∀ n : ℕ, atDepth z s n = atDepth u v n := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (bound z s 1) with off | on'
  · obtain ⟨d,h⟩ := drops z s off
    obtain ⟨D,H⟩ := drops u v (e₁ ▸ off)
    have diff : d = D := by
      rw [h 0,H 0,e₁] at e₂
      exact Nat.add_left_cancel (congrArg Action.offset e₂)
    subst D
    intro n
    cases n with
    | zero => exact e₀
    | succ n =>
      induction n with
      | zero => exact e₁
      | succ n ih => rw [h n,H n,ih]
  · obtain ⟨r,t,h⟩ := translates z s on'
    obtain ⟨R,T,H⟩ := translates u v (e₁ ▸ on')
    have step : ∀ n, (atDepth u v (n+1)).offset = R * (atDepth u v n).offset + T :=
      fun n => congrArg Action.offset (H n)
    have fst := congrArg Action.offset (h 0)
    have snd := congrArg Action.offset (h 1)
    simp only [Nat.zero_add, Nat.reduceAdd, e₀,e₁,e₂] at fst snd
    rcases affine_or_fixed fst (step 0) snd (step 1) with ⟨rfl,rfl⟩ | fixed
    · intro n
      induction n with
      | zero => exact e₀
      | succ n ih => rw [h n,H n,ih]
    · have stay : ∀ n, (atDepth u v n).offset = (atDepth u v 0).offset := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih => rw [step n,ih,← step 0,fixed.symm]
      intro n
      induction n with
      | zero => exact e₀
      | succ n ih =>
        rw [h n,H n,ih,stay n,← step 0,← fst]

theorem gain_stable (z : Body false) (s : Body true) (n : ℕ) :
    (atDepth z s (n+1)).gain = (atDepth z s 1).gain := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (bound z s 1) with off | on'
  · obtain ⟨d,h⟩ := drops z s off
    cases n with
    | zero => rfl
    | succ k => rw [h k,off]
  · obtain ⟨r,t,h⟩ := translates z s on'
    rw [h n, on']

/-- Only the offset of the third row is needed. -/
def key (z : Body false) (s : Body true) :=
  (atDepth z s 0, atDepth z s 1, (atDepth z s 2).offset)

theorem action_of_probes {n : ℕ}
    (a : eval z s n 0 = eval u v n 0) (b : eval z s n 1 = eval u v n 1) :
    atDepth z s n = atDepth u v n := by
  rw [← atDepth_correct, ← atDepth_correct] at a b
  generalize atDepth z s n = p at *
  generalize atDepth u v n = q at *
  obtain ⟨m,c⟩ := p
  obtain ⟨M,C⟩ := q
  simp [Action.atInput] at a b
  subst C
  rw [Nat.add_right_cancel b]

theorem of_key (same : key z s = key u v) (n x : ℕ) :
    eval z s n x = eval u v n x := by
  simp only [key,Prod.mk.injEq] at same
  obtain ⟨e₀,e₁,last⟩ := same
  have g : (atDepth z s 2).gain = (atDepth u v 2).gain := by
    rw [gain_stable z s 1,gain_stable u v 1,e₁]
  have e₂ : atDepth z s 2 = atDepth u v 2 := by
    generalize atDepth z s 2 = a at *
    generalize atDepth u v 2 = b at *
    cases a; cases b
    congr
  rw [← atDepth_correct, ← atDepth_correct, three e₀ e₁ e₂ n]

theorem key_iff : key z s = key u v ↔ ∀ n x, eval z s n x = eval u v n x := by
  refine ⟨of_key, fun h => ?_⟩
  have e n := action_of_probes (h n 0) (h n 1)
  rw [key,key,e 0,e 1,e 2]

def observations (f : ℕ → ℕ → ℕ) := (f 0 0, f 0 1, f 1 0, f 1 1, f 2 0)

theorem five_iff :
    observations (eval z s) = observations (eval u v) ↔
      ∀ n x, eval z s n x = eval u v n x := by
  constructor
  · simp only [observations,Prod.mk.injEq]
    rintro ⟨a,b,c,d,e⟩
    apply of_key
    rw [key,key,action_of_probes a b, action_of_probes c d]
    rw [← atDepth_correct,← atDepth_correct] at e
    simpa [Action.atInput] using e
  · intro h
    exact congrArg observations (funext fun n => funext (h n))

def probe (z : Body false) (s : Body true) : Fin 5 → ℕ
  | 0 => eval z s 0 0
  | 1 => eval z s 0 1
  | 2 => eval z s 1 0
  | 3 => eval z s 1 1
  | _ => eval z s 2 0

/-- Deleting any one of these five particular observations loses
completeness. This does not quantify over other designs of a test. -/
theorem irredundant (i : Fin 5) :
    ∃ (z : Body false) (s : Body true) (u : Body false) (v : Body true),
      ∀ j, probe z s j ≠ probe u v j ↔ i = j := by
  match i with
  | 0 => exact ⟨.argument,.zero,.succ .zero,.zero,by decide⟩
  | 1 => exact ⟨.argument,.zero,.zero,.zero,by decide⟩
  | 2 => exact ⟨.succ .argument,.call (.call .argument),.succ .argument,
      .succ (.succ (.succ .previous)),by decide⟩
  | 3 => exact ⟨.zero,.argument,.zero,.zero,by decide⟩
  | 4 => exact ⟨.zero,.previous,.zero,.zero,by decide⟩

/-- Two syntactically different steps can give the same method for a
specific base. Removing the parameter from that base breaks reuse. -/
theorem move_succ :
    (∀ n x, eval .argument (.succ (.call .argument)) n x =
             eval .argument (.call (.succ .argument)) n x) ∧
    eval .zero (.succ (.call .argument)) 1 0 ≠
             eval .zero (.call (.succ .argument)) 1 0 :=
  ⟨of_key (by decide), by decide⟩

end Mettapedia.Languages.MeTTa.Relay.EquationObservation
