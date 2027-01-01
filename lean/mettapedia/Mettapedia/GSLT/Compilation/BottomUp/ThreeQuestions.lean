module

public import Mettapedia.GSLT.Compilation.BottomUp.Polarity
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Option

/-!
# A minimum suite for the twenty-four conditionals

Rotate Sun, Moon and Other through the three positions. Those three
ground questions separate every pair distinguishable by any finite
streams at the three inputs. Two questions cannot suffice, even when
silence is also a possible input.

For a fixed question the residual is the same held expression for
every retaining policy that produces it. Its identity is represented
by a distinguished tag. All other results are drawn from one of the
three input positions, including a silent one.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.Polarity


namespace Rotations

/-- A position and the order of the two remaining positions. -/
abbrev Order := Fin 3 × Bool

def a (i : Fin 3) : Fin 3 := i + 1
def b (i : Fin 3) : Fin 3 := i + 2

theorem apart : ∀ i, i ≠ a i ∧ i ≠ b i ∧ a i ≠ b i := by decide

def wiring (o : Order) : Wiring (Fin 3) :=
  let p : Wiring (Fin 3) := ⟨o.1, a o.1, b o.1, (apart o.1).1, (apart o.1).2.1, (apart o.1).2.2⟩
  if o.2 then p.swap else p

/-- No order of the three distinct roles is missing. -/
theorem covers (w : Wiring (Fin 3)) : ∃ o, wiring o = w := by
  have variants : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      (a i = j ∧ b i = k) ∨ (b i = j ∧ a i = k) := by decide
  rcases variants _ _ _ w.testYes w.testNo w.apart with ⟨hi,lo⟩ | ⟨hi,lo⟩
  · exact ⟨(w.test,false), Wiring.ext rfl hi lo⟩
  · exact ⟨(w.test,true), Wiring.ext rfl hi lo⟩

/-- Physical order, test for Moon instead of Sun, retain a neutral test. -/
abbrev Variant := Order × Bool × Bool

/-- A Boolean table and either its default arm or the retention policy. -/
abbrev Behavior := Order × Option Bool

def classify (v : Variant) : Behavior :=
  ((v.1.1,xor v.1.2 v.2.1), if v.2.2 then none else some v.2.1)

def plan (v : Variant) : Plan (Fin 3) :=
  let p := wiring v.1
  ⟨if v.2.1 then p.swap else p,v.2.1⟩

def policy (h : Behavior) : Plan (Fin 3) := ⟨wiring h.1,h.2.getD false⟩

theorem realizes (h : Behavior) : ∃ v, classify v = h := by
  rcases h with ⟨⟨test,rev⟩,_ | reverse⟩
  · exact ⟨((test,rev),false,true),by cases rev <;> rfl⟩
  · exact ⟨((test,xor rev reverse),reverse,false),by cases rev <;> cases reverse <;> rfl⟩

theorem normalized (v : Variant) :
    (classify v).2.isNone = v.2.2 ∧ Same v.2.2 (plan v) (policy (classify v)) := by
  rcases v with ⟨⟨i,d⟩,f,k⟩
  cases d <;> cases f <;> cases k <;>
    exact ⟨rfl,rfl,by first | exact .inl rfl | exact .inr rfl⟩

/-- An empty input, an ordinary symbol, or one of the two truth values. -/
abbrev Input := Fin 3 → Option (Option Bool)

def question (h : Behavior) (x : Input) : List (Option (Option Bool)) :=
  run h.2.isNone (policy h) Option.join (fun _ _ => none)
    (fun i => (x i).toList.map some)

/-- Which raw input provides the answer, or none for a held expression. -/
def position (h : Behavior) (x : Input) : Option (Fin 3) :=
  let p := policy h
  match x p.wires.test with
  | none => some p.wires.test
  | some (some true) => some p.wires.yes
  | some (some false) => some p.wires.no
  | some none => if h.2.isNone then none else some p.other

def decode (x : Input) : Option (Fin 3) → List (Option (Option Bool))
  | none => [none]
  | some i => (x i).toList.map some

theorem reads (h : Behavior) (x : Input) :
    question h x = decode x (position h x) := by
  cases result : x (policy h).wires.test with
  | none => simp [question,run,result,position,decode]
  | some c =>
    cases c with
    | none =>
      cases keep : h.2.isNone <;> simp [question,run,result,position,decode,keep]
    | some b =>
      cases b <;> simp [question,run,result,position,decode]

/-- At most sixteen observations for two fixed questions. -/
theorem two_fail (x y : Input) :
    ¬ Function.Injective (fun h => (question h x, question h y)) := by
  intro adequate
  have inj : Function.Injective (fun h => (position h x,position h y)) := by
    intro g h eq
    obtain ⟨left,right⟩ := Prod.mk.inj eq
    apply adequate
    simp only [reads,left,right]
  have size := Fintype.card_le_of_injective _ inj
  simp [Behavior,Order,Fintype.card_option] at size

def sun : Option (Option Bool) := some (some true)
def moon : Option (Option Bool) := some (some false)
def other : Option (Option Bool) := some none

def row (x y z : Option (Option Bool)) : Input :=
  fun i => if i = 0 then x else if i = 1 then y else z

def signatureOf (h : Behavior) :=
  (question h (row sun moon other),question h (row moon other sun),question h (row other sun moon))

def behaviors : List Behavior :=
  [0,1,2].flatMap fun i => [false,true].flatMap fun order =>
    [none,some true,some false].map fun sense => ((i,order),sense)

theorem covered (p : Behavior) : p ∈ behaviors := by
  rcases p with ⟨⟨i,d⟩,s⟩
  have pos : i ∈ ([0,1,2] : List (Fin 3)) := (by decide : ∀ i, i ∈ ([0,1,2] : List (Fin 3))) i
  exact List.mem_flatMap.mpr ⟨i,pos,List.mem_flatMap.mpr
    ⟨d,by cases d <;> simp,List.mem_map.mpr
      ⟨s,by cases s with | none => simp | some b => cases b <;> simp,rfl⟩⟩⟩

theorem three_suffice : Function.Injective signatureOf := by
  have check : behaviors.all (fun p => behaviors.all fun q =>
      decide (signatureOf p ≠ signatureOf q) || decide (p = q)) = true := by decide +kernel
  intro p q eq
  have test := List.all_eq_true.mp (List.all_eq_true.mp check p (covered p)) q (covered q)
  simpa [eq] using test

theorem sizes :
    Fintype.card Variant = 24 ∧ Fintype.card Behavior = 18 ∧ Fintype.card Order = 6 := by
  simp [Variant,Behavior,Order,Fintype.card_option]

/-- No additional observation of finite input streams distinguishes
variants agreeing on the three ground questions. -/
theorem sufficient (v w : Variant)
    (same : signatureOf (classify v) = signatureOf (classify w))
    {A : Type} (truth : A → Option Bool) (held : Fin 3 → A → A)
    (values : Fin 3 → List A) :
    run v.2.2 (plan v) truth held values = run w.2.2 (plan w) truth held values := by
  have key := three_suffice same
  obtain ⟨a,first⟩ := normalized v
  obtain ⟨b,second⟩ := normalized w
  rw [first.streams truth held values, second.streams truth held values, ← a, ← b, key]

/-- Read the two authored arm rules in the given physical order.
Exchanging the labels makes false the distinguished input. -/
def authored {A : Type} (v : Variant) (truth : A → Option Bool)
    (held : Fin 3 → A → A) (values : Fin 3 → List A) : List A :=
  let p := wiring v.1
  (values p.test).flatMap fun c =>
    match truth c with
    | some b => if b = (!v.2.1) then values p.yes else values p.no
    | none => if v.2.2 then [held p.test c] else values p.no

theorem normalized_run {A : Type} (v : Variant) (truth : A → Option Bool)
    (held : Fin 3 → A → A) (values : Fin 3 → List A) :
    authored v truth held values = run v.2.2 (plan v) truth held values := by
  rcases v with ⟨o,flip,keep⟩
  cases flip <;>
    simp only [authored,run,plan,Plan.other,Wiring.swap,Bool.false_eq_true,ite_true,ite_false] <;>
    apply congrArg (fun f => (values (wiring o).test).flatMap f) <;>
    funext c <;> cases truth c with
    | none => rfl
    | some x => cases x <;> rfl

theorem sampled (v : Variant) (x : Input) :
    authored v Option.join (fun _ _ => none) (fun i => (x i).toList.map some) =
      question (classify v) x := by
  obtain ⟨tag,h⟩ := normalized v
  rw [normalized_run, h.streams, question, tag]

/-- Every pair which the three probes cannot distinguish gives the
same result on all streams, and each distinguishing probe is itself
an instance of the original language's answer semantics. -/
theorem characterize (v w : Variant) :
    signatureOf (classify v) = signatureOf (classify w) ↔
      ∀ (A : Type) (truth : A → Option Bool) (held : Fin 3 → A → A) (values : Fin 3 → List A),
        authored v truth held values = authored w truth held values := by
  constructor
  · intro same A truth held values
    rw [normalized_run,normalized_run]
    exact sufficient v w same truth held values
  · intro all
    have eq (x : Input) : question (classify v) x = question (classify w) x := by
      rw [← sampled, ← sampled]
      exact all ..
    rw [signatureOf, signatureOf, eq, eq, eq]

theorem missed_pair (x y : Input) :
    ∃ v w : Variant,
      question (classify v) x = question (classify w) x ∧
      question (classify v) y = question (classify w) y ∧
      signatureOf (classify v) ≠ signatureOf (classify w) := by
  by_contra absent
  apply two_fail x y
  intro i j obs
  obtain ⟨v,rfl⟩ := realizes i
  obtain ⟨w,rfl⟩ := realizes j
  obtain ⟨left,right⟩ := Prod.mk.inj obs
  exact three_suffice (by
    by_contra distinct
    exact absent ⟨v,w,left,right,distinct⟩)

end Rotations

end Mettapedia.GSLT.Compilation.BottomUp.Polarity
