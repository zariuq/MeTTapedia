module

public import Mettapedia.GSLT.Control.StructuralValues

/-! # A frame machine for evaluating recursive data constructors

A source derivation evaluates children in the declared order. After the last
child, data constructors return and other constructors attempt a guest rewrite.
The machine stores the outstanding siblings on a stack. Finite observations
record the label of each guest rewrite in execution order.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Control.StructuralValues
variable {V : TermView} {E : Type}

structure Strategy (V : TermView) (E : Type) where
  values : Rules V
  demand : V.Con → List Nat
  contract : V.Term → E → V.Term → Prop

inductive Job (V : TermView) where
  | eval (term : V.Term)
  | fields (head : V.Con) (args : List V.Term) (remaining : List Nat)

/-- The source uses a derivation for each child and the remaining operands. -/
inductive Evaluates (s : Strategy V E) : Job V → List E → V.Term → Prop where
  | enter {c args w v} (body : Evaluates s (.fields c args (s.demand c)) w v) :
      Evaluates s (.eval (V.build c args)) w v
  | data {c args required} (decl : s.values c = some required) :
      Evaluates s (.fields c args []) [] (V.build c args)
  | rewrite {c args e t w v} (active : s.values c = none)
      (fires : s.contract (V.build c args) e t) (body : Evaluates s (.eval t) w v) :
      Evaluates s (.fields c args []) (e :: w) v
  | operand {c args i rest t w u z v} (atSlot : args[i]? = some t)
      (child : Evaluates s (.eval t) w u)
      (siblings : Evaluates s (.fields c (args.set i u) rest) z v) :
      Evaluates s (.fields c args (i :: rest)) (w ++ z) v

structure Frame (V : TermView) where
  head : V.Con
  args : List V.Term
  slot : Nat
  remaining : List Nat

def Frame.resume (f : Frame V) (v : V.Term) : Job V := .fields f.head (f.args.set f.slot v) f.remaining

inductive State (V : TermView) where
  | run (job : Job V) (stack : List (Frame V))
  | ret (value : V.Term) (stack : List (Frame V))

inductive Step (s : Strategy V E) : State V → List E → State V → Prop where
  | enter {c args k} : Step s (.run (.eval (V.build c args)) k) [] (.run (.fields c args (s.demand c)) k)
  | data {c args k fs} (decl : s.values c = some fs) :
      Step s (.run (.fields c args []) k) [] (.ret (V.build c args) k)
  | rewrite {c args k e t} (active : s.values c = none) (fires : s.contract (V.build c args) e t) :
      Step s (.run (.fields c args []) k) [e] (.run (.eval t) k)
  | push {c args k i rest t} (atSlot : args[i]? = some t) :
      Step s (.run (.fields c args (i :: rest)) k) [] (.run (.eval t) (⟨c,args,i,rest⟩ :: k))
  | pop {v f k} : Step s (.ret v (f :: k)) [] (.run (f.resume v) k)

inductive Runs (s : Strategy V E) : State V → List E → State V → Prop where
  | nil {q} : Runs s q [] q
  | cons {q r u w z} (first : Step s q w r) (more : Runs s r z u) : Runs s q (w ++ z) u

variable {s : Strategy V E}

theorem Runs.append {q r u w z} (a : Runs s q w r) (b : Runs s r z u) : Runs s q (w ++ z) u := by
  induction a with
  | nil => exact b
  | cons first _ ih => simpa [List.append_assoc] using Runs.cons first (ih b)

theorem realize {job w v} (deriv : Evaluates s job w v) (k : List (Frame V)) :
    Runs s (.run job k) w (.ret v k) := by
  induction deriv generalizing k with
  | enter _ ih => exact .cons .enter (ih k)
  | data decl => exact .cons (.data decl) .nil
  | rewrite active fires _ ih => exact .cons (.rewrite active fires) (ih k)
  | @operand c args i rest t w u z v atSlot _ _ left right =>
    let f : Frame V := ⟨c,args,i,rest⟩
    have popped : Runs s (.ret u (f :: k)) z (.ret v k) :=
      Runs.cons (Step.pop (f := f)) (right k)
    exact Runs.cons (w := []) (z := w ++ z) (.push atSlot) ((left (f :: k)).append popped)

/-- The outstanding source evaluations required after a returned value. -/
inductive Continues (s : Strategy V E) : List (Frame V) → V.Term → List E → V.Term → Prop where
  | nil {v} : Continues s [] v [] v
  | cons {k f u w v z a} (siblings : Evaluates s (f.resume u) w v)
      (tail : Continues s k v z a) : Continues s (f :: k) u (w ++ z) a

def Completes (s : Strategy V E) : State V → List E → V.Term → Prop
  | .ret v k, w, a => Continues s k v w a
  | .run job k, w, a =>
    ∃ x v z, Evaluates s job x v ∧ Continues s k v z a ∧ w = x ++ z

private theorem before {q r w z a} (step : Step s q w r) (later : Completes s r z a) :
    Completes s q (w ++ z) a := by
  cases step with
  | enter =>
    obtain ⟨x,v,y,body,tail,rfl⟩ := later
    exact ⟨x,v,y,.enter body,tail,rfl⟩
  | data decl => exact ⟨[],_,_,.data decl,later,rfl⟩
  | rewrite active fires =>
    obtain ⟨x,v,y,body,tail,rfl⟩ := later
    exact ⟨_::x,v,y,.rewrite active fires body,tail,rfl⟩
  | push atSlot =>
    obtain ⟨x,v,y,body,tail,rfl⟩ := later
    cases tail with
    | cons siblings rest =>
      exact ⟨_,_,_,.operand atSlot body siblings,rest,by simp [List.append_assoc]⟩
  | pop =>
    obtain ⟨x,v,y,body,tail,rfl⟩ := later
    simpa [Completes] using Continues.cons body tail

private theorem before_run {q r w z a} (path : Runs s q w r) (later : Completes s r z a) :
    Completes s q (w ++ z) a := by
  induction path with
  | nil => exact later
  | cons first _ ih => simpa [List.append_assoc] using before first (ih later)

theorem Continues.realize {k u w v} (h : Continues s k u w v) : Runs s (.ret u k) w (.ret v []) := by
  induction h with
  | nil => exact .nil
  | cons siblings _ ih =>
    exact Runs.cons (w := []) .pop ((StructuralValues.realize siblings _).append ih)

theorem completes_iff {q w v} : Completes s q w v ↔ Runs s q w (.ret v []) := by
  constructor
  · intro done_
    cases q with
    | ret => exact Continues.realize done_
    | run =>
      obtain ⟨x,u,y,body,tail,rfl⟩ := done_
      exact (realize body _).append tail.realize
  · intro path
    simpa using before_run path (show Completes s (.ret v []) [] v from .nil)

/-- Realization and readback for every finite returned value and guest-event word. -/
theorem runs_iff {t v w} : Runs s (.run (.eval t) []) w (.ret v []) ↔ Evaluates s (.eval t) w v := by
  constructor
  · intro path
    obtain ⟨x,u,y,body,tail,same⟩ := before_run path (show Completes s (.ret v []) [] v from .nil)
    cases tail
    simp only [List.append_nil] at same
    exact same.symm ▸ body
  · exact fun body => realize body []

/-- Required fields determine membership. Demand gives their visit order. -/
def Coherent (s : Strategy V E) : Prop :=
  ∀ c fs, s.values c = some fs → ∀ i, i ∈ fs ↔ i ∈ s.demand c

private def Already (s : Strategy V E) : Job V → Prop
  | .eval _ => True
  | .fields c args rest => ∀ fs, s.values c = some fs → ∀ i ∈ fs, i ∉ rest →
      ∃ v, args[i]? = some v ∧ Value s.values v

private theorem yields {job w v} (coherent : Coherent s) (done_ : Evaluates s job w v) :
    Already s job → Value s.values v := by
  induction done_ with
  | enter _ ih =>
    intro _
    exact ih fun fs decl i member missing => (missing ((coherent _ fs decl i).mp member)).elim
  | data decl =>
    intro ready
    exact (value_build ..).mpr ⟨_,decl,fun i h => ready _ decl i h (by simp)⟩
  | rewrite _ _ _ ih => exact fun _ => ih trivial
  | @operand c args i rest t w u z v atSlot _ _ child siblings =>
    intro before
    apply siblings
    intro fs decl j required later
    by_cases same : j = i
    · subst j
      refine ⟨u,?_,child trivial⟩
      have inside := (List.getElem?_eq_some_iff.mp atSlot).choose
      simp [inside]
    · obtain ⟨v',h,val⟩ := before fs decl j required (by simp [same,later])
      exact ⟨v',by simpa [List.getElem?_set,same,Ne.symm same] using h,val⟩

theorem returned_value {t w v} (coherent : Coherent s) (path : Runs s (.run (.eval t) []) w (.ret v [])) :
    Value s.values v := yields coherent (runs_iff.mp path) trivial

private theorem visit_values {c : V.Con} {args : List V.Term} {fs : List Nat}
    (decl : s.values c = some fs) (order : List Nat)
    (ready : ∀ i ∈ order, ∃ t, args[i]? = some t ∧ Evaluates s (.eval t) [] t) :
    Evaluates s (.fields c args order) [] (V.build c args) := by
  induction order with
  | nil => exact .data decl
  | cons i rest ih =>
    obtain ⟨t,slot,child⟩ := ready i List.mem_cons_self
    have unchanged : args.set i t = args := by
      obtain ⟨hi,ht⟩ := List.getElem?_eq_some_iff.mp slot
      simp [← ht]
    exact .operand (w := []) (z := []) slot child
      (unchanged.symm ▸ ih (fun j hj => ready j (List.mem_cons_of_mem _ hj)))

/-- Skipping a required field can cause an early data return. The remaining
fields have successful silent evaluations and the omitted field has no value
derivation. This statement does not assume demand agrees with the value rule. -/
theorem skipped_field {c : V.Con} {fs : List Nat} (decl : s.values c = some fs) (args : List V.Term)
    (ready : ∀ i ∈ s.demand c, ∃ t, args[i]? = some t ∧ Evaluates s (.eval t) [] t)
    {j : Nat} (required : j ∈ fs) {bad : V.Term} (atSlot : args[j]? = some bad) (pending : ¬ Value s.values bad) :
    Runs s (.run (.eval (V.build c args)) []) [] (.ret (V.build c args) []) ∧ ¬ Value s.values (V.build c args) := by
  refine ⟨realize (.enter (visit_values decl _ ready)) [],?_⟩
  intro value
  obtain ⟨other,found,children⟩ := (value_build ..).mp value
  obtain rfl := Option.some.inj (found.symm.trans decl)
  obtain ⟨v,got,h⟩ := children j required
  exact pending (Option.some.inj (got.symm.trans atSlot) ▸ h)

private theorem enter_body {c : V.Con} {args : List V.Term} {w v}
    (evaluated : Evaluates s (.eval (V.build c args)) w v) : Evaluates s (.fields c args (s.demand c)) w v := by
  generalize eq : V.build c args = t at evaluated
  cases evaluated with
  | enter body =>
    have same := congrArg V.view eq
    rw [V.view_build,V.view_build] at same
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj same)
    exact body

/-- Demanding an opaque wildcard first can block a genuine value. Its value
rule only inspects the selected fields. An open variable has no constructor
to enter once the additional demand makes it the focus. -/
theorem forced_wildcard {c : V.Con} {args : List V.Term} {j rest bad}
    (value : Value s.values (V.build c args)) (order : s.demand c = j :: rest)
    (atSlot : args[j]? = some bad) (opaque_ : V.view bad = none) :
    Value s.values (V.build c args) ∧ ∀ w v, ¬ Runs s (.run (.eval (V.build c args)) []) w (.ret v []) := by
  refine ⟨value,?_⟩
  intro w v path
  have operands := enter_body (runs_iff.mp path)
  rw [order] at operands
  cases operands with
  | operand found child _ =>
    obtain rfl := Option.some.inj (found.symm.trans atSlot)
    cases child
    simp [V.view_build] at opaque_

/-- Evaluating a value in isolation returns the original term without guest effects. -/
theorem value_returns {t : V.Term} (coherent : Coherent s) (val : Value s.values t) :
    Evaluates s (.eval t) [] t := by
  induction val with
  | @intro c args fs decl inside _ ih =>
    apply Evaluates.enter
    apply visit_values decl
    intro i member
    have h := (coherent c fs decl i).mpr member
    exact ⟨_,List.getElem?_eq_getElem (inside i h),ih i h⟩

/-- At the public entry, running with an empty guest-event word characterizes
values exactly. A guest reduction, even one whose endpoints coincide, adds a label. -/
theorem silent_return_iff {t : V.Term} (coherent : Coherent s) :
    Runs s (.run (.eval t) []) [] (.ret t []) ↔ Value s.values t :=
  ⟨returned_value coherent,fun h => realize (value_returns coherent h) []⟩

end Mettapedia.GSLT.Control.StructuralValues
