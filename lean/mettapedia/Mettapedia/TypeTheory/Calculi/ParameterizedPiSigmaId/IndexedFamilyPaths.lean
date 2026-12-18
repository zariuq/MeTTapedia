module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyDeclaration

/-!
# Executable recognition of recursive paths in a constructor telescope

Compute the positions before substituting the parameters. A function
may bind a family-free input. Both parts of a dependent sum can carry
children. The return value also specifies which projections to follow
when forming induction hypotheses or invoking the eliminator.

This concerns structural positivity and parameter uniformity. Universe
formation, constructor coverage and typing are separate judgments.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Declaration.IndexedFamily

namespace Paths

variable {H : Type} {n : Nat} (name : DeclName)

def absent : {n : Nat} → Tm H n → Bool
  | _, .var _ | _, .head _ => true
  | _, .const k => decide (k ≠ name)
  | _, .pi a b | _, .sigma a b => absent a && absent b
  | _, .id t x y => absent t && absent x && absent y
  | _, .lam b | _, .fst b | _, .snd b | _, .refl b => absent b
  | _, .app f x | _, .pair f x => absent f && absent x

theorem absent_iff (x : Tm H n) : absent name x = true ↔ FreeOf name x := by
  constructor
  · induction x <;> simp only [absent, Bool.and_eq_true, decide_eq_true_eq]
    all_goals
      first
      | rintro ⟨⟨a,b⟩,c⟩; constructor <;> solve_by_elim
      | rintro ⟨a,b⟩; constructor <;> solve_by_elim
      | intro h; constructor; solve_by_elim
  intro h
  induction h <;> simp_all [absent]

def spine (term : Tm H n) (more : List (Tm H n)) : Option (List (Tm H n)) :=
  match term with
  | .app f x => spine f (x::more)
  | .const k => if name = k then some more else none
  | _ => none

theorem spine_apply (x : Tm H n) (args more : List (Tm H n)) :
    spine name (applyArgs x args) more = spine name x (args ++ more) := by
  induction args generalizing x with
  | nil => rfl
  | cons a xs ih => rw [applyArgs_cons,ih,spine,List.cons_append]

theorem spine_sound {x : Tm H n} {more args : List (Tm H n)}
    (ok : spine name x more = some args) :
    applyArgs (.const name) args = applyArgs x more := by
  induction x <;> simp only [spine, reduceCtorEq] at ok
  case const k =>
    split at ok
    · obtain rfl := Option.some.inj ok
      subst k
      rfl
    contradiction
  case app f a ih _ => exact ih ok

def uniform (parameters : Nat) (args : List (Tm H n)) : Bool :=
  (List.range parameters).all fun i =>
    match args[i]? with
    | some (.var j) => decide (i + j.val + 1 = n)
    | _ => false

def HoldsParams (parameters : Nat) (args : List (Tm H n)) : Prop :=
  ∀ i < parameters, ∃ j : Fin n, args[i]? = some (.var j) ∧ i + j.val + 1 = n

theorem uniform_iff (parameters : Nat) (args : List (Tm H n)) :
    uniform parameters args = true ↔ HoldsParams parameters args := by
  simp only [uniform,List.all_eq_true,List.mem_range,HoldsParams]
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  cases args[i]? with
  | none => simp
  | some t => cases t <;> simp

variable (arity parameters : Nat)

def full (term : Tm H n) : Bool :=
  match spine name term [] with
  | none => false
  | some args => decide (args.length = arity) && args.all (absent name) && uniform parameters args

inductive Application {n : Nat} : Tm H n → Prop where
  | call (args : List (Tm H n)) (count : args.length = arity)
      (clean : ∀ a ∈ args, FreeOf name a) (fixed : HoldsParams parameters args) :
      Application (applyArgs (.const name) args)

theorem full_iff (term : Tm H n) :
    full name arity parameters term = true ↔ Application name arity parameters term := by
  constructor
  · intro h
    unfold full at h
    split at h
    · contradiction
    next args read =>
      have expr := spine_sound name read
      rw [applyArgs_nil] at expr
      simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,absent_iff,uniform_iff] at h
      rw [← expr]
      exact .call args h.1.1 h.1.2 h.2
  rintro ⟨args,rfl,clean,fixed⟩
  simp [full,spine_apply,spine,List.all_eq_true,absent_iff,uniform_iff,fixed]
  exact clean

theorem Application.exactArity {x : Tm H n} (w : Application name arity parameters x) :
    FamilyApplication name arity x := by
  cases w with
  | call args count clean => exact .intro args count clean rfl

inductive Shape where
  | data
  | child
  | each (body : Shape)
  | split (first second : Shape)
  deriving DecidableEq, Repr

def Shape.pointwise : Shape → Shape
  | .data => .data
  | q => .each q

def Shape.join : Shape → Shape → Shape
  | .data, .data => .data
  | q, r => .split q r

inductive Plan : {n : Nat} → Tm H n → Shape → Prop where
  | data {n : Nat} {x : Tm H n} : FreeOf name x → Plan x .data
  | child {n : Nat} {x : Tm H n} : Application name arity parameters x → Plan x .child
  | each {n : Nat} {A : Tm H n} {B : Tm H (n+1)} {q : Shape} :
      FreeOf name A → Plan B q → Plan (.pi A B) q.pointwise
  | split {n : Nat} {A : Tm H n} {B : Tm H (n+1)} {q r : Shape} :
      Plan A q → Plan B r → Plan (.sigma A B) (q.join r)

def terminal (x : Tm H n) : Option Shape :=
  if absent name x then some .data
  else if full name arity parameters x then some .child else none

def scan : {n : Nat} → Tm H n → Option Shape
  | _, .pi a b =>
    if absent name a then (scan b).map Shape.pointwise else none
  | _, .sigma a b => do
    let l ← scan a
    let r ← scan b
    return l.join r
  | _, x => terminal name arity parameters x

theorem scan_plain {x : Tm H n} (clean : FreeOf name x) :
    scan name arity parameters x = some .data := by
  induction clean <;> simp_all [scan,terminal,absent,absent_iff,Shape.pointwise,Shape.join]

theorem scan_child {x : Tm H n} (call : Application name arity parameters x) :
    scan name arity parameters x = some .child := by
  have found := (full_iff name arity parameters x).mpr call
  have hit := call.exactArity name arity parameters
  have used : absent name x ≠ true := fun h =>
    hit.not_free ((absent_iff ..).mp h)
  cases x <;> first | solve | simp [scan,terminal,used,found] | simp [full,spine] at found

theorem scan_sound {x : Tm H n} {q : Shape} (ok : scan name arity parameters x = some q) :
    Plan name arity parameters x q := by
  have simple {q : Shape} {m : Nat} {t : Tm H m} (h : terminal name arity parameters t = some q) :
      Plan name arity parameters t q := by
    unfold terminal at h
    split at h
    next free =>
      obtain rfl := Option.some.inj h
      exact .data ((absent_iff ..).mp free)
    split at h
    next call =>
      obtain rfl := Option.some.inj h
      exact .child ((full_iff ..).mp call)
    contradiction
  induction x generalizing q with
  | pi a b _ ih =>
    rw [scan] at ok
    split at ok
    next clean =>
      obtain ⟨r,hr,rfl⟩ := Option.map_eq_some_iff.mp ok
      exact .each ((absent_iff ..).mp clean) (ih hr)
    contradiction
  | sigma a b ih ik =>
    cases hl : scan name arity parameters a <;> cases hr : scan name arity parameters b <;>
      simp [scan,hl,hr] at ok
    subst q
    exact .split (ih hl) (ik hr)
  | _ => exact simple ok

theorem scan_iff (x : Tm H n) (q : Shape) :
    scan name arity parameters x = some q ↔ Plan name arity parameters x q := by
  refine ⟨scan_sound name arity parameters,?_⟩
  intro allowed
  induction allowed with
  | data h => exact scan_plain name arity parameters h
  | child h => exact scan_child name arity parameters h
  | each h _ ih => simp [scan,(absent_iff ..).mpr h,ih]
  | split _ _ ih ik => simp [scan,ih,ik]

theorem positive {x : Tm H n} {q : Shape} (ok : Plan name arity parameters x q) :
    Nonempty (StrictlyPositive name arity x) := by
  induction ok with
  | data h => exact ⟨.free h⟩
  | child h => exact ⟨.recursive (h.exactArity name arity parameters)⟩
  | each free _ ih => obtain ⟨child⟩ := ih; exact ⟨.pi free child⟩
  | split _ _ ih ik =>
    obtain ⟨l⟩ := ih
    obtain ⟨r⟩ := ik
    exact ⟨.sigma l r⟩

inductive Telescope : {n : Nat} → Tm H n → List Shape → Prop where
  | target {n : Nat} {x : Tm H n} : Application name arity parameters x → Telescope x []
  | field {n : Nat} {a : Tm H n} {b : Tm H (n+1)} {q : Shape} {qs : List Shape} :
      Plan name arity parameters a q → Telescope b qs → Telescope (.pi a b) (q::qs)

def fields : {n : Nat} → Tm H n → Option (List Shape)
  | _, .pi a b => do
    let shape ← scan name arity parameters a
    return shape :: (← fields b)
  | _, x => if full name arity parameters x then some [] else none

theorem fields_iff (x : Tm H n) (qs : List Shape) :
    fields name arity parameters x = some qs ↔ Telescope name arity parameters x qs := by
  constructor
  · intro h
    induction x generalizing qs with
    | pi a b _ ih =>
      cases left : scan name arity parameters a <;>
        cases right : fields name arity parameters b <;> simp [fields,left,right] at h
      subst qs
      exact .field (scan_sound name arity parameters left) (ih _ right)
    | _ =>
      simp only [fields] at h
      split at h
      next check =>
        obtain rfl := Option.some.inj h
        exact .target ((full_iff ..).mp check)
      contradiction
  intro allowed
  induction allowed with
  | @target m t a =>
    have h := (full_iff ..).mpr a
    cases t <;> first | solve | simp [fields,h] | simp [full,spine] at h
  | @field _ a b q _ plan _ ih =>
    simp [fields,(scan_iff name arity parameters a q).mpr plan,ih]

theorem constructor_positive {x : Tm H n} {qs : List Shape}
    (h : fields name arity parameters x = some qs) :
    Nonempty (ConstructorType name arity x) := by
  have allowed := (fields_iff ..).mp h
  clear h
  induction allowed with
  | target app => exact ⟨.result (app.exactArity name arity parameters)⟩
  | field plan _ ih =>
    obtain ⟨tail⟩ := ih
    obtain ⟨pos⟩ := positive name arity parameters plan
    exact ⟨.field pos tail⟩

end Paths
end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Declaration.IndexedFamily
