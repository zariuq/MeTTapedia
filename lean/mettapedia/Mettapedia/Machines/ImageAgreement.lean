module

public import Mathlib.Data.List.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Defs

/-!
# Comparing suspended terms before readback

A work item is a pair of views. Looking at one view produces a label
and the views of its children. The label includes the binding arities
and every other part of the node that is significant for equality.

A successful trial discharges every item on the stack. A failed trial
is inconclusive. The full comparison can then use ordinary readback.
Neither the bounded trial nor its transitions construct a result term.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ImageAgreement

variable {T V L : Type}

structure Layer (L A : Type) where
  label : L
  children : List A

def Layer.read {A B : Type} (f : A → B) (v : Layer L A) : Layer L B :=
  ⟨v.label,v.children.map f⟩

/-- Each observation inspects a single constructor. A fast positive test
can use shared handles, provided the terms they denote agree. -/
structure Machine (T V L : Type) where
  split : T → Layer L T
  recover : Function.Injective split
  nodes : T → Nat
  size : ∀ t, ((split t).children.map nodes).sum < nodes t
  read : V → T
  expose : V → Layer L V
  reveals : ∀ v, (expose v).read read = split (read v)
  compare : L → L → Bool
  labels : ∀ a b, compare a b = true ↔ a = b
  shared : V → V → Bool
  shortcut : ∀ x y, shared x y = true → read x = read y

namespace Machine
variable (M : Machine T V L) {x y : V} {xs ys : List V} {pending work : List (V × V)}

def expand (x y : V) : Option (List (V × V)) :=
  if M.shared x y then some [] else
  let a := M.expose x
  let b := M.expose y
  if M.compare a.label b.label && a.children.length == b.children.length
  then some (a.children.zip b.children).reverse
  else none

def trial (capacity : Nat) : Nat → List (V × V) → Bool
  | _,[] => true
  | 0,_::_ => false
  | fuel+1,(x,y) :: more =>
    match M.expand x y with
    | none => false
    | some new =>
      if new.length + more.length ≤ capacity then trial capacity fuel (new ++ more)
      else false

def agrees (limit : Nat) (x y : V) := M.trial limit limit [(x,y)]

def Matches (work : List (V × V)) := ∀ p ∈ work, M.read p.1 = M.read p.2
def cost (work : List (V × V)) := (work.map fun p => M.nodes (M.read p.1)).sum

theorem cons : M.Matches ((x,y)::work) ↔ M.read x = M.read y ∧ M.Matches work := by
  simp [Matches]

theorem append : M.Matches (pending ++ work) ↔ M.Matches pending ∧ M.Matches work := by
  simp only [Matches,List.forall_mem_append]

theorem zipped (same : xs.length = ys.length) :
    M.Matches (xs.zip ys) ↔ xs.map M.read = ys.map M.read := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [Matches]
  | cons a xs ih =>
    cases ys with
    | nil => contradiction
    | cons b ys => simp [cons,ih (Nat.succ.inj same)]

theorem weight (same : xs.length = ys.length) :
    M.cost (xs.zip ys) = (xs.map M.read |>.map M.nodes).sum := by
  induction xs generalizing ys with
  | nil => simp [cost]
  | cons a xs ih =>
    cases ys with
    | nil => contradiction
    | cons b ys =>
      simp only [List.zip_cons_cons,List.map_cons,List.sum_cons]
      rw [← ih (Nat.succ.inj same)]
      simp [cost]

theorem observed (x y : V) :
    M.read x = M.read y ↔
      (M.expose x).label = (M.expose y).label ∧
      (M.expose x).children.map M.read = (M.expose y).children.map M.read := by
  rw [← M.recover.eq_iff,← M.reveals,← M.reveals]
  simp [Layer.read]

theorem decreases (x : V) :
    (((M.expose x).children.map M.read).map M.nodes).sum < M.nodes (M.read x) := by
  have h := M.size (M.read x)
  rw [← M.reveals] at h
  exact h

theorem positive (x : V) : 0 < M.nodes (M.read x) :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) (M.decreases x)

theorem cost_cons : M.cost ((x,y)::work) = M.nodes (M.read x) + M.cost work := by
  simp [cost]

theorem cost_append : M.cost (pending ++ work) = M.cost pending + M.cost work := by
  simp [cost]

theorem stack_size (work : List (V × V)) : work.length ≤ M.cost work := by
  induction work with
  | nil => exact Nat.zero_le _
  | cons p more ih =>
    obtain ⟨x,y⟩ := p
    have := M.positive x
    rw [List.length_cons,cost_cons]
    omega

theorem expand_valid (step : M.expand x y = some pending) :
    (M.Matches pending ↔ M.read x = M.read y) ∧ M.cost pending < M.nodes (M.read x) := by
  rw [expand] at step
  split at step
  · rename_i fast
    cases step
    exact ⟨iff_of_true (by simp [Matches]) (M.shortcut _ _ fast),M.positive _⟩
  · dsimp only at step
    split at step
    · rename_i hit
      simp only [Bool.and_eq_true,M.labels,beq_iff_eq] at hit
      cases step
      have same := hit.2
      constructor
      · rw [M.observed, and_iff_right hit.1, ← M.zipped same]
        simp only [Matches,List.mem_reverse]
      · have kept : ∀ xs, M.cost (List.reverse xs) = M.cost xs := by
          intro xs
          simp [cost]
        rw [kept,M.weight same]
        exact M.decreases _
    · contradiction

theorem expand_complete (eq : M.read x = M.read y) : ∃ new, M.expand x y = some new := by
  obtain ⟨same,children⟩ := (M.observed x y).mp eq
  have count := congrArg List.length children
  simp only [List.length_map] at count
  rw [expand]
  split <;> simp [same,count,M.labels]

theorem valid (capacity fuel : Nat) (ok : M.trial capacity fuel work = true) :
    M.Matches work := by
  induction fuel generalizing work with
  | zero =>
    cases work with
    | nil => simp [Matches]
    | cons h => cases h; contradiction
  | succ fuel ih =>
    cases work with
    | nil => simp [Matches]
    | cons h rest =>
      obtain ⟨x,y⟩ := h
      rw [trial] at ok
      cases step : M.expand x y with
      | none => rw [step] at ok; contradiction
      | some new =>
        simp only [step] at ok
        split at ok
        · obtain ⟨left,right⟩ := (M.append).mp (ih ok)
          exact M.cons.mpr ⟨(M.expand_valid step).1.mp left,right⟩
        · contradiction

theorem complete (capacity fuel : Nat) (space : M.cost work ≤ capacity)
    (time : M.cost work ≤ fuel) (valid : M.Matches work) :
    M.trial capacity fuel work = true := by
  induction fuel generalizing work with
  | zero =>
    have length := Nat.le_trans (M.stack_size work) time
    rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero length),trial]
  | succ fuel ih =>
    cases work with
    | nil => rw [trial]
    | cons h rest =>
      obtain ⟨x,y⟩ := h
      obtain ⟨same,right⟩ := M.cons.mp valid
      obtain ⟨new,step⟩ := M.expand_complete same
      obtain ⟨checked,smaller⟩ := M.expand_valid step
      have decreased : M.cost (new ++ rest) < M.cost ((x,y)::rest) := by
        rw [cost_append,cost_cons]
        omega
      have room := Nat.le_trans (Nat.le_of_lt decreased) space
      have fits := M.stack_size (new ++ rest)
      rw [List.length_append] at fits
      rw [trial,step]
      exact (ite_eq_left (Nat.le_trans fits room)).trans
        (ih room (by omega) (M.append.mpr ⟨checked.mpr same,right⟩))

theorem sound {limit : Nat} (ok : M.agrees limit x y = true) : M.read x = M.read y :=
  (M.valid limit limit ok) (x,y) List.mem_cons_self

theorem bounded {limit : Nat} (enough : M.nodes (M.read x) ≤ limit) :
    M.agrees limit x y = true ↔ M.read x = M.read y := by
  refine ⟨M.sound,fun h => ?_⟩
  have fits : M.cost [(x,y)] ≤ limit := by simpa [cost] using enough
  exact M.complete limit limit fits fits (by simp [Matches,h])

/-- An unsuccessful trial carries no negative conclusion. The ordinary
test below retains its result for every budget and every pair of views. -/
def compareWith (test : T → T → Bool) (limit : Nat) (x y : V) :=
  if M.agrees limit x y then true else test (M.read x) (M.read y)

theorem compareWith_eq (test : T → T → Bool) (refl : ∀ t, test t t = true)
    (limit : Nat) (x y : V) :
    M.compareWith test limit x y = test (M.read x) (M.read y) := by
  rw [compareWith]
  split
  · rename_i h
    rw [M.sound h,refl]
  · rfl

theorem zero_limit (x y : V) : M.agrees 0 x y = false := by rw [agrees,trial]

theorem inconclusive (x : V) :
    M.agrees 0 x x = false ∧ M.agrees (M.nodes (M.read x)) x x = true :=
  ⟨M.zero_limit _ _,(M.bounded (Nat.le_refl _)).mpr rfl⟩

end Machine

end Mettapedia.Machines.ImageAgreement
