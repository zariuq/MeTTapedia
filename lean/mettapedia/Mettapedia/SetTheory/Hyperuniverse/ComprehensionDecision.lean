module

public import Mettapedia.SetTheory.Hyperuniverse.PlanOperations

/-!
# Deciding closed expressions with nested unary comprehensions

Compile a term and its predicates together. Each result records the
least number of layers requested by the compiler, and can be evaluated
at that height or any larger one. There is no search for a sufficient
observation depth. The bound is syntactic, not a rank of the set.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.SetTheory.Hyperuniverse.PositivePlans

open PositiveTests

structure Description where
  height : ℕ
  plan : (n : ℕ) → height ≤ n → Plan (Layer n)

namespace Description

def Represents (a : Description) (X : N) : Prop :=
  ∀ n h, denote (read n) (a.plan n h) = X

def empty : Description := ⟨0,fun _ _ => ⟨[],[]⟩⟩

def all : Description := ⟨0,fun _ _ => top⟩

def self : Description := ⟨0,fun _ _ => ⟨[],[⟨true,[]⟩]⟩⟩

def pair (a b : Description) : Description where
  height := max a.height b.height + 1
  plan
    | 0, h => by omega
    | n+1, h => ⟨[a.plan n (by omega), b.plan n (by omega)],[]⟩

def contains (a : Description) : Description where
  height := a.height + 1
  plan
    | 0, h => by omega
    | n+1, h => ⟨[],[⟨false,[a.plan n (by omega)]⟩]⟩

def union (a : Description) : Description :=
  ⟨a.height,fun n h => flatten (basis n) (a.plan n h)⟩

def both (a b : Description) : Description :=
  ⟨max a.height b.height,fun n h =>
    meet (basis n).toTable (a.plan n (by omega)) (b.plan n (by omega))⟩

def either (a b : Description) : Description :=
  ⟨max a.height b.height,fun n h => join (a.plan n (by omega)) (b.plan n (by omega))⟩

variable {a b : Description} {X Y : N}

theorem mem_pair (ha : Represents a X) (hb : Represents b Y)
    (n) (h : (a.pair b).height ≤ n) (x : N) :
    member x (denote (read n) ((a.pair b).plan n h)) ↔ x = X ∨ x = Y := by
  change max a.height b.height + 1 ≤ n at h
  cases n with
  | zero => omega
  | succ n =>
    change member x (denote (denote (read n)) ⟨[a.plan n (by omega),b.plan n (by omega)],[]⟩) ↔ _
    rw [mem_denote]
    simp [Accepts,ha n (by omega),hb n (by omega)]
    grind

theorem mem_contains (ha : Represents a X)
    (n) (h : a.contains.height ≤ n) (x : N) :
    member x (denote (read n) (a.contains.plan n h)) ↔ member X x := by
  change a.height + 1 ≤ n at h
  cases n with
  | zero => omega
  | succ n =>
    change member x (denote (denote (read n)) ⟨[],[⟨false,[a.plan n (by omega)]⟩]⟩) ↔ _
    rw [mem_denote]
    simp [Accepts,Meets,ha n (by omega)]

def compareAt (op : {P : Type} → Basis P → Plan P → Plan P → Bool)
    (a b : Description) : Bool :=
  let n := max a.height b.height
  op (basis n) (a.plan n (le_max_left ..)) (b.plan n (le_max_right ..))

def same := compareAt (fun k => equal k.toTable)
def subset := compareAt (fun k => included k.toTable)
def mem := compareAt belongs

theorem same_iff (ha : Represents a X) (hb : Represents b Y) :
    same a b = true ↔ X = Y := by
  dsimp only [same,compareAt]
  rw [equal_iff (correct _).toExact,ha _ _, hb _ _]

theorem subset_iff (ha : Represents a X) (hb : Represents b Y) :
    subset a b = true ↔ ∀ z, member z X → member z Y := by
  dsimp only [subset,compareAt]
  rw [included_iff (correct _).toExact,ha _ _, hb _ _]

theorem mem_iff (ha : Represents a X) (hb : Represents b Y) :
    mem a b = true ↔ member X Y := by
  dsimp only [mem,compareAt]
  rw [belongs_iff (correct _),ha _ _, hb _ _]

end Description

mutual
def compile : Expression → Description
  | .empty => .empty
  | .pair x y => .pair (compile x) (compile y)
  | .union x => .union (compile x)
  | .collect q => select q
termination_by structural x => x

def select : Query Expression → Description
  | .all => .all
  | .self => .self
  | .equal x => .pair (compile x) (compile x)
  | .contains x => .contains (compile x)
  | .inside x => compile x
  | .both p q => .both (select p) (select q)
  | .either p q => .either (select p) (select q)
termination_by structural q => q
end

open Description in
theorem compile_correct (e : Expression) : (compile e).Represents (value e) := by
  induction e using Expression.rec (motive_2 := fun q =>
    ∀ n h x, member x (denote (read n) ((select q).plan n h)) ↔
      realize (formula value q) (fun _ => x)) with
  | empty =>
    intro n h
    apply member_ext
    intro x
    rw [mem_denote,value]
    simp [compile,Description.empty,Accepts,member_empty]
  | pair a b ha hb =>
    rw [compile]
    exact fun n h => member_ext _ _ fun x => (mem_pair ha hb n h x).trans (pair_iff ..).symm
  | union a ha =>
    rw [compile]
    intro n h
    apply member_ext
    intro x
    simp only [Description.union,mem_flatten (correct n),ha n h,union_iff]
  | collect q hq =>
    rw [compile]
    exact fun n h => member_ext _ _ fun x => (hq n h x).trans (collect_iff ..).symm
  | all n h x =>
    exact iff_of_true (mem_top _ _) rfl
  | self n h x =>
    simp [mem_denote,select,Description.self,Accepts,Meets,formula,realize]
  | equal a ha n h x =>
    simp only [select] at h ⊢
    rw [mem_pair ha ha]
    simp [formula,realize]
  | contains a ha n h x =>
    exact mem_contains ha n h x
  | inside a ha n h x =>
    simp only [select] at h ⊢
    rw [ha n h]
    rfl
  | both a b ha hb n h x =>
    simp only [select,Description.both,mem_meet (correct n).toExact,ha,hb,formula,realize]
  | either a b ha hb n h x =>
    simp only [select,Description.either,mem_join,ha,hb,formula,realize]

def same (a b : Expression) : Bool := (compile a).same (compile b)
def subset (a b : Expression) : Bool := (compile a).subset (compile b)
def mem (a b : Expression) : Bool := (compile a).mem (compile b)

theorem same_iff (a b : Expression) :
    same a b = true ↔ value a = value b :=
  Description.same_iff (compile_correct a) (compile_correct b)

theorem subset_iff (a b : Expression) :
    subset a b = true ↔ ∀ z, member z (value a) → member z (value b) :=
  Description.subset_iff (compile_correct a) (compile_correct b)

theorem mem_iff (a b : Expression) :
    mem a b = true ↔ member (value a) (value b) :=
  Description.mem_iff (compile_correct a) (compile_correct b)

/-- The singleton invisible to finite membership probes is decidable;
both the inclusion test and its converse matter. -/
theorem singleton_universe :
    let u := Expression.collect .all
    let s := Expression.collect (.equal u)
    mem u s = true ∧ same s .empty = false ∧ same s (.pair u u) = true ∧
      subset s u = true ∧ subset u s = false ∧ same (.union s) u = true := by
  decide

/-- Demanding self-membership and requiring the universe are different
conditions. Their intersection is again a closed description. -/
theorem intersect_diagonal :
    let d := Expression.collect .self
    let u := Expression.collect .all
    let t := Expression.collect (.both (.inside d) (.contains u))
    mem d d = true ∧ mem .empty d = false ∧ mem u t = true ∧
      subset t d = true ∧ subset d t = false ∧ same (.union t) u = true := by
  decide

/-- Individual self-membership tests cannot be multiplied: one of the
two cross-memberships is missing. Both parameters have closed syntax. -/
theorem missing_cross_edge :
    let d := Expression.collect .self
    let a := Expression.collect (.either (.equal .empty) (.contains .empty))
    let c := Expression.collect (.both (.contains d) (.contains a))
    mem d d = true ∧ mem a a = true ∧ mem a d = true ∧ mem d a = false ∧
      mem c c = false := by
  decide

end Mettapedia.SetTheory.Hyperuniverse.PositivePlans
