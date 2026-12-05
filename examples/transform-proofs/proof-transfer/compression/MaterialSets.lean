import Mathlib.SetTheory.ZFC.Basic

namespace Material
abbrev U := ZFSet.{0}
abbrev mem (x y : U) := x ∈ y
def zero : U := ∅
def succ (x : U) : U := insert x x
def power (x : U) := x.powerset
def bigUnion (x : U) := x.sUnion
def single (x : U) : U := {x}
def union (x y : U) := x ∪ y
def omega : U := ZFSet.omega
def separate (x : U) (P : U → Prop) := ZFSet.sep P x
attribute [local instance] Classical.allZFSetDefinable
noncomputable def replace (x : U) (f : U → U) := ZFSet.image f x
noncomputable def epsilon (p : U → Prop) : U := Classical.epsilon p

abbrev NatP (n : U) := ∀ p : U → Prop, p zero → (∀ x, p x → p (succ x)) → p n
theorem natZero : NatP zero := fun _ hz _ => hz
theorem natSucc (x : U) (hx : NatP x) : NatP (succ x) :=
  fun p hz hs => hs x (hx p hz hs)
theorem natTwo : NatP (succ (succ zero)) := natSucc _ (natSucc _ natZero)
theorem natInd (p : U → Prop) (hz : p zero) (hs : ∀ x, NatP x → p x → p (succ x))
    (x : U) (hx : NatP x) : p x :=
  (hx (fun y => NatP y ∧ p y) ⟨natZero,hz⟩
      (fun y h => ⟨natSucc y h.1, hs y h.1 h.2⟩)).2
theorem noEmpty (h : ∀ p : Prop, (∀ x : U, mem x zero → p) → p) (p : Prop) : p :=
  h p fun x hx => (ZFSet.notMem_empty x hx).elim
theorem powerLaw (x y : U) (p : Prop)
    (k : (mem y (power x) → ∀ z, mem z y → mem z x) →
         ((∀ z, mem z y → mem z x) → mem y (power x)) → p) : p :=
  k (fun h _ hz => (ZFSet.mem_powerset.mp h) hz) (fun h => ZFSet.mem_powerset.mpr (fun {_} hz => h _ hz))
theorem ext (x y : U) (h : ∀ z, mem z x → mem z y) (g : ∀ z, mem z y → mem z x)
    (p : U → U → Prop) (hp : p x y) : p y x := by
  have he : x = y := ZFSet.ext fun z => ⟨h z,g z⟩
  cases he
  exact hp
theorem induction (p : U → Prop) (h : ∀ x, (∀ y, mem y x → p y) → p x) (x : U) : p x :=
  ZFSet.inductionOn x h
theorem memSingle (x : U) : mem x (single x) := ZFSet.mem_singleton.mpr rfl
theorem memUnionLeft (x y z : U) (h : mem z x) : mem z (union x y) := ZFSet.mem_union.mpr (.inl h)
theorem memUnionRight (x y z : U) (h : mem z y) : mem z (union x y) := ZFSet.mem_union.mpr (.inr h)
theorem unionCases (x y z : U) (h : mem z (union x y)) (p : Prop)
    (l : mem z x → p) (r : mem z y → p) : p := (ZFSet.mem_union.mp h).elim l r
theorem epsilonLaw (p : U → Prop) (x : U) (hx : p x) : p (epsilon p) := Classical.epsilon_spec ⟨x,hx⟩
theorem memImage (x : U) (f : U → U) (a : U) (h : mem a x) : mem (f a) (replace x f) := ZFSet.image.mk f x h
theorem sepSubset (x : U) (p : U → Prop) (a : U) (h : mem a (separate x p)) : mem a x := ZFSet.sep_subset h
theorem selfSucc (x : U) : mem x (succ x) := ZFSet.mem_insert _ _
theorem natOmega (x : U) (hx : NatP x) : mem x omega :=
  hx (fun y => mem y omega) ZFSet.omega_zero (fun _ => ZFSet.omega_succ)
theorem zeroSucc (x : U) (hx : NatP x) : mem zero (succ x) :=
  hx (fun y => mem zero (succ y)) (selfSucc zero) (fun y h => ZFSet.mem_insert_of_mem (succ y) h)
end Material
