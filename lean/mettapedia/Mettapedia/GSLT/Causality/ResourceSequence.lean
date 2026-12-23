module

public import Mettapedia.GSLT.Causality.ResourceExploration

/-!
# The boundary of a resource sequence

A sequence has a least enabling bag and an output there. Every
other run carries the same extra bag unchanged. This is the
finite-support resource form of the bicyclic monoid description
of Petri nets (T. D. Kimura, *Algebraic Characterization of Petri
Nets*, WUCS-79-8, 1979). Read-only requirements contribute to
both endpoints. These endpoints do not determine causality, the
individual occurrences or permission to schedule concurrently.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Causality.ResourceInteraction

universe u v
variable {R : Type u}

structure Boundary (R : Type u) where
  need : Multiset R
  leave : Multiset R
  deriving DecidableEq

namespace Boundary

def Runs (p : Boundary R) (M N : Multiset R) :=
  ∃ rest, M = p.need + rest ∧ N = p.leave + rest

def skip : Boundary R := ⟨0,0⟩

theorem skip_iff (M N : Multiset R) : (skip : Boundary R).Runs M N ↔ N = M := by
  simp [Runs,skip]

theorem least (p : Boundary R) (M : Multiset R) :
    (∃ N, p.Runs M N) ↔ p.need ≤ M := by
  constructor
  · rintro ⟨_,r,rfl,rfl⟩
    exact Multiset.le_add_right _ _
  · intro h
    obtain ⟨r,hr⟩ := exists_add_of_le h
    exact ⟨p.leave+r,r,hr,rfl⟩

theorem self (p : Boundary R) : p.Runs p.need p.leave :=
  ⟨0,(add_zero _).symm,(add_zero _).symm⟩

theorem ext {p q : Boundary R} (h : ∀ M N, p.Runs M N ↔ q.Runs M N) : p = q := by
  have eq : p.need = q.need := le_antisymm
    ((least p _).mp ⟨_,(h _ _).mpr q.self⟩) ((least q _).mp ⟨_,(h _ _).mp p.self⟩)
  obtain ⟨r,hr,out⟩ := (h _ _).mp p.self
  have zero : r = 0 := add_left_cancel (hr.symm.trans (eq.trans (add_zero _).symm))
  rw [zero,add_zero] at out
  cases p; cases q; congr

variable [DecidableEq R]

def seq (p q : Boundary R) : Boundary R :=
  ⟨p.need + (q.need - p.leave), q.leave + (p.leave - q.need)⟩

theorem seq_iff (p q : Boundary R) (M N : Multiset R) :
    (p.seq q).Runs M N ↔ ∃ U, p.Runs M U ∧ q.Runs U N := by
  constructor
  · rintro ⟨r,rfl,rfl⟩
    refine ⟨_,⟨q.need - p.leave + r,add_assoc _ _ _,rfl⟩,
      p.leave - q.need + r,?_,add_assoc _ _ _⟩
    ext x
    simp only [Multiset.count_add,Multiset.count_sub]
    omega
  · rintro ⟨U,⟨r,rfl,rfl⟩,s,joint,rfl⟩
    refine ⟨r - (q.need - p.leave),?_,?_⟩ <;> ext x <;>
      have same := congrArg (Multiset.count x) joint <;>
      simp only [seq,Multiset.count_add,Multiset.count_sub] at same ⊢ <;> omega

theorem assoc (p q r : Boundary R) : (p.seq q).seq r = p.seq (q.seq r) := by
  apply ext
  intro M N
  simp only [seq_iff]
  constructor
  · rintro ⟨v,⟨u,i,j⟩,k⟩
    exact ⟨u,i,v,j,k⟩
  · rintro ⟨u,i,v,j,k⟩
    exact ⟨v,⟨u,i,j⟩,k⟩

@[simp] theorem start (p : Boundary R) : skip.seq p = p := by
  apply ext
  simp [seq_iff,skip_iff]

@[simp] theorem stop (p : Boundary R) : p.seq skip = p := by
  apply ext
  simp [seq_iff,skip_iff]

end Boundary

namespace System

variable [DecidableEq R] (S : System.{u,v} R)

def endpoints (i : S.Entry) : Boundary R :=
  ⟨S.consume i.2 + S.read i.2,S.produce i.2 + S.read i.2⟩

theorem endpoints_iff (i : S.Entry) (M N : Multiset R) :
    (S.endpoints i).Runs M N ↔ S.Enables M i.2 ∧ N = S.fire M i.2 := by
  constructor
  · rintro ⟨r,rfl,rfl⟩
    refine ⟨Multiset.le_add_right _ _,?_⟩
    ext x
    simp only [endpoints,fire,Multiset.count_add,Multiset.count_sub]
    omega
  · rintro ⟨funded,rfl⟩
    obtain ⟨r,hr⟩ := exists_add_of_le funded
    refine ⟨r,hr,?_⟩
    rw [hr]
    ext x
    simp only [endpoints,fire,Multiset.count_add,Multiset.count_sub]
    omega

def boundary : List S.Entry → Boundary R
  | [] => .skip
  | i::is => (S.endpoints i).seq (boundary is)

theorem boundary_append (xs ys : List S.Entry) :
    S.boundary (xs ++ ys) = (S.boundary xs).seq (S.boundary ys) := by
  induction xs with
  | nil => simp [boundary]
  | cons i xs ih => simp only [List.cons_append,boundary,ih,Boundary.assoc]

theorem boundary_iff (xs : List S.Entry) (M N : Multiset R) :
    (S.boundary xs).Runs M N ↔ S.Fires xs M N := by
  induction xs generalizing M with
  | nil => exact Boundary.skip_iff M N
  | cons i xs ih =>
    rw [boundary,Boundary.seq_iff,Fires]
    constructor
    · rintro ⟨U,first,rest⟩
      obtain ⟨enabled,rfl⟩ := (S.endpoints_iff i _ _).mp first
      exact ⟨enabled,(ih _).mp rest⟩
    · rintro ⟨enabled,rest⟩
      exact ⟨_,(S.endpoints_iff i _ _).mpr ⟨enabled,rfl⟩,(ih _).mpr rest⟩

theorem starts_iff (xs : List S.Entry) (M : Multiset R) :
    (∃ N, S.Fires xs M N) ↔ (S.boundary xs).need ≤ M := by
  simp only [← boundary_iff,Boundary.least]

theorem indistinguishable (xs ys : List S.Entry) :
    S.boundary xs = S.boundary ys ↔ ∀ M N, S.Fires xs M N ↔ S.Fires ys M N := by
  simp only [← boundary_iff]
  constructor
  · intro h
    simp [h]
  · exact Boundary.ext

end System

namespace Boundary

variable [DecidableEq R]

def take (p : Boundary R) := p.need - p.leave
def read (p : Boundary R) := p.need ∩ p.leave
def make (p : Boundary R) := p.leave - p.need

theorem take_read (p : Boundary R) : p.take + p.read = p.need := by
  ext x
  simp only [take,read,Multiset.count_add,Multiset.count_inter,Multiset.count_sub]
  omega

theorem make_read (p : Boundary R) : p.make + p.read = p.leave := by
  ext x
  simp only [make,read,Multiset.count_add,Multiset.count_inter,Multiset.count_sub]
  omega

/-- Every realization with these endpoints substitutes some amount
of consume-and-replace for persistent reading. -/
theorem realizations (p : Boundary R) (c r g : Multiset R) :
    (c+r = p.need ∧ g+r = p.leave) ↔
      ∃ lost, lost+r = p.read ∧ c = p.take + lost ∧ g = p.make + lost := by
  constructor
  · intro ⟨h,k⟩
    refine ⟨c ∩ g,?_,?_,?_⟩ <;> ext x <;>
      have need := congrArg (Multiset.count x) h <;>
      have leave := congrArg (Multiset.count x) k <;>
      simp only [take,read,make,Multiset.count_add,Multiset.count_inter,Multiset.count_sub]
        at need leave ⊢ <;> omega
  · rintro ⟨lost,h,rfl,rfl⟩
    rw [add_assoc,add_assoc,h]
    exact ⟨p.take_read,p.make_read⟩

/-- Admission is per instance. Two equal boundary pairs at different
addresses still define distinct events. -/
def system {I : Type v} {F : I → Type v} (b : (i : I) → F i → Boundary R) :
    System.{u,v} R where
  Site := I
  Instance := F
  consume := fun {i} k => (b i k).take
  read := fun {i} k => (b i k).read
  produce := fun {i} k => (b i k).make

theorem single {I : Type v} {F : I → Type v} (b : (i : I) → F i → Boundary R)
    (i : I) (k : F i) (M N : Multiset R) :
    ((system b).Enables M (site := i) k ∧ N = (system b).fire M (site := i) k) ↔
      (b i k).Runs M N := by
  rw [← System.endpoints_iff (system b) ⟨i,k⟩]
  simp only [System.endpoints,system,take_read,make_read]

theorem compilation {I : Type v} {F : I → Type v} (b : (i : I) → F i → Boundary R)
    (M N : Multiset R) :
    (system b).theory.rewrites M N ↔ ∃ i k, (b i k).Runs M N := by
  change (∃ (i : I) (k : F i), (system b).Enables M (site := i) k ∧
    N = (system b).fire M (site := i) k) ↔ _
  exact exists_congr fun i => exists_congr fun k => single b i k M N

theorem fusion (S : System.{u,v} R) {I : Type v} {F : I → Type v}
    (xs : (i : I) → F i → List S.Entry) (M N : Multiset R) :
    (system (fun i k => S.boundary (xs i k))).theory.rewrites M N ↔
      ∃ i k, S.Fires (xs i k) M N := by
  rw [compilation]
  exact exists_congr fun i => exists_congr fun k => S.boundary_iff (xs i k) M N

/-- Swap inputs with outputs to run a boundary relation backwards. -/
def reverse (p : Boundary R) : Boundary R := ⟨p.leave,p.need⟩

omit [DecidableEq R] in
theorem reverse_runs (p : Boundary R) (M N : Multiset R) :
    p.reverse.Runs M N ↔ p.Runs N M := by
  simp only [Runs,reverse,and_comm]

theorem reverse_seq (p q : Boundary R) :
    (p.seq q).reverse = q.reverse.seq p.reverse := by
  rfl

end Boundary

namespace SequenceControls

inductive Op where
  | inspect | consume | replace

def exampleSystem (R : Type u) : System.{u,u} R where
  Site := ULift.{u} Op
  Instance := fun _ => R
  consume := fun {i} r => if i.down matches .inspect then 0 else {r}
  read := fun {i} r => if i.down matches .inspect then {r} else 0
  produce := fun {i} r => if i.down matches .replace then {r} else 0

def action (op : Op) (r : R) : (exampleSystem R).Entry := ⟨⟨op⟩,r⟩

variable [DecidableEq R]

theorem same_pair (r : R) :
    (exampleSystem R).boundary [action .inspect r] =
      (exampleSystem R).boundary [action .replace r] := by
  simp [System.boundary,System.endpoints,exampleSystem,action]

theorem different_concurrency (r : R) :
    let S := exampleSystem R
    let a := action .inspect r
    let b := action .replace r
    S.Concurrent {r} a.2 a.2 ∧ ¬ S.Concurrent {r} a.2 b.2 := by
  intro S a b
  constructor
  · simp [System.Concurrent,S,a,exampleSystem,action]
  · intro h
    have big := Multiset.count_le_of_le r h.1
    simp [S,a,b,exampleSystem,action] at big

theorem ordered_reads (r : R) :
    let S := exampleSystem R
    let a := action .inspect r
    let b := action .consume r
    S.Fires [a,b] {r} 0 ∧ ¬ S.Fires [b,a] {r} 0 := by
  intro S a b
  simp [S,a,b,System.Fires,System.Enables,System.fire,exampleSystem,action]

end SequenceControls

end Mettapedia.GSLT.Causality.ResourceInteraction
