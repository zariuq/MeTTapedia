module

public import Mettapedia.GSLT.Dynamics.IncrementalDemandIdentification
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Insertion memories under permutations of the answer set

A comparison of two bags is stable if the extra report agrees after
a common addition. This removes cancellation from the hypotheses on
the actual memory. If any pure population is identified with a bag
containing another name, symmetry supplies enough common additions
to keep the pure rays distinguishable even in this larger relation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.DemandIdentification.Exchangeable

open Multiset Mettapedia.GSLT.Scope Mettapedia.GSLT.Core.NonFactorization

variable {X : Type} {M : Type*} {v : Multiset X → M}

def Covariant (v : Multiset X → M) : Prop :=
  ∀ e : Equiv.Perm X, Supports v (Multiset.map e)

def Stable (v : Multiset X → M) (p q : Multiset X) : Prop :=
  ∃ r : Multiset X, v (p+r) = v (q+r)

variable {a b c d : Multiset X}

theorem now (h : v a = v b) : Stable v a b := ⟨0,by simpa⟩

theorem Stable.symm (h : Stable v a b) : Stable v b a :=
  h.imp fun _ e => e.symm

theorem Stable.trans (h : Stable v a b) (g : Stable v b c) (up : Updates v) : Stable v a c := by
  obtain ⟨s,e⟩ := h
  obtain ⟨t,f⟩ := g
  have one := up.add e t
  have two := up.add f s
  rw [add_assoc,add_assoc] at one two
  rw [add_comm t] at two
  exact ⟨s+t,one.trans two⟩

theorem Stable.add (h : Stable v a b) (g : Stable v c d) (up : Updates v) :
    Stable v (a+c) (b+d) := by
  obtain ⟨s,e⟩ := h
  obtain ⟨t,f⟩ := g
  refine ⟨s+t,?_⟩
  rw [add_add_add_comm a c s t, add_add_add_comm b d s t]
  exact up.both e f

theorem Stable.map (h : Stable v a b) (cov : Covariant v) (e : Equiv.Perm X) :
    Stable v (a.map e) (b.map e) := by
  obtain ⟨s,eq⟩ := h
  exact ⟨s.map e,by simpa only [map_add] using (cov e).constant eq⟩

theorem Stable.cancel (h : Stable v (a+c) (b+c)) : Stable v a b := by
  obtain ⟨s,eq⟩ := h
  exact ⟨c+s,by simpa only [add_assoc] using eq⟩

def Contact (v : Multiset X → M) : Prop :=
  ∃ (x y : X) (n : ℕ) (s : Multiset X), y ≠ x ∧ y ∈ s ∧ v (replicate n x) = v s

variable [DecidableEq X]

theorem Contact.cover_one (h : Contact v) (cov : Covariant v) (x y : X) :
    ∃ (n : ℕ) (s : Multiset X), v (replicate n x) = v (y ::ₘ s) := by
  by_cases same : x = y
  · subst y
    exact ⟨1,0,rfl⟩
  obtain ⟨i,j,k,p,diff,mem,eq⟩ := h
  let r := Equiv.swap i x
  let e := r.trans (Equiv.swap (r j) y)
  have different : x ≠ r j := by
    rw [show x = r i from (Equiv.swap_apply_left i x).symm]
    exact fun h => diff (r.injective h.symm)
  have first : e i = x := by
    change Equiv.swap (r j) y (r i) = _
    rw [show r i = x from Equiv.swap_apply_left ..]
    exact Equiv.swap_apply_of_ne_of_ne different same
  have second : e j = y := Equiv.swap_apply_left ..
  obtain ⟨s,rfl⟩ := exists_cons_of_mem mem
  have yes := (cov e).constant eq
  rw [map_replicate,map_cons,first,second] at yes
  exact ⟨_,_,yes⟩

theorem Contact.cover (h : Contact v) (up : Updates v) (cov : Covariant v)
    (x : X) (p : Multiset X) :
    ∃ (n : ℕ) (s : Multiset X), v (replicate n x) = v (p+s) := by
  induction p using Multiset.induction_on with
  | empty => exact ⟨0,0,by simp⟩
  | cons y p ih =>
    obtain ⟨n,s,one⟩ := h.cover_one cov x y
    obtain ⟨m,t,rest⟩ := ih
    refine ⟨n+m,s+t,?_⟩
    rw [replicate_add,up.both one rest,cons_add,cons_add]
    rw [add_left_comm s p]

theorem Contact.on_ray (h : Contact v) (ok : Identifies v) (up : Updates v) (cov : Covariant v)
    {x : X} {n m : ℕ} (same : Stable v (replicate n x) (replicate m x)) : n = m := by
  obtain ⟨p,eq⟩ := same
  obtain ⟨k,s,cover⟩ := h.cover up cov x p
  have move (t : ℕ) : v (replicate (t+k) x) = v (replicate t x + (p+s)) := by
    rw [replicate_add,add_comm,add_comm (replicate t x)]
    exact up.add cover _
  have final : n+k = m+k := by
    apply count_forced v ok x (up x)
    exact (move n).trans ((by simpa only [add_assoc] using up.add eq s :
      v (replicate n x + (p+s)) = v (replicate m x + (p+s))).trans (move m).symm)
  omega

def contrast (s : Multiset X) (x y : X) : ℤ := (s.count x : ℤ) - s.count y

theorem count_map (e : Equiv.Perm X) (x : X) (s : Multiset X) :
    count x (s.map e) = count (e.symm x) s := by
  simpa only [Equiv.apply_symm_apply] using count_map_eq_count' e s e.injective (e.symm x)

theorem swap_count (i j k : X) (s : Multiset X) :
    count k (s.map (Equiv.swap i j)) = count (Equiv.swap i j k) s := by
  rw [count_map]
  rfl

theorem slide (p q : Multiset X) (x y : X) (h : contrast q x y < contrast p x y) :
    ∃ k : ℕ, 0 < k ∧
      replicate k x + (q + p.map (Equiv.swap x y)) =
      replicate k y + (p + q.map (Equiv.swap x y)) := by
  unfold contrast at h
  have ne : x ≠ y := by rintro rfl; omega
  let k := (p.count x + q.count y) - (q.count x + p.count y)
  refine ⟨k,by omega,Multiset.ext.mpr fun i => ?_⟩
  simp only [count_add,count_replicate,swap_count]
  by_cases ix : i = x
  · subst i
    rw [Equiv.swap_apply_left]
    simp only [ne.symm,↓reduceIte]
    omega
  by_cases iy : i = y
  · subst i
    rw [Equiv.swap_apply_right]
    simp only [ne,↓reduceIte]
    omega
  rw [Equiv.swap_apply_of_ne_of_ne ix iy]
  simp [Ne.symm ix,Ne.symm iy,add_comm]

theorem equate (up : Updates v) (cov : Covariant v) (eq : v a = v b)
    {x y : X} (h : contrast b x y < contrast a x y) :
    ∃ k : ℕ, 0 < k ∧ Stable v (replicate k x) (replicate k y) := by
  obtain ⟨k,pos,same⟩ := slide a b x y h
  refine ⟨k,pos,b + a.map (Equiv.swap x y),?_⟩
  rw [same,add_comm (replicate k y),add_comm (replicate k y)]
  exact up.add (up.both eq ((cov _).constant eq.symm)) _

theorem Stable.relabel {x y : X} {k : ℕ} (diff : x ≠ y)
    (link : Stable v (replicate k x) (replicate k y)) (cov : Covariant v) (z : X) :
    Stable v (replicate k x) (replicate k z) := by
  by_cases eq : x = z
  · subst z; exact now rfl
  have move := link.map cov (Equiv.swap y z)
  rwa [map_replicate,map_replicate,Equiv.swap_apply_of_ne_of_ne diff eq,
    Equiv.swap_apply_left] at move

theorem homogenize {x y : X} {k : ℕ} (diff : x ≠ y)
    (link : Stable v (replicate k x) (replicate k y))
    (up : Updates v) (cov : Covariant v) (s : Multiset X) :
    Stable v (replicate (k * s.card) x) (k • s) := by
  induction s using Multiset.induction_on with
  | empty => simp; exact now rfl
  | cons i s ih =>
    have step := (link.relabel diff cov i).add ih up
    rw [card_cons,← singleton_add,smul_add]
    rw [Nat.mul_add,Nat.mul_one,Nat.add_comm,replicate_add]
    have single : k • ({i} : Multiset X) = replicate k i := by
      simpa using (nsmul_replicate (a := i) k 1)
    rw [single]
    exact step

theorem size_forced (h : Contact v) (ok : Identifies v) (up : Updates v) (cov : Covariant v)
    (eq : v a = v b) {x y : X} (unequal : contrast b x y < contrast a x y) :
    ConstantOnFibers v card := by
  have diff : x ≠ y := by rintro rfl; simp [contrast] at unequal
  obtain ⟨k,pos,link⟩ := equate up cov eq unequal
  intro p q same
  have left := homogenize diff link up cov p
  have right := homogenize diff link up cov q
  exact Nat.eq_of_mul_eq_mul_left pos (h.on_ray ok up cov
    (left.trans ((now (up.scale same k)).trans right.symm up) up))

theorem separated (apart : ¬ Contact v) (ok : Identifies v) (up : Updates v) :
    ConstantOnFibers v uniformPart := by
  intro p q eq
  have preserve (x : X) (s t : Multiset X) (same : v s = v t)
      (pure : s = replicate s.card x) : s = t := by
    have right : t = replicate t.card x := by
      apply eq_replicate_card.mpr
      exact fun y hy => by
        by_contra diff
        exact apart ⟨x,y,s.card,t,diff,hy,(congrArg v pure).symm.trans same⟩
    have size : s.card = t.card :=
      count_forced v ok x (up x) ((congrArg v pure).symm.trans (same.trans (congrArg v right)))
    exact pure.trans ((congrArg (fun n => replicate n x) size).trans right.symm)
  by_cases same : p = q
  · rw [same]
  funext x
  have one : p ≠ replicate p.card x := fun h => same (preserve x _ _ eq h)
  have two : q ≠ replicate q.card x := fun h => same (preserve x _ _ eq.symm h).symm
  simp only [uniformPart,one,two,↓reduceIte]

theorem three (ok : Identifies v) (up : Updates v) (cov : Covariant v) :
    ConstantOnFibers v uniformPart ∨
    ConstantOnFibers v card ∨ ConstantOnFibers v contrast := by
  by_cases h : Contact v
  · right
    by_cases keep : ConstantOnFibers v card
    · exact .inl keep
    right
    intro l r e
    funext x y
    rcases lt_trichotomy (contrast l x y) (contrast r x y) with lt|eq|gt
    · exact (keep (size_forced h ok up cov e.symm lt)).elim
    · exact eq
    · exact (keep (size_forced h ok up cov e gt)).elim
  exact .inl (separated h ok up)

omit [DecidableEq X] in
theorem size_covariant : Covariant (card (α := X)) :=
  fun e => ⟨id,fun s => (card_map e s).symm⟩

theorem uniform_covariant : Covariant (uniformPart (X := X)) := by
  intro e
  refine ⟨fun old x => old (e.symm x),fun s => funext (fun x => ?_)⟩
  have same : s = replicate s.card (e.symm x) ↔ s.map e = replicate s.card x := by
    rw [← (map_injective e.injective).eq_iff,map_replicate,Equiv.apply_symm_apply]
  simp only [uniformPart,card_map,same]

theorem contrast_covariant : Covariant (contrast (X := X)) := by
  intro e
  refine ⟨fun old x y => old (e.symm x) (e.symm y),fun s => ?_⟩
  funext x y
  simp only [contrast,count_map]

theorem contrast_updates : Updates (contrast (X := X)) := by
  intro x
  refine ⟨fun old y z => old y z + (if y = x then 1 else 0) - (if z = x then 1 else 0),fun s => ?_⟩
  funext y z
  simp only [insertOne,contrast,count_cons]
  split <;> split <;> omega

theorem contrast_identifies [Nontrivial X] : Identifies (contrast (X := X)) := by
  refine (identifies_iff _).mpr fun x n many same => ?_
  obtain ⟨y,diff⟩ := exists_ne x
  have wrong := congrFun (congrFun same x) y
  have larger := Nat.mul_lt_mul_of_pos_left many (by omega : 0 < n)
  rw [Nat.mul_one] at larger
  simp [contrast,count_replicate,diff.symm] at wrong
  omega

theorem contrast_infinite [Infinite X] : Function.Injective (contrast (X := X)) := by
  intro l r e
  obtain ⟨z,fresh⟩ := Infinite.exists_notMem_finset (l+r).toFinset
  simp only [mem_toFinset,mem_add,not_or] at fresh
  apply Multiset.ext.mpr
  intro i
  have same := congrFun (congrFun e i) z
  rw [contrast,contrast,count_eq_zero.mpr fresh.1,count_eq_zero.mpr fresh.2] at same
  omega

theorem infinite_alternatives [Infinite X] (ok : Identifies v) (up : Updates v) (cov : Covariant v) :
    ConstantOnFibers v uniformPart ∨ ConstantOnFibers v card := by
  rcases three ok up cov with only|size|counts
  · exact .inl only
  · exact .inr size
  exact .inr (fun s t same => congrArg card (contrast_infinite (counts s t same)))

section Finite

variable [Fintype X]

def every (X : Type) [Fintype X] : Multiset X := Finset.univ.val

theorem once (i : X) : (every X).count i = 1 := by simp [every]

theorem balanced : contrast (every X) = contrast 0 := by
  funext i j
  simp [contrast,once]

theorem shift (s : Multiset X) :
    contrast (s + every X) = contrast s := by
  funext i j
  simp only [contrast,count_add,once]
  omega

variable [Nontrivial X]

theorem forgets_total : ¬ ConstantOnFibers (contrast (X := X)) card := by
  intro h
  have wrong := h _ _ balanced
  have pos : 0 < (every X).card := by
    simpa [every] using Fintype.card_pos (α := X)
  exact pos.ne' wrong

theorem forgets_uniform : ¬ ConstantOnFibers (contrast (X := X)) uniformPart := by
  intro h
  obtain ⟨x,y,diff⟩ := exists_pair_ne X
  have wrong := congrFun (h _ _ balanced) x
  have no : every X ≠ replicate (every X).card x := by
    intro eq
    exact diff (eq_replicate_card.mp eq y (by simp [every])).symm
  simp [uniformPart,no] at wrong

end Finite

def MinimalCovariant (v : Multiset X → M) : Prop :=
  Identifies v ∧ Updates v ∧ Covariant v ∧
  ∀ {A : Type} (other : Multiset X → A), Identifies other → Updates other → Covariant other →
    ConstantOnFibers v other → ConstantOnFibers other v

theorem contrast_minimal [Finite X] [Nontrivial X] : MinimalCovariant (contrast (X := X)) := by
  let _ := Fintype.ofFinite X
  refine ⟨contrast_identifies,contrast_updates,contrast_covariant,?_⟩
  intro A other ok up cov coarse
  rcases three ok up cov with preserves|preserves|preserves
  · exact (forgets_uniform (X := X) (fun s t same => preserves s t (coarse s t same))).elim
  · exact (forgets_total (X := X) (fun s t same => preserves s t (coarse s t same))).elim
  exact preserves

theorem uniform_min : MinimalCovariant (uniformPart (X := X)) :=
  ⟨uniform_identifies,uniform_inserts,uniform_covariant,
    fun other ok upd _ => (uniform_minimal (X := X)).2.2 other ok upd⟩

omit [DecidableEq X] in
theorem size_min (x : X) : MinimalCovariant (card (α := X)) :=
  ⟨card_identifies,card_inserts,size_covariant,
    fun other ok upd _ => (size_minimal x).2.2 other ok upd⟩

def SameKernel {T : Type*} (p : Multiset X → M) (q : Multiset X → T) :=
  ∀ s t, p s = p t ↔ q s = q t

omit [DecidableEq X] in
theorem transport {T : Type} {s : Multiset X → T}
    (small : MinimalCovariant s) (eq : SameKernel v s) : MinimalCovariant v := by
  have transfer (f : Multiset X → Multiset X) (ok : Supports s f) : Supports v f := by
    have : Nonempty M := ⟨v 0⟩
    apply (factors_iff_constantOnFibers_of_nonempty v _).mpr
    exact fun a b h => (eq _ _).mpr (ok.constant ((eq a b).mp h))
  refine ⟨?_,fun i => transfer _ (small.2.1 i),fun e => transfer _ (small.2.2.1 e),?_⟩
  · intro l r hl hr h
    exact small.1 l r hl hr ((eq l r).mp h)
  · intro Z other ok upd cov coarse l r same
    have less : ConstantOnFibers s other := fun l r h => coarse l r ((eq l r).mpr h)
    exact (eq _ _).mpr (small.2.2.2 other ok upd cov less l r same)

omit [DecidableEq X] in
theorem MinimalCovariant.equal {T : Type} {s : Multiset X → T}
    (h : MinimalCovariant v) (small : MinimalCovariant s)
    (coarse : ConstantOnFibers v s) : SameKernel v s :=
  fun l r => ⟨coarse l r,h.2.2.2 s small.1 small.2.1 small.2.2.1 coarse l r⟩

theorem finite_iff [Finite X] [Nontrivial X] :
    MinimalCovariant v ↔ SameKernel v uniformPart ∨ SameKernel v card ∨ SameKernel v contrast := by
  obtain ⟨x,_⟩ := exists_pair_ne X
  constructor
  · intro h
    rcases three h.1 h.2.1 h.2.2.1 with law|law|law
    · exact .inl (h.equal uniform_min law)
    · exact .inr (.inl (h.equal (size_min x) law))
    · exact .inr (.inr (h.equal contrast_minimal law))
  · rintro (eq|eq|eq)
    · exact transport uniform_min eq
    · exact transport (size_min x) eq
    · exact transport contrast_minimal eq

theorem infinite_iff [Infinite X] :
    MinimalCovariant v ↔ SameKernel v uniformPart ∨ SameKernel v card := by
  obtain ⟨x,_⟩ := exists_pair_ne X
  constructor
  · intro h
    rcases infinite_alternatives h.1 h.2.1 h.2.2.1 with law|law
    · exact .inl (h.equal uniform_min law)
    · exact .inr (h.equal (size_min x) law)
  · rintro (eq|eq)
    · exact transport uniform_min eq
    · exact transport (size_min x) eq

theorem different [Nontrivial X] :
    ¬ SameKernel (card (α := X)) uniformPart := by
  obtain ⟨x,y,diff⟩ := exists_pair_ne X
  intro eq
  have wrong := congrFun ((eq {x} {y}).mp rfl) x
  simp [uniformPart,diff.symm] at wrong

theorem finite_different [Fintype X] [Nontrivial X] :
    ¬ SameKernel (contrast (X := X)) card ∧ ¬ SameKernel (contrast (X := X)) uniformPart :=
  ⟨fun h => forgets_total (fun _ _ => (h _ _).mp),
    fun h => forgets_uniform (fun _ _ => (h _ _).mp)⟩

section Favoured

variable [Fintype X]

/-- A signed count relative to a distinguished value. Its weights
sum to zero. Whole constant layers are still invisible. -/
def bias (x : X) (s : Multiset X) : ℤ :=
  (Fintype.card X : ℤ) * s.count x - s.card

theorem bias_sum (x : X) (s : Multiset X) :
    bias x s = ∑ y : X, contrast s x y := by
  have total : ∑ y : X, s.count y = s.card :=
    Multiset.sum_count_eq_card (by simp)
  simp only [bias,contrast,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,← Nat.cast_sum,total]

theorem bias_coarser (x : X) : ConstantOnFibers contrast (bias x) := by
  intro l r e
  rw [bias_sum,bias_sum,e]

theorem bias_updates (x : X) : Updates (bias x) := by
  intro y
  refine ⟨fun old => old + (if x = y then (Fintype.card X:ℤ) else 0) - 1, fun s => ?_⟩
  simp only [bias,insertOne,count_cons,card_cons]
  split <;> simp [mul_add] <;> omega

theorem bias_fixed (x : X) (e : Equiv.Perm X) (h : e x = x) (s : Multiset X) :
    bias x (s.map e) = bias x s := by
  rw [bias,count_map,show e.symm x = x from e.symm_apply_eq.mpr h.symm,card_map]
  rfl

theorem bias_copies (x y : X) (n : ℕ) :
    bias x (replicate n y) = (if y = x then (Fintype.card X:ℤ)-1 else -1) * n := by
  simp only [bias,count_replicate,card_replicate]
  split <;> simp [sub_mul]

theorem bias_sufficient [Nontrivial X] (x : X) : Identifies (bias x) := by
  apply (identifies_iff _).mpr
  intro y n many eq
  have large := Fintype.one_lt_card (α := X)
  have nonzero : (if y = x then (Fintype.card X:ℤ)-1 else -1) ≠ 0 := by split <;> omega
  rw [bias_copies,bias_copies] at eq
  have bad := mul_left_cancel₀ nonzero eq
  have greater := Nat.mul_lt_mul_of_pos_left many (by omega : 0 < n)
  omega

theorem bias_minimal [Nontrivial X] (x : X) : Minimal.{0,_} (bias x) := by
  refine ⟨bias_sufficient x,bias_updates x,?_⟩
  intro Z other ok upd coarse p q same
  obtain ⟨y,diff⟩ := exists_ne x
  let k := Fintype.card X
  have shift (s t : Multiset X) :
      other (s + replicate (k * (s.count x + t.count x)) y) =
      other (replicate (s.card + k * t.count x) y) := by
    apply coarse
    simp [bias,count_replicate,diff,k,mul_add]
    omega
  have one := shift p q
  have two := shift q p
  rw [Nat.add_comm (q.count x)] at two
  have fixed : p.card + k * q.count x = q.card + k * p.count x := by
    apply count_forced other ok y (upd y)
    exact one.symm.trans (((show Updates other from upd).add same _).trans two)
  have signed := congrArg (fun z : ℕ => (z:ℤ)) fixed
  simp only [Int.natCast_add,Int.natCast_mul,k] at signed
  unfold bias
  omega

theorem lossy {x y z : X} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    ¬ ConstantOnFibers (bias x) contrast := by
  intro test
  have same : bias x {y} = bias x {z} := by simp [bias,xy,xz]
  have wrong := congrFun (congrFun (test _ _ same) y) z
  simp [contrast,yz,yz.symm] at wrong

theorem symmetry_changes_minimality {x y z : X} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    MinimalCovariant (contrast (X := X)) ∧ ¬ Minimal.{0,_} (contrast (X := X)) := by
  let : Nontrivial X := ⟨x,y,xy⟩
  exact ⟨contrast_minimal,fun bad => lossy xy xz yz
    (bad.2.2 (bias x) (bias_sufficient x) (bias_updates x) (bias_coarser x))⟩

theorem three_labels :
    MinimalCovariant (contrast (X := Fin 3)) ∧ ¬ Minimal.{0,_} (contrast (X := Fin 3)) :=
  symmetry_changes_minimality (x := 0) (y := 1) (z := 2) (by decide) (by decide) (by decide)

end Favoured

end Mettapedia.GSLT.Dynamics.DemandIdentification.Exchangeable
