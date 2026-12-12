module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.OpenBagSpelling
public import Mathlib.Data.List.Sort

/-! # Exact open-bag keys, with branching only between tied private names
Use any invariant rating of an incidence profile. Equal ratings merely
allow additional labellings. They are never used as evidence of equality.
A comparable lossless encoding can keep just the minimum complete spelling. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.OpenBagKey
open Mettapedia.Logic.LP UnificationRenaming NameAlignment OpenBagVariants OpenBagProfiles OpenBagSpelling
variable {V : Type} [DecidableEq V]

/-- At each position take a minimum-rated name from the remaining names.
The structural counter is exactly the number of names, not search fuel. -/
def orders (rate : V → Nat) : Nat → List V → List (List V)
  | 0,vs => if vs.isEmpty then [[]] else []
  | n+1,vs => vs.flatMap fun v =>
    if vs.all (fun w => decide (rate v ≤ rate w)) then (orders rate n (vs.erase v)).map (v::·) else []

theorem orders_exact (rate : V → Nat) (vs seq : List V) :
    seq ∈ orders rate vs.length vs ↔ seq.Perm vs ∧ seq.Pairwise (fun a b => rate a ≤ rate b) := by
  induction vs using (measure (fun xs : List V => xs.length)).wf.induction generalizing seq with
  | h vs ih =>
    cases vs with
    | nil => cases seq <;> simp [orders]
    | cons x xs =>
      let src := x::xs
      constructor
      · intro h
        obtain ⟨v,member,generated⟩ := List.mem_flatMap.mp h
        split at generated
        · rename_i least
          obtain ⟨ps,ordered,rfl⟩ := List.mem_map.mp generated
          have size : (src.erase v).length = xs.length := by simpa [src] using List.length_erase_of_mem member
          have shorter : (src.erase v).length < src.length := by simp [size,src]
          have tail := (ih _ shorter ps).mp (size.symm ▸ ordered)
          refine ⟨List.cons_perm_iff_perm_erase.mpr ⟨member,tail.1⟩,
            List.pairwise_cons.mpr ⟨?_,tail.2⟩⟩
          intro w hw
          exact of_decide_eq_true (List.all_eq_true.mp least w (List.mem_of_mem_erase (tail.1.mem_iff.mp hw)))
        · simp at generated
      · rintro ⟨perm_,sorted⟩
        cases seq with
        | nil => simp at perm_
        | cons v ps =>
          obtain ⟨member,permTail⟩ := List.cons_perm_iff_perm_erase.mp perm_
          have size : (src.erase v).length = xs.length := by simpa [src] using List.length_erase_of_mem member
          have shorter : (src.erase v).length < src.length := by simp [size,src]
          have least : src.all (fun w => decide (rate v ≤ rate w)) = true := by
            apply List.all_eq_true.mpr
            intro w hw; rcases List.mem_cons.mp (perm_.mem_iff.mpr hw) with rfl | inside
            · simp
            · exact decide_eq_true ((List.pairwise_cons.mp sorted).1 w inside)
          apply List.mem_flatMap.mpr
          refine ⟨v,member,?_⟩
          change (v::ps) ∈ (if src.all (fun w => decide (rate v ≤ rate w)) then _ else _)
          simp only [least,ite_true]
          exact List.mem_map.mpr ⟨ps,size ▸ (ih _ shorter ps).mpr ⟨permTail,sorted.tail⟩,rfl⟩

theorem has_order (rate : V → Nat) (vs : List V) : ∃ seq, seq ∈ orders rate vs.length vs := by
  let rel := fun a b => rate a ≤ rate b
  let _ : Std.Total rel := ⟨fun a b => Nat.le_total (rate a) (rate b)⟩
  let _ : IsTrans V rel := ⟨fun _ _ _ a b => Nat.le_trans a b⟩
  exact ⟨_,(orders_exact ..).mpr ⟨List.mergeSort_perm vs _,List.pairwise_mergeSort' rel vs⟩⟩

theorem distinct_orders (rate : V → Nat) (n : Nat) (vs : List V) (distinct : vs.Nodup) :
    (orders rate n vs).Nodup := by
  induction n generalizing vs with
  | zero => simp [orders]; split <;> simp
  | succ n ih =>
    rw [orders,List.nodup_flatMap]
    constructor
    · intro v _
      split
      · exact (ih (vs.erase v) (distinct.erase v)).map (fun _ _ h => (List.cons.inj h).2)
      · simp
    · apply distinct.pairwise_of_forall_ne
      intro a _ b _ diff
      rw [Function.onFun,List.disjoint_iff_ne]
      rintro s hs t ht rfl
      split at hs
      · split at ht
        · obtain ⟨q,_,rfl⟩ := List.mem_map.mp hs
          obtain ⟨p,_,eq⟩ := List.mem_map.mp ht
          exact diff (List.cons.inj eq).1.symm
        · simp at ht
      · simp at hs

/-- In the tie-free region the algorithm generates one full labelling,
not all labellings followed by removal of duplicates. -/
theorem one_labelling (rate : V → Nat) (vs : List V) (nd : vs.Nodup)
    (separates : ∀ a ∈ vs, ∀ b ∈ vs, rate a = rate b → a=b) :
    (orders rate vs.length vs).length = 1 := by
  obtain ⟨best,hit⟩ := has_order rate vs
  have unify (l r : List V) (left : ∀ v ∈ l, v ∈ vs) (right : ∀ v ∈ r, v ∈ vs)
      (eq : l.map rate = r.map rate) : l = r := by
    induction l generalizing r with
    | nil => cases r <;> simp_all
    | cons h t ih =>
      cases r with
      | nil => simp at eq
      | cons j u =>
        obtain ⟨e,tailEq⟩ := List.cons.inj eq
        rw [separates h (left h (.head _)) j (right j (.head _)) e,
          ih u (fun v m => left v (.tail _ m)) (fun v m => right v (.tail _ m)) tailEq]
  obtain ⟨p,sorted⟩ := (orders_exact ..).mp hit
  have unique (ys) (m : ys ∈ orders rate vs.length vs) : ys=best := by
    obtain ⟨q,s⟩ := (orders_exact ..).mp m
    apply unify _ _ (fun _ h => q.mem_iff.mp h) (fun _ h => p.mem_iff.mp h)
    exact ((q.trans p.symm).map rate).eq_of_pairwise' (List.pairwise_map.mpr s) (List.pairwise_map.mpr sorted)
  have perm_ : (orders rate vs.length vs).Perm [best] :=
    (List.perm_ext_iff_of_nodup (distinct_orders _ _ _ nd) (by simp)).mpr
      (fun x => by simpa using (show x ∈ orders rate vs.length vs ↔ x=best from
        ⟨unique x,fun eq => eq ▸ hit⟩))
  exact perm_.length_eq

theorem all_tied (vs : List V) (nd : vs.Nodup) (c : Nat) :
    (orders (fun _ => c) vs.length vs).length = vs.length.factorial := by
  have perm_ : (orders (fun _ => c) vs.length vs).Perm vs.permutations := by
    apply (List.perm_ext_iff_of_nodup (distinct_orders _ _ _ nd) (List.nodup_permutations _ nd)).mpr
    intro seq; simp [orders_exact,List.mem_permutations]; intro permut; clear permut
    induction seq with
    | nil => exact .nil
    | cons h t ih => exact List.pairwise_cons.mpr ⟨fun _ _ => trivial,ih⟩
  exact perm_.length_eq.trans (List.length_permutations vs)

variable {σ : LPSignature} [DecidableEq σ.vars]
abbrev Profile (σ : LPSignature) := Multiset (Term (σ.withVars (σ.vars ⊕ Nat)))

def rate (score : Profile σ → Nat) (F : Finset σ.vars) (xs : List (Term σ)) (v : σ.vars) :=
  score (incidence F xs v : Profile σ)

theorem rate_transport (score : Profile σ → Nat) {F : Finset σ.vars} {xs ys : List (Term σ)}
    {e : Equiv.Perm σ.vars} (h : Transports F xs ys e) (v : σ.vars) :
    rate score F xs v = rate score F ys (e v) := congrArg score (Quot.sound (incidence_transport h v))

variable [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

def keys (score : Profile σ → Nat) (F : Finset σ.vars) (xs : List (Term σ)) : Finset (Key σ) :=
  let vs := names F xs
  ((orders (rate score F xs) vs.length vs).map (spell F xs)).toFinset

theorem member (score : Profile σ → Nat) (F : Finset σ.vars) (xs : List (Term σ)) (k : Key σ) :
    k ∈ keys score F xs ↔ ∃ seq, seq.Perm (names F xs) ∧
        seq.Pairwise (fun a b => rate score F xs a ≤ rate score F xs b) ∧ spell F xs seq = k := by
  simp [keys,orders_exact,and_assoc]

theorem nonempty_ (score : Profile σ → Nat) (F : Finset σ.vars) (xs : List (Term σ)) :
    (keys score F xs).Nonempty := by
  obtain ⟨seq,h⟩ := has_order (rate score F xs) (names F xs)
  exact ⟨_,List.mem_toFinset.mpr (List.mem_map_of_mem h)⟩

theorem transport (score : Profile σ → Nat) {F : Finset σ.vars} {xs ys : List (Term σ)}
    {e : Equiv.Perm σ.vars} (h : Transports F xs ys e) : keys score F xs ⊆ keys score F ys := by
  intro k hk
  obtain ⟨seq,hp,hs,rfl⟩ := (member ..).mp hk
  refine (member ..).mpr ⟨seq.map e,(hp.map e).trans (names_transport h),?_,(spell_transport h seq).symm⟩
  simpa only [List.pairwise_map,← rate_transport score h] using hs

theorem key_exact (score : Profile σ → Nat) (F : Finset σ.vars) (xs ys : List (Term σ)) :
    keys score F xs = keys score F ys ↔ Same F xs ys := by
  constructor
  · intro eq
    obtain ⟨k,x⟩ := nonempty_ score F xs
    obtain ⟨a,pa,_,ea⟩ := (member ..).mp x
    obtain ⟨b,pb,_,eb⟩ := (member ..).mp (eq ▸ x)
    exact common pa pb (ea.trans eb.symm)
  · rintro ⟨e,h⟩
    exact Finset.Subset.antisymm (transport score h) (transport score (inverse h))

/-- The order belongs to the lossless serialization, not to allocation IDs.
The rating need not be injective. The *final* encoding does. -/
def minimum {A : Type} [LinearOrder A] (code : Key σ → A) (score : Profile σ → Nat)
    (F : Finset σ.vars) (xs : List (Term σ)) : A :=
  ((keys score F xs).image code).min' ((nonempty_ score F xs).image code)

theorem minimum_exact {A : Type} [LinearOrder A] (code : Key σ → A) (faithful : Function.Injective code)
    (score : Profile σ → Nat) (F : Finset σ.vars) (xs ys : List (Term σ)) :
    minimum code score F xs = minimum code score F ys ↔ Same F xs ys := by
  constructor
  · intro eq
    have in_min (zs : List (Term σ)) : minimum code score F zs ∈ (keys score F zs).image code :=
      Finset.min'_mem _ _
    obtain ⟨l,hl,lkey⟩ := Finset.mem_image.mp (in_min xs)
    obtain ⟨r,hr,rkey⟩ := Finset.mem_image.mp (in_min ys)
    obtain rfl := faithful (lkey.trans (eq.trans rkey.symm))
    obtain ⟨a,pa,_,ea⟩ := (member ..).mp hl
    obtain ⟨b,pb,_,eb⟩ := (member ..).mp hr
    exact common pa pb (ea.trans eb.symm)
  · intro h
    have same := (key_exact score F xs ys).mpr h
    simp [minimum,same]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.OpenBagKey
