module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Fintype.Card
public import Init.Data.List.Nat.Pairwise

/-!
# How many distinct relative addresses are needed?

In a block with n positions a child can use any k of them, in increasing
order. Number the choices recursively. Rows containing zero come first.
All other rows follow them. Each recursive step removes the first
position. The number of available codes is exactly the binomial
coefficient, including the empty and impossible cases.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.PlacementCode

def Valid (n k : Nat) (xs : List Nat) :=
  xs.length = k ∧ xs.Pairwise (· < ·) ∧ ∀ x ∈ xs, x < n

variable {n k r : Nat} {xs : List Nat}

def lift (xs : List Nat) := xs.map Nat.succ

def lower (xs : List Nat) := xs.map Nat.pred

theorem down (xs : List Nat) : lower (lift xs) = xs := by
  simp [lower,lift,List.map_map,Function.comp_def]

theorem skips (xs : List Nat) : (lift xs).head? ≠ some 0 := by
  cases xs <;> simp [lift]

theorem Valid.lifted (ok : Valid n k xs) : Valid (n+1) k (lift xs) := by
  simpa [Valid,lift,List.pairwise_map] using ok

theorem Valid.first (ok : Valid n k xs) : Valid (n+1) (k+1) (0 :: lift xs) := by
  obtain ⟨len,ord,small⟩ := ok.lifted
  refine ⟨by simp [len],List.pairwise_cons.mpr ⟨?_,ord⟩,?_⟩
  · simp [lift]
  · simpa using small

theorem Valid.lowered (ok : Valid (n+1) k xs) (pos : ∀ i ∈ xs, 0 < i) :
    Valid n k (lower xs) ∧ lift (lower xs) = xs := by
  obtain ⟨size,ord,inside⟩ := ok
  refine ⟨⟨by simp [lower,size],?_,?_⟩,?_⟩
  · rw [lower,List.pairwise_map]
    exact ord.imp_of_mem fun {a b} ha hb ab => by
      have := pos a ha
      simp only [Nat.pred_eq_sub_one]; omega
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    have := pos i hi
    have := inside i hi
    rw [Nat.pred_eq_sub_one]; omega
  · rw [lift,lower,List.map_map]
    exact List.map_congr_left (g := id) (fun i hi => Nat.succ_pred_eq_of_pos (pos i hi))
      |>.trans (List.map_id _)

theorem Valid.split (ok : Valid (n+1) (k+1) xs) :
    (∃ ys, Valid n k ys ∧ xs = 0 :: lift ys) ∨
    (∃ ys, Valid n (k+1) ys ∧ xs = lift ys) := by
  by_cases zero : 0 ∈ xs
  · cases xs with
    | nil => contradiction
    | cons x tail =>
      obtain ⟨len,ord,inside⟩ := ok
      obtain ⟨before,rest⟩ := List.pairwise_cons.mp ord
      have eq : x = 0 := by
        rcases List.mem_cons.mp zero with h|h
        · exact h.symm
        · have := before _ h; omega
      subst x
      have valid : Valid (n+1) k tail :=
        ⟨Nat.succ.inj len,rest,fun i hi => inside i (List.mem_cons_of_mem _ hi)⟩
      obtain ⟨a,b⟩ := valid.lowered before
      exact .inl ⟨_,a,congrArg (List.cons 0) b.symm⟩
  · have pos : ∀ i ∈ xs, 0 < i := by
      intro i hi
      exact Nat.pos_of_ne_zero (fun e => zero (e ▸ hi))
    obtain ⟨a,b⟩ := ok.lowered pos
    exact .inr ⟨_,a,b.symm⟩

def encode : Nat → Nat → List Nat → Nat
  | 0, _, _ => 0
  | _+1, 0, _ => 0
  | n+1, k+1, xs =>
    if xs.head? = some 0 then encode n k (lower xs.tail)
    else n.choose k + encode n (k+1) (lower xs)

def decode : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | _+1, 0, _ => []
  | n+1, k+1, r =>
    if r < n.choose k then 0 :: lift (decode n k r)
    else lift (decode n (k+1) (r - n.choose k))

theorem with_first (n k : Nat) (xs : List Nat) :
    encode (n+1) (k+1) (0 :: lift xs) = encode n k xs := by
  rw [encode]; simp only [List.head?_cons,↓reduceIte,List.tail_cons,down]

theorem without_first (n k : Nat) (xs : List Nat) :
    encode (n+1) (k+1) (lift xs) = n.choose k + encode n (k+1) xs := by
  rw [encode,ite_eq_right (skips _),down]

theorem recover (ok : Valid n k xs) :
    encode n k xs < n.choose k ∧ decode n k (encode n k xs) = xs := by
  induction n generalizing k xs with
  | zero =>
    have empty : xs = [] := by
      cases xs with
      | nil => rfl
      | cons x tail => exact False.elim (Nat.not_lt_zero _ (ok.2.2 x List.mem_cons_self))
    subst xs
    obtain rfl := ok.1.symm
    decide
  | succ n ih =>
    cases k with
    | zero =>
      have empty := List.length_eq_zero_iff.mp ok.1
      subst xs
      exact ⟨by simp [encode],rfl⟩
    | succ k =>
      rw [Nat.choose_succ_succ']
      rcases ok.split with ⟨ys,hy,rfl⟩|⟨ys,hy,rfl⟩
      · obtain ⟨bound,back⟩ := ih hy
        rw [with_first,decode,ite_eq_left bound,back]
        exact ⟨by omega,rfl⟩
      · obtain ⟨bound,back⟩ := ih hy
        rw [without_first,decode,ite_eq_right (by omega),Nat.add_sub_cancel_left,back]
        exact ⟨by omega,rfl⟩

theorem fill (bound : r < n.choose k) :
    Valid n k (decode n k r) ∧ encode n k (decode n k r) = r := by
  induction n generalizing k r with
  | zero =>
    cases k with
    | zero => simp [Valid,encode,decode,show r = 0 from Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ bound)]
    | succ k => exact False.elim (Nat.not_lt_zero _ bound)
  | succ n ih =>
    cases k with
    | zero =>
      rw [Nat.choose_zero_right] at bound
      simp [Valid,encode,decode,show r = 0 by omega]
    | succ k =>
      rw [Nat.choose_succ_succ'] at bound
      rw [decode]
      split
      next h =>
        obtain ⟨ok,same⟩ := ih h
        rw [with_first,same]
        exact ⟨ok.first,rfl⟩
      next h =>
        obtain ⟨ok,same⟩ := ih (k := k+1) (r := r - n.choose k) (by omega)
        rw [without_first,same]
        exact ⟨ok.lifted,by omega⟩

theorem least {Label : Type} [Fintype Label] (name : List Nat → Label)
    (faithful : ∀ a b, Valid n k a → Valid n k b → name a = name b → a = b) :
    n.choose k ≤ Fintype.card Label := by
  let assign := fun i : Fin (n.choose k) => name (decode n k i.val)
  have one : Function.Injective assign := by
    intro i j eq
    obtain ⟨left,l⟩ := fill i.isLt
    obtain ⟨right,r⟩ := fill j.isLt
    exact Fin.ext (l.symm.trans ((congrArg (encode n k) (faithful _ _ left right eq)).trans r))
  simpa using Fintype.card_le_of_injective assign one

theorem example_codes :
    decode 5 2 0 = [0,1] ∧ decode 5 2 9 = [3,4] ∧
    encode 5 2 [1,3] = 5 ∧ ¬ Valid 5 2 [3,1] := by
  unfold Valid
  decide +kernel

end Mettapedia.Machines.PlacementCode
