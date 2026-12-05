import Std
namespace Received
universe transfer_u
set_option inductive.autoPromoteIndices false
set_option linter.unusedVariables false
noncomputable section
def plusL : Nat → Nat → Nat
 | 0,n => n
 | n+1,m => Nat.succ (plusL n m)
inductive VecT (A : Type) : Nat → Type where
 | vnil : VecT A 0
 | vcons (n : Nat) : A → VecT A n → VecT A (n+1)
def transferIff (P Q : Prop) := (P → Q) ∧ (Q → P)
def transferMem (A : Type) (x : A) : List A → Prop
 | [] => False
 | h :: t => h = x ∨ transferMem A x t
def transferIncl (A : Type) (l r : List A) := ∀ x, transferMem A x l → transferMem A x r
def transferEqb (x : Nat) : Nat → Bool :=
  Nat.rec (fun y => Nat.casesOn y true (fun _ => false))
    (fun _ ih y => Nat.casesOn y false ih) x
def transferBImp : Bool → Bool → Bool
 | true,b => b
 | false,_ => true
theorem transferRewriteRight (A : Type) (x : A) (P : A → Prop) (p : P x) (y : A) (e : y=x) : P y := e.symm ▸ p
def transferMap (A B : Type) (f : A → B) : List A → List B := List.map f
def transferLen (A : Type) : List A → Nat := List.length
def mulLeft : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,m => plusL m (mulLeft n m)
inductive ChoiceData (P Q : Prop) : Type where
 | left : P → ChoiceData P Q
 | right : Q → ChoiceData P Q
def casesCoqBool {M : Bool → Sort u} (b : Bool) (t : M true) (f : M false) : M b := @Bool.casesOn M b f t
def foldCoqBool {M : Bool → Sort u} (t : M true) (f : M false) (b : Bool) : M b := @Bool.rec M f t b
def casesCoqOpt (A : Type) (M : Option A → Sort u) (o : Option A) (t : ∀ a, M (some a)) (f : M none) : M o := @Option.casesOn A M o f t
def foldCoqOpt (A : Type) (M : Option A → Sort u) (t : ∀ a, M (some a)) (f : M none) (o : Option A) : M o := @Option.rec A M f t o
end

def transferLeb : Nat → Nat → Bool
  | 0, _ => true
  | _+1, 0 => false
  | n+1, m+1 => transferLeb n m
def transferAll (A : Type) (p : A → Bool) : List A → Bool
  | [] => true
  | h :: t => p h && transferAll A p t
def transferFold (A B : Type) (f : B → A → A) (z : A) : List B → A
  | [] => z
  | h :: t => f h (transferFold A B f z t)
theorem transferEqbRefl (x : Nat) : transferEqb x x = true :=
  Nat.rec rfl (fun _ ih => ih) x
private theorem eqbTrue (x : Nat) : ∀ y, transferEqb x y = true → x = y := by
  induction x with
  | zero => intro y; cases y with
            | zero => intro _; rfl
            | succ n => intro e; contradiction
  | succ x ih => intro y; cases y with
                 | zero => intro e; contradiction
                 | succ y => intro e; exact congrArg Nat.succ (ih y e)
theorem transferEqbEq (x y : Nat) : transferIff (transferEqb x y = true) (x = y) :=
  ⟨eqbTrue x y, fun h => h ▸ transferEqbRefl x⟩
theorem transferEqbNe (x y : Nat) : transferIff (transferEqb x y = false) (x ≠ y) := by
  constructor
  · intro h eq; cases eq
    exact Bool.noConfusion (h.symm.trans (transferEqbRefl x))
  · intro ne; cases h : transferEqb x y with
    | false => rfl
    | true => exact (ne (eqbTrue x y h)).elim
theorem transferOrFalse (x y : Bool) : transferIff ((x || y)=false) (x=false ∧ y=false) := by
  constructor
  · cases x <;> cases y <;> intro h <;> first | exact ⟨rfl,rfl⟩ | contradiction
  · intro ⟨hx,hy⟩; cases hx; cases hy; rfl
theorem transferMemberAppend (A : Type) (l r : List A) (x : A) :
    transferMem A x l ∨ transferMem A x r → transferMem A x (l ++ r) := by
  induction l with
  | nil => exact fun h => h.elim False.elim id
  | cons a t ih =>
    intro h
    cases h with
    | inl p => exact p.elim Or.inl (fun ht => Or.inr (ih (Or.inl ht)))
    | inr hr => exact Or.inr (ih (Or.inr hr))
theorem transferAndInd (P Q R : Prop) (f : P → Q → R) (h : P ∧ Q) : R := f h.1 h.2
theorem transferOrInd (P Q R : Prop) (l : P → R) (r : Q → R) (h : P ∨ Q) : R := h.elim l r
def ifBit (A : Type) (b : Bool) (x y : A) := if b then x else y
theorem transferInclLeft (A : Type) (l m n : List A) (h : transferIncl A l n) :
    transferIncl A l (n ++ m) := fun x hx => transferMemberAppend A n m x (Or.inl (h x hx))
theorem transferInclRight (A : Type) (l m n : List A) (h : transferIncl A l n) :
    transferIncl A l (m ++ n) := fun x hx => transferMemberAppend A m n x (Or.inr (h x hx))
theorem transferInclRefl (A : Type) (l : List A) : transferIncl A l l := fun _ h => h
theorem transferInMap (A B : Type) (f : A → B) (xs : List A) (y : B) :
  transferIff (transferMem B y (transferMap A B f xs)) (∃ x, f x = y ∧ transferMem A x xs) := by
  induction xs with
  | nil => exact ⟨False.elim, fun ⟨_,_,h⟩ => h.elim⟩
  | cons a xs ih =>
    constructor
    · intro h
      cases h with
      | inl e => exact ⟨a,e,Or.inl rfl⟩
      | inr rest => obtain ⟨x,e,mem⟩ := ih.1 rest; exact ⟨x,e,Or.inr mem⟩
    · intro ⟨x,e,mem⟩
      cases mem with
      | inl hx => exact Or.inl (hx.symm ▸ e)
      | inr hx => exact Or.inr (ih.2 ⟨x,e,hx⟩)
theorem transferIffImpl (P Q : Prop) (h : transferIff P Q) : P → Q := h.1
theorem transferStrongInd (n : Nat) (P : Nat → Prop)
    (step : ∀ k, (∀ m, m < k → P m) → P k) : P n := Nat.strongRecOn n step
theorem transferInMapPoint (A B : Type) (f : A → B) (xs : List A) (x : A) (h : transferMem A x xs) :
    transferMem B (f x) (transferMap A B f xs) := (transferInMap A B f xs (f x)).2 ⟨x,rfl,h⟩
private theorem AndTrue (x y : Bool) : (x && y) = true → x=true ∧ y=true := by
  cases x <;> cases y <;> intro h <;> first | exact ⟨rfl,rfl⟩ | contradiction
private theorem makeAndTrue {x y : Bool} (hx : x=true) (hy : y=true) : (x && y)=true := by
  cases hx; cases hy; rfl
theorem transferAllSpec (A : Type) (f : A → Bool) (l : List A) :
    transferIff (transferAll A f l = true) (∀ x, transferMem A x l → f x = true) := by
  induction l with
  | nil => exact ⟨fun _ _ h => h.elim, fun _ => rfl⟩
  | cons a xs ih =>
    change transferIff ((f a && transferAll A f xs) = true) _
    constructor
    · intro h x mem
      obtain ⟨head,tail⟩ := AndTrue _ _ h
      cases mem with
      | inl e => exact e ▸ head
      | inr hx => exact ih.1 tail x hx
    · intro h
      exact makeAndTrue (h a (Or.inl rfl)) (ih.2 (fun x hx => h x (Or.inr hx)))

theorem transferMapAppend (A B : Type) (f : A → B) (xs ys : List A) :
    transferMap A B f (xs ++ ys) = transferMap A B f xs ++ transferMap A B f ys :=
  by
    induction xs with
    | nil => rfl
    | cons x xs ih => exact congrArg (List.cons (f x)) ih

theorem transferIffBack (P Q : Prop) (h : transferIff P Q) : Q → P := h.2

abbrev ChoiceEq (A : Type) := ∀ x y : A, ChoiceData (x = y) (x ≠ y)

def transferMemDec (A : Type) (dec : ChoiceEq A) (x : A) :
    (l : List A) → Decidable (transferMem A x l)
  | [] => .isFalse id
  | a :: xs =>
    match dec a x, transferMemDec A dec x xs with
    | .left e, _ => .isTrue (Or.inl e)
    | _, .isTrue h => .isTrue (Or.inr h)
    | .right ne, .isFalse nh => .isFalse (Or.elim · ne nh)

def transferNodup (A : Type) (dec : ChoiceEq A) : List A → List A
  | [] => []
  | a :: xs =>
    letI := transferMemDec A dec a xs
    if transferMem A a xs then transferNodup A dec xs else a :: transferNodup A dec xs

theorem transferNodupMem (A : Type) (dec : ChoiceEq A) (l : List A) (x : A) :
    transferIff (transferMem A x (transferNodup A dec l)) (transferMem A x l) := by
  induction l with
  | nil => exact ⟨id,id⟩
  | cons a xs ih =>
    unfold transferNodup
    split <;> rename_i h
    · exact ⟨(fun hx => Or.inr (ih.1 hx)), fun hx => ih.2 (hx.elim (fun e => e ▸ h) id)⟩
    · exact ⟨fun hx => hx.elim Or.inl (fun h => Or.inr (ih.1 h)),
             fun hx => hx.elim Or.inl (fun h => Or.inr (ih.2 h))⟩

theorem transferNodupInd (A : Type) (dec : ChoiceEq A) (P : List A → Prop)
    (nilCase : P []) (consCase : ∀ a xs, ¬ transferMem A a xs → P xs → P (a :: xs))
    (l : List A) : P (transferNodup A dec l) := by
  induction l with
  | nil => exact nilCase
  | cons a xs ih =>
    unfold transferNodup
    split <;> rename_i h
    · exact ih
    · exact consCase a _ (fun hx => h ((transferNodupMem A dec xs a).1 hx)) ih

def transferNatDec (a b : Nat) : ChoiceData (a = b) (a ≠ b) :=
  if h : a = b then .left h else .right h
