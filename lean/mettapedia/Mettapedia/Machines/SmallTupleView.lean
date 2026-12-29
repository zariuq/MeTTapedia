module

public import Mettapedia.Machines.ParentIndex

/-!
# An exact positive view for small tuples

A stable store can have many independent search structures. For short
expression keys a full entry fits in four unsigned words. A hit can
avoid reading the node and then its items. The location chosen for a
tuple can collide arbitrarily, even for keys of different lengths.

This view covers only ordinary tuples of live identifiers. Zero in the result column marks
an empty row. Zero in the key pads a tuple of fewer than three children.
A miss or an ineligible operand goes to the ordinary lookup. A cached
result does not keep any term alive.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.SmallTupleView

open ParentIndex

abbrev Word := Fin (2^32)
abbrev Request := List Nat
abbrev Read := Request → Option Nat

structure Key where
  x : Word
  y : Word
  z : Word
  deriving DecidableEq

structure Row where
  id : Word
  key : Key
  deriving DecidableEq

def vacant : Row := ⟨0,0,0,0⟩

/-- The upper half is available for other representations. -/
def ordinary (x : Nat) := decide (0 < x ∧ x < 2^31)

def word (x : Nat) : Word := ⟨x % (2^32), Nat.mod_lt _ (by decide)⟩

theorem word_exact {x : Nat} (h : ordinary x) : (word x).val = x := by
  have := (of_decide_eq_true h).2
  exact Nat.mod_eq_of_lt (by omega)

def code : Request → Option Key
  | [] => some ⟨0,0,0⟩
  | [x] => if ordinary x then some ⟨word x,0,0⟩ else none
  | [x,y] => if ordinary x && ordinary y then some ⟨word x,word y,0⟩ else none
  | [x,y,z] => if ordinary x && ordinary y && ordinary z then some ⟨word x,word y,word z⟩ else none
  | _ => none

def expand (k : Key) : Request :=
  if k.x = 0 then [] else if k.y = 0 then [k.x.val] else
  if k.z = 0 then [k.x.val,k.y.val] else [k.x.val,k.y.val,k.z.val]

theorem bound {x : Nat} (h : ordinary x) : word x ≠ 0 := by
  intro zero
  have invalid : x = 0 := (word_exact h).symm.trans (congrArg Fin.val zero)
  exact Nat.ne_of_gt (of_decide_eq_true h).1 invalid

theorem decode {k : Request} {u : Key} (made : code k = some u) : expand u = k := by
  match k with
  | [] =>
    cases made
    simp [expand]
  | [x] =>
    rw [code] at made
    split at made
    · rename_i ok
      cases made
      simp [expand,bound ok,word_exact ok]
    · contradiction
  | [x,y] =>
    rw [code] at made
    split at made
    · rename_i ok
      cases made
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
      simp [expand,bound a,bound b,word_exact a,word_exact b]
    · contradiction
  | [x,y,z] =>
    rw [code] at made
    split at made
    · rename_i ok
      cases made
      obtain ⟨ab,c⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ab
      simp [expand,bound a,bound b,bound c,word_exact a,word_exact b,word_exact c]
    · contradiction
  | _ :: _ :: _ :: _ :: _ => cases made

/-- Exactly the eligible inputs. In particular a zero child cannot be
silently discarded as padding. -/
theorem eligible (xs : Request) :
    (code xs).isSome = true ↔ xs.length ≤ 3 ∧ ∀ x ∈ xs, ordinary x = true := by
  match xs with
  | [] => simp [code]
  | [_] | [_,_] | [_,_,_] => simp [code,and_assoc]
  | _ :: _ :: _ :: _ :: _ => simp [code]

theorem injective {a b : Request} {k : Key} (left : code a = some k) (right : code b = some k) :
    a = b := (decode left).symm.trans (decode right)

universe u
variable {Slot : Type u}
abbrev Bank (Slot : Type u) := Slot → Row

variable (home : Key → Slot) (read : Read) (bank : Bank Slot)

/-- Different placements, sizes and collision policies cannot change a
positive answer if it is still the answer of the live store. -/
def probe (xs : Request) : Option Nat := do
  let k ← code xs
  let row := bank (home k)
  if row.id = 0 ∨ row.key ≠ k then none else some row.id.val

def prefer (xs : Request) : Option Nat := (probe home bank xs).or (read xs)

/-- Only rows that can answer a question need to be current. This
also allows gradually changing the placement of a table. -/
def Current : Prop :=
  ∀ k, code (expand k) = some k →
    let row := bank (home k)
    row.id ≠ 0 → row.key = k → read (expand k) = some row.id.val

theorem accurate (valid : Current home read bank) {xs : Request} {v : Nat}
    (hit : probe home bank xs = some v) : read xs = some v := by
  unfold probe at hit
  cases stored : code xs with
  | none => rw [stored] at hit; contradiction
  | some k =>
    rw [stored] at hit
    simp only [Option.bind_eq_bind,Option.bind_some] at hit
    split at hit
    · contradiction
    · rename_i ok
      cases hit
      have decodeKey := decode stored
      subst xs
      exact valid k stored (fun h => ok (.inl h)) (not_not.mp (fun h => ok (.inr h)))

theorem exact_iff : prefer home read bank = read ↔ Current home read bank := by
  constructor
  · intro same k active row used matching
    have result := congrFun same (expand k)
    simp only [prefer,probe,active,Option.bind_eq_bind,Option.bind_some] at result
    change (if row.id = 0 ∨ row.key ≠ k then none else some row.id.val).or _ = _ at result
    rw [ite_eq_right (by simp [used,matching])] at result
    exact result.symm
  · intro good
    funext xs
    unfold prefer
    cases hit : probe home bank xs with
    | none => rfl
    | some v => exact (accurate home read bank good hit).symm

theorem empty : Current home read (fun _ => vacant) := by
  intro _ _ _ used
  exact (used rfl).elim

variable [DecidableEq Slot]

def remember (xs : Request) (v : Nat) : Bank Slot :=
  match code xs with
  | none => bank
  | some k =>
      if ordinary v then Function.update bank (home k) ⟨word v,k⟩ else bank

theorem remember_exact (valid : Current home read bank) {xs : Request} {v : Nat}
    (returned : read xs = some v) : Current home read (remember home bank xs v) := by
  unfold remember
  cases shape : code xs with
  | none => exact valid
  | some k =>
    dsimp only
    by_cases inRange : ordinary v = true
    · rw [ite_eq_left inRange]
      intro q active
      by_cases clash : home q = home k
      · rw [clash,Function.update_self]
        intro row _ matching
        change k = q at matching
        change read (expand q) = some (word v).val
        rw [← matching,decode shape,word_exact inRange,returned]
      · rw [Function.update_of_ne clash]
        exact valid q active
    · rw [ite_eq_right inRange]
      exact valid

/-- Write only after successful interning. A failure and a miss
leave all earlier results in place. -/
def note (xs : Request) : Bank Slot :=
  match read xs with
  | none => bank
  | some v => remember home bank xs v

theorem note_exact (valid : Current home read bank) (xs : Request) :
    Current home read (note home read bank xs) := by
  unfold note
  cases found : read xs with
  | none => exact valid
  | some v => exact remember_exact home read bank valid found

theorem hit_after {xs : Request} {v : Nat} {k : Key} (found : read xs = some v)
    (allowed : ordinary v) (eligible : code xs = some k) :
    probe home (note home read bank xs) xs = some v := by
  simp [probe,note,found,remember,eligible,allowed,bound allowed,word_exact allowed]

/-- At the same address the last key displaces its predecessor,
including when they agree in their first two components. -/
theorem displaced {xs ys : Request} {a b : Key} {v : Nat} (x : code xs = some a)
    (y : code ys = some b) (same : home a = home b) (different : xs ≠ ys)
    (found : read ys = some v) (allowed : ordinary v) :
    probe home (note home read bank ys) xs = none := by
  have neq : b ≠ a := by
    rintro rfl
    exact different (injective x y)
  simp [probe,note,found,remember,x,y,allowed,same,neq]

omit [DecidableEq Slot] in
theorem parent_exact {S : Type} (route : Request → Option S) (t : Index Request Nat S)
    (valid : Current home (lookup route t) bank) :
    Accurately route t (probe home bank) := fun _ _ h => accurate home _ _ valid h

omit [DecidableEq Slot] in
theorem current_iff :
    Current home read bank ↔ ∀ xs v, probe home bank xs = some v → read xs = some v := by
  refine ⟨fun h _ _ => accurate home read bank h,fun h => ?_⟩
  apply (exact_iff home read bank).mp
  funext xs
  unfold prefer
  cases found : probe home bank xs with
  | none => rfl
  | some v => exact (h _ _ found).symm

section Lifetime
omit [DecidableEq Slot]

def retain (keep : Nat → Bool) (t : Bank Slot) : Bank Slot :=
  fun i => if keep (t i).id.val then t i else vacant

theorem retained (keep : Nat → Bool) (xs : Request) :
    probe home (retain keep bank) xs = (probe home bank xs).filter keep := by
  unfold probe
  cases code xs with
  | none => rfl
  | some k =>
    by_cases kept : keep (bank (home k)).id.val = true
    · simp [retain,kept]
      split <;> simp [Option.filter_some,kept]
    · simp [retain,kept,vacant]
      split <;> simp [Option.filter_some,kept]

/-- Exactly the old hits one can still use. The rest of the table and
even other keys sharing a slot can change without invalidation. -/
theorem reuse_iff (after : Read) (keep : Nat → Bool) :
    Current home after (retain keep bank) ↔
      ∀ xs v, probe home bank xs = some v → keep v = true → after xs = some v := by
  rw [current_iff]
  constructor
  · intro h xs v hit kept
    exact h xs v (by rw [retained,hit]; simp [kept])
  · intro h xs v hit
    rw [retained,Option.filter_eq_some_iff] at hit
    exact h xs v hit.1 hit.2

/-- The identifiers may move in memory. All that matters is the
preservation of the binding for every live result. -/
def Preserved (after : Read) (keep : Nat → Bool) : Prop :=
  ∀ xs v, read xs = some v → keep v = true → after xs = some v

theorem preserve {keep : Nat → Bool} {after : Read} (valid : Current home read bank)
    (live : Preserved read after keep) : Current home after (retain keep bank) := by
  apply (reuse_iff home bank after keep).mpr
  exact fun xs v hit => live _ _ (accurate home read bank valid hit)

/-- A store extension that keeps every old answer may reuse the whole
view without even sweeping the slots. -/
theorem extends_store {after : Read} (valid : Current home read bank)
    (live : ∀ xs v, read xs = some v → after xs = some v) : Current home after bank := by
  rw [current_iff]
  exact fun xs v hit => live _ _ (accurate home read bank valid hit)

def overlay (base localStore : Read) : Read := fun xs => (base xs).or (localStore xs)

theorem base_subset (base localStore : Read) (valid : Current home base bank) :
    Current home (overlay base localStore) bank := by
  apply extends_store home base bank valid
  intro xs v h
  rw [overlay,h]
  rfl

/-- A result below the cut cannot have come from the old working
region. This is a property of the returned name, even if *every*
operand came from the frozen prefix. -/
theorem reset {base working : Read} (cut : Nat) (later : Read)
    (localIds : ∀ xs id, working xs = some id → cut ≤ id)
    (valid : Current home (overlay base working) bank) :
    Current home (overlay base later) (retain (fun id => decide (id < cut)) bank) := by
  apply preserve home _ bank valid
  intro xs id previous keep
  have lt := of_decide_eq_true keep
  unfold overlay at previous ⊢
  cases row : base xs with
  | none =>
    rw [row] at previous
    exact (Nat.not_le_of_lt lt (localIds xs id previous)).elim
  | some v =>
    rw [row] at previous
    exact previous
end Lifetime

section Primary
variable {S : Type} [DecidableEq S] (route : Request → Option S) (t : Index Request Nat S)
  {xs : Request} {id : Nat}

/-- A successful allocation in either the primary or overflow part
of the parent index can populate the view at the same time. -/
theorem insert_fresh (valid : Current home (lookup route t) bank)
    (miss : lookup route t xs = none) (v : Nat) :
    Current home (lookup route (put route t xs v)) (remember home bank xs v) := by
  apply remember_exact
  · apply extends_store home (lookup route t) bank valid
    intro k address hit
    rw [lookup_put]
    split
    · next eq => cases miss.symm.trans (eq.symm ▸ hit)
    · exact hit
  · rw [lookup_put,ite_eq_left rfl]

omit [DecidableEq Slot] in
theorem evict (valid : Current home (lookup route t) bank)
    (old : lookup route t xs = some id) :
    Current home (lookup route (remove route t xs)) (retain (fun v => decide (v ≠ id)) bank) := by
  apply preserve home _ bank valid
  intro k v seen keep
  have neq : v ≠ id := of_decide_eq_true keep
  rw [lookup_remove]
  split
  · next same =>
    subst k
    exact (neq (Option.some.inj (seen.symm.trans old))).elim
  · exact seen

omit [DecidableEq Slot] [DecidableEq S] in
theorem skip_unused (valid : Current home (lookup route t) bank)
    (good : Sound route t) (vacancy : Vacant route t xs) :
    probe home bank xs = none :=
  ParentIndex.skip route t good (parent_exact home bank route t valid) vacancy
end Primary

/-- Count only work that actually differs. An answered hit saves the
old lookup chain. Every probe has a price, and maintaining the view may
have a separate price on misses, resets and collections. -/
structure Work where
  hits : Nat
  misses : Nat
  savedPerHit : Nat
  probeCost : Nat
  maintenance : Nat

def Work.wins (w : Work) :=
  (w.hits + w.misses) * w.probeCost + w.maintenance < w.hits * w.savedPerHit

theorem break_even (w : Work) :
    w.wins ↔ w.misses * w.probeCost + w.maintenance < w.hits * (w.savedPerHit - w.probeCost) := by
  rw [Work.wins,Nat.add_mul,Nat.mul_sub]
  omega

namespace Examples

def onePlace (_ : Key) := (0 : Fin 1)
def frozen : Read
  | [1,2] => some 3
  | _ => none
def localOne : Read
  | [1,2,3] => some 4
  | _ => none
def localTwo : Read
  | [1,2,3] => some 6
  | [2,2,2] => some 4
  | _ => none
def pairHere := note onePlace frozen (fun _ => vacant) [1,2]
def tripleHere := note onePlace (overlay frozen localOne) pairHere [1,2,3]

theorem collision :
    probe onePlace tripleHere [1,2,3] = some 4 ∧
    probe onePlace tripleHere [1,2] = none ∧
    prefer onePlace (overlay frozen localOne) tripleHere [1,2] = some 3 := by decide

/-- Resetting a private region can reuse an identifier even when all
the original arguments are still frozen. -/
theorem changed_overlay :
    (∀ i ∈ ([1,2,3] : Request), i < 4) ∧
    prefer onePlace (overlay frozen localTwo) tripleHere [1,2,3] = some 4 ∧
    overlay frozen localTwo [1,2,3] = some 6 ∧
    prefer onePlace (overlay frozen localTwo) (retain (fun id => decide (id < 4)) tripleHere)
      [1,2,3] = some 6 := by decide

theorem special :
    code [1,2,0] = none ∧ code [1,2,2^31] = none ∧
    code [0] = none ∧ code [1,0] = none ∧ code [1,2,3,4] = none ∧
    probe onePlace pairHere [1,2] = some 3 := by decide

def shortRead : Read
  | [] => some 1
  | [1] => some 2
  | _ => none

/-- A vacant row and a present nullary expression share the same key.
Their result identifiers separate them. -/
theorem arities :
    let emptyBank := fun _ => vacant
    let nilHere := note onePlace shortRead emptyBank []
    let singleHere := note onePlace shortRead nilHere [1]
    probe onePlace emptyBank [] = none ∧ probe onePlace nilHere [] = some 1 ∧
    probe onePlace nilHere [1] = none ∧ probe onePlace singleHere [] = none ∧
    probe onePlace singleHere [1] = some 2 ∧ probe onePlace singleHere [1,0] = none := by decide

theorem pays : Work.wins ⟨7,3,3,1,1⟩ ∧ ¬Work.wins ⟨3,7,3,1,1⟩ := by
  simp [Work.wins]

end Examples

/-- The unified table also contains nonexpressions. Its length
means bytes for a string, and a scalar has no items. The packed
first child only has its prescribed meaning in a tuple. -/
inductive Object
  | scalar (value : Nat)
  | bytes (value : List Nat)
  | expression (xs : Request)
  deriving DecidableEq

def tuple : Object → Option Request
  | .expression xs => some xs
  | _ => none

/-- Only the expression branch consults child memory. -/
def matchesTuple (width weak : Nat) (query : Request) : Object → Bool
  | .expression xs => ParentIndex.compare width
      (ParentIndex.word width (xs.headD 0) weak) xs query
  | _ => false

theorem matches_exact {width weak : Nat} (fits : weak < 2^width)
    (query : Request) (o : Object) : matchesTuple width weak query o ↔ tuple o = some query := by
  cases o with
  | scalar | bytes => simp [matchesTuple,tuple]
  | expression xs => exact (compare_iff width weak fits xs query).trans (by simp [tuple])

/-- Collision policy and insertion order of other kinds are arbitrary. -/
theorem first_match {width weak : Nat} (fits : weak < 2^width)
    (query : Request) (rows : List Object) :
    rows.find? (matchesTuple width weak query) =
      rows.find? (fun o => decide (tuple o = some query)) := by
  congr 1
  funext o
  exact Bool.eq_iff_iff.mpr ((matches_exact fits query o).trans decide_eq_true_iff.symm)

theorem mixed :
    ParentIndex.compare 32 7 [] [] = true ∧
    ([Object.scalar 7,.bytes [],.expression []].find? (matchesTuple 32 0 [])) =
      some (.expression []) := by decide

end Mettapedia.Machines.SmallTupleView
