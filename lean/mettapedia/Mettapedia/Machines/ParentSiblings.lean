module

public import Mettapedia.Machines.ParentIndex

/-!
# When a weak parent can be cleared without looking for a sibling

A direct parent can die before another parent recorded only in the
overflow table. A bit at the selected child records that a search of
the table may be needed. It can remain set for too long. Clearing it
too early loses the identity of a surviving term.

The representation is parametric in keys, identifiers and the choice
of a writable child. Both collection and an arbitrary sequence of
edits act on the map visible to a client. No inspection of the
other parents is needed to decide the new state of a child.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ParentIndex.Siblings

universe u v w

variable {K : Type u} {V : Type v} {S : Type w}
  (route : K → Option S) (t : Index K V S) (flag : S → Bool)

/-- An occupied child and the overflow directory never both supply
a value for its key. This matters when one copy would be collected. -/
def Separate : Prop :=
  ∀ i k v, t.child i = .occupied k v → route k = some i ∧ t.overflow k = none

/-- Only one direction is required. Unrouted rows have no bit. -/
def Covers : Prop :=
  ∀ k i v, route k = some i → t.overflow k = some v → flag i = true

structure Valid : Prop where
  sound : Sound route t
  separate : Separate route t
  covers : Covers route t flag

theorem initial : Valid route (empty : Index K V S) (fun _ => false) where
  sound := empty_sound route
  separate := by intro i k v h; cases h
  covers := by intro k i v _ h; cases h

variable [DecidableEq K] [DecidableEq S]

def mark (k : K) : S → Bool :=
  match route k with
  | none => flag
  | some i =>
    match t.child i with
    | .unused => flag
    | .occupied q _ => if q = k then flag else Function.update flag i true
    | .tombstone => Function.update flag i true

theorem monotone (k : K) {i : S} (old : flag i = true) : mark route t flag k i = true := by
  have marked (j : S) : Function.update flag j true i = true := by
    by_cases eq : i = j <;> simp [eq,old]
  cases h : route k with
  | none => simpa [mark,h] using old
  | some j =>
    cases c : t.child j with
    | unused => simpa [mark,h,c] using old
    | tombstone => simpa [mark,h,c] using marked j
    | occupied q _ =>
      by_cases eq : q = k
      · simpa [mark,h,c,eq] using old
      · simpa [mark,h,c,eq] using marked j

theorem sibling (ok : Valid route t flag) {k : K} {i : S} (atSite : route k = some i) (v : V) :
    mark route t flag k i = (flag i || ((put route t k v).overflow k).isSome) := by
  cases h : t.child i with
  | unused => simp [mark,put,atSite,h,ok.sound k ⟨i,atSite,h⟩]
  | occupied q w =>
    by_cases same : q = k
    · subst q
      simp [mark,put,atSite,h,(ok.separate i k w h).2]
    · simp [mark,put,atSite,h,same]
  | tombstone => simp [mark,put,atSite,h]

theorem coverage_put (ok : Valid route t flag) (k : K) (v : V) :
    Covers route (put route t k v) (mark route t flag k) := by
  intro q i x here stored
  by_cases same : q = k
  · subst q
    rw [sibling route t flag ok here v,stored]
    simp
  apply monotone route t flag k
  apply ok.covers q i x here
  have stable : (put route t k v).overflow q = t.overflow q := by
    unfold put
    split
    · exact Function.update_of_ne same ..
    · split
      · rfl
      · exact Function.update_of_ne same ..
      · split
        · rfl
        · exact Function.update_of_ne same ..
  exact stable.symm.trans stored

theorem separate_put (ok : Valid route t flag) (k : K) (v : V) :
    Separate route (put route t k v) := by
  intro j q y present
  have store (absent : ∀ i w, t.child i ≠ .occupied k w) (old : t.child j = .occupied q y) :
      route q = some j ∧ Function.update t.overflow k (some v) q = none := by
    have ne : q ≠ k := fun eq => absent j y (eq ▸ old)
    rw [Function.update_of_ne ne]
    exact ok.separate j q y old
  have direct (i : S) (address : route k = some i) (clear : t.overflow k = none)
      (now : Function.update t.child i (.occupied k v) j = .occupied q y) :
      route q = some j ∧ t.overflow q = none := by
    by_cases eq : j = i
    · subst j
      rw [Function.update_self] at now
      cases now
      exact ⟨address,clear⟩
    rw [Function.update_of_ne eq] at now
    exact ok.separate j q y now
  cases entry : route k with
  | none =>
    simp only [put,entry] at present ⊢
    exact store (fun i w old => by have := (ok.separate i k w old).1; simp [entry] at this) present
  | some i =>
    have points {s w} (old : t.child s = .occupied k w) : s = i :=
      Option.some.inj ((ok.separate s k w old).1.symm.trans entry)
    cases h : t.child i with
    | unused =>
      simp only [put,entry,h] at present ⊢
      exact direct i entry (ok.sound _ ⟨i,entry,h⟩) present
    | tombstone =>
      simp only [put,entry,h] at present ⊢
      apply store _ present
      intro s w old
      rw [points old,h] at old
      contradiction
    | occupied a w =>
      by_cases eq : a = k
      · subst a
        simp only [put,entry,h,ite_true] at present ⊢
        exact direct i entry (ok.separate i k w h).2 present
      simp only [put,entry,h,ite_false,eq] at present ⊢
      apply store _ present
      intro s value old
      rw [points old,h] at old
      cases old
      contradiction

theorem Valid.put (ok : Valid route t flag) (k : K) (v : V) :
    Valid route (ParentIndex.put route t k v) (mark route t flag k) :=
  ⟨ok.sound.put _ _ _ _,separate_put route t flag ok k v,coverage_put route t flag ok k v⟩

theorem Valid.remove (ok : Valid route t flag) (k : K) :
    Valid route (ParentIndex.remove route t k) flag := by
  let next := ParentIndex.remove route t k
  have reduced (q : K) : next.overflow q = Function.update t.overflow k none q := by
    unfold next ParentIndex.remove
    split
    · rfl
    · split
      · split <;> rfl
      · rfl
  have previous (i : S) (q : K) (v : V) (here : next.child i = .occupied q v) :
      t.child i = .occupied q v := by
    cases h : route k with
    | none => simpa [next,ParentIndex.remove,h] using here
    | some j =>
      cases c : t.child j with
      | occupied l w =>
        by_cases hit : l = k
        · by_cases same : i = j
          · simp [next,ParentIndex.remove,h,c,hit,same] at here
          · simpa [next,ParentIndex.remove,h,c,hit,same] using here
        · simpa [next,ParentIndex.remove,h,c,hit] using here
      | _ => simpa [next,ParentIndex.remove,h,c] using here
  refine ⟨ok.sound.remove _ _ _,?_,?_⟩
  · intro i q v same
    obtain ⟨whereAt,clear⟩ := ok.separate i q v (previous i q v same)
    refine ⟨whereAt,?_⟩
    rw [reduced]
    by_cases eq : q = k <;> simp [eq,clear]
  · intro q i v atSite stored
    rw [reduced] at stored
    by_cases eq : q = k
    · simp [eq] at stored
    rw [Function.update_of_ne eq] at stored
    exact ok.covers q i v atSite stored

section Collect
omit [DecidableEq S]

def clear (bit : Bool) : Cell K V := if bit then .tombstone else .unused

def sweep (keep : V → Bool) (bit : Bool) : Cell K V → Cell K V
  | .unused => .unused
  | .tombstone => clear bit
  | .occupied q v => if keep v then .occupied q v else clear bit

/-- Apply the liveness test once per occurrence. A surviving
overflow entry never needs to be moved into the primary cell. -/
def collect (keep : V → Bool) : Index K V S where
  child i := sweep keep (flag i) (t.child i)
  overflow k := (t.overflow k).filter keep

variable (keep : V → Bool)

omit [DecidableEq K] in
theorem sweep_occupied {bit : Bool} (old : Cell K V) {k : K} {v : V} :
    sweep keep bit old = .occupied k v ↔ old = .occupied k v ∧ keep v := by
  cases old with
  | occupied q w =>
    cases h : keep w <;> cases bit <;> simp [sweep,clear,h] <;> grind
  | _ => cases bit <;> simp [sweep,clear]

/-- Equality of the underlying maps needs separation of the two
storage positions, regardless of the choice of hints. -/
theorem lookup_collect (separated : Separate route t) (k : K) :
    lookup route (collect t flag keep) k = (lookup route t k).filter keep := by
  cases h : route k with
  | none => simp [lookup,h,collect]
  | some i =>
    cases c : t.child i with
    | occupied q v =>
      have old := (separated i q v c).2
      by_cases eq : q = k
      · subst q
        cases hk : keep v <;> cases bit : flag i <;>
          simp [lookup,h,collect,sweep,c,bit,hk,clear,old,Option.filter_some]
      · cases hk : keep v <;> cases bit : flag i <;>
          simp [lookup,h,collect,sweep,c,bit,hk,clear,eq]
    | _ => cases bit : flag i <;> simp [lookup,h,collect,sweep,c,bit,clear]

/-- The bit is needed precisely when a live overflow key would be
hidden by clearing a cell whose direct answer has disappeared. -/
def Needed (keep : V → Bool) (flag : S → Bool) : Prop :=
  ∀ k i v, route k = some i → t.overflow k = some v → keep v = true →
    (∀ q w, t.child i = .occupied q w → keep w = false) → flag i = true

omit [DecidableEq K] in
theorem sound_iff (sound : Sound route t) :
    Sound route (collect t flag keep) ↔ Needed route t keep flag := by
  constructor
  · intro clean k i v chosen sibling kept dead
    by_contra absent
    have unused : sweep keep (flag i) (t.child i) = .unused := by
      cases h : t.child i with
      | unused => rfl
      | tombstone => simp [sweep,clear,absent]
      | occupied q w => simp [sweep,clear,dead q w h,absent]
    have no := clean k ⟨i,chosen,unused⟩
    simp [collect,sibling,Option.filter_some,kept] at no
  · rintro needed k ⟨i,chosen,vacant⟩
    change sweep keep (flag i) (t.child i) = .unused at vacant
    change (t.overflow k).filter keep = none
    cases h : t.overflow k with
    | none => rfl
    | some v =>
      cases kept : keep v with
      | false => simp [Option.filter_some,kept]
      | true =>
        have dead : ∀ q w, t.child i = .occupied q w → keep w = false := by
          intro q w row
          cases live : keep w
          · rfl
          · simp [sweep,row,live] at vacant
        have bit := needed k i v chosen h kept dead
        cases c : t.child i with
        | unused => cases (sound _ ⟨i,chosen,c⟩).symm.trans h
        | tombstone => simp [sweep,c,bit,clear] at vacant
        | occupied q w => simp [sweep,c,bit,clear,dead q w c] at vacant

omit [DecidableEq K] in
theorem valid_collect (ok : Valid route t flag) :
    Valid route (collect t flag keep) flag := by
  refine ⟨(sound_iff route t flag keep ok.sound).mpr ?_,?_,?_⟩
  · exact fun k i v here stored _ _ => ok.covers k i v here stored
  · intro i q x here
    have prior := (sweep_occupied keep (bit := flag i) (t.child i)).mp here
    obtain ⟨eligible,empty⟩ := ok.separate _ _ _ prior.1
    exact ⟨eligible,by simp [collect,empty]⟩
  · intro k i v chosen present
    exact ok.covers k i v chosen (Option.filter_eq_some_iff.mp present).1

end Collect

section Probe
omit [DecidableEq S]

/-- Search the directory only when required. An unused cell ends
the search before inspecting any overflow key. -/
def probe (k : K) : Option V :=
  match route k with
  | none => t.overflow k
  | some i =>
    match t.child i with
    | .unused => none
    | .tombstone => t.overflow k
    | .occupied q x => if q = k then some x else t.overflow k

theorem probe_iff :
    probe route t = lookup route t ↔ Sound route t := by
  constructor
  · rintro same k ⟨i,atSite,clear⟩
    simpa [probe,lookup,atSite,clear] using (congrFun same k).symm
  · intro sound
    funext k
    cases entry : route k with
    | none => simp [probe,lookup,entry]
    | some i =>
      cases c : t.child i with
      | unused => simp [probe,lookup,entry,c,sound k ⟨i,entry,c⟩]
      | _ => simp [probe,lookup,entry,c]

theorem exact_skip (keep : V → Bool) (sound : Sound route t) (different : Separate route t) :
    probe route (collect t flag keep) = (fun k => (lookup route t k).filter keep) ↔
      Needed route t keep flag := by
  have observed : lookup route (collect t flag keep) = fun k => (lookup route t k).filter keep :=
    funext (lookup_collect route t flag keep different)
  rw [← observed,probe_iff,sound_iff route t flag keep sound]

end Probe

/-- A client may edit keys and collect between any two requests. -/
inductive Operation (K : Type u) (V : Type v)
  | insert (key : K) (value : V)
  | delete (key : K)
  | retain (live : V → Bool)

abbrev State (K : Type u) (V : Type v) (S : Type w) := Index K V S × (S → Bool)

def perform (st : State K V S) : Operation K V → State K V S
  | .insert k v => (put route st.1 k v,mark route st.1 st.2 k)
  | .delete k => (remove route st.1 k,st.2)
  | .retain keep => (collect st.1 st.2 keep,st.2)

def meaning (m : K → Option V) : Operation K V → K → Option V
  | .insert k v => Function.update m k (some v)
  | .delete k => Function.update m k none
  | .retain keep => fun k => (m k).filter keep

theorem step (ok : Valid route t flag) (op : Operation K V) :
    let after := perform route (t,flag) op
    Valid route after.1 after.2 ∧ lookup route after.1 = meaning (lookup route t) op := by
  cases op with
  | insert k v =>
    refine ⟨Valid.put route t flag ok k v,?_⟩
    funext q
    simp [perform,meaning,lookup_put,Function.update_apply,eq_comm]
  | delete k =>
    refine ⟨Valid.remove route t flag ok k,?_⟩
    funext q
    simp [perform,meaning,lookup_remove,Function.update_apply,eq_comm]
  | retain keep =>
    exact ⟨valid_collect route t flag keep ok,funext (lookup_collect route t flag keep ok.separate)⟩

theorem sequence_ok (ok : Valid route t flag) (ops : List (Operation K V)) :
    let after := ops.foldl (perform route) (t,flag)
    Valid route after.1 after.2 ∧ probe route after.1 = ops.foldl meaning (lookup route t) := by
  induction ops generalizing t flag with
  | nil => exact ⟨ok,(probe_iff route t).mpr ok.sound⟩
  | cons op ops ih =>
    obtain ⟨valid,eq⟩ := step route t flag ok op
    have result := ih _ _ valid
    rw [eq] at result
    exact result

theorem program (ops : List (Operation K V)) :
    let after := ops.foldl (perform route) (empty,fun _ => false)
    probe route after.1 = ops.foldl meaning (fun _ => none) := by
  have result := (sequence_ok route _ _ (initial route) ops).2
  have vacant : lookup route (empty : Index K V S) = fun _ => none := by
    funext k
    cases h : route k <;> simp [lookup,h,empty]
  rw [vacant] at result
  exact result

section Layout

/-- A first child, a weak parent and the overflow hint still fit
in two words. The tag is outside the range of ordinary parent IDs. -/
def pack (first parent : Nat) (bit : Bool) : Nat :=
  word 32 first (word 31 bit.toNat parent)

theorem layout {first weak : Nat} (firstOk : first < 2^32) (weakOk : weak < 2^31) (bit : Bool) :
    pack first weak bit < 2^64 ∧
    pack first weak bit / 2^32 = first ∧
    pack first weak bit % 2^32 % 2^31 = weak ∧
    pack first weak bit % 2^32 / 2^31 = bit.toNat := by
  have fits : word 31 bit.toNat weak < 2^32 := by
    cases bit <;> simp [word] <;> omega
  unfold pack
  rw [label _ _ _ fits,parent _ _ _ fits,parent _ _ _ weakOk,label _ _ _ weakOk]
  refine ⟨?_,rfl,rfl,rfl⟩
  calc
    _ < first * 2^32 + 2^32 := Nat.add_lt_add_left fits _
    _ = (first + 1) * 2^32 := (Nat.succ_mul first _).symm
    _ ≤ 2^32 * 2^32 := Nat.mul_le_mul_right _ firstOk
    _ = 2^64 := by decide

theorem unmasked (x : Nat) : word 31 true.toNat x ≠ x := by
  simp [word]

end Layout

namespace Examples

def one (_ : Nat) : Option Nat := some 1
def direct : Index Nat Nat Nat := put one empty 2 3
def two : Index Nat Nat Nat := put one direct 4 5
def dropFirst (v : Nat) := decide (v ≠ 3)
def hints := mark one direct (fun _ => false) 4

theorem clearing :
    (collect direct (fun _ => false) dropFirst).child 1 = .unused ∧
    (collect two hints dropFirst).child 1 = .tombstone ∧
    probe one (collect two hints dropFirst) 4 = some 5 ∧
    probe one (collect two (fun _ => false) dropFirst) 4 = none := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem stale_hint :
    let next := collect two hints (fun _ => false)
    next.child 1 = .tombstone ∧ probe one next 4 = none ∧
    probe one (put one next 4 8) 4 = some 8 := by
  exact ⟨rfl,rfl,rfl⟩

/-- Even a correct bit cannot repair a hidden second value for the
same key. This is the reason for the separation invariant. -/
theorem shadow :
    let bad : Index Nat Nat Nat := { direct with overflow := fun _ => some 7 }
    lookup one bad 2 = some 3 ∧
    probe one (collect bad (fun _ => true) dropFirst) 2 = some 7 ∧
    (lookup one bad 2).filter dropFirst = none := by
  exact ⟨rfl,rfl,rfl⟩

end Examples

end Mettapedia.Machines.ParentIndex.Siblings
