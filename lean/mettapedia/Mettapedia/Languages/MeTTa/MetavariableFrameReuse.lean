module

public import Mettapedia.Languages.MeTTa.MetavariableFrame

/-!
# Opening a short frame in a long one

An activation presents names for its currently addressable slots. A
later extension can make an additional interval addressable. Reusing the
backing of a retired activation is safe if all newly visible slots start
empty. This condition includes presentation metadata such as name keys.
Giving the activation a fresh identity alone does not clear them.

The reference activation gets a clean table at every opening. The second
machine initializes only the initial interval and each subsequent growth.
Its cost counts cleared slots. A lower bound applies to in-place policies
which choose an interval to clear without examining its contents and use
neither generation tags nor an extra validity mask.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.MetavariableFrame.Reuse

universe u

variable {A : Type u}

structure Table (A : Type u) where
  names : Frame
  slot : ℕ → Option A

/-- Only in-range cells are visible as a metavariable environment. -/
def view (s : Table A) : FrameEnvOf A s.names := fun i => s.slot i.val

def Same (a b : Table A) : Prop :=
  a.names = b.names ∧ ∀ i < a.names.length, a.slot i = b.slot i

theorem same_names {a b : Table A} (agree : Same a b) :
    denote (view a) = denote (view b) := by
  obtain ⟨xs,f⟩ := a
  obtain ⟨ys,g⟩ := b
  obtain ⟨rfl,slots⟩ := agree
  exact congrArg (denote (φ := xs)) (funext fun i => slots i i.isLt)

/-- With distinct source names, every stale entry is observable by
asking for its name. -/
theorem named_iff {a b : Table A} (names : a.names = b.names) (unique : a.names.Nodup) :
    denote (view a) = denote (view b) ↔ Same a b := by
  refine ⟨?_,same_names⟩
  intro eq
  refine ⟨names,?_⟩
  cases a with | mk xs f =>
    cases b with | mk ys g =>
      change xs = ys at names
      subst ys
      intro i hi
      let j : Slot xs := ⟨i,hi⟩
      have h := congrFun eq (nameOf j)
      rw [denote_nameOf unique,denote_nameOf unique] at h
      exact h

inductive Op (A : Type u) where
  | start (names : Frame)
  | extend (more : Frame)
  | write (slot : ℕ) (value : Option A)

def blank (names : Frame) : Table A := ⟨names,fun _ => none⟩

def update (s : Table A) (i : ℕ) (value : Option A) : Table A :=
  if i < s.names.length then {s with slot := fun j => if i = j then value else s.slot j}
  else s

/-- Appending to the reference frame cannot expose old content. -/
def clean (s : Table A) : Op A → Table A
  | .start xs => blank xs
  | .extend xs => ⟨s.names ++ xs,fun i => if i < s.names.length then s.slot i else none⟩
  | .write i v => update s i v

def clear (s : Table A) (lo len : ℕ) (names : Frame) : Table A :=
  ⟨names, fun i => if lo ≤ i ∧ i < lo + len then none else s.slot i⟩

def reuse (s : Table A) : Op A → Table A
  | .start xs => clear s 0 xs.length xs
  | .extend xs => clear s s.names.length xs.length (s.names ++ xs)
  | .write i v => update s i v

theorem one {a b : Table A} (agree : Same a b) (op : Op A) :
    Same (reuse a op) (clean b op) := by
  obtain ⟨names,live⟩ := agree
  cases op with
  | start xs =>
    exact ⟨rfl,fun i hi => by simp [reuse,clear,clean,blank,show i < xs.length from hi]⟩
  | extend xs =>
    refine ⟨by simp [reuse,clear,clean,names],?_⟩
    intro i hi
    simp only [reuse,clean,clear,List.length_append] at hi ⊢
    rw [← names]
    by_cases h : i < a.names.length
    · simp [h,live i h,not_le_of_gt h]
    · simp [h,hi,Nat.le_of_not_gt h]
  | write i v =>
    simp only [reuse,clean,update,← names]
    split
    · exact ⟨rfl,fun j hj => by simp only [live j hj]⟩
    · exact ⟨names,live⟩

theorem history {a b : Table A} (agree : Same a b) (ops : List (Op A)) :
    Same (ops.foldl reuse a) (ops.foldl clean b) := by
  induction ops generalizing a b with
  | nil => exact agree
  | cons op _ ih => exact ih (one agree op)

/-- Any prior backing gives the fresh named substitution, also after
arbitrary subsequent writes, resets and extensions. -/
theorem fresh (a : Table A) (xs : Frame) (ops : List (Op A)) :
    denote (view (ops.foldl reuse (reuse a (.start xs)))) =
      denote (view (ops.foldl clean (blank xs))) :=
  same_names (history (one (a := a) (b := a) ⟨rfl,fun _ _ => rfl⟩ (.start xs)) ops)

/-- Exactly when growing without initialization is sound. -/
theorem unchanged_iff (s : Table A) (xs : Frame) :
    Same ⟨s.names ++ xs,s.slot⟩ (clean s (.extend xs)) ↔
      ∀ i, s.names.length ≤ i → i < s.names.length + xs.length → s.slot i = none := by
  simp only [Same,clean,List.length_append,true_and]
  constructor
  · intro same i lo hi
    simpa [Nat.not_lt_of_le lo] using same i hi
  · intro old i hi
    split
    · rfl
    · exact old i (by omega) hi

/-- Any in-place mask that works on arbitrary old backing must erase
every newly exposed coordinate. -/
theorem must_clear (names more : Frame) (erase : ℕ → Bool) (x : A)
    (safe : ∀ old : ℕ → Option A,
      Same ⟨names ++ more,fun i => if erase i then none else old i⟩
        (clean ⟨names,old⟩ (.extend more))) :
    ∀ i, names.length ≤ i → i < names.length + more.length → erase i = true := by
  intro i lo hi
  have eq := (safe (fun _ => some x)).2 i (by simpa using hi)
  cases h : erase i <;> simp [h,clean,Nat.not_lt_of_le lo] at eq ⊢

/-- On one activation the clearing cost telescopes. Extra backing
capacity contributes no work. -/
def expense : Op A → ℕ
  | .start ns | .extend ns => ns.length
  | .write .. => 0

def continues : Op A → Bool
  | .start _ => false
  | _ => true

theorem exact_work (s : Table A) (ops : List (Op A)) (same : ops.all continues = true) :
    (ops.foldl reuse s).names.length = s.names.length + (ops.map expense).sum := by
  induction ops generalizing s with
  | nil => simp
  | cons op ops ih =>
    rw [List.all_cons,Bool.and_eq_true] at same
    obtain ⟨yes,tail⟩ := same
    have step : (reuse s op).names.length = s.names.length + expense op := by
      cases op with
      | start => contradiction
      | extend => simp [reuse,clear,expense]
      | write => simp only [reuse,expense,update]; split <;> rfl
    simp only [List.foldl_cons,ih _ tail,step,List.map_cons,List.sum_cons,Nat.add_assoc]

/-- Former slot two resurfaces under a new name. Repeating the short
clear is still insufficient. -/
theorem stale_key :
    let prior : Table String := ⟨["a","b"],fun i => if i = 1 then some "old" else none⟩
    let small := reuse (reuse prior (.start ["x"])) (.start ["x"])
    let stale : Table String := ⟨small.names ++ ["y"],small.slot⟩
    denote (view stale) "y" = some "old" ∧
    denote (view (reuse small (.extend ["y"]))) "y" = none := by decide +kernel

end Mettapedia.Languages.MeTTa.MetavariableFrame.Reuse
