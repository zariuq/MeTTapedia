module

public import Mettapedia.GSLT.Dynamics.FocusedHandlers
public import Mettapedia.TypeTheory.ContextualDependentSequencing
public import Mathlib.Data.Multiset.Bind

/-!
# What must a dependent continuation receive?

We observe only the unordered bag of final dependent answers in the
isolated-world handler. Each first answer determines both the part of
the state accessible to the continuation and the type it can return.
The continuation may read and write that part, branch and defer intents.
The observer ignores final states, intents, order, cost and paths.
The converses range over all semantic continuations of the indicated
form, including point tests on the permitted view. They are not an
assertion that a particular object syntax expresses those tests.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.ContextualMultiplicity

open Mettapedia.Algebra.FocusedAccess
open Mettapedia.GSLT.Dynamics.ContextualEffectHandlers
open ContextualComputationKleisli.Program (bindSigma)

universe u

variable {S X E : Type u} {V F : X → Type u}

def collect (p : Program S X E) (s : S) : Multiset X :=
  (runWorlds p s).map WorldResult.answer

theorem ignores_path (p : Program S X E) (s : S) (path : BranchTrace) :
    (runWorldsAt p s path).map WorldResult.answer =
      (runWorlds p s).map WorldResult.answer := by
  suffices ∀ b, (runWorldsAt p s path).map WorldResult.answer =
      (runWorldsAt p s b).map WorldResult.answer from this []
  intro b
  induction p generalizing path s b with
  | pure => rfl
  | choose l r ih jh =>
    simp only [runWorldsAt,List.map_append]
    rw [ih s _ (false :: b), jh s _ (true :: b)]
  | read k ih => exact ih s s path b
  | write t p ih => exact ih t path b
  | intent e p ih =>
    simp only [runWorldsAt,List.map_map,Function.comp_def]
    exact ih s path b

variable (part : (x : X) → Lens S (V x))

def visible (p : Program S X E) (s : S) : Multiset (Sigma V) :=
  (runWorlds p s).map fun w => Sigma.mk (β := V) w.answer ((part w.answer).get w.state)

def resume (p : Program S X E) (k : (x : X) → Program (V x) (F x) E) :=
  bindSigma p fun x => (k x).focus (part x) id

def outputs (k : (x : X) → Program (V x) (F x) E) (w : Sigma V) : Multiset (Sigma F) :=
  (collect (k w.1) w.2).map (Sigma.mk w.1)

theorem sequence (p : Program S X E) (k : (x : X) → Program (V x) (F x) E) (s : S) :
    collect (resume part p k) s = (visible part p s).bind (outputs k) := by
  unfold collect resume runWorlds
  rw [ContextualDependentSequencing.runWorldsAt_bindSigma,List.map_flatMap]
  unfold visible runWorlds
  rw [← Multiset.map_coe,Multiset.bind_map]
  induction runWorldsAt p s [] with
  | nil => rfl
  | cons w tail ih =>
    rw [List.flatMap_cons,← Multiset.coe_add,ih,← Multiset.cons_coe,Multiset.cons_bind]
    congr 1
    rw [run_focus]
    simp only [List.map_map,Function.comp_def,ContextualDependentSequencing.WorldResult.prependIntents,
      ContextualDependentSequencing.WorldResult.mapAnswer,WorldResult.frame,outputs,collect,
      Multiset.map_coe]
    have h := congrArg (List.map (Sigma.mk (β := F) w.answer))
      (ignores_path (k w.answer) ((part w.answer).get w.state) w.branch)
    simpa only [List.map_map,Function.comp_def] using congrArg (fun x : List (Sigma F) => (x : Multiset (Sigma F))) h

/-- A test does not have to publish the state or vary its answer.
It can vary just the number of copies. -/
def test (f : ∀ i, F i) (flag : Sigma V → Bool) (x : X) : Program (V x) (F x) E :=
  .read fun y =>
    if flag ⟨x,y⟩ then .choose (.pure (f x)) (.pure (f x))
    else .pure (f x)

theorem one_test (f : ∀ i, F i) (flag : Sigma V → Bool) (w : Sigma V) :
    (outputs (E := E) (test f flag) w).card = 1 + (flag w).toNat := by
  obtain ⟨i,y⟩ := w
  simp only [outputs,collect,test,Multiset.card_map,runWorlds,runWorldsAt]
  cases flag ⟨i,y⟩ <;> rfl

theorem plain (f : ∀ i, F i) (a : Multiset (Sigma V)) :
    (a.bind (outputs (E := E) (test f (fun _ => false)))).card = a.card := by
  induction a using Multiset.induction with
  | empty => rfl
  | cons w t ih =>
    rw [Multiset.cons_bind,Multiset.card_add,one_test,ih,Multiset.card_cons]
    simp [add_comm]

theorem counted [DecidableEq (Sigma V)] (f : ∀ i, F i) (a : Multiset (Sigma V)) (w : Sigma V) :
    (a.bind (outputs (E := E) (test f (fun v => decide (w = v))))).card =
      a.card + a.count w := by
  induction a using Multiset.induction with
  | empty => simp
  | cons y t ih =>
    rw [Multiset.cons_bind,Multiset.card_add,one_test,ih,Multiset.card_cons,Multiset.count_cons]
    by_cases h : w = y <;> simp [h] <;> omega

/-- Even observing just the cardinality of every dependent continuation
forces the full joint bag. The section provides actual legal return values. -/
theorem counts_iff (f : ∀ i, F i) (p q : Program S X E) (s t : S) :
    (∀ k : (i : X) → Program (V i) (F i) E,
      (collect (resume part p k) s).card = (collect (resume part q k) t).card) ↔
      visible part p s = visible part q t := by
  simp only [sequence]
  refine ⟨?_,fun h k => by rw [h]⟩
  intro h
  have base := h (test f fun _ => false)
  rw [plain,plain] at base
  classical
  ext w
  have extra := h (test f fun v => decide (w = v))
  rw [counted,counted,base] at extra
  exact Nat.add_left_cancel extra

theorem contextual_iff (f : ∀ i, F i) (p q : Program S X E) (s t : S) :
    (∀ k : (i : X) → Program (V i) (F i) E,
      collect (resume part p k) s = collect (resume part q k) t) ↔
      visible part p s = visible part q t := by
  constructor
  · intro h
    exact (counts_iff part f p q s t).mp fun k => congrArg Multiset.card (h k)
  intro h k
  rw [sequence,sequence,h]

theorem forget (p : Program S X E) (s : S) :
    (visible part p s).map Sigma.fst = collect p s := by
  simp [visible,collect,List.map_map,Function.comp_def]

private theorem replay (s₀ : S) (k : (i : X) → Program (V i) (F i) E)
    (h : ∀ i (v w : V i), collect (k i) v = collect (k i) w) (p : Program S X E) (s : S) :
    (visible part p s).bind (outputs k) =
      (collect p s).bind fun i => outputs k ⟨i,(part i).get s₀⟩ := by
  rw [← forget part,Multiset.bind_map]
  apply Multiset.bind_congr
  intro w _
  exact congrArg (Multiset.map (Sigma.mk w.1)) (h _ _ _)

/-- A fixed continuation can run on answers alone precisely when its
result bag ignores the visible state, separately in each fibre. -/
theorem forget_iff (s₀ : S) (k : (i : X) → Program (V i) (F i) E) :
    (∀ p q : Program S X E, ∀ s t, collect p s = collect q t →
      collect (resume part p k) s = collect (resume part q k) t) ↔
      ∀ i (v w : V i), collect (k i) v = collect (k i) w := by
  simp only [sequence]
  constructor
  · intro h i v w
    have e := h (.pure i) (.pure i) ((part i).put v s₀) ((part i).put w s₀) rfl
    simp [visible,runWorlds,runWorldsAt,Lens.get_put,outputs] at e
    exact Multiset.map_injective (fun _ _ h => Sigma.mk.inj_iff.mp h |>.2.eq) e
  intro h p q s t same
  rw [replay part s₀ k h,replay part s₀ k h,same]

theorem member (p : Program S X E) (s : S) (k : (i : X) → Program (V i) (F i) E)
    (i : X) (r : F i) :
    Sigma.mk i r ∈ collect (resume part p k) s ↔
      ∃ v, Sigma.mk i v ∈ visible part p s ∧ r ∈ collect (k i) v := by
  rw [sequence,Multiset.mem_bind]
  constructor
  · rintro ⟨⟨j,v⟩,got,answered⟩
    obtain ⟨b,mem,e⟩ := Multiset.mem_map.mp answered
    cases e
    exact ⟨v,got,mem⟩
  rintro ⟨v,got,mem⟩
  exact ⟨⟨i,v⟩,got,Multiset.mem_map.mpr ⟨_,mem,rfl⟩⟩

/-- This particular finite language has no failing primitive.
The statement would be false with empty choice. -/
theorem singleton_support [Subsingleton X] (p : Program S X E) (s : S) (x : X) :
    x ∈ collect p s := by
  suffices ∀ b, x ∈ (runWorldsAt p s b).map WorldResult.answer from this []
  intro b
  induction p generalizing s b with
  | pure y => exact List.mem_singleton.mpr (Subsingleton.elim x y)
  | choose p q ip _ =>
    rw [runWorldsAt,List.map_append]
    exact List.mem_append_left _ (ip s _)
  | read k ih => exact ih s s b
  | write t p ih => exact ih t b
  | intent e p ih =>
    rw [runWorldsAt,List.map_map]
    exact ih s b

theorem seen (p : Program S X E) (s : S) (i : X) :
    i ∈ collect p s ↔ ∃ v, Sigma.mk i v ∈ visible part p s := by
  rw [← forget part,Multiset.mem_map]
  exact ⟨fun ⟨⟨_,v⟩,mem,e⟩ => by cases e; exact ⟨v,mem⟩,
    fun ⟨v,mem⟩ => ⟨_,mem,rfl⟩⟩

theorem singleton_fibre (p : Program S X E) (s : S) (k : (i : X) → Program (V i) (F i) E)
    (i : X) [Subsingleton (F i)] (r : F i) :
    Sigma.mk i r ∈ collect (resume part p k) s ↔ i ∈ collect p s := by
  simp only [member,singleton_support,and_true]
  exact (seen part p s i).symm

def sameSupport (p q : Program S X E) (s t : S) (F : X → Type u) :=
  ∀ (k : (i : X) → Program (V i) (F i) E) w,
    w ∈ collect (resume part p k) s ↔ w ∈ collect (resume part q k) t

theorem support_iff (f : ∀ i, F i) (p q : Program S X E) (s t : S) :
    sameSupport part p q s t F ↔
      (∀ i, i ∈ collect p s ↔ i ∈ collect q t) ∧
        ∀ i, Nontrivial (F i) → ∀ v, Sigma.mk i v ∈ visible part p s ↔
          Sigma.mk i v ∈ visible part q t := by
  classical
  constructor
  · intro h
    constructor
    · intro i
      have e := h (fun j => .pure (f j)) ⟨i,f i⟩
      rw [member,member] at e
      simp only [collect,runWorlds,runWorldsAt,List.map_cons,List.map_nil,
        Multiset.mem_coe,List.mem_singleton,eq_self,and_true] at e
      exact (seen part p s i).trans (e.trans (seen part q t i).symm)
    intro i instanceF v
    obtain ⟨a,other⟩ := exists_ne (f i)
    let k (j : X) : Program (V j) (F j) E :=
      if e : i = j then e ▸ (.read fun y => if y = v then .pure a else .pure (f i) :
        Program (V i) (F i) E)
      else .pure (f j)
    have detects (w : V i) : a ∈ collect (k i) w ↔ w = v := by
      by_cases hw : w = v
      · simp [k,collect,runWorlds,runWorldsAt,hw]
      · simp [k,collect,runWorlds,runWorldsAt,hw,other]
    simpa only [member,detects,exists_eq_right] using h k ⟨i,a⟩
  rintro ⟨xs,both⟩ k ⟨i,r⟩
  rcases subsingleton_or_nontrivial (F i) with small|large
  · rw [singleton_fibre,singleton_fibre,xs]
  simp only [member,both i large]

/-- Let a continuation suppress an answer by returning none. Only
successful answers are observable, not their counts. -/
theorem filtered_iff (f : ∀ i, F i) (p q : Program S X E) (s t : S) :
    (∀ (k : (i : X) → Program (V i) (Option (F i)) E) i (b : F i),
      Sigma.mk (β := fun j => Option (F j)) i (some b) ∈ collect (resume part p k) s ↔
      Sigma.mk (β := fun j => Option (F j)) i (some b) ∈ collect (resume part q k) t) ↔
    ∀ w, w ∈ visible part p s ↔ w ∈ visible part q t := by
  constructor
  · classical
    rintro h ⟨i,v⟩
    let k (j : X) : Program (V j) (Option (F j)) E :=
      .read fun y => .pure (if (⟨j,y⟩ : Sigma V) = ⟨i,v⟩ then some (f j) else none)
    have detects (w : V i) : some (f i) ∈ collect (k i) w ↔ w = v := by
      by_cases hw : w = v <;> simp [k,collect,runWorlds,runWorldsAt,hw]
    simpa only [member,detects,exists_eq_right] using h k i (f i)
  intro h k i b
  simp only [member,h]

/-- Recomputing each suffix in a fixed state is harmless for this
answer test exactly under the same condition. No claim about intents. -/
theorem reset_iff (s₀ : S) (k : (i : X) → Program (V i) (F i) E) :
    (∀ p : Program S X E, ∀ s,
      collect (resume part p k) s =
        (collect p s).bind fun i => outputs k ⟨i,(part i).get s₀⟩) ↔
      ∀ i (v w : V i), collect (k i) v = collect (k i) w := by
  constructor
  · intro h
    apply (forget_iff part s₀ k).mp
    intro p q s t same
    rw [h,h,same]
  intro h p s
  rw [sequence,replay part s₀ k h]

namespace Examples

open ContextualDependentSequencing.Examples

def allState (_ : Bool) : Lens Bool Bool := Lens.id _

theorem state_reading : ∀ i (s t : Bool), collect (next i) s = collect (next i) t := by
  intro i s t
  cases i
  · rfl
  cases s <;> cases t
  · rfl
  · exact Quot.sound (List.Perm.swap _ _ [])
  · exact Quot.sound (List.Perm.swap _ _ [])
  · rfl

/-- The state-sensitive continuation of the earlier sequencing example
changes the order, but not the unordered bag, even for an arbitrary producer. -/
theorem reset_preserves_bags (p : Program Bool Bool Nat) (s : Bool) :
    collect (resume allState p next) s =
      (collect p s).bind fun i => outputs next ⟨i,false⟩ :=
  (reset_iff allState false next).mpr state_reading p s

def crossed := Program.map Bool.not indices

theorem marginals :
    collect indices false = collect crossed false ∧
    ((runWorlds indices false).map WorldResult.state) =
      (runWorlds crossed false).map WorldResult.state :=
  ⟨Quot.sound (List.Perm.swap _ _ []),rfl⟩

def only : Bool → PUnit := fun _ => PUnit.unit

def agrees := test (V := fun _ => Bool) (E := Nat) (F := fun _ => PUnit) only
  (fun w => w.1 == w.2)

theorem one_value :
    (collect (resume allState indices agrees) false).card = 4 ∧
    (collect (resume allState crossed agrees) false).card = 2 := ⟨rfl,rfl⟩

theorem must_keep_links : visible allState indices false ≠ visible allState crossed false := by
  intro eq
  have wrong := (counts_iff allState (F := fun _ => PUnit) only _ _ _ _).mpr eq agrees
  rw [one_value.1,one_value.2] at wrong
  contradiction

/-- With one possible value in every fibre, no change of the
continuation can distinguish the two producers by support alone. -/
theorem one_support :
    sameSupport allState indices crossed false false (fun _ => PUnit) := by
  apply (support_iff allState only ..).mpr
  exact ⟨fun i => by rw [marginals.1],fun _ h => (not_nontrivial PUnit h).elim⟩

/-- Returning a Boolean rather than the unique inhabitant reveals a
pair by membership. Filtering for that Boolean would have the same effect. -/
theorem distinguishing_support :
    ¬ sameSupport allState indices crossed false false (fun _ => Bool) := by
  intro h
  have leak := h (fun i => .read fun s => .pure (i == s)) ⟨true,true⟩
  have ok : (⟨true,true⟩ : Sigma (fun _ : Bool => Bool)) ∈
      collect (resume allState indices (fun i => .read fun s => .pure (i == s))) false :=
    List.mem_cons.mpr (.inl rfl)
  have no := leak.mp ok
  change _ ∈ ([(⟨false,false⟩ : Sigma (fun _ : Bool => Bool)),⟨true,false⟩] :
    List (Sigma (fun _ : Bool => Bool))) at no
  simp at no

end Examples

end Mettapedia.TypeTheory.ContextualMultiplicity
