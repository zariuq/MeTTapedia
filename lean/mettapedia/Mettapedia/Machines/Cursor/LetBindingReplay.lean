module

public import Mettapedia.Machines.Cursor.LetAnswerReuse
public import Mettapedia.Machines.Cursor.LetChoicePackets

/-!
# Relational answers in a value-guided firing

A kernel proposal selects a return value. The next evaluation can
produce that same value at several different substitutions. The first
such answer is a sound representative for every proposal on an unchanged
list exactly when equal keys imply equal continuation observations.

We also analyze a finer order. Inside the preferred value, try the
selected binding first. All candidates still come from the new
evaluation. This preserves the entire value order, including duplicates.
Neither order in this module skips evaluation of the expression.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.LetBindingReplay

open LetChoicePackets (Packet)

variable {A B K V : Type} [DecidableEq K] [DecidableEq V]

/-- Stable partition by a projection of the complete answer. A key may
be an alpha class of a whole scoped packet. -/
def byKey (key : A → K) (target : K) (xs : List A) : List A :=
  xs.filter (fun a => decide (key a = target)) ++
    xs.filter (fun a => !decide (key a = target))

theorem byKey_perm (key : A → K) (target : K) (xs : List A) :
    (byKey key target xs).Perm xs :=
  List.filter_append_perm _ _

theorem values (key : A → K) (target : K) (xs : List A) :
    (byKey key target xs).map key = LetAnswerReuse.prefer target (xs.map key) := by
  simp [byKey, LetAnswerReuse.prefer, List.filter_map, Function.comp_def]

theorem absent (key : A → K) (target : K) (xs : List A)
    (missing : ∀ a ∈ xs, key a ≠ target) : byKey key target xs = xs := by
  unfold byKey
  rw [List.filter_eq_nil_iff.mpr (by simpa using missing),List.nil_append]
  exact List.filter_eq_self.mpr fun a h => by simp [missing a h]

theorem preferred (key : A → K) (chosen : A) (xs : List A) (mem : chosen ∈ xs) :
    ∃ a ∈ xs, key a = key chosen ∧ (byKey key (key chosen) xs).head? = some a := by
  let ys := xs.filter (fun a => decide (key a = key chosen))
  have ok : chosen ∈ ys := List.mem_filter.mpr ⟨mem,decide_eq_true rfl⟩
  have pick : ∃ a tail, ys = a :: tail := List.exists_cons_of_ne_nil (List.ne_nil_of_mem ok)
  obtain ⟨a,tail,e⟩ := pick
  have h : a ∈ ys := by rw [e]; exact List.mem_cons_self
  obtain ⟨inside,same⟩ := List.mem_filter.mp h
  refine ⟨a,inside,of_decide_eq_true same,?_⟩
  unfold byKey
  rw [show xs.filter (fun y => decide (key y = key chosen)) = a :: tail from e]
  rfl

/-- At the same menu, keep the first preferred answer of each proposal.
The observation can include the entire subsequent computation. -/
def replay (key : A → K) (observe : A → B) (xs : List A) : List (Option B) :=
  xs.map fun x => (byKey key (key x) xs).head?.map observe

omit [DecidableEq K] in
def Sufficient (key : A → K) (observe : A → B) (xs : List A) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ xs, key x = key y → observe x = observe y

theorem replay_iff (key : A → K) (observe : A → B) (xs : List A) :
    replay key observe xs = xs.map (some ∘ observe) ↔ Sufficient key observe xs := by
  rw [replay,List.map_inj_left]
  constructor
  · intro same x hx y hy eq
    have e := same x hx
    rw [eq,same y hy] at e
    exact (Option.some.inj e).symm
  · intro sufficient x hx
    obtain ⟨a,ha,e,head⟩ := preferred key x xs hx
    rw [head,Option.map_some,sufficient a ha x hx e]
    rfl

/-- Refinement of a proposal key inside the selected value only. -/
def refineOrder (value : A → V) (binding : A → K) (v : V) (k : K) (xs : List A) :=
  byKey binding k (xs.filter fun x => decide (value x = v)) ++
    xs.filter (fun x => !decide (value x = v))

theorem preserves_candidates (value : A → V) (binding : A → K) (v : V) (k : K) (xs : List A) :
    (refineOrder value binding v k xs).Perm xs :=
  ((byKey_perm binding k _).append_right _).trans (byKey_perm value v xs)

theorem falls_back (value : A → V) (binding : A → K) (v : V) (k : K) (xs : List A)
    (missing : ∀ x ∈ xs, value x = v → binding x ≠ k) :
    refineOrder value binding v k xs = byKey value v xs := by
  unfold refineOrder
  rw [absent binding k _ (by
    intro x h
    obtain ⟨hx,ok⟩ := List.mem_filter.mp h
    exact missing x hx (of_decide_eq_true ok))]
  rfl

/-- The order on all visible return values is unchanged even if the
menu has changed and the preferred binding disappeared. -/
theorem preserves_values (value : A → V) (binding : A → K) (v : V) (k : K) (xs : List A) :
    (refineOrder value binding v k xs).map value =
      LetAnswerReuse.prefer v (xs.map value) := by
  rw [← values]
  unfold refineOrder
  rw [List.map_append]
  conv => rhs; unfold byKey; rw [List.map_append]
  apply congrArg (· ++ (xs.filter fun a => !decide (value a = v)).map value)
  let ys := xs.filter fun x => decide (value x = v)
  have constant : ∀ z ∈ ys, value z = v :=
    fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  have perm := byKey_perm binding k ys
  have left : (byKey binding k ys).map value = List.replicate ys.length v := by
    rw [(List.map_inj_left (g := fun _ => v)).mpr (fun a h => constant a (perm.mem_iff.mp h)),
        List.map_const',perm.length_eq]
  have right : ys.map value = List.replicate ys.length v := by
    rw [(List.map_inj_left (g := fun _ => v)).mpr constant,List.map_const']
  exact left.trans right.symm

theorem current_first (value : A → V) (binding : A → K) (x : A) (xs : List A) (hx : x ∈ xs) :
    ∃ y ∈ xs, value y = value x ∧ binding y = binding x ∧
      (refineOrder value binding (value x) (binding x) xs).head? = some y := by
  have hit : x ∈ xs.filter (fun z => decide (value z = value x)) :=
    List.mem_filter.mpr ⟨hx,decide_eq_true rfl⟩
  obtain ⟨y,mem,eq,pref⟩ := preferred binding x _ hit
  obtain ⟨inside,same⟩ := List.mem_filter.mp mem
  refine ⟨y,inside,of_decide_eq_true same,eq,?_⟩
  obtain ⟨tail,shape⟩ := List.head?_eq_some_iff.mp pref
  unfold refineOrder
  rw [shape]
  rfl

/-- Replaying one preferred packet per original proposal keeps a list
of observations, including repeated uses of exactly the same binding. -/
def refined (value : A → V) (binding : A → K) (observe : A → B) (xs : List A) :=
  xs.map fun x =>
    (refineOrder value binding (value x) (binding x) xs).head?.map observe

theorem refined_iff (value : A → V) (binding : A → K) (observe : A → B) (xs : List A) :
    refined value binding observe xs = xs.map (some ∘ observe) ↔
      Sufficient (fun a => (value a,binding a)) observe xs := by
  rw [refined,List.map_inj_left]
  constructor
  · intro h x hx y hy same
    have e := h x hx
    obtain ⟨eqv,eqk⟩ := Prod.mk.inj same
    rw [eqv,eqk,h y hy] at e
    exact (Option.some.inj e).symm
  · intro ok x hx
    obtain ⟨y,hy,eqv,eqk,head⟩ := current_first value binding x xs hx
    rw [head,Option.map_some,ok y hy x hx (Prod.ext eqv eqk)]
    rfl

theorem packets {Env : Type} [DecidableEq Env] (xs : List (LetChoicePackets.Packet Env V)) :
    refined Packet.value Packet.bindings (fun p => (p.value,p.bindings)) xs =
      xs.map (fun p => some (p.value,p.bindings)) :=
  (refined_iff ..).mpr (fun _ _ _ _ eq => eq)

section Consumption

open LetAnswerReuse (triedInTurn)
variable {S C : Type}

omit [DecidableEq V] in
theorem projected (value : A → V) (use : V → S → Option C × S) (xs : List A) (s : S) :
    triedInTurn (fun a => use (value a)) xs s =
      triedInTurn use (xs.map value) s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,triedInTurn]
    cases h : use (value x) s with
    | mk result state => cases result <;> first | exact ih _ | rfl

/-- Even an effectful continuation that only reads the return value
sees exactly the previous answer and state under the finer order. -/
theorem value_consumer (value : A → V) (binding : A → K)
    (use : V → S → Option C × S) (v : V) (k : K) (xs : List A) (s : S) :
    triedInTurn (fun a => use (value a)) (refineOrder value binding v k xs) s =
    triedInTurn (fun a => use (value a)) (byKey value v xs) s := by
  rw [projected value use,projected value use,preserves_values,values]

end Consumption

namespace Controls

abbrev Answer := LetChoicePackets.Packet Nat Bool
def offers : List Answer := [⟨1,7,true⟩,⟨2,8,true⟩]

theorem same_success :
    replay Packet.value Packet.bindings offers = [some 7,some 7] ∧
    refined Packet.value Packet.bindings Packet.bindings offers = [some 7,some 8] ∧
    (offers.map Packet.value) = [true,true] := by decide

/-- A spent choice has no priority over the current menu. The fallback
retains a new value when the old value is altogether unavailable. -/
theorem changed :
    refineOrder Packet.value Packet.bindings true 8 [⟨3,7,true⟩,⟨4,6,false⟩] =
      ([⟨3,7,true⟩,⟨4,6,false⟩] : List Answer) ∧
    refineOrder Packet.value Packet.bindings true 8 [⟨4,6,false⟩] =
      ([⟨4,6,false⟩] : List Answer) := by decide

/-- Inclusion of the binding still need not separate proof sites. -/
theorem origin :
    let same : List Answer := [⟨1,7,true⟩,⟨2,7,true⟩]
    refined Packet.value Packet.bindings Packet.occurrence same = [some 1,some 1] ∧
    refined Packet.value (fun p => (p.bindings,p.occurrence)) Packet.occurrence same =
      [some 1,some 2] := by decide

end Controls
end Mettapedia.Machines.Cursor.LetBindingReplay
