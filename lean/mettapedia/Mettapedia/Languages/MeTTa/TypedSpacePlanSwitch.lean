module

public import Mettapedia.Languages.MeTTa.TypedSpacePlanMap

/-!
# Switching plans with a fixed row type

The partial write interface can be presented as a total plan that does
nothing on an add outside the type. This lets the ordinary plan calculus
handle an adaptive client, even when it proposes an inadmissible edit.
For a map, comparing two resolvers requires equality only on collisions
that the admitted rows can actually witness.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.TypedSpacePlan

open SpaceKindEngine SpaceKindRefinement SpaceKindTheories SpacePlanBasis

universe u v w i j
variable {α : Type u} {T U : α → Prop} {xs ys : List α} {x : α}
  {P R : Plan α} {cmd : Command α} {E : Engine.{u,v} α}

variable [DecidablePred T]

/-- An optional write filter at the boundary. All other behavior,
including the choice of query ordering, is the original plan's. -/
def checked (T : α → Prop) [DecidablePred T] (P : Plan α) : Plan α :=
  {P with add := fun rows x => if T x then P.add rows x else []}

theorem checked_accepts (P : Plan α) (xs : List α) (allow : Allowed T cmd) :
    deltas (checked T P) xs cmd = deltas P xs cmd := by
  cases allow with
  | add ok => simp [deltas, checked, ok]
  | remove => rfl

theorem checked_skips (P : Plan α) (xs : List α) (blocked : ¬ Allowed T cmd) :
    deltas (checked T P) xs cmd = [] := by
  cases cmd with
  | add x =>
    have bad : ¬ T x := fun ok => blocked (.add ok)
    simp [deltas, checked, bad]
  | remove x => exact (blocked (.remove x)).elim

def domain {S : Type i} (T : α → Prop) (decode : S → Multiset α) (base : Set S) : Set S :=
  {s | s ∈ base ∧ TypedBag T (decode s)}

variable [DecidableEq α]

theorem edit_accepts (P : Plan α) (xs : List α) (allow : Allowed T cmd) :
    edit (checked T P) xs cmd = edit P xs cmd := by
  rw [edit, checked_accepts P xs allow]
  rfl

theorem edit_skips (P : Plan α) (xs : List α) (blocked : ¬ Allowed T cmd) :
    edit (checked T P) xs cmd = xs := by
  rw [edit, checked_skips P xs blocked]
  rfl

theorem machine_skips (E : Engine.{u,v} α) (P : Plan α) (s : E.State) (bad : ¬ T x) :
    ((checked T P).over E).step s (.add x) = s := by
  simp [checked, Plan.over, bad, Engine.perform]

theorem machine_accepts (E : Engine.{u,v} α) (P : Plan α) (s : E.State) (ok : Allowed T cmd) :
    ((checked T P).over E).step s cmd = (P.over E).step s cmd := by
  cases ok with
  | add member => simp [checked, Plan.over, member]
  | remove => rfl

/-- A statically checked write sequence needs no further runtime test. -/
theorem transparent (E : Engine.{u,v} α) (P : Plan α) (s : E.State)
    {cs : List (Command α)} (allowed : ∀ c ∈ cs, Allowed T c) :
    cs.foldl ((checked T P).over E).step s = cs.foldl (P.over E).step s := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    rw [List.foldl_cons, List.foldl_cons, machine_accepts E P s (allowed _ List.mem_cons_self)]
    exact ih _ (fun x mem => allowed _ (List.mem_cons_of_mem _ mem))

theorem checked_closed_iff (P : Plan α) :
    (∀ xs, Valid T xs → ∀ c, Valid T (edit (checked T P) xs c)) ↔ Closed T P := by
  constructor
  · intro valid xs h c allowed
    rw [← edit_accepts P xs allowed]
    exact valid _ h _
  · intro valid xs h c
    by_cases accepted : Allowed T c
    · rw [edit_accepts P xs accepted]
      exact valid _ h _ accepted
    · rw [edit_skips P xs accepted]
      exact h

variable {S : Type i} {O : Type j} {view : List α → S} {D : Set S}
  {reader : List α → O}

/-- Closure of one side suffices. The common view carries its occurrence
bag, so the other side inherits the invariant from equality of views. -/
theorem lift (law : StepLaw P R view D reader) (closed : Closed T P)
    (decode : S → Multiset α) (rows : ∀ xs, decode (view xs) = bag xs) :
    StepLaw (checked T P) (checked T R) view (domain T decode D) reader := by
  constructor
  · exact fun xs ys ok same => law.reads xs ys ok.1 same
  · intro xs ys valid same cmd
    by_cases admitted : Allowed T cmd
    · rw [edit_accepts P xs admitted, edit_accepts R ys admitted]
      obtain ⟨next, eq⟩ := law.edits _ _ valid.1 same cmd
      have typed : Valid T xs := (valid_bag ..).mpr ((rows xs) ▸ valid.2)
      exact ⟨⟨next, by rw [rows]; exact (valid_bag ..).mp (closed _ typed _ admitted)⟩, eq⟩
    · rw [edit_skips P xs admitted, edit_skips R ys admitted]
      exact ⟨valid, same⟩

theorem set_switch_typed (T : α → Prop) [DecidablePred T] :
    StepLaw (checked T setPlan) (checked T obliviousSetPlan) bag
      (domain T id Set.univ) bag :=
  lift set_switch (set_writes _).closed id (fun _ => rfl)

theorem log_switch_typed (T : α → Prop) [DecidablePred T] (P : Plan α) (reader : List α → O)
    (closed : Closed T P) :
    StepLaw (checked T P) (checked T P) id (domain T bag Set.univ) reader :=
  lift (ordered P reader) closed bag (fun _ => rfl)

variable {K : Type*} [DecidableEq K] {key : α → K} {ρ σ : Resolution key}

theorem map_switch_typed_iff :
    StepLaw (checked T (mapPlan key ρ)) (checked T (unorderedMapPlan key σ)) bag
      (domain T id (uniqueKeys key)) bag ↔
      CollisionClosed T ρ ∧ AgreeOn T ρ σ := by
  constructor
  · intro law
    have test (old x : α) (held : T old) (incoming : T x) (same : key old = key x) :
        T (ρ.resolve old x) ∧ ρ.resolve old x = σ.resolve old x := by
      have initial : bag [old] ∈ domain T id (uniqueKeys key) :=
        ⟨(unique_iff ..).mpr (by simp), (valid_bag ..).mp ((valid_single ..).mpr held)⟩
      have step := law.edits [old] [old] initial rfl (.add x)
      rw [edit_accepts _ _ (.add incoming), edit_accepts _ _ (.add incoming),
        ordered_singleton _ old x same, unordered_singleton _ old x same] at step
      have typed : Valid T [ρ.resolve old x] := (valid_bag ..).mpr step.1.2
      have eq := step.2
      exact ⟨(valid_single ..).mp typed, by simpa [bag] using eq⟩
    exact ⟨fun y x a b hit => (test y x a b hit).1, fun y x a b hit => (test y x a b hit).2⟩
  · rintro ⟨safe, agree⟩
    have law := lift ((map_switch_iff (ρ := ρ) (σ := ρ)).mpr (fun _ _ _ => rfl))
      safe.ordered.closed id (fun _ => rfl)
    constructor
    · exact fun xs ys _ same => reads_bag _ _ same
    · intro xs ys initial same cmd
      have step := law.edits xs ys initial same cmd
      have here : Valid T xs := (valid_bag ..).mpr initial.2
      have change : edit (checked T (unorderedMapPlan key ρ)) ys cmd =
          edit (checked T (unorderedMapPlan key σ)) ys cmd := by
        by_cases allowed : Allowed T cmd
        · rw [edit_accepts _ _ allowed, edit_accepts _ _ allowed, edit, edit,
            agree.deltas (here.perm same) allowed]
        · rw [edit_skips _ _ allowed, edit_skips _ _ allowed]
      rw [change] at step
      exact step

/-- Two bag engines running adaptively chosen edits need agree only on
typed collisions. Replacements can change insertion order. -/
theorem adaptive_maps {F : Engine.{u,w} α} (e : E.BagLaws) (f : F.BagLaws)
    (safe : CollisionClosed T ρ) (agree : AgreeOn T ρ σ)
    {s : E.State} {t : F.State} (typed : Valid T (E.rows s))
    (keys : ((E.rows s).map key).Nodup) (same : (E.rows s).Perm (F.rows t))
    {C : Type*} (choose : C → Multiset α → C × Command α) (c : C) (n : Nat) :
    let a := (advance (checked T (mapPlan key ρ)) E bag choose)^[n] (c,s)
    let b := (advance (checked T (unorderedMapPlan key σ)) F bag choose)^[n] (c,t)
    a.1 = b.1 ∧ Valid T (E.rows a.2) ∧ Valid T (F.rows b.2) ∧
      ((E.rows a.2).map key).Nodup ∧ (E.rows a.2).Perm (F.rows b.2) := by
  have law := map_switch_typed_iff.mpr ⟨safe, agree⟩
  obtain ⟨control, invariant, eq, _⟩ :=
    law.adaptive (bag_carries e) (bag_carries f) (s := s) (t := t)
      ⟨(unique_iff ..).mpr keys, (valid_bag ..).mp typed⟩
      (Multiset.coe_eq_coe.mpr same) choose c n
  have ready := (valid_bag ..).mpr invariant.2
  exact ⟨control, ready, ready.perm eq, (unique_iff ..).mp invariant.1, Multiset.coe_eq_coe.mp eq⟩

end Mettapedia.Languages.MeTTa.TypedSpacePlan
