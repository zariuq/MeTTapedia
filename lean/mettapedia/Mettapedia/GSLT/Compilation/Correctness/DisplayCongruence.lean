module

public import Mettapedia.GSLT.Compilation.Correctness.SettledTerms

/-!
# Display is a congruence

Display computes, and it replaces both parts of an application and the
body of an abstraction. Every other constructor is respected as well:
abstract over the part, apply to the two displays, and compute. In
consequence two terms of the same value display one another.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.OSLF.MeTTaIL.Syntax (CollType)
open ConstructorNames (collLit unfoldCollLit unfoldCollLit_eq)

variable {T : Theory} {o : CollectionLaw} {n : Nat}

/-- The same constructor on related terms. -/
inductive Layer (R : (n : Nat) → Term n → Term n → Prop) : {n : Nat} → Term n → Term n → Prop where
  | var {n : Nat} (i : Fin n) : Layer R (.var i) (.var i)
  | const {n : Nat} (c : DeclName) : Layer R (n := n) (.const c) (.const c)
  | head {n : Nat} (u : Tower.Head) : Layer R (n := n) (.head u) (.head u)
  | pi {n : Nat} {a a' : Term n} {b b' : Term (n+1)} (ha : R n a a') (hb : R (n+1) b b') :
      Layer R (.pi a b) (.pi a' b')
  | sigma {n : Nat} {a a' : Term n} {b b' : Term (n+1)} (ha : R n a a') (hb : R (n+1) b b') :
      Layer R (.sigma a b) (.sigma a' b')
  | id {n : Nat} {a a' x x' y y' : Term n} (ha : R n a a') (hx : R n x x') (hy : R n y y') :
      Layer R (.id a x y) (.id a' x' y')
  | lam {n : Nat} {b b' : Term (n+1)} (hb : R (n+1) b b') : Layer R (.lam b) (.lam b')
  | app {n : Nat} {f f' x x' : Term n} (hf : R n f f') (hx : R n x x') :
      Layer R (.app f x) (.app f' x')
  | pair {n : Nat} {x x' y y' : Term n} (hx : R n x x') (hy : R n y y') :
      Layer R (.pair x y) (.pair x' y')
  | fst {n : Nat} {p p' : Term n} (hp : R n p p') : Layer R (.fst p) (.fst p')
  | snd {n : Nat} {p p' : Term n} (hp : R n p p') : Layer R (.snd p) (.snd p')
  | refl {n : Nat} {x x' : Term n} (hx : R n x x') : Layer R (.refl x) (.refl x')

theorem Layer.same {R : (n : Nat) → Term n → Term n → Prop} (all : ∀ n x, R n x x) (x : Term n) :
    Layer R x x := by
  cases x <;> constructor <;> exact all _ _

/-- Equality of values lies in every relation that respects the
constructors, the levels of universes and the members of collections. -/
theorem sameAt_least {R : (n : Nat) → Term n → Term n → Prop}
    (layer : ∀ {n : Nat} {x y : Term n}, Layer R x y → R n x y)
    (universes : ∀ {n : Nat} {u v : Tower.Head}, level u = level v → R n (.head u) (.head v))
    (members : ∀ {n : Nat} {k : CollType} {a b : Term n} {eq : Term n → Term n → Bool}
      {xs ys : List (Term n)}, R n a b → (∀ x y, eq x y → R n x y) → sameMembers eq k xs ys →
      R n (collLit k a xs) (collLit k b ys))
    {k : Nat} {x y : Term n} (h : sameAt k x y) : R n x y := by
  induction k generalizing n with
  | zero => cases h
  | succ k ih =>
    unfold sameAt at h
    split at h
    · rename_i i a xs j b ys hx hy
      simp only [Bool.and_eq_true,beq_iff_eq] at h
      obtain ⟨⟨rfl,ha⟩,all⟩ := h
      rw [unfoldCollLit_eq hx,unfoldCollLit_eq hy]
      exact members (ih ha) (fun _ _ => ih) all
    · split at h
      · rw [eq_of_beq h]; exact layer (.var _)
      · rw [eq_of_beq h]; exact layer (.const _)
      · exact universes (eq_of_beq h)
      · exact layer (.pi (ih (Bool.and_eq_true_iff.mp h).1) (ih (Bool.and_eq_true_iff.mp h).2))
      · exact layer (.sigma (ih (Bool.and_eq_true_iff.mp h).1) (ih (Bool.and_eq_true_iff.mp h).2))
      · simp only [Bool.and_eq_true] at h
        exact layer (.id (ih h.1.1) (ih h.1.2) (ih h.2))
      · exact layer (.lam (ih h))
      · exact layer (.app (ih (Bool.and_eq_true_iff.mp h).1) (ih (Bool.and_eq_true_iff.mp h).2))
      · exact layer (.pair (ih (Bool.and_eq_true_iff.mp h).1) (ih (Bool.and_eq_true_iff.mp h).2))
      · exact layer (.fst (ih h))
      · exact layer (.snd (ih h))
      · exact layer (.refl (ih h))
      · cases h
    · cases h

namespace Related

theorem step {x y : Term n} (h : StepCore Tower.rules.computation Tower.rules.headEq x y) :
    Related T x y := .computation (.rel _ _ h)

/-- Related terms can be put for the newest variable. -/
theorem inst (c : Term (n+1)) {x y : Term n} (h : Related T x y) :
    Related T (inst0 x c) (inst0 y c) :=
  (step (.betaPi c x)).symm.trans ((app (same (.lam c)) h).trans (step (.betaPi c y)))

private theorem kept (x u : Term n) : subst (subst0 x) (rename wk u) = u := inst0_rename_wk x u

private theorem under (x : Term n) (b : Term (n+1)) :
    subst (liftSub (subst0 x)) (rename (liftRen wk) b) = b := by
  rw [subst_rename]
  exact (subst_ext (Fin.cases rfl fun _ => rfl) b).trans (subst_ids b)

private theorem newest (x : Term n) : subst0 x 0 = x := rfl

private theorem opened (b : Term (n+1)) : inst0 (.var 0) (rename (liftRen wk) b) = b := by
  rw [inst0,subst_rename]
  exact (subst_ext (Fin.cases rfl fun _ => rfl) b).trans (subst_ids b)

theorem fst {x y : Term n} (h : Related T x y) : Related T (.fst x) (.fst y) :=
  h.inst (.fst (.var 0))

theorem snd {x y : Term n} (h : Related T x y) : Related T (.snd x) (.snd y) :=
  h.inst (.snd (.var 0))

theorem refl {x y : Term n} (h : Related T x y) : Related T (.refl x) (.refl y) :=
  h.inst (.refl (.var 0))

theorem pair {x y u v : Term n} (h : Related T x y) (k : Related T u v) :
    Related T (.pair x u) (.pair y v) := by
  have left := h.inst (.pair (.var 0) (rename wk u))
  have right := k.inst (.pair (rename wk y) (.var 0))
  simp only [inst0,subst,kept,newest] at left right
  exact left.trans right

theorem id {a b x y u v : Term n} (h : Related T a b) (k : Related T x y) (l : Related T u v) :
    Related T (.id a x u) (.id b y v) := by
  have first := h.inst (.id (.var 0) (rename wk x) (rename wk u))
  have second := k.inst (.id (rename wk b) (.var 0) (rename wk u))
  have third := l.inst (.id (rename wk b) (rename wk y) (.var 0))
  simp only [inst0,subst,kept,newest] at first second third
  exact first.trans (second.trans third)

theorem pi {a b : Term n} {c d : Term (n+1)} (h : Related T a b) (k : Related T c d) :
    Related T (.pi a c) (.pi b d) := by
  have domain := h.inst (.pi (.var 0) (rename (liftRen wk) c))
  simp only [inst0,subst,under,newest] at domain
  refine domain.trans ?_
  have body (c : Term (n+1)) :
      Related T (inst0 (.lam c) (.pi (rename wk b) (.app (.var 1) (.var 0)))) (.pi b c) := by
    change Related T (.pi (inst0 (.lam c) (rename wk b))
      (.app (.lam (rename (liftRen wk) c)) (.var 0))) _
    rw [inst0_rename_wk]
    have one := step (T := T) (.congPiCod (A := b) (.betaPi (rename (liftRen wk) c) (.var 0)))
    rwa [opened] at one
  exact (body c).symm.trans ((k.lam.inst _).trans (body d))

theorem sigma {a b : Term n} {c d : Term (n+1)} (h : Related T a b) (k : Related T c d) :
    Related T (.sigma a c) (.sigma b d) := by
  have domain := h.inst (.sigma (.var 0) (rename (liftRen wk) c))
  simp only [inst0,subst,under,newest] at domain
  refine domain.trans ?_
  have body (c : Term (n+1)) :
      Related T (inst0 (.lam c) (.sigma (rename wk b) (.app (.var 1) (.var 0)))) (.sigma b c) := by
    change Related T (.sigma (inst0 (.lam c) (rename wk b))
      (.app (.lam (rename (liftRen wk) c)) (.var 0))) _
    rw [inst0_rename_wk]
    have one := step (T := T) (.congSigmaCod (A := b) (.betaPi (rename (liftRen wk) c) (.var 0)))
    rwa [opened] at one
  exact (body c).symm.trans ((k.lam.inst _).trans (body d))

/-! ### Literal collections -/

theorem literal {k : CollType} {a b : Term n} (h : Related T a b) {xs ys : List (Term n)}
    (each : List.Forall₂ (Related T) xs ys) : Related T (collLit k a xs) (collLit k b ys) := by
  induction each with
  | nil => exact app (same _) h
  | cons one _ ih => exact app (app (app (same _) h) one) ih

end Related

/-- The second list has a rearrangement that agrees with the first list
member by member. -/
theorem matched_perm {α β : Type} {eq : α → β → Bool} {xs : List α} {ys : List β}
    (h : matched eq xs ys) : ∃ zs, List.Forall₂ (fun x y => eq x y) xs zs ∧ zs.Perm ys := by
  induction xs generalizing ys with
  | nil => exact ⟨[],.nil,by rw [List.isEmpty_iff.mp h]⟩
  | cons x xs ih =>
    simp only [matched,Bool.and_eq_true] at h
    obtain ⟨zs,all,perm⟩ := ih h.2
    obtain ⟨y,mem,yes⟩ := List.any_eq_true.mp h.1
    obtain ⟨z,l,r,_,one,form,rest⟩ := List.exists_of_eraseP mem yes
    rw [rest] at perm
    exact ⟨z :: zs,.cons one all,(perm.cons z).trans (by rw [form]; exact List.perm_middle.symm)⟩

/-! ### Members of collections with the same value -/

private theorem pairs {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (all : List.Forall₂ R xs ys) : (∀ x ∈ xs, ∃ y ∈ ys, R x y) ∧ ∀ y ∈ ys, ∃ x ∈ xs, R x y := by
  induction all with
  | nil => exact ⟨fun _ h => absurd h List.not_mem_nil,fun _ h => absurd h List.not_mem_nil⟩
  | cons one _ ih =>
    exact ⟨List.forall_mem_cons.mpr ⟨⟨_,List.mem_cons_self,one⟩,fun x mem =>
        (ih.1 x mem).imp fun _ found => ⟨List.mem_cons_of_mem _ found.1,found.2⟩⟩,
      List.forall_mem_cons.mpr ⟨⟨_,List.mem_cons_self,one⟩,fun y mem =>
        (ih.2 y mem).imp fun _ found => ⟨List.mem_cons_of_mem _ found.1,found.2⟩⟩⟩

/-- Each member of one collection agrees with a member of the other one. -/
theorem sameMembers_partners {α β : Type} {eq : α → β → Bool} {k : CollType} {xs : List α}
    {ys : List β} (h : sameMembers eq k xs ys) :
    (∀ x ∈ xs, ∃ y ∈ ys, eq x y) ∧ ∀ y ∈ ys, ∃ x ∈ xs, eq x y := by
  cases k with
  | vec =>
    simp only [sameMembers,Bool.and_eq_true,beq_iff_eq] at h
    exact pairs (List.forall₂_iff_zip.mpr
      ⟨h.1,fun {x y} mem => List.all_eq_true.mp h.2 (x,y) mem⟩)
  | hashBag =>
    obtain ⟨zs,all,perm⟩ := matched_perm h
    obtain ⟨left,right⟩ := pairs all
    exact ⟨fun x mem => (left x mem).imp fun _ found => ⟨perm.mem_iff.mp found.1,found.2⟩,
      fun y mem => right y (perm.mem_iff.mpr mem)⟩
  | hashSet =>
    simpa only [sameMembers,Bool.and_eq_true,List.all_eq_true,List.any_eq_true] using h

/-- A property holds of all members of one collection if it holds of all
members of the other one. -/
theorem sameMembers_all {α β : Type} {eq : α → β → Bool} {k : CollType} {xs : List α}
    {ys : List β} {P : α → Prop} {Q : β → Prop} (h : sameMembers eq k xs ys)
    (each : ∀ x y, eq x y → (P x ↔ Q y)) : (∀ x ∈ xs, P x) ↔ ∀ y ∈ ys, Q y := by
  obtain ⟨left,right⟩ := sameMembers_partners h
  exact ⟨fun all y mem => (right y mem).elim fun x one => (each x y one.2).mp (all x one.1),
    fun all x mem => (left x mem).elim fun y one => (each x y one.2).mpr (all y one.1)⟩

theorem sameMembers_any {α β : Type} {eq : α → β → Bool} {k : CollType} {xs : List α}
    {ys : List β} {P : α → Prop} {Q : β → Prop} (h : sameMembers eq k xs ys)
    (each : ∀ x y, eq x y → (P x ↔ Q y)) : (∃ x ∈ xs, P x) ↔ ∃ y ∈ ys, Q y := by
  obtain ⟨left,right⟩ := sameMembers_partners h
  exact ⟨fun ⟨x,mem,here⟩ => (left x mem).imp fun y one => ⟨one.1,(each x y one.2).mp here⟩,
    fun ⟨y,mem,here⟩ => (right y mem).imp fun x one => ⟨one.1,(each x y one.2).mpr here⟩⟩

/-- A property of constants and of whole collections that depends on the value
only holds of each member if it holds of what one use of the law makes. -/
theorem members_of_reduct {P : Term n → Prop} (unit : ∀ u, o.unit = some u → P (.const u))
    (alike : ∀ x y, same x y → (P x ↔ P y))
    (literal : ∀ xs, P (o.collection xs) ↔ ∀ x ∈ xs, P x) {xs : List (Term n)}
    (h : P (o.reduct xs)) : ∀ x ∈ xs, P x := by
  have neutral {x : Term n} (h : o.neutral = some x) : P x := by
    obtain ⟨u,named,rfl⟩ := Option.map_eq_some_iff.mp h
    exact unit u named
  have core : ∀ y ∈ o.core xs, P y := by
    unfold CollectionLaw.reduct at h
    cases form : o.core xs with
    | nil => exact fun _ mem => nomatch mem
    | cons y ys =>
      rw [form] at h
      dsimp only at h
      split at h
      · rename_i one
        have alone := (Bool.and_eq_true_iff.mp one).2
        refine List.forall_mem_cons.mpr ⟨h,fun z mem => ?_⟩
        cases kind : o.kind with
        | hashSet =>
          rw [kind] at alone
          exact (alike _ _ (List.all_eq_true.mp alone z mem)).mp h
        | hashBag | vec =>
          rw [kind] at alone
          cases ys with
          | nil => cases mem
          | cons => cases alone
      · exact (literal _).mp h
  intro x mem
  by_cases here : o.neutral = some x
  · exact neutral here
  · have there (y : Term n) (inside : y ∈ o.expose x) : P y := by
      by_cases other : o.neutral = some y
      · exact neutral other
      · exact core y (List.mem_filter.mpr
          ⟨List.mem_flatMap.mpr ⟨x,mem,inside⟩,by simpa using other⟩)
    unfold CollectionLaw.expose at there
    split at there
    · cases seen : o.members? x with
      | none =>
        rw [seen] at there
        exact there x List.mem_cons_self
      | some zs =>
        rw [seen] at there
        rw [CollectionLaw.members_iff.mp seen]
        exact (literal zs).mpr there
    · exact there x List.mem_cons_self

/-! ### Collections display one another -/

private theorem partners {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : ∀ x ∈ xs, ∃ y ∈ ys, R x y) : ∃ ps, List.Forall₂ R xs ps ∧ ∀ p ∈ ps, p ∈ ys := by
  induction xs with
  | nil => exact ⟨[],.nil,fun _ h => by cases h⟩
  | cons x xs ih =>
    obtain ⟨⟨y,mem,one⟩,rest⟩ := List.forall_mem_cons.mp h
    obtain ⟨ps,all,inside⟩ := ih rest
    exact ⟨y :: ps,.cons one all,List.forall_mem_cons.mpr ⟨mem,inside⟩⟩

theorem Related.members {k : CollType} {a b : Term n} (h : Related T a b)
    {eq : Term n → Term n → Bool} (sound : ∀ x y, eq x y → Related T x y)
    {xs ys : List (Term n)} (all : sameMembers eq k xs ys) :
    Related T (collLit k a xs) (collLit k b ys) := by
  cases k with
  | vec =>
    simp only [sameMembers,Bool.and_eq_true,beq_iff_eq] at all
    refine .literal h (List.forall₂_iff_zip.mpr ⟨all.1,fun {x y} mem => sound _ _ ?_⟩)
    exact List.all_eq_true.mp all.2 (x,y) mem
  | hashBag =>
    obtain ⟨zs,each,perm⟩ := matched_perm all
    exact (Related.literal h (each.imp sound)).trans (.bag b perm)
  | hashSet =>
    simp only [sameMembers,Bool.and_eq_true,List.all_eq_true,List.any_eq_true] at all
    obtain ⟨ps,left,inside⟩ : ∃ ps, List.Forall₂ (Related T) xs ps ∧ ∀ p ∈ ps, p ∈ ys :=
      partners fun x mem => (all.1 x mem).imp fun y one => ⟨one.1,sound x y one.2⟩
    obtain ⟨qs,right,back⟩ :
        ∃ qs, List.Forall₂ (fun y x => Related T x y) ys qs ∧ ∀ q ∈ qs, q ∈ xs :=
      partners fun y mem => (all.2 y mem).imp fun x one => ⟨one.1,sound x y one.2⟩
    refine (Related.set a (ys := xs ++ qs) fun x => ?_).trans
      ((Related.literal h (List.rel_append left right.flip)).trans (.set b fun y => ?_))
    · exact ⟨List.mem_append_left _,fun mem => (List.mem_append.mp mem).elim _root_.id (back x)⟩
    · exact ⟨fun mem => (List.mem_append.mp mem).elim (inside y) _root_.id,List.mem_append_right _⟩

/-! ### The same value -/

theorem Related.layer {x y : Term n} (h : Layer (fun _ => Related T) x y) : Related T x y := by
  cases h with
  | var | const | head => exact .same _
  | pi ha hb => exact .pi ha hb
  | sigma ha hb => exact .sigma ha hb
  | id ha hx hy => exact .id ha hx hy
  | lam hb => exact .lam hb
  | app hf hx => exact .app hf hx
  | pair hx hy => exact .pair hx hy
  | fst hp => exact .fst hp
  | snd hp => exact .snd hp
  | refl hx => exact .refl hx

/-- Terms of the same value display one another. -/
theorem same_related {x y : Term n} (h : same x y) : Related T x y :=
  sameAt_least (R := fun _ => Related T) .layer
    (fun same => .step (.head ((level_iff _ _).mp same)))
    (fun one each all => one.members each all) h

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display
