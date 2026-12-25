module

public import Mettapedia.GSLT.Compilation.Correctness.AppliedLaws
public import Mettapedia.GSLT.Compilation.Correctness.RelatedValues

/-!
# Settled terms display one another exactly when they are the same

A settled term is its own value, up to the list chosen for the members
of its collections. Displays preserve values. So two settled terms
that are not the same do not display one another. Conversely, terms that
are the same display one another.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.OSLF.MeTTaIL.Syntax (CollType GrammarRule)
open ConstructorNames (collLit unfoldCollLit unfoldCollLit_iff unfoldCollLit_eq collOf?
  collOf?_eq_some collNilName collConsName collOf_nil collOf_cons)
open CollectionLaw (flat_other flat_bottom smaller)

namespace Values

variable {L : List CollectionLaw} {o : CollectionLaw} {n m : Nat}

/-! ### The value of a settled term -/

/-- The term with a chosen list for the members of each collection. -/
noncomputable def canon : {n : Nat} → Term n → Term n
  | _, .var i => .var i
  | _, .const c => .const c
  | _, .head u => .head (leveled u)
  | _, .pi a b => .pi (canon a) (canon b)
  | _, .sigma a b => .sigma (canon a) (canon b)
  | _, .id a x y => .id (canon a) (canon x) (canon y)
  | _, .lam b => .lam (canon b)
  | _, .app f x => join (canon f) (canon x)
  | _, .pair x y => .pair (canon x) (canon y)
  | _, .fst p => .fst (canon p)
  | _, .snd p => .snd (canon p)
  | _, .refl x => .refl (canon x)

theorem unfold_literal (k : CollType) (a : Term n) (xs : List (Term n)) :
    unfoldCollLit (collLit k a xs) = some (k,a,xs) := unfoldCollLit_iff.mpr rfl

theorem literal_injective {k j : CollType} {a b : Term n} {xs ys : List (Term n)}
    (h : collLit k a xs = collLit j b ys) : k = j ∧ a = b ∧ xs = ys := by
  have one := unfold_literal k a xs
  rw [h,unfold_literal] at one
  obtain ⟨rfl,rest⟩ := Prod.mk.inj (Option.some.inj one)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj rest
  exact ⟨rfl,rfl,rfl⟩

theorem literal_app (k : CollType) (a : Term n) (xs : List (Term n)) :
    ∃ f x, collLit k a xs = .app f x := by
  cases xs <;> exact ⟨_,_,rfl⟩

/-- The terms are the two parts of a longer literal. -/
def Joins (f x : Term n) : Prop :=
  ∃ k a y xs, f = .app (.app (.const (collConsName k)) a) y ∧ x = collLit k a xs

theorem join_plain {f x : Term n} (h : ¬ Joins f x) : join f x = .app f x := by
  unfold join
  split
  · split
    · rename_i c a y _ _ k j b xs one two
      split
      · rename_i fits
        obtain ⟨rfl,rfl⟩ := fits
        exact absurd ⟨_,_,_,xs,by rw [collOf?_eq_some one],unfoldCollLit_eq two⟩ h
      · rfl
    · rfl
  · rfl

theorem join_app (f x : Term n) : ∃ g y, join f x = .app g y := by
  by_cases h : Joins f x
  · obtain ⟨k,a,y,xs,rfl,rfl⟩ := h
    rw [join_literal]
    exact literal_app ..
  · exact ⟨f,x,join_plain h⟩

theorem canon_const {x : Term n} {c : DeclName} : canon x = .const c ↔ x = .const c := by
  refine ⟨fun h => ?_,fun h => by rw [h]; rfl⟩
  cases x with
  | const d => exact h
  | app f x =>
    obtain ⟨g,y,form⟩ := join_app (canon f) (canon x)
    cases form.symm.trans h
  | _ => simp [canon] at h

private theorem short_literal {k : CollType} {a : Term n} {xs : List (Term n)} {c : DeclName}
    {y : Term n} (h : collLit k a xs = .app (.const c) y) (more : xs ≠ []) : False := by
  cases xs with
  | nil => exact more rfl
  | cons x xs => cases (Tm.app.inj h).1

private theorem longer_literal {k : CollType} {a : Term n} {xs : List (Term n)} {c : DeclName}
    {y z : Term n} (h : collLit k a xs = .app (.app (.const c) y) z) (more : xs ≠ []) : False := by
  cases xs with
  | nil => exact more rfl
  | cons x xs => cases (Tm.app.inj (Tm.app.inj h).1).1

private theorem arrange_cons (k : CollType) (x : Term n) (xs : List (Term n)) :
    arrange k (x :: xs) ≠ [] := by
  intro h
  cases arrange_eq_nil.mp h

theorem canon_cell {x b w : Term n} {k : CollType}
    (h : canon x = .app (.app (.const (collConsName k)) b) w) :
    ∃ a y, x = .app (.app (.const (collConsName k)) a) y ∧ canon a = b ∧ canon y = w := by
  cases x with
  | app g y =>
    change join (canon g) (canon y) = _ at h
    by_cases ex : Joins (canon g) (canon y)
    · obtain ⟨j,a,v,vs,one,two⟩ := ex
      rw [one,two,join_literal] at h
      exact (longer_literal h (arrange_cons _ _ _)).elim
    · rw [join_plain ex] at h
      obtain ⟨one,two⟩ := Tm.app.inj h
      cases g with
      | app g a =>
        change join (canon g) (canon a) = _ at one
        by_cases ex : Joins (canon g) (canon a)
        · obtain ⟨j,b,v,vs,left,right⟩ := ex
          rw [left,right,join_literal] at one
          exact (short_literal one (arrange_cons _ _ _)).elim
        · rw [join_plain ex] at one
          obtain ⟨left,right⟩ := Tm.app.inj one
          obtain rfl := canon_const.mp left
          exact ⟨a,y,rfl,right,two⟩
      | _ => simp [canon] at one
  | _ => simp [canon] at h

theorem canon_literal (k : CollType) (a : Term n) (xs : List (Term n)) :
    canon (collLit k a xs) = collLit k (canon a) (arrange k (xs.map canon)) := by
  induction xs with
  | nil =>
    rw [List.map_nil,arrange_nil]
    rfl
  | cons x xs ih =>
    change join (.app (.app (.const (collConsName k)) (canon a)) (canon x))
      (canon (collLit k a xs)) = _
    rw [ih,join_literal,arrange_step,List.map_cons]

theorem settled_app {f x : Term n} (h : settled L (.app f x)) :
    settled L f ∧ settled L x ∧ inert L f x := by
  simp only [settled,Bool.and_eq_true] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

theorem settled_literal {k : CollType} {a : Term n} {xs : List (Term n)}
    (h : settled L (collLit k a xs)) : settled L a ∧ ∀ x ∈ xs, settled L x := by
  induction xs with
  | nil => exact ⟨(settled_app h).2.1,fun _ h => by cases h⟩
  | cons x xs ih =>
    obtain ⟨first,rest,_⟩ := settled_app h
    exact ⟨(ih rest).1,List.forall_mem_cons.mpr ⟨(settled_app first).2.1,(ih rest).2⟩⟩

theorem inert_cell {k : CollType} {a x : Term n} {r : Term n} :
    inert L (.app (.app (.const (collConsName k)) a) x) r = restOf L k a r := by
  simp only [inert,collOf_cons]

/-- A settled term whose value is a literal is a literal. -/
theorem literal_of_canon {x : Term n} (calm : settled L x) {k : CollType} {b : Term n}
    {ws : List (Term n)} (h : canon x = collLit k b ws) :
    ∃ a xs, x = collLit k a xs ∧ canon a = b ∧ ws = arrange k (xs.map canon) := by
  induction x generalizing k with
  | app f x _ hx =>
    obtain ⟨_,cx,still⟩ := settled_app calm
    change join (canon f) (canon x) = _ at h
    by_cases ex : Joins (canon f) (canon x)
    · obtain ⟨j,a',y',xs',one,two⟩ := ex
      rw [one,two,join_literal] at h
      obtain ⟨rfl,rfl,rfl⟩ := literal_injective h
      obtain ⟨a,y,rfl,ha,hy⟩ := canon_cell one
      obtain ⟨c,zs,rfl,_,hz⟩ := hx cx two
      rw [inert_cell,restOf,unfold_literal] at still
      simp only [Bool.and_eq_true,beq_self_eq_true,true_and,decide_eq_true_eq] at still
      subst still
      refine ⟨c,y :: zs,rfl,ha,?_⟩
      rw [hz,List.map_cons,hy,arrange_step]
    · rw [join_plain ex] at h
      cases ws with
      | nil =>
        obtain ⟨one,two⟩ := Tm.app.inj h
        obtain rfl := canon_const.mp one
        exact ⟨x,[],rfl,two,(arrange_nil k).symm⟩
      | cons w ws =>
        obtain ⟨one,two⟩ := Tm.app.inj h
        exact absurd ⟨k,b,w,ws,one,two⟩ ex
  | _ =>
    obtain ⟨f,y,form⟩ := literal_app k b ws
    simp [canon,form] at h

theorem no_literal {x : Term n} (calm : settled L x) (none : unfoldCollLit x = none) :
    unfoldCollLit (canon x) = Option.none := by
  cases found : unfoldCollLit (canon x) with
  | none => rfl
  | some v =>
    obtain ⟨k,b,ws⟩ := v
    obtain ⟨a,xs,rfl,_⟩ := literal_of_canon calm (unfoldCollLit_eq found)
    rw [unfold_literal] at none
    cases none

theorem canon_app {f x : Term n} (calm : settled L (.app f x))
    (none : unfoldCollLit (.app f x) = none) : canon (.app f x) = .app (canon f) (canon x) := by
  have free := no_literal calm none
  refine join_plain fun ex => ?_
  obtain ⟨k,a,y,xs,one,two⟩ := ex
  change unfoldCollLit (join (canon f) (canon x)) = Option.none at free
  rw [one,two,join_literal,unfold_literal] at free
  cases free

/-! ### Comparing settled terms compares their values -/

theorem height_literal (k : CollType) (a : Term n) (xs : List (Term n)) :
    height a < height (collLit k a xs) ∧ ∀ x ∈ xs, height x < height (collLit k a xs) := by
  induction xs with
  | nil =>
    refine ⟨?_,fun _ h => by cases h⟩
    change height a < max 0 (height a) + 1
    omega
  | cons x xs ih =>
    have form : height (collLit k a (x :: xs)) =
        max (max (max 0 (height a) + 1) (height x) + 1) (height (collLit k a xs)) + 1 := rfl
    rw [form]
    refine ⟨by omega,List.forall_mem_cons.mpr ⟨by omega,fun y mem => ?_⟩⟩
    have := ih.2 y mem
    omega

theorem sameMembers_iff {α β γ : Type} {eq : α → β → Bool} {f : α → γ} {g : β → γ} {k : CollType}
    {xs : List α} {ys : List β} (h : ∀ x ∈ xs, ∀ y ∈ ys, (eq x y = true ↔ f x = g y)) :
    sameMembers eq k xs ys = true ↔ Alike k (xs.map f) (ys.map g) := by
  cases k with
  | hashSet =>
    simp only [sameMembers,Alike,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,List.mem_map]
    constructor
    · rintro ⟨one,two⟩ z
      constructor
      · rintro ⟨x,hx,rfl⟩
        obtain ⟨y,hy,e⟩ := one x hx
        exact ⟨y,hy,((h x hx y hy).mp e).symm⟩
      · rintro ⟨y,hy,rfl⟩
        obtain ⟨x,hx,e⟩ := two y hy
        exact ⟨x,hx,(h x hx y hy).mp e⟩
    · intro same
      refine ⟨fun x hx => ?_,fun y hy => ?_⟩
      · obtain ⟨y,hy,e⟩ := (same (f x)).mp ⟨x,hx,rfl⟩
        exact ⟨y,hy,(h x hx y hy).mpr e.symm⟩
      · obtain ⟨x,hx,e⟩ := (same (g y)).mpr ⟨y,hy,rfl⟩
        exact ⟨x,hx,(h x hx y hy).mpr e⟩
  | vec =>
    change _ ↔ xs.map f = ys.map g
    induction xs generalizing ys with
    | nil => cases ys <;> simp [sameMembers]
    | cons x xs ih =>
      cases ys with
      | nil => simp [sameMembers]
      | cons y ys =>
        have tail := ih (ys := ys) fun u hu v hv =>
          h u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv)
        have first := h x List.mem_cons_self y List.mem_cons_self
        simp only [sameMembers,Bool.and_eq_true,beq_iff_eq] at tail
        simp only [sameMembers,Bool.and_eq_true,beq_iff_eq,List.length_cons,List.zip_cons_cons,
          List.all_cons,List.map_cons,List.cons.injEq,Nat.add_right_cancel_iff,← tail,← first]
        exact ⟨fun h => ⟨h.2.1,h.1,h.2.2⟩,fun h => ⟨h.2.1,h.1,h.2.2⟩⟩
  | hashBag =>
    change matched eq xs ys = true ↔ (xs.map f).Perm (ys.map g)
    induction xs generalizing ys with
    | nil => cases ys <;> simp [matched]
    | cons x xs ih =>
      simp only [matched,Bool.and_eq_true,List.any_eq_true]
      by_cases found : ∃ y ∈ ys, eq x y = true
      · obtain ⟨y,hy,e⟩ := found
        obtain ⟨b,l,r,_,eb,rfl,rest⟩ := List.exists_of_eraseP hy e
        have here : b ∈ l ++ b :: r := List.mem_append_right l List.mem_cons_self
        have fb : f x = g b := (h x List.mem_cons_self b here).mp eb
        have move : ((l ++ b :: r).map g).Perm (g b :: (l ++ r).map g) := by
          rw [List.map_append,List.map_cons,List.map_append]
          exact List.perm_middle
        rw [rest,ih fun u hu v hv => h u (List.mem_cons_of_mem _ hu) v
          ((List.mem_append.mp hv).elim (List.mem_append_left _) fun p =>
            List.mem_append_right _ (List.mem_cons_of_mem _ p)),List.map_cons,fb]
        exact ⟨fun p => (p.2.cons _).trans move.symm,
          fun p => ⟨⟨b,here,eb⟩,(List.perm_cons _).mp (p.trans move)⟩⟩
      · refine ⟨fun p => absurd p.1 found,fun p => ?_⟩
        have mem : f x ∈ ys.map g := p.mem_iff.mp List.mem_cons_self
        obtain ⟨y,hy,e⟩ := List.mem_map.mp mem
        exact absurd ⟨y,hy,(h x List.mem_cons_self y hy).mpr e.symm⟩ found

/-- The value of a settled term that is not a literal, with its first
constructor in view. -/
noncomputable def plain : Term n → Term n
  | .app f x => .app (canon f) (canon x)
  | x => canon x

theorem canon_plain {x : Term n} (calm : settled L x) (none : unfoldCollLit x = none) :
    canon x = plain x := by
  cases x with
  | app f x => exact canon_app calm none
  | _ => rfl

theorem sameAt_iff {k : Nat} {x y : Term n} (small : height x < k) (hx : settled L x)
    (hy : settled L y) : sameAt k x y = true ↔ canon x = canon y := by
  induction k generalizing n x y with
  | zero => omega
  | succ k ih =>
    cases left : unfoldCollLit x with
    | some v =>
      obtain ⟨i,a,xs⟩ := v
      obtain rfl := unfoldCollLit_eq left
      cases right : unfoldCollLit y with
      | none =>
        simp only [sameAt,left,right,Bool.false_eq_true,false_iff]
        intro h
        have free := no_literal hy right
        rw [← h,canon_literal,unfold_literal] at free
        cases free
      | some w =>
        obtain ⟨j,b,ys⟩ := w
        obtain rfl := unfoldCollLit_eq right
        have sx := settled_literal hx
        have sy := settled_literal hy
        have low := height_literal i a xs
        have members := sameMembers_iff (k := i) (f := canon) (g := canon)
          (eq := fun x y => sameAt k x y) (xs := xs) (ys := ys) fun u hu v hv =>
            ih (by have := low.2 u hu; omega) (sx.2 u hu) (sy.2 v hv)
        simp only [sameAt,left,right,Bool.and_eq_true,beq_iff_eq]
        rw [canon_literal,canon_literal,ih (by omega) sx.1 sy.1,members]
        constructor
        · rintro ⟨⟨rfl,same⟩,like⟩
          rw [same,arrange_congr like]
        · intro h
          obtain ⟨rfl,same,like⟩ := literal_injective h
          exact ⟨⟨rfl,same⟩,arrange_eq_iff.mp like⟩
    | none =>
      cases right : unfoldCollLit y with
      | some w =>
        obtain ⟨j,b,ys⟩ := w
        obtain rfl := unfoldCollLit_eq right
        simp only [sameAt,left,right,Bool.false_eq_true,false_iff]
        intro h
        have free := no_literal hx left
        rw [h,canon_literal,unfold_literal] at free
        cases free
      | none =>
        rw [canon_plain hx left,canon_plain hy right]
        simp only [sameAt,left,right]
        cases x with
        | var i => cases y <;> simp [plain,canon]
        | const c => cases y <;> simp [plain,canon]
        | head u => cases y <;> simp [plain,canon,leveled_iff]
        | pi a b =>
          cases y with
          | pi c d =>
            simp only [settled,Bool.and_eq_true] at hx hy
            simp only [height] at small
            simp only [plain,canon,Bool.and_eq_true,Tm.pi.injEq,ih (by omega) hx.1 hy.1,
              ih (by omega) hx.2 hy.2]
          | _ => simp [plain,canon]
        | sigma a b =>
          cases y with
          | sigma c d =>
            simp only [settled,Bool.and_eq_true] at hx hy
            simp only [height] at small
            simp only [plain,canon,Bool.and_eq_true,Tm.sigma.injEq,ih (by omega) hx.1 hy.1,
              ih (by omega) hx.2 hy.2]
          | _ => simp [plain,canon]
        | id a x z =>
          cases y with
          | id b u v =>
            simp only [settled,Bool.and_eq_true] at hx hy
            simp only [height] at small
            simp only [plain,canon,Bool.and_eq_true,Tm.id.injEq,ih (by omega) hx.1.1 hy.1.1,
              ih (by omega) hx.1.2 hy.1.2,ih (by omega) hx.2 hy.2,and_assoc]
          | _ => simp [plain,canon]
        | lam b =>
          cases y with
          | lam d =>
            simp only [height] at small
            simp only [plain,canon,Tm.lam.injEq]
            exact ih (by omega) hx hy
          | _ => simp [plain,canon]
        | app f u =>
          cases y with
          | app g v =>
            obtain ⟨f1,u1,_⟩ := settled_app hx
            obtain ⟨g1,v1,_⟩ := settled_app hy
            simp only [height] at small
            simp only [plain,Bool.and_eq_true,Tm.app.injEq,ih (by omega) f1 g1,ih (by omega) u1 v1]
          | _ => simp [plain,canon]
        | pair a b =>
          cases y with
          | pair c d =>
            simp only [settled,Bool.and_eq_true] at hx hy
            simp only [height] at small
            simp only [plain,canon,Bool.and_eq_true,Tm.pair.injEq,ih (by omega) hx.1 hy.1,
              ih (by omega) hx.2 hy.2]
          | _ => simp [plain,canon]
        | fst p =>
          cases y with
          | fst q =>
            simp only [settled,Bool.and_eq_true] at hx hy
            simp only [height] at small
            simp only [plain,canon,Tm.fst.injEq]
            exact ih (by omega) hx.2 hy.2
          | _ => simp [plain,canon]
        | snd p =>
          cases y with
          | snd q =>
            simp only [settled,Bool.and_eq_true] at hx hy
            simp only [height] at small
            simp only [plain,canon,Tm.snd.injEq]
            exact ih (by omega) hx.2 hy.2
          | _ => simp [plain,canon]
        | refl b =>
          cases y with
          | refl d =>
            simp only [height] at small
            simp only [plain,canon,Tm.refl.injEq]
            exact ih (by omega) hx hy
          | _ => simp [plain,canon]

theorem same_iff {x y : Term n} (hx : settled L x) (hy : settled L y) :
    same x y = true ↔ canon x = canon y := sameAt_iff (Nat.lt_succ_self _) hx hy

/-! ### A term at which nothing computes -/

/-- No law gathers the head of the term with what follows it. -/
def Quiet : {n : Nat} → Term n → Stack n → Prop
  | _, .const c, K => visit? c K = none
  | _, .app f x, K => Quiet f (.arg x :: K)
  | _, .fst p, K => Quiet p (.first :: K)
  | _, .snd p, K => Quiet p (.second :: K)
  | _, _, _ => True

/-- Further applications and projections do not make a law gather. -/
def far : Nat → Stack n → Bool
  | k, .arg _ :: K => far (k+1) K
  | k, .gather _ _ :: _ => decide (4 ≤ k)
  | _, _ => true

theorem far_more {k : Nat} {K : Stack n} (h : far k K) : far (k+1) K := by
  induction K generalizing k with
  | nil => rfl
  | cons f K ih =>
    cases f with
    | arg x => exact ih h
    | gather o xs =>
      simp only [far,decide_eq_true_eq] at h ⊢
      omega
    | _ => rfl

theorem visit_far {K : Stack n} (h : far 0 K) (c : DeclName) : visit? c K = none := by
  rcases K with _ | ⟨f,K⟩
  · rfl
  cases f with
  | arg a =>
    rcases K with _ | ⟨f,K⟩
    · rfl
    cases f with
    | gather o zs => simp [far] at h
    | arg x =>
      rcases K with _ | ⟨f,K⟩
      · rfl
      cases f with
      | arg r =>
        rcases K with _ | ⟨f,K⟩
        · rfl
        cases f with
        | gather o zs => simp [far] at h
        | _ => rfl
      | _ => rfl
    | _ => rfl
  | _ => rfl

theorem quiet_far (t : Term n) {K : Stack n} (h : far 0 K) : Quiet t K := by
  induction t with
  | const c => exact visit_far h c
  | app f x hf _ => exact hf (K := .arg x :: K) (far_more h)
  | fst p hp => exact hp (K := .first :: K) rfl
  | snd p hp => exact hp (K := .second :: K) rfl
  | _ => trivial

theorem quiet_gather {x : Term n} (cell : ∀ j b y r,
      x ≠ .app (.app (.app (.const (collConsName j)) b) y) r)
    (empty : ∀ j b, x ≠ .app (.const (collNilName j)) b) (zs : List (Term n)) (K : Stack n) :
    Quiet x (.gather o zs :: K) := by
  cases x with
  | const c => rfl
  | fst p => exact quiet_far p rfl
  | snd p => exact quiet_far p rfl
  | app f x =>
    cases f with
    | const c =>
      change visit? c (.arg x :: .gather o zs :: K) = none
      cases found : collOf? collNilName c with
      | none => simp only [visit?,found,Option.map_none]
      | some j => exact absurd (by rw [collOf?_eq_some found]) (empty j x)
    | fst p => exact quiet_far p rfl
    | snd p => exact quiet_far p rfl
    | app f y =>
      cases f with
      | const c => rfl
      | fst p => exact quiet_far p rfl
      | snd p => exact quiet_far p rfl
      | app f b =>
        cases f with
        | const c =>
          change visit? c (.arg b :: .arg y :: .arg x :: .gather o zs :: K) = none
          cases found : collOf? collConsName c with
          | none => simp only [visit?,found,Option.map_none]
          | some j => exact absurd (by rw [collOf?_eq_some found]) (cell j b y x)
        | fst p => exact quiet_far p rfl
        | snd p => exact quiet_far p rfl
        | app f a => exact quiet_far f (K := .arg a :: .arg b :: .arg y :: .arg x :: _) rfl
        | _ => trivial
      | _ => trivial
    | _ => trivial
  | _ => trivial

theorem rigid_run {t : Term n} (hard : rigid L t) (calm : settled L t)
    (small : ∀ {s : Term n}, sizeOf s < sizeOf t → settled L s → run L n s [] = some (canon s))
    {K : Stack n} (free : Quiet t K) : run L n t K = plug L (run L) (canon t) K := by
  induction t with
  | var i => exact run_step _ _
  | const c => exact run_ordinary hard free
  | app f x hf _ =>
    obtain ⟨cf,cx,_⟩ := settled_app calm
    rw [run_app,hf hard cf (fun less => small (by simp only [Tm.app.sizeOf_spec]; omega)) free,
      plug_arg,small (by simp only [Tm.app.sizeOf_spec]; omega) cx]
    rfl
  | fst p hp =>
    simp only [settled,Bool.and_eq_true] at calm
    exact (run_step _ _).trans
      (hp hard calm.2 (fun less => small (by simp only [Tm.fst.sizeOf_spec]; omega)) free)
  | snd p hp =>
    simp only [settled,Bool.and_eq_true] at calm
    exact (run_step _ _).trans
      (hp hard calm.2 (fun less => small (by simp only [Tm.snd.sizeOf_spec]; omega)) free)
  | _ => cases hard

theorem mapM_canon {K : Stack n} {xs : List (Term n)}
    (each : ∀ x ∈ xs, run L n x K = some (canon x)) :
    (xs.mapM fun x => run L n x K) = some (xs.map canon) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons,each x List.mem_cons_self,
      ih fun y mem => each y (List.mem_cons_of_mem x mem)]
    rfl

/-! ### An operator with a law -/

section Operator

variable (ok : coherent L)
include ok

theorem canon_element (mem : o ∈ L) :
    canon (liftClosed o.element : Term n) = liftClosed o.element ∧
      ∀ a : Term n, canon a = liftClosed o.element → a = liftClosed o.element := by
  obtain ⟨a,form,_⟩ := (coherent_at ok mem).2.2.2.2
  rw [form]
  exact ⟨rfl,fun b h => canon_const.mp h⟩

theorem collection_of_canon (mem : o ∈ L) {x : Term n} (calm : settled L x) {ws : List (Term n)}
    (h : canon x = o.collection ws) : ∃ xs, x = o.collection xs := by
  cases x with
  | app f x =>
    obtain ⟨_,cx,_⟩ := settled_app calm
    change join (canon f) (canon x) = _ at h
    by_cases ex : Joins (canon f) (canon x)
    · obtain ⟨k,a,y,xs,one,two⟩ := ex
      rw [one,two,join_literal] at h
      have free := Option.isNone_iff_eq_none.mp
        (List.all_eq_true.mp (loose_literal ok k a (arrange k (y :: xs))) o mem)
      rw [CollectionLaw.members_iff.mpr h] at free
      cases free
    · rw [join_plain ex] at h
      obtain ⟨one,two⟩ := Tm.app.inj h
      obtain rfl := canon_const.mp one
      obtain ⟨a,xs,rfl,ha,_⟩ := literal_of_canon cx two
      obtain rfl := (canon_element ok mem).2 a ha
      exact ⟨xs,rfl⟩
  | _ => simp [canon,CollectionLaw.collection] at h

omit ok in
theorem alone_of_one {k : CollType} {xs : List (Term n)} (calm : ∀ x ∈ xs, settled L x)
    {w : Term n} (one : arrange k (xs.map canon) = [w]) : alone k xs := by
  have like : Alike k (xs.map canon) [w] := (arrange_alike k _).symm.trans (.of_eq one)
  have short (h : xs.map canon = [w]) : ∃ x, xs = [x] := by
    obtain ⟨x,rfl,_⟩ := List.map_eq_singleton_iff.mp h
    exact ⟨x,rfl⟩
  cases k with
  | vec => obtain ⟨x,rfl⟩ := short like; rfl
  | hashBag => obtain ⟨x,rfl⟩ := short (List.perm_singleton.mp like); rfl
  | hashSet =>
    have all (x : Term n) (mem : x ∈ xs) : canon x = w :=
      List.mem_singleton.mp ((like _).mp (List.mem_map_of_mem mem))
    cases xs with
    | nil => cases (like w).mpr (List.mem_singleton_self w)
    | cons x xs =>
      refine List.all_eq_true.mpr fun y mem => ?_
      have later := List.mem_cons_of_mem x mem
      exact (same_iff (calm x List.mem_cons_self) (calm y later)).mpr
        ((all x List.mem_cons_self).trans (all y later).symm)

/-- The law changes nothing in a settled collection. -/
theorem steady_value (mem : o ∈ L) {xs : List (Term n)} (calm : ∀ x ∈ xs, settled L x)
    (h : o.steady xs) : o.value (xs.map canon) = o.collection (arrange o.kind (xs.map canon)) := by
  simp only [CollectionLaw.steady,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,
    bne_iff_ne] at h
  obtain ⟨⟨each,filled⟩,several⟩ := h
  have bottom : ∀ v ∈ xs.map canon, o.flat v = [v] := by
    intro v here
    obtain ⟨x,inside,rfl⟩ := List.mem_map.mp here
    obtain ⟨unit,closed⟩ := each x inside
    rw [flat_other fun yes => ?_,ite_eq_right]
    · intro h
      obtain ⟨u,_,same⟩ := Option.map_eq_some_iff.mp h
      obtain rfl := canon_const.mp same.symm
      exact unit h
    · cases found : o.members? (canon x) with
      | none => rfl
      | some ws =>
        obtain ⟨ys,rfl⟩ := collection_of_canon ok mem (calm x inside)
          (CollectionLaw.members_iff.mp found)
        rw [yes,CollectionLaw.members_iff.mpr rfl] at closed
        cases closed
  unfold CollectionLaw.value
  rw [flat_bottom bottom]
  unfold CollectionLaw.simplest
  split
  · rename_i none
    obtain rfl := List.map_eq_nil_iff.mp (arrange_eq_nil.mp none)
    have alone : o.unit = Option.none := by simpa using filled
    rw [none]
    simp only [CollectionLaw.neutral,alone,Option.map_none,Option.getD_none]
  · rename_i w one
    rw [one]
    split
    · rename_i yes
      rw [yes,alone_of_one calm one] at several
      cases several
    · rfl
  · rfl

omit ok in
theorem cells_open {r : Term n} (none : unfoldCollLit r = none) (vs : List (Term n)) :
    unfoldCollLit (cells o vs r) = Option.none := by
  induction vs with
  | nil => exact none
  | cons v vs ih =>
    rw [cells,List.foldr_cons]
    change unfoldCollLit (join _ (cells o vs r)) = Option.none
    rw [join_plain]
    · simp only [unfoldCollLit,collOf_cons,ih]
    · rintro ⟨k,a,y,xs,_,form⟩
      rw [form,unfold_literal] at ih
      cases ih

omit ok in
/-- The rest of a collection is not known. -/
theorem open_end {x : Term n} (hard : rigid L x) (calm : settled L x)
    (none : unfoldCollLit x = none)
    (small : ∀ {s : Term n}, sizeOf s < sizeOf x → settled L s → run L n s [] = some (canon s))
    {zs : List (Term n)} (free : Quiet x [.gather o zs])
    (values : ∀ z ∈ zs, run L n z [] = some (canon z)) :
    run L n x [.gather o zs] =
      some (.app (.const o.carrier) (cells o (zs.map canon) (canon x))) := by
  have loose : loose L (.app (.const o.carrier) (cells o (zs.map canon) (canon x))) := by
    refine List.all_eq_true.mpr fun p here => Option.isNone_iff_eq_none.mpr ?_
    cases found : p.members? (.app (.const o.carrier) (cells o (zs.map canon) (canon x))) with
    | none => rfl
    | some ys =>
      have form := (Tm.app.inj (CollectionLaw.members_iff.mp found)).2
      have still := cells_open (o := o) (no_literal calm none) (zs.map canon)
      rw [form,unfold_literal] at still
      cases still
  rw [rigid_run hard calm small free]
  simp only [plug,rebuild,mapM_canon values,Option.bind_some,Option.filter_some,loose,ite_true]

omit ok in
theorem openTail_end {k : CollType} {a x : Term n} (tail : openTail L k a x)
    (cell : ∀ j b y r, x ≠ .app (.app (.app (.const (collConsName j)) b) y) r) :
    rigid L x ∧ (∀ j b, x ≠ .app (.const (collNilName j)) b) ∧ unfoldCollLit x = none := by
  unfold openTail at tail
  split at tail
  · rename_i c b y r
    split at tail
    · rename_i j found
      exact absurd (by rw [collOf?_eq_some found]) (cell j b y r)
    · rename_i found
      refine ⟨tail,fun j b h => ?_,?_⟩
      · cases (Tm.app.inj h).1
      · simp only [unfoldCollLit,found]
  · rename_i c b
    simp only [Bool.and_eq_true,Option.isNone_iff_eq_none] at tail
    refine ⟨tail.2,fun j b h => ?_,?_⟩
    · obtain rfl := Tm.const.inj (Tm.app.inj h).1
      rw [collOf_nil] at tail
      cases tail.1
    · simp only [unfoldCollLit,tail.1]
  · rename_i first second
    refine ⟨tail,fun j b h => second _ _ h,?_⟩
    unfold unfoldCollLit
    split
    · rename_i c b
      exact absurd rfl (second c b)
    · rename_i c b y r
      exact absurd rfl (first c b y r)
    · rfl

/-- The members before an unknown rest keep their order. -/
theorem open_run (mem : o ∈ L) {x : Term n}
    (tail : openTail L o.kind (liftClosed o.element) x) (calm : settled L x)
    (small : ∀ {s : Term n}, sizeOf s < sizeOf x → settled L s → run L n s [] = some (canon s))
    {zs : List (Term n)} (values : ∀ z ∈ zs, run L n z [] = some (canon z)) :
    run L n x [.gather o zs] =
      some (.app (.const o.carrier) (cells o (zs.map canon) (canon x))) := by
  induction x with
  | app f r _ hr =>
    by_cases cell : ∃ j b y, f = .app (.app (.const (collConsName j)) b) y
    · obtain ⟨j,b,y,rfl⟩ := cell
      simp only [openTail,collOf_cons,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at tail
      obtain ⟨⟨rfl,rfl⟩,tail⟩ := tail
      obtain ⟨first,cr,_⟩ := settled_app calm
      have cy := (settled_app first).2.1
      rw [run_app,run_app,run_app,run_cons ok,run_element ok mem,Option.bind_some,
        ite_eq_left ⟨mem,rfl,rfl⟩,hr tail cr
          (fun less => small (by simp only [Tm.app.sizeOf_spec]; omega))
          (zs := zs ++ [y])]
      · rw [List.map_append]
        simp only [cells,List.foldr_append]
        have shown :
            canon (.app (.app (.app (.const (collConsName o.kind)) (liftClosed o.element)) y) r) =
              join (.app (.app (.const (collConsName o.kind)) (liftClosed o.element)) (canon y))
                (canon r) := by
          change join (.app (.app (.const (collConsName o.kind)) (canon (liftClosed o.element)))
            (canon y)) (canon r) = _
          rw [(canon_element ok mem).1]
        rw [shown]
        rfl
      · intro z here
        rcases List.mem_append.mp here with old | new
        · exact values z old
        · obtain rfl := List.mem_singleton.mp new
          exact small (by simp only [Tm.app.sizeOf_spec]; omega) cy
    · have bare : ∀ j b y r', Tm.app f r ≠ .app (.app (.app (.const (collConsName j)) b) y) r' :=
        fun j b y _ h => cell ⟨j,b,y,(Tm.app.inj h).1⟩
      obtain ⟨hard,empty,none⟩ := openTail_end tail bare
      exact open_end hard calm none small (quiet_gather bare empty zs []) values
  | _ =>
    obtain ⟨hard,empty,none⟩ := openTail_end tail fun _ _ _ _ h => by cases h
    exact open_end hard calm none small
      (quiet_gather (fun _ _ _ _ h => by cases h) empty zs []) values

/-! ### Settled terms are their own values -/

theorem inert_rigid {f x : Term n} (still : inert L f x)
    (free : ∀ c o, f = .const c → lawAt L c ≠ some o) : rigid L f := by
  unfold inert at still
  split at still
  · rename_i c
    split at still
    · rename_i o found
      exact absurd found (free c o rfl)
    · rename_i none
      simp only [rigid,ordinary,none,Option.isNone_none,Bool.true_and]
      exact still
  · rename_i c a y
    split at still
    · rename_i k found
      rw [collOf?_eq_some found]
      exact ordinary_cell ok (isCell_cons k)
    · exact still
  · exact still

theorem settled_run {t : Term n} (calm : settled L t) : run L n t [] = some (canon t) := by
  generalize size : sizeOf t = k
  induction k using Nat.strong_induction_on generalizing n t with
  | _ k ih =>
    subst size
    have small {m : Nat} {s : Term m} (less : sizeOf s < sizeOf t) (c : settled L s) :
        run L m s [] = some (canon s) := ih _ less c rfl
    cases t with
    | var i => exact (run_step _ _).trans (plug_done (loose_of fun _ => rfl))
    | head u => exact run_step _ _
    | const c =>
      rw [run_step]
      simp only [step,constant]
      split
      · rfl
      · split
        · rfl
        · exact plug_done (loose_of fun _ => rfl)
    | pi a b =>
      simp only [settled,Bool.and_eq_true] at calm
      rw [run_step]
      simp only [step,small (s := a) (by simp only [Tm.pi.sizeOf_spec]; omega) calm.1,
        small (s := b) (by simp only [Tm.pi.sizeOf_spec]; omega) calm.2]
      rfl
    | sigma a b =>
      simp only [settled,Bool.and_eq_true] at calm
      rw [run_step]
      simp only [step,small (s := a) (by simp only [Tm.sigma.sizeOf_spec]; omega) calm.1,
        small (s := b) (by simp only [Tm.sigma.sizeOf_spec]; omega) calm.2]
      rfl
    | id a x y =>
      simp only [settled,Bool.and_eq_true] at calm
      rw [run_step]
      simp only [step,small (s := a) (by simp only [Tm.id.sizeOf_spec]; omega) calm.1.1,
        small (s := x) (by simp only [Tm.id.sizeOf_spec]; omega) calm.1.2,
        small (s := y) (by simp only [Tm.id.sizeOf_spec]; omega) calm.2]
      rfl
    | lam b =>
      rw [run_step]
      simp only [step,small (s := b) (by simp only [Tm.lam.sizeOf_spec]; omega) calm]
      rfl
    | refl x =>
      rw [run_step]
      simp only [step,small (s := x) (by simp only [Tm.refl.sizeOf_spec]; omega) calm]
      rfl
    | pair x y =>
      simp only [settled,Bool.and_eq_true] at calm
      rw [run_step]
      simp only [step,small (s := x) (by simp only [Tm.pair.sizeOf_spec]; omega) calm.1,
        small (s := y) (by simp only [Tm.pair.sizeOf_spec]; omega) calm.2]
      rfl
    | fst p =>
      have hard : rigid L (.fst p) := by
        simp only [settled,Bool.and_eq_true] at calm
        exact calm.1
      rw [rigid_run hard calm (fun less c => small less c) (quiet_far _ rfl)]
      exact plug_done (loose_of fun _ => rfl)
    | snd p =>
      have hard : rigid L (.snd p) := by
        simp only [settled,Bool.and_eq_true] at calm
        exact calm.1
      rw [rigid_run hard calm (fun less c => small less c) (quiet_far _ rfl)]
      exact plug_done (loose_of fun _ => rfl)
    | app f x =>
      obtain ⟨_,cx,still⟩ := settled_app calm
      by_cases op : ∃ c o, f = .const c ∧ lawAt L c = some o
      · obtain ⟨c,o,rfl,found⟩ := op
        obtain ⟨mem,rfl⟩ := lawAt_some found
        simp only [inert,found] at still
        have one := (canon_element (n := n) ok mem).1
        cases lit : unfoldCollLit x with
        | some v =>
          obtain ⟨j,b,xs⟩ := v
          simp only [lit,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at still
          obtain ⟨⟨rfl,rfl⟩,steady⟩ := still
          obtain rfl := unfoldCollLit_eq lit
          have calm := (settled_literal cx).2
          change run L n (o.collection xs) [] =
            some (join (.const o.carrier) (canon (collLit _ _ xs)))
          rw [run_collection ok mem,mapM_canon fun y here => small (by
              have := smaller o.kind (liftClosed o.element) y here
              simp only [Tm.app.sizeOf_spec]; omega) (calm y here),Option.map_some,
            steady_value ok mem calm steady,canon_literal,one]
          rfl
        | none =>
          simp only [lit] at still
          have enter : run L n (.app (.const o.carrier) x) [] = run L n x [.gather o []] := by
            rw [run_app,run_step]
            simp only [step,constant,found]
          rw [enter,open_run ok mem still cx
            (fun less c => small (by simp only [Tm.app.sizeOf_spec]; omega) c)
            fun _ h => by cases h]
          rfl
      · have hard : rigid L f := inert_rigid ok still fun c o h found => op ⟨c,o,h,found⟩
        have hard : rigid L (.app f x) := hard
        rw [rigid_run hard calm (fun less c => small less c) (quiet_far _ rfl)]
        refine plug_done (List.all_eq_true.mpr fun o mem => Option.isNone_iff_eq_none.mpr ?_)
        cases found : o.members? (canon (.app f x)) with
        | none => rfl
        | some ws =>
          obtain ⟨ys,form⟩ := collection_of_canon ok mem calm
            (CollectionLaw.members_iff.mp found)
          exact absurd ⟨o.carrier,o,(Tm.app.inj form).1,(coherent_at ok mem).1⟩ op

end Operator

end Values

/-! ### Values decide which settled terms display one another -/

open Values in
/-- Settled terms that display one another are the same. -/
theorem same_of_related {T : Theory} {n : Nat} (read : lawsRead T) (ok : coherent (laws T))
    {x y : Term n} (hx : settled (laws T) x) (hy : settled (laws T) y) (h : Related T x y) :
    same x y := by
  have value := related_run read ok h []
  rw [settled_run ok hx,settled_run ok hy] at value
  exact (same_iff hx hy).mpr (Option.some.inj value)

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display
