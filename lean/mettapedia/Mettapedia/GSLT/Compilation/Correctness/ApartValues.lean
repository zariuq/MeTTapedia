module

public import Mettapedia.GSLT.Compilation.Correctness.SettledValues
public import Mettapedia.GSLT.Compilation.Correctness.UnknownRests

/-!
# Terms with unknown rests have different values

If the test for inequality succeeds on two settled terms with unknown rests,
their values differ for all collections that are put in the place of the
rests, and also if a rest stays unknown.

An inequality compares two terms after the laws have been applied to them,
and this is a display. So an inequality never holds between a term and one
that it displays. Of two complete terms that become settled it holds exactly
if they do not display one another.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.OSLF.MeTTaIL.Syntax (CollType GrammarRule)
open Mettapedia.Algebra.Collections.Unification (Word)
open Mettapedia.Algebra.Collections.Apartness (listed mem_listed setApart_sound bagApart_sound
  listApart_sound)
open CollectionLaw (smaller flat_other)
open ConstructorNames (collLit unfoldCollLit unfoldCollLit_iff unfoldCollLit_eq collOf?
  collOf?_eq_some collNilName collConsName collOf_nil collOf_cons subst_collLit)

local notation "elements" => Mettapedia.Algebra.Collections.Apartness.elements

namespace Values

variable {L : List CollectionLaw} {o : CollectionLaw} {n m : Nat}

/-! ### A term at which nothing computes, in its surroundings -/

theorem not_operator (ok : coherent L) {c : DeclName} (free : ordinary L c) (mem : o ∈ L) :
    c ≠ o.carrier := by
  rintro rfl
  simp only [ordinary,(coherent_at ok mem).1,Option.isNone_some,Bool.false_and,
    Bool.false_eq_true] at free

private theorem plug_last {v u : Term n} (h : plug L (run L) v [] = some u) : v = u :=
  Option.some.inj (Option.filter_eq_some_iff.mp h).1

/-- The value of a rigid term is no operator with a law. -/
theorem loose_join (ok : coherent L) {f v : Term n} (hard : rigid L f)
    (named : ∀ c, v = .const c → f = .const c) (w : Term n) : loose L (join v w) := by
  by_cases ex : Joins v w
  · obtain ⟨k,a,y,xs,rfl,rfl⟩ := ex
    rw [join_literal]
    exact loose_literal ok ..
  · rw [join_plain ex]
    refine List.all_eq_true.mpr fun o mem => Option.isNone_iff_eq_none.mpr ?_
    cases found : o.members? (.app v w) with
    | none => rfl
    | some ys =>
      obtain rfl := named _ (Tm.app.inj (CollectionLaw.members_iff.mp found)).1
      exact absurd rfl (not_operator ok hard mem)

/-- If no law gathers the head of a rigid term, its value is completed with
the values of what surrounds it. -/
theorem rigid_value (ok : coherent L) {t : Term n} (hard : rigid L t) :
    (∀ {K : Stack n}, Quiet t K →
      run L n t K = (run L n t []).bind fun v => plug L (run L) v K) ∧
    ∀ c, run L n t [] = some (.const c) → t = .const c := by
  induction t with
  | var i =>
    have whole : run L _ (.var i) [] = some (.var i) :=
      (run_step _ _).trans (plug_done (loose_of fun _ => rfl))
    refine ⟨fun {K} _ => ?_,fun c h => ?_⟩
    · rw [whole]
      exact run_step _ _
    · rw [whole] at h
      cases h
  | @const n d =>
    have free : loose L (.const d : Term n) := loose_of fun _ => rfl
    have whole : run L _ (.const d) [] = some (.const d) :=
      (run_ordinary hard rfl).trans (plug_done free)
    refine ⟨fun {K} free => ?_,fun c h => ?_⟩
    · rw [whole]
      exact run_ordinary hard free
    · rw [whole] at h
      exact Option.some.inj h
  | app f x hf _ =>
    obtain ⟨value,named⟩ := hf hard
    have enter {K : Stack _} (quiet : Quiet f (.arg x :: K)) : run L _ (.app f x) K =
        (run L _ f []).bind fun v => (run L _ x []).bind fun w => plug L (run L) (join v w) K := by
      rw [run_app,value quiet]
      exact congrArg _ (funext fun v => plug_arg ..)
    have whole := enter (K := []) (quiet_far f rfl)
    refine ⟨fun {K} quiet => ?_,fun c h => ?_⟩
    · rw [enter quiet,whole]
      cases hv : run L _ f [] with
      | none => rfl
      | some v =>
        simp only [Option.bind_some]
        cases run L _ x [] with
        | none => rfl
        | some w =>
          simp only [Option.bind_some,plug_done (loose_join (f := f) ok hard
            (fun c h => named c (hv.trans (congrArg some h))) w)]
    · rw [whole] at h
      obtain ⟨v,_,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨w,_,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨g,y,form⟩ := join_app v w
      cases form.symm.trans (plug_last h)
  | fst p hp =>
    obtain ⟨value,_⟩ := hp hard
    have enter {K : Stack _} (quiet : Quiet p (.first :: K)) : run L _ (.fst p) K =
        (run L _ p []).bind fun v => plug L (run L) (.fst v) K := (run_step _ _).trans (value quiet)
    have whole := enter (K := []) (quiet_far p rfl)
    refine ⟨fun {K} quiet => ?_,fun c h => ?_⟩
    · rw [enter quiet,whole]
      cases run L _ p [] with
      | none => rfl
      | some v => simp only [Option.bind_some,plug_done (loose_of (v := .fst v) fun _ => rfl)]
    · rw [whole] at h
      obtain ⟨v,_,h⟩ := Option.bind_eq_some_iff.mp h
      cases plug_last h
  | snd p hp =>
    obtain ⟨value,_⟩ := hp hard
    have enter {K : Stack _} (quiet : Quiet p (.second :: K)) : run L _ (.snd p) K =
        (run L _ p []).bind fun v => plug L (run L) (.snd v) K := (run_step _ _).trans (value quiet)
    have whole := enter (K := []) (quiet_far p rfl)
    refine ⟨fun {K} quiet => ?_,fun c h => ?_⟩
    · rw [enter quiet,whole]
      cases run L _ p [] with
      | none => rfl
      | some v => simp only [Option.bind_some,plug_done (loose_of (v := .snd v) fun _ => rfl)]
    · rw [whole] at h
      obtain ⟨v,_,h⟩ := Option.bind_eq_some_iff.mp h
      cases plug_last h
  | _ => cases hard

/-- An application whose function is rigid has the application of the values
as its value, unless the argument continues a literal collection. -/
theorem rigid_app (ok : coherent L) {f x v : Term n} (hard : rigid L f)
    (h : run L n (.app f x) [] = some v) :
    ∃ g y, run L n f [] = some g ∧ run L n x [] = some y ∧ v = join g y := by
  rw [run_app,(rigid_value ok hard).1 (quiet_far f rfl)] at h
  obtain ⟨g,one,h⟩ := Option.bind_eq_some_iff.mp h
  rw [plug_arg] at h
  obtain ⟨y,two,h⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨g,y,one,two,(plug_last h).symm⟩

/-- Terms that display one another have instances with the same values. -/
theorem related_run_at {T : Theory} (read : lawsRead T) (ok : coherent (laws T)) {x y : Term n}
    (h : Related T x y) (σ : Sub Tower.Head n m) (K : Stack m) :
    run (laws T) m (subst σ x) K = run (laws T) m (subst σ y) K := by
  have go {x y : Term n} (h : Relation.ReflTransGen (Near (laws T) n) x y) {v : Term m}
      (value : run (laws T) m (subst σ y) K = some v) :
      run (laws T) m (subst σ x) K = some v := by
    induction h with
    | refl => exact value
    | tail _ near ih => exact ih ((near.placed fun i => .same (σ i)).run value)
  have both := near_related read ok h
  exact Option.ext fun v => ⟨go both.2,go both.1⟩

theorem rigid_first (ok : coherent L) {p v : Term n} (hard : rigid L p)
    (h : run L n (.fst p) [] = some v) : ∃ q, run L n p [] = some q ∧ v = .fst q := by
  rw [show run L n (.fst p) [] = run L n p [.first] from run_step _ _,
    (rigid_value ok hard).1 (quiet_far p rfl)] at h
  obtain ⟨q,one,h⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨q,one,(plug_last h).symm⟩

theorem rigid_second (ok : coherent L) {p v : Term n} (hard : rigid L p)
    (h : run L n (.snd p) [] = some v) : ∃ q, run L n p [] = some q ∧ v = .snd q := by
  rw [show run L n (.snd p) [] = run L n p [.second] from run_step _ _,
    (rigid_value ok hard).1 (quiet_far p rfl)] at h
  obtain ⟨q,one,h⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨q,one,(plug_last h).symm⟩

/-- The value of a rigid term has the same head. -/
theorem rigid_head (ok : coherent L) {t : Term n} (hard : rigid L t) :
    ∀ {v : Term n}, run L n t [] = some v → headName? v = headName? t := by
  induction t with
  | var i =>
    intro v h
    rw [settled_run ok (t := .var i) rfl] at h
    cases h
    rfl
  | const c =>
    intro v h
    rw [settled_run ok (t := .const c) rfl] at h
    cases h
    rfl
  | app f x ih _ =>
    intro v h
    obtain ⟨g,y,one,_,rfl⟩ := rigid_app (f := f) ok hard h
    refine Eq.trans ?_ (ih hard one)
    by_cases ex : Joins g y
    · obtain ⟨k,a,z,xs,rfl,rfl⟩ := ex
      rw [join_literal]
      cases form : arrange k (z :: xs) with
      | nil => exact absurd (arrange_eq_nil.mp form) (List.cons_ne_nil _ _)
      | cons z zs => rfl
    · rw [join_plain ex]
      rfl
  | fst p _ =>
    intro v h
    obtain ⟨_,_,rfl⟩ := rigid_first (p := p) ok hard h
    rfl
  | snd p _ =>
    intro v h
    obtain ⟨_,_,rfl⟩ := rigid_second (p := p) ok hard h
    rfl
  | _ => cases hard

end Values

namespace Unknown

open Values

variable {L : List CollectionLaw} {o : CollectionLaw} {n m : Nat}

/-! ### Collections in the place of rests -/

/-- The substitution puts listed collections in the place of some of these
variables and leaves all others as they are. -/
def Fills (W : Fin n → Bool) (σ : Sub Tower.Head n n) : Prop :=
  ∀ i, σ i = .var i ∨ W i ∧ ∃ k a xs, σ i = collLit k a xs

namespace Fills

variable {W : Fin n → Bool} {σ : Sub Tower.Head n n}

theorem none : Fills W ids := fun _ => .inl rfl

theorem lift (fills : Fills W σ) : Fills (up W) (liftSub σ) := by
  intro i
  refine Fin.cases (.inl rfl) (fun j => ?_) i
  change rename wk (σ j) = _ ∨ W j ∧ ∃ k a xs, rename wk (σ j) = collLit k a xs
  rcases fills j with same | ⟨inside,k,a,xs,form⟩
  · rw [same]
    exact .inl rfl
  · rw [form,← subst_renSub,subst_collLit]
    exact .inr ⟨inside,_,_,_,rfl⟩

/-- A term in which no rest occurs is not changed. -/
theorem unused {x : Term n} : ∀ {W : Fin n → Bool} {σ : Sub Tower.Head n n}, Fills W σ →
    occurs false W x = false → subst σ x = x := by
  induction x with
  | var i =>
    intro W σ fills gone
    rcases fills i with same | ⟨inside,_⟩
    · exact same
    · exact absurd (inside.symm.trans gone) (by decide)
  | const c => exact fun _ _ => rfl
  | head u => exact fun _ _ => rfl
  | pi a b ha hb | sigma a b ha hb =>
    intro W σ fills gone
    simp only [occurs,Bool.or_eq_false_iff] at gone
    simp only [subst,ha fills gone.1,hb fills.lift gone.2]
  | id a x y ha hx hy =>
    intro W σ fills gone
    simp only [occurs,Bool.or_eq_false_iff] at gone
    simp only [subst,ha fills gone.1,hx fills gone.2.1,hy fills gone.2.2]
  | lam b hb =>
    intro W σ fills gone
    simp only [subst,hb fills.lift gone]
  | app f x hf hx =>
    intro W σ fills gone
    simp only [occurs,Bool.false_and,Bool.false_or,Bool.or_eq_false_iff] at gone
    simp only [subst,hf fills gone.1,hx fills gone.2]
  | pair x y hx hy =>
    intro W σ fills gone
    simp only [occurs,Bool.or_eq_false_iff] at gone
    simp only [subst,hx fills gone.1,hy fills gone.2]
  | fst p hp | snd p hp | refl p hp =>
    intro W σ fills gone
    simp only [subst,hp fills gone]

variable (fills : Fills W σ)
include fills

theorem rigid (ok : coherent L) {t : Term n} (hard : rigid L t) : rigid L (subst σ t) := by
  induction t with
  | var i =>
    rcases fills i with same | ⟨_,k,a,xs,form⟩
    · change Display.rigid L (σ i) = true
      rw [same]
      rfl
    · change Display.rigid L (σ i) = true
      rw [form]
      cases xs with
      | nil => exact ordinary_cell ok (isCell_nil k)
      | cons x xs => exact ordinary_cell ok (isCell_cons k)
  | const c => exact hard
  | app f x hf _ => exact hf fills hard
  | fst p hp => exact hp fills hard
  | snd p hp => exact hp fills hard
  | _ => cases hard

theorem const {t : Term n} {c : DeclName} (h : subst σ t = .const c) : t = .const c := by
  cases t with
  | var i =>
    have h : σ i = .const c := h
    rcases fills i with same | ⟨_,k,a,xs,form⟩
    · cases same.symm.trans h
    · obtain ⟨_,_,app⟩ := literal_app k a xs
      cases app.symm.trans (form.symm.trans h)
  | const d => exact h
  | _ => cases h

/-- No literal collection arises from a term that is neither one nor a
variable. -/
theorem no_cell {t : Term n} (other : ∀ i, t ≠ .var i)
    (cell : ∀ j b y r, t ≠ .app (.app (.app (.const (collConsName j)) b) y) r)
    (empty : ∀ j b, t ≠ .app (.const (collNilName j)) b) :
    (∀ j b y r, subst σ t ≠ .app (.app (.app (.const (collConsName j)) b) y) r) ∧
      ∀ j b, subst σ t ≠ .app (.const (collNilName j)) b := by
  cases t with
  | var i => exact absurd rfl (other i)
  | app f x =>
    refine ⟨fun j b y r h => ?_,fun j b h => ?_⟩
    · have h := (Tm.app.inj h).1
      cases f with
      | var i =>
        have h : σ i = _ := h
        rcases fills i with same | ⟨_,k,a,xs,form⟩
        · cases same.symm.trans h
        · cases xs with
          | nil => cases (Tm.app.inj (form.symm.trans h)).1
          | cons x xs => cases (Tm.app.inj (Tm.app.inj (form.symm.trans h)).1).1
      | app g y' =>
        have h := (Tm.app.inj h).1
        cases g with
        | var i =>
          have h : σ i = _ := h
          rcases fills i with same | ⟨_,k,a,xs,form⟩
          · cases same.symm.trans h
          · cases xs with
            | nil =>
              have names := congrArg (collOf? collNilName)
                (Tm.const.inj (Tm.app.inj (form.symm.trans h)).1)
              rw [collOf_nil,nil_of_cons] at names
              cases names
            | cons x xs => cases (Tm.app.inj (form.symm.trans h)).1
        | app c a =>
          obtain rfl := fills.const (Tm.app.inj h).1
          exact cell j a y' x rfl
        | _ => cases h
      | _ => cases h
    · obtain rfl := fills.const (Tm.app.inj h).1
      exact empty j x rfl
  | _ => exact ⟨fun _ _ _ _ h => (by cases h),fun _ _ h => (by cases h)⟩

end Fills

/-! ### The members of a value -/

/-- The members of a value that is read as a collection. -/
def opened (i : CollType) (o : Option CollectionLaw) (b : Bool) (v : Term n) : List (Term n) :=
  (spread (fun _ => true) i o b v).map (Sum.elim id Prod.snd)

section Opened

variable {i : CollType} {p : Option CollectionLaw}

theorem opened_cell (a u r : Term n) :
    opened i p true (.app (.app (.app (.const (collConsName i)) a) u) r) =
      opened i p false u ++ opened i p true r := by
  simp only [opened,spread,ite_true,List.map_append]

theorem opened_literal (a : Term n) (xs : List (Term n)) :
    opened i p true (collLit i a xs) = xs.flatMap (opened i p false) := by
  induction xs with
  | nil =>
    change opened i p true (.app (.const (collNilName i)) a) = []
    simp only [opened,spread,ite_true,List.map_nil]
  | cons x xs ih =>
    rw [List.flatMap_cons,← ih]
    exact opened_cell a x _

theorem opened_plain (v : Term n) : opened i none false v = [v] := by
  simp only [opened,spread_plain,List.map_cons,List.map_nil,Sum.elim_inl,id]

/-- A new member is one more member of the value. -/
theorem opened_join (a u r : Term n) :
    Alike i (opened i p true (join (.app (.app (.const (collConsName i)) a) u) r))
      (opened i p false u ++ opened i p true r) := by
  by_cases ex : Joins (.app (.app (.const (collConsName i)) a) u) r
  · obtain ⟨k,b,y,xs,one,rfl⟩ := ex
    obtain ⟨two,rfl⟩ := Tm.app.inj one
    obtain ⟨three,rfl⟩ := Tm.app.inj two
    have same := congrArg (collOf? collConsName) (Tm.const.inj three)
    rw [collOf_cons,collOf_cons] at same
    obtain rfl := Option.some.inj same
    rw [join_literal,opened_literal,opened_literal]
    exact (arrange_alike i (u :: xs)).flatMap _
  · rw [join_plain ex,opened_cell]
    exact .refl _ _

/-- The members in front of an unknown rest. -/
theorem opened_cells {o : CollectionLaw} (vs : List (Term n)) (r : Term n) :
    Alike o.kind (opened o.kind p true (cells o vs r))
      (vs.flatMap (opened o.kind p false) ++ opened o.kind p true r) := by
  induction vs with
  | nil => exact .refl _ _
  | cons v vs ih =>
    rw [List.flatMap_cons,List.append_assoc]
    change Alike o.kind (opened o.kind p true (join (.app (.app (.const (collConsName o.kind))
      (liftClosed o.element)) v) (cells o vs r))) _
    exact (opened_join ..).trans ((Alike.refl _ _).append ih)

theorem opened_operator (s : Term n) :
    opened o.kind (some o) false (.app (.const o.carrier) s) = opened o.kind (some o) true s := by
  simp [opened,spread]

/-- The members at the bottom, each opened where it ends in an unknown rest. -/
theorem opened_flat (yes : o.flatten) (v : Term n) :
    opened o.kind (some o) false v = (o.flat v).flatMap (opened o.kind (some o) false) := by
  generalize size : sizeOf v = k
  induction k using Nat.strong_induction_on generalizing v with
  | _ k ih =>
    subst size
    cases found : o.members? v with
    | some ys =>
      obtain rfl := CollectionLaw.members_iff.mp found
      rw [CollectionLaw.flat_collection yes,List.flatMap_assoc,CollectionLaw.collection,
        opened_operator,opened_literal]
      refine List.flatMap_congr fun y mem => ih _ ?_ y rfl
      have := smaller o.kind (liftClosed o.element) y mem
      simp only [CollectionLaw.collection,Tm.app.sizeOf_spec]
      omega
    | none =>
      rw [flat_other fun _ => found]
      split
      · rename_i unit
        obtain ⟨u,named,rfl⟩ := Option.map_eq_some_iff.mp unit
        simp [opened,spread,named]
      · simp

/-- The members of the value of an operator are the members of the values. -/
theorem opened_value (yes : o.flatten) (vs : List (Term n)) :
    Alike o.kind (opened o.kind (some o) false (o.value vs))
      (vs.flatMap (opened o.kind (some o) false)) := by
  rw [opened_flat yes]
  refine ((CollectionLaw.flat_value yes vs).flatMap _).trans (.of_eq ?_)
  rw [List.flatMap_assoc]
  exact List.flatMap_congr fun v _ => (opened_flat yes v).symm

end Opened

/-! ### Terms whose outermost constructor no rest changes -/

section Values

variable {W : Fin n → Bool} {σ : Sub Tower.Head n n}

theorem stiff_head (fills : Fills W σ) {t : Term n} (still : stiff L W t) {c : DeclName}
    (named : headName? (subst σ t) = some c) : isCell c = false := by
  induction t with
  | var i =>
    rcases fills i with same | ⟨inside,_⟩
    · change headName? (σ i) = _ at named
      rw [same] at named
      cases named
    · simp only [stiff,inside,Bool.not_true,Bool.false_eq_true] at still
  | const d =>
    obtain rfl := Option.some.inj named
    exact Bool.not_eq_true' _ |>.mp (Bool.and_eq_true_iff.mp still).2
  | app f x ih _ => exact ih fills still named
  | fst p _ => cases named
  | snd p _ => cases named
  | _ => cases still

theorem stiff_rigid (ok : coherent L) {f x : Term n} (calm : settled L (.app f x))
    (still : stiff L W f) : rigid L f := by
  refine inert_rigid ok (settled_app calm).2.2 fun c o h found => ?_
  subst h
  simp only [stiff,found,Option.isNone_some,Bool.false_and,Bool.false_eq_true] at still

/-- The value has the constructor of the term, and its parts are the values of
the parts. -/
theorem sure_value (ok : coherent L) (fills : Fills W σ) {x v : Term n} (calm : settled L x)
    (still : sure L W x) (h : run L n (subst σ x) [] = some v) :
    top v = top x ∧
      List.Forall₂ (fun p q => run L n (subst σ p) [] = some q) (below x).1 (below v).1 ∧
      List.Forall₂ (fun p q => run L (n+1) (subst (liftSub σ) p) [] = some q)
        (below x).2 (below v).2 := by
  cases x with
  | var i =>
    rcases fills i with same | ⟨inside,_⟩
    · change run L n (σ i) [] = some v at h
      rw [same,settled_run ok (t := .var i) rfl] at h
      cases h
      exact ⟨rfl,.nil,.nil⟩
    · simp only [sure,inside,Bool.not_true,Bool.false_eq_true] at still
  | const c =>
    rw [show subst σ (.const c) = .const c from rfl,settled_run ok (t := .const c) rfl] at h
    cases h
    exact ⟨rfl,.nil,.nil⟩
  | head u =>
    rw [show subst σ (.head u) = .head u from rfl,settled_run ok (t := .head u) rfl] at h
    cases h
    exact ⟨rfl,.nil,.nil⟩
  | pi a b =>
    rw [subst,run_step] at h
    obtain ⟨a',one,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b',two,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨rfl,.cons one .nil,.cons two .nil⟩
  | sigma a b =>
    rw [subst,run_step] at h
    obtain ⟨a',one,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b',two,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨rfl,.cons one .nil,.cons two .nil⟩
  | id a y z =>
    rw [subst,run_step] at h
    obtain ⟨a',one,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y',two,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z',three,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨rfl,.cons one (.cons two (.cons three .nil)),.nil⟩
  | lam b =>
    rw [subst,run_step] at h
    obtain ⟨b',one,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨rfl,.nil,.cons one .nil⟩
  | pair y z =>
    rw [subst,run_step] at h
    obtain ⟨y',one,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z',two,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨rfl,.cons one (.cons two .nil),.nil⟩
  | refl y =>
    rw [subst,run_step] at h
    obtain ⟨y',one,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨rfl,.cons one .nil,.nil⟩
  | app f u =>
    have hard := fills.rigid ok (stiff_rigid ok calm still)
    obtain ⟨g,y,one,two,rfl⟩ := rigid_app ok hard h
    rw [join_plain]
    · exact ⟨rfl,.cons one (.cons two .nil),.nil⟩
    · rintro ⟨k,a,z,xs,rfl,_⟩
      have named := (rigid_head ok hard one).symm
      have := stiff_head fills still named
      rw [isCell_cons] at this
      cases this
  | fst p =>
    have hard := (Bool.and_eq_true_iff.mp calm).1
    obtain ⟨q,one,rfl⟩ := rigid_first ok (fills.rigid ok hard) h
    exact ⟨rfl,.cons one .nil,.nil⟩
  | snd p =>
    have hard := (Bool.and_eq_true_iff.mp calm).1
    obtain ⟨q,one,rfl⟩ := rigid_second ok (fills.rigid ok hard) h
    exact ⟨rfl,.cons one .nil,.nil⟩

end Values

/-! ### The values of the listed members -/

section Members

variable (L) (σ : Sub Tower.Head n n)

/-- The value of a term for these values of the rests. -/
noncomputable def valueAt (t : Term n) : Term n :=
  (run L n (subst σ t) []).getD (.const .anonymous)

/-- What an unknown part lists. -/
noncomputable def filledWith (i : CollType) (o : Option CollectionLaw) (p : Bool × Term n) :
    List (Term n) := opened i o p.1 (valueAt L σ p.2)

/-- All parts have a value. -/
def Valued (w : Word (Term n) (Bool × Term n)) : Prop :=
  ∀ s ∈ w, ∃ v, run L n (subst σ (Sum.elim id Prod.snd s)) [] = some v

variable {L σ} {W : Fin n → Bool} {i : CollType} {known : Term n → Bool}

theorem valueAt_eq {t v : Term n} (h : run L n (subst σ t) [] = some v) : valueAt L σ t = v := by
  rw [valueAt,h,Option.getD_some]

/-- The value of a literal collection has the members that its term lists. -/
theorem chain_value (ok : coherent L) (size : Nat) : ∀ {t v : Term n}, sizeOf t < size →
    run L n (subst σ t) [] = some v →
      Alike i (opened i none true v)
        (elements (valueAt L σ) (filledWith L σ i none) (spread known i none true t)) ∧
      Valued L σ (spread known i none true t) := by
  induction size with
  | zero => intro _ _ small; omega
  | succ size ih =>
    intro t v small h
    rcases spread_chain known i none t with ⟨a,u,r,rfl,form⟩ | ⟨a,rfl,form⟩ | ⟨_,_,form⟩
    · have cell : rigid L (.const (collConsName i) : Term n) := ordinary_cell ok (isCell_cons i)
      obtain ⟨_,r',first,hr,rfl⟩ := rigid_app
        (f := .app (.app (.const (collConsName i)) (subst σ a)) (subst σ u)) ok cell h
      obtain ⟨_,u',second,hu,rfl⟩ := rigid_app (f := .app (.const (collConsName i)) (subst σ a))
        ok cell first
      obtain ⟨_,a',third,_,rfl⟩ := rigid_app ok cell second
      rw [settled_run ok (t := .const (collConsName i)) rfl] at third
      cases third
      simp only [Tm.app.sizeOf_spec] at small
      obtain ⟨like,all⟩ := ih (by omega) hr
      rw [form,spread_plain]
      refine ⟨(opened_join a' u' r').trans ?_,List.forall_mem_cons.mpr ⟨⟨u',hu⟩,all⟩⟩
      rw [opened_plain,List.singleton_append,List.singleton_append]
      change Alike i _ (valueAt L σ u :: _)
      rw [valueAt_eq hu]
      exact (Alike.refl i [u']).append like
    · have cell : rigid L (.const (collNilName i) : Term n) := ordinary_cell ok (isCell_nil i)
      obtain ⟨g,a',one,_,rfl⟩ := rigid_app ok cell h
      rw [settled_run ok (t := .const (collNilName i)) rfl] at one
      cases one
      rw [form]
      exact ⟨.of_eq (opened_literal a' []),fun _ mem => nomatch mem⟩
    · rw [form]
      refine ⟨.of_eq ?_,List.forall_mem_singleton.mpr ⟨v,h⟩⟩
      change _ = opened i none true (valueAt L σ t) ++ []
      rw [valueAt_eq h,List.append_nil]

/-- The value of a term that is no collection of the operator and no unit is
one member. -/
theorem plain_value (ok : coherent L) (fills : Fills W σ) {t v : Term n}
    (calm : settled L t) (known : plain L W t) (other : ∀ s, t ≠ .app (.const o.carrier) s)
    (unit : ∀ u, o.unit = some u → t ≠ .const u) (h : run L n (subst σ t) [] = some v) :
    opened i (some o) false v = [v] := by
  have own : (∀ s, v ≠ .app (.const o.carrier) s) ∧ ∀ u, o.unit = some u → v ≠ .const u := by
    rcases Bool.or_eq_true_iff.mp known with none | still
    · rw [fills.unused (Bool.not_eq_true' _ |>.mp none),settled_run ok calm] at h
      cases h
      refine ⟨fun s h => ?_,fun u named h => unit u named (canon_const.mp h)⟩
      cases t with
      | app f x =>
        change join (canon f) (canon x) = _ at h
        by_cases ex : Joins (canon f) (canon x)
        · obtain ⟨k,a,y,xs,one,two⟩ := ex
          rw [one,two,join_literal] at h
          cases form : arrange k (y :: xs) with
          | nil => exact absurd (arrange_eq_nil.mp form) (List.cons_ne_nil _ _)
          | cons z zs =>
            rw [form] at h
            cases (Tm.app.inj h).1
        · rw [join_plain ex] at h
          obtain rfl := canon_const.mp (Tm.app.inj h).1
          exact other x rfl
      | _ => cases h
    · obtain ⟨same,parts,_⟩ := sure_value ok fills calm still h
      refine ⟨fun s form => ?_,fun u named form => ?_⟩
      · subst form
        cases t with
        | app f x =>
          cases parts with
          | cons one _ =>
            have hard := fills.rigid ok (stiff_rigid ok calm still)
            obtain rfl := fills.const ((rigid_value ok hard).2 _ one)
            exact other x rfl
        | _ => cases same
      · subst form
        cases t with
        | const c =>
          rw [show subst σ (.const c) = .const c from rfl,settled_run ok (t := .const c) rfl] at h
          cases h
          exact unit u named rfl
        | _ => cases same
  rcases spread_member (fun _ => true) i o v with ⟨s,form,_⟩ | ⟨u,named,form,_⟩ | ⟨_,_,form⟩
  · exact absurd form (own.1 s)
  · exact absurd form (own.2 u named)
  · simp only [opened,form,ite_true,List.map_cons,List.map_nil,Sum.elim_inl,id]

/-- The members in front of a rest that is a value in these surroundings. -/
private theorem gathered {w v : Term n} {zs : List (Term n)}
    (h : plug L (run L) w [.gather o zs] = some v) :
    ∃ vs, (zs.mapM fun z => run L n z []) = some vs ∧
      Alike o.kind (opened o.kind (some o) false v)
        (vs.flatMap (opened o.kind (some o) false) ++ opened o.kind (some o) true w) := by
  obtain ⟨vs,values,h⟩ := Option.bind_eq_some_iff.mp (Option.filter_eq_some_iff.mp h).1
  cases h
  exact ⟨vs,values,(Alike.of_eq (opened_operator _)).trans (opened_cells vs w)⟩

/-- The value of a collection of an operator has the members that its term
lists, together with the members that were gathered before. -/
theorem operator_value (ok : coherent L) (mem : o ∈ L) (yes : o.flatten) (fills : Fills W σ)
    (size : Nat) : ∀ {t : Term n}, sizeOf t < size → settled L t →
      (∀ {v : Term n}, run L n (subst σ t) [] = some v →
        Alike o.kind (opened o.kind (some o) false v)
          (elements (valueAt L σ) (filledWith L σ o.kind (some o))
            (spread (plain L W) o.kind (some o) false t)) ∧
        Valued L σ (spread (plain L W) o.kind (some o) false t)) ∧
      ((∃ ws, t = collLit o.kind (liftClosed o.element) ws) ∨
          openTail L o.kind (liftClosed o.element) t →
        ∀ {zs : List (Term n)} {v : Term n}, run L n (subst σ t) [.gather o zs] = some v →
          ∃ vs, (zs.mapM fun z => run L n z []) = some vs ∧
            Alike o.kind (opened o.kind (some o) false v)
              (vs.flatMap (opened o.kind (some o) false) ++
                elements (valueAt L σ) (filledWith L σ o.kind (some o))
                  (spread (plain L W) o.kind (some o) true t)) ∧
            Valued L σ (spread (plain L W) o.kind (some o) true t)) := by
  induction size with
  | zero => intro _ small; omega
  | succ size ih =>
    intro t small calm
    refine ⟨fun {v} h => ?_,fun shape {zs v} h => ?_⟩
    · rcases spread_member (plain L W) o.kind o t with
        ⟨s,rfl,form⟩ | ⟨u,named,rfl,form⟩ | ⟨other,unit,form⟩
      · obtain ⟨_,cs,still⟩ := settled_app calm
        simp only [Tm.app.sizeOf_spec] at small
        have shape : (∃ ws, s = collLit o.kind (liftClosed o.element) ws) ∨
            openTail L o.kind (liftClosed o.element) s := by
          simp only [inert,(coherent_at ok mem).1] at still
          split at still
          · rename_i j b ws found
            simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at still
            obtain ⟨⟨rfl,rfl⟩,_⟩ := still
            exact .inl ⟨ws,unfoldCollLit_eq found⟩
          · exact .inr still
        have enter : run L n (.app (.const o.carrier) (subst σ s)) [] =
            run L n (subst σ s) [.gather o []] := by
          rw [run_app,run_step]
          simp only [step,constant,(coherent_at ok mem).1]
        obtain ⟨vs,none,like,all⟩ := (ih (by omega) cs).2 shape (enter.symm.trans h)
        cases none
        rw [form]
        exact ⟨like,all⟩
      · rw [show subst σ (.const u) = .const u from rfl,settled_run ok (t := .const u) rfl] at h
        cases h
        rw [form]
        exact ⟨.of_eq (by simp [opened,spread,named,canon]),fun _ mem => nomatch mem⟩
      · rw [form]
        split
        · rename_i known
          refine ⟨.of_eq ?_,List.forall_mem_singleton.mpr ⟨v,h⟩⟩
          rw [plain_value ok fills calm known other unit h]
          exact congrArg (fun v => [v]) (valueAt_eq h).symm
        · refine ⟨.of_eq ?_,List.forall_mem_singleton.mpr ⟨v,h⟩⟩
          change _ = opened o.kind (some o) false (valueAt L σ t) ++ []
          rw [valueAt_eq h,List.append_nil]
    · have single {w : Term n} (value : run L n (subst σ t) [] = some w) :
          elements (valueAt L σ) (filledWith L σ o.kind (some o)) [.inr (true,t)] =
            opened o.kind (some o) true w := by
        change opened o.kind (some o) true (valueAt L σ t) ++ [] = _
        rw [valueAt_eq value,List.append_nil]
      rcases spread_chain (plain L W) o.kind (some o) t with
        ⟨a,u,r,rfl,form⟩ | ⟨a,rfl,form⟩ | ⟨cell,empty,form⟩
      · obtain ⟨rfl,behind⟩ : a = liftClosed o.element ∧
            ((∃ ws, r = collLit o.kind (liftClosed o.element) ws) ∨
              openTail L o.kind (liftClosed o.element) r) := by
          rcases shape with ⟨ws,same⟩ | tail
          · cases ws with
            | nil => cases (Tm.app.inj same).1
            | cons w ws =>
              obtain ⟨front,rfl⟩ := Tm.app.inj same
              exact ⟨(Tm.app.inj (Tm.app.inj front).1).2,.inl ⟨ws,rfl⟩⟩
          · simp only [openTail,collOf_cons,beq_self_eq_true,Bool.true_and,Bool.and_eq_true,
              decide_eq_true_eq] at tail
            exact ⟨tail.1,.inr tail.2⟩
        obtain ⟨front,cr,_⟩ := settled_app calm
        have cu := (settled_app front).2.1
        simp only [Tm.app.sizeOf_spec] at small
        have enter : run L n (subst σ (.app (.app (.app (.const (collConsName o.kind))
            (liftClosed o.element)) u) r)) [.gather o zs] =
              run L n (subst σ r) [.gather o (zs ++ [subst σ u])] := by
          change run L n (.app (.app (.app (.const (collConsName o.kind))
            (subst σ (liftClosed o.element))) (subst σ u)) (subst σ r)) [.gather o zs] = _
          rw [subst_liftClosed,run_app,run_app,run_app,run_cons ok,run_element ok mem,
            Option.bind_some,ite_eq_left ⟨mem,rfl,rfl⟩]
        obtain ⟨vs,values,like,all⟩ := (ih (by omega) cr).2 behind (enter.symm.trans h)
        rw [List.mapM_append] at values
        obtain ⟨vs,before,values⟩ := Option.bind_eq_some_iff.mp values
        obtain ⟨ws,last,values⟩ := Option.bind_eq_some_iff.mp values
        cases values
        rw [List.mapM_cons,List.mapM_nil] at last
        obtain ⟨w,value,last⟩ := Option.bind_eq_some_iff.mp last
        cases last
        obtain ⟨first,valued⟩ := (ih (by omega) cu).1 value
        refine ⟨vs,before,like.trans ?_,?_⟩
        · rw [form,List.flatMap_append,List.append_assoc]
          refine (Alike.refl _ _).append ?_
          rw [show elements (valueAt L σ) (filledWith L σ o.kind (some o))
            (spread (plain L W) o.kind (some o) false u ++
              spread (plain L W) o.kind (some o) true r) = _ from List.flatMap_append]
          refine Alike.append ?_ (.refl _ _)
          rw [List.flatMap_singleton]
          exact first
        · rw [form]
          exact fun s here => (List.mem_append.mp here).elim (valued s) (all s)
      · obtain rfl : a = liftClosed o.element := by
          rcases shape with ⟨ws,same⟩ | tail
          · cases ws with
            | nil => exact (Tm.app.inj same).2
            | cons w ws => cases (Tm.app.inj same).1
          · simp only [openTail,collOf_nil,Option.isNone_some,Bool.false_and,
              Bool.false_eq_true] at tail
        change run L n (.app (.const (collNilName o.kind)) (subst σ (liftClosed o.element)))
          [.gather o zs] = some v at h
        rw [subst_liftClosed,run_app,run_nil ok,run_element ok mem,Option.bind_some,
          ite_eq_left ⟨mem,rfl,rfl⟩] at h
        obtain ⟨vs,values,rfl⟩ := Option.map_eq_some_iff.mp h
        rw [form]
        refine ⟨vs,values,?_,fun _ mem => nomatch mem⟩
        simpa using opened_value yes vs
      · rw [form]
        by_cases rest : ∃ i k a ts, t = .var i ∧ σ i = collLit k a ts
        · obtain ⟨i,k,a,ts,rfl,lit⟩ := rest
          change run L n (σ i) _ = _ at h
          rw [lit] at h
          by_cases meets : Meets L [.gather o zs] k a
          · obtain ⟨p,zs',K,same,_,rfl,sort⟩ := meets
            cases same
            rw [run_gather ok mem sort] at h
            obtain ⟨us,values,rfl⟩ := Option.map_eq_some_iff.mp h
            rw [List.mapM_append] at values
            obtain ⟨vs,before,values⟩ := Option.bind_eq_some_iff.mp values
            obtain ⟨ws,later,values⟩ := Option.bind_eq_some_iff.mp values
            cases values
            have value : run L n (subst σ (.var i)) [] =
                some (collLit o.kind (liftClosed o.element) (arrange o.kind ws)) := by
              change run L n (σ i) [] = _
              rw [lit,run_literal ok not_meets,sort,Option.bind_some,later,Option.bind_some,
                plug_done (loose_literal ok ..)]
            refine ⟨vs,before,?_,List.forall_mem_singleton.mpr ⟨_,value⟩⟩
            rw [single value,opened_literal]
            refine (opened_value yes _).trans ?_
            rw [List.flatMap_append]
            exact (Alike.refl _ _).append ((arrange_alike o.kind ws).symm.flatMap _)
          · rw [run_literal ok meets] at h
            obtain ⟨b,sort,h⟩ := Option.bind_eq_some_iff.mp h
            obtain ⟨ws,members,h⟩ := Option.bind_eq_some_iff.mp h
            have value : run L n (subst σ (.var i)) [] = some (collLit k b (arrange k ws)) := by
              change run L n (σ i) [] = _
              rw [lit,run_literal ok not_meets,sort,Option.bind_some,members,Option.bind_some,
                plug_done (loose_literal ok ..)]
            obtain ⟨vs,values,like⟩ := gathered h
            rw [single value]
            exact ⟨vs,values,like,List.forall_mem_singleton.mpr ⟨_,value⟩⟩
        · have bare : ∀ j b y r, t ≠ .app (.app (.app (.const (collConsName j)) b) y) r := by
            rintro j b y r rfl
            rcases shape with ⟨ws,same⟩ | tail
            · obtain ⟨rfl,_⟩ : j = o.kind ∧ True := by
                cases ws with
                | nil => cases (Tm.app.inj same).1
                | cons w ws =>
                  have names := congrArg (collOf? collConsName) (Tm.const.inj
                    (Tm.app.inj (Tm.app.inj (Tm.app.inj same).1).1).1)
                  rw [collOf_cons,collOf_cons] at names
                  exact ⟨Option.some.inj names,trivial⟩
              exact cell b y r rfl
            · simp only [openTail,collOf_cons,Bool.and_eq_true,beq_iff_eq] at tail
              obtain rfl := tail.1.1
              exact cell b y r rfl
          have tail : openTail L o.kind (liftClosed o.element) t := by
            rcases shape with ⟨ws,rfl⟩ | tail
            · cases ws with
              | nil => exact absurd rfl (empty _)
              | cons w ws => exact absurd rfl (cell _ _ _)
            · exact tail
          obtain ⟨hard,none,_⟩ := openTail_end tail bare
          have free : Quiet (subst σ t) [.gather o zs] := by
            by_cases name : ∃ i, t = .var i
            · obtain ⟨i,rfl⟩ := name
              rcases fills i with same | ⟨_,k,a,xs,form⟩
              · change Quiet (σ i) _
                rw [same]
                trivial
              · exact absurd ⟨i,k,a,xs,rfl,form⟩ rest
            · obtain ⟨one,two⟩ := fills.no_cell (fun i h => name ⟨i,h⟩) bare none
              exact quiet_gather one two zs []
          rw [(rigid_value ok (fills.rigid ok hard)).1 free] at h
          obtain ⟨w,value,h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨vs,values,like⟩ := gathered h
          rw [single value]
          exact ⟨vs,values,like,List.forall_mem_singleton.mpr ⟨_,value⟩⟩

/-- The listed parts of a settled term are settled. -/
theorem spread_settled (o : Option CollectionLaw) (size : Nat) : ∀ {t : Term n}, sizeOf t < size →
    settled L t → ∀ b, ∀ s ∈ spread known i o b t, settled L (Sum.elim id Prod.snd s) := by
  induction size with
  | zero => intro _ small; omega
  | succ size ih =>
    intro t small calm b
    have alone (s : Term n ⊕ (Bool × Term n)) (h : Sum.elim id Prod.snd s = t) :
        ∀ r ∈ [s], settled L (Sum.elim id Prod.snd r) :=
      List.forall_mem_singleton.mpr (h ▸ calm)
    cases b with
    | true =>
      rcases spread_chain known i o t with ⟨a,u,r,rfl,form⟩ | ⟨_,_,form⟩ | ⟨_,_,form⟩ <;> rw [form]
      · obtain ⟨front,cr,_⟩ := settled_app calm
        simp only [Tm.app.sizeOf_spec] at small
        exact fun s here => (List.mem_append.mp here).elim
          (ih (by omega) (settled_app front).2.1 false s) (ih (by omega) cr true s)
      · exact fun _ mem => nomatch mem
      · exact alone _ rfl
    | false =>
      cases o with
      | none =>
        rw [spread_plain]
        exact alone _ rfl
      | some o =>
        rcases spread_member known i o t with ⟨s,rfl,form⟩ | ⟨_,_,_,form⟩ | ⟨_,_,form⟩ <;> rw [form]
        · simp only [Tm.app.sizeOf_spec] at small
          exact ih (by omega) (settled_app calm).2.1 true
        · exact fun _ mem => nomatch mem
        · split <;> exact alone _ rfl

end Members

/-! ### The test is sound -/

theorem wordsApart_sound {α ι β : Type} {k : CollType} {eq : α ⊕ ι → α ⊕ ι → Bool}
    {apart : α → α → Bool} {f : α → β} {g : ι → List β} {xs ys : Word α ι}
    (he : ∀ x ∈ xs, ∀ y ∈ ys, eq x y →
      Sum.elim (fun a => [f a]) g x = Sum.elim (fun a => [f a]) g y)
    (h : ∀ a ∈ listed xs, ∀ b ∈ listed ys, apart a b → f a ≠ f b)
    (found : wordsApart k eq apart xs ys) : ¬ Alike k (elements f g xs) (elements f g ys) := by
  cases k with
  | hashSet => exact setApart_sound h found
  | hashBag => exact bagApart_sound (fun x hx y hy same => .of_eq (he x hx y hy same)) h found
  | vec => exact listApart_sound he h found

theorem Fills.values {W : Fin n → Bool} {σ : Sub Tower.Head n n} (fills : Fills W σ)
    (ok : coherent L) {x v : Term n} (calm : settled L x) (gone : occurs false W x = false)
    (h : run L n (subst σ x) [] = some v) : v = canon x := by
  rw [fills.unused gone,settled_run ok calm] at h
  exact (Option.some.inj h).symm

theorem below_settled {x : Term n} (calm : settled L x) :
    (∀ p ∈ (below x).1, settled L p) ∧ ∀ p ∈ (below x).2, settled L p := by
  cases x <;> simp_all [below,settled]

private theorem zipped {α β γ : Type} {R : α → γ → Prop} {S : β → γ → Prop} {xs : List α}
    {ys : List β} {vs : List γ} (left : List.Forall₂ R xs vs) (right : List.Forall₂ S ys vs) :
    ∀ p ∈ xs.zip ys, ∃ v, R p.1 v ∧ S p.2 v := by
  induction left generalizing ys with
  | nil => exact fun _ mem => nomatch mem
  | cons one _ ih =>
    cases right with
    | cons two rest => exact List.forall_mem_cons.mpr ⟨⟨_,one,two⟩,ih rest⟩

variable {T : Theory}

/-- Two settled terms that pass the test have different values, whatever
collections stand in the place of the rests. -/
theorem apartAt_sound (read : lawsRead T) (ok : coherent (laws T)) (k : Nat) :
    ∀ {n : Nat} {W : Fin n → Bool} {σ : Sub Tower.Head n n}, Fills W σ →
      ∀ {x y v w : Term n}, settled (laws T) x → settled (laws T) y → apartAt (laws T) k W x y →
        run (laws T) n (subst σ x) [] = some v → run (laws T) n (subst σ y) [] = some w →
          v ≠ w := by
  have bare {n : Nat} {W : Fin n → Bool} {σ : Sub Tower.Head n n} (fills : Fills W σ)
      {x y v w : Term n} (cx : settled (laws T) x) (cy : settled (laws T) y)
      (none : (occurs false W x || occurs false W y) = false) (other : !same x y)
      (hv : run (laws T) n (subst σ x) [] = some v) (hw : run (laws T) n (subst σ y) [] = some w) :
      v ≠ w := by
    rw [Bool.or_eq_false_iff] at none
    rw [fills.values ok cx none.1 hv,fills.values ok cy none.2 hw]
    intro equal
    rw [(same_iff cx cy).mpr equal] at other
    cases other
  induction k with
  | zero =>
    intro n W σ fills x y v w cx cy found hv hw
    obtain ⟨none,other⟩ := Bool.and_eq_true_iff.mp found
    exact bare fills cx cy (Bool.not_eq_true' _ |>.mp none) other hv hw
  | succ k ih =>
    intro n W σ fills x y v w cx cy found hv hw
    rw [apartAt] at found
    split at found
    · split at found
      · rename_i i o seen
        rintro rfl
        have valued (s t : Term n ⊕ (Bool × Term n)) (h : alike s t) :
            Sum.elim (fun a => [valueAt (laws T) σ a]) (filledWith (laws T) σ i o) s =
              Sum.elim (fun a => [valueAt (laws T) σ a]) (filledWith (laws T) σ i o) t := by
          have value {a b : Term n} (h : same a b) : valueAt (laws T) σ a = valueAt (laws T) σ b := by
            rw [valueAt,valueAt,related_run_at read ok (same_related h) σ]
          match s, t with
          | .inl a, .inl b => exact congrArg (fun v => [v]) (value h)
          | .inr (b,a), .inr (c,d) =>
            obtain ⟨marks,parts⟩ := Bool.and_eq_true_iff.mp h
            obtain rfl := beq_iff_eq.mp marks
            exact congrArg (opened i o b) (value parts)
          | .inl _, .inr _ => cases h
          | .inr _, .inl _ => cases h
        have small (x : Term n) := Nat.lt_succ_self (sizeOf x)
        obtain ⟨left,hl,right,hr⟩ : ∃ vx, (Alike i vx (elements (valueAt (laws T) σ)
              (filledWith (laws T) σ i o) (spread (plain (laws T) W) i o o.isNone x)) ∧
              Valued (laws T) σ (spread (plain (laws T) W) i o o.isNone x)) ∧
            Alike i vx (elements (valueAt (laws T) σ)
              (filledWith (laws T) σ i o) (spread (plain (laws T) W) i o o.isNone y)) ∧
              Valued (laws T) σ (spread (plain (laws T) W) i o o.isNone y) := by
          cases o with
          | none =>
            obtain ⟨one,two⟩ := chain_value (known := plain (laws T) W) (i := i) ok _ (small x) hv
            obtain ⟨three,four⟩ := chain_value (known := plain (laws T) W) (i := i) ok _ (small y) hw
            exact ⟨_,⟨one,two⟩,three,four⟩
          | some o =>
            obtain ⟨mem,flat,rfl⟩ : o ∈ laws T ∧ o.flatten ∧ i = o.kind := by
              rcases Option.or_eq_some_iff.mp seen with h | ⟨_,h⟩ <;> exact reading_law h
            obtain ⟨one,two⟩ := (operator_value ok mem flat fills _ (small x) cx).1 hv
            obtain ⟨three,four⟩ := (operator_value ok mem flat fills _ (small y) cy).1 hw
            exact ⟨_,⟨one,two⟩,three,four⟩
        refine wordsApart_sound (fun s _ t _ => valued s t) (fun a ha b hb far => ?_) found
          (hl.1.symm.trans right)
        obtain ⟨va,(one : run _ _ (subst σ a) [] = _)⟩ := hl.2 _ (mem_listed.mp ha)
        obtain ⟨vb,(two : run _ _ (subst σ b) [] = _)⟩ := hr _ (mem_listed.mp hb)
        rw [valueAt_eq one,valueAt_eq two]
        exact ih fills (spread_settled o _ (small x) cx _ _ (mem_listed.mp ha))
          (spread_settled o _ (small y) cy _ _ (mem_listed.mp hb)) far one two
      · simp only [Bool.and_eq_true] at found
        obtain ⟨⟨sx,sy⟩,found⟩ := found
        obtain ⟨tx,px,qx⟩ := sure_value ok fills cx sx hv
        obtain ⟨ty,py,qy⟩ := sure_value ok fills cy sy hw
        rintro rfl
        rcases Bool.or_eq_true_iff.mp found with other | found
        · rw [← tx,ty] at other
          simp at other
        · rcases Bool.or_eq_true_iff.mp found with found | found <;>
            obtain ⟨p,here,far⟩ := List.any_eq_true.mp found
          · obtain ⟨_,one,two⟩ := zipped px py p here
            obtain ⟨left,right⟩ := List.of_mem_zip here
            exact ih fills ((below_settled cx).1 _ left) ((below_settled cy).1 _ right) far one two
              rfl
          · obtain ⟨_,one,two⟩ := zipped qx qy p here
            obtain ⟨left,right⟩ := List.of_mem_zip here
            exact ih fills.lift ((below_settled cx).2 _ left) ((below_settled cy).2 _ right) far
              one two rfl
    · rename_i none
      exact bare fills cx cy (Bool.not_eq_true _ |>.mp none) found hv hw

/-! ### Complete terms have no unknown rests -/

theorem occurs_none (rest : Bool) {W : Fin n → Bool} (none : ∀ i, W i = false) (t : Term n) :
    occurs rest W t = false := by
  have lifted {n : Nat} {W : Fin n → Bool} (none : ∀ i, W i = false) (i : Fin (n+1)) :
      up W i = false := by
    refine Fin.cases rfl (fun i => ?_) i
    exact none i
  induction t with
  | var i => simp only [occurs,none,Bool.and_false]
  | const | head => rfl
  | pi a b ha hb | sigma a b ha hb => simp only [occurs,ha none,hb (lifted none),Bool.or_false]
  | id a x y ha hx hy => simp only [occurs,ha none,hx none,hy none,Bool.or_false]
  | lam b hb => exact hb (lifted none)
  | app f x hf hx =>
    have here : among W x = false := by cases x <;> simp only [among,none]
    simp only [occurs,here,hf none,hx none,Bool.and_false,Bool.or_false]
  | pair x y hx hy => simp only [occurs,hx none,hy none,Bool.or_false]
  | fst p ih | snd p ih | refl p ih => exact ih none

theorem apart_none {W : Fin n → Bool} (none : ∀ i, W i = false) (x y : Term n) :
    apart L W x y = !same x y := by
  simp only [apart,apartAt,occurs_none _ none,Bool.or_self,Bool.false_eq_true,ite_false]

end Unknown

/-! ### Inequality -/

open Values (run canon related_run_at settled_run)

variable {n : Nat}

/-- If the test tells two terms apart, their values differ for all listed
collections in the place of the unknown rests. -/
theorem differ_apart {T : Theory} {x y : Term n} (h : differ T x y) {σ : Sub Tower.Head n n}
    (fills : Unknown.Fills
      (Unknown.rests (applyLaws (laws T) x) (applyLaws (laws T) y)) σ) {v w : Term n}
    (hv : run (laws T) n (subst σ x) [] = some v) (hw : run (laws T) n (subst σ y) [] = some w) :
    v ≠ w := by
  simp only [differ_eq,Bool.and_eq_true] at h
  obtain ⟨_,⟨⟨values,cx⟩,cy⟩,far⟩ := h
  obtain ⟨read,ok⟩ := hasValues.parts values
  rw [related_run_at read ok (displays_applyLaws T x) σ []] at hv
  rw [related_run_at read ok (displays_applyLaws T y) σ []] at hw
  exact Unknown.apartAt_sound read ok _ fills cx cy far hv hw

/-- An inequality holds only of terms that do not display one another. -/
theorem differ_sound {T : Theory} {x y : Term n} (h : differ T x y) :
    ¬ Related T x y := by
  have far := h
  simp only [differ_eq,Bool.and_eq_true] at h
  obtain ⟨_,⟨⟨values,cx⟩,cy⟩,_⟩ := h
  obtain ⟨read,ok⟩ := hasValues.parts values
  intro related
  have value {t : Term n} (calm : settled (laws T) (applyLaws (laws T) t)) :
      run (laws T) n (subst ids t) [] = some (canon (applyLaws (laws T) t)) := by
    rw [related_run_at read ok (displays_applyLaws T t) ids [],subst_ids]
    exact settled_run ok calm
  have same := related_run_at read ok related ids []
  rw [value cx,value cy] at same
  exact differ_apart far .none (value cx) (value cy) (Option.some.inj same)

/-- On complete terms that are settled once the laws are applied the test
decides whether one displays the other. -/
theorem differ_iff {T : Theory} {x y : Term n} (fx : complete T x) (fy : complete T y) :
    differ T x y ↔ hasValues T ∧
      settled (laws T) (applyLaws (laws T) x) ∧ settled (laws T) (applyLaws (laws T) y) ∧
      ¬ Related T x y := by
  constructor
  · intro h
    have parts := h
    simp only [differ_eq,Bool.and_eq_true] at parts
    exact ⟨parts.2.1.1.1,parts.2.1.1.2,parts.2.1.2,differ_sound h⟩
  · rintro ⟨values,hx,hy,other⟩
    have apart : same (applyLaws (laws T) x) (applyLaws (laws T) y) = false :=
      Bool.eq_false_iff.mpr fun alike => other ((displays_applyLaws T x).trans
        ((same_related alike).trans (displays_applyLaws T y).symm))
    simp only [differ_eq,Unknown.complete_written fx,Unknown.complete_written fy,values,hx,hy,
      Unknown.apart_none (Unknown.rests_complete (hasValues.parts values).2 fx fy),apart,
      Bool.and_self,Bool.not_false]

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display
