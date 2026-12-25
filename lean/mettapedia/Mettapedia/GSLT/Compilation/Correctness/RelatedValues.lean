module

public import Mettapedia.GSLT.Compilation.Correctness.TermValues

/-!
# Displays preserve values

Computation, the order and repetition that a collection forgets, and
the laws that splice nested collections and drop the unit keep the
value of a term in all surroundings. A congruence argument extends
this to the parts of a term. The laws must be coherent: an operator
has one law and is not itself a unit.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.OSLF.MeTTaIL.Syntax (CollType GrammarRule)
open ConstructorNames (collLit unfoldCollLit unfoldCollLit_iff collOf? collNilName collConsName
  collTag collOf_nil collOf_cons subst_collLit)
open CollectionLaw (value_congr value_alike value_other value_single flat_value value_core
  value_nil reduced_cases)

namespace Values

variable {L : List CollectionLaw} {o : CollectionLaw} {n m : Nat}

/-! ### Coherent laws -/

theorem unitIn_iff {c : DeclName} : unitIn L c ↔ ∃ o ∈ L, o.unit = some c := by
  simp [unitIn]

section Coherent

variable (ok : coherent L)
include ok

theorem coherent_at (mem : o ∈ L) : lawAt L o.carrier = some o ∧ unitIn L o.carrier = false ∧
    isCell o.carrier = false ∧ (∀ u, o.unit = some u → isCell u = false) ∧
    ∃ a, o.element = .const a ∧ ordinary L a ∧ isCell a = false := by
  have h := List.all_eq_true.mp ok o mem
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨one,two⟩,three⟩,four⟩,five⟩ := h
  refine ⟨one,two,three,fun u h => ?_,?_⟩
  · simpa [h] using four
  · split at five
    · rename_i a form
      simp only [Bool.and_eq_true,Bool.not_eq_true'] at five
      exact ⟨a,form,five.1,five.2⟩
    · cases five

theorem cell_free {c : DeclName} (cell : isCell c) : lawAt L c = none ∧ unitIn L c = false := by
  constructor
  · cases h : lawAt L c with
    | none => rfl
    | some o =>
      obtain ⟨mem,rfl⟩ := lawAt_some h
      rw [(coherent_at ok mem).2.2.1] at cell
      cases cell
  · rw [← Bool.not_eq_true]
    intro h
    obtain ⟨o,mem,unit⟩ := unitIn_iff.mp h
    rw [(coherent_at ok mem).2.2.2.1 c unit] at cell
    cases cell

theorem unit_free {c : DeclName} (unit : unitIn L c) : lawAt L c = none := by
  cases h : lawAt L c with
  | none => rfl
  | some o =>
    obtain ⟨mem,rfl⟩ := lawAt_some h
    rw [(coherent_at ok mem).2.1] at unit
    cases unit

theorem carriers_differ {p : CollectionLaw} (ho : o ∈ L) (hp : p ∈ L)
    (same : o.carrier = p.carrier) : o = p := by
  have h := (coherent_at ok ho).1
  rw [same,(coherent_at ok hp).1] at h
  exact (Option.some.inj h).symm

end Coherent

/-! ### Every value is its own value under a law that splices -/

variable (L) in
def Final (v : Term n) : Prop := ∀ o ∈ L, o.flatten → o.value [v] = v

theorem final_of_loose {v : Term n} (h : loose L v) : Final L v := fun o mem yes =>
  value_other yes (Option.isNone_iff_eq_none.mp (List.all_eq_true.mp h o mem))

theorem final_value (ok : coherent L) (mem : o ∈ L) {vs : List (Term n)}
    (all : ∀ v ∈ vs, Final L v) : Final L (o.value vs) := by
  intro p here yes
  by_cases same : p = o
  · subst same
    refine value_congr ?_
    simpa using flat_value yes vs
  have other (xs : List (Term n)) : p.value [o.collection xs] = o.collection xs := by
    refine value_other yes ?_
    cases found : p.members? (o.collection xs) with
    | none => rfl
    | some ys =>
      have form := Tm.const.inj (Tm.app.inj (CollectionLaw.members_iff.mp found)).1
      exact absurd (carriers_differ ok mem here form).symm same
  unfold CollectionLaw.value
  generalize form : arrange o.kind (vs.flatMap o.flat) = ws
  change p.value [o.simplest ws] = o.simplest ws
  unfold CollectionLaw.simplest
  split
  · cases h : (o.neutral : Option (Term n)) with
    | none => exact other []
    | some e =>
      obtain ⟨u,_,rfl⟩ := Option.map_eq_some_iff.mp h
      exact value_other yes rfl
  · rename_i x
    split
    · rename_i flat
      exact all x (value_single flat (fun v inside => all v inside o mem flat) form) p here yes
    · exact other [x]
  · exact other _

theorem plug_final {e : Evaluator} {t : Term n} {K : Stack n} {v : Term n}
    (read : plug L e t K = some v) : Final L v :=
  final_of_loose (Option.filter_eq_some_iff.mp read).2

theorem loose_of {v : Term n} (h : ∀ o : CollectionLaw, o.members? v = none) : loose L v :=
  List.all_eq_true.mpr fun o _ => Option.isNone_iff_eq_none.mpr (h o)

theorem constant_final (ok : coherent L) {e : Evaluator}
    (all : ∀ {n : Nat} {x : Term n} {K : Stack n} {v : Term n}, e n x K = some v → Final L v)
    {c : DeclName} {K : Stack n} {v : Term n} (read : constant L e c K = some v) : Final L v := by
  unfold constant at read
  split at read
  · split at read
    · cases read; exact final_of_loose (loose_of fun _ => rfl)
    · exact all read
    · cases read
  · split at read
    · cases read; exact final_of_loose (loose_of fun _ => rfl)
    · split at read
      · obtain ⟨t,_,rest⟩ := Option.bind_eq_some_iff.mp read
        split at rest
        · rename_i fits
          obtain ⟨vs,values,rfl⟩ := Option.map_eq_some_iff.mp rest
          refine final_value ok fits.1 fun v inside => ?_
          obtain ⟨_,rfl⟩ := mapM_iff.mp values
          obtain ⟨x,_,read⟩ := List.mem_filterMap.mp inside
          exact all read
        · exact plug_final rest
      · obtain ⟨t,_,rest⟩ := Option.bind_eq_some_iff.mp read
        split at rest
        · exact all rest
        · exact plug_final rest
      · exact plug_final read

theorem step_final (ok : coherent L) {e : Evaluator}
    (all : ∀ {n : Nat} {x : Term n} {K : Stack n} {v : Term n}, e n x K = some v → Final L v)
    {x : Term n} {K : Stack n} {v : Term n} (read : step L e x K = some v) : Final L v := by
  have free {v : Term n} (h : ∀ o : CollectionLaw, o.members? v = none) : Final L v :=
    final_of_loose (loose_of h)
  cases x with
  | var i => exact plug_final read
  | const c => exact constant_final ok (e := e) (fun read => all read) read
  | app f x => exact all read
  | fst p => exact all read
  | snd p => exact all read
  | head u =>
    cases K with
    | nil => cases read; exact free fun _ => rfl
    | cons f K => cases f <;> cases read
  | pi a b =>
    cases K with
    | nil =>
      obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp rest
      exact free fun _ => rfl
    | cons f K => cases f <;> cases read
  | sigma a b =>
    cases K with
    | nil =>
      obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp rest
      exact free fun _ => rfl
    | cons f K => cases f <;> cases read
  | id a x y =>
    cases K with
    | nil =>
      obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp rest
      exact free fun _ => rfl
    | cons f K => cases f <;> cases read
  | refl x =>
    cases K with
    | nil =>
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp read
      exact free fun _ => rfl
    | cons f K => cases f <;> cases read
  | lam b =>
    cases K with
    | nil =>
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp read
      exact free fun _ => rfl
    | cons f K =>
      cases f with
      | arg x => exact all read
      | _ => cases read
  | pair x y =>
    cases K with
    | nil =>
      obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp rest
      exact free fun _ => rfl
    | cons f K =>
      cases f with
      | first => exact all read
      | second => exact all read
      | _ => cases read

theorem run_final (ok : coherent L) {x : Term n} {K : Stack n} {v : Term n}
    (read : run L n x K = some v) : Final L v := by
  obtain ⟨k,found⟩ := run_iff.mp read
  clear read
  induction k generalizing n x K v with
  | zero => cases found
  | succ k ih => exact step_final ok (fun read => ih read) found

/-! ### Constants -/

theorem run_app (f x : Term n) (K : Stack n) : run L n (.app f x) K = run L n f (.arg x :: K) :=
  run_step _ _

theorem plug_arg (e : Evaluator) (t x : Term n) (K : Stack n) :
    plug L e t (.arg x :: K) = (e n x []).bind fun v => plug L e (join t v) K := by
  unfold plug
  simp only [rebuild]
  cases e n x [] <;> rfl

theorem run_ordinary {c : DeclName} (free : ordinary L c) {K : Stack n} (none : visit? c K = none) :
    run L n (.const c) K = plug L (run L) (.const c) K := by
  simp only [ordinary,Bool.and_eq_true,Option.isNone_iff_eq_none,Bool.not_eq_true'] at free
  rw [run_step]
  simp only [step,constant,free.1,free.2,none,Bool.false_eq_true,ite_false]

theorem ordinary_cell (ok : coherent L) {c : DeclName} (cell : isCell c) : ordinary L c := by
  simp only [ordinary,(cell_free ok cell).1,(cell_free ok cell).2,Option.isNone_none,Bool.not_false,
    Bool.and_self]

theorem run_nil (ok : coherent L) (k : CollType) (a : Term n) (zs : List (Term n)) (K : Stack n) :
    run L n (.const (collNilName k)) (.arg a :: .gather o zs :: K) =
      (run L n a []).bind fun t =>
        if o ∈ L ∧ k = o.kind ∧ t = liftClosed o.element then
          (zs.mapM fun x => run L n x K).map o.value
        else plug L (run L) (.const (collNilName k)) (.arg a :: .gather o zs :: K) := by
  have free := cell_free ok (isCell_nil k)
  rw [run_step]
  simp only [step,constant,free.1,free.2,visit?,collOf_nil,Option.map_some,Bool.false_eq_true,
    ite_false]

theorem run_cons (ok : coherent L) (k : CollType) (a x r : Term n) (zs : List (Term n))
    (K : Stack n) :
    run L n (.const (collConsName k)) (.arg a :: .arg x :: .arg r :: .gather o zs :: K) =
      (run L n a []).bind fun t =>
        if o ∈ L ∧ k = o.kind ∧ t = liftClosed o.element then
          run L n r (.gather o (zs ++ [x]) :: K)
        else plug L (run L) (.const (collConsName k))
          (.arg a :: .arg x :: .arg r :: .gather o zs :: K) := by
  have free := cell_free ok (isCell_cons k)
  rw [run_step]
  simp only [step,constant,free.1,free.2,visit?,collOf_cons,Option.map_some,Bool.false_eq_true,
    ite_false]

theorem visit_nil {k : CollType} {a : Term n} {K : Stack n}
    (other : ∀ o zs K', K ≠ .gather o zs :: K') : visit? (collNilName k) (.arg a :: K) = none := by
  rcases K with _ | ⟨f,K⟩
  · rfl
  cases f with
  | gather o zs => exact absurd rfl (other o zs K)
  | first => rfl
  | second => rfl
  | arg x =>
    rcases K with _ | ⟨f,K⟩
    · rfl
    cases f with
    | arg r =>
      rcases K with _ | ⟨f,K⟩
      · rfl
      cases f <;> simp [visit?]
    | _ => rfl

theorem visit_cons {k : CollType} {a x r : Term n} {K : Stack n}
    (other : ∀ o zs K', K ≠ .gather o zs :: K') :
    visit? (collConsName k) (.arg a :: .arg x :: .arg r :: K) = none := by
  rcases K with _ | ⟨f,K⟩
  · rfl
  cases f with
  | gather o zs => exact absurd rfl (other o zs K)
  | _ => rfl

/-! ### Literal collections -/

variable (L) in
/-- An operator with a law waits for a literal of its own kind. -/
def Meets (K : Stack n) (k : CollType) (a : Term n) : Prop :=
  ∃ o zs K', K = .gather o zs :: K' ∧ o ∈ L ∧ k = o.kind ∧
    run L n a [] = some (liftClosed o.element)

theorem not_meets {k : CollType} {a : Term n} : ¬ Meets L [] k a := by
  rintro ⟨_,_,_,bad,_⟩
  cases bad

theorem enter_nil (ok : coherent L) {k : CollType} {a : Term n} {K : Stack n}
    (other : ¬ Meets L K k a) : run L n (.const (collNilName k)) (.arg a :: K) =
      plug L (run L) (.const (collNilName k)) (.arg a :: K) := by
  by_cases here : ∃ o zs K', K = .gather o zs :: K'
  · obtain ⟨o,zs,K',rfl⟩ := here
    rw [run_nil ok]
    cases read : run L n a [] with
    | none => rw [plug_arg,read]; rfl
    | some t =>
      rw [Option.bind_some,ite_eq_right]
      rintro ⟨mem,kind,rfl⟩
      exact other ⟨o,zs,K',rfl,mem,kind,read⟩
  · exact run_ordinary (ordinary_cell ok (isCell_nil k))
      (visit_nil fun o zs K' h => here ⟨o,zs,K',h⟩)

theorem enter_cons (ok : coherent L) {k : CollType} {a x r : Term n} {K : Stack n}
    (other : ¬ Meets L K k a) :
    run L n (.const (collConsName k)) (.arg a :: .arg x :: .arg r :: K) =
      plug L (run L) (.const (collConsName k)) (.arg a :: .arg x :: .arg r :: K) := by
  by_cases here : ∃ o zs K', K = .gather o zs :: K'
  · obtain ⟨o,zs,K',rfl⟩ := here
    rw [run_cons ok]
    cases read : run L n a [] with
    | none => rw [plug_arg,read]; rfl
    | some t =>
      rw [Option.bind_some,ite_eq_right]
      rintro ⟨mem,kind,rfl⟩
      exact other ⟨o,zs,K',rfl,mem,kind,read⟩
  · exact run_ordinary (ordinary_cell ok (isCell_cons k))
      (visit_cons fun o zs K' h => here ⟨o,zs,K',h⟩)

theorem join_literal (k : CollType) (a x : Term n) (xs : List (Term n)) :
    join (.app (.app (.const (collConsName k)) a) x) (collLit k a xs) =
      collLit k a (arrange k (x :: xs)) := by
  have whole : unfoldCollLit (collLit k a xs) = some (k,a,xs) := unfoldCollLit_iff.mpr rfl
  simp only [join,collOf_cons,whole,and_self,ite_true]

theorem loose_literal (ok : coherent L) (k : CollType) (a : Term n) (xs : List (Term n)) :
    loose L (collLit k a xs) := by
  refine List.all_eq_true.mpr fun o mem => Option.isNone_iff_eq_none.mpr ?_
  cases found : o.members? (collLit k a xs) with
  | none => rfl
  | some ys =>
    have form := CollectionLaw.members_iff.mp found
    cases xs with
    | nil =>
      have same : collNilName k = o.carrier := Tm.const.inj (Tm.app.inj form).1
      have cell := (coherent_at ok mem).2.2.1
      rw [← same,isCell_nil] at cell
      cases cell
    | cons x xs => cases (Tm.app.inj form).1

theorem plug_done {e : Evaluator} {t : Term n} (free : loose L t) : plug L e t [] = some t := by
  simp only [plug,rebuild,Option.filter_some,free,ite_true]

/-- A literal that no operator gathers is completed with its members in
their chosen order. -/
theorem run_literal (ok : coherent L) {k : CollType} {a : Term n} {K : Stack n}
    (other : ¬ Meets L K k a) (xs : List (Term n)) :
    run L n (collLit k a xs) K = (run L n a []).bind fun b =>
      (xs.mapM fun x => run L n x []).bind fun vs =>
        plug L (run L) (collLit k b (arrange k vs)) K := by
  induction xs generalizing K with
  | nil =>
    change run L n (.app (.const (collNilName k)) a) K = _
    rw [run_app,enter_nil ok other,plug_arg]
    refine congrArg _ (funext fun b => ?_)
    rw [List.mapM_nil]
    change _ = plug L (run L) (collLit k b (arrange k [])) K
    rw [arrange_nil]
    rfl
  | cons x xs ih =>
    change run L n (.app (.app (.app (.const (collConsName k)) a) x) (collLit k a xs)) K = _
    rw [run_app,run_app,run_app,enter_cons ok other,plug_arg]
    cases ha : run L n a [] with
    | none => rfl
    | some b =>
      rw [Option.bind_some,Option.bind_some,plug_arg,List.mapM_cons]
      cases hx : run L n x [] with
      | none => rfl
      | some y =>
        rw [Option.bind_some,plug_arg,ih not_meets,ha,Option.bind_some]
        cases hxs : xs.mapM fun x => run L n x [] with
        | none => rfl
        | some vs =>
          rw [Option.bind_some,plug_done (loose_literal ok ..),Option.bind_some]
          change plug L (run L) (join (.app (.app (.const (collConsName k)) b) y)
            (collLit k b (arrange k vs))) K = plug L (run L) (collLit k b (arrange k (y :: vs))) K
          rw [join_literal,arrange_step]

/-- An operator with a law gathers the values of the members. -/
theorem run_gather (ok : coherent L) (mem : o ∈ L) {a : Term n}
    (sort : run L n a [] = some (liftClosed o.element)) (xs zs : List (Term n)) (K : Stack n) :
    run L n (collLit o.kind a xs) (.gather o zs :: K) =
      ((zs ++ xs).mapM fun x => run L n x K).map o.value := by
  induction xs generalizing zs with
  | nil =>
    change run L n (.app (.const (collNilName o.kind)) a) _ = _
    rw [run_app,run_nil ok,sort,Option.bind_some,ite_eq_left ⟨mem,rfl,rfl⟩,List.append_nil]
  | cons x xs ih =>
    change run L n
      (.app (.app (.app (.const (collConsName o.kind)) a) x) (collLit o.kind a xs)) _ = _
    rw [run_app,run_app,run_app,run_cons ok,sort,Option.bind_some,ite_eq_left ⟨mem,rfl,rfl⟩,ih,
      List.append_assoc]
    rfl

/-- The order of a bag and the repetitions in a set do not matter. -/
theorem run_alike (ok : coherent L) {k : CollType} (a : Term n) {xs ys : List (Term n)}
    (h : Alike k xs ys) (K : Stack n) :
    run L n (collLit k a xs) K = run L n (collLit k a ys) K := by
  by_cases here : Meets L K k a
  · obtain ⟨o,zs,K',rfl,mem,rfl,sort⟩ := here
    rw [run_gather ok mem sort,run_gather ok mem sort,Option.map_eq_bind,Option.map_eq_bind]
    exact mapM_alike ((Alike.refl _ zs).append h) _ fun us vs like =>
      congrArg some (value_alike like)
  · rw [run_literal ok here,run_literal ok here]
    refine congrArg _ (funext fun b => mapM_alike h _ fun us vs like => ?_)
    rw [arrange_congr like]

/-! ### The laws -/

theorem run_element (ok : coherent L) (mem : o ∈ L) :
    run L n (liftClosed o.element) [] = some (liftClosed o.element) := by
  obtain ⟨a,form,free,_⟩ := (coherent_at ok mem).2.2.2.2
  rw [form]
  change run L n (.const a) [] = some (.const a)
  rw [run_ordinary free rfl]
  exact plug_done (loose_of fun _ => rfl)

theorem run_collection (ok : coherent L) (mem : o ∈ L) (xs : List (Term n)) (K : Stack n) :
    run L n (o.collection xs) K = (xs.mapM fun x => run L n x K).map o.value := by
  have enter : run L n (.const o.carrier) (.arg (collLit o.kind (liftClosed o.element) xs) :: K) =
      run L n (collLit o.kind (liftClosed o.element) xs) (.gather o [] :: K) := by
    rw [run_step]
    simp only [step,constant,(coherent_at ok mem).1]
  rw [CollectionLaw.collection,run_app,enter]
  exact run_gather ok mem (run_element ok mem) xs [] K

theorem run_unit (ok : coherent L) {u : DeclName} (unit : unitIn L u) (K : Stack n) :
    run L n (.const u) K = some (.const u) := by
  rw [run_step]
  simp only [step,constant,unit_free ok unit,unit,ite_true]

theorem subst_collection (σ : Sub Tower.Head n m) (xs : List (Term n)) :
    subst σ (o.collection xs) = o.collection (xs.map (subst σ)) := by
  simp only [CollectionLaw.collection,subst,subst_collLit,subst_liftClosed]

/-- One use of a law does not change the value, for all values of the
variables and in all surroundings. -/
theorem run_reduced (ok : coherent L) (mem : o ∈ L) {xs : List (Term n)} {z : Term n}
    (h : o.reduced xs = some z) (σ : Sub Tower.Head n m) (K : Stack m) :
    run L m (subst σ (o.collection xs)) K = run L m (subst σ z) K := by
  let f (x : Term n) : Option (Term m) := run L m (subst σ x) K
  have opens (ys : List (Term n)) : f (o.collection ys) = (ys.mapM f).map o.value := by
    simp only [f,subst_collection,run_collection ok mem,List.mapM_map,Function.comp_def]
  have unit (e : Term n) (h : o.neutral = some e) : ∃ e', o.neutral = some e' ∧ f e = some e' := by
    obtain ⟨u,known,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨.const u,by simp [CollectionLaw.neutral,known],
      run_unit ok (unitIn_iff.mpr ⟨o,mem,known⟩) K⟩
  have core := value_core unit (fun _ => opens) [] xs
  simp only [List.nil_append] at core
  change f (o.collection xs) = f z
  rw [opens]
  refine core.symm.trans ?_
  rcases reduced_cases h with ⟨none,neutral⟩ | ⟨flat,one⟩ | rfl
  · obtain ⟨e,known,form⟩ := unit z neutral
    rw [none,form]
    change some (o.value []) = some e
    rw [value_nil,known,Option.getD_some]
  · rw [one,List.mapM_cons]
    cases read : f z with
    | none => rfl
    | some v => exact congrArg some (run_final ok read o mem flat)
  · exact (opens _).symm

/-! ### Congruence -/

variable (L) in
/-- Whatever the second term evaluates to, the first one does, also
after the same substitution in both. -/
def Follows (x y : Term n) : Prop :=
  ∀ {m : Nat} (σ : Sub Tower.Head n m) (K : Stack m) (v : Term m),
  run L m (subst σ y) K = some v → run L m (subst σ x) K = some v

theorem Follows.both {x y : Term n} (h : ∀ {m : Nat} (σ : Sub Tower.Head n m) (K : Stack m),
    run L m (subst σ x) K = run L m (subst σ y) K) : Follows L x y ∧ Follows L y x :=
  ⟨fun σ K _ read => (h σ K).trans read,fun σ K _ read => (h σ K).symm.trans read⟩

variable (L) in
/-- The first term arises from the second one by changes, each in one
part, after which it has at least the same values. -/
inductive Near : (n : Nat) → Term n → Term n → Prop where
  | var {n : Nat} (i : Fin n) : Near n (.var i) (.var i)
  | const {n : Nat} (c : DeclName) : Near n (.const c) (.const c)
  | head {n : Nat} (u : Tower.Head) : Near n (.head u) (.head u)
  | pi {n : Nat} {a a' : Term n} {b b' : Term (n+1)} (ha : Near n a a') (hb : Near (n+1) b b') :
      Near n (.pi a b) (.pi a' b')
  | sigma {n : Nat} {a a' : Term n} {b b' : Term (n+1)} (ha : Near n a a') (hb : Near (n+1) b b') :
      Near n (.sigma a b) (.sigma a' b')
  | id {n : Nat} {a a' x x' y y' : Term n} (ha : Near n a a') (hx : Near n x x')
      (hy : Near n y y') : Near n (.id a x y) (.id a' x' y')
  | lam {n : Nat} {b b' : Term (n+1)} (hb : Near (n+1) b b') : Near n (.lam b) (.lam b')
  | app {n : Nat} {f f' x x' : Term n} (hf : Near n f f') (hx : Near n x x') :
      Near n (.app f x) (.app f' x')
  | pair {n : Nat} {x x' y y' : Term n} (hx : Near n x x') (hy : Near n y y') :
      Near n (.pair x y) (.pair x' y')
  | fst {n : Nat} {p p' : Term n} (hp : Near n p p') : Near n (.fst p) (.fst p')
  | snd {n : Nat} {p p' : Term n} (hp : Near n p p') : Near n (.snd p) (.snd p')
  | refl {n : Nat} {x x' : Term n} (hx : Near n x x') : Near n (.refl x) (.refl x')
  | follow {n : Nat} {x y z : Term n} (h : Follows L x y) (near : Near n y z) : Near n x z

namespace Near

theorem same (x : Term n) : Near L n x x := by
  induction x with
  | var i => exact .var i
  | const c => exact .const c
  | head u => exact .head u
  | pi _ _ ha hb => exact .pi ha hb
  | sigma _ _ ha hb => exact .sigma ha hb
  | id _ _ _ ha hx hy => exact .id ha hx hy
  | lam _ hb => exact .lam hb
  | app _ _ hf hx => exact .app hf hx
  | pair _ _ hx hy => exact .pair hx hy
  | fst _ hp => exact .fst hp
  | snd _ hp => exact .snd hp
  | refl _ hx => exact .refl hx

theorem of_follows {x y : Term n} (h : Follows L x y) : Near L n x y := .follow h (.same y)

theorem moved {x y : Term n} (h : Near L n x y) (ρ : Ren n m) :
    Near L m (rename ρ x) (rename ρ y) := by
  induction h generalizing m with
  | var i => exact .var (ρ i)
  | const c => exact .const c
  | head u => exact .head u
  | pi _ _ ha hb => exact .pi (ha ρ) (hb _)
  | sigma _ _ ha hb => exact .sigma (ha ρ) (hb _)
  | id _ _ _ ha hx hy => exact .id (ha ρ) (hx ρ) (hy ρ)
  | lam _ hb => exact .lam (hb _)
  | app _ _ hf hx => exact .app (hf ρ) (hx ρ)
  | pair _ _ hx hy => exact .pair (hx ρ) (hy ρ)
  | fst _ hp => exact .fst (hp ρ)
  | snd _ hp => exact .snd (hp ρ)
  | refl _ hx => exact .refl (hx ρ)
  | follow h _ ih =>
    refine .follow (fun σ K v read => ?_) (ih ρ)
    rw [subst_rename] at read ⊢
    exact h _ K v read

theorem lifted {σ τ : Sub Tower.Head n m} (each : ∀ i, Near L m (σ i) (τ i)) (i : Fin (n+1)) :
    Near L (m+1) (liftSub σ i) (liftSub τ i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact .var 0
  · exact (each j).moved wk

theorem placed {x y : Term n} (h : Near L n x y) {σ τ : Sub Tower.Head n m}
    (each : ∀ i, Near L m (σ i) (τ i)) : Near L m (subst σ x) (subst τ y) := by
  induction h generalizing m with
  | var i => exact each i
  | const c => exact .const c
  | head u => exact .head u
  | pi _ _ ha hb => exact .pi (ha each) (hb (lifted each))
  | sigma _ _ ha hb => exact .sigma (ha each) (hb (lifted each))
  | id _ _ _ ha hx hy => exact .id (ha each) (hx each) (hy each)
  | lam _ hb => exact .lam (hb (lifted each))
  | app _ _ hf hx => exact .app (hf each) (hx each)
  | pair _ _ hx hy => exact .pair (hx each) (hy each)
  | fst _ hp => exact .fst (hp each)
  | snd _ hp => exact .snd (hp each)
  | refl _ hx => exact .refl (hx each)
  | follow h _ ih =>
    refine .follow (fun ρ K v read => ?_) (ih each)
    rw [subst_comp] at read ⊢
    exact h _ K v read

theorem inst {b b' : Term (n+1)} {x x' : Term n} (hb : Near L (n+1) b b') (hx : Near L n x x') :
    Near L n (inst0 x b) (inst0 x' b') :=
  hb.placed fun i => Fin.cases hx (fun j => .var j) i

/-- The values of the second term are values of the first one, also
when their surroundings are related in the same way. -/
theorem read {k : Nat} {x y : Term n} (h : Near L n x y) {K K' : Stack n}
    (s : StackOver (Near L) K K') {v : Term n} (read : eval L k n y K' = some v) :
    run L n x K = some v := by
  induction k generalizing n x y K K' v with
  | zero => cases read
  | succ k ih =>
    have layer {n : Nat} {x y : Term n} (h : Layer (Near L) x y) {K K' : Stack n}
        (s : StackOver (Near L) K K') {v : Term n} (read : eval L (k+1) n y K' = some v) :
        run L n x K = some v := by
      rw [run_step]
      exact step_over (fun h s read => ih h s read) inst h s read
    induction h with
    | var i => exact layer (.var i) s read
    | const c => exact layer (.const c) s read
    | head u => exact layer (.head u) s read
    | pi ha hb => exact layer (.pi ha hb) s read
    | sigma ha hb => exact layer (.sigma ha hb) s read
    | id ha hx hy => exact layer (.id ha hx hy) s read
    | lam hb => exact layer (.lam hb) s read
    | app hf hx => exact layer (.app hf hx) s read
    | pair hx hy => exact layer (.pair hx hy) s read
    | fst hp => exact layer (.fst hp) s read
    | snd hp => exact layer (.snd hp) s read
    | refl hx => exact layer (.refl hx) s read
    | follow h _ last =>
      have := h ids _ v (by rw [subst_ids]; exact last s read)
      rwa [subst_ids] at this

theorem run {x y : Term n} (h : Near L n x y) {K : Stack n} {v : Term n}
    (read : run L n y K = some v) : Values.run L n x K = some v := by
  obtain ⟨k,read⟩ := run_iff.mp read
  exact h.read (StackOver.same (fun _ x => .same x) K) read

end Near

/-! ### Computation and displays -/

theorem follows_beta (b : Term (n+1)) (x : Term n) :
    Follows L (.app (.lam b) x) (inst0 x b) ∧ Follows L (inst0 x b) (.app (.lam b) x) :=
  Follows.both fun σ K => by
    rw [subst_inst0]
    exact (run_step _ _).trans (run_step _ _)

theorem follows_first (x y : Term n) :
    Follows L (.fst (.pair x y)) x ∧ Follows L x (.fst (.pair x y)) :=
  Follows.both fun _ _ => (run_step _ _).trans (run_step _ _)

theorem follows_second (x y : Term n) :
    Follows L (.snd (.pair x y)) y ∧ Follows L y (.snd (.pair x y)) :=
  Follows.both fun _ _ => (run_step _ _).trans (run_step _ _)

theorem follows_level {u v : Tower.Head} (h : Tower.rules.headEq u v) :
    Follows L (.head u : Term n) (.head v) ∧ Follows L (.head v : Term n) (.head u) :=
  Follows.both fun _ K => by
    change run L _ (.head u) K = run L _ (.head v) K
    rw [run_step,run_step]
    cases K with
    | nil => simp only [step,(leveled_iff u v).mpr ((level_iff u v).mpr h)]
    | cons f K => cases f <;> rfl

theorem near_step {x y : Term n} (h : Step Tower.rules.headEq x y Tower.rules.computation) :
    Near L n x y ∧ Near L n y x := by
  induction h with
  | betaPi b x => exact ⟨.of_follows (follows_beta b x).1,.of_follows (follows_beta b x).2⟩
  | betaSigmaFst x y => exact ⟨.of_follows (follows_first x y).1,.of_follows (follows_first x y).2⟩
  | betaSigmaSnd x y =>
    exact ⟨.of_follows (follows_second x y).1,.of_follows (follows_second x y).2⟩
  | head h => exact ⟨.of_follows (follows_level h).1,.of_follows (follows_level h).2⟩
  | root h => exact h.elim
  | congPiDom _ h => exact ⟨.pi h.1 (.same _),.pi h.2 (.same _)⟩
  | congPiCod _ h => exact ⟨.pi (.same _) h.1,.pi (.same _) h.2⟩
  | congSigmaDom _ h => exact ⟨.sigma h.1 (.same _),.sigma h.2 (.same _)⟩
  | congSigmaCod _ h => exact ⟨.sigma (.same _) h.1,.sigma (.same _) h.2⟩
  | congIdTy _ h => exact ⟨.id h.1 (.same _) (.same _),.id h.2 (.same _) (.same _)⟩
  | congIdLeft _ h => exact ⟨.id (.same _) h.1 (.same _),.id (.same _) h.2 (.same _)⟩
  | congIdRight _ h => exact ⟨.id (.same _) (.same _) h.1,.id (.same _) (.same _) h.2⟩
  | congLam _ h => exact ⟨.lam h.1,.lam h.2⟩
  | congAppFun _ h => exact ⟨.app h.1 (.same _),.app h.2 (.same _)⟩
  | congAppArg _ h => exact ⟨.app (.same _) h.1,.app (.same _) h.2⟩
  | congPairFst _ h => exact ⟨.pair h.1 (.same _),.pair h.2 (.same _)⟩
  | congPairSnd _ h => exact ⟨.pair (.same _) h.1,.pair (.same _) h.2⟩
  | congFst _ h => exact ⟨.fst h.1,.fst h.2⟩
  | congSnd _ h => exact ⟨.snd h.1,.snd h.2⟩
  | congRefl _ h => exact ⟨.refl h.1,.refl h.2⟩

open Relation (ReflTransGen)

variable {T : Theory}

theorem near_related (read : lawsRead T) (ok : coherent (laws T)) {x y : Term n}
    (h : Related T x y) :
    ReflTransGen (Near (laws T) n) x y ∧ ReflTransGen (Near (laws T) n) y x := by
  have both {n : Nat} {x y : Term n} (h : Follows (laws T) x y ∧ Follows (laws T) y x) :
      ReflTransGen (Near (laws T) n) x y ∧ ReflTransGen (Near (laws T) n) y x :=
    ⟨.single (.of_follows h.1),.single (.of_follows h.2)⟩
  have literal {n : Nat} {k : CollType} (a : Term n) {xs ys : List (Term n)} (h : Alike k xs ys) :
      Follows (laws T) (collLit k a xs) (collLit k a ys) ∧
        Follows (laws T) (collLit k a ys) (collLit k a xs) :=
    Follows.both fun σ K => by
      rw [subst_collLit,subst_collLit]
      exact run_alike ok _ (h.map _) K
  induction h with
  | computation h =>
    induction h with
    | rel _ _ h => exact ⟨.single (near_step h).1,.single (near_step h).2⟩
    | refl _ => exact ⟨.refl,.refl⟩
    | symm _ _ _ ih => exact ⟨ih.2,ih.1⟩
    | trans _ _ _ _ _ one two => exact ⟨one.1.trans two.1,two.2.trans one.2⟩
  | same _ => exact ⟨.refl,.refl⟩
  | trans _ _ one two => exact ⟨one.1.trans two.1,two.2.trans one.2⟩
  | symm _ ih => exact ⟨ih.2,ih.1⟩
  | app _ _ hf hx =>
    exact ⟨(hf.1.lift (fun f => Tm.app f _) fun _ _ h => .app h (.same _)).trans
        (hx.1.lift (Tm.app _) fun _ _ h => .app (.same _) h),
      (hf.2.lift (fun f => Tm.app f _) fun _ _ h => .app h (.same _)).trans
        (hx.2.lift (Tm.app _) fun _ _ h => .app (.same _) h)⟩
  | lam _ h => exact ⟨h.1.lift Tm.lam fun _ _ h => .lam h,h.2.lift Tm.lam fun _ _ h => .lam h⟩
  | bag a perm => exact both (literal (k := .hashBag) a perm)
  | set a members => exact both (literal (k := .hashSet) a members)
  | collapse source one _ ih =>
    obtain ⟨o,xs,law,rfl,form⟩ := lawsRead.law read source one
    have mem : o ∈ laws T := List.mem_filterMap.mpr ⟨_,source,law⟩
    have first := both (Follows.both fun σ K => run_reduced ok mem form σ K)
    exact ⟨first.1.trans ih.1,ih.2.trans first.2⟩

/-- Terms that display one another have the same value, or both have
none, in all surroundings. -/
theorem related_run (read : lawsRead T) (ok : coherent (laws T)) {x y : Term n}
    (h : Related T x y) (K : Stack n) : run (laws T) n x K = run (laws T) n y K := by
  have go {x y : Term n} (h : ReflTransGen (Near (laws T) n) x y) {v : Term n}
      (value : run (laws T) n y K = some v) : run (laws T) n x K = some v := by
    induction h with
    | refl => exact value
    | tail _ near ih => exact ih (near.run value)
  have both := near_related read ok h
  exact Option.ext fun v => ⟨go both.2,go both.1⟩

end Values

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display
