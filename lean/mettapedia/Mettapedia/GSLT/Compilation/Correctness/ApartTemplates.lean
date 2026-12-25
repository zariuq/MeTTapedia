module

public import Mettapedia.GSLT.Compilation.Correctness.ApartRenaming
public import Mettapedia.GSLT.Compilation.Correctness.ApartValues
public import Mettapedia.GSLT.Compilation.Correctness.ConstructorTemplates

/-!
# Unknown rests in instances of templates

Take the part of a term that is reached from its root through constructors
without laws and through binders. No collection that is put in the place of a
rest changes it. If two terms have different constructors at one such place,
or two parts that differ for all values of the rests, then the terms differ
for all values of the rests, and the test finds it out.

So two instances of one template differ as soon as the fields at one visible
place do. The instances of two templates that clash differ in any case. That a
term has this part of a template depends on its value only.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.OSLF.MeTTaIL.Syntax (CollType)
open ConstructorNames (collLit unfoldCollLit unfoldCollLit_eq collOf? collOf_nil collOf_cons
  collNilName collConsName)
open Values (canon run same_iff settled_run settled_app join_app)
open TemplateInstances

namespace Unknown

variable {T : Theory} {L : List CollectionLaw} {n m : Nat}

private theorem parts {x y : Bool} (h : x && y) : x ∧ y := Bool.and_eq_true_iff.mp h

/-! ### The outermost constructor of a value -/

theorem top_canon (t : Term n) : top (canon t) = top t := by
  cases t with
  | app f x =>
    obtain ⟨g,y,form⟩ := join_app (canon f) (canon x)
    change top (Values.join (canon f) (canon x)) = _
    rw [form]
    rfl
  | _ => rfl

theorem below_canon {t : Term n} (calm : settled L t) (plain : unfoldCollLit t = none) :
    below (canon t) = ((below t).1.map canon,(below t).2.map canon) := by
  cases t with
  | app f x => rw [Values.canon_app calm plain]; rfl
  | _ => rfl

theorem below_height (t : Term n) : (∀ p ∈ (below t).1, height p < height t) ∧
    ∀ p ∈ (below t).2, height p < height t := by
  cases t <;> simp only [below,height,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true,true_and] <;> omega

theorem reading_literal {t : Term n} (plain : reading L t = none) : unfoldCollLit t = none := by
  cases found : unfoldCollLit t with
  | none => rfl
  | some w =>
    obtain ⟨k,a,xs⟩ := w
    obtain rfl := unfoldCollLit_eq found
    cases xs with
    | nil =>
      change reading L (.app (.const (collNilName k)) a) = _ at plain
      simp only [reading,collOf_nil,reduceCtorEq] at plain
    | cons x xs =>
      change reading L (.app (.app (.app (.const (collConsName k)) a) x) (collLit k a xs)) = _
        at plain
      simp only [reading,collOf_cons,Option.map_some,reduceCtorEq] at plain

theorem stiff_sure {W : Fin n → Bool} {t : Term n} (h : stiff L W t) : sure L W t := by
  cases t <;> first | exact h | rfl

theorem stiff_cell {W : Fin n → Bool} {c : DeclName} (h : stiff L W (.const c : Term n)) :
    lawAt L c = none ∧ collOf? collNilName c = none ∧ collOf? collConsName c = none := by
  simp only [stiff,isCell,Bool.and_eq_true,Option.isNone_iff_eq_none,Bool.not_eq_true',
    Bool.or_eq_false_iff,Option.isSome_eq_false_iff] at h
  exact ⟨h.1,h.2⟩

/-- A term that keeps its constructor is no collection with a splicing law and
no literal collection. -/
theorem sure_reading {W : Fin n → Bool} {t : Term n} (h : sure L W t) : reading L t = none := by
  unfold reading
  split
  · rename_i c a x r
    rw [(stiff_cell (W := W) (c := c) h).2.2]
    rfl
  · rename_i c a
    obtain ⟨law,nil,_⟩ := stiff_cell (W := W) (c := c) h
    rw [nil,law]
    rfl
  · rfl

theorem stiff_named {W : Fin n → Bool} {t : Term n} {c : DeclName} (named : headName? t = some c)
    (hard : solid L c) : stiff L W t := by
  induction t with
  | const d =>
    obtain rfl := Option.some.inj named
    obtain ⟨one,two⟩ := parts hard
    exact Bool.and_eq_true_iff.mpr ⟨(parts one).1,two⟩
  | app f x ih _ => exact ih named
  | _ => cases named

/-! ### Settled terms that keep their constructors -/

/-- Without unknown rests the test compares the terms. -/
theorem apartAt_closed {W : Fin n → Bool} {x y : Term n}
    (gone : (occurs false W x || occurs false W y) = false) (k : Nat) :
    apartAt L k W x y = !same x y := by
  cases k with
  | zero => simp only [apartAt,gone,Bool.not_false,Bool.true_and]
  | succ k => simp only [apartAt,gone,Bool.false_eq_true,ite_false]

/-- Two applications whose functions keep their heads are apart only if two of
their parts are. -/
theorem apartAt_parts {W : Fin n → Bool} {f g x y : Term n} (cx : settled L (.app f x))
    (cy : settled L (.app g y)) (sf : stiff L W f) (sg : stiff L W g) {k : Nat}
    (far : apartAt L k W (.app f x) (.app g y)) :
    ∃ j, j ≤ k-1 ∧ (apartAt L j W f g ∨ apartAt L j W x y) := by
  have rx : reading L (.app f x) = none := sure_reading (W := W) sf
  have ry : reading L (.app g y) = none := sure_reading (W := W) sg
  by_cases used : (occurs false W (.app f x) || occurs false W (.app g y)) = true
  · cases k with
    | zero => simp only [apartAt,used,Bool.not_true,Bool.false_and,Bool.false_eq_true] at far
    | succ k =>
      refine ⟨k,le_rfl,?_⟩
      simp only [apartAt,used,ite_true,rx,ry,Option.or_none] at far
      obtain ⟨_,far⟩ := parts far
      simpa [top,below] using far
  · have gone := Bool.eq_false_iff.mpr used
    rw [apartAt_closed gone] at far
    simp only [occurs,Bool.false_and,Bool.false_or,Bool.or_eq_false_iff] at gone
    refine ⟨0,Nat.zero_le _,?_⟩
    rw [apartAt_closed (by rw [gone.1.1,gone.2.1]; rfl),
      apartAt_closed (by rw [gone.1.2,gone.2.2]; rfl)]
    by_contra both
    simp only [not_or,Bool.not_eq_true',Bool.not_eq_false] at both
    obtain ⟨cf,ca,_⟩ := settled_app cx
    obtain ⟨cg,cb,_⟩ := settled_app cy
    have equal : same (.app f x) (.app g y) := (same_iff cx cy).mpr (by
      rw [Values.canon_app cx (reading_literal rx),Values.canon_app cy (reading_literal ry),
        (same_iff cf cg).mp both.1,(same_iff ca cb).mp both.2])
    rw [equal] at far
    cases far

theorem stiff_spine {W : Fin n → Bool} {f : Term n} : ∀ {k : Nat} (σ : Fin k → Term n),
    stiff L W (spine f k σ) = stiff L W f
  | 0, _ => rfl
  | _+1, σ => stiff_spine fun i => σ i.succ

/-- Two terms with one constructor are apart only if two of their fields are. -/
theorem apartAt_spine {W : Fin n → Bool} {c : DeclName} (hard : stiff L W (.const c : Term n)) :
    ∀ {j k : Nat} {σ τ : Fin j → Term n}, settled L (spine (.const c) j σ) →
      settled L (spine (.const c) j τ) →
        apartAt L k W (spine (.const c) j σ) (spine (.const c) j τ) →
          ∃ i d, d ≤ k-1 ∧ apartAt L d W (σ i) (τ i)
  | 0, k, _, _, calm, _, far => by
    have equal : same (.const c : Term n) (.const c) := (same_iff calm calm).mpr rfl
    change apartAt L k W (.const c) (.const c) at far
    rw [apartAt_closed rfl,equal] at far
    cases far
  | j+1, k, σ, τ, cx, cy, far => by
    obtain ⟨d,le,far⟩ := apartAt_parts cx cy (by rw [stiff_spine]; exact hard)
      (by rw [stiff_spine]; exact hard) far
    rcases far with far | far
    · obtain ⟨i,e,less,far⟩ := apartAt_spine hard (settled_app cx).1 (settled_app cy).1 far
      exact ⟨i.succ,e,by omega,far⟩
    · exact ⟨0,d,le,far⟩

/-! ### Variables in instances -/

theorem waits_head {t : Term n} (h : waits t) : ∃ c, headName? t = some c ∧ isCell c := by
  unfold waits at h
  split at h
  · exact ⟨_,rfl,by simp only [isCell,h,Bool.or_true]⟩
  · cases h

/-- A variable in a term with a constructor stands in one of the fields. -/
theorem occurs_spine (rest : Bool) {c : DeclName} (plain : isCell c = false) {W : Fin n → Bool} :
    ∀ {k : Nat} {σ : Fin k → Term n}, occurs rest W (spine (.const c) k σ) →
      ∃ i, occurs rest W (σ i)
  | 0, _, h => nomatch h
  | k+1, σ, h => by
    rcases Bool.or_eq_true_iff.mp h with h | h
    · obtain ⟨_,cell⟩ := parts (parts h).1
      obtain ⟨d,named,cell⟩ := waits_head cell
      rw [headName_spine] at named
      obtain rfl := Option.some.inj named
      rw [plain] at cell
      cases cell
    · rcases Bool.or_eq_true_iff.mp h with h | h
      · obtain ⟨i,h⟩ := occurs_spine rest plain h
        exact ⟨i.succ,h⟩
      · exact ⟨0,h⟩

/-- A variable of a field occurs in each instance that shows the field. -/
theorem occurs_visible (rest : Bool) {p : Term m} : ∀ {n : Nat} {S : Fin m → Term n → Prop}
    {W : Fin n → Bool} {t : Term n} {i : Fin m}, visible L p i → fits L p S t →
      (∀ a, S i a → occurs rest W a) → occurs rest W t := by
  induction p with
  | var j =>
    intro n S W t i h ht used
    obtain rfl := beq_iff_eq.mp h
    exact used t ht
  | app f x hf hx =>
    intro n S W t i h ht used
    obtain ⟨hard,h⟩ := parts h
    obtain ⟨g,y,rfl,fg,xy⟩ := ht hard
    exact Bool.or_eq_true_iff.mpr (.inr (Bool.or_eq_true_iff.mpr
      ((Bool.or_eq_true_iff.mp h).imp (hf · fg used) (hx · xy used))))
  | lam q ih =>
    intro n S W t i h ht used
    obtain ⟨s,rfl,ht⟩ := ht
    refine ih (i := i.succ) (W := up W) (t := s) h ht ?_
    rintro _ ⟨a,rfl,ha⟩
    rw [← relabel_variables,occurs_relabel (Relabels.variables L) rest (v := wk) (W := W)
      (W' := up W) (fun _ => rfl) (within_all _)]
    exact used a ha
  | _ => intro n S W t i h; cases h

section Theory

theorem same_head {t u : Term n} (ct : settled L t) (cu : settled L u) (h : same t u) :
    headName? t = headName? u := by
  rw [← headName_canon t,← headName_canon u,(same_iff ct cu).mp h]

variable (read : lawsRead T) (ok : coherent (laws T))
include read ok

theorem apartAt_values {W : Fin n → Bool} {t u : Term n} (ct : settled (laws T) t)
    (cu : settled (laws T) u) {k : Nat} (far : apartAt (laws T) k W t u) : canon t ≠ canon u := by
  have value {t : Term n} (calm : settled (laws T) t) :
      run (laws T) n (subst ids t) [] = some (canon t) := by
    rw [subst_ids]
    exact settled_run ok calm
  exact apartAt_sound read ok k (.none (W := W)) ct cu far (value ct) (value cu)

/-- Two such terms are apart if their constructors or two of their parts are. -/
theorem apartAt_step {W : Fin n → Bool} {t u : Term n} (ct : settled (laws T) t)
    (cu : settled (laws T) u) (st : sure (laws T) W t) (su : sure (laws T) W u) {k : Nat}
    (far : top t ≠ top u ∨
      (∃ p ∈ (below t).1.zip (below u).1, apartAt (laws T) k W p.1 p.2) ∨
        ∃ p ∈ (below t).2.zip (below u).2, apartAt (laws T) k (up W) p.1 p.2) :
    apartAt (laws T) (k+1) W t u := by
  have rt := sure_reading st
  have ru := sure_reading su
  rw [apartAt]
  split
  · rw [rt,ru]
    simp only [Option.or_none,st,su,Bool.true_and,Bool.or_eq_true,bne_iff_ne,List.any_eq_true]
    exact far
  · refine Bool.not_eq_true' _ |>.mpr (Bool.eq_false_iff.mpr fun equal => ?_)
    have value := (same_iff ct cu).mp equal
    have places := below_canon ct (reading_literal rt)
    rw [value,below_canon cu (reading_literal ru)] at places
    obtain ⟨left,right⟩ := Prod.mk.inj places
    have pairs {j : Nat} {xs ys : List (Term j)} (h : ys.map canon = xs.map canon) :
        ∀ p ∈ xs.zip ys, canon p.1 = canon p.2 := by
      induction xs generalizing ys with
      | nil => exact fun _ mem => nomatch mem
      | cons x xs ih =>
        cases ys with
        | nil => exact fun _ mem => nomatch mem
        | cons y ys =>
          obtain ⟨one,rest⟩ := List.cons.inj h
          exact List.forall_mem_cons.mpr ⟨one.symm,ih rest⟩
    rcases far with other | ⟨p,here,far⟩ | ⟨p,here,far⟩
    · exact other (by rw [← top_canon t,value,top_canon])
    · obtain ⟨one,two⟩ := List.of_mem_zip here
      exact apartAt_values read ok ((below_settled ct).1 _ one) ((below_settled cu).1 _ two) far
        (pairs left p here)
    · obtain ⟨one,two⟩ := List.of_mem_zip here
      exact apartAt_values read ok ((below_settled ct).2 _ one) ((below_settled cu).2 _ two) far
        (pairs right p here)

theorem apartAt_app {W : Fin n → Bool} {f g x y : Term n} (ct : settled (laws T) (.app f x))
    (cu : settled (laws T) (.app g y)) (st : stiff (laws T) W f) (su : stiff (laws T) W g) {k : Nat}
    (far : apartAt (laws T) k W f g ∨ apartAt (laws T) k W x y) :
    apartAt (laws T) (k+1) W (.app f x) (.app g y) := by
  refine apartAt_step read ok ct cu st su (.inr (.inl ?_))
  rcases far with far | far
  · exact ⟨(f,g),List.mem_cons_self,far⟩
  · exact ⟨(x,y),List.mem_cons_of_mem _ List.mem_cons_self,far⟩

/-- Terms with different heads are apart. -/
theorem apartAt_heads {W : Fin n → Bool} {t : Term n} : ∀ {u : Term n}, settled (laws T) t →
    settled (laws T) u → sure (laws T) W t → sure (laws T) W u → headName? t ≠ headName? u →
      ∀ k, height t + height u < k → apartAt (laws T) k W t u := by
  induction t with
  | app f x ih _ =>
    intro u ct cu st su other k enough
    obtain _ | k := k
    · omega
    cases u with
    | app g y =>
      simp only [height] at enough
      exact apartAt_app read ok ct cu st su (.inl (ih (settled_app ct).1 (settled_app cu).1
        (stiff_sure st) (stiff_sure su) other k (by omega)))
    | _ => exact apartAt_step read ok ct cu st su (.inl (by simp [top]))
  | const c =>
    intro u ct cu st su other k enough
    obtain _ | k := k
    · omega
    cases u with
    | const d =>
      rw [apartAt_closed (by rfl)]
      refine Bool.not_eq_true' _ |>.mpr (Bool.eq_false_iff.mpr fun equal => ?_)
      exact other (same_head ct cu equal)
    | _ => exact apartAt_step read ok ct cu st su (.inl (by simp [top]))
  | _ =>
    intro u ct cu st su other k enough
    obtain _ | k := k
    · omega
    cases u <;> first
      | exact absurd rfl other
      | exact apartAt_step read ok ct cu st su (.inl (by simp [top]))

/-! ### Places of a template -/

omit read ok in
private theorem firm_stiff {W : Fin n → Bool} {p : Term m} (hard : firm L p)
    {S : Fin m → Term n → Prop} {g : Term n} (h : fits L p S g) : stiff L W g := by
  obtain ⟨c,named,here⟩ := firm.head hard
  exact stiff_named ((fits_head hard h).trans named) here

/-- Instances of templates that clash are apart. -/
theorem clash_apart {p : Term m} : ∀ {j n : Nat} {q : Term j} {S : Fin m → Term n → Prop}
    {S' : Fin j → Term n → Prop} {W : Fin n → Bool} {t u : Term n}, clash (laws T) p q →
      fits (laws T) p S t → fits (laws T) q S' u → settled (laws T) t → settled (laws T) u →
        ∀ k, height t + height u < k → apartAt (laws T) k W t u := by
  induction p with
  | const c =>
    intro j n q S S' W t u h ht hu ct cu k enough
    obtain ⟨hc,h⟩ := parts h
    obtain rfl := ht hc
    obtain _ | k := k
    · omega
    cases q with
    | const d =>
      obtain ⟨hd,other⟩ := parts h
      obtain rfl := hu hd
      exact apartAt_heads read ok ct cu (stiff_sure (stiff_named rfl hc))
        (stiff_sure (stiff_named rfl hd))
        (fun same => of_decide_eq_true other (Option.some.inj same)) _ enough
    | app g y =>
      obtain ⟨g',y',rfl,fg,_⟩ := hu h
      exact apartAt_step read ok ct cu (stiff_sure (stiff_named rfl hc)) (firm_stiff h fg)
        (.inl (by simp [top]))
    | _ => cases h
  | app f x hf hx =>
    intro j n q S S' W t u h ht hu ct cu k enough
    obtain ⟨hard,h⟩ := parts h
    obtain ⟨g,y,rfl,fg,xy⟩ := ht hard
    obtain _ | k := k
    · omega
    cases q with
    | const d =>
      obtain rfl := hu h
      exact apartAt_step read ok ct cu (firm_stiff hard fg) (stiff_sure (stiff_named rfl h))
        (.inl (by simp [top]))
    | app f' x' =>
      obtain ⟨hard',h⟩ := parts h
      obtain ⟨g',y',rfl,fg',xy'⟩ := hu hard'
      simp only [height] at enough
      have one := settled_app ct
      have two := settled_app cu
      refine apartAt_app read ok ct cu (firm_stiff hard fg) (firm_stiff hard' fg') ?_
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact .inl (hf h fg fg' one.1 two.1 k (by omega))
      · exact .inr (hx h xy xy' one.2.1 two.2.1 k (by omega))
    | _ => cases h
  | lam p ih =>
    intro j n q S S' W t u h ht hu ct cu k enough
    obtain _ | k := k
    · omega
    cases q with
    | lam q =>
      obtain ⟨s,rfl,ht⟩ := ht
      obtain ⟨s',rfl,hu⟩ := hu
      simp only [height] at enough
      exact apartAt_step read ok ct cu rfl rfl
        (.inr (.inr ⟨(s,s'),List.mem_cons_self,ih h ht hu ct cu k (by omega)⟩))
    | _ => cases h
  | _ => intro j n q S S' W t u h; cases h

/-- Instances of one template are apart if the fields at one visible place are. -/
theorem visible_apart {p : Term m} : ∀ {n : Nat} {S S' : Fin m → Term n → Prop}
    {W : Fin n → Bool} {t u : Term n} {i : Fin m}, visible (laws T) p i → fits (laws T) p S t →
      fits (laws T) p S' u → settled (laws T) t → settled (laws T) u →
        (∀ a b, S i a → S' i b → settled (laws T) a → settled (laws T) b →
          ∀ k, height a + height b < k → apartAt (laws T) k W a b) →
          ∀ k, height t + height u < k → apartAt (laws T) k W t u := by
  induction p with
  | var j =>
    intro n S S' W t u i h ht hu ct cu far k enough
    obtain rfl := beq_iff_eq.mp h
    exact far t u ht hu ct cu k enough
  | app f x hf hx =>
    intro n S S' W t u i h ht hu ct cu far k enough
    obtain ⟨hard,h⟩ := parts h
    obtain ⟨g,y,rfl,fg,xy⟩ := ht hard
    obtain ⟨g',y',rfl,fg',xy'⟩ := hu hard
    obtain _ | k := k
    · omega
    simp only [height] at enough
    have one := settled_app ct
    have two := settled_app cu
    refine apartAt_app read ok ct cu (firm_stiff hard fg) (firm_stiff hard fg') ?_
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact .inl (hf h fg fg' one.1 two.1 far k (by omega))
    · exact .inr (hx h xy xy' one.2.1 two.2.1 far k (by omega))
  | lam q ih =>
    intro n S S' W t u i h ht hu ct cu far k enough
    obtain ⟨s,rfl,ht⟩ := ht
    obtain ⟨s',rfl,hu⟩ := hu
    obtain _ | k := k
    · omega
    simp only [height] at enough
    refine apartAt_step read ok ct cu rfl rfl (.inr (.inr ⟨(s,s'),List.mem_cons_self,
      ih (i := i.succ) h ht hu ct cu ?_ k (by omega)⟩))
    rintro _ _ ⟨a,rfl,ha⟩ ⟨b,rfl,hb⟩ ca cb k enough
    have wide : Function.Injective (wk : Ren n (n+1)) := Fin.succ_injective n
    rw [settled_rename wide] at ca cb
    rw [← relabel_variables,← relabel_variables] at enough ⊢
    rw [height_relabel,height_relabel] at enough
    rw [apartAt_relabel (Relabels.variables _) k wide (W := W) (fun _ => rfl) (within_all _)
      (within_all _)]
    exact far a b ha hb ca cb k enough
  | _ => intro n S S' W t u i h; cases h

end Theory

end Unknown

namespace TemplateInstances

variable {L : List CollectionLaw} {n m : Nat}

/-! ### The part of a template that stays belongs to the value -/

/-- Two substitutions that agree outside a set give the same term if no
variable of the set occurs. -/
theorem subst_outside {t : Term n} : ∀ {m : Nat} {W : Fin n → Bool} {σ τ : Sub Tower.Head n m},
    Unknown.occurs false W t = false → (∀ i, W i = false → σ i = τ i) → subst σ t = subst τ t := by
  have lifted {n m : Nat} {W : Fin n → Bool} {σ τ : Sub Tower.Head n m}
      (agree : ∀ i, W i = false → σ i = τ i) (i : Fin (n+1)) :
      up W i = false → liftSub σ i = liftSub τ i := by
    refine Fin.cases (fun _ => rfl) (fun i here => ?_) i
    exact congrArg (rename wk) (agree i here)
  induction t with
  | var i => exact fun none agree => agree i none
  | const | head => exact fun _ _ => rfl
  | pi a b ha hb | sigma a b ha hb =>
    intro m W σ τ none agree
    obtain ⟨one,two⟩ := Bool.or_eq_false_iff.mp none
    simp only [subst,ha one agree,hb two (lifted agree)]
  | pair a b ha hb =>
    intro m W σ τ none agree
    obtain ⟨one,two⟩ := Bool.or_eq_false_iff.mp none
    simp only [subst,ha one agree,hb two agree]
  | id a x y ha hx hy =>
    intro m W σ τ none agree
    obtain ⟨one,rest⟩ := Bool.or_eq_false_iff.mp none
    obtain ⟨two,three⟩ := Bool.or_eq_false_iff.mp rest
    simp only [subst,ha one agree,hx two agree,hy three agree]
  | app f x hf hx =>
    intro m W σ τ none agree
    obtain ⟨_,rest⟩ := Bool.or_eq_false_iff.mp none
    obtain ⟨one,two⟩ := Bool.or_eq_false_iff.mp rest
    simp only [subst,hf one agree,hx two agree]
  | lam b hb => exact fun none agree => congrArg Tm.lam (hb none (lifted agree))
  | fst b hb => exact fun none agree => congrArg Tm.fst (hb none agree)
  | snd b hb => exact fun none agree => congrArg Tm.snd (hb none agree)
  | refl b hb => exact fun none agree => congrArg Tm.refl (hb none agree)

/-- A term in which the newest variable does not occur is a term without it. -/
theorem unused_newest {t : Term (n+1)}
    (none : Unknown.occurs false (fun i => decide (i = 0)) t = false) : ∃ s, t = rename wk s := by
  let some : Term n := .const .anonymous
  refine ⟨inst0 some t,?_⟩
  rw [← subst_ids (rename wk (inst0 some t)),subst_rename,inst0,subst_comp]
  conv_lhs => rw [← subst_ids t]
  refine subst_outside none fun i other => ?_
  cases i using Fin.cases with
  | zero => cases other
  | succ i => rfl

private theorem occurs_weakened (t : Term n) :
    Unknown.occurs false (fun i => decide (i = 0)) (rename wk t) = false := by
  rw [← relabel_variables,Unknown.occurs_relabel (Relabels.variables []) false (v := wk)
    (W := fun _ => false) (fun i => decide_eq_false (Fin.succ_ne_zero i)) (within_all t)]
  exact Unknown.occurs_none false (fun _ => rfl) t

/-- If two terms have the same value and one of them has the part of a
template that stays, then so has the other. The terms for the fields only have
to keep their property when the value is kept. -/
theorem fits_same {p : Term m} : ∀ {n : Nat} {S S' : Fin m → Term n → Prop} {t u : Term n},
    (∀ i a b, S i a → settled L a → settled L b → same a b → S' i b) →
      fits L p S t → settled L t → settled L u → same t u → fits L p S' u := by
  induction p with
  | var i => exact fun keep h ct cu alike => keep i _ _ h ct cu alike
  | const c =>
    intro n S S' t u keep h ct cu alike hard
    obtain rfl := h hard
    exact Values.canon_const.mp ((same_iff ct cu).mp alike).symm
  | app f x hf hx =>
    intro n S S' t u keep h ct cu alike hard
    obtain ⟨g,y,rfl,one,two⟩ := h hard
    obtain ⟨c,named,solid⟩ := firm.head hard
    have head := (fits_head hard one).trans named
    have same := (same_iff ct cu).mp alike
    rw [canon_app head solid] at same
    have top : headName? u = some c := by
      rw [← headName_canon,← same]
      change headName? (canon g) = _
      rw [headName_canon,head]
    cases u with
    | const d => cases same
    | app g' y' =>
      have front : headName? g' = some c := top
      rw [canon_app front solid] at same
      obtain ⟨left,right⟩ := Tm.app.inj same
      obtain ⟨cg,cy,_⟩ := settled_app ct
      obtain ⟨cg',cy',_⟩ := settled_app cu
      exact ⟨g',y',rfl,hf keep one cg cg' ((same_iff cg cg').mpr left),
        hx keep two cy cy' ((same_iff cy cy').mpr right)⟩
    | _ => cases top
  | lam q ih =>
    intro n S S' t u keep h ct cu alike
    obtain ⟨s,rfl,h⟩ := h
    have same := (same_iff ct cu).mp alike
    cases u with
    | lam s' =>
      have ct : settled L s := ct
      have cu : settled L s' := cu
      refine ⟨s',rfl,ih (fun i a b here ca cb alike => ?_) h ct cu
        ((same_iff ct cu).mpr (Tm.lam.inj same))⟩
      cases i using Fin.cases with
      | zero => trivial
      | succ i =>
        obtain ⟨a,rfl,here⟩ := here
        obtain ⟨b,rfl⟩ := unused_newest ((Unknown.occurs_same alike _ _).symm.trans
          (occurs_weakened a))
        have wide : Function.Injective (wk : Ren n (n+1)) := Fin.succ_injective n
        have equal := (same_iff ca cb).mp alike
        rw [settled_rename wide] at ca cb
        exact ⟨b,rfl,keep i a b here ca cb
          ((same_iff ca cb).mpr (canon_rename wide ca cb equal))⟩
    | app g y =>
      obtain ⟨_,_,form⟩ := Values.join_app (canon g) (canon y)
      cases same.trans form
    | _ => cases same
  | _ => exact fun _ _ _ _ _ => trivial

end TemplateInstances

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display
