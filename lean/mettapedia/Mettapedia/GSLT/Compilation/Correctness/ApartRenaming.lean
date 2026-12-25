module

public import Mettapedia.GSLT.Compilation.Correctness.ApartTerms
public import Mettapedia.GSLT.Compilation.Correctness.SettledRenaming

/-!
# Unknown rests under a change of names

Rename the variables and the constants of two terms, so that no two of them
are identified and the operators keep their laws. Then the test for unknown
rests has the same answer, if the set of the variables that stand for rests is
renamed with the terms. So an inequality is stable under these renamings.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.OSLF.MeTTaIL.Syntax (CollType)
open Mettapedia.Algebra.Collections.Unification (Word)
open ConstructorNames (collOf? collOf?_eq_some collOf_nil collOf_cons collNilName collConsName)

namespace Unknown

variable {n m : Nat} {f : DeclName → DeclName} {known single : DeclName → Prop}
  {L M : List CollectionLaw}

section Images

variable (h : Relabels f known single L M)

include h

theorem waits_relabel {v : Ren n m} {t : Term n} (ht : Within known t) :
    waits (relabel f v t) = waits t := by
  cases t with
  | app g x =>
    cases g with
    | app g y =>
      cases g with
      | const c => simp only [relabel,waits,h.cell c ht.1.1]
      | _ => rfl
    | _ => rfl
  | _ => rfl

theorem occurs_relabel (rest : Bool) {v : Ren n m} {W : Fin n → Bool} {W' : Fin m → Bool}
    (same : ∀ i, W' (v i) = W i) {t : Term n} (ht : Within known t) :
    occurs rest W' (relabel f v t) = occurs rest W t := by
  induction t generalizing m with
  | var i => simp only [relabel,occurs,same]
  | const | head => rfl
  | pi a b ha hb | sigma a b ha hb =>
    simp only [relabel,occurs,ha same ht.1,hb (up_relabel same) ht.2]
  | id a x y ha hx hy =>
    simp only [relabel,occurs,ha same ht.1,hx same ht.2.1,hy same ht.2.2]
  | lam b hb => exact hb (up_relabel same) ht
  | app g x hg hx =>
    have named : among W' (relabel f v x) = among W x := by
      cases x <;> simp only [relabel,among,same]
    simp only [relabel,occurs,waits_relabel h ht.1,named,hg same ht.1,hx same ht.2]
  | pair x y hx hy => simp only [relabel,occurs,hx same ht.1,hy same ht.2]
  | fst p ih | snd p ih | refl p ih => exact ih same ht

theorem rests_relabel {v : Ren n m} (hv : Function.Injective v) {x y : Term n}
    (hx : Within known x) (hy : Within known y) (i : Fin n) :
    rests (relabel f v x) (relabel f v y) (v i) = rests x y i := by
  have same (j : Fin n) : decide (v j = v i) = decide (j = i) := decide_eq_decide.mpr hv.eq_iff
  rw [rests,rests,occurs_relabel h true same hx,occurs_relabel h true same hy]

omit h in
theorem top_relabel (v : Ren n m) (t : Term n) : top (relabel f v t) = top t := by
  cases t <;> rfl

omit h in
theorem below_relabel (v : Ren n m) (t : Term n) : below (relabel f v t) =
    ((below t).1.map (relabel f v),(below t).2.map (relabel f (liftRen v))) := by
  cases t <;> rfl

omit h in
theorem within_below {t : Term n} (ht : Within known t) :
    (∀ p ∈ (below t).1, Within known p) ∧ ∀ p ∈ (below t).2, Within known p := by
  cases t <;> simp_all [below,Within]

theorem stiff_relabel {v : Ren n m} {W : Fin n → Bool} {W' : Fin m → Bool}
    (same : ∀ i, W' (v i) = W i) {t : Term n} (ht : Within known t) :
    stiff M W' (relabel f v t) = stiff L W t := by
  induction t with
  | var i => simp only [relabel,stiff,same]
  | const c =>
    simp only [relabel,stiff,isCell,h.law c ht,h.empty c ht,h.cell c ht,Option.isNone_map]
  | app _ _ ih _ => exact ih same ht.1
  | fst _ ih | snd _ ih => exact ih same ht
  | _ => rfl

theorem sure_relabel {v : Ren n m} {W : Fin n → Bool} {W' : Fin m → Bool}
    (same : ∀ i, W' (v i) = W i) {t : Term n} (ht : Within known t) :
    sure M W' (relabel f v t) = sure L W t := by
  cases t with
  | var i => simp only [relabel,sure,same]
  | app g _ => exact stiff_relabel h same (t := g) ht.1
  | fst p | snd p => exact stiff_relabel h same (t := p) ht
  | _ => rfl

theorem plain_relabel {v : Ren n m} {W : Fin n → Bool} {W' : Fin m → Bool}
    (same : ∀ i, W' (v i) = W i) {t : Term n} (ht : Within known t) :
    plain M W' (relabel f v t) = plain L W t := by
  rw [plain,plain,occurs_relabel h false same ht,sure_relabel h same ht]

theorem reading_relabel {v : Ren n m} {t : Term n} (ht : Within known t) :
    reading M (relabel f v t) =
      (reading L t).map fun p => (p.1,p.2.map (CollectionLaw.mapConst f)) := by
  have operator (c : DeclName) (hc : known c) (a : Term n) :
      reading M (relabel f v (.app (.const c) a)) =
        (reading L (.app (.const c) a)).map fun p => (p.1,p.2.map (.mapConst f)) := by
    simp only [relabel,reading,h.empty c hc,h.law c hc]
    cases collOf? collNilName c with
    | some i => rfl
    | none =>
      cases lawAt L c with
      | none => rfl
      | some o =>
        simp only [Option.map_some,Option.filter_some]
        change Option.map _ (if o.flatten then _ else _) = _
        split <;> rfl
  cases t with
  | app g r =>
    cases g with
    | const c => exact operator c ht.1 r
    | app g u =>
      cases g with
      | app g a =>
        cases g with
        | const c =>
          simp only [relabel,reading,h.cell c ht.1.1.1]
          cases collOf? collConsName c <;> rfl
        | _ => rfl
      | _ => rfl
    | _ => rfl
  | _ => rfl

omit h in
private theorem app_of {v : Ren n m} {x : Term n} {g y : Term m} (form : .app g y = relabel f v x) :
    ∃ g' y', x = .app g' y' ∧ g = relabel f v g' ∧ y = relabel f v y' := by
  cases x <;> simp only [relabel,Tm.app.injEq,reduceCtorEq] at form
  exact ⟨_,_,rfl,form⟩

omit h in
private theorem const_of {v : Ren n m} {x : Term n} {c : DeclName}
    (form : .const c = relabel f v x) : ∃ d, x = .const d ∧ c = f d := by
  cases x <;> simp only [relabel,Tm.const.injEq,reduceCtorEq] at form
  exact ⟨_,rfl,form⟩

/-- The terms that are related here are a term and its image. -/
theorem corresponds_relabel (v : Ren n m) {i : CollType} {o : Option CollectionLaw}
    (mem : ∀ p, o = some p → p ∈ L) : Corresponds i o (o.map (CollectionLaw.mapConst f))
      fun (x : Term n) (t : Term m) => Within known x ∧ t = relabel f v x where
  cell := by
    rintro a u r t ⟨w,rfl⟩
    have shape := h.cell _ w.1.1.1
    rw [collOf_cons] at shape
    exact ⟨relabel f v a,relabel f v u,relabel f v r,by
      simp only [relabel,collOf?_eq_some shape],⟨w.1.2,rfl⟩,w.2,rfl⟩
  cell_only := by
    rintro x a u r ⟨w,form⟩
    obtain ⟨g,r,rfl,form,_⟩ := app_of form
    obtain ⟨g,u,rfl,form,_⟩ := app_of form
    obtain ⟨g,a,rfl,form,_⟩ := app_of form
    obtain ⟨c,rfl,name⟩ := const_of form
    have shape := h.cell _ w.1.1.1
    rw [← name,collOf_cons] at shape
    exact ⟨a,u,r,by rw [collOf?_eq_some shape.symm]⟩
  empty := by
    rintro a t ⟨w,rfl⟩
    have shape := h.empty _ w.1
    rw [collOf_nil] at shape
    exact ⟨relabel f v a,by simp only [relabel,collOf?_eq_some shape]⟩
  empty_only := by
    rintro x a ⟨w,form⟩
    obtain ⟨g,a,rfl,form,_⟩ := app_of form
    obtain ⟨c,rfl,name⟩ := const_of form
    have shape := h.empty _ w.1
    rw [← name,collOf_nil] at shape
    exact ⟨a,by rw [collOf?_eq_some shape.symm]⟩
  law := Option.isSome_map.symm
  carrier := by
    rintro p p' s t rfl same ⟨w,rfl⟩
    cases same
    exact ⟨relabel f v s,rfl,w.2,rfl⟩
  carrier_only := by
    rintro p p' x s rfl same ⟨w,form⟩
    cases same
    obtain ⟨g,s,rfl,form,_⟩ := app_of form
    obtain ⟨c,rfl,name⟩ := const_of form
    exact ⟨s,by rw [h.injective _ _ w.1 (h.parts p (mem p rfl)).1 name.symm]⟩
  unit := by
    rintro p p' u t rfl same named ⟨_,rfl⟩
    cases same
    exact ⟨f u,by simp only [CollectionLaw.mapConst,named,Option.map_some],rfl⟩
  unit_only := by
    rintro p p' u x rfl same named ⟨w,form⟩
    cases same
    obtain ⟨u',unit,rfl⟩ := Option.map_eq_some_iff.mp named
    obtain ⟨c,rfl,name⟩ := const_of form
    exact ⟨u',unit,by rw [h.injective _ _ w ((h.parts p (mem p rfl)).2.2 u' unit) name.symm]⟩

omit h in
private theorem flipped {α β α' β' : Type} {R : α → β → Prop} {S : α' → β' → Prop} {xs : Word α α'}
    {ys : Word β β'} (h : List.Forall₂ (Sum.LiftRel R S) xs ys) :
    List.Forall₂ (Sum.LiftRel (fun b a => R a b) fun b a => S a b) ys xs :=
  h.flip.imp fun _ _ one => by
    cases one with
    | inl h => exact .inl h
    | inr h => exact .inr h

omit h in
private theorem any_zip {α β γ δ : Type} {p : α → γ} {q : β → δ} {s : γ → δ → Bool}
    {s' : α → β → Bool} {xs : List α} {ys : List β}
    (each : ∀ x ∈ xs, ∀ y ∈ ys, s (p x) (q y) = s' x y) :
    ((xs.map p).zip (ys.map q)).any (fun w => s w.1 w.2) = (xs.zip ys).any fun w => s' w.1 w.2 := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      simp only [List.map_cons,List.zip_cons_cons,List.any_cons]
      rw [each x List.mem_cons_self y List.mem_cons_self,ih fun x hx y hy =>
        each x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)]

theorem alike_relabel {v : Ren n m} (hv : Function.Injective v) {R : Term n → Term m → Prop}
    (image : ∀ {x t}, R x t → Within known x ∧ t = relabel f v x)
    {x y : Term n ⊕ (Bool × Term n)} {t u : Term m ⊕ (Bool × Term m)}
    (hx : Sum.LiftRel R (fun p q => p.1 = q.1 ∧ R p.2 q.2) x t)
    (hy : Sum.LiftRel R (fun p q => p.1 = q.1 ∧ R p.2 q.2) y u) : alike x y = alike t u := by
  cases hx with
  | inl one =>
    cases hy with
    | inl two =>
      obtain ⟨wx,rfl⟩ := image one
      obtain ⟨wy,rfl⟩ := image two
      exact (same_relabel h hv wx wy).symm
    | inr => rfl
  | @inr p q one =>
    cases hy with
    | inl => rfl
    | @inr p' q' two =>
      obtain ⟨b,x⟩ := p
      obtain ⟨c,t⟩ := q
      obtain ⟨b',y⟩ := p'
      obtain ⟨c',u⟩ := q'
      obtain ⟨rfl,one⟩ := one
      obtain ⟨rfl,two⟩ := two
      obtain ⟨wx,rfl⟩ := image one
      obtain ⟨wy,rfl⟩ := image two
      simp only [alike,same_relabel h hv wx wy]

theorem apartAt_relabel (k : Nat) : ∀ {n m : Nat} {v : Ren n m}, Function.Injective v →
    ∀ {W : Fin n → Bool} {W' : Fin m → Bool}, (∀ i, W' (v i) = W i) → ∀ {x y : Term n},
      Within known x → Within known y →
        apartAt M k W' (relabel f v x) (relabel f v y) = apartAt L k W x y := by
  induction k with
  | zero =>
    intro n m v hv W W' same x y hx hy
    simp only [apartAt,occurs_relabel h false same hx,occurs_relabel h false same hy,
      same_relabel h hv hx hy]
  | succ k ih =>
    intro n m v hv W W' same x y hx hy
    simp only [apartAt,occurs_relabel h false same hx,occurs_relabel h false same hy,
      same_relabel h hv hx hy,reading_relabel h hx,reading_relabel h hy,sure_relabel h same hx,
      sure_relabel h same hy,top_relabel,below_relabel]
    split
    · have joined : ((reading L x).map fun p => (p.1,p.2.map (CollectionLaw.mapConst f))).or
          ((reading L y).map fun p => (p.1,p.2.map (CollectionLaw.mapConst f))) =
            ((reading L x).or (reading L y)).map fun p => (p.1,p.2.map (.mapConst f)) := by
        cases reading L x <;> rfl
      rw [joined]
      cases seen : (reading L x).or (reading L y) with
      | some p =>
        obtain ⟨i,o⟩ := p
        have mem (p : CollectionLaw) (some : o = some p) : p ∈ L := by
          subst some
          rcases Option.or_eq_some_iff.mp seen with h | ⟨_,h⟩ <;> exact (reading_law h).1
        have parts {x : Term n} (hx : Within known x) (b : Bool) :=
          spread_rel (corresponds_relabel h v (i := i) mem) (known := plain L W)
            (known' := plain M W') (fun {x t} here => by
              rw [here.2,plain_relabel h same here.1]) _ (Nat.lt_succ_self (sizeOf x))
            ⟨hx,rfl⟩ b
        simp only [Option.map_some,Option.isNone_map]
        refine Bool.eq_iff_iff.mpr ⟨?_,?_⟩
        · refine wordsApart_rel (flipped (parts hx _)) (flipped (parts hy _)) (fun s s' t t' a b =>
            (alike_relabel h hv (fun h => h) ?_ ?_).symm) fun a a' b b' one two => ?_
          · cases a with
            | inl a => exact .inl a
            | inr a => exact .inr a
          · cases b with
            | inl b => exact .inl b
            | inr b => exact .inr b
          · obtain ⟨wa,rfl⟩ := one
            obtain ⟨wb,rfl⟩ := two
            exact (ih hv same wa wb ▸ ·)
        · refine wordsApart_rel (parts hx _) (parts hy _) (fun s s' t t' a b =>
            alike_relabel h hv (fun h => h) a b) fun a a' b b' one two => ?_
          obtain ⟨wa,rfl⟩ := one
          obtain ⟨wb,rfl⟩ := two
          exact (ih hv same wa wb ▸ ·)
      | none =>
        obtain ⟨ax,bx⟩ := within_below hx
        obtain ⟨ay,by_⟩ := within_below hy
        simp only [Option.map_none]
        rw [any_zip fun p hp q hq => ih hv same (ax p hp) (ay q hq),
          any_zip fun p hp q hq => ih (lifted hv) (up_relabel same) (bx p hp) (by_ q hq)]
    · rfl

/-- The test has the same answer for the images of two terms. -/
theorem apart_relabel {v : Ren n m} (hv : Function.Injective v) {W : Fin n → Bool}
    {W' : Fin m → Bool} (same : ∀ i, W' (v i) = W i) {x y : Term n} (hx : Within known x)
    (hy : Within known y) : apart M W' (relabel f v x) (relabel f v y) = apart L W x y := by
  rw [apart,apart,height_relabel,height_relabel]
  exact apartAt_relabel h _ hv same hx hy

end Images

end Unknown

/-! ### Inequality -/

variable {n m : Nat} {f : DeclName → DeclName} {known single : DeclName → Prop}

/-- An inequality is stable under a change of variables that identifies
no two of them. -/
theorem differ_rename (T : Theory) {v : Ren n m} (hv : Function.Injective v) (x y : Term n) :
    differ T (rename v x) (rename v y) = differ T x y := by
  have h := Relabels.variables (laws T)
  have all := fun t : Term n => within_all (applyLaws (laws T) t)
  simp only [differ_eq,written,filled_rename]
  simp only [← relabel_variables,(applyLaws_relabel h hv (within_all _)).1,
    settled_relabel h hv (within_all _) (placed_none _ _),
    Unknown.apart_relabel h hv (Unknown.rests_relabel h hv (all x) (all y)) (all x) (all y)]

/-- An inequality is stable under a renaming of constants that identifies
no two of them, gives no operator another law and no constant another number
of arguments. -/
theorem differ_mapConst {T U : Theory} (h : Relabels f known single (laws T) (laws U))
    (sizes : ∀ c, known c → needs U.entry (f c) = needs T.entry c)
    (values : hasValues U) {x y : Term n} (hx : Within known x) (hy : Within known y)
    (px : Placed (laws T) single (applyLaws (laws T) x))
    (py : Placed (laws T) single (applyLaws (laws T) y)) (apart : differ T x y) :
    differ U (x.mapConst f) (y.mapConst f) := by
  have hv : Function.Injective (idRen : Ren n n) := fun _ _ same => same
  obtain ⟨ex,wx⟩ := applyLaws_relabel h hv hx
  obtain ⟨ey,wy⟩ := applyLaws_relabel h hv hy
  simp only [differ_eq,written,Bool.and_eq_true] at apart ⊢
  obtain ⟨⟨fx,fy⟩,⟨⟨_,sx⟩,sy⟩,other⟩ := apart
  rw [← relabel_constants,← relabel_constants,
    filled_relabel h.empty h.cell sizes (W := fun _ => true) (fun _ => rfl) hx,
    filled_relabel h.empty h.cell sizes (W := fun _ => true) (fun _ => rfl) hy,ex,ey,
    settled_relabel h hv wx px,settled_relabel h hv wy py,
    Unknown.apart_relabel h hv (Unknown.rests_relabel h hv wx wy) wx wy]
  exact ⟨⟨fx,fy⟩,⟨⟨values,sx⟩,sy⟩,other⟩

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display
