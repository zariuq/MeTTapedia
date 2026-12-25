module

public import Mettapedia.GSLT.Compilation.Correctness.SettledTerms
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.ConstantRenaming

/-!
# Settled terms under a change of names

Rename the variables and the constants of a term. If no two of them are
identified, each operator on collections goes to an operator with the
same law, and no other constant goes to one, then a settled term stays
settled and two terms are the same value exactly when their images are.

An operator that gets more laws can make two values equal. Such a
renaming is excluded. A constant may become the unit of an operator that
is not the image of an operator here. This changes nothing if the constant
is never applied, never projected and never the rest of a collection.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.OSLF.MeTTaIL.Syntax (CollType)
open ConstantExpansion (constantNames)
open ConstructorNames (collLit unfoldCollLit unfoldCollLit_eq unfoldCollLit_iff collOf?
  collOf?_eq_some collOf_nil collOf_cons collNilName collConsName)

variable {n m : Nat}

/-! ### Renamed terms -/

def relabel (f : DeclName → DeclName) : {n m : Nat} → Ren n m → Term n → Term m
  | _, _, v, .var i => .var (v i)
  | _, _, _, .const c => .const (f c)
  | _, _, _, .head u => .head u
  | _, _, v, .pi a b => .pi (relabel f v a) (relabel f (liftRen v) b)
  | _, _, v, .sigma a b => .sigma (relabel f v a) (relabel f (liftRen v) b)
  | _, _, v, .id a x y => .id (relabel f v a) (relabel f v x) (relabel f v y)
  | _, _, v, .lam b => .lam (relabel f (liftRen v) b)
  | _, _, v, .app g x => .app (relabel f v g) (relabel f v x)
  | _, _, v, .pair x y => .pair (relabel f v x) (relabel f v y)
  | _, _, v, .fst p => .fst (relabel f v p)
  | _, _, v, .snd p => .snd (relabel f v p)
  | _, _, v, .refl x => .refl (relabel f v x)

theorem relabel_eq (f : DeclName → DeclName) (v : Ren n m) (t : Term n) :
    relabel f v t = rename v (t.mapConst f) := by
  induction t generalizing m <;> simp_all [relabel,Tm.mapConst,rename]

theorem relabel_constants (f : DeclName → DeclName) (t : Term n) :
    relabel f idRen t = t.mapConst f := by rw [relabel_eq,rename_id]

theorem relabel_variables (v : Ren n m) (t : Term n) : relabel (fun c => c) v t = rename v t := by
  rw [relabel_eq,Tm.mapConst_id]

theorem relabel_closed (f : DeclName → DeclName) (v : Ren n m) (t : Term 0) :
    relabel f v (liftClosed t) = liftClosed (t.mapConst f) := by
  rw [relabel_eq,liftClosed,Tm.mapConst_rename]
  exact rename_liftClosed v (t.mapConst f)

/-- All constants of the term are known. -/
def Within (known : DeclName → Prop) : {n : Nat} → Term n → Prop
  | _, .const c => known c
  | _, .var _ | _, .head _ => True
  | _, .pi a b | _, .sigma a b => Within known a ∧ Within known b
  | _, .app a b | _, .pair a b => Within known a ∧ Within known b
  | _, .id a x y => Within known a ∧ Within known x ∧ Within known y
  | _, .lam b | _, .fst b | _, .snd b | _, .refl b => Within known b

theorem within_iff {known : DeclName → Prop} {t : Term n} :
    Within known t ↔ ∀ c ∈ constantNames t, known c := by
  induction t <;> simp_all [Within,constantNames,or_imp,forall_and]

theorem within_all (t : Term n) : Within (fun _ => True) t := within_iff.mpr fun _ _ => trivial

theorem within_closed {known : DeclName → Prop} {t : Term 0} (h : Within known t) :
    Within known (liftClosed t : Term n) := by
  rw [within_iff,ConstantExpansion.constantNames_liftClosed]
  exact within_iff.mp h

/-- The image of a law. -/
def CollectionLaw.mapConst (f : DeclName → DeclName) (o : CollectionLaw) : CollectionLaw :=
  ⟨o.kind,o.element.mapConst f,f o.carrier,o.flatten,o.unit.map f⟩

/-- The argument of this term is a collection. -/
def gathers (L : List CollectionLaw) : Term n → Bool
  | .const c => (lawAt L c).isSome
  | .app (.app (.const c) _) _ => (collOf? collConsName c).isSome
  | _ => false

/-- The term is not one of the constants with this property. -/
def Other (single : DeclName → Prop) (t : Term n) : Prop := ∀ c, single c → t ≠ .const c

/-- No constant with this property is applied or projected, and none is
the rest of a collection. -/
def Placed (L : List CollectionLaw) (single : DeclName → Prop) : {n : Nat} → Term n → Prop
  | _, .var _ | _, .head _ | _, .const _ => True
  | _, .pi a b | _, .sigma a b => Placed L single a ∧ Placed L single b
  | _, .pair a b => Placed L single a ∧ Placed L single b
  | _, .app a b => Placed L single a ∧ Placed L single b ∧ Other single a ∧
      (gathers L a → Other single b)
  | _, .id a x y => Placed L single a ∧ Placed L single x ∧ Placed L single y
  | _, .lam b | _, .refl b => Placed L single b
  | _, .fst b | _, .snd b => Placed L single b ∧ Other single b

theorem other_none (t : Term n) : Other (fun _ => False) t := fun _ none => none.elim

theorem placed_none (L : List CollectionLaw) (t : Term n) : Placed L (fun _ => False) t := by
  induction t <;> simp_all [Placed,other_none]

/-- No two known constants are identified. Literal collections, operators
with a law and units correspond in both directions. Only a constant that
stands alone may be a unit on one side and none on the other. -/
structure Relabels (f : DeclName → DeclName) (known single : DeclName → Prop)
    (L M : List CollectionLaw) : Prop where
  injective : ∀ c d, known c → known d → f c = f d → c = d
  empty : ∀ c, known c → collOf? collNilName (f c) = collOf? collNilName c
  cell : ∀ c, known c → collOf? collConsName (f c) = collOf? collConsName c
  law : ∀ c, known c → lawAt M (f c) = (lawAt L c).map (.mapConst f)
  unit : ∀ c, known c → ¬ single c → unitIn M (f c) = unitIn L c
  parts : ∀ o ∈ L, known o.carrier ∧ Within known o.element ∧ ∀ u ∈ o.unit, known u

theorem Relabels.variables (L : List CollectionLaw) :
    Relabels (fun c => c) (fun _ => True) (fun _ => False) L L where
  injective _ _ _ _ h := h
  empty _ _ := rfl
  cell _ _ := rfl
  law c _ := by
    have same : (CollectionLaw.mapConst fun c => c) = id := by
      funext o
      simp [CollectionLaw.mapConst]
    rw [same,Option.map_id]
    rfl
  unit _ _ _ := rfl
  parts _ _ := ⟨trivial,within_all _,fun _ _ => trivial⟩

private theorem role_fixed {role : CollType → DeclName} {f : DeclName → DeclName}
    (known : ∀ k, collOf? role (role k) = some k) (inj : Function.Injective f)
    (fixed : ∀ k, f (role k) = role k) (c : DeclName) :
    collOf? role (f c) = collOf? role c := by
  cases here : collOf? role c with
  | some k =>
    obtain rfl := collOf?_eq_some here
    rw [fixed,known]
  | none =>
    cases there : collOf? role (f c) with
    | none => rfl
    | some k =>
      have same := inj ((collOf?_eq_some there).trans (fixed k).symm)
      rw [same,known] at here
      cases here

/-- Without laws it is enough that no two constants are identified and that
the constants of literal collections are fixed. -/
theorem Relabels.of_injective {f : DeclName → DeclName} {known single : DeclName → Prop}
    (inj : Function.Injective f) (nil : ∀ k, f (collNilName k) = collNilName k)
    (cons : ∀ k, f (collConsName k) = collConsName k) : Relabels f known single [] [] where
  injective _ _ _ _ same := inj same
  empty c _ := role_fixed collOf_nil inj nil c
  cell c _ := role_fixed collOf_cons inj cons c
  law _ _ := rfl
  unit _ _ _ := rfl
  parts _ mem := nomatch mem

theorem lifted {v : Ren n m} (hv : Function.Injective v) : Function.Injective (liftRen v) := by
  intro i j same
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => rfl
    | succ j => exact absurd same (Fin.succ_ne_zero _).symm
  | succ i =>
    cases j using Fin.cases with
    | zero => exact absurd same (Fin.succ_ne_zero _)
    | succ j => exact congrArg Fin.succ (hv (Fin.succ_injective _ same))

variable {f : DeclName → DeclName} {known single : DeclName → Prop} {L M : List CollectionLaw}

section Images

variable (h : Relabels f known single L M)

include h

theorem relabel_injective {v : Ren n m} (hv : Function.Injective v) {x y : Term n}
    (hx : Within known x) (hy : Within known y) (same : relabel f v x = relabel f v y) : x = y := by
  induction x generalizing m with
  | var i => cases y <;> simp only [relabel,Tm.var.injEq,reduceCtorEq] at same; rw [hv same]
  | const c =>
    cases y <;> simp only [relabel,Tm.const.injEq,reduceCtorEq] at same
    rw [h.injective _ _ hx hy same]
  | head u => cases y <;> simp_all [relabel]
  | pi a b ha hb =>
    cases y <;> simp only [relabel,Tm.pi.injEq,reduceCtorEq] at same
    rw [ha hv hx.1 hy.1 same.1,hb (lifted hv) hx.2 hy.2 same.2]
  | sigma a b ha hb =>
    cases y <;> simp only [relabel,Tm.sigma.injEq,reduceCtorEq] at same
    rw [ha hv hx.1 hy.1 same.1,hb (lifted hv) hx.2 hy.2 same.2]
  | id a s t ha hs ht =>
    cases y <;> simp only [relabel,Tm.id.injEq,reduceCtorEq] at same
    rw [ha hv hx.1 hy.1 same.1,hs hv hx.2.1 hy.2.1 same.2.1,ht hv hx.2.2 hy.2.2 same.2.2]
  | lam b hb =>
    cases y <;> simp only [relabel,Tm.lam.injEq,reduceCtorEq] at same
    rw [hb (lifted hv) hx hy same]
  | app a b ha hb =>
    cases y <;> simp only [relabel,Tm.app.injEq,reduceCtorEq] at same
    rw [ha hv hx.1 hy.1 same.1,hb hv hx.2 hy.2 same.2]
  | pair a b ha hb =>
    cases y <;> simp only [relabel,Tm.pair.injEq,reduceCtorEq] at same
    rw [ha hv hx.1 hy.1 same.1,hb hv hx.2 hy.2 same.2]
  | fst b hb =>
    cases y <;> simp only [relabel,Tm.fst.injEq,reduceCtorEq] at same
    rw [hb hv hx (by exact hy) same]
  | snd b hb =>
    cases y <;> simp only [relabel,Tm.snd.injEq,reduceCtorEq] at same
    rw [hb hv hx (by exact hy) same]
  | refl b hb =>
    cases y <;> simp only [relabel,Tm.refl.injEq,reduceCtorEq] at same
    rw [hb hv hx (by exact hy) same]

theorem relabel_same {v : Ren n m} (hv : Function.Injective v) {x y : Term n}
    (hx : Within known x) (hy : Within known y) :
    decide (relabel f v x = relabel f v y) = decide (x = y) :=
  decide_eq_decide.mpr ⟨relabel_injective h hv hx hy,fun same => by rw [same]⟩

/-! ### Literal collections -/

omit h in
theorem within_literal {k : CollType} {a : Term n} {xs : List (Term n)}
    (ht : Within known (collLit k a xs)) : Within known a ∧ ∀ x ∈ xs, Within known x := by
  induction xs with
  | nil => exact ⟨ht.2,fun _ h => absurd h List.not_mem_nil⟩
  | cons x xs ih => exact ⟨(ih ht.2).1,List.forall_mem_cons.mpr ⟨ht.1.2,(ih ht.2).2⟩⟩

theorem relabel_literal {v : Ren n m} {k : CollType} {a : Term n} {xs : List (Term n)}
    (ht : Within known (collLit k a xs)) :
    relabel f v (collLit k a xs) = collLit k (relabel f v a) (xs.map (relabel f v)) := by
  induction xs with
  | nil =>
    have shape := h.empty _ ht.1
    rw [collOf_nil] at shape
    change Tm.app (.const (f (collNilName k))) (relabel f v a) = _
    rw [collOf?_eq_some shape]
    rfl
  | cons x xs ih =>
    have shape := h.cell _ ht.1.1.1
    rw [collOf_cons] at shape
    change Tm.app (.app (.app (.const (f (collConsName k))) (relabel f v a)) (relabel f v x))
      (relabel f v (collLit k a xs)) = _
    rw [collOf?_eq_some shape,ih ht.2]
    rfl

theorem literal_of_relabel {v : Ren n m} (hv : Function.Injective v) {k : CollType} {b : Term m}
    {ws : List (Term m)} {t : Term n} (ht : Within known t)
    (form : relabel f v t = collLit k b ws) : ∃ a xs, t = collLit k a xs ∧ relabel f v a = b := by
  induction ws generalizing t with
  | nil =>
    change relabel f v t = .app (.const (collNilName k)) b at form
    cases t <;> simp only [relabel,Tm.app.injEq,reduceCtorEq] at form
    rename_i g a
    cases g <;> simp only [relabel,Tm.const.injEq,reduceCtorEq,false_and] at form
    rename_i c
    have shape := h.empty c ht.1
    rw [form.1,collOf_nil] at shape
    obtain rfl := collOf?_eq_some shape.symm
    exact ⟨a,[],rfl,form.2⟩
  | cons w ws ih =>
    change relabel f v t = .app (.app (.app (.const (collConsName k)) b) w) (collLit k b ws) at form
    cases t <;> simp only [relabel,Tm.app.injEq,reduceCtorEq] at form
    rename_i g r
    cases g <;> simp only [relabel,Tm.app.injEq,reduceCtorEq,false_and] at form
    rename_i g x
    cases g <;> simp only [relabel,Tm.app.injEq,reduceCtorEq,false_and] at form
    rename_i g a
    cases g <;> simp only [relabel,Tm.const.injEq,reduceCtorEq,false_and] at form
    rename_i c
    obtain ⟨⟨⟨here,elements⟩,_⟩,tail⟩ := form
    have shape := h.cell c ht.1.1.1
    rw [here,collOf_cons] at shape
    obtain rfl := collOf?_eq_some shape.symm
    obtain ⟨a',xs,rfl,same⟩ := ih ht.2 tail
    obtain rfl := relabel_injective h hv (within_literal ht.2).1 ht.1.1.2 (same.trans elements.symm)
    exact ⟨a',x :: xs,rfl,same⟩

theorem unfold_relabel {v : Ren n m} (hv : Function.Injective v) {t : Term n}
    (ht : Within known t) : unfoldCollLit (relabel f v t) =
      (unfoldCollLit t).map fun w => (w.1,relabel f v w.2.1,w.2.2.map (relabel f v)) := by
  cases seen : unfoldCollLit t with
  | some w =>
    obtain ⟨k,a,xs⟩ := w
    obtain rfl := unfoldCollLit_eq seen
    exact unfoldCollLit_iff.mpr (relabel_literal h ht)
  | none =>
    cases image : unfoldCollLit (relabel f v t) with
    | none => rfl
    | some w =>
      obtain ⟨k,b,ws⟩ := w
      obtain ⟨a,xs,rfl,_⟩ := literal_of_relabel h hv ht (unfoldCollLit_eq image)
      rw [unfoldCollLit_iff.mpr rfl] at seen
      cases seen

end Images

/-! ### The same value -/

theorem height_relabel (v : Ren n m) (t : Term n) : height (relabel f v t) = height t := by
  induction t generalizing m <;> simp_all [relabel,height]

section Members

variable {α β γ δ : Type} (p : α → γ) (q : β → δ) {eq : γ → δ → Bool} {eq' : α → β → Bool}

private theorem all_on {xs : List α} {s t : α → Bool} (each : ∀ x ∈ xs, s x = t x) :
    xs.all s = xs.all t := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨one,rest⟩ := List.forall_mem_cons.mp each
    rw [List.all_cons,List.all_cons,one,ih rest]

private theorem any_on {xs : List α} {s t : α → Bool} (each : ∀ x ∈ xs, s x = t x) :
    xs.any s = xs.any t := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨one,rest⟩ := List.forall_mem_cons.mp each
    rw [List.any_cons,List.any_cons,one,ih rest]

private theorem eraseP_image {s : δ → Bool} {s' : β → Bool} {ys : List β}
    (each : ∀ y ∈ ys, s (q y) = s' y) : (ys.map q).eraseP s = (ys.eraseP s').map q := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨one,rest⟩ := List.forall_mem_cons.mp each
    simp only [List.map_cons,List.eraseP_cons,one]
    split
    · rfl
    · rw [List.map_cons,ih rest]

private theorem matched_image {xs : List α} {ys : List β}
    (each : ∀ x ∈ xs, ∀ y ∈ ys, eq (p x) (q y) = eq' x y) :
    matched eq (xs.map p) (ys.map q) = matched eq' xs ys := by
  induction xs generalizing ys with
  | nil => simp only [List.map_nil,matched,List.isEmpty_map]
  | cons x xs ih =>
    obtain ⟨one,rest⟩ := List.forall_mem_cons.mp each
    have present : (ys.map q).any (eq (p x)) = ys.any (eq' x) := by
      rw [List.any_map]
      exact any_on one
    simp only [List.map_cons,matched,present,eraseP_image q one]
    rw [ih fun x mem y here => rest x mem y (List.mem_of_mem_eraseP here)]

theorem sameMembers_image {xs : List α} {ys : List β}
    (each : ∀ x ∈ xs, ∀ y ∈ ys, eq (p x) (q y) = eq' x y) (k : CollType) :
    sameMembers eq k (xs.map p) (ys.map q) = sameMembers eq' k xs ys := by
  cases k with
  | hashBag => exact matched_image p q each
  | vec =>
    simp only [sameMembers,List.length_map,List.zip_map,List.all_map]
    refine congrArg _ (all_on fun w mem => ?_)
    obtain ⟨left,right⟩ := List.of_mem_zip mem
    exact each _ left _ right
  | hashSet =>
    simp only [sameMembers,List.all_map]
    refine congrArg₂ _ (all_on fun x mx => ?_) (all_on fun y my => ?_)
    · exact List.any_map.trans (any_on fun y my => each x mx y my)
    · exact List.any_map.trans (any_on fun x mx => each x mx y my)

end Members

section Images

variable (h : Relabels f known single L M)

include h

theorem sameAt_relabel {k : Nat} {v : Ren n m} (hv : Function.Injective v) {x y : Term n}
    (hx : Within known x) (hy : Within known y) :
    sameAt k (relabel f v x) (relabel f v y) = sameAt k x y := by
  induction k generalizing n m with
  | zero => rfl
  | succ k ih =>
    unfold sameAt
    rw [unfold_relabel h hv hx,unfold_relabel h hv hy]
    cases left : unfoldCollLit x with
    | some w =>
      cases right : unfoldCollLit y with
      | none => rfl
      | some w' =>
        obtain ⟨i,a,xs⟩ := w
        obtain ⟨j,b,ys⟩ := w'
        obtain rfl := unfoldCollLit_eq left
        obtain rfl := unfoldCollLit_eq right
        obtain ⟨ha,hxs⟩ := within_literal hx
        obtain ⟨hb,hys⟩ := within_literal hy
        simp only [Option.map_some]
        rw [ih hv ha hb,sameMembers_image _ _ fun u mu w mw => ih hv (hxs u mu) (hys w mw)]
    | none =>
      cases right : unfoldCollLit y with
      | some _ => rfl
      | none =>
        cases x <;> cases y <;> simp only [relabel,Option.map_none]
        · exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq,hv.eq_iff])
        · refine Bool.eq_iff_iff.mpr ?_
          simp only [beq_iff_eq]
          exact ⟨h.injective _ _ hx hy,fun same => by rw [same]⟩
        · rw [ih hv hx.1 hy.1,ih (lifted hv) hx.2 hy.2]
        · rw [ih hv hx.1 hy.1,ih (lifted hv) hx.2 hy.2]
        · rw [ih hv hx.1 hy.1,ih hv hx.2.1 hy.2.1,ih hv hx.2.2 hy.2.2]
        · exact ih (lifted hv) hx hy
        · rw [ih hv hx.1 hy.1,ih hv hx.2 hy.2]
        · rw [ih hv hx.1 hy.1,ih hv hx.2 hy.2]
        · exact ih hv hx hy
        · exact ih hv hx hy
        · exact ih hv hx hy

theorem same_relabel {v : Ren n m} (hv : Function.Injective v) {x y : Term n}
    (hx : Within known x) (hy : Within known y) :
    same (relabel f v x) (relabel f v y) = same x y := by
  unfold same
  rw [height_relabel,sameAt_relabel h hv hx hy]

/-! ### Settled terms -/

theorem ordinary_relabel {c : DeclName} (hc : known c) (hs : ¬ single c) :
    ordinary M (f c) = ordinary L c := by
  simp only [ordinary,h.law c hc,h.unit c hc hs,Option.isNone_map]

theorem rigid_relabel {v : Ren n m} {t : Term n} (ht : Within known t) (pt : Placed L single t)
    (other : Other single t) : rigid M (relabel f v t) = rigid L t := by
  induction t generalizing m with
  | const c => exact ordinary_relabel h ht fun here => other c here rfl
  | app _ _ ih _ => exact ih ht.1 pt.1 pt.2.2.1
  | fst _ ih => exact ih ht pt.1 pt.2
  | snd _ ih => exact ih ht pt.1 pt.2
  | _ => rfl

omit h in
theorem openTail_plain {k : CollType} {a t : Term n}
    (one : ∀ c b x r, t ≠ .app (.app (.app (.const c) b) x) r)
    (two : ∀ c b, t ≠ .app (.const c) b) : openTail L k a t = rigid L t := by
  unfold openTail
  split
  · exact absurd rfl (one _ _ _ _)
  · exact absurd rfl (two _ _)
  · rfl

theorem openTail_relabel {v : Ren n m} (hv : Function.Injective v) {k : CollType} {a t : Term n}
    (ha : Within known a) (ht : Within known t) (pt : Placed L single t) (other : Other single t) :
    openTail M k (relabel f v a) (relabel f v t) = openTail L k a t := by
  induction t with
  | app g r skip ih =>
    clear skip
    by_cases one : ∃ c b x, g = .app (.app (.const c) b) x
    · obtain ⟨c,b,x,rfl⟩ := one
      have hard := rigid_relabel h (v := v) ht pt other
      simp only [relabel] at hard ⊢
      simp only [openTail,h.cell c ht.1.1.1]
      cases cell : collOf? collConsName c with
      | none => exact hard
      | some j =>
        have rest := pt.2.2.2 (by simp only [gathers,cell,Option.isSome_some])
        simp only [ih hv ha ht.2 pt.2.1 rest,relabel_same h hv ht.1.1.2 ha]
    · by_cases two : ∃ c, g = .const c
      · obtain ⟨c,rfl⟩ := two
        have hard := rigid_relabel h (v := v) ht pt other
        simp only [relabel] at hard ⊢
        simp only [openTail,h.empty c ht.1,hard]
      · rw [openTail_plain,openTail_plain]
        · exact rigid_relabel h ht pt other
        · exact fun c b x r same => one ⟨c,b,x,(Tm.app.inj same).1⟩
        · exact fun c b same => two ⟨c,(Tm.app.inj same).1⟩
        · intro c b x r same
          simp only [relabel,Tm.app.injEq] at same
          cases g <;> simp only [relabel,Tm.app.injEq,reduceCtorEq,false_and] at same
          rename_i g _
          cases g <;> simp only [relabel,Tm.app.injEq,reduceCtorEq,false_and] at same
          rename_i g _
          cases g <;> simp only [relabel,reduceCtorEq,false_and] at same
          exact one ⟨_,_,_,rfl⟩
        · intro c b same
          simp only [relabel,Tm.app.injEq] at same
          cases g <;> simp only [relabel,reduceCtorEq,false_and] at same
          exact two ⟨_,rfl⟩
  | const | fst | snd => exact rigid_relabel h ht pt other
  | _ => rfl

theorem alone_relabel {v : Ren n m} (hv : Function.Injective v) (k : CollType) {xs : List (Term n)}
    (hxs : ∀ x ∈ xs, Within known x) : alone k (xs.map (relabel f v)) = alone k xs := by
  rcases xs with _ | ⟨x,_ | ⟨y,ys⟩⟩
  · cases k <;> rfl
  · cases k <;> rfl
  · cases k with
    | hashSet =>
      change ((y :: ys).map (relabel f v)).all (same (relabel f v x)) = (y :: ys).all (same x)
      rw [List.all_map]
      exact all_on fun z mem => same_relabel h hv (hxs x List.mem_cons_self)
        (hxs z (List.mem_cons_of_mem _ mem))
    | _ => rfl

theorem relabel_collection {v : Ren n m} {o : CollectionLaw} {xs : List (Term n)}
    (hx : Within known (o.collection xs)) :
    relabel f v (o.collection xs) = (o.mapConst f).collection (xs.map (relabel f v)) := by
  simp only [CollectionLaw.collection,relabel,relabel_literal h hx.2,relabel_closed]
  rfl

theorem members_relabel {v : Ren n m} (hv : Function.Injective v) {o : CollectionLaw} (mem : o ∈ L)
    {x : Term n} (hx : Within known x) :
    (o.mapConst f).members? (relabel f v x) = (o.members? x).map (.map (relabel f v)) := by
  obtain ⟨carrier,element,_⟩ := h.parts o mem
  have whole : Within known (liftClosed o.element : Term n) := within_closed element
  cases found : o.members? x with
  | some xs =>
    obtain rfl := CollectionLaw.members_iff.mp found
    exact CollectionLaw.members_iff.mpr (relabel_collection h hx)
  | none =>
    cases image : (o.mapConst f).members? (relabel f v x) with
    | none => rfl
    | some ys =>
      have form := CollectionLaw.members_iff.mp image
      simp only [CollectionLaw.collection,CollectionLaw.mapConst] at form
      cases x <;> simp only [relabel,Tm.app.injEq,reduceCtorEq] at form
      rename_i g r
      cases g <;> simp only [relabel,Tm.const.injEq,reduceCtorEq,false_and] at form
      rename_i c
      obtain rfl := h.injective _ _ hx.1 carrier form.1
      obtain ⟨a,xs,rfl,same⟩ := literal_of_relabel h hv hx.2 form.2
      rw [← relabel_closed f v] at same
      obtain rfl := relabel_injective h hv (within_literal hx.2).1 whole same
      exact nomatch found.symm.trans (CollectionLaw.members_iff.mpr rfl)

theorem neutral_relabel {v : Ren n m} {o : CollectionLaw} (mem : o ∈ L) {x : Term n}
    (hx : Within known x) :
    ((o.mapConst f).neutral != some (relabel f v x)) = (o.neutral != some x) := by
  refine congrArg not (Bool.eq_iff_iff.mpr ?_)
  simp only [beq_iff_eq,CollectionLaw.neutral,CollectionLaw.mapConst]
  cases named : o.unit with
  | none => simp
  | some u =>
    simp only [Option.map_some,Option.some.injEq]
    constructor
    · intro same
      cases x <;> simp only [relabel,Tm.const.injEq,reduceCtorEq] at same
      rw [h.injective _ _ ((h.parts o mem).2.2 u (by rw [named]; rfl)) hx same]
    · rintro rfl
      rfl

theorem steady_relabel {v : Ren n m} (hv : Function.Injective v) {o : CollectionLaw} (mem : o ∈ L)
    {xs : List (Term n)} (hxs : ∀ x ∈ xs, Within known x) :
    (o.mapConst f).steady (xs.map (relabel f v)) = o.steady xs := by
  have members : ((xs.map (relabel f v)).all fun x =>
        (o.mapConst f).neutral != some x &&
          !(o.flatten && ((o.mapConst f).members? x).isSome)) =
      xs.all fun x => o.neutral != some x && !(o.flatten && (o.members? x).isSome) := by
    rw [List.all_map]
    refine all_on fun x inside => ?_
    rw [Function.comp_apply,neutral_relabel h mem (hxs x inside),
      members_relabel h hv mem (hxs x inside),Option.isSome_map]
  unfold CollectionLaw.steady
  rw [List.isEmpty_map]
  change (_ && !(xs.isEmpty && (o.unit.map f).isSome) &&
    !(o.flatten && alone o.kind (xs.map (relabel f v)))) = _
  rw [alone_relabel h hv o.kind hxs,Option.isSome_map]
  exact congrArg (fun b => b && !(xs.isEmpty && o.unit.isSome) && !(o.flatten && alone o.kind xs))
    members

omit h in
theorem inert_plain {g x : Term n} (one : ∀ c, g ≠ .const c)
    (two : ∀ c a y, g ≠ .app (.app (.const c) a) y) : inert L g x = rigid L g := by
  unfold inert
  split
  · exact absurd rfl (one _)
  · exact absurd rfl (two _ _ _)
  · rfl

theorem inert_relabel {v : Ren n m} (hv : Function.Injective v) {g x : Term n}
    (hg : Within known g) (hx : Within known x) (placed : Placed L single (.app g x)) :
    inert M (relabel f v g) (relabel f v x) = inert L g x := by
  obtain ⟨pg,px,other,argument⟩ := placed
  by_cases one : ∃ c, g = .const c
  · obtain ⟨c,rfl⟩ := one
    simp only [relabel,inert,h.law c hg,h.unit c hg fun here => other c here rfl]
    cases found : lawAt L c with
    | none => rfl
    | some o =>
      have rest := argument (by simp only [gathers,found,Option.isSome_some])
      have mem := List.mem_of_find?_eq_some found
      have whole : Within known (liftClosed o.element : Term n) :=
        within_closed (h.parts o mem).2.1
      have element : (liftClosed (o.mapConst f).element : Term m) =
          relabel f v (liftClosed o.element) := (relabel_closed f v o.element).symm
      simp only [Option.map_some]
      rw [unfold_relabel h hv hx,element]
      cases seen : unfoldCollLit x with
      | none => exact openTail_relabel h hv whole hx px rest
      | some w =>
        obtain ⟨j,b,xs⟩ := w
        obtain rfl := unfoldCollLit_eq seen
        obtain ⟨hb,hxs⟩ := within_literal hx
        simp only [Option.map_some,steady_relabel h hv mem hxs,relabel_same h hv hb whole]
        rfl
  · by_cases two : ∃ c a y, g = .app (.app (.const c) a) y
    · obtain ⟨c,a,y,rfl⟩ := two
      have hard := rigid_relabel h (v := v) hg pg other
      simp only [relabel] at hard ⊢
      simp only [inert,h.cell c hg.1.1]
      cases cell : collOf? collConsName c with
      | none => exact hard
      | some k =>
        have rest := argument (by simp only [gathers,cell,Option.isSome_some])
        simp only [restOf]
        rw [unfold_relabel h hv hx]
        cases seen : unfoldCollLit x with
        | none => exact openTail_relabel h hv hg.1.2 hx px rest
        | some w =>
          obtain ⟨j,b,xs⟩ := w
          obtain rfl := unfoldCollLit_eq seen
          simp only [Option.map_some,relabel_same h hv (within_literal hx).1 hg.1.2]
    · rw [inert_plain,inert_plain]
      · exact rigid_relabel h hg pg other
      · exact fun c same => one ⟨c,same⟩
      · exact fun c a y same => two ⟨c,a,y,same⟩
      · intro c same
        cases g <;> simp only [relabel,reduceCtorEq] at same
        exact one ⟨_,rfl⟩
      · intro c a y same
        cases g <;> simp only [relabel,Tm.app.injEq,reduceCtorEq] at same
        rename_i g _
        cases g <;> simp only [relabel,Tm.app.injEq,reduceCtorEq,false_and] at same
        rename_i g _
        cases g <;> simp only [relabel,reduceCtorEq,false_and] at same
        exact two ⟨_,_,_,rfl⟩

theorem settled_relabel {v : Ren n m} (hv : Function.Injective v) {t : Term n}
    (ht : Within known t) (pt : Placed L single t) : settled M (relabel f v t) = settled L t := by
  induction t generalizing m with
  | var | const | head => rfl
  | pi a b ha hb | sigma a b ha hb =>
    simp only [relabel,settled,ha hv ht.1 pt.1,hb (lifted hv) ht.2 pt.2]
  | id a x y ha hx hy =>
    simp only [relabel,settled,ha hv ht.1 pt.1,hx hv ht.2.1 pt.2.1,hy hv ht.2.2 pt.2.2]
  | lam b hb => simp only [relabel,settled,hb (lifted hv) ht pt]
  | app g x hg hx =>
    simp only [relabel,settled,hg hv ht.1 pt.1,hx hv ht.2 pt.2.1,inert_relabel h hv ht.1 ht.2 pt]
  | pair x y hx hy => simp only [relabel,settled,hx hv ht.1 pt.1,hy hv ht.2 pt.2]
  | fst p hp | snd p hp =>
    have hard := rigid_relabel h (v := v) (t := p) ht pt.1 pt.2
    simp only [relabel,settled,hp hv ht pt.1,hard]
  | refl x hx => simp only [relabel,settled,hx hv ht pt]

/-! ### Applying the laws -/

omit h in
theorem within_expose {o : CollectionLaw} {x : Term n} (hx : Within known x) :
    ∀ y ∈ o.expose x, Within known y := by
  intro y mem
  unfold CollectionLaw.expose at mem
  split at mem
  · cases found : o.members? x with
    | none =>
      rw [found] at mem
      obtain rfl := List.mem_singleton.mp mem
      exact hx
    | some xs =>
      rw [found] at mem
      obtain rfl := CollectionLaw.members_iff.mp found
      exact (within_literal hx.2).2 y mem
  · obtain rfl := List.mem_singleton.mp mem
    exact hx

omit h in
theorem within_core {o : CollectionLaw} {xs : List (Term n)} (hxs : ∀ x ∈ xs, Within known x) :
    ∀ y ∈ o.core xs, Within known y := by
  intro y mem
  obtain ⟨x,inside,here⟩ := List.mem_flatMap.mp (List.mem_filter.mp mem).1
  exact within_expose (hxs x inside) y here

theorem core_relabel {v : Ren n m} (hv : Function.Injective v) {o : CollectionLaw} (mem : o ∈ L)
    {xs : List (Term n)} (hxs : ∀ x ∈ xs, Within known x) :
    (o.mapConst f).core (xs.map (relabel f v)) = (o.core xs).map (relabel f v) := by
  have open_ (x : Term n) (hx : Within known x) :
      (o.mapConst f).expose (relabel f v x) = (o.expose x).map (relabel f v) := by
    simp only [CollectionLaw.expose,members_relabel h hv mem hx]
    change (if o.flatten then _ else _) = _
    split
    · cases o.members? x <;> rfl
    · rfl
  unfold CollectionLaw.core
  rw [List.flatMap_map]
  have members : (xs.flatMap fun x => (o.mapConst f).expose (relabel f v x)) =
      (xs.flatMap o.expose).map (relabel f v) := by
    rw [List.map_flatMap]
    exact List.flatMap_congr fun x inside => open_ x (hxs x inside)
  rw [members,List.filter_map]
  refine congrArg _ (List.filter_congr fun y inside => ?_)
  obtain ⟨x,here,there⟩ := List.mem_flatMap.mp inside
  exact neutral_relabel h mem (within_expose (hxs x here) y there)

omit h in
/-- Other members of a collection of known terms. -/
theorem within_other {o : CollectionLaw} {xs ys : List (Term n)}
    (hx : Within known (o.collection xs)) (hys : ∀ y ∈ ys, Within known y)
    (some : ys ≠ [] → xs ≠ []) : Within known (o.collection ys) := by
  refine ⟨hx.1,?_⟩
  have literal := hx.2
  have last {zs : List (Term n)} (hz : Within known (collLit o.kind (liftClosed o.element) zs)) :
      Within known (collLit o.kind (liftClosed o.element : Term n) []) := by
    induction zs with
    | nil => exact hz
    | cons z zs ih => exact ih hz.2
  have name : ys ≠ [] → known (collConsName o.kind) := fun more => by
    cases xs with
    | nil => exact absurd rfl (some more)
    | cons x xs => exact literal.1.1.1
  clear some
  induction ys with
  | nil => exact last literal
  | cons y ys ih =>
    obtain ⟨one,rest⟩ := List.forall_mem_cons.mp hys
    exact ⟨⟨⟨name (List.cons_ne_nil _ _),(within_literal literal).1⟩,one⟩,
      ih rest fun _ => name (List.cons_ne_nil _ _)⟩

theorem reduct_relabel {v : Ren n m} (hv : Function.Injective v) {o : CollectionLaw} (mem : o ∈ L)
    {xs : List (Term n)} (hx : Within known (o.collection xs)) :
    (o.mapConst f).reduct (xs.map (relabel f v)) = relabel f v (o.reduct xs) ∧
      Within known (o.reduct xs) := by
  have hxs := (within_literal hx.2).2
  have inner := within_core (o := o) hxs
  have more : o.core xs ≠ [] → xs ≠ [] := by
    rintro some rfl
    exact some rfl
  unfold CollectionLaw.reduct
  rw [core_relabel h hv mem hxs]
  cases form : o.core xs with
  | nil =>
    have empty : Within known (o.collection []) := within_other hx (fun _ h => nomatch h)
      fun h => absurd rfl h
    simp only [List.map_nil,CollectionLaw.neutral,CollectionLaw.mapConst]
    cases named : o.unit with
    | none => exact ⟨(relabel_collection h empty).symm,empty⟩
    | some u => exact ⟨rfl,(h.parts o mem).2.2 u (by rw [named]; rfl)⟩
  | cons y ys =>
    rw [form] at inner more
    have whole : Within known (o.collection (y :: ys)) := within_other hx inner more
    have one : alone o.kind (relabel f v y :: ys.map (relabel f v)) = alone o.kind (y :: ys) :=
      alone_relabel h hv o.kind (xs := y :: ys) inner
    simp only [List.map_cons]
    change (if o.flatten && alone o.kind (relabel f v y :: ys.map (relabel f v))
      then _ else _) = _ ∧ _
    rw [one]
    split
    · exact ⟨rfl,inner y List.mem_cons_self⟩
    · exact ⟨(relabel_collection h whole).symm,whole⟩

theorem useLaw_relabel {v : Ren n m} (hv : Function.Injective v) {g x : Term n}
    (hg : Within known g) (hx : Within known x) :
    useLaw M (relabel f v g) (relabel f v x) = relabel f v (useLaw L g x) ∧
      Within known (useLaw L g x) := by
  rcases useLaw_cases (L := L) g x with ⟨same,none⟩ | ⟨o,xs,found,rfl,rfl,same⟩
  · refine ⟨?_,same ▸ ⟨hg,hx⟩⟩
    rw [same]
    rcases useLaw_cases (L := M) (relabel f v g) (relabel f v x) with
      ⟨same,_⟩ | ⟨p,ys,found,left,right,_⟩
    · exact same
    · cases g <;> simp only [relabel,Tm.const.injEq,reduceCtorEq] at left
      rename_i c _
      rw [← left,h.law c hg] at found
      obtain ⟨o,here,rfl⟩ := Option.map_eq_some_iff.mp found
      obtain ⟨mem,rfl⟩ := lawAt_some here
      obtain ⟨a,xs,rfl,elements⟩ := literal_of_relabel h hv hx right
      have whole : Within known (liftClosed o.element : Term n) := within_closed (h.parts o mem).2.1
      rw [CollectionLaw.mapConst,← relabel_closed f v] at elements
      obtain rfl := relabel_injective h hv (within_literal hx).1 whole elements
      exact absurd rfl (none o xs here rfl)
  · have mem := (lawAt_some found).1
    have whole : Within known (o.collection xs) := ⟨hg,hx⟩
    obtain ⟨image,inside⟩ := reduct_relabel h hv mem whole
    rw [same,relabel_literal h hx,relabel_closed]
    refine ⟨?_,inside⟩
    have there : lawAt M (o.mapConst f).carrier = some (o.mapConst f) := by
      have law := h.law o.carrier hg
      rwa [found] at law
    exact (useLaw_collection there _).trans image

theorem applyLaws_relabel {v : Ren n m} (hv : Function.Injective v) {t : Term n}
    (ht : Within known t) : applyLaws M (relabel f v t) = relabel f v (applyLaws L t) ∧
      Within known (applyLaws L t) := by
  induction t generalizing m with
  | var | const | head => exact ⟨rfl,ht⟩
  | pi a b ha hb | sigma a b ha hb =>
    have one := ha hv ht.1
    have two := hb (lifted hv) ht.2
    exact ⟨by simp only [relabel,applyLaws,one.1,two.1],one.2,two.2⟩
  | id a x y ha hx hy =>
    have one := ha hv ht.1
    have two := hx hv ht.2.1
    have three := hy hv ht.2.2
    exact ⟨by simp only [relabel,applyLaws,one.1,two.1,three.1],one.2,two.2,three.2⟩
  | lam b hb =>
    have one := hb (lifted hv) ht
    exact ⟨by simp only [relabel,applyLaws,one.1],one.2⟩
  | pair x y hx hy =>
    have one := hx hv ht.1
    have two := hy hv ht.2
    exact ⟨by simp only [relabel,applyLaws,one.1,two.1],one.2,two.2⟩
  | fst p hp | snd p hp | refl p hp =>
    have one := hp hv ht
    exact ⟨by simp only [relabel,applyLaws,one.1],one.2⟩
  | app g x hg hx =>
    have one := hg hv ht.1
    have two := hx hv ht.2
    simp only [relabel,applyLaws,one.1,two.1]
    exact useLaw_relabel h hv one.2 two.2

end Images

/-! ### Constants with all their arguments, collections with all their members -/

theorem supplied_some {o : Option Nat} {k : Nat} : supplied o = some k ↔ o = some (k+1) := by
  rcases o with _ | _ | j <;> simp [supplied]

/-- There are at least as many arguments, and a collection where there was one. -/
def Covers : List Bool → List Bool → Prop
  | [], _ => True
  | _ :: _, [] => False
  | b :: j, c :: k => (b → c) ∧ Covers j k

theorem Covers.refl : ∀ k, Covers k k
  | [] => trivial
  | _ :: k => ⟨id,Covers.refl k⟩

theorem Covers.length : ∀ {j k : List Bool}, Covers j k → j.length ≤ k.length
  | [], _, _ => Nat.zero_le _
  | _ :: _, _ :: _, h => Nat.succ_le_succ (Covers.length h.2)

theorem Covers.third : ∀ {j k : List Bool}, Covers j k → third j → third k
  | [], _, _, h | [_], _, _, h | [_,_], _, _, h => nomatch h
  | _ :: _ :: _ :: _, _ :: _ :: _ :: _, ⟨_,_,le,_⟩, h => le h

theorem filled_more {need : DeclName → Nat} {W : Fin n → Bool} {t : Term n} {j k : List Bool} (le : Covers j k)
    (h : filled need W j t) : filled need W k t := by
  induction t generalizing j k with
  | const c =>
    obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true ((of_decide_eq_true one).trans le.length),
      Bool.or_eq_true_iff.mpr ((Bool.or_eq_true_iff.mp two).imp_right le.third)⟩
  | app g x hg _ =>
    obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp h
    have more : Covers (decide (missing W x = some 0) :: j) (decide (missing W x = some 0) :: k) :=
      ⟨id,le⟩
    exact Bool.and_eq_true_iff.mpr ⟨hg more one,two⟩
  | _ => exact h

/-- The last argument may become a collection. -/
theorem filled_argument {l : Nat} {need : DeclName → Nat} {V : Fin l → Bool} {W : Fin n → Bool}
    {W' : Fin m → Bool} {g : Term l} {x : Term n} {y : Term m} {k : List Bool}
    (le : missing W x = some 0 → missing W' y = some 0)
    (h : filled need V (decide (missing W x = some 0) :: k) g) :
    filled need V (decide (missing W' y = some 0) :: k) g := by
  have more : Covers (decide (missing W x = some 0) :: k) (decide (missing W' y = some 0) :: k) :=
    ⟨fun here => decide_eq_true (le (of_decide_eq_true here)),.refl k⟩
  exact filled_more more h

theorem up_relabel {v : Ren n m} {W : Fin n → Bool} {W' : Fin m → Bool} (same : ∀ i, W' (v i) = W i)
    (i : Fin (n+1)) : up W' (liftRen v i) = up W i := by
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact same i

section Relabelled

variable (empty : ∀ c, known c → collOf? collNilName (f c) = collOf? collNilName c)
  (cell : ∀ c, known c → collOf? collConsName (f c) = collOf? collConsName c)
include empty cell

theorem missing_relabel {v : Ren n m} {W : Fin n → Bool} {W' : Fin m → Bool}
    (same : ∀ i, W' (v i) = W i) {t : Term n} (ht : Within known t) :
    missing W' (relabel f v t) = missing W t := by
  induction t generalizing m with
  | var i => simp only [relabel,missing,same]
  | const c => simp only [relabel,missing,empty c ht,cell c ht]
  | app g x hg _ => simp only [relabel,missing,hg same ht.1]
  | _ => rfl

theorem filled_relabel {need need' : DeclName → Nat} (sizes : ∀ c, known c → need' (f c) = need c)
    {v : Ren n m} {W : Fin n → Bool} {W' : Fin m → Bool} (same : ∀ i, W' (v i) = W i) {t : Term n}
    (ht : Within known t) (k : List Bool) :
    filled need' W' k (relabel f v t) = filled need W k t := by
  induction t generalizing m k with
  | var | head => rfl
  | const c => simp only [relabel,filled,sizes c ht,cell c ht]
  | pi a b ha hb | sigma a b ha hb =>
    simp only [relabel,filled,ha same ht.1,hb (up_relabel same) ht.2]
  | pair a b ha hb => simp only [relabel,filled,ha same ht.1,hb same ht.2]
  | app g x hg hx =>
    simp only [relabel,filled,hg same ht.1,hx same ht.2,missing_relabel empty cell same ht.2]
  | id a x y ha hx hy => simp only [relabel,filled,ha same ht.1,hx same ht.2.1,hy same ht.2.2]
  | lam b ih => exact ih (up_relabel same) ht []
  | fst b ih | snd b ih | refl b ih => exact ih same ht []

end Relabelled

theorem missing_rename (v : Ren n m) (W : Fin m → Bool) (t : Term n) :
    missing W (rename v t) = missing (fun i => W (v i)) t := by
  rw [← relabel_variables]
  exact missing_relabel (known := fun _ => True) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    (within_all t)

theorem filled_rename (need : DeclName → Nat) (v : Ren n m) (W : Fin m → Bool) (t : Term n)
    (k : List Bool) : filled need W k (rename v t) = filled need (fun i => W (v i)) k t := by
  rw [← relabel_variables]
  exact filled_relabel (known := fun _ => True) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ => rfl) (within_all t) k

/-- A constant that is not declared needs no arguments. -/
theorem needs_unknown {e : Entry} {c : DeclName} (h : c ∉ (program e).profiles.map Prod.fst) :
    needs e c = 0 := by
  have none : e.registration.profiles.lookup c = none := by
    cases found : e.registration.profiles.lookup c with
    | none => rfl
    | some p =>
      obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp found
      refine absurd (List.mem_map.mpr ⟨(c,p),?_,rfl⟩) h
      change (c,p) ∈ e.registration.profiles
      rw [eq]
      simp
  have undeclared : (rules e).constantType c = Option.none := by
    change (DependentFormation.extend Tower.rules e.registration.profiles).constantType c = _
    unfold DependentFormation.extend
    dsimp only
    rw [none]
    rfl
  rw [needs,undeclared]
  rfl

/-- An exchange of names keeps the number of arguments of each constant if it
does so for the declared constants of both sides. -/
theorem needs_exchanged {e e' : Entry} (back : ∀ c, f (f c) = c)
    (here : ((program e).profiles.map Prod.fst).all fun c => needs e' (f c) == needs e c)
    (there : ((program e').profiles.map Prod.fst).all fun c => needs e (f c) == needs e' c)
    (c : DeclName) : needs e' (f c) = needs e c := by
  by_cases known : c ∈ (program e).profiles.map Prod.fst
  · exact beq_iff_eq.mp (List.all_eq_true.mp here c known)
  · by_cases other : f c ∈ (program e').profiles.map Prod.fst
    · have same := beq_iff_eq.mp (List.all_eq_true.mp there (f c) other)
      rw [back] at same
      exact same.symm
    · rw [needs_unknown known,needs_unknown other]

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display
