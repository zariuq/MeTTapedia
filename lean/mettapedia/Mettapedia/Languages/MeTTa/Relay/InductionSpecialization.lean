module

public import Mettapedia.Languages.MeTTa.Relay.InductionEquations

/-!
# Substitution for generated constructor equations

Instantiating a method and then substituting gives the same equation
as generating the method in the receiving context. Recursive
positions come from the original declaration, not a rescan of the
instantiated types.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.InductionEquations

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Declaration.IndexedFamily Paths
open InductionArticle InductionPrinciple

variable {m n width : Nat} {d : Article} {qs : List Shape} {body : Term n}

def Equation.change (θ : Sub Nat n m) (eq : Equation n) : Equation m :=
  ⟨subst θ eq.type,subst θ eq.left,subst θ eq.right⟩

theorem change_bind (θ : Sub Nat n m) (a : Term n) (eq : Equation (n+1)) :
    (eq.bind a).change θ = (eq.change (liftSub θ)).bind (subst θ a) :=
  by simp [Equation.change,Equation.bind,subst]

theorem constructor_subst (good : Opened d.name width qs body)
    (θ : Sub Nat n m) (ctor motive op arm : Term n) (prior : List (Term n)) :
    constructor d qs (subst θ body) (subst θ ctor) (subst θ motive)
      (subst θ op) (subst θ arm) (prior.map (subst θ)) =
    (constructor d qs body ctor motive op arm prior).map (Equation.change θ) := by
  induction good generalizing m with
  | target args count =>
    simp [constructor,atChild_apply,subst,List.map_drop,Equation.change]
  | @field n q qs a b fits rest ih =>
    have lifted : Fits d.name width q (rename wk a) := by
      simpa using fits.substitute d.name width (renSub wk)
    have h := bundle_subst d.name d.params .call lifted (.var 0) (rename wk op) (liftSub θ)
    simp only [subst_liftSub_wk,subst,liftSub_zero] at h
    have later := ih (liftSub θ) (next ctor) (rename wk motive) (rename wk op)
      (next arm) (prior.map (rename wk) ++
        (bundle d.name d.params .call q (rename wk a) (.var 0) (rename wk op)).toList)
    simp [next_subst,Function.comp_def] at later
    have move (v : Option (Term (n+1))) :
        (v.map (subst (liftSub θ))).toList = v.toList.map (subst (liftSub θ)) := by
      cases v <;> rfl
    have map_bind {A B C : Type} (x : Option A) (f : A → B) (g : B → Option C) :
        (x.map f).bind g = x.bind (fun a => g (f a)) := by cases x <;> rfl
    simp [constructor,subst,h,move,Function.comp_def,later,change_bind,map_bind]

theorem specialize_subst {args : List (Term n)} {x y : Term n}
    (found : specialize x args = some y) (θ : Sub Nat n m) :
    specialize (subst θ x) (args.map (subst θ)) = some (subst θ y) := by
  induction args generalizing x with
  | nil => cases found; rfl
  | cons a xs ih =>
    cases x <;> try contradiction
    simp only [subst,List.map_cons,specialize,← subst_inst0]
    exact ih found

/-- Substitution can expose a product where the previous head
was a variable. Failure of raw specialization need not persist. -/
theorem hidden_product :
    let a : Term 1 := .const `Nat
    let x : Term 1 := .var 0
    let θ : Sub Nat 1 0 := subst0 (.pi (.const `Nat) (.const `Nat))
    specialize x [a] = none ∧
      specialize (subst θ x) [subst θ a] = some (.const `Nat) :=
  ⟨rfl,rfl⟩

theorem constructor_some (good : Opened d.name width qs body)
    (ctor motive op arm : Term n) (prior : List (Term n)) :
    (constructor d qs body ctor motive op arm prior).isSome := by
  induction good with
  | target args count =>
    rw [constructor,atChild_apply,atChild_apply]
    rfl
  | @field n q qs a b fits rest ih =>
    have lifted : Fits d.name width q (rename wk a) := by
      simpa using fits.substitute d.name width (renSub wk)
    have h := bundle_some d.name d.params .call lifted (.var 0) (rename wk op)
    obtain ⟨eq,found⟩ := Option.isSome_iff_exists.mp <|
      ih (next ctor) (rename wk motive) (rename wk op) (next arm)
        (prior.map (rename wk) ++
          (bundle d.name d.params .call q (rename wk a) (.var 0) (rename wk op)).toList)
    simp [constructor,h,found]

open InductionClient (Request)

variable {q : Request} {l : Nat} {e : Entry}

/-- Once the parameter telescope and method position are known,
generation commutes with every receiving substitution. -/
theorem shared_subst (valid : Valid q.family) (inside : e ∈ q.family.constructors)
    (θ : Sub Nat n m) (x : Term n) (y : Term m) (args : List (Term n))
    (available : q.family.params + 1 + l < args.length) :
    ∃ eq, shared q l e 0 x args = some eq ∧
      shared q l e 0 y (args.map (subst θ)) = some (eq.change θ) := by
  obtain ⟨w,_,_,_,_,entries⟩ := valid
  have raw := Opened.of_decl (entries e inside).2
  let ps := args.take q.family.params
  have count : ps.length = q.family.params := by
    unfold ps
    rw [List.length_take]
    omega
  have lifted : Opened q.family.name w (List.replicate ps.length .data ++ e.printed)
       (liftClosed e.body : Term n) := by
    rw [count]
    simpa only [subst_renSub, liftClosed] using
      raw.substitute (renSub (Fin.elim0 : Ren 0 n))
  obtain ⟨t,found,ready⟩ := lifted.supply ps
  have motive := List.getElem?_eq_getElem (show q.family.params < args.length by omega)
  have method := List.getElem?_eq_getElem available
  obtain ⟨eq,built⟩ := Option.isSome_iff_exists.mp <|
    constructor_some (d := q.family) ready (applyArgs (.const e.label) ps)
        args[q.family.params] (applyArgs (.const q.key) args) args[q.family.params+1+l] []
  refine ⟨eq,?_,?_⟩
  · simp [shared,motive,method,← show ps = args.take q.family.params from rfl,found,built]
  · have other := specialize_subst found θ
    have same := constructor_subst (d := q.family) ready θ (applyArgs (.const e.label) ps)
         args[q.family.params] (applyArgs (.const q.key) args) args[q.family.params+1+l] []
    rw [built] at same
    simp [ps] at other
    simp [ps,subst] at same
    simp [shared,List.getElem?_map,motive,method,other,same]

/-- Only the length of the initial string of products is relevant
when opening the shared arguments. -/
def widthOf : {n : Nat} → Term n → Nat
  | _,.pi _ b => widthOf b + 1
  | _,_ => 0

theorem width_rename {m} (ρ : Ren n m) (t : Term n) :
    widthOf (rename ρ t) = widthOf t := by
  induction t generalizing m <;> simp_all [rename,widthOf]

theorem width_domains (xs : List (Term n)) (t : Term n) :
    widthOf (domains xs t) = widthOf t + xs.length := by
  induction xs with
  | nil => simp [domains]
  | cons a xs ih =>
    change widthOf (.pi a (rename wk (domains xs t))) = _
    rw [widthOf,width_rename,ih,List.length_cons,Nat.add_assoc]

private theorem mapped_length {A B : Type} {f : A → Option B}
    {xs : List A} {ys : List B} (h : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => cases h; rfl
  | cons a xs ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,_,ok,rfl⟩ := h
    simp [ih ok]

theorem enough (d : Article) (level : Nat) (k : Nat) (t : Term n) (args : List (Term n))
    {A : Term n} (yes : principleAux d level k t args = some A) :
    k + 1 + d.constructors.length ≤ widthOf A := by
  induction k generalizing n with
  | zero =>
    simp [principleAux,Option.bind_eq_some_iff] at yes
    obtain ⟨_,_,_,methods,_,_,rfl⟩ := yes
    rw [widthOf,width_domains,mapped_length methods]
    omega
  | succ k ih =>
    cases t <;> try contradiction
    simp [principleAux,Option.bind_eq_some_iff] at yes
    obtain ⟨_,prev,rfl⟩ := yes
    rw [widthOf]
    have := ih _ _ prev
    omega

end Mettapedia.Languages.MeTTa.Relay.InductionEquations
