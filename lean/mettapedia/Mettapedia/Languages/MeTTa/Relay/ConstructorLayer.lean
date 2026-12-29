module

public import Mettapedia.Languages.MeTTa.Relay.InductionSpecialization
public import Mettapedia.Languages.MeTTa.Relay.MaterialFormation
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyGroundTyping

/-!
# Opening a constructor equation at its actual arguments

A layer is the selected method applied to the original fields and
then to one suspended call per recursive field. The indices of each
call are obtained from the enclosing dependent telescope. Arithmetic
in those indices may contract without evaluating a single child.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.ConstructorLayer

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Declaration.IndexedFamily Paths IndexedSource Ground
open ProductRecursion (numeral Reduces)
open InductionArticle (Article)
open InductionEquations (Equation constructor)
open InductionPrinciple (next)

variable {n count : ℕ} {axes : List (Axis 0)} {b : Base.{0} 0}
    {roles : Roles 0} {d : Rows roles axes count} {Γ : Context 0 n}
    {r : Row axes Γ} {e : Values b Γ} {i : Indices b axes}

def call (op : Raw) (is : List ℕ) (word : Raw) :=
  Tm.app (applyArgs op (is.map numeral)) word

def jobs (label : Fin count → DeclName) (op : Raw) :
    {n : ℕ} → {Γ : Context 0 n} → {r : Row axes Γ} → {e : Values b Γ} →
      {i : Indices b axes} → Supply b d r e i → List Raw
  | _,_,_,_,_,.finish _ => []
  | _,_,_,_,_,.number _ rest => jobs label op rest
  | _,_,_,e,_,.child (t := t) p rest =>
    call op (vector b (t.run e)) (p.term label) :: jobs label op rest

abbrev specialize {m : Nat} (σ : Sub Nat n m) (eq : Equation n) := eq.change σ

def openOne {m : Nat} (eq : Equation m) (x : Term m) : Option (Equation m) := do
  let .pi _ T := eq.type | none
  let .lam l := eq.left | none
  let .lam r := eq.right | none
  return ⟨inst0 x T,inst0 x l,inst0 x r⟩

def supply {m : Nat} (eq : Equation m) : List (Term m) → Option (Equation m)
  | [] => some eq
  | x :: xs => do supply (← openOne eq x) xs

theorem supply_bind {m : Nat} (a : Tm Nat n) (eq : Equation (n+1)) (σ : Sub Nat n m)
    (x : Term m) (xs : List (Term m)) :
    supply (specialize σ (eq.bind a)) (x::xs) =
      supply (specialize (consSub x σ) eq) xs := by
  have move (t : Tm Nat (n+1)) :
      inst0 x (subst (liftSub σ) t) = subst (consSub x σ) t :=
    TypedEquality.Normalization.inst0_subst_liftSub x σ t
  cases eq
  simp [specialize,Equation.change,Equation.bind,supply,openOne,subst,move]

theorem more {m : Nat} (xs ys : List (Term m)) (k : Term m) :
    applyArgs k (xs ++ ys) = applyArgs (applyArgs k xs) ys := by
  induction xs generalizing k with
  | nil => rfl
  | cons _ _ ih => rw [List.cons_append,applyArgs_cons,applyArgs_cons,ih]

theorem inside {xs ys : List Raw} {f g : Raw}
    (heads : Reduces f g) (args : List.Forall₂ Reduces xs ys) :
    Reduces (applyArgs f xs) (applyArgs g ys) := by
  induction args generalizing f g with
  | nil => exact heads
  | cons h _ ih =>
    rw [applyArgs_cons,applyArgs_cons]
    exact ih ((ProductRecursion.operator _ heads).trans (ProductRecursion.argument _ h))

theorem wk_next {m : Nat} (σ : Sub Nat n m) (t : Tm Nat n) (x : Term m) :
    subst (consSub x σ) (next t) = .app (subst σ t) x := by
  rw [InductionPrinciple.next,subst,subst_consSub_rename_wk,subst,consSub_zero]

theorem wk_args {m : Nat} (σ : Sub Nat n m) (xs : List (Tm Nat n)) (x : Term m) :
    (xs.map (rename wk)).map (subst (consSub x σ)) = xs.map (subst σ) := by
  simp [List.map_map,Function.comp_def,subst_consSub_rename_wk]

theorem at_target (name : DeclName) (xs : Target Γ axes) (head t : Tm Nat n) :
    atChild name 0 head (xs.raw name) t = some (.app (applyArgs head xs.terms) t) := by
  rw [Target.raw,no_parameters,List.nil_append,atChild_apply,List.drop_zero]

theorem at_child (name : DeclName) (xs : Target Γ axes) (op : Tm Nat n) :
    bundle name 0 .call .child (rename wk (xs.raw name)) (.var 0) (rename wk op) =
      some (.app (rename wk (applyArgs op xs.terms)) (.var 0)) := by
  simp [bundle,Target.raw,no_parameters,rename_applyArgs,rename,atChild_apply]

variable (family : Article) (label : Fin count → DeclName)

def Opens (s : Supply b d r e i) (σ : Sub Nat n 0)
    (ctor motive op arm : Tm Nat n) (prior : List (Tm Nat n)) :=
  ∃ eq q,
    constructor family r.shapes (r.raw family.name) ctor motive op arm prior = some eq ∧
    supply (specialize σ eq) (s.terms label) = some q ∧
    Reduces q.type (call (subst σ motive) (vector b i) (applyArgs (subst σ ctor) (s.terms label))) ∧
    Reduces q.left (call (subst σ op) (vector b i) (applyArgs (subst σ ctor) (s.terms label))) ∧
    Reduces q.right (applyArgs (applyArgs (subst σ arm) (s.terms label))
      (prior.map (subst σ) ++ jobs label (subst σ op) s))

theorem change_one (head : Raw) (pre post : List Raw) {x y : Raw} (h : Reduces x y) :
    Reduces (applyArgs head (pre ++ x::post)) (applyArgs head (pre ++ y::post)) := by
  rw [more,more,applyArgs_cons,applyArgs_cons]
  apply inside (ProductRecursion.argument _ h)
  induction post with
  | nil => exact .nil
  | cons _ _ ih => exact .cons .refl ih

theorem finish {σ : Sub Nat n 0} (ok : Reads e σ) (closed : family.params = 0)
    (t : Target Γ axes) (ctor motive op arm : Tm Nat n) (prior : List (Tm Nat n)) :
    Opens family label (d := d) (.finish (e := e) t) σ ctor motive op arm prior := by
  unfold Opens
  rw [Row.raw,Row.shapes,constructor,closed,at_target,at_target]
  simp only [Option.pure_def,Supply.terms,supply,jobs,List.append_nil,
    applyArgs_nil]
  refine ⟨_,_,rfl,rfl,?_,?_,?_⟩
  · simp only [specialize,Equation.change,subst]
    exact ProductRecursion.operator _ (ok.target t _ _ .refl)
  · simp only [specialize,Equation.change,subst]
    exact ProductRecursion.operator _ (ok.target t _ _ .refl)
  · simp only [specialize,Equation.change,subst_applyArgs]
    exact .refl

theorem number {σ : Sub Nat n 0} (x : ℕ) {rest : Row axes (push Γ .number)}
    (s : Supply b d rest (extendValues (k := .number) e ⟨x⟩) i)
    (ctor motive op arm : Tm Nat n) (prior : List (Tm Nat n))
    (ih : Opens family label s (consSub (numeral x) σ) (next ctor) (rename wk motive)
      (rename wk op) (next arm) (prior.map (rename wk))) :
    Opens family label (.number (e := e) x s) σ ctor motive op arm prior := by
  obtain ⟨eq,q,built,seen,atType,left,right⟩ := ih
  refine ⟨eq.bind (.const `Nat),q,?_,?_,?_,?_,?_⟩
  · simp [Row.raw,Row.shapes,Argument.shape,Argument.raw,Domain.raw,constructor,
      bundle,Shape.needed]
    erw [built]
    rfl
  · erw [Supply.terms,supply_bind]; exact seen
  · erw [Supply.terms,applyArgs_cons]
    rwa [wk_next,subst_consSub_rename_wk] at atType
  · erw [Supply.terms,applyArgs_cons]
    rwa [wk_next,subst_consSub_rename_wk] at left
  · erw [Supply.terms,applyArgs_cons,jobs]
    rwa [wk_next,wk_args,subst_consSub_rename_wk] at right

theorem child {σ : Sub Nat n 0} (ok : Reads e σ) (closed : family.params = 0)
    (t : Target Γ axes) {rest : Row axes (push Γ .other)} (w : Witness b d (t.run e))
    (s : Supply b d rest (extendValues (k := .other) e PUnit.unit) i)
    (ctor motive op arm : Tm Nat n) (prior : List (Tm Nat n))
    (ih : Opens family label s (consSub (w.term label) σ) (next ctor) (rename wk motive)
      (rename wk op) (next arm) (prior.map (rename wk) ++
        [.app (rename wk (applyArgs op t.terms)) (.var 0)])) :
    Opens family label (.child (e := e) (t := t) w s) σ ctor motive op arm prior := by
  obtain ⟨eq,q,built,seen,atType,left,right⟩ := ih
  refine ⟨eq.bind (t.raw family.name),q,?_,?_,?_,?_,?_⟩
  · simp [Row.raw,Row.shapes,Argument.shape,Argument.raw,constructor,closed,
      at_child,Shape.needed,-rename_applyArgs,built]
  · erw [Supply.terms,supply_bind]; exact seen
  · erw [Supply.terms,applyArgs_cons]
    rwa [wk_next,subst_consSub_rename_wk] at atType
  · erw [Supply.terms,applyArgs_cons]
    rwa [wk_next,subst_consSub_rename_wk] at left
  · erw [Supply.terms,applyArgs_cons,jobs]
    rw [wk_next,List.map_append,wk_args,List.map_singleton,subst_consSub_rename_wk,
        List.append_assoc,List.singleton_append,subst,subst_consSub_rename_wk,subst,consSub_zero] at right
    exact right.trans (change_one _ _ _
      (ProductRecursion.operator _ (ok.target t _ _ .refl)))

def Layer (w : Witness b d i) (motive op : Raw) (arms : Fin count → Raw) :=
  ∃ (tag : Fin count) (s : Supply b d (d tag) (available roles b) i),
    w = .cite tag s ∧ Opens family label s ids (.const (label tag)) motive op (arms tag) []

theorem open_layer (closed : family.params = 0)
    (w : Witness b d i) (motive op : Raw) (arms : Fin count → Raw) :
    Layer family label w motive op arms := by
  refine Witness.rec
    (motive_1 := fun _ q => Layer family label q motive op arms)
    (motive_2 := fun _ e _ xs => ∀ σ, Reads e σ → ∀ ctor m f a hs,
      Opens family label xs σ ctor m f a hs)
    ?_ ?_ ?_ ?_ w
  · intro tag _ s ih
    exact ⟨tag,s,rfl,ih ids (fun i => i.elim0) _ _ _ _ _⟩
  · intro _ _ e t σ ok
    exact finish family label ok closed t
  · intro _ _ _ _ _ x rest ih σ ok k m f a hs
    apply number family label x rest
    exact ih _ (ok.push (.number x)) _ _ _ _ _
  · intro _ _ _ _ _ t x rest _ ih σ ok k m f a hs
    apply child family label ok closed t x rest
    exact ih _ (ok.push (.other _)) _ _ _ _ _

open InductionClient (Request)
open InductionArticle (Entry Valid)
open InductionEquations (shared law widthOf)

theorem shared_fields {m : Nat} {q : Request} {l : Nat} {row : Entry}
    (valid : Valid q.family) (inside : row ∈ q.family.constructors)
    (xs : List (Term m)) {T : Tm Nat n} (arity : xs.length ≤ widthOf T)
    (θ : Sub Nat n m) (prior : List (Tm Nat n))
    (available : q.family.params + 1 + l < prior.length + xs.length) :
    ∃ eq, shared q l row xs.length T prior = some eq ∧
      shared q l row 0 (.const q.key) (prior.map (subst θ) ++ xs) =
        supply (specialize θ eq) xs := by
  induction xs generalizing n with
  | nil =>
    simp only [List.append_nil,List.length_nil,Nat.add_zero] at *
    obtain ⟨eq,h,k⟩ :=
      InductionEquations.shared_subst valid inside θ T (.const q.key) prior available
    exact ⟨_,h,k⟩
  | cons x xs ih =>
    cases T <;> simp only [List.length_cons,widthOf] at arity <;> try omega
    rename_i a t
    rw [List.length_cons] at available
    obtain ⟨eq,h,k⟩ := ih (T := t) (by omega) (consSub x θ)
        (prior.map (rename wk) ++ [.var 0]) (by simp; omega)
    refine ⟨eq.bind a,?_,?_⟩
    · simp [shared,h]
    · rw [supply_bind]
      simpa only [List.map_append,wk_args,List.map_singleton,subst,consSub_zero,
        List.append_assoc,List.singleton_append] using k

theorem supply_append {m : Nat} (q : Equation m) (xs ys : List (Term m)) :
    supply q (xs ++ ys) = (supply q xs).bind (fun r => supply r ys) := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append,supply,supply]
    cases openOne q x with
    | none => rfl
    | some r => exact ih r

theorem at_position_in {q : Request} (ok : Valid q.family)
    (tag : Fin q.family.constructors.length) (xs : List (Term n))
    (length : xs.length = q.family.params + 1 + q.family.constructors.length) :
    ∃ eq, law q tag.val = some eq ∧
      shared q tag.val q.family.constructors[tag] 0 (.const q.key) xs =
        supply (eq.change Fin.elim0) xs := by
  obtain ⟨A, generated⟩ := Option.isSome_iff_exists.mp (InductionPrinciple.generate ok q.level)
  have size := InductionEquations.enough _ _ _ _ _ generated
  obtain ⟨eq,h,k⟩ := shared_fields (q := q) (l := tag.val) ok
    (List.getElem_mem tag.isLt) xs (T := A) (by rwa [length]) Fin.elim0 []
      (by have := tag.isLt; simp; omega)
  rw [length] at h
  exact ⟨eq, by simp [law, generated, h], k⟩

theorem at_position {q : Request} (ok : Valid q.family)
    (tag : Fin q.family.constructors.length) (xs : List Raw)
    (length : xs.length = q.family.params + 1 + q.family.constructors.length) :
    ∃ eq, law q tag.val = some eq ∧
      shared q tag.val q.family.constructors[tag] 0 (.const q.key) xs = supply eq xs := by
  obtain ⟨eq,h,k⟩ := at_position_in ok tag xs length
  have same : eq.change (Fin.elim0 : Sub Nat 0 0) = eq := by
    have e : (Fin.elim0 : Sub Nat 0 0) = ids := funext fun i => i.elim0
    rw [e]
    cases eq; simp [Equation.change]
  rw [same] at k
  exact ⟨eq,h,k⟩

open InductionPrinciple (arrange arrange_perm)

def casesAt (cs : List Entry) (arms : List Raw) (h : arms.length = cs.length) :
    Fin cs.length → Raw :=
  fun i => arms[i.val]'(h.symm ▸ i.isLt)

theorem belongs {cs : List Entry} {methods : List (DeclName × Raw)} {arms : List Raw}
    (ordered : arrange (cs.map Entry.label) methods = some arms)
    (len : arms.length = cs.length) (tag : Fin cs.length) :
    (cs[tag].label,casesAt cs arms len tag) ∈ methods := by
  obtain ⟨_,perm⟩ := arrange_perm ordered
  apply perm.mem_iff.mp
  have inside : tag.val < ((cs.map Entry.label).zip arms).length := by simp [len]
  have present := List.getElem_mem inside
  rw [List.getElem_zip,List.getElem_map] at present
  exact present

variable {name : DeclName} {K : Raw} {cs : List Entry}
def tags (cs : List Entry) (i : Fin cs.length) := cs[i].label

theorem row_written (c : MaterialFormation.Compiled ⟨name,0,K,cs⟩) (tag : Fin cs.length) :
    (c.rows tag).raw name = cs[tag].body ∧ (c.rows tag).shapes = cs[tag].printed := by
  have written := (c.source.2.2.2 tag).2
  have empty (b : Block 0 0) (t : Raw) : b.wrap t = t := by cases b; rfl
  rw [empty] at written
  exact written

def operation (q : Request) (motive : Raw) (arms : List Raw) :=
  applyArgs (.const q.key) (motive :: arms)

theorem at_method (c : MaterialFormation.Compiled ⟨name,0,K,cs⟩)
    (level : Nat) (tag : Fin cs.length) (motive : Raw)
    (arms : List Raw) (h : arms.length = cs.length) :
    let q : Request := ⟨⟨name,0,K,cs⟩,level⟩
    ∃ eq, law q tag.val = some eq ∧
      supply eq (motive :: arms) =
        constructor q.family (c.rows tag).shapes ((c.rows tag).raw name)
          (.const (tags cs tag)) motive (operation q motive arms) (casesAt cs arms h tag) [] := by
  intro q
  obtain ⟨eq,real,opening⟩ :=
    at_position (q := q) c.source.1 tag (motive::arms) (by simp [q,h, Nat.add_comm])
  refine ⟨eq,real,?_⟩
  have trivialLift (a : Raw) : liftClosed (n := 0) a = a := by
    have same : (Fin.elim0 : Ren 0 0) = idRen := funext fun i => i.elim0
    rw [liftClosed,same,rename_id]
  have present : tag.val < arms.length := by simp [h]
  obtain ⟨body,shapes⟩ := row_written c tag
  rw [← opening,body,shapes]
  simp [shared,q,trivialLift,InductionPrinciple.specialize,operation,casesAt,tags,Nat.one_add,present]

/-- Specializing a generated law to a ground constructor expression
yields the claimed type, source and residual, up to computation of
arithmetic in the indices. The branch is one of the submitted methods.
No method or recursive result needs to be evaluated for this law. -/
theorem one_layer (c : MaterialFormation.Compiled ⟨name,0,K,cs⟩)
    {j : Indices b c.inputs.axes} (w : Witness b c.rows j) (level : Nat) (motive : Raw)
    {methods : List (DeclName × Raw)} {arms : List Raw}
    (ordered : arrange (cs.map Entry.label) methods = some arms) :
    let q : Request := ⟨⟨name,0,K,cs⟩,level⟩
    let op := operation q motive arms
    ∃ (tag : Fin cs.length) (s : Supply b c.rows (c.rows tag) (available c.inputs.roles b) j),
      ∃ arm eq actual,
      w = .cite tag s ∧ (tags cs tag,arm) ∈ methods ∧ arms[tag.val]? = some arm ∧
      law q tag.val = some eq ∧
      supply eq ((motive :: arms) ++ s.terms (tags cs)) = some actual ∧
      Reduces actual.type (call motive (vector b j) (w.term (tags cs))) ∧
      Reduces actual.left (call op (vector b j) (w.term (tags cs))) ∧
      Reduces actual.right (applyArgs (applyArgs arm (s.terms (tags cs))) (jobs (tags cs) op s)) := by
  intro q op
  have count : arms.length = cs.length := by simpa using (arrange_perm ordered).1.symm
  obtain ⟨tag,s,eqn,k,u,compiled,opened,A,l,r⟩ :=
    open_layer q.family (tags cs) rfl w motive op (casesAt cs arms count)
  obtain ⟨eq,h,seen⟩ := at_method c level tag motive arms count
  change constructor q.family _ _ _ _ _ _ _ = some k at compiled
  rw [compiled] at seen
  have unchanged : specialize ids k = k := by
    cases k; simp [specialize,Equation.change]
  rw [unchanged] at opened
  refine ⟨tag,s,_,eq,u,eqn,belongs ordered count tag,?_,h,?_,?_,?_,?_⟩
  · exact List.getElem?_eq_getElem (by simp [count])
  · rw [supply_append,seen]
    exact opened
  · rw [eqn,Witness.term]; simpa using A
  · rw [eqn,Witness.term]; simpa using l
  · simpa using r

def pass : Raw → List Raw → Option Raw
  | t,[] => some t
  | .lam b,t::ts => pass (inst0 t b) ts
  | _,_ => none

theorem pass_beta {f v : Raw} {xs : List Raw} (h : pass f xs = some v) :
    Reduces (applyArgs f xs) v := by
  induction xs generalizing f with
  | nil => cases h; exact .refl
  | cons x xs ih =>
    cases f <;> try contradiction
    rename_i body
    rw [applyArgs_cons]
    have unchanged : List.Forall₂ Reduces xs xs := by
      clear h ih
      induction xs with
      | nil => exact .nil
      | cons _ _ tail => exact .cons .refl tail
    exact (inside (.single (.betaPi body x)) unchanged).trans (ih h)

def width : {m : ℕ} → Tm Nat m → ℕ
  | _,.lam body => width body + 1
  | _,_ => 0

theorem width_substitute {m} (t : Tm Nat n) (θ : Sub Nat n m) :
    width t ≤ width (subst θ t) := by
  induction t generalizing m <;> simp [subst,width]
  rename_i ih
  exact ih _

theorem enough_binders {f : Raw} {xs : List Raw} (h : xs.length ≤ width f) :
    ∃ v, pass f xs = some v := by
  induction xs generalizing f with
  | nil => exact ⟨_,rfl⟩
  | cons x xs ih =>
    cases f <;> simp only [width,List.length_cons] at h <;> try omega
    rename_i body
    rw [pass]
    exact ih ((Nat.le_of_succ_le_succ h).trans (width_substitute body (subst0 x)))

def arity (xs : List Shape) := xs.length + (xs.filter Shape.needed).length

theorem arguments (s : Supply b d r e i) (op : Raw) :
    (s.terms label ++ jobs label op s).length = arity r.shapes := by
  induction r with
  | endAt => cases s; rfl
  | bind a r ih =>
    cases s with
    | number x rest =>
      have h := ih rest
      erw [Supply.terms,jobs,List.cons_append,List.length_cons,h,Row.shapes]
      simp [Argument.shape,arity,Shape.needed,Nat.add_right_comm]
    | child w rest =>
      have h := ih rest
      rw [List.length_append] at h
      rw [Supply.terms,jobs,List.length_append,List.length_cons,List.length_cons,Row.shapes]
      simp [arity,Argument.shape,List.filter_cons,Shape.needed] at h ⊢
      omega

/-- The selected body can be opened with no recursive evaluation.
Its actual arguments are determined by the submitted word and
the recursive positions in the declared type. -/
theorem contracts (c : MaterialFormation.Compiled ⟨name,0,K,cs⟩)
    {j : Indices b c.inputs.axes} (w : Witness b c.rows j) (level : Nat) (motive : Raw)
    {methods : List (DeclName × Raw)} {arms : List Raw}
    (ordered : arrange (cs.map Entry.label) methods = some arms)
    (wide : ∀ (i : Fin cs.length) arm, (cs[i].label,arm) ∈ methods →
      arity cs[i].printed ≤ width arm) :
    let q : Request := ⟨⟨name,0,K,cs⟩,level⟩
    let op := operation q motive arms
    ∃ (i : Fin cs.length) (s : Supply b c.rows (c.rows i) (available c.inputs.roles b) j),
      ∃ arm eq actual residual,
      w = .cite i s ∧ (cs[i].label,arm) ∈ methods ∧
      law q i.val = some eq ∧
      supply eq ((motive :: arms) ++ s.terms (tags cs)) = some actual ∧
      Reduces actual.type (call motive (vector b j) (w.term (tags cs))) ∧
      Reduces actual.left (call op (vector b j) (w.term (tags cs))) ∧
      pass arm (s.terms (tags cs) ++ jobs (tags cs) op s) = some residual ∧
      Reduces actual.right residual := by
  intro q op
  obtain ⟨i,s,a,eq,actual,head,named,_,law,used,A,l,r⟩ := one_layer c w level motive ordered
  have enough := wide i a named
  rw [← (row_written c i).2,← arguments (tags cs) s op] at enough
  obtain ⟨res,applied⟩ := enough_binders enough
  refine ⟨i,s,a,eq,actual,res,head,named,law,used,A,l,applied,r.trans ?_⟩
  rw [← more]
  exact pass_beta applied

end Mettapedia.Languages.MeTTa.Relay.ConstructorLayer
