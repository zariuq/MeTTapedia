module

public import Mettapedia.Languages.MeTTa.Relay.ConstructorDispatch
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.LiteralConstants

/-!
# Moving a prepared family between vocabularies

The caller chooses an order of method slots, not the storage order of
either signature. Identify only the declared names. Delayed variables,
method operands and computed indices retain their original scope.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.FamilyAlignment

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Declaration.IndexedFamily Paths
open InductionArticle (Term Valid arity)
open InductionClient (Request)
open InductionEquations (law)
open ConstructorFiring EquationTemplate

variable {m n : Nat} {f g : DeclName → DeclName}

theorem undo (inv : Function.LeftInverse g f) (t : Term n) :
    (t.mapConst f).mapConst g = t := by
  rw [Tm.mapConst_mapConst,show (fun c => g (f c)) = (fun c => c) from funext inv,Tm.mapConst_id]

theorem faithful (inj : Function.Injective f) :
    Function.Injective (Tm.mapConst f : Term n → Term n) := by
  have : Nonempty DeclName := ⟨`base⟩
  obtain ⟨back,inv⟩ := Function.Injective.hasLeftInverse inj
  exact Function.LeftInverse.injective (g := Tm.mapConst back) (undo inv)

theorem feed_map (f : DeclName → DeclName) (xs : List (Term n)) (t : Term n) :
    feed (t.mapConst f) (xs.map (Tm.mapConst f)) = (feed t xs).map (Tm.mapConst f) := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    cases t <;> try rfl
    simp only [Tm.mapConst,List.map_cons,feed,← Tm.mapConst_inst0]
    apply ih

theorem spine_map (inj : Function.Injective f) (key : DeclName) (t : Term n) (xs : List (Term n)) :
    spine (f key) (t.mapConst f) (xs.map (Tm.mapConst f)) =
      (spine key t xs).map (List.map (Tm.mapConst f)) := by
  induction t <;> try rfl
  case const c =>
    simp [spine,Tm.mapConst,inj.eq_iff]
  case app g a ih _ => exact ih (a :: xs)

variable {j k : Term n → Term n → Bool}

def Compatible (f : DeclName → DeclName) (j k : Term n → Term n → Bool) :=
  ∀ x y, k (x.mapConst f) (y.mapConst f) = j x y

theorem compare_map (inj : Function.Injective f) (ok : Compatible f j k)
    (w : Nat) (x y : Term n) :
    compareAt k w (x.mapConst f) (y.mapConst f) = compareAt j w x y := by
  induction w generalizing x y with
  | zero => simp [compareAt,(faithful inj).eq_iff]
  | succ w ih =>
    cases x <;> try rfl
    cases y <;> try rfl
    simp only [Tm.mapConst,compareAt,ih,ok _ _]

def move (f : DeclName → DeclName) (a : Await m) : Await m :=
  ⟨a.indices,a.tail.mapConst f⟩

def moveTable (f : DeclName → DeclName) (d : Table m) : Table m :=
  d.map fun (name,a) => (f name,move f a)

theorem row (inj : Function.Injective f) (ok : Compatible f j k)
    (key : DeclName) (a : Await n) (x v : Term n) :
    applyRow k (f key) (move f a) (x.mapConst f) (v.mapConst f) =
      (applyRow j key a x v).map (Tm.mapConst f) := by
  have read := spine_map inj key v []
  cases seen : spine key v [] with
  | none => simp [applyRow,seen,show spine (f key) (v.mapConst f) [] = none by rw [seen] at read; exact read]
  | some xs =>
    have got : spine (f key) (v.mapConst f) [] = some (xs.map (Tm.mapConst f)) := by
      rw [seen] at read; exact read
    simp only [applyRow,move,got,seen,Option.bind_eq_bind,Option.bind_some,feed_map]
    cases h : feed a.tail xs with
    | none => rfl
    | some result =>
      cases result <;> try rfl
      rename_i left right
      cases left <;> try rfl
      simp only [Tm.mapConst, Option.map_some,Option.bind_some,(faithful inj).eq_iff,
        compare_map inj ok]
      split <;> rfl

theorem dispatch_map (inj : Function.Injective f) (ok : Compatible f j k)
    (σ : Sub Nat m n) (x v : Term m) (d : Table m) :
    dispatch k (fun i => (σ i).mapConst f) (x.mapConst f) (v.mapConst f) (moveTable f d) =
      (dispatch j σ x v d).map (Tm.mapConst f) := by
  induction d with
  | nil => rfl
  | cons a rest ih =>
    obtain ⟨key,wait⟩ := a
    have mapped := row inj ok key (wait.change σ) (subst σ x) (subst σ v)
    rw [Tm.mapConst_subst,Tm.mapConst_subst] at mapped
    have change : move f (wait.change σ) =
        (move f wait).change (fun i => (σ i).mapConst f) := by
      simp only [move,Await.change,Tm.mapConst_subst]
    rw [change] at mapped
    simp only [dispatch,moveTable,List.map_cons,List.findSome?,mapped] at ih ⊢
    cases applyRow j key (wait.change σ) (subst σ x) (subst σ v) with
    | none => exact ih
    | some _ => rfl

def Preserves (f : DeclName → DeclName) (j k : Term n → Term n → Bool) :=
  ∀ {m} (σ : Sub Nat m n) (x v : Term m) (d : Table m),
    dispatch k (fun i => (σ i).mapConst f) (x.mapConst f) (v.mapConst f) (moveTable f d) =
      (dispatch j σ x v d).map (Tm.mapConst f)

private def probe (name : DeclName) (w : Nat) (head : Term n) : Table n :=
  [(name,⟨w,.pair (.app head (.const name)) (.const name)⟩)]

/-- Two single-row observations suffice to force the conditions.
The quantification here is over all prepared tables, not only those
generated by one particular signature. -/
theorem preserves_iff : Preserves f j k ↔ Function.Injective f ∧ Compatible f j k := by
  constructor
  · intro agree
    constructor
    · intro a b eq
      by_contra different
      have test := agree (ids (n := n)) (.const a) (.const b) (probe a 0 (.const a))
      simp [dispatch,moveTable,probe,move,Await.change,applyRow,Tm.mapConst,
        spine,subst,feed,compareAt,different,eq] at test
    · intro x y
      let g : Term n := .const `method
      have test := agree ids (.app g x) (.const `tag) (probe `tag 1 (.app g y))
      have mappedIds : (fun i => (ids (Head := Nat) (n := n) i).mapConst f) = ids := rfl
      rw [mappedIds] at test
      simp only [dispatch,moveTable,probe,List.map_cons,List.map_nil,List.findSome?,
        move,Await.change,subst_ids,applyRow,Tm.mapConst,spine,↓reduceIte,
        Option.bind_eq_bind,Option.bind_some,feed,compareAt,decide_true,
        Bool.true_and,true_and] at test
      cases l : k (x.mapConst f) (y.mapConst f) <;> cases r : j x y <;>
        simp_all only [Bool.false_eq_true,↓reduceIte,
          Option.map_some,Option.map_none,reduceCtorEq]
  · rintro ⟨inj,ok⟩ _ σ x v d
    exact dispatch_map inj ok σ x v d

open InductionEquations (Equation)

def renameEquation (f : DeclName → DeclName) (e : Equation n) : Equation n :=
  ⟨e.type.mapConst f,e.left.mapConst f,e.right.mapConst f⟩

theorem skipped (f : DeclName → DeclName) (w : Nat) (t : Term n) :
    (ignoreSlots w t).mapConst f = ignoreSlots w (t.mapConst f) := by
  induction w <;> simp [ignoreSlots,Tm.mapConst, *]

theorem paired {e : Equation n} {h : Nat} (f : DeclName → DeclName) (bound : Binds h e) :
    pair h (renameEquation f e) = (pair h e).map (Tm.mapConst f) := by
  induction bound with
  | endAt => rfl
  | @next n k e a tail ih =>
    change (pair k (renameEquation f e)).map Tm.lam = ((pair k e).map Tm.lam).map (Tm.mapConst f)
    rw [ih]
    cases pair k e <;> rfl

theorem packed {e : Equation n} {h d : Nat} (f : DeclName → DeclName) (w : Nat)
    (bound : Binds (d+h) e) :
    pack w d h (renameEquation f e) = (pack w d h e).map (Tm.mapConst f) := by
  induction h generalizing n with
  | zero =>
    change Binds d e at bound
    simp only [pack,paired f bound]
    cases pair d e <;> simp [skipped]
  | succ h ih =>
    cases bound with
    | @next n k e a tail =>
      change (pack w d h (renameEquation f e)).map Tm.lam =
        ((pack w d h e).map Tm.lam).map (Tm.mapConst f)
      rw [ih tail]
      cases pack w d h e <;> rfl

variable {q r : Request}

abbrev Position (q : Request) := Fin q.family.constructors.length

/-- An alignment compares the uninstantiated clauses before the
methods and input arrive. A missing clause is not evidence that
two signatures agree. -/
structure Correspond (f : DeclName → DeclName) (q r : Request)
    (i : Position q) (j : Position r) : Prop where
  label : f q.family.constructors[i].label = r.family.constructors[j].label
  width : arity q.family.kind = arity r.family.kind
  params : q.family.params = r.family.params
  methods : headerSize q = headerSize r
  fields : q.family.constructors[i].printed = r.family.constructors[j].printed
  equation : ∃ e, law q i.val = some e ∧ law r j.val = some (renameEquation f e)

theorem Correspond.ready {i : Position q} {b : Position r}
    (h : Correspond f q r i b) (xs : List (Term m)) :
    prepare r b (xs.map (Tm.mapConst f)) = (prepare q i xs).map (move f) := by
  obtain ⟨e,source,target⟩ := h.equation
  unfold prepare
  rw [← h.width]
  cases arity q.family.kind with
  | none => rfl
  | some w =>
    rw [source,target,← h.methods,← h.fields,← h.params]
    simp only [Option.bind_eq_bind,Option.bind_some,packed f w (law_binds i source)]
    cases pack w q.family.constructors[i].printed.length (headerSize q) e with
    | none => rfl
    | some code =>
      have under := Tm.mapConst_subst f (Fin.elim0 : Sub Nat 0 m) code
      rw [show (fun i : Fin 0 => (Fin.elim0 i : Term m).mapConst f) = Fin.elim0
        from funext (fun i => i.elim0)] at under
      simp only [Option.map_some,Option.bind_some,← under,feed_map]
      cases feed (subst Fin.elim0 code) xs <;> rfl

variable {left : List (Position q)} {right : List (Position r)}

theorem compile_map (aligned : List.Forall₂ (Correspond f q r) left right)
    (xs : List (Term m)) :
    compile r right (xs.map (Tm.mapConst f)) = moveTable f (compile q left xs) := by
  induction aligned with
  | nil => rfl
  | @cons i b is bs step _ ih =>
    simp only [compile,List.filterMap_cons,step.ready,moveTable] at ih ⊢
    cases prepare q i xs with
    | none => exact ih
    | some a => exact congrArg₂ List.cons (Prod.ext step.label.symm (rfl : move f a = _)) ih

theorem arguments_map (f : DeclName → DeclName) (xs : List (Term m)) (x : Term m) :
    (applyArgs x xs).mapConst f = applyArgs (x.mapConst f) (xs.map (Tm.mapConst f)) := by
  induction xs generalizing x with
  | nil => rfl
  | cons a xs ih => exact ih (.app x a)

theorem across (inj : Function.Injective f) (ok : Compatible f j k)
    (key : f q.key = r.key) (aligned : List.Forall₂ (Correspond f q r) left right)
    (σ : Sub Nat m n) (xs : List (Term m)) (v : Term m) :
    let ys := xs.map (Tm.mapConst f)
    dispatch k (fun i => (σ i).mapConst f) (applyArgs (.const r.key) ys)
      (v.mapConst f) (compile r right ys) =
      (dispatch j σ (applyArgs (.const q.key) xs) v (compile q left xs)).map (Tm.mapConst f) := by
  dsimp only
  rw [← dispatch_map inj ok,arguments_map,Tm.mapConst,key,compile_map aligned]

/-- Compare the two source semantics, not just the two dispatchers.
Different row storage orders can enumerate the same set of positions.
This does not permute the arguments of a method. -/
theorem layers_iff (inj : Function.Injective f) (ok : Compatible f j k)
    (key : f q.key = r.key) (aligned : List.Forall₂ (Correspond f q r) left right)
    (source : Valid q.family) (target : Valid r.family)
    (σ : Sub Nat m n) (xs : List (Term m)) (v : Term m) (out : Term n) :
    let ys := xs.map (Tm.mapConst f)
    let write := fun i => (σ i).mapConst f
    (∃ i ∈ right, Layer (fun a b => k a b = true) r i
      (subst write (.app (applyArgs (.const r.key) ys) (v.mapConst f))) out) ↔
    ∃ t, out = t.mapConst f ∧ ∃ i ∈ left, Layer (fun a b => j a b = true) q i
      (subst σ (.app (applyArgs (.const q.key) xs) v)) t := by
  dsimp only
  simp only [← dispatch_iff k target,← dispatch_iff j source,
    across inj ok key aligned,Option.map_eq_some_iff]
  exact ⟨fun ⟨t,a,b⟩ => ⟨t,b.symm,a⟩,fun ⟨t,a,b⟩ => ⟨t,b,a.symm⟩⟩

end Mettapedia.Languages.MeTTa.Relay.FamilyAlignment
