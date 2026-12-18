module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyHypotheses
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.StrongNormalization.Candidates

/-!
# Compiling recursive uses in constructor equations

A branch receives the induction hypothesis for a whole field, before
the field or the recursive results are known. Compile each use of a
child to an ordinary term in that hypothesis. Unlike extraction from
a materialized bundle, this also works on a variable.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Declaration.IndexedFamily.Paths

variable {H : Type} {n m : ℕ}

def access : Shape → Tm H n → Route H n → Option (Tm H n)
  | .child, f, .here => some f
  | .each q, f, .atInput x r => access q (.app f x) r
  | .split l r, f, .first path => access l (if r.needed then .fst f else f) path
  | .split l r, f, .second path => access r (if l.needed then .snd f else f) path
  | _,_,_ => none

theorem access_exact (q : Shape) (f : Tm H n) (r : Route H n) :
    (access q f r).isSome = valid q r := by
  induction r generalizing q f <;> cases q <;> simp_all [access, valid]

theorem access_subst (q : Shape) (f : Tm H n) (r : Route H n) (θ : Sub H n m) :
    access q (subst θ f) (r.map θ) = (access q f r).map (subst θ) := by
  induction r generalizing q f with
  | here => cases q <;> rfl
  | first r ih =>
    cases q <;> simp only [access, Route.map, Option.map_none]
    split <;> first | exact ih _ (.fst f) | exact ih _ f
  | second r ih =>
    cases q <;> simp only [access, Route.map, Option.map_none]
    split <;> first | exact ih _ (.snd f) | exact ih _ f
  | atInput a r ih =>
    cases q <;> simp only [access, Route.map, Option.map_none]
    exact ih _ (.app f a)

/-- No declaration unfolding or equality of heads is used here. -/
abbrev Contracts (u v : Tm H n) :=
  Relation.ReflTransGen (StepCore RootComputation.empty (fun _ _ => False)) u v

private theorem extract_empty (q : Shape) (r : Route H n) :
    extract .call q none r = none := by
  induction r generalizing q <;> cases q <;>
    simp_all [extract, takeLeft, takeRight]

variable {f g value : Tm H n}

theorem extract_via_access (q : Shape) (r : Route H n) (base : Contracts f g)
    (read : extract .call q (some g) r = some value) :
    ∃ code, access q f r = some code ∧ Contracts code value := by
  induction r generalizing q f g with
  | here =>
    cases q <;> simp [extract] at read
    exact ⟨_,rfl,read ▸ base⟩
  | first r ih =>
    cases q <;> simp only [extract, reduceCtorEq] at read
    rename_i l u
    cases el : l.needed <;> cases eu : u.needed <;>
      simp [takeLeft, el, eu, extract_empty] at read
    · simpa only [access, eu, Bool.false_eq_true, ↓reduceIte] using ih l base read
    · cases g <;> simp [Mode.pieces, extract_empty] at read
      have step : Contracts (.fst f) _ := (base.lift Tm.fst (fun _ _ h => .congFst h)).tail (.betaSigmaFst _ _)
      simpa only [access, eu, ↓reduceIte] using ih l step read
  | second r ih =>
    cases q <;> simp only [extract, reduceCtorEq] at read
    rename_i l u
    cases el : l.needed <;> cases eu : u.needed <;>
      simp [takeRight, el, eu, extract_empty] at read
    · simpa only [access, el, Bool.false_eq_true, ↓reduceIte] using ih u base read
    · cases g <;> simp [Mode.pieces, extract_empty] at read
      have step : Contracts (.snd f) _ := (base.lift Tm.snd (fun _ _ h => .congSnd h)).tail
        (.betaSigmaSnd _ _)
      simpa only [access, el, ↓reduceIte] using ih u step read
  | atInput a r ih =>
    cases q <;> simp only [extract, reduceCtorEq] at read
    rename_i body
    cases g <;> simp [Mode.enter, extract_empty] at read
    have step : Contracts (.app f a) _ :=
      (base.lift (fun t => Tm.app t a) (fun _ _ h => .congAppFun h)).tail (.betaPi _ a)
    exact ih body step read

/-- Compile against an extra binder, before the hypothesis is supplied. -/
def accessor (q : Shape) (r : Route H n) : Option (Tm H n) :=
  (access q (.var 0) (r.map (renSub wk))).map Tm.lam

theorem accessor_exact (q : Shape) (r : Route H n) :
    (accessor q r).isSome = valid q r := by
  rw [accessor, Option.isSome_map, access_exact]
  induction r generalizing q <;> cases q <;> simp_all [Route.map, valid]

theorem Route.open_lift (r : Route H n) (x : Tm H n) :
    (r.map (renSub wk)).map (subst0 x) = r := by
  have back (t : Tm H n) : subst (subst0 x) (rename wk t) = t := inst0_rename_wk x t
  induction r <;> simp_all [Route.map, subst_renSub]

theorem apply_accessor {q : Shape} {r : Route H n}
    (compiled : accessor q r = some f) (read : extract .call q (some g) r = some value) :
    Contracts (.app f g) value := by
  obtain ⟨body, code, rfl⟩ := Option.map_eq_some_iff.mp compiled
  have eq := access_subst q (.var 0) (r.map (renSub wk)) (subst0 g)
  rw [Route.open_lift, code] at eq
  obtain ⟨_, found, steps⟩ := extract_via_access q r .refl read
  change access q g r = some (inst0 g body) at eq
  rw [found] at eq
  cases Option.some.inj eq
  exact Relation.ReflTransGen.head (.betaPi _ _) steps

/-- No invalid projection is emitted. Conversely, for every emitted
program the concrete recursive bundle exists and the program reduces
to a call on the child with that child's indices, not its parent's. -/
theorem accessor_realizes {name : DeclName} {arity : ℕ} {q : Shape} {t : Tm H n}
    (params : ℕ) (fits : Fits name arity q t) (v recurse : Tm H n) (r : Route H n)
    (compiled : accessor q r = some f) :
    ∃ (args : List (Tm H n)) (child packed : Tm H n), args.length = arity ∧
      follow q t v r = some (applyArgs (.const name) args, child) ∧
      bundle name params .call q t v recurse = some packed ∧
      Contracts (.app f packed) (.app (applyArgs recurse (args.drop params)) child) := by
  have reached := reach name arity fits v r
  rw [← accessor_exact, compiled] at reached
  obtain ⟨⟨target, child⟩, seen⟩ := Option.isSome_iff_exists.mp reached
  obtain ⟨args, count, rfl⟩ := no_invention name arity fits seen
  have read := extract_bundle name params .call fits v recurse r
  rw [seen, Option.bind_some, atChild_apply] at read
  cases pack : bundle name params .call q t v recurse with
  | none => rw [pack, extract_empty] at read; contradiction
  | some b =>
    rw [pack] at read
    exact ⟨args,child,b,count,seen,rfl,apply_accessor compiled read⟩

/-- Plug several recursive uses into an arbitrary open right hand side.
The raw call is determined by the declared field, not by the compiled
term. Ordinary parameters are shared by both substitutions. -/
inductive CallSlot (name : DeclName) (params : ℕ) (recurse : Tm H n) :
    Tm H n → Tm H n → Prop where
  | parameter (x) : CallSlot name params recurse x x
  | recursive {arity : ℕ} {q : Shape} {t v child packed code : Tm H n}
      {r : Route H n} {args : List (Tm H n)} :
      Fits name arity q t →
      follow q t v r = some (applyArgs (.const name) args, child) →
      accessor q r = some code →
      bundle name params .call q t v recurse = some packed →
      CallSlot name params recurse (.app code packed)
        (.app (applyArgs recurse (args.drop params)) child)

variable {name : DeclName} {params : ℕ} {recurse : Tm H n}

theorem CallSlot.contracts {a b : Tm H n}
    (slot : CallSlot name params recurse a b) : Contracts a b := by
  cases slot with
  | parameter => exact .refl
  | @recursive arity q t v child packed code r args fits seen compiled supplied =>
    have read := extract_bundle name params .call fits v recurse r
    rw [seen, supplied, Option.bind_some, atChild_apply] at read
    exact apply_accessor compiled read

open TypedEquality.StrongNormalization

theorem clause_reduces (R : Rules H) (body : Tm H m) {σ τ : Sub H m n}
    (aligned : ∀ i, CallSlot name params recurse (σ i) (τ i)) :
    ReducesStar R (subst σ body) (subst τ body) := by
  apply reducesStar_subst_args
  intro i
  apply (aligned i).contracts.lift id
  intro a b step
  change StepCore R.computation noHeadSteps a b
  simpa only [Tm.mapHead_id] using step.mapHead (targetEq := noHeadSteps)
    (targetRoot := R.computation) (fun h => h) (fun h => False.elim h) (fun h => False.elim h)

namespace AccessControls

/-- A query gives a horizon and two investigations indexed by it.
Only the investigations supply induction results. -/
def branches : Shape := .each (.split .data (.split .child .child))

def investigations (family : DeclName) : Tm ℕ 0 :=
  .pi (.head 0) (.sigma (.head 0)
    (.sigma (.app (.const family) (.var 0)) (.app (.const family) (.var 1))))

theorem fit (family : DeclName) : Fits family 1 branches (investigations family) :=
  .each (.split (.data _) (.split (.child [.var 0] rfl) (.child [.var 1] rfl)))

def right (query : Tm ℕ 0) : Route ℕ 0 :=
  .atInput query (.second (.second .here))

theorem child_only (query : Tm ℕ 0) :
    accessor branches (right query) =
        some (.lam (.snd (.app (.var 0) (rename wk query)))) ∧
    accessor branches (.atInput query (.first .here)) = none := by
  simp [branches, right, accessor, Route.map, access, Shape.needed]

theorem at_horizon (family : DeclName) (query v recurse : Tm ℕ 0) :
    let reply := Tm.app v query
    ∃ b, bundle family 0 .call branches (investigations family) v recurse = some b ∧
      Contracts (.app (.lam (.snd (.app (.var 0) (rename wk query)))) b)
        (.app (.app recurse (.fst reply)) (.snd (.snd reply))) := by
  obtain ⟨_,_,b,_,_,out,_⟩ :=
    accessor_realizes 0 (fit family) v recurse (right query) (child_only query).1
  refine ⟨_,out,apply_accessor (child_only query).1 ?_⟩
  have read := extract_bundle family 0 .call (fit family) v recurse (right query)
  rw [out] at read
  rw [read]
  simp [follow, branches, investigations, right, inst0, subst, liftSub, subst0,
        atChild, spine, applyArgs]
  exact inst0_rename_wk (.fst (.snd (.app v query))) (.fst (.app v query))

end AccessControls

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Declaration.IndexedFamily.Paths
