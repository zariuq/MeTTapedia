module

public import Mettapedia.GSLT.Compilation.Correctness.DependentBoundaries

/-!
# Opening a movement premise under local assumptions

The same local substitution opens every child of a rule. A bound
object lifts that substitution and weakens all outer assumptions.
A local hypothesis changes only the premises inside it.

The last theorem embeds ordinary dependent inferences in this
reading. It preserves the exact list of checks and the ordered list
of child requests, including repetitions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion

open Mettapedia.GSLT.LanguageDef
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open ModuleSource
open Mettapedia.OSLF.MeTTaIL.Syntax (CollType)
open ConstructorNames (collTy collLit unfoldCollLit)
open PathPremises (Shape)

variable {ds : Signature} {n m : Nat}

structure Tasks (ds : Signature) where
  checks : List Check
  children : List (Sequent ds)
  waiting : List (Σ n, Endpoint n)

def Tasks.all (xs : List (Tasks ds)) : Tasks ds :=
  ⟨xs.flatMap Tasks.checks,xs.flatMap Tasks.children,xs.flatMap Tasks.waiting⟩

def expand (f : Family ds) : Tasks ds := ⟨f.checks,f.children.map ask, []⟩

theorem expand_all (fs : List (Family ds)) :
    Tasks.all (fs.map expand) = expand (Family.all fs) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨left,right,ready⟩ := Tasks.mk.inj ih
    simp [Tasks.all,Family.all,expand] at left right ready ⊢
    exact ⟨left,right⟩

/-- At each opening the premises see the current ambient context.
The arguments of the declaration have already been substituted. -/
abbrev Branch (ds : Signature) (m : Nat) :=
  {n : Nat} → Assignment m n → Context n → List (Call ds n) → Tasks ds

def one (a : Goal ds m) : Branch ds m := fun σ Γ hs =>
  let q : Sequent ds := ⟨_,Γ,hs,a.atSub σ⟩
  Tasks.mk q.requirements [q] []

def together (ps : List (Branch ds m)) : Branch ds m := fun σ Γ hs =>
  Tasks.all (ps.map fun p => p σ Γ hs)

def fresh (a : Term m) (body : Branch ds (m+1)) : Branch ds m := fun σ Γ hs =>
  let next := Γ.snoc (subst σ a)
  let rest := body (liftSub σ) next (hs.map Call.weaken)
  Tasks.mk (.scope next :: rest.checks) rest.children rest.waiting

def assuming (h : Call ds m) (body : Branch ds m) : Branch ds m := fun σ Γ hs =>
  let fact := h.atSub σ
  let rest := body σ Γ (fact :: hs)
  Tasks.mk (fact.requirements Γ ++ rest.checks) rest.children rest.waiting

/-- A member takes the innermost slot. Outer assignments and the caller's
hypotheses stay in the same context. The body can depend on the place of
the member, which locates the values that belong to it. -/
def members (a : Term n) (xs : List (Term n)) (body : Nat → Branch ds (m+1))
    (σ : Assignment m n) (Γ : Context n) (hs : List (Call ds n)) : Tasks ds :=
  let tasks := Tasks.all (xs.zipIdx.map fun v => body v.2 (Fin.cases v.1 σ) Γ hs)
  {tasks with checks := xs.map (fun x => Check.field Γ x a) ++ tasks.checks}

/-- Bind the entry of a vector at one place. Until the vector is exposed
there, the body is checked for an arbitrary entry. -/
def entry (a ys : Term m) (j : Nat) (body : Branch ds (m+1)) : Branch ds m := fun σ Γ hs =>
  let found := do
    let (.vec,_,vs) ← unfoldCollLit (subst σ ys) | none
    vs[j]?
  match found with
  | some v =>
    let rest := body (Fin.cases v σ) Γ hs
    {rest with checks := Check.field Γ v (subst σ a) :: rest.checks}
  | none => ⟨(fresh a body σ Γ hs).checks,[],[⟨_,⟨collTy .vec (subst σ a),subst σ ys⟩⟩]⟩

/-- A scoped remainder is applied to its local variables in their
declared order. Contract only those applications, leaving the contents
of the collection untouched. -/
def applySlots : Term n → Term n
  | .app f x =>
    match applySlots f with
    | .lam b => inst0 x b
    | g => .app g x
  | x => x

theorem applySlots_steps (t : Term n) :
    Relation.ReflTransGen (StepCore Tower.rules.computation Tower.rules.headEq) t (applySlots t) := by
  induction t with
  | app f x ih _ =>
    have lifted : Relation.ReflTransGen (StepCore Tower.rules.computation Tower.rules.headEq)
        (.app f x) (.app (applySlots f) x) :=
      Relation.ReflTransGen.lift (p := StepCore Tower.rules.computation Tower.rules.headEq)
        (fun t => Tm.app t x) (fun _ _ h => StepCore.congAppFun h) _ _ ih
    rw [applySlots]
    split
    · rename_i b eq
      rw [eq] at lifted
      exact lifted.tail (.betaPi b x)
    · exact lifted
  | _ => exact .refl

/-- An unknown spine gives a symbolic check in the extended telescope.
It stays outstanding until its carrier is exposed. Only an actual empty
collection can discharge the universal premise with no member visits. -/
def visit (k : CollType) (a xs : Term m) (body : Nat → Branch ds (m+1))
    (σ : Assignment m n) (Γ : Context n) (hs : List (Call ds n)) (spine : Term n) : Tasks ds :=
  let A := subst σ a
  let v : Endpoint _ := ⟨collTy k A,subst σ xs⟩
  let rest := match unfoldCollLit spine with
    | some (l,_,ys) =>
      if k = l then members A ys body σ Γ hs
      else ⟨[],[],[⟨_,v⟩]⟩
    | none => ⟨(fresh a (body 0) σ Γ hs).checks,[],[⟨_,v⟩]⟩
  {rest with checks := v.requirements Γ ++ rest.checks}

def each (k : CollType) (a xs : Term m) (body : Nat → Branch ds (m+1)) : Branch ds m :=
  fun σ Γ hs =>
  visit k a xs body σ Γ hs (subst σ xs)

def eachApplied (k : CollType) (a xs : Term m) (body : Nat → Branch ds (m+1)) : Branch ds m :=
  fun σ Γ hs =>
  visit k a xs body σ Γ hs (applySlots (subst σ xs))

theorem opensAt (k : CollType) (a xs : Term m) (body : Nat → Branch ds (m+1))
    (σ : Assignment m n) (Γ : Context n) (hs : List (Call ds n)) (spine : Term n)
    {A : Term n} {ys : List (Term n)} (shown : spine = collLit k A ys) :
    visit k a xs body σ Γ hs spine =
      let jobs := members (subst σ a) ys body σ Γ hs
      let v : Endpoint n := ⟨collTy k (subst σ a),subst σ xs⟩
      {jobs with checks := v.requirements Γ ++ jobs.checks} := by
  simp only [visit, ConstructorNames.unfoldCollLit_iff.mpr shown, ite_true]

theorem awaitsAt {k : CollType} {a xs : Term m} (body : Nat → Branch ds (m+1))
    (σ : Assignment m n) (Γ : Context n) (hs : List (Call ds n)) (spine : Term n)
    (openTail : unfoldCollLit spine = none) :
    (visit k a xs body σ Γ hs spine).waiting ≠ [] := by
  simp [visit,openTail]

theorem opens (k : CollType) (a xs : Term m) (body : Nat → Branch ds (m+1))
    (σ : Assignment m n) (Γ : Context n) (hs : List (Call ds n))
    {A : Term n} {ys : List (Term n)} (shown : subst σ xs = collLit k A ys) :
    each k a xs body σ Γ hs =
      let jobs := members (subst σ a) ys body σ Γ hs
      let v : Endpoint n := ⟨collTy k (subst σ a),subst σ xs⟩
      {jobs with checks := v.requirements Γ ++ jobs.checks} := by
  simp only [each,visit, ConstructorNames.unfoldCollLit_iff.mpr shown, ite_true]

theorem awaits {k : CollType} {a xs : Term m} (body : Nat → Branch ds (m+1))
    (σ : Assignment m n) (Γ : Context n) (hs : List (Call ds n))
    (openTail : unfoldCollLit (subst σ xs) = none) :
    (each k a xs body σ Γ hs).waiting ≠ [] := by
  simp [each,visit,openTail]

def Tasks.Holds (e : Entry) (D : Sequent ds → Prop) (ps : Tasks ds) :=
  ps.waiting = [] ∧ Valid e ps.checks ∧ ∀ q ∈ ps.children, D q

theorem Tasks.holds_all (e : Entry) (D : Sequent ds → Prop) (ps : List (Tasks ds)) :
    Holds e D (Tasks.all ps) ↔ ∀ r ∈ ps, Holds e D r := by
  induction ps with
  | nil => simp [Holds, Tasks.all, Valid]
  | cons p ps ih =>
    rw [List.forall_mem_cons, ← ih]
    simp only [Holds, Tasks.all, List.flatMap_cons, List.append_eq_nil_iff, Valid,
      List.forall_mem_append]
    tauto

theorem members_iff (e : Entry) (D : Sequent ds → Prop) (a : Term n) (xs : List (Term n))
    (body : Nat → Branch ds (m+1)) (σ : Assignment m n) (Γ : Context n) (hs : List (Call ds n)) :
    Tasks.Holds e D (members a xs body σ Γ hs) ↔
      Valid e (xs.map (fun x => Check.field Γ x a)) ∧
        ∀ {j x}, xs[j]? = some x → Tasks.Holds e D (body j (Fin.cases x σ) Γ hs) := by
  have parts : (∀ {j x}, xs[j]? = some x → Tasks.Holds e D (body j (Fin.cases x σ) Γ hs)) ↔
      Tasks.Holds e D (Tasks.all (xs.zipIdx.map fun v => body v.2 (Fin.cases v.1 σ) Γ hs)) := by
    rw [Tasks.holds_all,List.forall_mem_map]
    exact ⟨fun all v mem => all (List.mem_zipIdx_iff_getElem?.mp mem),
      fun all j x seen => all (x,j) (List.mem_zipIdx_iff_getElem?.mpr seen)⟩
  rw [parts]
  simp only [members,Tasks.Holds,Valid,List.forall_mem_append]
  tauto

/-- The body holds for the entry at this place. -/
theorem entry_iff (e : Entry) (D : Sequent ds → Prop) (a ys : Term m) (j : Nat)
    (body : Branch ds (m+1)) (σ : Assignment m n) (Γ : Context n) (hs : List (Call ds n)) :
    Tasks.Holds e D (entry a ys j body σ Γ hs) ↔
      ∃ A vs v, subst σ ys = collLit .vec A vs ∧ vs[j]? = some v ∧
        Valid e [Check.field Γ v (subst σ a)] ∧ Tasks.Holds e D (body (Fin.cases v σ) Γ hs) := by
  constructor
  · intro ok
    unfold entry at ok
    dsimp only at ok
    split at ok
    · rename_i v found
      obtain ⟨⟨k,A,vs⟩,shown,place⟩ := Option.bind_eq_some_iff.mp found
      cases k <;> try contradiction
      obtain ⟨ready,valid,children⟩ := ok
      obtain ⟨typed,rest⟩ := List.forall_mem_cons.mp valid
      exact ⟨A,vs,v,ConstructorNames.unfoldCollLit_eq shown,place,
        List.forall_mem_cons.mpr ⟨typed,nofun⟩,ready,rest,children⟩
    · exact absurd ok.1 (List.cons_ne_nil _ _)
  · rintro ⟨A,vs,v,shown,place,typed,ready,valid,children⟩
    simp only [entry,ConstructorNames.unfoldCollLit_iff.mpr shown,bind,Option.bind,place]
    exact ⟨ready,List.forall_mem_cons.mpr ⟨typed _ List.mem_cons_self,valid⟩,children⟩

/-- An accepted traversal is exactly a typed instantiation of the collection
together with a successful opening of the body at every supplied member. -/
theorem visit_iff (e : Entry) (D : Sequent ds → Prop) (k) (a xs : Term m)
    (body : Nat → Branch ds (m+1)) (σ : Assignment m n) (Γ : Context n) (hs : List (Call ds n))
    (spine : Term n) :
    Tasks.Holds e D (visit k a xs body σ Γ hs spine) ↔
      let v : Endpoint n := ⟨collTy k (subst σ a),subst σ xs⟩
      Valid e (v.requirements Γ) ∧ ∃ A ys, spine = collLit k A ys ∧
        Valid e (ys.map fun x => Check.field Γ x (subst σ a)) ∧
        ∀ {j x}, ys[j]? = some x → Tasks.Holds e D (body j (Fin.cases x σ) Γ hs) := by
  dsimp only
  constructor
  · intro ok
    cases exposed : unfoldCollLit spine with
    | none => exact (awaitsAt (xs := xs) body σ Γ hs spine exposed ok.1).elim
    | some row =>
      obtain ⟨l,A,ys⟩ := row
      by_cases same : k = l
      · subst l
        have shown := ConstructorNames.unfoldCollLit_eq exposed
        rw [opensAt k a xs body σ Γ hs spine shown] at ok
        obtain ⟨ready,valid,children⟩ := ok
        obtain ⟨outer,inner⟩ := List.forall_mem_append.mp valid
        exact ⟨outer,A,ys,shown,(members_iff ..).mp ⟨ready,inner,children⟩⟩
      · have pending := ok.1
        simp [visit,exposed,same] at pending
  · rintro ⟨outer,A,ys,shown,proof⟩
    rw [opensAt k a xs body σ Γ hs spine shown]
    obtain ⟨ready,inner,children⟩ := (members_iff ..).mpr proof
    exact ⟨ready,List.forall_mem_append.mpr ⟨outer,inner⟩,children⟩

theorem each_iff (e : Entry) (D : Sequent ds → Prop) (k) (a xs : Term m)
    (body : Nat → Branch ds (m+1)) (σ : Assignment m n) (Γ : Context n) (hs : List (Call ds n)) :
    Tasks.Holds e D (each k a xs body σ Γ hs) ↔
      let v : Endpoint n := ⟨collTy k (subst σ a),subst σ xs⟩
      Valid e (v.requirements Γ) ∧ ∃ A ys, v.value = collLit k A ys ∧
        Valid e (ys.map fun x => Check.field Γ x (subst σ a)) ∧
        ∀ {j x}, ys[j]? = some x → Tasks.Holds e D (body j (Fin.cases x σ) Γ hs) :=
  visit_iff e D k a xs body σ Γ hs _

theorem eachApplied_iff (e : Entry) (D : Sequent ds → Prop) (k) (a xs : Term m)
    (body : Nat → Branch ds (m+1)) (σ : Assignment m n) (Γ : Context n) (hs : List (Call ds n)) :
    Tasks.Holds e D (eachApplied k a xs body σ Γ hs) ↔
      let v : Endpoint n := ⟨collTy k (subst σ a),subst σ xs⟩
      Valid e (v.requirements Γ) ∧ ∃ A ys, applySlots v.value = collLit k A ys ∧
        Valid e (ys.map fun x => Check.field Γ x (subst σ a)) ∧
        ∀ {j x}, ys[j]? = some x → Tasks.Holds e D (body j (Fin.cases x σ) Γ hs) :=
  visit_iff e D k a xs body σ Γ hs _

theorem scope (σ : Assignment m n) (Γ : Context n) (hs : List (Call ds n))
    (p : Call ds m) (a : Term m) (g : Goal ds (m+1)) :
    (assuming p (fresh a (one g)) σ Γ hs).children =
      [⟨_,Γ.snoc (subst σ a),(p.atSub σ).weaken :: hs.map Call.weaken,
        g.atSub (liftSub σ)⟩] := by
  simp [assuming,fresh,one]

theorem repeated (σ : Assignment m n) (Γ : Context n) (hs : List (Call ds n))
    (a : Goal ds m) :
    (together [one a,one a] σ Γ hs).children = List.replicate 2 ⟨_,Γ,hs,a.atSub σ⟩ := by
  simp [together,Tasks.all,one,List.replicate_succ]

theorem all_at {k : Nat} (fs : Fin k → Family ds) :
    Tasks.all (List.ofFn fun i => expand (fs i)) = expand (Family.all (List.ofFn fs)) := by
  rw [← expand_all]
  simp [List.map_ofFn,Function.comp_def]

def ofCondition : {m : Nat} → Condition ds m → Branch ds m
  | _,.claim q => one (.judgment q)
  | _,.assuming h _ ps => assuming h (together (List.ofFn fun i => ofCondition (ps i)))
  | _,.fresh _ a _ ps => fresh a (together (List.ofFn fun i => ofCondition (ps i)))

theorem ofCondition_open (p : Condition ds m) (σ : Assignment m n) (Γ : Context n)
    (hs : List (Call ds n)) :
    ofCondition p σ Γ hs = expand (openCondition p σ Γ hs) := by
  induction p generalizing n with
  | claim => rfl
  | assuming h k ps ih =>
    simp only [ofCondition,assuming,together,List.map_ofFn,Function.comp_def,ih,openCondition,all_at]
    rfl
  | fresh x a k ps ih =>
    simp only [ofCondition,fresh,together,List.map_ofFn,Function.comp_def,ih,openCondition,all_at]
    rfl

structure Scheme (ds : Signature) where
  size : Nat
  telescope : Context size
  premises : Branch ds size
  conclusion : Goal ds size

structure Firing (ds : Signature) where
  result : Sequent ds
  obligations : Tasks ds

def applyAt (r : Scheme ds) (Γ : Context n) (hs : List (Call ds n))
    (σ : Assignment r.size n) : Firing ds :=
  let q : Sequent ds := ⟨n,Γ,hs,r.conclusion.atSub σ⟩
  let ps := r.premises σ Γ hs
  Firing.mk q ⟨slots r.telescope Γ σ ++ q.requirements ++ ps.checks,ps.children,ps.waiting⟩

def Scheme.formation (r : Scheme ds) :=
  (applyAt r r.telescope [] ids).obligations.checks

def ofInference (r : Inference ds) : Scheme ds :=
  ⟨r.size,r.telescope,together (r.premises.map ofCondition),.judgment r.conclusion⟩

theorem ofInference_open (r : Inference ds) (Γ : Context n) (hs : List (Call ds n))
    (σ : Assignment r.size n) :
    applyAt (ofInference r) Γ hs σ =
      ⟨ask (instantiate r Γ hs σ).result,expand (instantiate r Γ hs σ).obligations⟩ := by
  have move :
      Tasks.all (r.premises.map fun p => ofCondition p σ Γ hs) =
        expand (Family.all (r.premises.map fun p => openCondition p σ Γ hs)) := by
    rw [← expand_all]
    simp [ofCondition_open,Function.comp_def]
  simp only [applyAt,ofInference,together,List.map_map,Function.comp_def,move]
  rfl

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion
