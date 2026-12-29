module

public import Mettapedia.Languages.Lean.Spec.ProjectionSupport
public import Mettapedia.Languages.Lean.Spec.Check

/-!
# Selecting a dependent field

The constructor consumes parameters followed by earlier projections.
An index determines which family the receiver belongs to. It never
supplies a parameter of the constructor.

A guarded selection checks the requested field and the earlier domains
whose bound variable occurs in the rest of the telescope. We relate
this description to the reference walk, retaining its exact endpoint
and the distinction between an unanswered call and a successful one.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.ProjectionWalk

open _root_.Lean (Name DefinitionSafety)
open Lean4Lean (VLevel)
open Check (Res walk)
open FieldGuard (Instances Pointwise)

abbrev Guard := Nat → Expr → Expr → Expr → Prop
abbrev Test := Nat → Expr → Expr → Expr → Res Unit

/-- A walk keeps the body under its binder until the argument is known. -/
inductive Through (G : Guard) : Nat → Expr → List Expr → Expr → Prop
  | stop {k t} : Through G k t [] t
  | enter {k a b v vs t} :
    G k v a b → Through G (k + 1) (b.inst v) vs t → Through G k (.forallE a b) (v :: vs) t

variable {G H : Guard} {k i n : Nat} {s t u a b x y : Expr} {vs ws : List Expr}

theorem Through.unique (p : Through G k s vs t) (q : Through H k s vs u) : t = u := by
  induction p with
  | stop => cases q; rfl
  | enter _ _ ih =>
    cases q with
    | enter _ more => exact ih more

theorem split :
    Through G k s (vs ++ ws) t ↔
      ∃ u, Through G k s vs u ∧ Through G (k + vs.length) u ws t := by
  induction vs generalizing k s with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.add_zero]
    exact ⟨fun p => ⟨_, .stop, p⟩, by rintro ⟨_, done, p⟩; cases done; exact p⟩
  | cons h vs ih =>
    rw [List.cons_append, List.length_cons, show k + (vs.length + 1) = k + 1 + vs.length by omega]
    constructor
    · intro p
      cases p with
      | enter test rest =>
        obtain ⟨u, before, after⟩ := ih.mp rest
        exact ⟨u, .enter test before, after⟩
    · rintro ⟨u, p, after⟩
      cases p with
      | enter test before => exact .enter test (ih.mpr ⟨u, before, after⟩)

def Ends (g : Test) (k : Nat) (s : Expr) (vs : List Expr) (t : Expr) :=
  ∃ ts ds bs, walk g k s vs = .ok (ts, ds, bs) ∧ ts[vs.length]? = some t

theorem through_iff {g : Test}
    (given : ∀ i v a b, G i v a b ↔ g i v a b = .ok ()) :
    Through G k s vs t ↔ Ends g k s vs t := by
  constructor
  · intro step
    induction step with
    | stop => exact ⟨_, _, _, rfl, rfl⟩
    | @enter k a b v vs t test _ ih =>
      obtain ⟨ts, ds, bs, ok, last⟩ := ih
      refine ⟨.forallE a b :: ts, a :: ds, b :: bs, ?_, last⟩
      rw [walk, (given _ _ _ _).mp test]
      simp only [Res.bind, Res.map, ok]
  · rintro ⟨ts, ds, bs, run, last⟩
    induction vs generalizing k s ts ds bs with
    | nil =>
      simp only [walk, Res.ok.injEq, Prod.mk.injEq] at run
      obtain ⟨rfl, rfl, rfl⟩ := run
      have := Option.some.inj last
      subst t
      exact .stop
    | cons v vs ih =>
      cases s with
      | forallE a b =>
        rw [walk] at run
        obtain ⟨⟨⟩, test, run⟩ := Res.bind_eq_ok run
        obtain ⟨⟨xs, ys, zs⟩, ok, same⟩ := Res.map_eq_ok run
        simp only [Prod.mk.injEq] at same
        obtain ⟨rfl, rfl, rfl⟩ := same
        exact .enter ((given _ _ _ _).mpr test) (ih xs ys zs ok last)
      | _ => simp [walk] at run

/-- Permission to select the field at the second ordinal, starting
at the first. Only the original receiver is projected. -/
inductive Select (test : Expr → Prop) (owner : Name) (receiver : Expr) :
    Nat → Nat → Expr → Expr → Prop
  | here {i : Nat} {a b : Expr} : test a → Select test owner receiver i i (.forallE a b) a
  | later {i n : Nat} {a b t : Expr} : (b.hasLooseBVar 0 = true → test a) →
    Select test owner receiver (i + 1) n (b.inst (.proj owner i receiver)) t →
    Select test owner receiver i n (.forallE a b) t

variable {test other : Expr → Prop} {owner : Name}

theorem Select.le (saw : Select test owner x i n s t) : i ≤ n := by
  induction saw with
  | here => exact Nat.le_refl _
  | later _ _ ih => exact Nat.le_of_succ_le ih

theorem Select.authorized (saw : Select test owner x i n s t) : test t := by
  induction saw with
  | here h => exact h
  | later _ _ ih => exact ih

theorem Select.unique (p : Select test owner x i n s t)
    (q : Select other owner x i n s u) : t = u := by
  induction p generalizing u with
  | here =>
    cases q with
    | here => rfl
    | later _ rest => exact absurd rest.le (Nat.not_succ_le_self _)
  | later _ more ih =>
    cases q with
    | here => exact absurd more.le (Nat.not_succ_le_self _)
    | later _ rest => exact ih rest

def earlier (params : Nat) (test : Expr → Prop) : Guard :=
  fun i _ a b => params ≤ i → b.hasLooseBVar 0 = true → test a

def fields (owner : Name) (x : Expr) (i n : Nat) :=
  (List.range' i n).map fun j => Expr.proj owner j x

theorem select_iff (params : Nat) :
    Select test owner x i (i + n) s t ↔
      (∃ b, Through (earlier params test) (params + i) s (fields owner x i n) (.forallE t b)) ∧
        test t := by
  induction n generalizing i s with
  | zero =>
    simp only [Nat.add_zero,fields,List.range'_zero,List.map_nil]
    constructor
    · intro sel
      cases sel with
      | here h => exact ⟨⟨_, .stop⟩, h⟩
      | later _ rest => exact absurd rest.le (Nat.not_succ_le_self _)
    · rintro ⟨⟨_, done⟩, h⟩
      cases done
      exact .here h
  | succ n ih =>
    rw [show i + (n + 1) = i + 1 + n by omega]
    have eq : fields owner x i (n + 1) =
        Expr.proj owner i x :: fields owner x (i+1) n := by
      simp only [fields,List.range'_succ,List.map_cons]
    rw [eq]
    constructor
    · intro sel
      generalize h : i + 1 + n = j at sel
      cases sel with
      | here => omega
      | later ok rest =>
        subst j
        obtain ⟨⟨b, tail⟩, seen⟩ := ih.mp rest
        exact ⟨⟨b, .enter (fun _ => ok) tail⟩, seen⟩
    · rintro ⟨⟨b, more⟩, seen⟩
      cases more with
      | enter ok tail =>
        exact .later (ok (Nat.le_add_right _ _)) (ih.mpr ⟨⟨b, tail⟩, seen⟩)


/-- The parameter prefix has no field tests. It can depend on all
earlier parameters. -/
inductive Parameters : Expr → List Expr → Expr → Prop
  | start {s : Expr} : Parameters s [] s
  | apply {a b v t : Expr} {vs : List Expr} :
    Parameters (b.inst v) vs t → Parameters (.forallE a b) (v :: vs) t

theorem Parameters.unique {a c : Expr} (p : Parameters s vs a)
    (q : Parameters s vs c) : a = c := by
  induction p with
  | start => cases q; rfl
  | apply _ ih =>
    cases q with
    | apply next => exact ih next

theorem parameters_iff (test : Expr → Prop) :
    Through (earlier (k + vs.length) test) k s vs t ↔ Parameters s vs t := by
  induction vs generalizing k s with
  | nil =>
    constructor <;> intro p <;> cases p
    · exact .start
    · exact .stop
  | cons h vs ih =>
    rw [List.length_cons, show k + (vs.length + 1) = k + 1 + vs.length by omega]
    constructor
    · intro p
      cases p with
      | enter _ rest => exact .apply (ih.mp rest)
    · intro p
      cases p with
      | apply rest => exact .enter (fun hk => by omega) (ih.mpr rest)

/-- Recover exactly the entries used by projection typing and by
constructor computation. The choice of a deciding predicate below
is local to this existence proof. No procedure for deciding a typing
judgment is needed by either client. -/
theorem Through.entries (p : Through G k s vs t) :
    ∃ ts ds bs : List Expr,
      ts.length = vs.length + 1 ∧ ds.length = vs.length ∧ bs.length = vs.length ∧
      ts[0]? = some s ∧
      (∀ j < vs.length, ts[j]? = some (.forallE (ds.getD j (.sort .zero)) (bs.getD j (.sort .zero)))) ∧
      (∀ j < vs.length, ts[j+1]? = some ((bs.getD j (.sort .zero)).inst (vs.getD j (.sort .zero)))) ∧
      (∀ j < vs.length, G (k + j) (vs.getD j (.sort .zero)) (ds.getD j (.sort .zero))
        (bs.getD j (.sort .zero))) ∧ ts[vs.length]? = some t := by
  classical
  let g : Test := fun i v a b => if G i v a b then .ok () else .no
  have evaluates : ∀ i v a b, G i v a b ↔ g i v a b = .ok () := by
    intro i v a b
    simp [g]
  obtain ⟨ts, ds, bs, done, last⟩ := (through_iff evaluates).mp p
  obtain ⟨steps, dsLength, bsLength, start, head, next, prior⟩ :=
    Check.walk_sound (G := G) (fun i v a b _ ok => (evaluates i v a b).mpr ok) done
  exact ⟨ts, ds, bs, steps, dsLength, bsLength, start, head, next, prior, last⟩

def Reads (test : Expr → Prop) (owner : Name) (x : Expr) (params : List Expr)
    (n : Nat) (s t : Expr) : Prop :=
  ∃ c, Parameters s params c ∧ Select test owner x 0 n c t

theorem combined :
    Reads test owner x vs n s t ↔
      (∃ b, Through (earlier vs.length test) 0 s
        (vs ++ (List.range n).map fun i => Expr.proj owner i x) (.forallE t b)) ∧ test t := by
  have step (c : Expr) := select_iff (s := c) (x := x) (owner := owner) (i := 0)
    (test := test) (n := n) (t := t) vs.length
  have start (c : Expr) := parameters_iff (vs := vs) (k := 0) (s := s) (t := c) test
  simp only [Nat.zero_add, Nat.add_zero, fields, ← List.range_eq_range'] at step start
  simp only [Reads, step, split, Nat.zero_add, start]
  constructor
  · rintro ⟨c, p, ⟨b, q⟩, seen⟩
    exact ⟨⟨b, c, p, q⟩, seen⟩
  · rintro ⟨⟨b, c, p, q⟩, seen⟩
    exact ⟨c, p, ⟨b, q⟩, seen⟩

theorem Reads.unique (p : Reads test owner x vs n s t)
    (q : Reads other owner x vs n s u) : t = u := by
  obtain ⟨⟨_, first⟩, _⟩ := combined.mp p
  obtain ⟨⟨_, second⟩, _⟩ := combined.mp q
  exact (Expr.forallE.inj (first.unique second)).1

/-- At each step the reference algorithm permits exactly a parameter,
an unused binder, a data-only receiver or a successful proof check. -/
def asks (pg : ProjGuardPolicy) (U : Nat) (rec : Check.Task → Res Expr)
    (Γ : List LocalDecl) (l : VLevel) (a : Expr) :=
  Check.neverPropB pg l = true ∨ Check.isProp U rec Γ a = .ok ()

theorem reference (pg : ProjGuardPolicy) (U : Nat) (rec : Check.Task → Res Expr)
    (Γ : List LocalDecl) (l : VLevel) :
    Reads (asks pg U rec Γ l) owner x vs n s t ↔
      (∃ b, Ends (fun k _ a b => Check.projGuard pg U rec Γ vs.length l k a b) 0 s
        (vs ++ (List.range n).map fun i => Expr.proj owner i x) (.forallE t b)) ∧
        asks pg U rec Γ l t := by
  rw [combined]
  refine and_congr_left' (exists_congr fun _ => through_iff ?_)
  intro k v a b
  unfold earlier asks Check.projGuard
  by_cases hk : vs.length ≤ k <;> cases b.hasLooseBVar 0 <;>
    cases Check.neverPropB pg l <;> simp [hk]


/-- The permission carried by a domain. A single level comparison
has to work at every specialization of the two universes together. -/
def Allowed (E : Env) (eqs : Equation → Prop) (safety : DefinitionSafety)
    (Γ : List LocalDecl) (l : VLevel) (a : Expr) :=
  ∃ f, ProjectionSupport.allowed l f = true ∧ Instances E eqs safety Γ a a (.sort f)

variable {E : Env} {eqs : Equation → Prop} {safety : DefinitionSafety} {Γ : List LocalDecl}
    {r : Check.StructRec} {ls : List VLevel} {params indices : List Expr}

theorem allowed_iff {l : VLevel} :
    Allowed E eqs safety Γ l a ↔
      ∃ f, Pointwise l f ∧ Instances E eqs safety Γ a a (.sort f) := by
  simp only [Allowed, ProjectionSupport.allowed_iff]

/-- Selection licenses the projection of two equal receivers. The
indices are used in typing the receiver. Only the parameters and
earlier projections are consumed by the constructor. -/
theorem project (record : Check.structRec? E owner = some r)
    (field : n < r.nF) (np : params.length = r.nP) (ni : indices.length = r.nI)
    (ti : ls.length = r.indU) (ci : ls.length = r.ctorU)
    (ctorScope : r.ctorTy.LevelWF r.ctorU)
    (typed : Instances E eqs safety Γ
      ((Expr.const owner ls).appN (params ++ indices))
      ((Expr.const owner ls).appN (params ++ indices)) (.sort (r.lT.inst ls)))
    (obj : Instances E eqs safety Γ x y ((Expr.const owner ls).appN (params ++ indices)))
    (sel : Reads (Allowed E eqs safety Γ (r.lT.inst ls)) owner x params n
      (r.ctorTy.instL ls) t) :
    Instances E eqs safety Γ (.proj owner n x) (.proj owner n y) t := by
  obtain ⟨_, _, _, _, _, lookup, ctor, arity, width⟩ := Check.structRec?_sound record
  obtain ⟨⟨b, through⟩, seen⟩ := combined.mp sel
  obtain ⟨f, point, sorted⟩ := allowed_iff.mp seen
  rw [np] at through
  obtain ⟨ts, ds, bs, steps, dsLength, bsLength, start, head, next, prior, last⟩ := through.entries
  have len : (params ++ (List.range n).map fun i => Expr.proj owner i x).length = r.nP + n := by
    rw [List.length_append, List.length_map, List.length_range, np]
  rw [len] at steps dsLength bsLength last
  rw [len] at head next prior
  refine Instances.project (vT := r.lT) lookup ctor (.literal arity) (fun impossible => ?_)
    width field np ni ti ci ctorScope typed obj steps dsLength bsLength start
    (fun k => head k.val k.isLt) (fun k => next k.val k.isLt) ?_ last sorted point
  · rw [Expr.arity?_literal arity] at impossible
    contradiction
  · intro k after _ used
    have guard := prior k.val k.isLt
    rw [Nat.zero_add] at guard
    exact allowed_iff.mp (guard after used)

end Mettapedia.Languages.Lean.Spec.ProjectionWalk
