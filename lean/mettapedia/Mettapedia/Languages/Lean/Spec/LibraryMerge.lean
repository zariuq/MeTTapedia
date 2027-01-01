module

public import Mettapedia.Languages.Lean.Spec.EnvironmentViews
public import Mettapedia.Languages.Lean.Spec.BodyTransport

/-!
# Combining independent extensions of a typed environment

Two contributors may start at one library and use dependencies
introduced within their own work. They must agree on the edition
and admission policy. Each name newly occupied by one contributor
must still be free for that contributor in the other library. The
quotient initialization bit has the same freshness requirement.

The result operates on the declaration judgment itself. It includes
arbitrary mutual and nested groups and preserves their equations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.LibraryMerge

open _root_.Lean (Name DefinitionSafety)
open Block

abbrev State := Env × (Equation → Prop)

def union (a b : Env) : Env where
  lookup n := (a.lookup n).orElse fun _ => b.lookup n
  quotInit := a.quotInit || b.quotInit

def combine (a b : State) : State :=
  (union a.1 b.1,fun e => a.2 e ∨ b.2 e)

/-- Only writes since the common ancestor count here. Two requests
to install the very same new declaration still conflict. -/
structure Separate (base left right : Env) : Prop where
  names : ∀ ⦃n c⦄, base.lookup n = none → left.lookup n = some c → right.lookup n = none
  quotient : base.quotInit = false → left.quotInit = true → right.quotInit = false

variable {E A B C : Env} {x y z other : State} {ext : Bool} {pg : ProjGuardPolicy} {p : AxiomPolicy}

theorem Separate.symm (h : Separate E A B) : Separate E B A where
  names := by
    intro n c free live
    cases pos : A.lookup n with
    | none => rfl
    | some a => cases live.symm.trans (h.names free pos)
  quotient := by
    intro free set
    cases pos : A.quotInit with
    | false => rfl
    | true => cases set.symm.trans (h.quotient free pos)

theorem Separate.prefix (h : Separate E B C) (le : A.LE B) : Separate E A C :=
  ⟨fun ⦃_ _⦄ free used => h.names free (le.lookup used),fun free used => h.quotient free (le.quotInit used)⟩

theorem Separate.remaining (h : Separate E B C) (le : E.LE A) : Separate A B C where
  names := by
    intro n c free used
    cases base : E.lookup n with
    | none => exact h.names base used
    | some b => cases (le.lookup base).symm.trans free
  quotient := by
    intro free used
    cases base : E.quotInit with
    | false => exact h.quotient base used
    | true => cases (le.quotInit base).symm.trans free

theorem le_union (a b : Env) : a.LE (union a b) where
  lookup := by intro n c used; simp [union,used]
  quotInit := by intro set; simp [union,set]

private theorem by_parts {a b : Env} (look : a.lookup = b.lookup)
    (flag : a.quotInit = b.quotInit) : a = b := by
  cases a; cases b
  cases look; cases flag; rfl

theorem same (le : A.LE B) : union A B = B := by
  have look : (union A B).lookup = B.lookup := by
    funext n
    cases a : A.lookup n with
    | none => simp [union,a]
    | some c => exact ((le_union A B).lookup a).trans (le.lookup a).symm
  have flag : (union A B).quotInit = B.quotInit := by
    cases a : A.quotInit with
    | false => simp [union,a]
    | true => exact ((le_union A B).quotInit a).trans (le.quotInit a).symm
  exact by_parts look flag

theorem commutes (left : E.LE A) (right : E.LE B) (h : Separate E A B) :
    union A B = union B A := by
  have look : (union A B).lookup = (union B A).lookup := by
    funext n
    cases base : E.lookup n with
    | some c =>
      exact ((le_union A B).lookup (left.lookup base)).trans
        ((le_union B A).lookup (right.lookup base)).symm
    | none =>
      cases a : A.lookup n with
      | none => cases b : B.lookup n <;> simp [union,a,b]
      | some c => simp [union,a,h.names base a]
  exact by_parts look (Bool.or_comm A.quotInit B.quotInit)

theorem singleton (A B : Env) (c : ConstInfo) :
    union (A.extend c) B = (union A B).extend c := by
  refine by_parts ?_ rfl
  funext n
  by_cases eq : n = c.name <;> simp [union,Env.extend,eq]

theorem block (A B : Env) (cs : List ConstInfo) :
    union (cs.foldl Env.extend A) B = cs.foldl Env.extend (union A B) := by
  induction cs generalizing A with
  | nil => rfl
  | cons c cs ih => rw [List.foldl_cons,List.foldl_cons,ih,singleton]

theorem block_le (A B : Env) (cs : List ConstInfo) :
    (cs.foldl Env.extend A).LE (cs.foldl Env.extend (union A B)) := by
  rw [← block]
  exact le_union _ _

theorem quotient (A B : Env) : union A.addQuot B = (union A B).addQuot :=
  by
    have look := congrArg Env.lookup (block A B quotInfos)
    exact by_parts look rfl

theorem Separate.fresh {n : Name} {c : ConstInfo} (h : Separate E A B)
    (free : E.lookup n = none) (used : A.lookup n = some c) :
    (union E B).lookup n = none := by simp [union,free,h.names free used]

theorem Separate.fresh_block {cs : List ConstInfo}
    (h : Separate E (cs.foldl Env.extend E) B)
    (free : ∀ c ∈ cs, E.lookup c.name = none) (distinct : (cs.map ConstInfo.name).Nodup) :
    ∀ c ∈ cs, (union E B).lookup c.name = none :=
  fun _ m => h.fresh (free _ m) (Env.lookup_foldl_extend_of_mem distinct m)


theorem Separate.fresh_one {c : ConstInfo} (h : Separate E (E.extend c) B)
    (free : E.lookup c.name = none) : (union E B).lookup c.name = none :=
  h.fresh free (Env.lookup_extend_self _ _)

private theorem or_swap (x y z : Prop) : ((x ∨ y) ∨ z) ↔ ((x ∨ z) ∨ y) := by
  rw [or_assoc,or_assoc,(show y ∨ z ↔ z ∨ y from or_comm)]

/-- Every declaration step has a step over a disjoint additional
context. During a mutual definition its own whole block must be
available, and during formation only the new type headers are used. -/
theorem one (step : TypedDeclStep ext pg p x y) (clear : Separate x.1 y.1 other.1) :
    TypedDeclStep ext pg p (combine x other) (combine y other) := by
  obtain ⟨env,laws⟩ := other
  cases step with
  | @addAxiom E eqs n U a unsafeFlag u free allow standard scope type =>
    simp only [combine,singleton]
    have more := le_union E env
    exact .addAxiom n U a unsafeFlag u
      (Separate.fresh_one (c := .axiomInfo n U a unsafeFlag) clear free)
      allow (fun flag => StdAxiomCanonical.mono more (standard flag)) scope
      (type.envMono more.lookup fun _ h => .inl h)
  | @addDef E eqs n U a b s u free permit safe allow aScope bScope type value =>
    simp only [combine,singleton]
    have more := le_union E env
    exact .addDef n U a b s u (Separate.fresh_one (c := .defnInfo n U a b s) clear free)
      permit safe allow aScope bScope (type.envMono more.lookup fun _ h => .inl h)
      (value.envMono more.lookup fun _ h => .inl h)
  | @addThm E eqs n U a b u free permit aScope bScope type prop value =>
    simp only [combine,singleton]
    have more := le_union E env
    exact .addThm n U a b u (Separate.fresh_one (c := .thmInfo n U a b) clear free)
      permit aScope bScope (type.envMono more.lookup fun _ h => .inl h) prop
      (value.envMono more.lookup fun _ h => .inl h)
  | @addOpaque E eqs n U a b risk u free permit allow scope type value =>
    simp only [combine,singleton]
    have more := le_union E env
    exact .addOpaque n U a b risk u (Separate.fresh_one (c := .opaqueInfo n U a b risk) clear free)
      permit allow scope (type.envMono more.lookup fun _ h => .inl h)
      (value.envMono more.lookup fun _ h => .inl h)
  | @addMutual E eqs U s ds nonempty unsafeMode allowed permit free distinct aScope bScope closed type value =>
    simp only [combine,block]
    exact .addMutual U s ds nonempty unsafeMode allowed permit
      (Separate.fresh_block clear free distinct) distinct aScope bScope closed
      (fun d m => (type d m).envMono (le_union E env).lookup fun _ h => .inl h)
      (fun d m => IntroducedAt.envMono (block_le E env _).lookup (fun _ h => .inl h) (value d m))
  | @addQuot E eqs start eq free =>
    have fresh : ∀ c ∈ quotInfos, (union E env).lookup c.name = none :=
      fun c m => Separate.fresh (A := E.addQuot) clear (free c m) (E.addQuot_lookup_quot m)
    have flag : env.quotInit = false := clear.quotient start rfl
    have swap : (fun df => (eqs df ∨ df = quotEqn) ∨ laws df) =
        (fun df => (eqs df ∨ laws df) ∨ df = quotEqn) := funext fun _ => propext (or_swap ..)
    simp only [combine,quotient,swap]
    exact .addQuot (by simp [union,start,flag]) (EqInstalled.mono (le_union E env) eq) fresh
  | @addInductive E eqs risk d allow permit free distinct wf layout =>
    have swap : (fun df => (eqs df ∨ df ∈ blockEqns d risk) ∨ laws df) =
        (fun df => (eqs df ∨ laws df) ∨ df ∈ blockEqns d risk) := funext fun _ => propext (or_swap ..)
    simp only [combine,block,swap]
    have more := le_union E env
    refine .addInductive risk d allow permit (Separate.fresh_block clear free distinct) distinct
      (Block.WF.mono ?_ ?_ ?_ wf) (Block.LaidOut.mono ?_ layout)
    · exact fun _ _ _ _ _ h => h.envMono more.lookup (fun _ m => .inl m)
    · exact fun _ h => h.mono more (fun _ m => .inl m)
    · exact fun _ _ _ _ _ h => h.envMono (block_le E env _).lookup (fun _ m => .inl m)
    · exact fun _ h => h.mono more (fun _ m => .inl m)


/-- The extra library may have grown while the worker was running.
The original order of the worker's own steps is preserved. -/
theorem frame (checked : TypedEnvExt ext pg p x y) (clear : Separate x.1 y.1 other.1) :
    TypedEnvExt ext pg p (combine x other) (combine y other) := by
  induction checked with
  | refl => exact .refl _
  | step earlier step ih =>
    exact .step (ih (clear.prefix step.le)) (one step (clear.remaining earlier.le))

theorem shared_base (checked : TypedEnvExt ext pg p x y) : combine x y = y := by
  refine Prod.ext (same checked.le) ?_
  exact funext fun _ => propext ⟨fun h => h.elim checked.eqs_mono id, Or.inr⟩

theorem rebase (checked : TypedEnvExt ext pg p x y)
    (current : TypedEnvExt ext pg p x z) (clear : Separate x.1 y.1 z.1) :
    TypedEnvExt ext pg p z (combine y z) := by
  have kept := frame checked (other := z) clear
  rwa [shared_base current] at kept

theorem equal (a : TypedEnvExt ext pg p x y)
    (b : TypedEnvExt ext pg p x z) (clear : Separate x.1 y.1 z.1) :
    combine y z = combine z y :=
  Prod.ext (commutes a.le b.le clear) (funext fun _ => propext or_comm)

/-- Either worker can land first. The final environment contains all
the original declarations and exactly the union of the equation sets. -/
theorem diamond (a : TypedEnvExt ext pg p x y)
    (b : TypedEnvExt ext pg p x z) (clear : Separate x.1 y.1 z.1) :
    TypedEnvExt ext pg p y (combine y z) ∧ TypedEnvExt ext pg p z (combine y z) ∧
    TypedEnvExt ext pg p x (combine y z) := by
  have ba := rebase a b clear
  exact ⟨by rw [equal a b clear]; exact rebase b a clear.symm,ba,b.trans ba⟩

theorem single_name {a b : ConstInfo} (left : E.lookup a.name = none) :
    Separate E (E.extend a) (E.extend b) ↔ a.name ≠ b.name := by
  constructor
  · intro sep eq
    have used := sep.names left (Env.lookup_extend_self E a)
    rw [eq, Env.lookup_extend_self] at used
    cases used
  · intro diff
    constructor
    · intro n c free used
      by_cases eq : n = a.name
      · rw [Env.lookup_extend_ne _ _ (fun h => diff (eq.symm.trans h))]
        exact free
      · rw [Env.lookup_extend_ne _ _ eq,free] at used
        cases used
    · intro before _
      exact before

theorem quotient_twice (free : E.quotInit = false) :
    ¬ Separate E E.addQuot E.addQuot :=
  fun both => Bool.noConfusion (both.quotient free rfl)


variable {xs ys : List State}

theorem Separate.together (h : Separate E A B) (k : Separate E A C) :
    Separate E A (union B C) where
  names := by
    intro n c free used
    simp [union,h.names free used,k.names free used]
  quotient := by
    intro free set
    simp [union,h.quotient free set,k.quotient free set]

theorem associate (a b c : State) :
    combine a (combine b c) = combine (combine a b) c := by
  refine Prod.ext (by_parts ?_ (Bool.or_assoc ..).symm)
    (funext fun _ => propext or_assoc.symm)
  funext n
  cases h : a.1.lookup n <;> simp [combine,union,h]

/-- Endpoints of complete developments from the common base.
Independence is between developments, not between their steps. -/
structure Independent (ext : Bool) (pg : ProjGuardPolicy) (p : AxiomPolicy)
    (base : State) (xs : List State) : Prop where
  checked : ∀ a ∈ xs, TypedEnvExt ext pg p base a
  disjoint : xs.Pairwise (fun a b => Separate base.1 a.1 b.1)

theorem Independent.tail (workers : Independent ext pg p x (y::xs)) :
    Independent ext pg p x xs :=
  ⟨fun _ m => workers.checked _ (List.mem_cons_of_mem _ m),
    (List.pairwise_cons.mp workers.disjoint).2⟩

theorem Independent.permute (workers : Independent ext pg p x xs) (order : xs.Perm ys) :
    Independent ext pg p x ys :=
  ⟨fun _ m => workers.checked _ (order.mem_iff.mpr m),
    workers.disjoint.perm order (fun {_ _} sep => sep.symm)⟩

def collect (base : State) (xs : List State) := xs.foldr combine base

theorem apart (clear : ∀ z ∈ xs, Separate x.1 y.1 z.1) :
    Separate x.1 y.1 (collect x xs).1 := by
  induction xs with
  | nil => exact ⟨fun ⦃_ _⦄ h _ => h,fun h _ => h⟩
  | cons a xs ih =>
    exact (clear a List.mem_cons_self).together (ih (fun _ m => clear _ (List.mem_cons_of_mem _ m)))

/-- Each prefix can be published after all the workers to its right.
In particular the entire accumulated library is admitted. -/
theorem publish (workers : Independent ext pg p x xs) :
    TypedEnvExt ext pg p x (collect x xs) := by
  induction xs with
  | nil => exact .refl _
  | cons a xs ih =>
    have right := ih workers.tail
    exact right.trans (rebase (workers.checked a List.mem_cons_self) right
      (apart (List.pairwise_cons.mp workers.disjoint).1))

theorem schedule (workers : Independent ext pg p x xs) (order : xs.Perm ys) :
    collect x xs = collect x ys := by
  induction order with
  | nil => rfl
  | cons a _ ih => exact congrArg (combine a) (ih workers.tail)
  | swap a b xs =>
    have clear := (List.pairwise_cons.mp workers.disjoint).1 a List.mem_cons_self
    have swap := equal (workers.checked b List.mem_cons_self)
      (workers.tail.checked a List.mem_cons_self) clear
    simp only [collect,List.foldr_cons,associate,swap]
  | trans left _ ih ik => exact (ih workers).trans (ik (workers.permute left))

/-- A worker can take the last position, including after any ordering
of its peers, and its own ordered history still fits. -/
theorem finish (workers : Independent ext pg p x (y::xs)) (order : xs.Perm ys) :
    TypedEnvExt ext pg p (collect x ys) (collect x (y::xs)) := by
  rw [← schedule workers.tail order]
  exact rebase (workers.checked y List.mem_cons_self) (publish workers.tail)
    (apart (List.pairwise_cons.mp workers.disjoint).1)


theorem unused (x : State) (xs : List State) (n : Name) :
    (collect x xs).1.lookup n = none ↔
      x.1.lookup n = none ∧ ∀ s ∈ xs, s.1.lookup n = none := by
  induction xs with
  | nil => simp [collect]
  | cons s xs ih =>
    change (s.1.lookup n).orElse (fun _ => (collect x xs).1.lookup n) = none ↔ _
    cases h : s.1.lookup n <;> simp [h,ih]

theorem uninitialized (x : State) (xs : List State) :
    (collect x xs).1.quotInit = false ↔
      x.1.quotInit = false ∧ ∀ s ∈ xs, s.1.quotInit = false := by
  induction xs with
  | nil => simp [collect]
  | cons s xs ih =>
    change (s.1.quotInit || (collect x xs).1.quotInit) = false ↔ _
    cases h : s.1.quotInit <;> simp [h,ih]

theorem equation (x : State) (xs : List State) (df : Equation) :
    (collect x xs).2 df ↔ x.2 df ∨ ∃ s ∈ xs, s.2 df := by
  induction xs with
  | nil => simp [collect]
  | cons s xs ih =>
    change s.2 df ∨ (collect x xs).2 df ↔ _
    rw [ih]
    simp [or_left_comm]

/-- Every input record can be read unchanged after collection.
The proof puts its author first, then uses order independence. -/
theorem included (workers : Independent ext pg p x xs) (m : y ∈ xs) :
    y.1.LE (collect x xs).1 := by
  obtain ⟨before,after,rfl⟩ := List.append_of_mem m
  rw [schedule workers List.perm_middle]
  exact le_union _ _

theorem read (workers : Independent ext pg p x xs) (n : Name) (c : ConstInfo) :
    (collect x xs).1.lookup n = some c ↔
      x.1.lookup n = some c ∨ ∃ s ∈ xs, s.1.lookup n = some c := by
  constructor
  · intro hit
    induction xs with
    | nil => exact .inl hit
    | cons s xs ih =>
      change (s.1.lookup n).orElse (fun _ => (collect x xs).1.lookup n) = some c at hit
      cases h : s.1.lookup n with
      | none =>
        rw [h] at hit
        exact (ih workers.tail hit).imp_right (by
          rintro ⟨a,m,seen⟩; exact ⟨a,List.mem_cons_of_mem _ m,seen⟩)
      | some a =>
        rw [h] at hit
        exact .inr ⟨_,List.mem_cons_self,h.trans hit⟩
  · rintro (base | ⟨s,m,seen⟩)
    · exact (publish workers).le.lookup base
    · exact (included workers m).lookup seen

end Mettapedia.Languages.Lean.Spec.LibraryMerge
