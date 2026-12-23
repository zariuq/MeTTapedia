module

public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Definitions
public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.TermValues

/-!
# Terms with binders for the expressions of a table

A term of MM0 becomes an operation with binders: a regular argument that may depend on bound arguments is
written below binders for them, and the bound arguments themselves disappear. `tableSignature` is this binding
signature for any table of terms. Regular variables of a context become names; a name takes the bound variables
that it may depend on as arguments.

`represented`: **every typed expression has a term with the same value**, and the term uses primitive
operations only. This holds of all expressions that MM0 admits, also of those that have no literal form with
binders: an application that gives one variable at two bound places, or an argument that mentions a variable at
a bound place on which it may not depend.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
open Mettapedia.Languages.MM0.Kernel
open Mettapedia.Languages.MM0.Kernel.Preterm (applyArgs HasType FitsBinder SymbolsWithin)
open Mettapedia.Languages.MM0.GSLTPresentation
  (boundPositions regularPositions boundDeps mem_boundPositions_iff mem_regularPositions_iff mem_boundDeps_iff
    boundPositions_nodup regularPositions_nodup)
open Mettapedia.OSLF.Binding

/-! ## The operations of a table -/

/-- The bound variables that the variable at position `u` takes as arguments. -/
def scopeOf (ctx : Context) (u : Nat) : List Nat := match ctx[u]? with
  | some (.regular _ deps) => boundDeps ctx deps
  | _ => []

theorem scopeOf_regular {ctx : Context} {u s : Nat} {deps : Finset Nat}
    (known : ctx[u]? = some (.regular s deps)) : scopeOf ctx u = boundDeps ctx deps := by simp [scopeOf, known]

theorem scopeOf_bound {ctx : Context} {u s : Nat} (known : ctx[u]? = some (.bound s)) : scopeOf ctx u = [] := by
  simp [scopeOf, known]

theorem scopeOf_nodup (ctx : Context) (u : Nat) : (scopeOf ctx u).Nodup := by
  unfold scopeOf
  split
  · exact (boundPositions_nodup ctx).filter _
  · exact List.nodup_nil

theorem scopeOf_eq_needs {ctx : Context} {u : Nat} (h : u ∈ regularPositions ctx) : scopeOf ctx u = needs ctx u := by
  obtain ⟨s, deps, known⟩ := (mem_regularPositions_iff _ _).mp h
  rw [scopeOf_regular known, needs_regular known]

/-- What stands in a scope is a bound variable. -/
theorem bound_of_scope {ctx : Context} {u y : Nat} (h : y ∈ scopeOf ctx u) :
    ctx[y]? = some (.bound (sortAt ctx y)) := by
  unfold scopeOf at h
  split at h
  · obtain ⟨⟨s, known⟩, _⟩ := (mem_boundDeps_iff _ _ _).mp h
    rw [known, sortAt_of known]
    rfl
  · simp at h

/-- A variable as an argument: the sorts of the variables that it takes, and its own sort. -/
def argumentArity (ctx : Context) (u : Nat) : List Nat × Nat := ((scopeOf ctx u).map (sortAt ctx), sortAt ctx u)

/-- A term of the table with result sort `s`. -/
structure Operation (signature : TermSignature) (s : Nat) where
  symbol : Nat
  declaration : TermDecl
  known : signature symbol = some declaration
  result : declaration.resultSort = s

/-- **The binding signature of a table of terms.** -/
abbrev tableSignature (signature : TermSignature) : Signature where
  Srt := Nat
  Op := Operation signature
  arity o := (regularPositions o.declaration.arguments).map (argumentArity o.declaration.arguments)

/-- Terms over the operations of a table and names. -/
abbrev TableTerm (signature : TermSignature) {W : Type} (e : W → List Nat × Nat) (Γ : List Nat) (s : Nat) : Type :=
  Term (ContextualFamily.signature (tableSignature signature) e) Γ s

/-- Values for names. -/
abbrev Names (W : Type) := W → List Value → Value

/-! ## Stacks for the variables of a binder -/

/-- A stack with values for the variables `ys`. -/
def stackOf : List Nat → (Nat → Value) → Stack
  | [], _ => []
  | y :: ys, vs => (y, vs 0) :: stackOf ys fun j => vs (j + 1)

@[simp] theorem keys_stackOf (ys : List Nat) (vs : Nat → Value) : keys (stackOf ys vs) = ys := by
  induction ys generalizing vs with
  | nil => rfl
  | cons y ys ih => simp [stackOf, ih]

theorem stackOf_congr {ys : List Nat} {vs vs' : Nat → Value} (same : ∀ j < ys.length, vs j = vs' j) :
    stackOf ys vs = stackOf ys vs' := by
  induction ys generalizing vs vs' with
  | nil => rfl
  | cons y ys ih =>
    rw [stackOf, stackOf, same 0 (by simp), ih fun j hj => same (j + 1) (by simpa using hj)]

theorem lookup_stackOf {ys : List Nat} (nodup : ys.Nodup) (vs : Nat → Value) {j : Nat} (h : j < ys.length) :
    lookup (ys.getD j 0) (stackOf ys vs) = vs j := by
  induction ys generalizing vs j with
  | nil => simp at h
  | cons y ys ih =>
    rw [List.nodup_cons] at nodup
    cases j with
    | zero => simp [stackOf, lookup_cons]
    | succ j =>
      have hj : j < ys.length := by simpa using h
      have ne : ys.getD j 0 ≠ y := by
        intro same
        refine nodup.1 (same ▸ ?_)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
        exact List.getElem_mem hj
      rw [stackOf, List.getD_cons_succ, lookup_cons, ite_eq_right ne, ih nodup.2 _ hj]

theorem stackOf_lookup {ys : List Nat} (nodup : ys.Nodup) (vs : Nat → Value) :
    (stackOf ys fun j => lookup (ys.getD j 0) (stackOf ys vs)) = stackOf ys vs :=
  stackOf_congr fun _ h => lookup_stackOf nodup vs h

theorem opened_eq (ds : List Nat) (n : Nat) : opened ds n = stackOf ds fun j => level (n + j) := by
  have shifted : ∀ (ds : List Nat) (k : Nat) (f : Nat → Value),
      ((ds.zipIdx k).map fun p => (p.1, f p.2)) = stackOf ds fun j => f (k + j) := by
    intro ds
    induction ds with
    | nil => intros; rfl
    | cons y ys ih =>
      intro k f
      simp only [List.zipIdx_cons, List.map_cons, stackOf, ih (k + 1) f, Nat.add_zero]
      exact congrArg _ (stackOf_congr fun j _ => congrArg f (by omega))
  exact (shifted ds 0 fun j => level (n + j)).trans (stackOf_congr fun j _ => by rw [Nat.zero_add])

/-! ## The value of an operation -/

/-- The arguments of an operation as arguments of the declared term: a regular one is read below its binders, a
bound one is looked up. -/
def argumentClosures (arguments : Context) (gs : List ((Nat → Value) → Value)) (u : Nat) : Closure :=
  if u ∈ regularPositions arguments then fun M =>
    gs.getD ((regularPositions arguments).idxOf u) (fun _ => junk) fun j => lookup ((scopeOf arguments u).getD j 0) M
  else lookup u

/-- What the operations of a table make of the values of their arguments. -/
def tableAlgebra {signature : TermSignature} (S : Nat → (Nat → Closure) → Value) :
    Algebra (tableSignature signature) :=
  fun o gs => S o.symbol (argumentClosures o.declaration.arguments gs)

theorem argumentClosures_map {arguments : Context} (c : Nat → (Nat → Value) → Value) {u : Nat}
    (h : u ∈ regularPositions arguments) (M : Stack) :
    argumentClosures arguments ((regularPositions arguments).map c) u M =
      c u fun j => lookup ((scopeOf arguments u).getD j 0) M := by
  have inside := List.idxOf_lt_length_of_mem h
  rw [argumentClosures, ite_eq_left h, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem inside, List.getElem_idxOf, Option.map_some, Option.getD_some]

/-- The terms of a table that have no definition. -/
def primitives (signature : TermSignature) (defs : List (Nat × Definition.Body)) : TermSignature := fun f =>
  if (defs.lookup f).isNone then signature f else none

theorem primitives_iff {signature : TermSignature} {defs : List (Nat × Definition.Body)} {f : Nat} {d : TermDecl} :
    primitives signature defs f = some d ↔ defs.lookup f = none ∧ signature f = some d := by
  simp [primitives, Option.isNone_iff_eq_none]

/-! ## Values that terms have -/

section
variable {W : Type} (e : W → List Nat × Nat) (signature : TermSignature) (defs : List (Nat × Definition.Body))

/-- The value, given for all names and all variables of `Γ`, of a term with primitive operations. -/
def Represented (Γ : List Nat) (s : Nat) (c : Names W → Valuation Γ → Value) : Prop :=
  ∃ t : TableTerm (primitives signature defs) e Γ s, ∀ names ν,
    value (withNames (tableAlgebra (symbolValue signature defs)) names) t ν = c names ν

/-- A stack whose entries depend on the names and on the variables of `Γ`. -/
abbrev Entries (W : Type) (Γ : List Nat) := List (Nat × (Names W → Valuation Γ → Value))

/-- Every bound variable of `ctx` on the stack stands for a term of its sort. -/
def Entries.Good (ctx : Context) {Γ : List Nat} (M : Entries W Γ) : Prop :=
  ∀ p ∈ M, p.1 < ctx.length → ∃ s, ctx[p.1]? = some (.bound s) ∧ Represented e signature defs Γ s p.2

/-- The variable at position `x` stands for a term, for every stack of terms and in every larger context. -/
def GoodClosure (ctx : Context) (x s : Nat) (Γ : List Nat) (c : Names W → Valuation Γ → Closure) : Prop :=
  ∀ (Δ : List Nat) (ρ : (s : Nat) → Var Γ s → Var Δ s) (M : Entries W Δ), M.Good e signature defs ctx →
    (∀ y ∈ needs ctx x, y ∈ M.map Prod.fst) →
      Represented e signature defs Δ s fun names ν =>
        c names (fun s v => ν s (ρ s v)) (M.map fun p => (p.1, p.2 names ν))

/-- The value of the term `f` applied to arguments that stand for terms is the value of a term. -/
def GoodSymbol (f : Nat) : Prop := ∀ d, signature f = some d → ∀ (Γ : List Nat)
  (cs : Names W → Valuation Γ → Nat → Closure),
    (∀ u b, d.arguments[u]? = some b →
      GoodClosure e signature defs d.arguments u b.sort Γ fun names ν => cs names ν u) →
      Represented e signature defs Γ d.resultSort fun names ν => symbolValue signature defs f (cs names ν)
end

section
variable {W : Type} {e : W → List Nat × Nat} {signature : TermSignature} {defs : List (Nat × Definition.Body)}
  {Γ Δ : List Nat}

theorem Represented.variable {s : Nat} (v : Var Γ s) : Represented e signature defs Γ s fun _ ν => ν s v :=
  ⟨.var v, fun _ _ => rfl⟩

theorem Represented.rename {s : Nat} {c : Names W → Valuation Γ → Value} (ρ : (s : Nat) → Var Γ s → Var Δ s)
    (h : Represented e signature defs Γ s c) :
    Represented e signature defs Δ s fun names ν => c names fun s v => ν s (ρ s v) := by
  obtain ⟨t, ht⟩ := h
  refine ⟨Mettapedia.OSLF.Binding.rename (S := ContextualFamily.signature (tableSignature _) e) ρ t, fun names ν => ?_⟩
  rw [value_rename, ht]

theorem Entries.Good.along {ctx : Context} {M : Entries W Γ} (h : M.Good e signature defs ctx)
    (ρ : (s : Nat) → Var Γ s → Var Δ s) :
    Entries.Good e signature defs ctx
      (M.map fun p => (p.1, fun names (ν : Valuation Δ) => p.2 names fun s v => ν s (ρ s v))) := by
  intro p hp inside
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨s, known, stands⟩ := h q hq inside
  exact ⟨s, known, stands.rename ρ⟩

theorem GoodClosure.along {ctx : Context} {x s : Nat} {c : Names W → Valuation Γ → Closure}
    (h : GoodClosure e signature defs ctx x s Γ c) (ρ : (s : Nat) → Var Γ s → Var Δ s) :
    GoodClosure e signature defs ctx x s Δ fun names ν => c names fun s v => ν s (ρ s v) :=
  fun Θ ρ' M good inside => h Θ (fun s v => ρ' s (ρ s v)) M good inside

/-- A variable on the stack stands for a term. -/
theorem Entries.Good.at {ctx : Context} {M : Entries W Γ} (h : M.Good e signature defs ctx) {x s : Nat}
    (known : ctx[x]? = some (.bound s)) (inside : x ∈ M.map Prod.fst) :
    Represented e signature defs Γ s fun names ν => lookup x (M.map fun p => (p.1, p.2 names ν)) := by
  induction M with
  | nil => simp at inside
  | cons p M ih =>
    by_cases same : x = p.1
    · obtain ⟨s', known', t, ht⟩ := h p (List.mem_cons_self ..) (same ▸ (List.getElem?_eq_some_iff.mp known).1)
      obtain rfl : s = s' := by simpa [← same, known] using known'
      exact ⟨t, fun names ν => (ht names ν).trans
        ((lookup_cons x (p.1, p.2 names ν) _).trans (ite_eq_left same)).symm⟩
    · obtain ⟨t, ht⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) (by simpa [same] using inside)
      exact ⟨t, fun names ν => (ht names ν).trans
        ((lookup_cons x (p.1, p.2 names ν) _).trans (ite_eq_right same)).symm⟩

/-! ## Expressions -/

/-- **An expression whose terms are good stands for a term.** -/
theorem represented_eval {ctx : Context} {X : List Nat} {g : Preterm} (within : Scoped signature ctx X g)
    (symbols : SymbolsWithin (GoodSymbol e signature defs) g) :
    ∀ {s : Nat}, HasType signature ctx g [] s → ∀ (Γ : List Nat) (κ : Names W → Valuation Γ → Nat → Closure)
      (L : Entries W Γ),
      (∀ x b, ctx[x]? = some b → GoodClosure e signature defs ctx x b.sort Γ fun names ν => κ names ν x) →
      L.Good e signature defs ctx → (∀ y ∈ X, y ∈ L.map Prod.fst) →
      Represented e signature defs Γ s fun names ν =>
        eval (symbolValue signature defs) (κ names ν) g [] (L.map fun p => (p.1, p.2 names ν)) := by
  induction within with
  | @var X x b known inside =>
    intro s typed Γ κ L good goodL all
    obtain rfl := (typed.deterministic (.var known)).2
    exact good x b known Γ (fun _ v => v) L goodL fun y hy => all y (inside y hy)
  | @term X f d as known fits _ ih =>
    intro s typed Γ κ L good goodL all
    obtain rfl := (typed.deterministic (HasType.applyArgs (.term known) fits)).2
    rw [Preterm.symbolsWithin_applyArgs] at symbols
    obtain ⟨t, ht⟩ := symbols.1 d known Γ
      (fun names ν => closures (symbolValue signature defs) (κ names ν) as (L.map fun p => (p.1, p.2 names ν)))
      fun u b hb Δ ρ M goodM insideM => by
        obtain ⟨a, ha, fit⟩ := forall₂_right fits hb
        let L' : Entries W Δ := M.filterMap (fun p => (namesOf as p.1).map fun x => (x, p.2)) ++
          L.map fun p => (p.1, fun names (ν : Valuation Δ) => p.2 names fun s v => ν s (ρ s v))
        have stack : ∀ names ν, (L'.map fun p => (p.1, p.2 names ν)) =
            enter (namesOf as) (M.map fun p => (p.1, p.2 names ν)) ++
              L.map fun p => (p.1, p.2 names fun s v => ν s (ρ s v)) := by
          intro names ν
          simp only [L', List.map_append, List.map_map, enter, List.map_filterMap, List.filterMap_map]
          refine congrArg₂ _ (congrArg (fun f => List.filterMap f M) (funext fun p => ?_)) rfl
          simp only [Function.comp_apply]
          cases namesOf as p.1 <;> rfl
        have goodL' : L'.Good e signature defs ctx := by
          intro p hp inside
          rcases List.mem_append.mp hp with hp | hp
          · obtain ⟨q, hq, image⟩ := List.mem_filterMap.mp hp
            obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp image
            obtain ⟨b, hb, fit⟩ := forall₂_left fits (namesOf_eq hz)
            obtain ⟨s, bound, stands⟩ := goodM q hq (List.getElem?_eq_some_iff.mp hb).1
            obtain rfl := Option.some.inj (hb.symm.trans bound)
            cases fit with
            | bound found => exact ⟨s, found, stands⟩
          · exact goodL.along ρ p hp inside
        have keysL' : L'.map Prod.fst = (M.map Prod.fst).filterMap (namesOf as) ++ L.map Prod.fst := by
          simp only [L', List.map_append, List.map_map, List.map_filterMap, List.filterMap_map]
          refine congrArg₂ _ (congrArg (fun f => List.filterMap f M) (funext fun p => ?_)) rfl
          simp only [Function.comp_apply]
          cases namesOf as p.1 <;> rfl
        have here : ∀ names ν, closures (symbolValue signature defs) (κ names fun s v => ν s (ρ s v)) as
            (L.map fun p => (p.1, p.2 names fun s v => ν s (ρ s v))) u (M.map fun p => (p.1, p.2 names ν)) =
            eval (symbolValue signature defs) (κ names fun s v => ν s (ρ s v)) a []
              (L'.map fun p => (p.1, p.2 names ν)) := fun names ν => by rw [closures_at ha, stack]
        have goal : Represented e signature defs Δ b.sort fun names ν =>
            eval (symbolValue signature defs) (κ names fun s v => ν s (ρ s v)) a []
              (L'.map fun p => (p.1, p.2 names ν)) := by
          cases fit with
          | @regular _ s deps typed =>
            refine ih u a s deps ha hb (symbols.2 a (List.mem_of_getElem? ha)) typed Δ
              (fun names ν => κ names fun s v => ν s (ρ s v)) L' (fun x b hx => (good x b hx).along ρ) goodL'
              fun y hy => ?_
            rw [keysL']
            rcases List.mem_append.mp hy with hy | hy
            · obtain ⟨v, hv, name⟩ := List.mem_filterMap.mp hy
              refine List.mem_append_left _ (List.mem_filterMap.mpr ⟨v, insideM v ?_, name⟩)
              rwa [needs_regular hb]
            · exact List.mem_append_right _ (all y hy)
          | @bound z s found =>
            refine good z (.bound s) found Δ ρ L' goodL' fun y hy => ?_
            rw [needs_bound found, List.mem_singleton] at hy
            rw [keysL', hy]
            refine List.mem_append_left _ (List.mem_filterMap.mpr ⟨u, insideM u ?_, ?_⟩)
            · rw [needs_bound hb, List.mem_singleton]
            · simp [namesOf, ha, nameOf]
        obtain ⟨t, ht⟩ := goal
        exact ⟨t, fun names ν => (ht names ν).trans (here names ν).symm⟩
    exact ⟨t, fun names ν => (ht names ν).trans (eval_spine f as _).symm⟩

/-! ## All terms of a table are good -/

/-- Arguments below their binders, from terms with given values. -/
theorem arguments_exist {signature : TermSignature} (A : Algebra (tableSignature signature))
    (arity : Nat → List Nat × Nat) (us : List Nat)
    (c : Nat → Names W → Valuation Γ → (Nat → Value) → Value)
    (each : ∀ u ∈ us, ∃ t : TableTerm signature e ((arity u).1 ++ Γ) (arity u).2, ∀ names ν vs,
      value (withNames A names) t (under (arity u).1 vs ν) = c u names ν vs) :
    ∃ xs : Args (ContextualFamily.signature (tableSignature signature) e) (us.map arity) Γ, ∀ names ν,
      values (withNames A names) xs ν = us.map fun u => c u names ν := by
  induction us with
  | nil => exact ⟨.nil, fun _ _ => rfl⟩
  | cons u us ih =>
    obtain ⟨t, ht⟩ := each u (List.mem_cons_self ..)
    obtain ⟨xs, hxs⟩ := ih fun v hv => each v (List.mem_cons_of_mem _ hv)
    exact ⟨.cons t xs, fun names ν => congrArg₂ List.cons (funext fun vs => ht names ν vs) (hxs names ν)⟩

/-- New variables for the variables `ys`, as entries of a stack. -/
def newEntries (W : Type) (srt : Nat → Nat) (Γ : List Nat) : (ys : List Nat) → Entries W (ys.map srt ++ Γ)
  | [] => []
  | y :: ys => (y, fun _ (ν : Valuation (srt y :: (ys.map srt ++ Γ))) => ν (srt y) .zero) ::
      (newEntries W srt Γ ys).map fun p =>
        (p.1, fun names (ν : Valuation (srt y :: (ys.map srt ++ Γ))) => p.2 names fun s v => ν s (.succ v))

theorem newEntries_under (srt : Nat → Nat) (names : Names W) (ν : Valuation Γ) :
    ∀ (ys : List Nat) (vs : Nat → Value),
      ((newEntries W srt Γ ys).map fun p => (p.1, p.2 names (under (ys.map srt) vs ν))) = stackOf ys vs
  | [], _ => rfl
  | y :: ys, vs => by
    simp only [newEntries, List.map_cons, List.map_map, stackOf, List.cons.injEq]
    exact ⟨rfl, newEntries_under srt names ν ys fun j => vs (j + 1)⟩

theorem newEntries_good {srt : Nat → Nat} {ctx : Context} : ∀ {ys : List Nat},
    (∀ y ∈ ys, ctx[y]? = some (.bound (srt y))) → (newEntries W srt Γ ys).Good e signature defs ctx
  | [], _ => fun _ h => by simp [newEntries] at h
  | y :: ys, bound => by
    intro p hp inside
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨srt y, bound y (List.mem_cons_self ..), .variable _⟩
    · exact (newEntries_good fun z hz => bound z (List.mem_cons_of_mem _ hz)).along
        (Δ := srt y :: (ys.map srt ++ Γ)) (fun _ v => .succ v) p hp inside

theorem newEntries_keys (srt : Nat → Nat) (names : Names W) (ν : Valuation Γ) (ys : List Nat) :
    (newEntries W srt Γ ys).map Prod.fst = ys := by
  have := (congrArg keys (newEntries_under srt names ν ys fun _ => junk)).trans (keys_stackOf ys _)
  rw [keys, List.map_map] at this
  exact this

/-- A primitive term is good: its value is the operation applied to the arguments. -/
theorem goodSymbol_primitive {f : Nat} (none : defs.lookup f = none) : GoodSymbol e signature defs f := by
  intro d known Γ cs good
  obtain ⟨xs, hxs⟩ := arguments_exist (e := e) (Γ := Γ)
    (signature := primitives signature defs) (tableAlgebra (symbolValue signature defs))
    (argumentArity d.arguments) (regularPositions d.arguments)
    (fun u names ν vs => cs names ν u (stackOf (scopeOf d.arguments u) vs)) fun u hu => by
      obtain ⟨s, deps, regular⟩ := (mem_regularPositions_iff _ _).mp hu
      obtain ⟨t, ht⟩ := good u _ regular ((scopeOf d.arguments u).map (sortAt d.arguments) ++ Γ)
        (fun _ v => weakenVar (S := tableSignature signature) ((scopeOf d.arguments u).map (sortAt d.arguments)) v)
        (newEntries W (sortAt d.arguments) Γ (scopeOf d.arguments u))
        (newEntries_good fun y hy => bound_of_scope hy) fun y hy => by
          rw [newEntries_keys _ (fun _ _ => junk) (fun _ _ => junk), scopeOf_eq_needs hu]
          exact hy
      have sorts : (argumentArity d.arguments u).2 = s := sortAt_of regular
      refine ⟨sorts ▸ t, fun names ν vs => ?_⟩
      have cast : ∀ {s' : Nat} (same : s' = s), value (withNames (d := e) (tableAlgebra (symbolValue signature defs)) names)
          (same ▸ t : TableTerm (primitives signature defs) e _ s') (under _ vs ν) =
          value (withNames (d := e) (tableAlgebra (symbolValue signature defs)) names) t (under _ vs ν) := by
        rintro _ rfl
        rfl
      refine (cast sorts).trans ((ht names _).trans ?_)
      have back : (fun s v => under ((scopeOf d.arguments u).map (sortAt d.arguments)) vs ν s
          (weakenVar (S := tableSignature signature) ((scopeOf d.arguments u).map (sortAt d.arguments)) v)) = ν :=
        funext fun s => funext fun v => under_weakenVar (S := tableSignature signature) ν _ vs s v
      refine (congrArg (fun μ => cs names μ u _) back).trans ?_
      exact congrArg (cs names ν u) (newEntries_under _ names ν _ vs)
  refine ⟨.op (.inl ⟨f, d, primitives_iff.mpr ⟨none, known⟩, rfl⟩) xs, fun names ν => ?_⟩
  show symbolValue signature defs f (argumentClosures d.arguments (values _ xs ν)) =
    symbolValue signature defs f (cs names ν)
  rw [hxs, symbolValue_primitive none, symbolValue_primitive none, argumentsOf_eq known]
  funext n
  refine congrArg (fun l => List.foldl Nameless.app (.symbol f) l) (List.map_congr_left fun u hu => ?_)
  refine congrArg (abstractions _) (congrFun ?_ _)
  rw [argumentClosures_map _ hu, opened_eq, ← scopeOf_eq_needs hu, stackOf_lookup (scopeOf_nodup _ _)]

/-- **Every term of a table is good.** -/
theorem goodSymbols (defined : Defined signature defs) : ∀ f, GoodSymbol e signature defs f := by
  refine layered_induction defined.layered fun f given => ?_
  cases found : defs.lookup f with
  | none => exact goodSymbol_primitive found
  | some body =>
    intro d known Γ cs good
    obtain ⟨d', known', typed, within⟩ := defined.body found
    obtain rfl := Option.some.inj (known.symm.trans known')
    obtain ⟨t, ht⟩ := represented_eval within (given body found) typed Γ
      (fun names ν => formals d.arguments (cs names ν)) [] (fun x b hx => by
        intro Δ ρ M goodM inside
        have below : ∀ {x b}, d.arguments[x]? = some b → (body.context d)[x]? = some b := fun h =>
          (context_left (List.getElem?_eq_some_iff.mp h).1).trans h
        by_cases hu : x < d.arguments.length
        · rw [context_left hu] at hx
          obtain ⟨t, ht⟩ := good x b hx Δ ρ M (fun p hp inside => by
              obtain ⟨s, bound, stands⟩ := goodM p hp (by simp [Definition.Body.context]; omega)
              exact ⟨s, by rwa [context_left inside] at bound, stands⟩) fun y hy => inside y (by
              rwa [Definition.Body.context, needs_append hu fun s deps h => defined.below known h])
          exact ⟨t, fun names ν => (ht names ν).trans
            (congrFun (ite_eq_left (c := x < d.arguments.length) hu).symm _)⟩
        · obtain ⟨s, rfl, _⟩ := context_right (Nat.le_of_not_lt hu) hx
          obtain ⟨t, ht⟩ := goodM.at hx (inside x (by simp [needs_bound hx]))
          exact ⟨t, fun names ν => (ht names ν).trans
            (congrFun (ite_eq_right (c := x < d.arguments.length) hu).symm _)⟩)
      (fun p hp => by simp at hp) (by simp)
    refine ⟨t, fun names ν => (ht names ν).trans ?_⟩
    show eval _ (formals d.arguments (cs names ν)) body.expression [] [] = symbolValue signature defs f (cs names ν)
    rw [symbolValue_defined defined.layered found, argumentsOf_eq known]
end

/-! ## Names -/

/-- The name of the regular variable at position `x` of `ctx`, applied to what its dependencies stand for. A bound
variable is looked up. -/
def reading (ctx : Context) (us : List Nat) (names : Names (Fin us.length)) (x : Nat) : Closure :=
  if h : x ∈ us ∧ x ∈ regularPositions ctx then
    fun L => names ⟨us.idxOf x, List.idxOf_lt_length_of_mem h.1⟩ ((scopeOf ctx x).map fun y => lookup y L)
  else lookup x

/-- The names for the variables `us` of a context. -/
abbrev nameArity (ctx : Context) (us : List Nat) (i : Fin us.length) : List Nat × Nat := argumentArity ctx us[i.val]

theorem reading_bound {ctx : Context} {us : List Nat} {names : Names (Fin us.length)} {x s : Nat}
    (known : ctx[x]? = some (.bound s)) : reading ctx us names x = lookup x := by
  refine dite_eq_right fun h => ?_
  obtain ⟨_, _, regular⟩ := (mem_regularPositions_iff _ _).mp h.2
  simp [known] at regular

theorem reading_regular {ctx : Context} {us : List Nat} (names : Names (Fin us.length)) {x : Nat} (hu : x ∈ us)
    (hx : x ∈ regularPositions ctx) (L : Stack) : reading ctx us names x L =
      names ⟨us.idxOf x, List.idxOf_lt_length_of_mem hu⟩ ((scopeOf ctx x).map fun y => lookup y L) := by
  rw [reading, dite_eq_left (⟨hu, hx⟩ : x ∈ us ∧ x ∈ regularPositions ctx)]

theorem reading_faithful (ctx : Context) {us : List Nat} (names : Names (Fin us.length))
    (covered : ∀ x ∈ regularPositions ctx, x ∈ us) : Faithful ctx (reading ctx us names) where
  bound := reading_bound
  regular := fun {x s deps} known {L L'} same => by
    have hx := (mem_regularPositions_iff _ _).mpr ⟨s, deps, known⟩
    rw [reading_regular names (covered x hx) hx, reading_regular names (covered x hx) hx]
    refine congrArg _ (List.map_congr_left fun y hy => same y ?_)
    rwa [scopeOf_regular known] at hy

section
variable {signature : TermSignature} {defs : List (Nat × Definition.Body)} {Γ : List Nat}
  {W : Type} {e : W → List Nat × Nat}

/-- The arguments of a name, from terms with given values. -/
theorem name_arguments_exist (srt : Nat → Nat) (A : Algebra (tableSignature signature)) (ys : List Nat)
    (c : Nat → Names W → Valuation Γ → Value)
    (each : ∀ y ∈ ys, ∃ t : TableTerm signature e Γ (srt y), ∀ names ν,
      value (withNames A names) t ν = c y names ν) :
    ∃ xs : Args (ContextualFamily.signature (tableSignature signature) e)
        ((ys.map srt).map fun b => (([] : List Nat), b)) Γ,
      ∀ names ν, ((values (withNames A names) xs ν).map fun g => g fun _ => junk) = ys.map fun y => c y names ν := by
  induction ys with
  | nil => exact ⟨.nil, fun _ _ => rfl⟩
  | cons y ys ih =>
    obtain ⟨t, ht⟩ := each y (List.mem_cons_self ..)
    obtain ⟨xs, hxs⟩ := ih fun z hz => each z (List.mem_cons_of_mem _ hz)
    exact ⟨.cons (bs := []) t xs, fun names ν => congrArg₂ List.cons (ht names ν) (hxs names ν)⟩

/-- The variables of a context stand for terms. -/
theorem reading_good {ctx : Context} {us : List Nat} (covered : ∀ x ∈ regularPositions ctx, x ∈ us)
    {x : Nat} {b : Binder} (known : ctx[x]? = some b) :
    GoodClosure (nameArity ctx us) signature defs ctx x b.sort Γ fun names _ => reading ctx us names x := by
  intro Δ ρ M good inside
  cases b with
  | bound s =>
    obtain ⟨t, ht⟩ := good.at known (inside x (by simp [needs_bound known]))
    exact ⟨t, fun names ν => (ht names ν).trans (congrFun (reading_bound known).symm _)⟩
  | regular s deps =>
    have hx := (mem_regularPositions_iff _ _).mpr ⟨s, deps, known⟩
    have hu := covered x hx
    have here : ∀ (i : Fin us.length), us[i.val] = x → ∃ t : TableTerm (primitives signature defs) (nameArity ctx us) Δ s,
        ∀ names ν, value (withNames (tableAlgebra (symbolValue signature defs)) names) t ν =
          names i ((scopeOf ctx x).map fun y => lookup y (M.map fun p => (p.1, p.2 names ν))) := by
      rintro i rfl
      obtain ⟨xs, hxs⟩ := name_arguments_exist (e := nameArity ctx us) (signature := primitives signature defs)
        (Γ := Δ) (sortAt ctx) (tableAlgebra (symbolValue signature defs)) (scopeOf ctx us[i.val])
        (fun y names ν => lookup y (M.map fun p => (p.1, p.2 names ν))) fun y hy =>
          good.at (bound_of_scope hy) (inside y (scopeOf_eq_needs hx ▸ hy))
      obtain rfl : sortAt ctx us[i.val] = s := sortAt_of known
      exact ⟨.op (.inr (.mk i)) xs, fun names ν => congrArg (names i) (hxs names ν)⟩
    obtain ⟨t, ht⟩ := here ⟨us.idxOf x, List.idxOf_lt_length_of_mem hu⟩ (List.getElem_idxOf _)
    exact ⟨t, fun names ν => (ht names ν).trans (reading_regular names hu hx _).symm⟩

/-- A typed expression uses bound variables of its context only. -/
theorem scoped_all {ctx : Context} {g : Preterm} {s : Nat} (typed : HasType signature ctx g [] s) :
    ∀ X : List Nat, (∀ y ∈ boundPositions ctx, y ∈ X) → Scoped signature ctx X g := by
  refine typed_induction (motive := fun g _ => ∀ X : List Nat, (∀ y ∈ boundPositions ctx, y ∈ X) →
    Scoped signature ctx X g) ?_ ?_ typed
  · intro x b known X all
    refine .var known fun y hy => all y ?_
    cases b with
    | bound s =>
      rw [needs_bound known, List.mem_singleton] at hy
      exact (mem_boundPositions_iff _ _).mpr ⟨s, hy ▸ known⟩
    | regular s deps =>
      rw [needs_regular known, mem_boundDeps_iff] at hy
      exact (mem_boundPositions_iff _ _).mpr hy.1
  · intro f d as known fits ih X all
    exact .term known fits fun u a s deps ha hd => ih u a s deps ha hd _ fun y hy =>
      List.mem_append_right _ (all y hy)

/-- **Every typed expression has a term with the same value**, and the term uses primitive operations only. The
regular variables of the context are names; its bound variables are given by the stack. -/
theorem represented (defined : Defined signature defs) {ctx : Context} {us X : List Nat}
    (covered : ∀ x ∈ regularPositions ctx, x ∈ us) {g : Preterm} {s : Nat} (typed : HasType signature ctx g [] s)
    (within : Scoped signature ctx X g) (L : Entries (Fin us.length) Γ)
    (good : L.Good (nameArity ctx us) signature defs ctx) (inside : ∀ y ∈ X, y ∈ L.map Prod.fst) :
    Represented (nameArity ctx us) signature defs Γ s fun names ν =>
      eval (symbolValue signature defs) (reading ctx us names) g [] (L.map fun p => (p.1, p.2 names ν)) :=
  represented_eval within (symbolsWithin_all (goodSymbols defined) _) typed Γ (fun names _ => reading ctx us names) L
    (fun _ _ known => reading_good covered known) good inside
end

end Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
