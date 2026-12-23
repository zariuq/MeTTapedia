module

public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Injectivity

/-!
# Expressions for terms with binders

A term with binders is written in MM0 by choosing a dummy variable for each binder. `printed`: **every term
over primitive operations has an expression with the same value**, in the context extended by dummy variables.
The expression uses the variables that are given for the variables of the term, and new ones.

The names of the term must be regular variables without dependencies. A name that takes arguments can be applied
to any term on a page, and MM0 can write it for bound variables only.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
open Mettapedia.Languages.MM0.Kernel
open Mettapedia.Languages.MM0.Kernel.Preterm (applyArgs HasType FitsBinder HasVar hasVar_applyArgs_iff)
open Mettapedia.Languages.MM0.GSLTPresentation
  (boundPositions regularPositions boundDeps mem_boundPositions_iff mem_regularPositions_iff mem_boundDeps_iff
    boundPositions_nodup regularPositions_nodup)
open Mettapedia.OSLF.Binding

/-! ## Contexts with dummy variables -/

/-- The context `ctx'` is `ctx` with further bound variables of allowed sorts. -/
def Extended (allowed : Nat → Prop) (ctx ctx' : Context) : Prop :=
  ∃ ds : List Nat, (∀ s ∈ ds, allowed s) ∧ ctx' = ctx ++ ds.map .bound

section
variable {allowed : Nat → Prop} {ctx ctx' ctx'' : Context}

theorem Extended.refl (ctx : Context) : Extended allowed ctx ctx := ⟨[], by simp, by simp⟩

theorem Extended.trans (h : Extended allowed ctx ctx') (h' : Extended allowed ctx' ctx'') :
    Extended allowed ctx ctx'' := by
  obtain ⟨ds, all, rfl⟩ := h
  obtain ⟨ds', all', rfl⟩ := h'
  exact ⟨ds ++ ds', fun s hs => (List.mem_append.mp hs).elim (all s) (all' s), by simp⟩

theorem Extended.of_sorts {ds : List Nat} (all : ∀ s ∈ ds, allowed s) :
    Extended allowed ctx (ctx ++ ds.map .bound) := ⟨ds, all, rfl⟩

theorem Extended.length_le (h : Extended allowed ctx ctx') : ctx.length ≤ ctx'.length := by
  obtain ⟨ds, _, rfl⟩ := h
  simp

theorem Extended.at (h : Extended allowed ctx ctx') {x : Nat} {b : Binder} (known : ctx[x]? = some b) :
    ctx'[x]? = some b := by
  obtain ⟨ds, _, rfl⟩ := h
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp known).1, known]

theorem Extended.regular (h : Extended allowed ctx ctx') {x s : Nat} {deps : Finset Nat}
    (known : ctx'[x]? = some (.regular s deps)) : ctx[x]? = some (.regular s deps) := by
  obtain ⟨ds, _, rfl⟩ := h
  by_cases inside : x < ctx.length
  · rwa [List.getElem?_append_left inside] at known
  · rw [List.getElem?_append_right (Nat.le_of_not_lt inside), List.getElem?_map] at known
    obtain ⟨_, _, impossible⟩ := Option.map_eq_some_iff.mp known
    cases impossible

theorem Extended.new (h : Extended allowed ctx ctx') {x : Nat} {b : Binder} (known : ctx'[x]? = some b)
    (outside : ctx.length ≤ x) : ∃ s, b = .bound s ∧ allowed s := by
  obtain ⟨ds, all, rfl⟩ := h
  rw [List.getElem?_append_right outside, List.getElem?_map] at known
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp known
  exact ⟨s, rfl, all s (List.mem_of_getElem? hs)⟩

theorem Extended.typed (h : Extended allowed ctx ctx') {signature : TermSignature} {g : Preterm} {s : Nat}
    (typed : HasType signature ctx g [] s) : HasType signature ctx' g [] s := by
  obtain ⟨ds, _, rfl⟩ := h
  exact typed.weakenContext _

theorem Extended.hasVar_iff (h : Extended allowed ctx ctx') {signature : TermSignature} {g : Preterm} {s : Nat}
    (typed : HasType signature ctx g [] s) (z : Nat) : HasVar ctx' z g ↔ HasVar ctx z g := by
  obtain ⟨ds, _, rfl⟩ := h
  obtain ⟨support, supported⟩ := typed.support_exists
  exact supported.hasVar_append_iff _ z

/-- The names of the context `ctx` are read in the same way when dummy variables are added. -/
theorem Extended.faithful (h : Extended allowed ctx ctx') {us : List Nat} (names : Names (Fin us.length))
    (covered : ∀ x ∈ regularPositions ctx, x ∈ us) : Faithful ctx' (reading ctx us names) where
  bound := fun {x s} known => by
    refine dite_eq_right fun hx => ?_
    obtain ⟨_, _, regular⟩ := (mem_regularPositions_iff _ _).mp hx.2
    simp [h.at regular] at known
  regular := fun {_ _ _} known {_ _} same =>
    (reading_faithful ctx names covered).regular (h.regular known) fun y hy => same y <| by
      obtain ⟨⟨s, bound⟩, member⟩ := (mem_boundDeps_iff _ _ _).mp hy
      exact (mem_boundDeps_iff _ _ _).mpr ⟨⟨s, h.at bound⟩, member⟩

/-- Expressions can be chosen one after the other, each in a larger context. -/
theorem extend_all {P : Nat → Context → Preterm → Prop}
    (mono : ∀ u {c c' : Context} {g : Preterm}, Extended allowed c c' → P u c g → P u c' g) :
    ∀ (us : List Nat) (c : Context), (∀ u ∈ us, ∀ c', Extended allowed c c' →
      ∃ c'', Extended allowed c' c'' ∧ ∃ g, P u c'' g) →
        ∃ c', Extended allowed c c' ∧ ∃ E : Nat → Preterm, ∀ u ∈ us, P u c' (E u)
  | [], c, _ => ⟨c, .refl c, fun _ => .var 0, by simp⟩
  | u :: us, c, each => by
    obtain ⟨c₁, h₁, E, all⟩ := extend_all mono us c fun v hv => each v (List.mem_cons_of_mem _ hv)
    obtain ⟨c₂, h₂, g, here⟩ := each u (List.mem_cons_self ..) c₁ h₁
    refine ⟨c₂, h₁.trans h₂, fun v => if v = u then g else E v, fun v hv => ?_⟩
    by_cases same : v = u
    · subst same
      simpa using here
    · simp only [same, ite_false]
      exact mono v h₂ (all v ((List.mem_cons.mp hv).resolve_left same))
end

/-! ## Places for the variables of a term -/

/-- Places for new variables, which stand in front. -/
def placed {Γ : List Nat} : (bs : List Nat) → (Nat → Nat) → ((s : Nat) → Var Γ s → Nat) →
    (s : Nat) → Var (bs ++ Γ) s → Nat
  | [], _, w => w
  | _ :: _, zs, w => fun _ v => match v with
    | .zero => zs 0
    | .succ v => placed _ (fun i => zs (i + 1)) w _ v

theorem placed_value {Γ : List Nat} (w : (s : Nat) → Var Γ s → Nat) (f : Nat → Value) :
    ∀ (bs : List Nat) (zs : Nat → Nat),
      (fun s v => f (placed bs zs w s v)) = under bs (fun j => f (zs j)) fun s v => f (w s v)
  | [], _ => rfl
  | _ :: bs, zs => by
    funext s v
    cases v with
    | zero => rfl
    | succ v => exact congrFun (congrFun (placed_value w f bs fun i => zs (i + 1)) s) v

theorem placed_sort {Γ : List Nat} {ctx : Context} {w : (s : Nat) → Var Γ s → Nat}
    (known : ∀ s v, ctx[w s v]? = some (.bound s)) : ∀ (bs : List Nat) (zs : Nat → Nat),
      (∀ j (h : j < bs.length), ctx[zs j]? = some (.bound bs[j])) →
        ∀ (s : Nat) (v : Var (bs ++ Γ) s), ctx[placed bs zs w s v]? = some (.bound s)
  | [], _, _ => known
  | _ :: bs, zs, new => fun s v => match s, v with
    | _, .zero => new 0 (by simp)
    | s, .succ v => placed_sort known bs (fun i => zs (i + 1)) (fun j h => new (j + 1) (by simpa using h)) s v

theorem placed_range {Γ : List Nat} (w : (s : Nat) → Var Γ s → Nat) : ∀ (bs : List Nat) (zs : Nat → Nat) (s : Nat)
    (v : Var (bs ++ Γ) s), (∃ j < bs.length, placed bs zs w s v = zs j) ∨ ∃ s' v', placed bs zs w s v = w s' v'
  | [], _, s, v => .inr ⟨s, v, rfl⟩
  | _ :: bs, zs, s, v => by
    cases v with
    | zero => exact .inl ⟨0, by simp, rfl⟩
    | succ v =>
      rcases placed_range w bs (fun i => zs (i + 1)) s v with ⟨j, hj, eq⟩ | ⟨s', v', eq⟩
      · exact .inl ⟨j + 1, by simpa using hj, eq⟩
      · exact .inr ⟨s', v', eq⟩

/-! ## Expressions with the value of a term -/

section
variable {signature : TermSignature} {defs : List (Nat × Definition.Body)} {allowed : Nat → Prop} {ctx : Context}
  {us : List Nat}

/-- The expression `g` of the context `ctx'` has the value of the term `t`, whose variables stand for the bound
variables `w`. It uses these variables and variables from the position `start` on. -/
structure Prints (signature : TermSignature) (defs : List (Nat × Definition.Body)) (ctx : Context) (us : List Nat)
    (start : Nat) (ctx' : Context) {Γ : List Nat} {s : Nat} (w : (s : Nat) → Var Γ s → Nat)
    (t : TableTerm (primitives signature defs) (nameArity ctx us) Γ s) (g : Preterm) : Prop where
  typed : HasType signature ctx' g [] s
  uses : ∀ z, HasVar ctx' z g → start ≤ z ∨ ∃ s v, w s v = z
  same : ∀ (names : Names (Fin us.length)) (L : Stack),
    eval (symbolValue signature defs) (reading ctx us names) g [] L =
      value (withNames (tableAlgebra (symbolValue signature defs)) names) t fun s v => lookup (w s v) L

/-- In every larger context, and for all places of its variables, the term has an expression. -/
def Printable (signature : TermSignature) (defs : List (Nat × Definition.Body)) (allowed : Nat → Prop) (ctx : Context)
    (us : List Nat) {Γ : List Nat} {s : Nat}
    (t : TableTerm (primitives signature defs) (nameArity ctx us) Γ s) : Prop :=
  ∀ ctx', Extended allowed ctx ctx' → ∀ w : (s : Nat) → Var Γ s → Nat, (∀ s v, ctx'[w s v]? = some (.bound s)) →
    ∃ ctx'', Extended allowed ctx' ctx'' ∧ ∃ g, Prints signature defs ctx us ctx'.length ctx'' w t g

theorem Prints.extended {start : Nat} {c c' : Context} {Γ : List Nat} {s : Nat} {w : (s : Nat) → Var Γ s → Nat}
    {t : TableTerm (primitives signature defs) (nameArity ctx us) Γ s} {g : Preterm} (more : Extended allowed c c')
    (h : Prints signature defs ctx us start c w t g) : Prints signature defs ctx us start c' w t g :=
  ⟨more.typed h.typed, fun z hz => h.uses z ((more.hasVar_iff h.typed z).mp hz), h.same⟩

/-- Every variable that is not a regular variable of `ctx` is looked up. -/
theorem reading_other {names : Names (Fin us.length)} {x : Nat} (h : x ∉ regularPositions ctx) :
    reading ctx us names x = lookup x := dite_eq_right fun hx => h hx.2

theorem printable_variable {Γ : List Nat} {s : Nat} (v : Var Γ s) :
    Printable signature defs allowed ctx us (.var v) := by
  intro ctx' ext w known
  refine ⟨ctx', .refl _, .var (w s v), .var (known s v), fun z hz => .inr ⟨s, v, ?_⟩, fun names L => ?_⟩
  · cases hz with
    | bound _ => rfl
    | regular other _ => simp [known s v] at other
  · refine congrFun (reading_other fun regular => ?_) L
    obtain ⟨_, _, regular⟩ := (mem_regularPositions_iff _ _).mp regular
    exact absurd ((ext.at regular).symm.trans (known s v)) (by simp)

theorem values_nil {S : Signature} (A : Algebra S) {Γ : Ctx S} (ν : Valuation Γ) :
    ∀ {as : List (List S.Srt × S.Srt)} (ys : Args S as Γ), as = [] → values A ys ν = []
  | _, .nil, _ => rfl
  | _, .cons _ _, h => by cases h

/-- A name without arguments is its variable. -/
theorem printable_name (nodup : us.Nodup) (ground : ∀ x ∈ us, ∃ s, ctx[x]? = some (.regular s ∅)) {Γ : List Nat}
    (i : Fin us.length) (xs : Args (ContextualFamily.signature (tableSignature (primitives signature defs))
      (nameArity ctx us)) ((nameArity ctx us i).1.map fun b => ([], b)) Γ) :
    Printable signature defs allowed ctx us (.op (.inr (.mk i)) xs) := by
  intro ctx' ext w known
  obtain ⟨s, regular⟩ := ground us[i.val] (List.getElem_mem _)
  have sort : (nameArity ctx us i).2 = s := sortAt_of regular
  have scope : scopeOf ctx us[i.val] = [] := by
    rw [scopeOf_regular regular]
    exact List.filter_eq_nil_iff.mpr fun _ _ => by simp
  have typed : HasType signature ctx' (.var us[i.val]) [] s := .var (ext.at regular)
  refine ⟨ctx', .refl _, .var us[i.val], sort.symm ▸ typed, fun z hz => ?_, fun names L => ?_⟩
  · cases hz with
    | bound other => exact absurd ((ext.at regular).symm.trans other) (by simp)
    | regular other member =>
      have := (ext.at regular).symm.trans other
      cases this
      simp at member
  · have hu : us[i.val] ∈ us := List.getElem_mem _
    refine (reading_regular names hu ((mem_regularPositions_iff _ _).mpr ⟨_, _, regular⟩) L).trans ?_
    have index : (⟨us.idxOf us[i.val], List.idxOf_lt_length_of_mem hu⟩ : Fin us.length) = i :=
      Fin.ext (nodup.idxOf_getElem _ i.isLt)
    rw [index, scope]
    refine congrArg (names i) (Eq.symm ?_)
    rw [values_nil (withNames (tableAlgebra (symbolValue signature defs)) names) _ xs (by simp [argumentArity, scope])]
    rfl

theorem Prints.start_le {start start' : Nat} {c : Context} {Γ : List Nat} {s : Nat} {w : (s : Nat) → Var Γ s → Nat}
    {t : TableTerm (primitives signature defs) (nameArity ctx us) Γ s} {g : Preterm} (le : start' ≤ start)
    (h : Prints signature defs ctx us start c w t g) : Prints signature defs ctx us start' c w t g :=
  ⟨h.typed, fun z hz => (h.uses z hz).imp_left le.trans, h.same⟩

/-- The place of the bound argument `u` of a declaration, for dummy variables from the position `start` on. -/
def place (arguments : Context) (start u : Nat) : Nat := start + (boundPositions arguments).idxOf u

/-- Arguments for a declaration: dummy variables at its bound places, and `E` at the others. -/
def written (arguments : Context) (start : Nat) (E : Nat → Preterm) : List Preterm :=
  (List.range arguments.length).map fun u => if u ∈ boundPositions arguments then .var (place arguments start u) else E u

section
variable {arguments : Context} {start : Nat} {E : Nat → Preterm}

theorem written_at {u : Nat} (h : u < arguments.length) : (written arguments start E)[u]? =
    some (if u ∈ boundPositions arguments then .var (place arguments start u) else E u) := by
  simp [written, h]

theorem names_written {u : Nat} (h : u ∈ boundPositions arguments) :
    namesOf (written arguments start E) u = some (place arguments start u) := by
  obtain ⟨_, known⟩ := (mem_boundPositions_iff _ _).mp h
  rw [namesOf, written_at (List.getElem?_eq_some_iff.mp known).1]
  simp [h, nameOf]

/-- What a stack for the variables of a declaration gives to the arguments. -/
theorem names_on_stack {M : Stack} (proper : Proper arguments M) {v y : Nat} (hv : v ∈ keys M)
    (name : namesOf (written arguments start E) v = some y) :
    v ∈ boundPositions arguments ∧ y = place arguments start v := by
  have inside : v < arguments.length := by
    have := (List.getElem?_eq_some_iff.mp (namesOf_eq name)).1
    simpa [written] using this
  have member : v ∈ boundPositions arguments := by
    refine (mem_boundPositions_iff _ _).mpr ?_
    cases known : arguments[v]? with
    | none => simp at known; omega
    | some b =>
      cases b with
      | bound s => exact ⟨s, rfl⟩
      | regular s deps => exact absurd known (proper v hv s deps)
  exact ⟨member, Option.some.inj (name.symm.trans (names_written member))⟩

theorem place_injective {u v : Nat} (hu : u ∈ boundPositions arguments)
    (same : place arguments start u = place arguments start v) : u = v :=
  (List.idxOf_inj hu).mp (Nat.add_left_cancel same)

theorem lookup_place {M : Stack} (proper : Proper arguments M) (L : Stack) {u : Nat} (hu : u ∈ boundPositions arguments)
    (inside : u ∈ keys M) :
    lookup (place arguments start u) (enter (namesOf (written arguments start E)) M ++ L) = lookup u M :=
  lookup_enter_at L inside fun v hv => by
    constructor
    · intro name
      obtain ⟨member, same⟩ := names_on_stack proper hv name
      exact (place_injective hu same).symm
    · rintro rfl
      exact names_written hu

theorem lookup_below {M : Stack} (proper : Proper arguments M) (L : Stack) {y : Nat} (below : y < start) :
    lookup y (enter (namesOf (written arguments start E)) M ++ L) = lookup y L := by
  rw [lookup_append, ite_eq_right]
  intro member
  obtain ⟨v, hv, name⟩ := mem_keys_enter.mp member
  obtain ⟨_, rfl⟩ := names_on_stack proper hv name
  simp [place] at below
end

/-- **An operation is written with new dummy variables at its bound places.** -/
theorem printable_operation {Γ : List Nat} {s : Nat} (o : Operation (primitives signature defs) s)
    (binders : ∀ {u s : Nat}, o.declaration.arguments[u]? = some (.bound s) → allowed s)
    (xs : Args (ContextualFamily.signature (tableSignature (primitives signature defs)) (nameArity ctx us))
      ((regularPositions o.declaration.arguments).map (argumentArity o.declaration.arguments)) Γ)
    (each : ∀ u ∈ regularPositions o.declaration.arguments, ∃ t : TableTerm (primitives signature defs)
        (nameArity ctx us) ((argumentArity o.declaration.arguments u).1 ++ Γ) (argumentArity o.declaration.arguments u).2,
      Printable signature defs allowed ctx us t ∧ ∀ names ν vs,
        ((values (withNames (tableAlgebra (symbolValue signature defs)) names) xs ν).getD
          ((regularPositions o.declaration.arguments).idxOf u) fun _ => junk) vs =
            value (withNames (tableAlgebra (symbolValue signature defs)) names) t (under _ vs ν)) :
    Printable signature defs allowed ctx us (.op (.inl o) xs) := by
  obtain ⟨f, d, known, rfl⟩ := o
  obtain ⟨none, declared⟩ := primitives_iff.mp known
  intro ctx' ext w sorts
  let ds := (boundPositions d.arguments).map (sortAt d.arguments)
  have extDummies : Extended allowed ctx' (ctx' ++ ds.map .bound) := .of_sorts fun s hs => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hs
    obtain ⟨s, bound⟩ := (mem_boundPositions_iff _ _).mp hu
    rw [sortAt_of bound]
    exact binders bound
  have new : ∀ u ∈ boundPositions d.arguments,
      (ctx' ++ ds.map .bound)[place d.arguments ctx'.length u]? = some (.bound (sortAt d.arguments u)) := by
    intro u hu
    rw [place, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    simp only [ds, List.map_map, List.getElem?_map, List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hu),
      List.getElem_idxOf, Option.map_some, Function.comp_apply]
  let wAt := fun u => placed ((argumentArity d.arguments u).1)
    (fun j => place d.arguments ctx'.length ((scopeOf d.arguments u).getD j 0)) w
  have inScope : ∀ u j, j < (argumentArity d.arguments u).1.length →
      (scopeOf d.arguments u).getD j 0 ∈ scopeOf d.arguments u ∧
        (argumentArity d.arguments u).1[j]? = some (sortAt d.arguments ((scopeOf d.arguments u).getD j 0)) := by
    intro u j hj
    have hj' : j < (scopeOf d.arguments u).length := by simpa [argumentArity] using hj
    simp [argumentArity, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', List.getElem_mem]
  have boundScope : ∀ {u y}, y ∈ scopeOf d.arguments u → y ∈ boundPositions d.arguments := fun hy =>
    (mem_boundPositions_iff _ _).mpr ⟨_, bound_of_scope hy⟩
  obtain ⟨ctx'', ext'', E, all⟩ := extend_all (allowed := allowed)
    (P := fun u c g => ∃ t : TableTerm (primitives signature defs) (nameArity ctx us)
        ((argumentArity d.arguments u).1 ++ Γ) (argumentArity d.arguments u).2,
      (∀ names ν vs, ((values (withNames (tableAlgebra (symbolValue signature defs)) names) xs ν).getD
          ((regularPositions d.arguments).idxOf u) fun _ => junk) vs =
            value (withNames (tableAlgebra (symbolValue signature defs)) names) t (under _ vs ν)) ∧
        Prints signature defs ctx us ctx'.length c (wAt u) t g)
    (fun u _ _ _ more ⟨t, same, prints⟩ => ⟨t, same, prints.extended more⟩)
    (regularPositions d.arguments) (ctx' ++ ds.map .bound) fun u hu c more => by
      obtain ⟨t, printable, same⟩ := each u hu
      obtain ⟨c', more', g, prints⟩ := printable c (ext.trans (extDummies.trans more)) (wAt u)
        (placed_sort (fun s v => (extDummies.trans more).at (sorts s v)) _ _ fun j hj => by
          obtain ⟨member, sort⟩ := inScope u j hj
          rw [more.at (new _ (boundScope member)), ← (List.getElem?_eq_some_iff.mp sort).2])
      exact ⟨c', more', g, t, same, prints.start_le (extDummies.trans more).length_le⟩
  have fits : List.Forall₂ (FitsBinder signature ctx'') (written d.arguments ctx'.length E) d.arguments := by
    refine List.forall₂_iff_get.mpr ⟨by simp [written], fun u hu hu' => ?_⟩
    have at_u := written_at (start := ctx'.length) (E := E) hu'
    rw [List.getElem?_eq_getElem hu, Option.some.injEq] at at_u
    simp only [List.get_eq_getElem]
    rw [at_u]
    cases binder : d.arguments[u] with
    | bound s =>
      have bound : d.arguments[u]? = some (.bound s) := by rw [List.getElem?_eq_getElem hu', binder]
      have hu := (mem_boundPositions_iff _ _).mpr ⟨s, bound⟩
      rw [ite_eq_left hu]
      exact .bound ((ext''.at (new u hu)).trans (by rw [sortAt_of bound]; rfl))
    | regular s deps =>
      have regular : d.arguments[u]? = some (.regular s deps) := by rw [List.getElem?_eq_getElem hu', binder]
      have hu : u ∉ boundPositions d.arguments := fun h => by
        obtain ⟨_, bound⟩ := (mem_boundPositions_iff _ _).mp h
        simp [bound] at regular
      rw [ite_eq_right hu]
      obtain ⟨_, _, prints⟩ := all u ((mem_regularPositions_iff _ _).mpr ⟨s, deps, regular⟩)
      have typed := prints.typed
      rw [show (argumentArity d.arguments u).2 = s from sortAt_of regular] at typed
      exact .regular typed
  refine ⟨ctx'', extDummies.trans ext'', applyArgs (.term f) (written d.arguments ctx'.length E),
    HasType.applyArgs (.term declared) fits, fun z hz => ?_, fun names L => ?_⟩
  · rcases (hasVar_applyArgs_iff _ _ _ _).mp hz with impossible | ⟨a, ha, hz⟩
    · cases impossible
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
      by_cases member : u ∈ boundPositions d.arguments
      · rw [ite_eq_left member] at hz
        cases hz with
        | bound _ => exact .inl (Nat.le_add_right _ _)
        | regular other _ => exact absurd ((ext''.at (new u member)).symm.trans other) (by simp)
      · rw [ite_eq_right member] at hz
        have regular : u ∈ regularPositions d.arguments := by
          refine (mem_regularPositions_iff _ _).mpr ?_
          cases binder : d.arguments[u]? with
          | none => simp at binder hu; omega
          | some b =>
            cases b with
            | bound s => exact absurd ((mem_boundPositions_iff _ _).mpr ⟨s, binder⟩) member
            | regular s deps => exact ⟨s, deps, rfl⟩
        obtain ⟨_, _, prints⟩ := all u regular
        rcases prints.uses z hz with h | ⟨s, v, rfl⟩
        · exact .inl h
        · rcases placed_range w _ _ s v with ⟨j, _, eq⟩ | ⟨s', v', eq⟩
          · exact .inl (by show _ ≤ placed _ _ w s v; rw [eq]; exact Nat.le_add_right _ _)
          · exact .inr ⟨s', v', eq.symm⟩
  · rw [eval_spine]
    show symbolValue signature defs f _ = symbolValue signature defs f (argumentClosures d.arguments (values _ xs _))
    rw [symbolValue_primitive none, symbolValue_primitive none, argumentsOf_eq declared]
    refine primitive_congr fun u hu M proper inside => ?_
    rw [closures_at (written_at hu)]
    by_cases member : u ∈ boundPositions d.arguments
    · obtain ⟨s, bound⟩ := (mem_boundPositions_iff _ _).mp member
      have notRegular : u ∉ regularPositions d.arguments := fun h => by
        obtain ⟨_, _, regular⟩ := (mem_regularPositions_iff _ _).mp h
        simp [bound] at regular
      rw [ite_eq_left member, argumentClosures, ite_eq_right notRegular]
      refine (congrFun (reading_other fun regular => ?_) _).trans
        (lookup_place proper L member (inside u (by simp [needs_bound bound])))
      obtain ⟨_, _, regular⟩ := (mem_regularPositions_iff _ _).mp regular
      have := (List.getElem?_eq_some_iff.mp (ext.at regular)).1
      simp [place] at this
    · have regular : u ∈ regularPositions d.arguments := by
        refine (mem_regularPositions_iff _ _).mpr ?_
        cases binder : d.arguments[u] with
        | bound s => exact absurd ((mem_boundPositions_iff _ _).mpr ⟨s, by rw [List.getElem?_eq_getElem hu, binder]⟩) member
        | regular s deps => exact ⟨s, deps, by rw [List.getElem?_eq_getElem hu, binder]⟩
      obtain ⟨t, same, prints⟩ := all u regular
      rw [ite_eq_right member, prints.same, argumentClosures, ite_eq_left regular, same]
      refine congrArg _ ((placed_value w (fun y => lookup y _) _ _).trans ?_)
      have old : (fun s v => lookup (w s v) (enter (namesOf (written d.arguments ctx'.length E)) M ++ L)) =
          fun s v => lookup (w s v) L :=
        funext fun s => funext fun v => lookup_below proper L (List.getElem?_eq_some_iff.mp (sorts s v)).1
      rw [old]
      refine under_congr _ _ fun j hj => ?_
      obtain ⟨here, _⟩ := inScope u j hj
      exact lookup_place proper L (boundScope here) (inside _ (scopeOf_eq_needs regular ▸ here))

mutual
/-- **Every term over primitive operations has an expression with the same value**, in the context extended by
dummy variables, if its names are regular variables without dependencies and the bound variables of declared
terms have sorts that are allowed for dummy variables. -/
theorem printed (nodup : us.Nodup) (ground : ∀ x ∈ us, ∃ s, ctx[x]? = some (.regular s ∅))
    (binders : ∀ {f d}, signature f = some d → ∀ {u s : Nat}, d.arguments[u]? = some (.bound s) → allowed s) :
    ∀ {Γ : List Nat} {s : Nat} (t : TableTerm (primitives signature defs) (nameArity ctx us) Γ s),
      Printable signature defs allowed ctx us t
  | _, _, .var v => printable_variable v
  | _, _, .op (.inl o) xs => printable_operation o (binders (primitives_iff.mp o.known).2) xs fun u hu =>
      printed_arguments nodup ground binders xs _ _ (by
        rw [List.getElem?_map, List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hu), List.getElem_idxOf,
          Option.map_some])
  | _, _, .op (.inr (.mk i)) xs => printable_name nodup ground i xs

theorem printed_arguments (nodup : us.Nodup) (ground : ∀ x ∈ us, ∃ s, ctx[x]? = some (.regular s ∅))
    (binders : ∀ {f d}, signature f = some d → ∀ {u s : Nat}, d.arguments[u]? = some (.bound s) → allowed s) :
    ∀ {as : List (List Nat × Nat)} {Γ : List Nat}
      (xs : Args (ContextualFamily.signature (tableSignature (primitives signature defs)) (nameArity ctx us)) as Γ)
      (j : Nat) (a : List Nat × Nat), as[j]? = some a →
        ∃ t : TableTerm (primitives signature defs) (nameArity ctx us) (a.1 ++ Γ) a.2,
          Printable signature defs allowed ctx us t ∧ ∀ names ν vs,
            ((values (withNames (tableAlgebra (symbolValue signature defs)) names) xs ν).getD j fun _ => junk) vs =
              value (withNames (tableAlgebra (symbolValue signature defs)) names) t (under _ vs ν)
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons x xs, 0, _, h => by
    obtain rfl := Option.some.inj h
    exact ⟨x, printed nodup ground binders x, fun _ _ _ => rfl⟩
  | _, _, .cons _ xs, j + 1, a, h => printed_arguments nodup ground binders xs j a h
end
end

end Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
