module

public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.ShownTerms

/-!
# Pages whose operations are the names of an environment

A theory of the page has further operations, where an environment of the kernel has names. `Named` says that a name has
the type of an operation: a quantifier for each sort parameter, and below them the functions from the operation's
arguments to its value. `calls names` writes the operations as these names, applied to types and arguments.

`Dictionary` says that the names which an environment declares are those of the further operations, each with the type
of its operation, and that the environment has no primitives. Then every constant of the environment is an operation at
plain sorts for its parameters (`exists_operation`), and it is written on the page as the function of this operation
(`operationOf`). So all plain terms of the page equal simply typed terms as they are written (`shown_operations`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric (Constructor Parameter)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.Languages.Megalodon MathdataKernel
open GuardedPremises (Query)
open FamilyFormation (Equality)

/-- No names: the terms of a theory of the page itself. -/
abbrev noNames (ks : List (Parametric.Scheme H Constructor)) (V : Type) : Frame (Constructor.signature (Terms ks) V) :=
  ⟨Empty, fun i => nomatch i⟩

variable {ks : List (Parametric.Scheme H Constructor)} {d : Nat} {environment : Environment}

/-! ## Names in place of operations -/

/-- The types of the kernel for sorts of the page. -/
def types (as : List (Srt d)) : List Tp := as.map fun a => reify (kind a)

/-- **The names of the operations**, at the types that are chosen for their parameters. -/
def calls (names : List Name) : Heads (noNames ks (Params d))
  | .operation k τ => typeApps (.named (names.getD k "")) (types (chosen τ))
  | .name n => nomatch n

/-- A type of the kernel with `n` quantifiers in front. -/
def allTypes : Nat → Tp → Tp
  | 0, y => y
  | n + 1, y => .all (allTypes n y)

/-- The sort for a type of the kernel, with sorts for its type variables. -/
def sortAt (ρ : List (Srt d)) : Tp → Srt d
  | .var i => ρ.getD i prop
  | .prop | .all _ => prop
  | .base 0 => sets
  | .base (n + 1) => .param (.inr n)
  | .arr x y => fn (sortAt ρ x) (sortAt ρ y)

/-- **The environment has the name `n` for an operation**: the type of `n` has a quantifier for each parameter of the
operation, and at all sorts for them it is the sort of functions from the operation's arguments to its value. -/
def Named (environment : Environment) (c : Parametric.Scheme H Constructor) (n : Name) : Prop :=
  ∃ y : Tp, (Head.named n).type? environment = some (allTypes c.names.length y) ∧
    y.plainWellFormed c.names.length = true ∧ ∀ {d : Nat} (τ : Parameter c.names → Srt d),
      funs id ((c.body.fields.map (Parametric.Field.map (Parametric.Ty.subst τ))).map Parametric.Field.arity)
        (c.body.result.subst τ) = sortAt (chosen τ).reverse y

theorem typeAt_sortAt {ρ : List (Srt d)} : ∀ {y : Tp}, y.plainWellFormed ρ.length = true →
    TypeAt (ρ.map kind) [] y (kind (sortAt ρ y))
  | .var i, h => by
    have less : i < ρ.length := by simpa [Tp.plainWellFormed] using h
    refine .var ?_
    simp [sortAt, List.getD, List.getElem?_eq_getElem less]
  | .prop, _ => .prop
  | .base 0, _ => .base
  | .base (_ + 1), _ => .base
  | .arr x y, h => by
    simp only [Tp.plainWellFormed, Bool.and_eq_true] at h
    exact .arr (S := []) (typeAt_sortAt h.1) (typeAt_sortAt h.2)
  | .all _, h => by cases h

theorem typeAt_allTypes {y : Tp} {a : Simple d} : ∀ {ts σ : List (Simple d)}, TypeAt (ts.reverse ++ σ) [] y a →
    TypeAt σ (ts.map some) (allTypes ts.length y) a
  | [], _, h => h
  | t :: ts, σ, h => .all (typeAt_allTypes (ts := ts) (σ := t :: σ) (by simpa using h))

/-- The type of a name is the operation's sort of functions, at the types that are chosen for the parameters. -/
theorem typeAt_named {params : List String} (τ : Parameter params → Srt d) {y : Tp} {s : Srt d}
    (bounded : y.plainWellFormed params.length = true) (sorted : s = sortAt (chosen τ).reverse y) :
    TypeAt [] (((chosen τ).map kind).map some) (allTypes params.length y) (kind s) := by
  have length : params.length = ((chosen τ).map kind).length := by simp [chosen]
  have one := typeAt_sortAt (ρ := (chosen τ).reverse) (y := y) (by
    rwa [List.length_reverse, chosen, List.length_map, List.length_attach])
  rw [← sorted, List.map_reverse] at one
  rw [length]
  exact typeAt_allTypes (by simpa using one)

/-- The names of a list stand for the operations in the same places. -/
theorem named_at : ∀ {cs : List (Parametric.Scheme H Constructor)} {names : List Name},
    List.Forall₂ (Named environment) cs names → ∀ k : Fin cs.length, Named environment (cs.get k) (names.getD k "")
  | _ :: _, _ :: _, .cons one _, ⟨0, _⟩ => one
  | _ :: _, _ :: _, .cons _ rest, ⟨k + 1, h⟩ => named_at rest ⟨k, Nat.lt_of_succ_lt_succ h⟩

theorem plain_sortAt {ρ : List (Srt d)} (plain : ∀ a ∈ ρ, PlainSort a) : ∀ y : Tp, PlainSort (sortAt ρ y)
  | .var i => by
    by_cases less : i < ρ.length
    · simpa [sortAt, List.getD, List.getElem?_eq_getElem less] using plain _ (List.getElem_mem less)
    · simpa [sortAt, List.getD, List.getElem?_eq_none (Nat.le_of_not_lt less)] using ⟨.prop, rfl⟩
  | .prop | .all _ => ⟨.prop, rfl⟩
  | .base 0 => ⟨.base (.inr 0), rfl⟩
  | .base (n + 1) => ⟨.base (.inr (n + 1)), rfl⟩
  | .arr x y => by
    obtain ⟨α, first⟩ := plain_sortAt plain x
    obtain ⟨β, second⟩ := plain_sortAt plain y
    exact ⟨.arr α β, congrArg₂ fn first second⟩

section
variable {names : List Name} (named : List.Forall₂ (Named environment) ks names)
include named

/-- The sort of functions from the arguments of an operation to its value is plain, at plain sorts for the
parameters. -/
theorem plain_function (k : Fin ks.length) {τ : Parameter (ks.get k).names → Srt d} (plain : ∀ x, PlainSort (τ x)) :
    PlainSort (funs id (places k τ) (sortOf k τ)) := by
  obtain ⟨y, -, -, sorted⟩ := named_at named k
  have same : funs id (places k τ) (sortOf k τ) = sortAt (chosen τ).reverse y := sorted τ
  rw [same]
  exact plain_sortAt (fun a mem => plain_chosen.mp plain a (List.mem_reverse.mp mem)) y

/-- **An operation as a constant**, at sorts for its parameters. -/
noncomputable def constantAt (k : Fin ks.length) (τ : Parameter (ks.get k).names → Srt d) :
    Constant environment (kind (funs id (places k τ) (sortOf k τ))) where
  head := .named (names.getD k "")
  type := allTypes (ks.get k).names.length (named_at named k).choose
  declared := (named_at named k).choose_spec.1
  types := (chosen τ).map kind
  typed := typeAt_named τ (named_at named k).choose_spec.2.1 ((named_at named k).choose_spec.2.2 τ)

/-- The operations as constants. -/
noncomputable def constantsAt : Meanings (noNames ks (Params d)) environment
  | .operation k τ => .const (constantAt named k τ)
  | .name n => nomatch n

/-- The kernel's term for an operation is its name, at the types that are chosen for the parameters. -/
theorem codes_constantAt (Δ : HOL.Ctx (Fin d ⊕ Nat)) (k : Fin ks.length) (τ : Parameter (ks.get k).names → Srt d) :
    Codes (.const (constantAt named k τ) : STerm environment Δ _)
      (typeApps (.named (names.getD k "")) (types (chosen τ))) :=
  ⟨trivial, congrArg (typeApps (.named (names.getD k "")))
    (List.map_map.trans rfl : ((chosen τ).map kind).map reify = types (chosen τ))⟩

theorem codes_calls : ∀ y : Symbol (noNames ks (Params d)), Codes (constantsAt named y) (calls names y)
  | .operation k τ => codes_constantAt named [] k τ
  | .name n => nomatch n
end

/-! ## Sorts for parameters -/

section
variable {params : List String}

/-- Parameters may have any list of sorts as their values. -/
theorem exists_chosen (distinct : params.Nodup) {ts : List (Srt d)} (length : ts.length = params.length) :
    ∃ τ : Parameter params → Srt d, chosen τ = ts := by
  refine ⟨sortsAt params ts length, List.ext_getElem (by simp [chosen, length]) fun i h h' => ?_⟩
  have less : i < params.length := length ▸ h'
  have place : params.idxOf params[i] = i := List.get_idxOf distinct ⟨i, less⟩
  simp [chosen, sortsAt, place]

theorem chosen_injective {τ τ' : Parameter params → Srt d} (h : chosen τ = chosen τ') : τ = τ' :=
  funext fun x => List.map_inj_left.mp h x (List.mem_attach _ x)

theorem sorts_of_kinds {ts : List (Srt d)} (plain : ∀ a ∈ ts, PlainSort a) : (ts.map kind).map sort = ts := by
  rw [List.map_map]
  exact (List.map_congr_left fun a mem => sort_kind (plain a mem)).trans (List.map_id _)
end

/-! ## Constants as operations -/

/-- **The names of the environment are those of the operations.** -/
structure Dictionary (environment : Environment) (ks : List (Parametric.Scheme H Constructor)) (names : List Name) :
    Prop where
  named : List.Forall₂ (Named environment) ks names
  distinct : names.Nodup
  declared : ∀ t ∈ environment.terms, t.name ∈ names
  primitives : environment.primitives = []

theorem lookupTerm_mem {n : Name} {t : TermDecl} (found : environment.lookupTerm? n = some t) :
    t ∈ environment.terms ∧ t.name = n := by
  refine ⟨lookupTermList?_mem _ _ found, ?_⟩
  suffices all : ∀ ts : List TermDecl, lookupTermList? ts n = some t → t.name = n from all _ found
  intro ts
  induction ts with
  | nil => intro found; cases found
  | cons u ts ih =>
    intro found
    simp only [lookupTermList?] at found
    split at found
    · rename_i same
      obtain rfl := Option.some.inj found
      exact eq_of_beq same
    · exact ih found

/-- The type arguments with which a quantified type is a plain one: as many as it has quantifiers. -/
theorem typeAt_allTypes_inv {y : Tp} {n : Nat} (bounded : y.plainWellFormed n = true) {a : Simple d} :
    ∀ {m : Nat} {σ ts : List (Simple d)}, TypeAt σ (ts.map some) (allTypes m y) a →
      ts.length = m ∧ TypeAt (ts.reverse ++ σ) [] y a
  | 0, σ, ts, h => by
    obtain ⟨b, one⟩ := TypeAt.exists_of_plain (σ := List.replicate n (.prop : Simple d))
      (by rwa [List.length_replicate])
    obtain rfl := List.map_eq_nil_iff.mp (one.no_arguments rfl h)
    exact ⟨rfl, h⟩
  | m + 1, σ, ts, h => by
    obtain ⟨b, S, same, inner⟩ := h.all_inv
    cases ts with
    | nil => cases same
    | cons t ts =>
      injection same with first rest
      injection first with first
      subst first rest
      obtain ⟨length, one⟩ := typeAt_allTypes_inv bounded inner
      exact ⟨congrArg (· + 1) length, by simpa using one⟩

theorem function_heq {y y' : Symbol (noNames ks (Params d))} (same : y = y') : HEq (function y) (function y') := by
  subst same
  rfl

theorem inContext_heq (Γ : List (Srt d)) {s s' : Srt d} (same : s = s') {t : T (noNames ks (Params d)) [] s}
    {t' : T (noNames ks (Params d)) [] s'} (h : HEq t t') : HEq (inContext Γ t) (inContext Γ t') := by
  subst same
  cases h
  rfl

section
variable {names : List Name} (dictionary : Dictionary environment ks names)
include dictionary

/-- **Every constant is an operation at plain sorts for its parameters.** -/
theorem exists_operation {a : Simple d} (c : Constant environment a) :
    ∃ (k : Fin ks.length) (τ : Parameter (ks.get k).names → Srt d), (∀ x, PlainSort (τ x)) ∧
      c.head = .named (names.getD k "") ∧ c.types = (chosen τ).map kind ∧
        funs id (places k τ) (sortOf k τ) = sort a := by
  obtain ⟨head, type, declared, ts, typed⟩ := c
  cases head with
  | prim i =>
    have none : environment.primitives[i]? = some type := declared
    rw [dictionary.primitives] at none
    cases none
  | named n =>
    obtain ⟨t, found, rfl⟩ := Option.map_eq_some_iff.mp declared
    obtain ⟨member, rfl⟩ := lookupTerm_mem found
    obtain ⟨i, less, same⟩ := List.getElem_of_mem (dictionary.declared t member)
    let k : Fin ks.length := ⟨i, dictionary.named.length_eq ▸ less⟩
    have name : names.getD k "" = t.name := (List.getD_eq_getElem _ _ less).trans same
    obtain ⟨y, type, bounded, sorted⟩ := named_at dictionary.named k
    rw [name] at type
    obtain same : t.type = allTypes (ks.get k).names.length y := Option.some.inj (declared.symm.trans type)
    rw [same] at typed
    obtain ⟨length, one⟩ := typeAt_allTypes_inv bounded typed
    obtain ⟨τ, values⟩ := exists_chosen (ts := ts.map sort) (ks.get k).distinct (by rw [List.length_map, length])
    have kinds : (chosen τ).map kind = ts := by rw [values, map_kind_sort]
    have plain : ∀ x, PlainSort (τ x) := plain_chosen.mpr fun a mem => by
      rw [values] at mem
      obtain ⟨b, -, rfl⟩ := List.mem_map.mp mem
      exact ⟨b, rfl⟩
    have two := typeAt_sortAt (ρ := (chosen τ).reverse) (y := y) (by
      rwa [List.length_reverse, chosen, List.length_map, List.length_attach])
    rw [List.map_reverse, kinds, ← sorted τ] at two
    rw [List.append_nil] at one
    refine ⟨k, τ, plain, congrArg Head.named name.symm, kinds.symm, ?_⟩
    rw [one.unique two]
    exact (sort_kind (plain_function dictionary.named k plain)).symm

/-- The operation of a constant, and the sorts for its parameters, are determined. -/
theorem operation_unique {a : Simple d} (c : Constant environment a) {k k' : Fin ks.length}
    {τ : Parameter (ks.get k).names → Srt d} {τ' : Parameter (ks.get k').names → Srt d}
    (plain : ∀ x, PlainSort (τ x)) (plain' : ∀ x, PlainSort (τ' x)) (head : c.head = .named (names.getD k ""))
    (head' : c.head = .named (names.getD k' "")) (types : c.types = (chosen τ).map kind)
    (types' : c.types = (chosen τ').map kind) :
    (.operation k τ : Symbol (noNames ks (Params d))) = .operation k' τ' := by
  have less (k : Fin ks.length) : k.val < names.length := dictionary.named.length_eq ▸ k.isLt
  have same : names.getD k "" = names.getD k' "" := Head.named.inj (head.symm.trans head')
  rw [List.getD_eq_getElem _ _ (less k), List.getD_eq_getElem _ _ (less k')] at same
  obtain rfl : k = k' := Fin.ext (dictionary.distinct.getElem_inj_iff.mp same)
  have values := congrArg (List.map sort) (types.symm.trans types')
  rw [sorts_of_kinds (plain_chosen.mp plain), sorts_of_kinds (plain_chosen.mp plain')] at values
  rw [chosen_injective values]

/-- **A constant on the page**: the function of its operation. -/
noncomputable def operationOf : Written (noNames ks (Params d)) environment := fun _ c =>
  cast (congrArg (T (noNames ks (Params d)) []) (exists_operation dictionary c).choose_spec.choose_spec.2.2.2)
    (function (.operation (exists_operation dictionary c).choose (exists_operation dictionary c).choose_spec.choose))

theorem operationOf_heq {a : Simple d} (c : Constant environment a) {k : Fin ks.length}
    {τ : Parameter (ks.get k).names → Srt d} (plain : ∀ x, PlainSort (τ x)) (head : c.head = .named (names.getD k ""))
    (types : c.types = (chosen τ).map kind) :
    HEq (function (.operation k τ : Symbol (noNames ks (Params d)))) (operationOf dictionary a c) := by
  obtain ⟨plain', head', types', -⟩ := (exists_operation dictionary c).choose_spec.choose_spec
  refine .trans ?_ (cast_heq _ _).symm
  exact function_heq (operation_unique dictionary c plain plain' head head' types types')

/-- **The function of an operation is a constant of the environment.** -/
theorem shown_operations {D : Query Judged (noNames ks (Params d)) → Prop} (equality : Equality (js := judgments) D) :
    ShownSymbols D (operationOf dictionary) (calls names)
  | .name n, _ => nomatch n
  | .operation k τ, plain => by
    have plain : ∀ x, PlainSort (τ x) := plain_chosen.mpr plain
    have sorted := plain_function dictionary.named k plain
    refine ⟨sorted, fun Γ Δ context => ?_⟩
    subst context
    let c := constantAt dictionary.named k τ
    exact ⟨_, .const c, inContext _ (operationOf dictionary _ c), (sort_kind sorted).symm,
      inContext_heq _ (sort_kind sorted).symm (operationOf_heq dictionary c plain rfl rfl),
      codes_constantAt dictionary.named Δ k τ, .refl equality _⟩
end

end Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
