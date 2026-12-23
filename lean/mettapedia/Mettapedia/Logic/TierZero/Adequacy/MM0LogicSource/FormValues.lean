module

public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Forms

/-!
# The literal form says what the expression says

`UsesInScope` is the condition on the terms of a table under which literal forms are right: the value of the
term depends on its arguments only on stacks that hold, of the bound variables of its declaration, exactly
those on which the argument may depend. Primitive terms satisfy it. For a defined term it is a condition on
the body, which `inScope` computes (`uses_in_scope`).

`form_value`: the literal form of an expression has its value, and `writes_of_form` states it as `Writes`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
open Mettapedia.Languages.MM0.Kernel hiding Theory
open Mettapedia.Languages.MM0.Kernel.Preterm
open Mettapedia.Languages.MM0.GSLTPresentation
open Mettapedia.OSLF.Binding

/-! ## Arguments in their scope -/

/-- Two families of arguments that agree on the stacks that hold, of the variables of the declaration, those that
an argument needs. If the argument is a regular variable, they hold no others. -/
def AgreeInScope (arguments : Context) (cs cs' : Nat → Closure) : Prop :=
  ∀ u, u < arguments.length → ∀ M, Proper arguments M → (∀ y ∈ needs arguments u, y ∈ keys M) →
    (u ∈ regularPositions arguments → ∀ y ∈ keys M, y < arguments.length → y ∈ scopeOf arguments u) → cs u M = cs' u M

/-- **The value of a term depends on its arguments only in their declared scope.** -/
def UsesInScope (signature : TermSignature) (S : Nat → (Nat → Closure) → Value) (f : Nat) : Prop :=
  ∀ d, signature f = some d → ∀ cs cs', AgreeInScope d.arguments cs cs' → S f cs = S f cs'

/-- Every regular variable of the declaration stands below no other bound variables of the declaration than those on
which it may depend. The bound variables around the expression are `X`. -/
def inScope (signature : TermSignature) (arguments : Context) :
    Preterm → List (Option Nat × (List Nat → Bool)) → List Nat → Bool
  | .var x, _, X => decide (x ∈ regularPositions arguments → ∀ y ∈ X, y < arguments.length → y ∈ scopeOf arguments x)
  | .term f, spine, X => match signature f with
    | none => false
    | some d => (regularPositions d.arguments).all fun u => match spine[u]? with
      | none => false
      | some p => p.2 ((scopeOf d.arguments u).filterMap (fun v => (spine[v]?).bind Prod.fst) ++ X)
  | .app g a, spine, X => inScope signature arguments g ((nameOf a, inScope signature arguments a []) :: spine) X

section
variable {signature : TermSignature} {arguments : Context}

theorem inScope_applyArgs (g : Preterm) (as : List Preterm) (spine : List (Option Nat × (List Nat → Bool))) :
    inScope signature arguments (applyArgs g as) spine =
      inScope signature arguments g ((as.map fun a => (nameOf a, inScope signature arguments a [])) ++ spine) := by
  induction as generalizing g with
  | nil => rfl
  | cons a as ih => exact ih (.app g a)

theorem inScope_term {f : Nat} {d : TermDecl} {as : List Preterm} {X : List Nat} (known : signature f = some d)
    (h : inScope signature arguments (applyArgs (.term f) as) [] X = true) {u : Nat} {a : Preterm}
    (regular : u ∈ regularPositions d.arguments) (ha : as[u]? = some a) :
    inScope signature arguments a [] ((scopeOf d.arguments u).filterMap (namesOf as) ++ X) = true := by
  rw [inScope_applyArgs, List.append_nil, inScope] at h
  simp only [known, List.all_eq_true, List.getElem?_map] at h
  have here := h u regular
  simp only [ha, Option.map_some] at here
  have names : (fun v => ((as[v]?).map fun a => (nameOf a, inScope signature arguments a [])).bind Prod.fst) =
      namesOf as := by
    funext v
    rw [namesOf]
    cases as[v]? <;> rfl
  rwa [names] at here

/-- **An expression whose variables stand in their scope** has a value that depends on the readings of its variables
only there. -/
theorem eval_in_scope {S : Nat → (Nat → Closure) → Value} {κ κ' : Nat → Closure} {ds : List Nat} {X : List Nat}
    {e : Preterm} (within : Scoped signature (arguments ++ ds.map .bound) X e)
    (uses : SymbolsWithin (UsesInScope signature S) e)
    (same : ∀ x b, (arguments ++ ds.map Binder.bound)[x]? = some b → ∀ L, Proper (arguments ++ ds.map .bound) L →
      (∀ y ∈ needs (arguments ++ ds.map .bound) x, y ∈ keys L) →
      (x ∈ regularPositions arguments → ∀ y ∈ keys L, y < arguments.length → y ∈ scopeOf arguments x) → κ x L = κ' x L)
    (scopes : inScope signature arguments e [] X = true) {L : Stack} (proper : Proper (arguments ++ ds.map .bound) L)
    (exactly : ∀ y, y ∈ keys L ↔ y ∈ X) : eval S κ e [] L = eval S κ' e [] L := by
  induction within generalizing L with
  | var known needed =>
    refine same _ _ known L proper (fun y hy => (exactly y).mpr (needed y hy)) fun regular y hy below => ?_
    exact of_decide_eq_true scopes regular y ((exactly y).mp hy) below
  | @term X f d as known fits _ ih =>
    rw [symbolsWithin_applyArgs] at uses
    rw [eval_spine, eval_spine]
    refine uses.1 d known _ _ fun u hu M properM bound only => ?_
    obtain ⟨a, ha, fit⟩ := forall₂_right fits (List.getElem?_eq_getElem hu)
    rw [closures_at ha, closures_at ha]
    have hb := List.getElem?_eq_getElem hu
    generalize d.arguments[u] = b at fit hb
    cases fit with
    | @bound y s found =>
      refine same y _ found _ ((properM.enter fits).append proper) (fun z hz => ?_) fun regular => ?_
      · rw [needs_bound found, List.mem_singleton] at hz
        subst hz
        rw [keys_append, List.mem_append, mem_keys_enter]
        exact .inl ⟨u, bound u (by simp [needs_bound hb]), by simp [namesOf, ha, nameOf]⟩
      · obtain ⟨t, deps, regular⟩ := (mem_regularPositions_iff _ _).mp regular
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp regular).1, regular] at found
        exact nomatch found
    | @regular a s deps typed =>
      have regular : u ∈ regularPositions d.arguments := (mem_regularPositions_iff _ _).mpr ⟨s, deps, hb⟩
      have here := inScope_term known scopes regular ha
      rw [scopeOf_regular hb] at here
      refine ih u a s deps ha hb (uses.2 a (List.mem_of_getElem? ha)) here ((properM.enter fits).append proper)
        fun y => ?_
      rw [keys_append, List.mem_append, List.mem_append, mem_keys_enter, List.mem_filterMap, exactly]
      refine or_congr_left ⟨fun ⟨v, hv, name⟩ => ⟨v, ?_, name⟩, fun ⟨v, hv, name⟩ => ⟨v, ?_, name⟩⟩
      · have below : v < d.arguments.length :=
          fits.length_eq ▸ (List.getElem?_eq_some_iff.mp (namesOf_eq name)).1
        exact scopeOf_regular hb ▸ only regular v hv below
      · exact bound v (needs_regular hb ▸ hv)

/-- **The condition on a table.** Every defined term uses its arguments in scope if the bodies of the definitions
do. -/
theorem uses_in_scope {defs : List (Nat × Definition.Body)} (defined : Defined signature defs)
    (scopes : ∀ f body, defs.lookup f = some body → ∀ d, signature f = some d →
      inScope signature d.arguments body.expression [] [] = true) :
    ∀ f, UsesInScope signature (symbolValue signature defs) f := by
  refine layered_induction defined.layered fun f given d known cs cs' agree => ?_
  cases found : defs.lookup f with
  | none =>
    rw [symbolValue_primitive found, symbolValue_primitive found, argumentsOf_eq known]
    funext n
    refine congrArg (fun l => List.foldl Nameless.app (.symbol f) l) (List.map_congr_left fun u regular => ?_)
    obtain ⟨s, deps, at_u⟩ := (mem_regularPositions_iff _ _).mp regular
    refine congrArg (abstractions _) (congrFun ?_ _)
    refine agree u (List.getElem?_eq_some_iff.mp at_u).1 _ (regular_proper regular) (by simp) fun _ y hy _ => ?_
    rwa [keys_opened, ← scopeOf_eq_needs regular] at hy
  | some body =>
    obtain ⟨d', known', _, within⟩ := defined.body found
    obtain rfl := Option.some.inj (known.symm.trans known')
    rw [symbolValue_defined defined.layered found, symbolValue_defined defined.layered found, argumentsOf_eq known]
    refine eval_in_scope (ds := body.dummies) within (given body found) (fun x b hx L proper bound only => ?_)
      (scopes f body found d known) Proper.nil (by simp)
    unfold formals
    split
    · next inside =>
      refine agree x inside L (fun y hy s deps regular => proper y hy s deps ?_) (fun y hy => bound y ?_) only
      · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp regular).1, regular]
      · rwa [needs_append inside fun s deps h => defined.below known h]
    · rfl
end

/-! ## The value of a form -/

section
variable {signature : TermSignature} {arguments : Context} {S : Nat → (Nat → Closure) → Value}

theorem formNames_values {W : Type} {e : W → List Nat × Nat}
    (A : Algebra (ContextualFamily.signature (tableSignature signature) e)) {Γ xs : List Nat}
    {ν : Valuation Γ} {L : Stack} (stands : ∀ y s v, formVar y s Γ xs = some v → ν s v = lookup y L) :
    ∀ (ys : List Nat) {as}, formNames (signature := signature) (e := e) arguments Γ xs ys = some as →
      (values A as ν).map (fun g => g fun _ => junk) = ys.map fun y => lookup y L
  | [], _, h => by obtain rfl := Option.some.inj h; rfl
  | y :: ys, as, h => by
    obtain ⟨v, found, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rest, more, rfl⟩ := Option.map_eq_some_iff.mp h
    exact congrArg₂ List.cons (stands y _ v found) (formNames_values A stands ys more)

/-- The value of the argument at position `u`, as a function of the values of the variables in its scope. -/
def partValue {W : Type} {e : W → List Nat × Nat}
    (A : Algebra (ContextualFamily.signature (tableSignature signature) e)) (declared : Context)
    (spine : List (Part signature e)) {Γ : List Nat} (xs : List Nat) (ν : Valuation Γ) (u : Nat)
    (vs : Nat → Value) : Value :=
  match (spine[u]?).bind fun part => part.form ((scopeOf declared u).map (sortAt declared) ++ Γ)
      ((scopeOf declared u).filterMap (partName spine) ++ xs) (sortAt declared u) with
  | some t => value A t (under ((scopeOf declared u).map (sortAt declared)) vs ν)
  | none => junk

theorem partValue_of {W : Type} {e : W → List Nat × Nat}
    (A : Algebra (ContextualFamily.signature (tableSignature signature) e)) {declared : Context}
    {spine : List (Part signature e)} {Γ xs : List Nat} (ν : Valuation Γ) {u : Nat} {part : Part signature e}
    (at_u : spine[u]? = some part) {t : TableTerm signature e ((scopeOf declared u).map (sortAt declared) ++ Γ) (sortAt declared u)}
    (formed : part.form ((scopeOf declared u).map (sortAt declared) ++ Γ)
      ((scopeOf declared u).filterMap (partName spine) ++ xs) (sortAt declared u) = some t) (vs : Nat → Value) :
    partValue A declared spine xs ν u vs = value A t (under ((scopeOf declared u).map (sortAt declared)) vs ν) := by
  simp only [partValue, at_u, Option.bind_some, formed]

theorem formArgs_values {W : Type} {e : W → List Nat × Nat}
    (A : Algebra (ContextualFamily.signature (tableSignature signature) e)) {declared : Context}
    {spine : List (Part signature e)} {Γ xs : List Nat} (ν : Valuation Γ) :
    ∀ (us : List Nat) {as}, formArgs declared spine Γ xs us = some as →
      values A as ν = us.map (partValue A declared spine xs ν) ∧
        ∀ u ∈ us, ∃ part t, spine[u]? = some part ∧ part.form ((scopeOf declared u).map (sortAt declared) ++ Γ)
          ((scopeOf declared u).filterMap (partName spine) ++ xs) (sortAt declared u) = some t
  | [], _, h => by obtain rfl := Option.some.inj h; exact ⟨rfl, fun _ h => by simp at h⟩
  | u :: us, as, h => by
    obtain ⟨part, at_u, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t, formed, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rest, more, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨tail, each⟩ := formArgs_values A ν us more
    refine ⟨congrArg₂ List.cons (funext fun vs => (partValue_of A ν at_u formed vs).symm) tail, fun u' member => ?_⟩
    · rcases List.mem_cons.mp member with rfl | member
      · exact ⟨part, t, at_u, formed⟩
      · exact each u' member

/-- The form of a variable has the value of the variable. -/
theorem form_var_value (names : Names (Fin (regularPositions arguments).length)) {x : Nat}
    {spine : List (Part signature (unknowns arguments))} {Γ xs : List Nat} {s : Nat}
    {t : TableTerm signature (unknowns arguments) Γ s} (h : form signature arguments (.var x) spine Γ xs s = some t)
    {ν : Valuation Γ} {L : Stack} (stands : ∀ y s v, formVar y s Γ xs = some v → ν s v = lookup y L) :
    value (withNames (tableAlgebra S) names) t ν = reading arguments (regularPositions arguments) names x L := by
  rw [form] at h
  split at h
  · next regular =>
    obtain ⟨as, found, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · next r =>
      subst r
      obtain rfl := Option.some.inj h
      rw [reading_regular names regular regular]
      refine congrArg (names _) ((formNames_values _ stands _ found).trans ?_)
      rw [List.getElem_idxOf]
    · exact nomatch h
  · next other =>
    obtain ⟨v, found, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [reading, dite_eq_right fun h => other h.2]
    exact stands x s v found

/-- **The value of the literal form is the value of the expression.** The variables `Γ` with the names `xs` stand for
what the names stand for. -/
theorem form_value {ds : List Nat} (names : Names (Fin (regularPositions arguments).length)) {e : Preterm} {s : Nat}
    (typed : HasType signature (arguments ++ ds.map .bound) e [] s) :
    SymbolsWithin (UsesInScope signature S) e → ∀ (Γ xs : List Nat) (t : TableTerm signature (unknowns arguments) Γ s),
      form signature arguments e [] Γ xs s = some t → ∀ (ν : Valuation Γ) (L : Stack),
        (∀ y s v, formVar y s Γ xs = some v → ν s v = lookup y L) →
          value (withNames (tableAlgebra S) names) t ν =
            eval S (reading arguments (regularPositions arguments) names) e [] L := by
  refine typed_induction (motive := fun e s => SymbolsWithin (UsesInScope signature S) e → ∀ (Γ xs : List Nat)
    (t : TableTerm signature (unknowns arguments) Γ s), form signature arguments e [] Γ xs s = some t →
      ∀ (ν : Valuation Γ) (L : Stack), (∀ y s v, formVar y s Γ xs = some v → ν s v = lookup y L) →
        value (withNames (tableAlgebra S) names) t ν =
          eval S (reading arguments (regularPositions arguments) names) e [] L) ?_ ?_ typed
  · intro x b _ _ Γ xs t h ν L stands
    exact form_var_value names h stands
  · intro f d as known fits ih uses Γ xs t h ν L stands
    rw [symbolsWithin_applyArgs] at uses
    rw [form_applyArgs, List.append_nil] at h
    obtain ⟨d', known', r, args, distinct, found, rfl⟩ := form_term h
    obtain rfl := Option.some.inj (known.symm.trans known')
    obtain ⟨args_values, each⟩ := formArgs_values (withNames (tableAlgebra S) names) ν _ found
    rw [partName_parts] at distinct
    have apart : ∀ v ∈ boundPositions d.arguments, ∀ v' ∈ boundPositions d.arguments,
        namesOf as v = namesOf as v' → v = v' := fun v hv v' hv' same =>
      List.inj_on_of_nodup_map distinct hv hv' same
    rw [eval_spine]
    show S f (argumentClosures d.arguments (values _ args ν)) = _
    rw [args_values]
    refine uses.1 d known _ _ fun u hu M proper bound only => ?_
    have given : ∀ v ∈ keys M, ∀ y, namesOf as v = some y → v ∈ boundPositions d.arguments := fun v hv y name => by
      have below : v < d.arguments.length := fits.length_eq ▸ (List.getElem?_eq_some_iff.mp (namesOf_eq name)).1
      have at_v := List.getElem?_eq_getElem below
      generalize d.arguments[v] = b at at_v
      cases b with
      | bound s => exact (mem_boundPositions_iff _ _).mpr ⟨s, at_v⟩
      | regular s deps => exact absurd at_v (proper v hv s deps)
    have hb := List.getElem?_eq_getElem hu
    generalize d.arguments[u] = b at hb
    cases b with
    | bound s =>
      obtain ⟨y, ha, name, found_y⟩ := name_at_bound fits hb
      have not_regular : u ∉ regularPositions d.arguments := fun h => by
        obtain ⟨_, _, regular⟩ := (mem_regularPositions_iff _ _).mp h
        exact nomatch hb.symm.trans regular
      rw [closures_at ha, argumentClosures, ite_eq_right not_regular]
      have here : u ∈ boundPositions d.arguments := (mem_boundPositions_iff _ _).mpr ⟨s, hb⟩
      show _ = reading arguments _ names y _
      rw [reading, dite_eq_right fun h => ?_]
      · refine (lookup_enter_at L (bound u (by simp [needs_bound hb])) fun v hv => ⟨fun name' => ?_, ?_⟩).symm
        · exact apart v (given v hv y name') u here (name'.trans name.symm)
        · rintro rfl; exact name
      · obtain ⟨_, _, regular⟩ := (mem_regularPositions_iff _ _).mp h.2
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp regular).1, regular] at found_y
        exact nomatch found_y
    | regular s deps =>
      have regular : u ∈ regularPositions d.arguments := (mem_regularPositions_iff _ _).mpr ⟨s, deps, hb⟩
      obtain ⟨a, ha, typed_a⟩ := regular_at fits hb
      rw [closures_at ha, argumentClosures_map _ regular]
      obtain ⟨part, t, at_u, formed⟩ := each u regular
      have part_eq : part = ⟨nameOf a, form signature arguments a []⟩ := by
        simpa [parts, ha, eq_comm] using at_u
      subst part_eq
      rw [partValue_of _ ν at_u formed]
      rw [partName_parts] at formed
      have sort : sortAt d.arguments u = s := sortAt_of hb
      refine Eq.trans ?_ (ih u a s deps ha hb (uses.2 a (List.mem_of_getElem? ha)) _ _ (sort ▸ t) (by subst sort; exact formed)
        (under ((scopeOf d.arguments u).map (sortAt d.arguments))
          (fun j => lookup ((scopeOf d.arguments u).getD j 0) M) ν) _ ?_)
      · subst sort; rfl
      · intro y s' v found_v
        let nm : Nat → Nat := fun v => (namesOf as v).getD 0
        have named : ∀ v ∈ scopeOf d.arguments u, namesOf as v = some (nm v) := fun v hv => by
          obtain ⟨y, _, name, _⟩ := name_at_bound fits (bound_of_scope hv)
          rw [name]
          simp [nm, name]
        have names_eq : (scopeOf d.arguments u).filterMap (namesOf as) = (scopeOf d.arguments u).map nm := by
          refine (List.filterMap_congr fun v hv => named v hv).trans ?_
          exact List.filterMap_eq_map (f := nm) ▸ rfl
        rw [names_eq] at found_v
        have in_scope : ∀ v ∈ keys M, ∀ y, namesOf as v = some y → v ∈ scopeOf d.arguments u := fun v hv y name =>
          only regular v hv (fits.length_eq ▸ (List.getElem?_eq_some_iff.mp (namesOf_eq name)).1)
        rw [under_eq_front]
        rcases formVar_append (sortAt d.arguments) nm _ found_v with ⟨j, hj, name, front_eq⟩ | ⟨none, v', found', front_eq⟩
        · rw [front_eq]
          have member : (scopeOf d.arguments u)[j] ∈ scopeOf d.arguments u := List.getElem_mem hj
          have at_j : (scopeOf d.arguments u).getD j 0 = (scopeOf d.arguments u)[j] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
          rw [at_j]
          refine (lookup_enter_at L (bound _ (scopeOf_eq_needs regular ▸ member)) fun v hv => ⟨fun name' => ?_, ?_⟩).symm
          · have both := bound_of_scope member
            exact apart v (given v hv y name') _ ((mem_boundPositions_iff _ _).mpr ⟨_, both⟩)
              (name'.trans ((named _ member).trans (congrArg some name)).symm)
          · rintro rfl
            exact (named _ member).trans (congrArg some name)
        · rw [front_eq, stands y s' v' found', lookup_append, ite_eq_right]
          intro member
          obtain ⟨v, hv, name⟩ := mem_keys_enter.mp member
          have here := in_scope v hv y name
          exact none v here (Option.some.inj ((named v here).symm.trans name))

/-- **The literal form says what the expression says.** -/
theorem writes_of_form {defs : List (Nat × Definition.Body)}
    (uses : ∀ f, UsesInScope signature (symbolValue signature defs) f) {ds : List Nat} {e : Preterm} {s : Nat}
    (typed : HasType signature (arguments ++ ds.map .bound) e [] s) {Γ xs : List Nat}
    {w : (s : Nat) → Var Γ s → Nat} (places : ∀ y s v, formVar y s Γ xs = some v → w s v = y)
    {t : TableTerm signature (unknowns arguments) Γ s} (h : form signature arguments e [] Γ xs s = some t) :
    Writes signature defs arguments w t e := fun names L =>
  (form_value names typed (symbolsWithin_all uses e) Γ xs t h (fun s v => lookup (w s v) L) L
    fun y s v found => congrArg (fun y => lookup y L) (places y s v found)).symm
end

end Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
