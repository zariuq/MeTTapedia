module

public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Clauses

/-!
# The literal form of an expression

`form` writes an expression of MM0 as a term over the unknowns of its declaration in the obvious way: a term
with a bound argument binds a variable, a regular variable takes the bound variables on which it may depend,
and a bound variable is the variable that is bound nearest under its name. It is a computation. It answers
`none` for an expression that is not typed, and where one variable stands at two bound places of a term.

* `form_value`: the form has the value of the expression. So it says what the expression says
  (`writes_of_form`).
* `form_uses`: it uses no other terms of the table.

One condition is needed, on the definitions of the table (`UsesInScope`): below the binders of its body, a
definition uses an argument only where exactly those bound variables of the declaration are bound on which
the argument may depend. Without it, MM0 lets a binder of the body catch a variable of an argument when it
unfolds the definition, and the page does not. Primitive terms satisfy it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
open Mettapedia.Languages.MM0.Kernel hiding Theory
open Mettapedia.Languages.MM0.Kernel.Preterm
open Mettapedia.Languages.MM0.GSLTPresentation
open Mettapedia.OSLF.Binding

/-! ## Variables by name -/

/-- The first variable with the name `y`, if it has the sort `s`. The variables of `Γ` have the names `xs`. -/
def formVar (y s : Nat) : (Γ xs : List Nat) → Option (Var Γ s)
  | b :: Γ, x :: xs =>
    if y = x then
      if h : b = s then some (Eq.rec (motive := fun s _ => Var (b :: Γ) s) .zero h) else none
    else (formVar y s Γ xs).map .succ
  | _, _ => none

/-- A variable that is found behind the new variables `vs`, or among them. -/
theorem formVar_append (srt nm : Nat → Nat) {Γ xs : List Nat} {y s : Nat} :
    ∀ (vs : List Nat) {v : Var (vs.map srt ++ Γ) s}, formVar y s (vs.map srt ++ Γ) (vs.map nm ++ xs) = some v →
      (∃ j, ∃ h : j < vs.length, nm vs[j] = y ∧
        ∀ {α : Type} (zs : Nat → α) (w : (s : Nat) → Var Γ s → α), front (vs.map srt) zs w s v = zs j) ∨
      ((∀ u ∈ vs, nm u ≠ y) ∧ ∃ v', formVar y s Γ xs = some v' ∧
        ∀ {α : Type} (zs : Nat → α) (w : (s : Nat) → Var Γ s → α), front (vs.map srt) zs w s v = w s v')
  | [], v, h => .inr ⟨fun _ h => by simp at h, v, h, fun _ _ => rfl⟩
  | u :: vs, v, h => by
    change (if y = nm u then
        if h : srt u = s then some (Eq.rec (motive := fun s _ => Var (srt u :: (vs.map srt ++ Γ)) s) .zero h) else none
      else (formVar y s (vs.map srt ++ Γ) (vs.map nm ++ xs)).map .succ) = some v at h
    split at h
    · next same =>
      split at h
      · next sort =>
        subst sort
        obtain rfl := Option.some.inj h
        exact .inl ⟨0, by simp, same.symm, fun _ _ => rfl⟩
      · exact nomatch h
    · next other =>
      obtain ⟨v', found, rfl⟩ := Option.map_eq_some_iff.mp h
      rcases formVar_append srt nm vs found with ⟨j, hj, name, stands⟩ | ⟨none, v'', found', stands⟩
      · exact .inl ⟨j + 1, by simpa using hj, by simpa using name, fun zs w => stands (fun i => zs (i + 1)) w⟩
      · refine .inr ⟨fun u' member => ?_, v'', found', fun zs w => stands (fun i => zs (i + 1)) w⟩
        rcases List.mem_cons.mp member with rfl | member
        · exact fun same => other same.symm
        · exact none u' member

theorem under_eq_front {Srt : Type} {Γ : List Srt} (ν : Valuation Γ) : ∀ (bs : List Srt) (vs : Nat → Value) (s : Srt)
    (v : Var (bs ++ Γ) s), under bs vs ν s v = front bs vs ν s v
  | [], _, _, _ => rfl
  | _ :: _, _, _, .zero => rfl
  | _ :: bs, vs, s, .succ v => under_eq_front ν bs (fun i => vs (i + 1)) s v

/-- The variable found under a name stands at the position of this name. -/
theorem formVar_positioned {arguments : Context} {Γ xs : List Nat} {w : (s : Nat) → Var Γ s → Nat}
    (places : ∀ y s v, formVar y s Γ xs = some v → w s v = y) (ys : List Nat) (y s : Nat)
    (v : Var (sorts arguments ys ++ Γ) s) (h : formVar y s (sorts arguments ys ++ Γ) (ys ++ xs) = some v) :
    positioned arguments ys w s v = y := by
  have h' : formVar y s (ys.map (sortAt arguments) ++ Γ) (ys.map id ++ xs) = some v := by
    rw [List.map_id]; exact h
  rcases formVar_append (sortAt arguments) id ys h' with ⟨j, hj, name, stands⟩ | ⟨_, v', found, stands⟩
  · rw [positioned, stands, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    exact name
  · rw [positioned, stands, places y s v' found]

/-! ## Forms -/

section
variable {signature : TermSignature} {W : Type} {e : W → List Nat × Nat}

/-- An argument on its way to its term: its name, if it is a variable, and its form among given variables. -/
structure Part (signature : TermSignature) {W : Type} (e : W → List Nat × Nat) where
  name : Option Nat
  form : (Γ xs : List Nat) → (s : Nat) → Option (TableTerm signature e Γ s)

/-- The name of the argument at position `v`. -/
def partName (spine : List (Part signature e)) (v : Nat) : Option Nat := (spine[v]?).bind Part.name

/-- The variables that an unknown takes. -/
def formNames (arguments : Context) (Γ xs : List Nat) : (ys : List Nat) →
    Option (Args (ContextualFamily.signature (tableSignature signature) e)
      ((ys.map (sortAt arguments)).map fun b => ([], b)) Γ)
  | [] => some .nil
  | y :: ys => (formVar y (sortAt arguments y) Γ xs).bind fun v =>
      (formNames arguments Γ xs ys).map fun rest => .cons (bs := []) (.var v) rest

/-- The arguments of a term at the positions `us`, each below the variables in its scope. -/
def formArgs (arguments : Context) (spine : List (Part signature e)) (Γ xs : List Nat) : (us : List Nat) →
    Option (Args (ContextualFamily.signature (tableSignature signature) e) (us.map (argumentArity arguments)) Γ)
  | [] => some .nil
  | u :: us => (spine[u]?).bind fun part =>
      (part.form ((scopeOf arguments u).map (sortAt arguments) ++ Γ)
        ((scopeOf arguments u).filterMap (partName spine) ++ xs) (sortAt arguments u)).bind fun t =>
          (formArgs arguments spine Γ xs us).map fun rest => .cons t rest
end

/-- **The literal form of an expression** as a term of sort `s` over the unknowns of `arguments` and the variables
`Γ`, which have the names `xs`. -/
def form (signature : TermSignature) (arguments : Context) : Preterm → List (Part signature (unknowns arguments)) →
    (Γ xs : List Nat) → (s : Nat) → Option (TableTerm signature (unknowns arguments) Γ s)
  | .var x, _, Γ, xs, s =>
      if h : x ∈ regularPositions arguments then
        let i : Fin (regularPositions arguments).length := ⟨_, List.idxOf_lt_length_of_mem h⟩
        (formNames arguments Γ xs (scopeOf arguments (regularPositions arguments)[i.val])).bind fun as =>
          if r : (unknowns arguments i).2 = s then
            some (Eq.rec (motive := fun s _ => TableTerm signature (unknowns arguments) Γ s) (.op (.inr (.mk i)) as) r)
          else none
      else (formVar x s Γ xs).map .var
  | .term f, spine, Γ, xs, s => match known : signature f with
      | none => none
      | some d => if r : d.resultSort = s then
          if ((boundPositions d.arguments).map (partName spine)).Nodup then
            (formArgs d.arguments spine Γ xs (regularPositions d.arguments)).map fun as =>
              .op (.inl ⟨f, d, known, r⟩) as
          else none
        else none
  | .app g a, spine, Γ, xs, s => form signature arguments g (⟨nameOf a, form signature arguments a []⟩ :: spine) Γ xs s

section
variable {signature : TermSignature} {arguments : Context}

/-- The arguments of an application as parts. -/
def parts (signature : TermSignature) (arguments : Context) (as : List Preterm) :
    List (Part signature (unknowns arguments)) := as.map fun a => ⟨nameOf a, form signature arguments a []⟩

theorem form_applyArgs (g : Preterm) (as : List Preterm) (spine : List (Part signature (unknowns arguments))) :
    form signature arguments (applyArgs g as) spine = form signature arguments g (parts signature arguments as ++ spine) := by
  induction as generalizing g with
  | nil => rfl
  | cons a as ih => exact ih (.app g a)

theorem partName_parts (as : List Preterm) : partName (parts signature arguments as) = namesOf as := by
  funext v
  simp only [partName, parts, namesOf, List.getElem?_map]
  cases as[v]? <;> rfl

theorem form_term {f : Nat} {spine : List (Part signature (unknowns arguments))} {Γ xs : List Nat} {s : Nat}
    {t : TableTerm signature (unknowns arguments) Γ s} (h : form signature arguments (.term f) spine Γ xs s = some t) :
    ∃ (d : TermDecl) (known : signature f = some d) (r : d.resultSort = s) (as : _),
      ((boundPositions d.arguments).map (partName spine)).Nodup ∧
        formArgs d.arguments spine Γ xs (regularPositions d.arguments) = some as ∧
          t = .op (.inl ⟨f, d, known, r⟩) as := by
  rw [form] at h
  split at h
  · exact nomatch h
  · next d known =>
    split at h
    · next r =>
      split at h
      · next distinct =>
        obtain ⟨as, found, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨d, known, r, as, distinct, found, rfl⟩
      · exact nomatch h
    · exact nomatch h

/-! ## The terms that occur -/

theorem formNames_uses {W : Type} {e : W → List Nat × Nat} (P : Nat → Prop) (Γ xs : List Nat) : ∀ (ys : List Nat) {as},
    formNames (signature := signature) (e := e) arguments Γ xs ys = some as → ArgumentsUseOnly P as
  | [], _, h => by obtain rfl := Option.some.inj h; trivial
  | y :: ys, as, h => by
    obtain ⟨v, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rest, found, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨trivial, formNames_uses P Γ xs ys found⟩

theorem formArgs_uses {W : Type} {e : W → List Nat × Nat} {P : Nat → Prop} {spine : List (Part signature e)}
    (given : ∀ p ∈ spine, ∀ Γ xs s t, p.form Γ xs s = some t → UsesOnly P t) {declared : Context} (Γ xs : List Nat) :
    ∀ (us : List Nat) {as}, formArgs declared spine Γ xs us = some as → ArgumentsUseOnly P as
  | [], _, h => by obtain rfl := Option.some.inj h; trivial
  | u :: us, as, h => by
    obtain ⟨part, member, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t, formed, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rest, found, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨given part (List.mem_of_getElem? member) _ _ _ t formed, formArgs_uses given Γ xs us found⟩

/-- **A form uses only the terms of its expression.** -/
theorem form_uses {P : Nat → Prop} : ∀ (e : Preterm) (spine : List (Part signature (unknowns arguments))),
    SymbolsWithin P e → (∀ p ∈ spine, ∀ Γ xs s t, p.form Γ xs s = some t → UsesOnly P t) →
      ∀ Γ xs s t, form signature arguments e spine Γ xs s = some t → UsesOnly P t
  | .var x, spine, _, _, Γ, xs, s, t, h => by
    rw [form] at h
    split at h
    · obtain ⟨as, found, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · next r =>
        subst r
        obtain rfl := Option.some.inj h
        exact formNames_uses P Γ xs _ found
      · exact nomatch h
    · obtain ⟨v, _, rfl⟩ := Option.map_eq_some_iff.mp h
      trivial
  | .term f, spine, within, given, Γ, xs, s, t, h => by
    obtain ⟨d, known, r, as, _, found, rfl⟩ := form_term h
    exact ⟨within, formArgs_uses given Γ xs _ found⟩
  | .app g a, spine, within, given, Γ, xs, s, t, h => by
    refine form_uses g _ within.1 (fun p member => ?_) Γ xs s t h
    rcases List.mem_cons.mp member with rfl | member
    · exact form_uses a [] within.2 (fun _ h => by simp at h)
    · exact given p member
end

end Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
