module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ReferenceSpecification.Principal

/-!
# Which raw terms are erasures

Erasure (`erase`) is one to one on the terms of a context (`erase_injective`). This file says what
its image is, by a condition on raw terms alone (`Erasure`):
* an index below the binders around it;
* a symbol other than the two markers `@apply` and `@text`, applied to erasures;
* a binder around an erasure;
* a literal or a name;
* the unknown of a metavariable applied to as many erasures as the metavariable has parameters,
  written `(@apply $F …)` with the arguments in the specification's order, or the plain unknown
  where there are none.

Every erasure meets the condition (`erasure_erase`). Every raw term that meets it is the erasure of
a term of a context of the right length (`exists_erase_of_erasure`). So a firing whose terms meet
it is read back as a firing of the calculus, and one arity per unknown is exactly what reading back
needs.

Controls: an unknown applied to fewer arguments than its parameters is no erasure
(`Controls.short_not_erasure`); `(@text $x)` is no erasure (`Controls.text_not_erasure`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ReferenceSpecification

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open TCalcSpec.HigherOrder

section Erasure

variable {V : Type}

/-- **A raw term that is an erasure** below `d` binders, for unknowns read through `key` with the
parameters `decl` gives them. -/
inductive Erasure (key : V → TCalcSpec.VarKey) (decl : V → MetaArity tcalcSignature) :
    Nat → Raw → Prop
  | bvar {d i : Nat} : i < d → Erasure key decl d (.bvar i)
  | symbol {d : Nat} (f : Symbol) {args : List Raw} :
      (∀ a ∈ args, Erasure key decl d a) → Erasure key decl d (.app f.1 args)
  | lam {d : Nat} {b : Raw} : Erasure key decl (d + 1) b → Erasure key decl d (.lam b)
  | code {d : Nat} (i : Int) : Erasure key decl d (.code i)
  | str {d : Nat} (s : String) : Erasure key decl d (.str s)
  | name {d : Nat} (i : Nat) : Erasure key decl d (.name i)
  | fresh {d : Nat} (i : Nat) : Erasure key decl d (.fresh i)
  | applied {d : Nat} (v : V) {args : List Raw} : args.length = (decl v).1.length →
      (∀ a ∈ args, Erasure key decl d a) → Erasure key decl d (metaApp (key v) args)

variable (key : V → TCalcSpec.VarKey) {decl : V → MetaArity tcalcSignature}

mutual
/-- **Every erasure meets the condition.** -/
theorem erasure_erase : ∀ {Γ : Ctx tcalcSignature} {s : Unit}
    (t : Term (signature tcalcSignature decl) Γ s), Erasure key decl Γ.length (erase key t)
  | _, _, .var v => .bvar (varIndex_lt v)
  | _, _, .op (.inl (.app f n)) args =>
      .symbol f (erasure_eraseArgs args (binderFree_replicate n))
  | Γ, _, .op (.inl .lam) (.cons body .nil) =>
      .lam (d := Γ.length) (erasure_erase body)
  | _, _, .op (.inl (.code i)) _ => .code i
  | _, _, .op (.inl (.str s)) _ => .str s
  | _, _, .op (.inl (.name i)) _ => .name i
  | _, _, .op (.inl (.fresh i)) _ => .fresh i
  | _, _, .op (.inr (.mk v)) args =>
      .applied v (by rw [eraseArgs_length, List.length_map])
        (erasure_eraseArgs args (binderFree_params _))

theorem erasure_eraseArgs : ∀ {as : List (List Unit × Unit)} {Γ : Ctx tcalcSignature}
    (args : Args (signature tcalcSignature decl) as Γ), BinderFree as →
    ∀ a ∈ eraseArgs key args, Erasure key decl Γ.length a
  | _, _, .nil, _, _, member => by simp [eraseArgs] at member
  | _, _, .cons (bs := []) head tail, free, a, member => by
      simp only [eraseArgs, List.mem_cons] at member
      rcases member with same | later
      · rw [same]
        exact erasure_erase head
      · exact erasure_eraseArgs tail (binderFree_tail free) a later
  | _, _, .cons (bs := _ :: _) _ _, free, _, _ =>
      absurd (free _ (List.mem_cons_self ..)) (List.cons_ne_nil _ _)
end

/-- Arguments for parameters, built from their erasures. -/
theorem exists_args_params {Γ : Ctx tcalcSignature} : ∀ (ps : List Unit) (L : List Raw),
    L.length = ps.length →
    (∀ a ∈ L, ∃ u : Term (signature tcalcSignature decl) Γ (), erase key u = a) →
    ∃ A : Args (signature tcalcSignature decl) (ps.map fun b => ([], b)) Γ, eraseArgs key A = L
  | [], [], _, _ => ⟨.nil, rfl⟩
  | _ :: ps, a :: L, counted, each => by
      obtain ⟨u, erased⟩ := each a (List.mem_cons_self ..)
      obtain ⟨A, rest⟩ := exists_args_params ps L (by simpa using counted)
        (fun b member => each b (List.mem_cons_of_mem _ member))
      exact ⟨.cons u A, by simp only [eraseArgs, erased, rest]⟩
  | [], _ :: _, counted, _ => by simp at counted
  | _ :: _, [], counted, _ => by simp at counted

/-- Arguments of a symbol, built from their erasures. -/
theorem exists_args_replicate {Γ : Ctx tcalcSignature} : ∀ (n : Nat) (L : List Raw),
    L.length = n →
    (∀ a ∈ L, ∃ u : Term (signature tcalcSignature decl) Γ (), erase key u = a) →
    ∃ A : Args (signature tcalcSignature decl) (List.replicate n ([], ())) Γ, eraseArgs key A = L
  | 0, [], _, _ => ⟨.nil, rfl⟩
  | n + 1, a :: L, counted, each => by
      obtain ⟨u, erased⟩ := each a (List.mem_cons_self ..)
      obtain ⟨A, rest⟩ := exists_args_replicate n L (by simpa using counted)
        (fun b member => each b (List.mem_cons_of_mem _ member))
      exact ⟨.cons u A, by simp only [eraseArgs, erased, rest]⟩
  | 0, _ :: _, counted, _ => by simp at counted
  | _ + 1, [], counted, _ => by simp at counted

/-- **Every raw term that meets the condition is an erasure**: below `d` binders it is the erasure
of a term of any context of length `d`. -/
theorem exists_erase_of_erasure : ∀ {d : Nat} {t : Raw}, Erasure key decl d t →
    ∀ (Γ : Ctx tcalcSignature), Γ.length = d →
      ∃ u : Term (signature tcalcSignature decl) Γ (), erase key u = t := by
  intro d t erasure
  induction erasure with
  | @bvar _ i inside =>
      intro Γ depth
      subst depth
      refine ⟨.var ((varsOf Γ)[i]'(by rw [varsOf_length]; exact inside)), ?_⟩
      show TCalcSpec.Term.bvar (varIndex _) = _
      rw [varIndex_varsOf]
  | symbol f _ each =>
      intro Γ depth
      obtain ⟨A, erased⟩ := exists_args_replicate key _ _ rfl (fun a member => each a member Γ depth)
      exact ⟨.op (.inl (.app f _)) A, by
        show TCalcSpec.Term.app f.1 (eraseArgs key A) = _
        rw [erased]⟩
  | lam _ inner =>
      intro Γ depth
      obtain ⟨body, erased⟩ := inner (() :: Γ) (by simp [depth])
      exact ⟨.op (.inl .lam) (.cons body .nil), by
        show TCalcSpec.Term.lam (erase key body) = _
        rw [erased]⟩
  | code i => exact fun Γ _ => ⟨.op (.inl (.code i)) .nil, rfl⟩
  | str s => exact fun Γ _ => ⟨.op (.inl (.str s)) .nil, rfl⟩
  | name i => exact fun Γ _ => ⟨.op (.inl (.name i)) .nil, rfl⟩
  | fresh i => exact fun Γ _ => ⟨.op (.inl (.fresh i)) .nil, rfl⟩
  | applied v counted _ each =>
      intro Γ depth
      obtain ⟨A, erased⟩ := exists_args_params key (decl v).1 _ counted
        (fun a member => each a member Γ depth)
      exact ⟨.op (.inr (.mk v)) A, by
        show metaApp (key v) (eraseArgs key A) = _
        rw [erased]⟩

/-- **The image of erasure**: a raw term is the erasure of a term of a context exactly when it meets
the condition below as many binders. -/
theorem exists_erase_iff (Γ : Ctx tcalcSignature) (t : Raw) :
    (∃ u : Term (signature tcalcSignature decl) Γ (), erase key u = t) ↔
      Erasure key decl Γ.length t := by
  constructor
  · rintro ⟨u, rfl⟩
    exact erasure_erase key u
  · intro erasure
    exact exists_erase_of_erasure key erasure Γ rfl

end Erasure

/-! ## Controls -/

namespace Controls

/-- One metavariable with two parameters. -/
abbrev twoParameters : Unit → MetaArity tcalcSignature := fun _ => ([(), ()], ())

/-- **An unknown applied to fewer arguments than its parameters is no erasure.** -/
theorem short_not_erasure :
    ¬ Erasure (fun _ : Unit => TCalcSpec.VarKey.vLocal 0) twoParameters 0
      (.app "@apply" [.loc 0, .code 1]) := by
  intro erasure
  generalize same : (TCalcSpec.Term.app "@apply" [.loc 0, .code 1] : Raw) = t at erasure
  cases erasure with
  | symbol f _ => exact f.2.1 (TCalcSpec.Term.app.inj same).1.symm
  | @applied _ v args counted _ =>
      cases args with
      | nil => simp [metaApp, hoTermOfKey] at same
      | cons a rest =>
          simp only [metaApp, TCalcSpec.Term.app.injEq, List.cons.injEq, true_and] at same
          have lengths := congrArg List.length same.2
          simp only [List.length_reverse, List.length_cons, List.length_nil] at lengths
          change (a :: rest).length = 2 at counted
          simp only [List.length_cons] at counted
          omega
  | bvar _ => cases same
  | lam _ => cases same
  | code _ => cases same
  | str _ => cases same
  | name _ => cases same
  | fresh _ => cases same

/-- **Copied text is no erasure.** -/
theorem text_not_erasure :
    ¬ Erasure (fun _ : Unit => TCalcSpec.VarKey.vLocal 0) twoParameters 0
      (.app "@text" [.loc 0]) := by
  intro erasure
  generalize same : (TCalcSpec.Term.app "@text" [.loc 0] : Raw) = t at erasure
  cases erasure with
  | symbol f _ => exact f.2.2 (TCalcSpec.Term.app.inj same).1.symm
  | @applied _ v args counted _ =>
      cases args with
      | nil => simp [metaApp, hoTermOfKey] at same
      | cons a rest => simp [metaApp] at same
  | bvar _ => cases same
  | lam _ => cases same
  | code _ => cases same
  | str _ => cases same
  | name _ => cases same
  | fresh _ => cases same

end Controls

#print axioms erasure_erase
#print axioms exists_erase_of_erasure
#print axioms exists_erase_iff
#print axioms Controls.short_not_erasure
#print axioms Controls.text_not_erasure

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ReferenceSpecification
