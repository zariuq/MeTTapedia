module

public import Mettapedia.Languages.Lean.KernelModule.DeclarationOutput

/-!
# Standalone type and sort queries

The syntactic inference operations answer a different question from checking a
declaration. A returned type or universe has a typing derivation. A computation
that produces no type can miss even a single beta conversion.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.KernelModule.DerivedAnswer

open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Check

variable {h : Host} {k f g e w : KVal} {K : Setting} {fuel : Nat} {Γ : List LocalDecl}
  {term A : Expr} {eqs : Equation → Prop}

/-- At the indicated setting and binder context, a positive type query
proves an exact typing judgment. -/
theorem type_of (proof : DerivedAnswer h "chk.infer" [k,f,g,e] w)
    (setting : Read.kx h k = some K) (budget : Read.num f = some fuel)
    (scope : Read.ctx h g = some Γ) (readTerm : Read.expr h e = some term)
    (answer : Read.opt (Read.expr h) w = some (some A)) :
    TypedHasType K.ext K.pg K.E eqs K.U K.safety Γ term A := by
  have result := proof.read rfl
  rw [Infer.Heads.chkInfer (S := specs h) (h := h) (F := formers h)] at result
  exact infer_sound (Option.some.inj
    ((result K fuel Γ term setting budget scope readTerm).symm.trans answer))

/-- The sort operation reports the inferred universe only at a sort. -/
theorem sort_of {u : Lean4Lean.VLevel} (proof : DerivedAnswer h "chk.inferSort" [k,f,g,e] w)
    (setting : Read.kx h k = some K) (budget : Read.num f = some fuel)
    (scope : Read.ctx h g = some Γ) (readTerm : Read.expr h e = some term)
    (answer : Read.res Read.level w = some (.ok u)) :
    TypedHasType K.ext K.pg K.E eqs K.U K.safety Γ term (.sort u) := by
  have result := proof.read rfl
  rw [Infer.Heads.chkInferSort (S := specs h) (h := h) (F := formers h)] at result
  have found := Option.some.inj
    ((result K fuel Γ term setting budget scope readTerm).symm.trans answer)
  apply infer_sound (fuel := fuel)
  cases v : infer K.ext K.E K.U K.safety fuel Γ term with
  | none => rw [v] at found; contradiction
  | some T =>
    rw [v] at found
    cases T <;> simp only [Infer.inferSortOf] at found <;> cases found
    rfl

/-- Name resolution and declaration lookup are separate operations. A
well-read list of reserved keys determines all its names, including those
whose declarations have yet to be installed. -/
theorem resolves_names {keys out : KVal} {names : List Lean.Name}
    (proof : DerivedAnswer h "lean.names" [keys] out)
    (input : Read.leanKeys keys = some names) :
    Read.opt (Read.names h) out = some (some names) := by
  have result := proof.read rfl
  rw [Consts.Heads.leanNames (S := specs h) (h := h)] at result
  exact result names input

theorem no_missing_keys {keys : KVal} {names : List Lean.Name}
    (input : Read.leanKeys keys = some names) :
    ¬ DerivedAnswer h "lean.names" [keys] (.atom "opt.none") := by
  intro proof
  have bad := proof.resolves_names input
  change some (none : Option (List Lean.Name)) = some (some names) at bad
  cases Option.some.inj bad

/-- The actual literal requests exclude both missing-key continuations.
A lookup of the resolved name in the environment can still be negative. -/
theorem literal_keys (h : Host) :
    let keys := fun tags : List String =>
      KVal.ListPrefix.encode "keys.nil" "keys.cons" (tags.map KVal.atom)
    ¬ DerivedAnswer h "lean.names" [keys ["kn.nat", "kn.natZero", "kn.natSucc"]]
        (.atom "opt.none") ∧
    ¬ DerivedAnswer h "lean.names"
        [keys ["kn.string", "kn.stringOfList", "kn.char", "kn.charOfNat", "kn.list",
          "kn.listNil", "kn.listCons"]] (.atom "opt.none") := by
  intro keys
  exact ⟨no_missing_keys (names := [natName, natZeroName, natSuccName]) rfl,
    no_missing_keys (names := [stringName, stringOfListName, charName, charOfNatName,
      listName, listNilName, listConsName]) rfl⟩

/-- A variable has type `(fun X : Type => X) Prop`. The identity on
propositions accepts it by beta conversion. Inference compares the two
domain expressions literally and computes no type at any depth. -/
theorem conversion_needed (K : Setting) :
    let P := Expr.sort .zero
    let T := Expr.sort (.succ .zero)
    let B := Expr.app (.lam T (.bvar 0)) P
    let x := Expr.app (.lam P (.bvar 0)) (.bvar 0)
    TypedHasType K.ext K.pg K.E eqs K.U K.safety [.cdecl B] x P ∧
      ∀ n, infer K.ext K.E K.U K.safety n [.cdecl B] x = none := by
  intro P T B x
  have unfolds : TypedDefEq K.ext K.pg K.E eqs K.U K.safety [.cdecl B] B P T :=
    .beta (B := T) (.bvar (.zeroC (ty := T))) (.sortDF trivial trivial rfl)
  have arg : TypedHasType K.ext K.pg K.E eqs K.U K.safety [.cdecl B] (.bvar 0) P :=
    .defeqDF unfolds (.bvar (.zeroC (ty := B)))
  refine ⟨.appDF (B := P) (.lamDF (.sortDF trivial trivial rfl) (.bvar (.zeroC (ty := P)))) arg, ?_⟩
  intro n
  match n with
  | 0 | 1 | 2 | _ + 3 => rfl

#print axioms type_of
#print axioms sort_of
#print axioms conversion_needed
#print axioms resolves_names
#print axioms literal_keys

end Mettapedia.Languages.Lean.KernelModule.DerivedAnswer
