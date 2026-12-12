module

public import Mettapedia.Languages.Lean.Spec.CheckDecl
public import Mettapedia.Languages.Lean.Spec.AdmissionControls

/-!
# Controls for the declaration check

Positive controls, decided by the kernel under both projection policies and admitted in the
specification by `checkDecls_sound`:

* a small prelude under the permissive policy (`mini_admitted`): `Nat`; a definition
  `two := Nat.succ (Nat.succ Nat.zero)`; `Eq`; a theorem `two = Nat.succ (Nat.succ Nat.zero)`
  proved by `Eq.refl two`, which needs `two` unfolded; the quotient; an opaque constant; and an
  axiom;
* the three standard axioms under the standard policy (`std_admitted`): `Eq`, `Iff`, `propext`,
  `Nonempty`, `Classical.choice`, the quotient and `Quot.sound`, each axiom with its canonical
  statement over the installed constants. Fuel bounds the depth of the checker's recursion, and
  `Quot.sound`'s statement, six binders deep, needs fuel 11;
* a partial definition under a policy that allows them (`partial_allowed`), an unsafe opaque
  constant under one that allows unsafe declarations (`unsafe_opaque_allowed`).

Negative controls, one or more of each kind, decided by the kernel: an axiom outside the
whitelist (`axiom_unlisted_refused`), `propext` at a statement other than its canonical one
(`propext_wrong_refused`), an unsafe axiom (`axiom_unsafe_refused`) and an axiom whose type is
not closed (`axiom_open_refused`); a definition at a type its value does not have
(`defn_wrong_type_refused`), a partial definition (`defn_partial_refused`), a definition whose
name is taken (`defn_clash_refused`) and one with a universe parameter out of scope
(`defn_levels_refused`); a theorem whose statement is not a proposition
(`thm_not_prop_refused`); an unsafe opaque constant (`opaque_unsafe_refused`); the quotient
before `Eq` (`quot_before_eq_refused`) and a second time (`quot_twice_refused`); and an inductive
type declared twice (`induct_twice_refused`).
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

open Lean4Lean Block Check

namespace CheckDeclControls

/-! ## Terms -/

def natT : Expr := .const natName []
def zeroT : Expr := .const natZeroName []
def succT (e : Expr) : Expr := .app (.const natSuccName []) e
def twoT : Expr := .const `two []
/-- `@Eq.{1} Nat a b`. -/
def eqNat (a b : Expr) : Expr := .app (.app (.app (.const eqName [.succ .zero]) natT) a) b
/-- `@Eq.refl.{1} Nat a`. -/
def reflNat (a : Expr) : Expr := .app (.app (.const eqReflName [.succ .zero]) natT) a

/-- Lean's `Nonempty`: `class inductive Nonempty (α : Sort u) : Prop | intro (val : α)`. -/
def nonemptyDecl : InductDecl where
  uvars := 1
  params := [.sort (.param 0)]
  types := [{ name := nonemptyName, type := canonicalNonemptyType, indices := [], level := .zero,
              ctors := [⟨nonemptyIntroName, [.sort (.param 0)],
                [⟨.bvar 0, .bvar 0, .param 0, .nonrecursive⟩], []⟩] }]

/-! ## Positive controls -/

/-- `Nat`, a definition, `Eq`, a theorem by unfolding, the quotient, an opaque constant and an
axiom. -/
def miniPrelude : List Decl :=
  [.inductDecl false natDecl,
   .defnDecl `two 0 natT (succT (succT zeroT)) .safe,
   .inductDecl false eqDecl,
   .thmDecl `two_eq 0 (eqNat twoT (succT (succT zeroT))) (reflNat twoT),
   .quotDecl,
   .opaqueDecl `three 0 natT (succT twoT) false,
   .axiomDecl `two_eq_zero 0 (eqNat twoT zeroT) false]

theorem mini_checked (pg : ProjGuardPolicy) :
    checkDecls true pg {} 8 [] false [] miniPrelude = true := by
  cases pg <;> decide +kernel

theorem mini_admitted (pg : ProjGuardPolicy) :
    TypedEnvExt true pg {} (envOf [] false, fun _ => False)
      (Decl.envs miniPrelude (envOf [] false, fun _ => False)) :=
  checkDecls_sound (fun _ h => by cases h) (mini_checked pg)

/-- `Eq`, `Iff`, `propext`, `Nonempty`, `Classical.choice`, the quotient and `Quot.sound`. -/
def stdPrelude : List Decl :=
  [.inductDecl false eqDecl,
   .inductDecl false StdAxioms.iffDecl,
   .axiomDecl propextName 0 canonicalPropextType false,
   .inductDecl false nonemptyDecl,
   .axiomDecl choiceName 1 canonicalChoiceType false,
   .quotDecl,
   .axiomDecl quotSoundName 1 canonicalQuotSoundType false]

theorem std_checked (pg : ProjGuardPolicy) :
    checkDecls true pg .standard 12 [] false [] stdPrelude = true := by
  cases pg <;> decide +kernel

theorem std_admitted (pg : ProjGuardPolicy) :
    TypedEnvExt true pg .standard (envOf [] false, fun _ => False)
      (Decl.envs stdPrelude (envOf [] false, fun _ => False)) :=
  checkDecls_sound (fun _ h => by cases h) (std_checked pg)

/-- `Nat`'s records, the newest first. -/
def natR : List ConstInfo := (blockInfos natDecl false).reverse

theorem partial_allowed (pg : ProjGuardPolicy) :
    checkDecl true pg { allowPartial := true } (envOf natR false) (blockEqns natDecl false) [] 8
      (.defnDecl `p 0 natT zeroT .partial) = true := by
  cases pg <;> decide +kernel

theorem unsafe_opaque_allowed (pg : ProjGuardPolicy) :
    checkDecl true pg { allowUnsafe := true } (envOf natR false) (blockEqns natDecl false) [] 8
      (.opaqueDecl `o 0 natT zeroT true) = true := by
  cases pg <;> decide +kernel

/-! ## Negative controls -/

/-- `Eq` and `Iff`, the newest first. -/
def eqIffR : List ConstInfo :=
  (blockInfos eqDecl false ++ blockInfos StdAxioms.iffDecl false).reverse

theorem axiom_unlisted_refused (pg : ProjGuardPolicy) :
    checkDecl true pg .standard (envOf eqIffR false) [] [] 8
      (.axiomDecl `ax 0 (.sort .zero) false) = false := by
  cases pg <;> decide +kernel

theorem propext_wrong_refused (pg : ProjGuardPolicy) :
    checkDecl true pg .standard (envOf eqIffR false) [] [] 8
      (.axiomDecl propextName 0 (.sort .zero) false) = false := by
  cases pg <;> decide +kernel

theorem axiom_unsafe_refused (pg : ProjGuardPolicy) :
    checkDecl true pg {} (envOf natR false) [] [] 8 (.axiomDecl `ax 0 natT true) = false := by
  cases pg <;> decide +kernel

theorem axiom_open_refused (pg : ProjGuardPolicy) :
    checkDecl true pg {} (envOf natR false) [] [] 8 (.axiomDecl `ax 0 (.bvar 0) false) = false := by
  cases pg <;> decide +kernel

theorem defn_wrong_type_refused (pg : ProjGuardPolicy) :
    checkDecl true pg {} (envOf natR false) (blockEqns natDecl false) [] 8
      (.defnDecl `bad 0 natT natT .safe) = false := by
  cases pg <;> decide +kernel

theorem defn_partial_refused (pg : ProjGuardPolicy) :
    checkDecl true pg {} (envOf natR false) (blockEqns natDecl false) [] 8
      (.defnDecl `p 0 natT zeroT .partial) = false := by
  cases pg <;> decide +kernel

theorem defn_clash_refused (pg : ProjGuardPolicy) :
    checkDecl true pg {} (envOf natR false) (blockEqns natDecl false) [] 8
      (.defnDecl natZeroName 0 natT zeroT .safe) = false := by
  cases pg <;> decide +kernel

theorem defn_levels_refused (pg : ProjGuardPolicy) :
    checkDecl true pg {} (envOf natR false) (blockEqns natDecl false) [] 8
      (.defnDecl `T 0 (.sort (.succ (.param 0))) (.sort (.param 0)) .safe) = false := by
  cases pg <;> decide +kernel

theorem thm_not_prop_refused (pg : ProjGuardPolicy) :
    checkDecl true pg {} (envOf natR false) (blockEqns natDecl false) [] 8
      (.thmDecl `t 0 natT zeroT) = false := by
  cases pg <;> decide +kernel

theorem opaque_unsafe_refused (pg : ProjGuardPolicy) :
    checkDecl true pg {} (envOf natR false) (blockEqns natDecl false) [] 8
      (.opaqueDecl `o 0 natT zeroT true) = false := by
  cases pg <;> decide +kernel

theorem quot_before_eq_refused (pg : ProjGuardPolicy) :
    checkDecl true pg {} (envOf natR false) [] [] 8 .quotDecl = false := by
  cases pg <;> decide +kernel

theorem quot_twice_refused (pg : ProjGuardPolicy) :
    checkDecl true pg {} (envOf (quotInfos.reverse ++ (blockInfos eqDecl false).reverse) true) [] []
      8 .quotDecl = false := by
  cases pg <;> decide +kernel

theorem induct_twice_refused (pg : ProjGuardPolicy) :
    checkDecl true pg {} (envOf natR false) (blockEqns natDecl false) [] 8
      (.inductDecl false natDecl) = false := by
  cases pg <;> decide +kernel

end CheckDeclControls

end Mettapedia.Languages.Lean.Spec
