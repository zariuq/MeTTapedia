module

public import Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource.Page
public import Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource.Comparison

/-!
# The page's theory `HOL`

The first theory on the page has propositions, functions, `(=)`, `f x`, `λx. t` and ten inferences. It has no
operations and no axioms besides. This file reads it by itself and compares it with the ten inference operations
of HOL Light's kernel, without axioms.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.OpenTheory

namespace Primitive

/-- The page's theory `HOL` by itself: what the file declares before the connectives. -/
def module : ParametricAssembly.Entry ParametricDeclarations.Batch :=
  { HOLLogic.module with target := ["HOL"], nodes := HOLLogic.module.nodes.take 1 }

/-- Its sort formers: `Bool` and `Fun(A,B)`. -/
def families : List ParametricDecode.Family := [⟨.plain "Bool", []⟩, ⟨.plain "Fun", ["A","B"]⟩]

/-- Its signature, as the kernel reads it from the file. -/
def page : ParametricDecode.Context :=
  ((ParametricDeclarations.readNamed [] module).toOption.get (by decide +kernel)).declarations

theorem families_eq : page.families = families := by kernel_reflexivity

/-- Its inferences as they are written on the page. -/
def rules : List (Scheme (ParametricDecode.heads families) ParametricDecode.Rule) :=
  (families_eq ▸ page.signature : ParametricDecode.Declarations (ParametricDecode.heads families)).rules

end Primitive

/-- HOL Light's primitive logic: the page's theory `HOL`. -/
def primitive : Extension where
  H := ParametricDecode.heads Primitive.families
  bool_arity := by decide +kernel
  fn_arity := by decide +kernel
  operations := []
  rules := Primitive.rules

theorem Primitive.page_read : ParametricDeclarations.readNamed [] Primitive.module =
    .ok ⟨["HOL"], ⟨Primitive.families, signature primitive⟩⟩ := by
  kernel_reflexivity

/-- **What the loader reads for this theory**: these sorts, operations, judgments and inferences. -/
theorem Primitive.language_eq : (ParametricDeclarations.read [] Primitive.module).map ParametricAssembly.Export.declarations =
    .ok ⟨Primitive.families, signature primitive⟩ :=
  congrArg (Except.map ParametricAssembly.Export.declarations) (ParametricDeclarations.read_of_named Primitive.page_read)

/-- **Its inferences are the ten on the page**, with the sort arguments that the reader finds. -/
theorem Primitive.inferences_read : FamilyFormation.readings (signature primitive) = .ok (core primitive) := by
  kernel_reflexivity

/-! ## The comparison with the kernel -/

instance : Types primitive where
  base _ := none

instance : Operations primitive where
  former i := i.elim0
  respects _ _ := fun i => i.elim0

instance : Names primitive where
  own _ := none
  own_kind h := nomatch h
  own_fixed h := nomatch h
  Known := Empty
  constant := nofun
  sort := nofun
  value := nofun
  value_bind := nofun
  determined {c} := nomatch c
  apart := nofun

/-- **The page's theory `HOL` and HOL Light's ten inferences without axioms say the same.** -/
theorem primitive_matches [DecidableEq AtomicTy] : Matches primitive [] fun _ => False where
  reads := Primitive.inferences_read.trans (congrArg Except.ok (List.append_nil _).symm)
  holds _ _ _ mem := absurd mem List.not_mem_nil
  axioms _ _ impossible := impossible.elim
  operations _ _ _ n inside := absurd (show n + 3 < 3 from inside) (by omega)
  written _ c := nomatch c
  known c := nomatch c

/-- The theory writes every constant as it is. -/
theorem primitive_new (S : Constants primitive) (x : S.frame.Names) : S.New x := fun c => nomatch c

end Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource
