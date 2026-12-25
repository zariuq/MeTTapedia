module

public import Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.RuleDefinitions
public import Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.WrittenTerms
public meta import Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.Claims
import all Init.Data.Repr

/-!
# The sorts of the kernel's page and the values
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.RuleValues

open Mettapedia.GSLT
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.LFTyping (Ctx lift subst0)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.GSLT.Dedukti (Theory Conv RuleTypingLaws)
open Mettapedia.OSLF.Binding hiding instantiate Ctx
open GuardedPremises (Query Facts)
open CodedDerivations
open ParametricDecode (Declarations)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

/-! ## The sorts of the operations -/

/-- Whether an operation has a result of the sort `Universe` only if it is `Type` or `Kind`, and binders of the sort
`Expr` only. -/
def operationFits (i : Nat) (c : OperationCode) : Bool :=
  (match c.result with
    | .former 1 [] => Nat.blt i 2
    | .former _ [] => true
    | _ => false) &&
  c.fields.all fun a => a.1.all fun
    | .former 0 [] => true
    | _ => false

theorem operations_fit : (table.operations.zipIdx.all fun c => operationFits c.2 c.1) = true := by kernel_reflexivity

section
variable {V : Type} {x : V → Nat}

/-- An operation of the page stands in the table. -/
theorem operation_there (i : Fin kernel.constructors.length) :
    table.operations[i.val]? = some (codeOperation pageNumbers i) := by
  have same : (Places.fin kernel.constructors.length).all.map (codeOperation pageNumbers) = table.operations :=
    congrArg DefinitionCode.operations table_eq
  rw [← same]
  exact (List.getElem?_map ..).trans (congrArg (Option.map _) ((Places.fin kernel.constructors.length).found i))

theorem operation_fits (i : Fin kernel.constructors.length) :
    operationFits i.val (codeOperation pageNumbers i) = true :=
  List.all_eq_true.mp operations_fit (_, i.val) (List.mem_zipIdx_iff_getElem?.mpr (operation_there i))

/-- The sort arguments of an operation. -/
theorem arguments_are {names : List String} (τ : Parameter names → Ty K V) :
    SortsAre formers (Listed.parameters names).number x (codeArguments pageNumbers x τ) τ := fun v =>
  (List.getElem?_map ..).trans (congrArg (Option.map _) ((Listed.parameters names).found v))

/-- Only `Type` and `Kind` have the sort `Universe`. -/
theorem result_universe (i : Fin kernel.constructors.length)
    (τ : Parameter ((Schemes.ofList kernel.constructors).entry i).names → Ty K V)
    (same : codeTy formers x (((Schemes.ofList kernel.constructors).entry i).body.result.subst τ) = universeCode) :
    i.val < 2 := by
  have fits := (Bool.and_eq_true_iff.mp (operation_fits i)).1
  have result := codeTy_subst (F := formers) (arguments_are (x := x) τ)
    ((Schemes.ofList kernel.constructors).entry i).body.result
  rw [same] at result
  change (codeOperation pageNumbers i).result.subst _ = _ at result
  generalize (codeOperation pageNumbers i).result = q at fits result
  match q, fits with
  | .former 0 [], _ => exact nomatch result
  | .former 1 [], fits => exact Nat.blt_eq.mp fits
  | .former (n + 2) [], _ => exact nomatch result

/-- All binders of an operation have the sort `Expr`. -/
theorem binder_expr (i : Fin kernel.constructors.length)
    (τ : Parameter ((Schemes.ofList kernel.constructors).entry i).names → Ty K V)
    {f : Parametric.Field (Ty K (Parameter ((Schemes.ofList kernel.constructors).entry i).names))}
    (there : f ∈ ((Schemes.ofList kernel.constructors).entry i).body.fields) {b} (mem : b ∈ f.arity.1) :
    codeTy formers x (b.subst τ) = .former 0 [] := by
  have fits := (Bool.and_eq_true_iff.mp (operation_fits i)).2
  have field := List.all_eq_true.mp fits _ (List.mem_map_of_mem there)
  have binder := List.all_eq_true.mp field _ (List.mem_map_of_mem mem)
  have code := codeTy_subst (F := formers) (arguments_are (x := x) τ) b
  rw [← code]
  change (match codeTy formers (Listed.parameters _).number b with
    | .former 0 [] => true
    | _ => false) = true at binder
  generalize codeTy formers (Listed.parameters _).number b = q at binder ⊢
  match q, binder with
  | .former 0 [], _ => rfl
end

/-! ## Values and sorts -/

section
variable {told used : Theory} {static : String → Prop} (L : RuleTypingLaws told used static) (name : Nat → String)
  {V : Type} {x : V → Nat} {m : (names (V := V)).Names → Nat}

/-- The operations `Type` and `Kind` stand for sorts of the calculus. -/
theorem operation_sort {i : Nat} (small : i < 2) (fields : List (Nat × Value)) :
    ∃ s, (operationValue i fields).term = .srt s := by
  match i, small, fields with
  | 0, _, [] => exact ⟨.type, rfl⟩
  | 1, _, [] => exact ⟨.kind, rfl⟩
  | 0, _, _ :: _ => exact ⟨.type, rfl⟩
  | 1, _, _ :: _ => exact ⟨.type, rfl⟩

/-- **The value of an expression of the sort `Universe` is a sort of the calculus.** -/
theorem sorted : (model L name).Sorted (B := names) pageNumbers x m := fun p fields same =>
  match p, same with
  | ⟨_, .inl ⟨.declared ⟨.inl i, τ⟩, rfl⟩⟩, same => operation_sort (result_universe i τ same) fields
  | ⟨_, .inl ⟨.declared ⟨.inr _, _⟩, rfl⟩⟩, _ | ⟨_, .inl ⟨.lambda _ _, rfl⟩⟩, _
  | ⟨_, .inl ⟨.multiLambda _ _ _, rfl⟩⟩, _ | ⟨_, .inl ⟨.substitute _ _, rfl⟩⟩, _
  | ⟨_, .inl ⟨.collection _ _ _, rfl⟩⟩, _ => ⟨.type, rfl⟩
  | ⟨_, .inr (.mk _)⟩, same => nomatch same

/-- **Every operation can be entered.** -/
theorem enters : (equations L name).Enters kernel formers (B := names) x m := fun p =>
  match p with
  | ⟨_, .inl ⟨.declared ⟨.inl i, τ⟩, rfl⟩⟩ => by
      refine .inr fun a mem b inside same => ?_
      obtain ⟨g, inner, rfl⟩ := List.mem_map.mp mem
      obtain ⟨f, there, rfl⟩ := List.mem_map.mp inner
      rw [Field.arity_map] at inside
      obtain ⟨c, binder, rfl⟩ := List.mem_map.mp inside
      exact nomatch (binder_expr i τ there binder).symm.trans same
  | ⟨_, .inl ⟨.declared ⟨.inr _, _⟩, rfl⟩⟩ | ⟨_, .inl ⟨.lambda _ _, rfl⟩⟩ | ⟨_, .inl ⟨.multiLambda _ _ _, rfl⟩⟩
  | ⟨_, .inl ⟨.substitute _ _, rfl⟩⟩ | ⟨_, .inl ⟨.collection _ _ _, rfl⟩⟩ | ⟨_, .inr (.mk _)⟩ =>
      .inl fun _ _ _ => .refl _
end

end Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.RuleValues
