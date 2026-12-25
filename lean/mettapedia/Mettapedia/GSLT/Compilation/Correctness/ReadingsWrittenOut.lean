module

public import Mettapedia.GSLT.Compilation.Correctness.FamilyEquality
public import Mettapedia.GSLT.Compilation.Correctness.FamilyReadings
public import Mettapedia.Tools.KernelReflexivity

/-!
# Inferences written out

To use an inference of a text at chosen sorts and terms, one writes it out as a `Reading`, and the kernel of Lean
compares it with what the reader finds. This file has the parts in which such inferences are written, for any text:
the sort arguments, the scope with the unknowns, the premises, and equations with the sorts of their two ends.

A judgment with sort arguments `τ` has to be compared with the same judgment at sort arguments that are written as a
list. `sorts_none`, `sorts_one` and `equated` do this.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyFormation.WrittenOut

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open ParametricDecode (Declarations)

variable {K : Sorts} {U P : Type}

/-! ## Sort arguments -/

/-- The value of the sort parameters `names` at the list `ts`. -/
abbrev sortsAt (names : List String) (ts : List (Ty K U)) (h : ts.length = names.length) : Parameter names → Ty K U :=
  fun x => ts.get ⟨names.idxOf x.val, h.symm ▸ List.idxOf_lt_length_of_mem x.property⟩

/-- No sort arguments, as the reader supplies them. -/
abbrev noSorts : Parameter [] → Ty K U := sortsAt [] [] rfl

theorem sorts_none (τ : Parameter [] → Ty K U) : τ = noSorts :=
  funext fun ⟨_, mem⟩ => absurd mem List.not_mem_nil

theorem sorts_one {name : String} (τ : Parameter [name] → Ty K U) : ∃ a, τ = sortsAt [name] [a] rfl := by
  refine ⟨τ ⟨name, List.mem_singleton.mpr rfl⟩, funext fun ⟨x, mem⟩ => ?_⟩
  obtain rfl := List.mem_singleton.mp mem
  simp only [sortsAt, List.idxOf_cons_self]
  rfl

/-- Sort arguments written by a list, after a change of sorts. -/
abbrev image (σ : P → Ty K U) (names : List String) (ts : List (Ty K P)) (h : ts.length = names.length) :
    Parameter names → Ty K U :=
  fun x => (sortsAt names ts h x).subst σ

/-! ## Terms and judgments -/

/-- The operations of a text and of the framework. -/
abbrev Terms (cs : List (Scheme K Constructor)) : Schemes K Constructor := CollectionSplices.extend (.ofList cs)

/-- The terms of the sort `a` in the context `Γ`, over the names of `F`. -/
abbrev T {cs : Schemes K Constructor} (F : Frame (Constructor.signature cs U)) (Γ : List (Ty K U)) (a : Ty K U) :=
  Term (ParametricSource.ParameterTerms cs F) Γ a

/-- The judgments and claims in the context `Γ`. -/
abbrev J (js : List (Scheme K ParametricDecode.Judgment)) {cs : Schemes K Constructor}
    (F : Frame (Constructor.signature cs U)) (Γ : List (Ty K U)) :=
  HypotheticalJudgments.JudgmentAt (SortInstantiation.arities cs (ParametricSource.relationTable js) U) F Γ

/-! ## Scopes and premises -/

section
variable {cs : List (Scheme K Constructor)} {js : List (Scheme K ParametricDecode.Judgment)}
  {is : List (Scheme K ParametricDecode.Rule)} {names : List String}

/-- The scope of an inference whose unknowns are written without arguments. For an equation the reader notes only the
unknowns that have arguments (`uses`). -/
def scope (unknowns : List (String × Ty K (Parameter names)))
    (uses : List (String × Nat) := unknowns.map fun p => (p.1, 0)) :
    ParametricSource.Environment (⟨cs, js, is⟩ : Declarations K) (Parameter names) :=
  ⟨unknowns, uses, unknowns.map fun p => (p.1, ⟨[], [], List.suffix_rfl⟩)⟩

/-- The unknowns of an inference. -/
abbrev unknowns (E : ParametricSource.Environment (⟨cs, js, is⟩ : Declarations K) (Parameter names)) :
    Frame (Constructor.signature (Terms cs) (Parameter names)) := (ParametricSource.frame E :)

/-- A premise without binders. -/
def premise {F : Frame (Constructor.signature (Terms cs) (Parameter names))} (hypotheses : List (J js F []))
    (judgment : J js F []) : ParametricSource.Condition (Terms cs) (ParametricSource.relationTable js) F [] :=
  .claim ⟨[], hypotheses, judgment⟩
end

/-! ## Equations -/

section
variable {cs : Schemes K Constructor} {js : List (Scheme K ParametricDecode.Judgment)}
  {F : Frame (Constructor.signature cs U)} {Γ : List (Ty K U)}

/-- `l == r` as the reader writes it, with the sorts of its two ends. -/
def equationRead {a : Ty K U} (l r : T F Γ a) : J js F Γ :=
  ⟨⟨.inr (.holds .equation), fun x => if x.val = "A" then a else a⟩, .cons l (.cons r .nil)⟩

/-- `l == r` at any sort arguments. -/
def equationAt (τ : Parameter ["A", "B"] → Ty K U) (l : T F Γ (τ ⟨"A", by decide⟩)) (r : T F Γ (τ ⟨"B", by decide⟩)) :
    J js F Γ :=
  ⟨⟨.inr (.holds .equation), τ⟩, .cons l (.cons r .nil)⟩

theorem equationAt_same (τ : Parameter ["A", "B"] → Ty K U) {a : Ty K U} (h : τ = fun _ => a) (l r : T F Γ a) :
    equationAt (js := js) τ (cast (by rw [h]) l) (cast (by rw [h]) r) = equation (js := js) l r := by
  subst h; rfl

/-- The two sorts of an equation, after a change of sorts. -/
abbrev ends (σ : P → Ty K U) (a : Ty K P) : Parameter ["A", "B"] → Ty K U :=
  fun x => (if x.val = "A" then a else a).subst σ

theorem equated (σ : P → Ty K U) (a : Ty K P) {l l' r r' : T F Γ (a.subst σ)} (hl : l = l') (hr : r = r') :
    equationAt (js := js) (ends σ a) (kernel! l) (kernel! r) = equation (js := js) l' r' := by
  subst hl hr
  have same : ends σ a = fun _ => a.subst σ := funext fun x => congrArg (Ty.subst σ) (ite_self (c := x.val = "A") a)
  exact .trans (by kernel_rfl) (equationAt_same (ends σ a) same l r)
end

end Mettapedia.GSLT.Compilation.Correctness.FamilyFormation.WrittenOut
