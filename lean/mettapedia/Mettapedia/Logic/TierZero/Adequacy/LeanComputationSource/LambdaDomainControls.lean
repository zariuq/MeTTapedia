module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LambdaDomains
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ResultUniverse

/-!
# An erased argument inside an unused binder annotation

Work in the context P : Prop, p q : P, F : P → Type. The requested
domain is F p. The written domain is F ((fun _ : P => q) u).
Untyped beta contraction would make the two trials indistinguishable.
The good argument p can be consumed. Prop cannot be used in its place.
The distinction is made in the typing relation, at every type at
which the resulting lambda might be offered.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypeGeneration.Domains.Example

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Lean4Lean (VLevel)
open ReadbackTerms (Entered)
open EliminationInversion (empty_regular emptyInversion empty_product_domain)

local notation "J" => Revision.Derives Theory.empty 0 _root_.Lean.DefinitionSafety.safe
local notation "Ready" => RevisionProducts.Formed Theory.empty _root_.Lean.DefinitionSafety.safe 0

def prop := Expr.sort .zero
def one := Expr.sort (.succ .zero)
def P := Expr.bvar 3
def p := Expr.bvar 2
def q := Expr.bvar 1
def F := Expr.bvar 0
def base : List LocalDecl := [.cdecl (.bvar 1),.cdecl (.bvar 0),.cdecl prop]
def scope := LocalDecl.cdecl (.forallE (.bvar 2) one) :: base
def expected := Expr.app F p
def redex (u : Expr) := Expr.app (.lam P (.bvar 2)) u
def domain (u : Expr) := Expr.app F (redex u)
def fn (u : Expr) := Expr.lam (domain u) (.bvar 2)
def target := Expr.forallE expected (.bvar 4)

theorem context (names : _root_.Lean.Name → Prop) :
    Entered .introduced 0 names .empty .safe scope := by
  have sort : J [] prop prop one := .sortDF trivial trivial rfl
  have a : J [.cdecl prop] (.bvar 0) (.bvar 0) prop := .bvar .zeroC
  have b : J [.cdecl (.bvar 0),.cdecl prop] (.bvar 1) (.bvar 1) prop := .bvar (.succ .zeroC)
  have c : J base (.bvar 2) (.bvar 2) prop := .bvar (.succ (.succ .zeroC))
  have top : J (.cdecl (.bvar 2) :: base) one one (.sort (.succ (.succ .zero))) :=
    .sortDF (by decide) (by decide) rfl
  exact .formed (.formed (.formed (.formed .initial sort) a) b) (.forallEDF c top)

theorem firstProof : J scope p p P := .bvar (.succ (.succ .zeroC))

theorem family : J scope F F (.forallE P one) := .bvar .zeroC

theorem formed : J scope expected expected one :=
  .appDF (B := one) family firstProof

theorem written : J scope expected (domain p) one := by
  have premise : J scope P P prop := .bvar (.succ (.succ (.succ .zeroC)))
  have under : J (.cdecl P :: scope) (.bvar 2) (.bvar 2) (.bvar 4) :=
    .bvar (.succ (.succ .zeroC))
  have step : J scope (redex p) q P := .beta (B := .bvar 4) under firstProof
  have proof := Revision.Derives.proofIrrel premise firstProof (step.trans step.symm)
  exact .appDF (B := one) family proof

theorem accepts : J scope (fn p) (fn p) target := by
  have body : J (.cdecl expected :: scope) (.bvar 2) (.bvar 2) (.bvar 4) :=
    .bvar (.succ (.succ .zeroC))
  have tail : J (.cdecl expected :: scope) (.bvar 4) (.bvar 4) prop :=
    .bvar (.succ (.succ (.succ (.succ .zeroC))))
  have result := (Path.one written).annotate empty_regular.closed ⟨_,formed⟩ ⟨_,tail⟩ body
  exact result.symm.trans result

theorem erased (u : Expr) : (Expr.bvar 2).inst u = q := by
  rw [Expr.inst_bvar_succ]
  rfl

theorem wrong_argument : ¬ J scope prop prop P := by
  intro proposed
  unfold prop at proposed
  let names : _root_.Lean.Name → Prop := fun _ => False
  have ctx := context names
  have ok := empty_regular.generation
  have laws := ShapeLaws.inactive empty_regular (emptyInversion 0 names)
    (fun ⦃_ _ _ _ _⦄ seen path => empty_product_domain seen path)
  have first : Principal .empty 0 .safe scope P prop :=
    Principal.variableAt ok ctx (.succ (.succ (.succ .zeroC)))
  obtain ⟨_,shape,path⟩ := (ok.recover ctx proposed).1
  cases shape with
  | sort =>
    have eq := first.universe ok laws ctx (m := .zero) .same (by decide) path.symm
    exact Nat.succ_ne_zero _ (VLevel.equiv_def.mp eq []).symm

theorem unformed : ¬ Ready scope (domain prop) := by
  rintro ⟨_,h⟩
  unfold domain redex at h
  let names : _root_.Lean.Name → Prop := fun _ => False
  have ctx := context names
  have ok := empty_regular.generation
  obtain ⟨_,_,_,operand,_⟩ := ok.application ctx h
  obtain ⟨_,_,funTy,argument,_⟩ := ok.application ctx operand
  obtain ⟨_,shape,path⟩ := (ok.recover ctx funTy).1
  cases shape with
  | lambda =>
    have types := empty_product_domain ctx path
    exact wrong_argument (types.symm.cast argument)

theorem refuses (other T : Expr) : ¬ J scope (fn prop) other T := by
  intro h
  unfold fn at h
  let names : _root_.Lean.Name → Prop := fun _ => False
  obtain ⟨_,shape,_⟩ := (empty_regular.recover (context names) h).1
  cases shape with
  | lambda dom => exact unformed ⟨_,dom⟩

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypeGeneration.Domains.Example
