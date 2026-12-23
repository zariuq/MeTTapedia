module

public import Mettapedia.Validation.Lean.ProjectionReplay
import all Init.Prelude
import all Init.Control.State
import all Init.Core
import all Init.Util
import all Init.Data.Array.Basic
import all Mettapedia.Validation.Lean.DerivationReplay
import all Mettapedia.Validation.Lean.SharedTerms
import all Mettapedia.Validation.Lean.ProjectionGraph
import all Mettapedia.Validation.Lean.ClosedLets
import all Mettapedia.Validation.Lean.ProjectionJudgments
import all Mettapedia.Validation.Lean.LiteralFamilies
import all Mettapedia.Validation.Lean.ProjectionReplay

/-!
# Controls for the reader of equality graphs

Small graphs that the reader must accept, each beside graphs that it must refuse: weakenings, families,
literal operations, and the claims of a declaration. All are decided by the kernel.
-/

public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.ProjectionReplay.Controls

open Lean4Lean
open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.MM0.LeanLogic.ProjStatement
open Mettapedia.Tools.Formats.Lean.ArenaProjNDJSON

/-! ## Weakening -/

def known (h : History) (scope : h.all entryScoped = true) : Reading h :=
  { known := .ofScoped h (List.all_eq_true.mp scope) }

def start : Reading [] := known [] rfl

/-- Does the graph derive `Γ ⊢ a ≡ b : T`, where nothing is declared? -/
def derives (Γ : List Expr) (a b T : Expr) (graph : Array Step) : Bool :=
  ((readProof 0 Γ a b T graph).run start).isSome

def accepts (Γ : List Expr) (a T : Expr) (graph : Array Step) : Bool := derives Γ a a T graph

/-- `Prop` and `Type`, and the steps that type them. -/
def prop : Expr := .sort .zero
def type : Expr := .sort (.succ .zero)
def typeProp : Step := .core (.sortEq .zero .zero)
def typeType : Step := .core (.sortEq (.succ .zero) (.succ .zero))

/-- The outer variable of two, read in its own scope and lifted over the inner one. -/
theorem weak_variable : accepts [prop, type] (.bvar 1) type
    #[.core (.var 0), .core (.weak 1 0)] = true := by decide +kernel

/-- It is that variable and no other: the entry that the weakening removes is not mentioned. -/
theorem weak_removed_variable : accepts [type, type] (.bvar 0) type
    #[.core (.var 0), .core (.weak 1 0)] = false := by decide +kernel

/-- A step that needs the removed entry cannot be read without it. -/
theorem weak_needs_removed : accepts [type] (.bvar 0) type
    #[.core (.var 0), .core (.weak 1 0)] = false := by decide +kernel

/-- A closed judgment, used under two binders. -/
theorem weak_closed : accepts [prop, type] prop type #[typeProp, .core (.weak 2 0)] = true := by
  decide +kernel

/-- `fun (_ : Prop) => Prop`: one address types the domain, and the body through a weakening. -/
theorem weak_under_binder : accepts [] (.lam prop prop) (.forallE prop type)
    #[typeProp, .core (.weak 1 0), .core (.lam 0 1)] = true := by decide +kernel

/-- Without the weakening that address would be read in two scopes. -/
theorem two_scopes : accepts [] (.lam prop prop) (.forallE prop type)
    #[typeProp, .core (.lam 0 0)] = false := by decide +kernel

/-- `fun (x : Prop) => x`: the body needs the binder's own entry. -/
theorem weak_over_own_binder : accepts [] (.lam prop (.bvar 0)) (.forallE prop prop)
    #[typeProp, .core (.var 0), .core (.weak 1 1), .core (.lam 0 2)] = false ∧
    accepts [] (.lam prop (.bvar 0)) (.forallE prop prop)
    #[typeProp, .core (.var 0), .core (.lam 0 1)] = true := by decide +kernel

/-- `fun x y : Prop => x` and `fun x y : Prop => y`. Binder names are not written, so a renaming
changes nothing. The two graphs differ in one weakening, and neither proves the other term. -/
def outer : Array Step :=
  #[typeProp, .core (.weak 1 0), .core (.var 0), .core (.weak 1 2), .core (.lam 1 3), .core (.lam 0 4)]
def inner : Array Step :=
  #[typeProp, .core (.weak 1 0), .core (.var 0), .core (.lam 1 2), .core (.lam 0 3)]

theorem outer_inner :
    let type := .forallE prop (.forallE prop prop)
    accepts [] (.lam prop (.lam prop (.bvar 1))) type outer = true ∧
    accepts [] (.lam prop (.lam prop (.bvar 0))) type outer = false ∧
    accepts [] (.lam prop (.lam prop (.bvar 0))) type inner = true ∧
    accepts [] (.lam prop (.lam prop (.bvar 1))) type inner = false := by decide +kernel

/-- `A : Type, x : A, B : Type ⊢ x : A`: a type that mentions an outer variable is lifted with the
term. Unlifted it would be the type of something else. -/
theorem weak_dependent : accepts [type, .bvar 0, type] (.bvar 1) (.bvar 2)
    #[.core (.var 0), .core (.weak 1 0)] = true ∧
    accepts [type, .bvar 0, type] (.bvar 1) (.bvar 1) #[.core (.var 0), .core (.weak 1 0)] = false := by
  decide +kernel

/-- Two weakenings in a row remove the sum of their entries. -/
theorem weak_nested : accepts [prop, prop, type] (.bvar 2) type
    #[.core (.var 0), .core (.weak 1 0), .core (.weak 1 1)] = true ∧
    accepts [prop, prop, type] (.bvar 2) type #[.core (.var 0), .core (.weak 2 0)] = true := by
  decide +kernel

/-- One address is cited from two scopes through different weakenings, as long as they leave the
same scope: `fun _ _ : Prop => Prop`. -/
theorem weak_shared : accepts [] (.lam prop (.lam prop prop)) (.forallE prop (.forallE prop type))
    #[typeProp, .core (.weak 1 0), .core (.weak 2 0), .core (.lam 1 2), .core (.lam 0 3)] = true := by
  decide +kernel

/-- If they leave different scopes, the address is refused. -/
theorem weak_shared_two_scopes :
    accepts [] (.lam prop (.lam prop prop)) (.forallE prop (.forallE prop type))
    #[typeProp, .core (.weak 1 0), .core (.lam 1 1), .core (.lam 0 2)] = false := by decide +kernel

/-- `fun g : Type → Type => g` applied to `fun x : Type => x`. Both bodies are variable 0 of a
scope with one entry, but the entries differ, so they are two addresses. -/
theorem sibling_scopes :
    let arrow := .forallE type type
    let term := .app (.lam arrow (.bvar 0)) (.lam type (.bvar 0))
    accepts [] term arrow #[typeType, .core (.weak 1 0), .core (.pi 0 1), .core (.var 0),
      .core (.lam 2 3), .core (.var 0), .core (.lam 0 5), .core (.app 4 6)] = true ∧
    accepts [] term arrow #[typeType, .core (.weak 1 0), .core (.pi 0 1), .core (.var 0),
      .core (.lam 2 3), .core (.lam 0 3), .core (.app 4 5)] = false := by decide +kernel

/-- Two binders with the same entry share an address: the body of `fun x : Type => x`, and of the
redex `(fun x : Type => x) Prop`. -/
theorem sibling_scopes_equal :
    let id := .lam type (.bvar 0)
    derives [] (.app id (.app id prop)) (.app id prop) type #[typeType, .core (.var 0),
      .core (.lam 0 1), typeProp, .core (.beta 1 3), .core (.app 2 4)] = true := by decide +kernel

/-- Nothing is removed by `k = 0`, so it is no weakening. -/
theorem weak_zero : accepts [type] (.bvar 0) type #[.core (.var 0), .core (.weak 0 0)] = false := by
  decide +kernel

/-- No more entries can be removed than the scope has. -/
theorem weak_too_many : accepts [prop, type] prop type #[typeProp, .core (.weak 3 0)] = false := by
  decide +kernel

/-- A step cites earlier steps of its own graph: neither itself nor a later one, nor an address
that only another graph has. -/
theorem weak_address : accepts [type] prop type #[.core (.weak 1 1), typeProp] = false ∧
    accepts [type] prop type #[.core (.weak 1 0)] = false ∧
    accepts [type] prop type #[typeProp, .core (.weak 1 5)] = false := by decide +kernel

/-! ## A function at all of its arguments -/

/-- `fun (A : Type) (x : A) => x`. -/
def identity : Expr := .lam type (.lam (.bvar 0) (.bvar 0))

/-- `B : Type, a : B ⊢ identity B a ≡ a : B`. The function is closed, so it is read without both
entries of the scope. Its body and the argument `a` are the same step at the same scope. -/
def identityStep (k : Nat) (args : List Nat) : Array Step :=
  #[typeType, .core (.var 0), .core (.var 0), .core (.var 1), .core (.betas k [0, 1] 2 args)]

theorem betas_identity :
    let scope := [.bvar 0, type]
    let left := .app (.app identity (.bvar 1)) (.bvar 0)
    derives scope left (.bvar 0) (.bvar 1) (identityStep 2 [3, 2]) = true ∧
    -- the value is `a`, and its type `B`
    derives scope left (.bvar 1) (.bvar 1) (identityStep 2 [3, 2]) = false ∧
    derives scope left (.bvar 0) type (identityStep 2 [3, 2]) = false ∧
    -- `a : B` where a type is wanted, one argument too few, and one too many
    derives scope (.app (.app identity (.bvar 0)) (.bvar 1)) (.bvar 1) (.bvar 0)
      (identityStep 2 [2, 3]) = false ∧
    derives scope (.app identity (.bvar 1)) (.lam (.bvar 1) (.bvar 0)) (.forallE (.bvar 1) (.bvar 2))
      (identityStep 2 [3]) = false ∧
    derives scope left (.bvar 0) (.bvar 1) (identityStep 2 [3, 2, 2]) = false ∧
    -- at `k = 1` the body is read below one entry more than the argument, and at `k = 3` nowhere
    derives scope left (.bvar 0) (.bvar 1) (identityStep 1 [3, 2]) = false ∧
    derives scope left (.bvar 0) (.bvar 1) (identityStep 3 [3, 2]) = false := by decide +kernel

/-- `B : Type, x : B, y : B ⊢ (fun (_ : B) => x) y ≡ x : B`. The function reads `x` and `B`, so only
`y` can be left out. In it `x` is the variable 1, below its own binder, and outside of `y` it is the
variable 1 again. -/
theorem betas_open_function :
    let scope := [.bvar 1, .bvar 0, type]
    let left := .app (.lam (.bvar 2) (.bvar 2)) (.bvar 0)
    let graph (k : Nat) : Array Step := #[.core (.var 1), .core (.var 1), .core (.var 0), .core (.betas k [0] 1 [2])]
    derives scope left (.bvar 1) (.bvar 2) (graph 1) = true ∧
    derives scope left (.bvar 0) (.bvar 2) (graph 1) = false ∧
    derives scope left (.bvar 1) (.bvar 2) (graph 0) = false ∧
    derives scope left (.bvar 1) (.bvar 2) (graph 2) = false := by decide +kernel

/-- The type of an argument is compared with the domain that has the earlier arguments in it. In
`identity Prop (∀ p : Prop, p)` the domain of the second argument is `Prop`, so the proposition must be
typed in `Prop` itself, and not in the sort that its formation gives. -/
theorem betas_dependent_domain :
    let implies := .forallE prop (.bvar 0)
    let left := .app (.app identity prop) implies
    let graph (second : Nat) : Array Step :=
      #[typeType, .core (.var 0), .core (.var 0), typeProp, .core (.var 0), .core (.pi 3 4),
        .core (.sortEq (.imax (.succ .zero) .zero) .zero), .core (.conv 6 5),
        .core (.betas 0 [0, 1] 2 [3, second])]
    derives [] left implies prop (graph 7) = true ∧
    derives [] left implies prop (graph 5) = false := by decide +kernel

/-- One argument and nothing left out is the old step. -/
theorem betas_one : let identity := .lam prop (.bvar 0)
    derives [] (.app identity (.forallE prop (.bvar 0))) (.forallE prop (.bvar 0)) prop
      #[typeProp, .core (.var 0), .core (.pi 0 1), .core (.sortEq (.imax (.succ .zero) .zero) .zero),
        .core (.conv 3 2), .core (.betas 0 [0] 1 [4])] = true ∧
    derives [] (.app identity (.forallE prop (.bvar 0))) (.forallE prop (.bvar 0)) prop
      #[typeProp, .core (.var 0), .core (.pi 0 1), .core (.sortEq (.imax (.succ .zero) .zero) .zero),
        .core (.conv 3 2), .core (.beta 1 4)] = true := by decide +kernel

/-- A function without arguments is no step. -/
theorem betas_none : accepts [] prop type #[typeProp, .core (.betas 0 [] 0 [])] = false := by decide +kernel

/-! ## Lines of earlier graphs -/

/-- A graph, the number of universe parameters and the scope at which it is read, and the term and the
type that it must derive. -/
structure Reading where
  levels : Nat := 0
  scope : List Expr := []
  term : Expr
  type : Expr
  graph : Array Step

/-- Are the graphs accepted, one after the other? -/
def inOrder (readings : List Reading) : Bool :=
  ((readings.forM fun r => discard (readProof r.levels r.scope r.term r.term r.type r.graph)).run
    start).isSome

/-- `A : Type, x : A ⊢ x : A`. -/
def variableRead : Reading where
  scope := [.bvar 0, type]
  term := .bvar 0
  type := .bvar 1
  graph := #[.core (.var 0)]

/-- A line is cited at its own scope, or at one with `k` more entries, and nowhere else. -/
theorem earlier_scope :
    let cite (k : Nat) (scope : List Expr) (term type : Expr) : Bool :=
      inOrder [variableRead, { scope, term, type, graph := #[.earlier k 0 0] }]
    cite 0 [.bvar 0, type] (.bvar 0) (.bvar 1) = true ∧
    cite 1 [prop, .bvar 0, type] (.bvar 1) (.bvar 2) = true ∧
    -- what it says is fixed
    cite 1 [prop, .bvar 0, type] (.bvar 0) (.bvar 2) = false ∧
    cite 0 [.bvar 0, type] (.bvar 1) type = false ∧
    -- other entries, or none
    cite 0 [.bvar 0, prop] (.bvar 0) (.bvar 1) = false ∧
    cite 0 [prop, .bvar 0, type] (.bvar 1) (.bvar 2) = false ∧
    cite 1 [.bvar 0, type] (.bvar 0) (.bvar 1) = false ∧
    cite 3 [.bvar 0, type] (.bvar 0) (.bvar 1) = false := by decide +kernel

/-- Only lines of graphs that were read before: not of the present graph, of a later one, or past the
end of one. -/
theorem earlier_only :
    let cite (g j : Nat) : Bool := inOrder [{ term := prop, type := type, graph := #[typeProp] },
      { term := prop, type := type, graph := #[.earlier 0 g j] },
      { term := prop, type := type, graph := #[typeProp] }]
    cite 0 0 = true ∧ cite 0 1 = false ∧ cite 1 0 = false ∧ cite 2 0 = false := by decide +kernel

/-- A packet may use a type and its value again several graphs later.
A new packet still has its immediate predecessor available. -/
def packetTrace (retire : Bool) (g j : Nat) : Bool :=
  let check : StateT (ProjectionReplay.Reading []) Option Unit := do
    discard (readProof 0 [] prop prop type #[typeProp])
    discard (readProof 0 [] prop prop type #[.earlier 0 0 0])
    if retire then
      modify fun r => { r with known := r.known.retain 0 }
    discard (readProof 0 [] prop prop type #[.earlier 0 g j])
  (check.run start).isSome

theorem packet_lifetime :
    packetTrace false 0 0 = true ∧ packetTrace false 1 0 = true ∧
    packetTrace true 0 0 = false ∧ packetTrace true 1 0 = true ∧
    packetTrace false 0 1 = false ∧ packetTrace false 2 0 = false := by
  decide +kernel

/-- The oldest graphs are forgotten when there are more lines than the limit, and no others. -/
theorem forget_oldest :
    let graph (size : Nat) : Graph := ⟨0, #[], Array.replicate size none⟩
    let graphs : Graphs := (((Std.TreeMap.empty.insert 0 (graph 2)).insert 1 (graph 3)).insert 2 (graph 4))
    let left (limit : Nat) : List Nat × Nat × Nat :=
      let (graphs, first, lines) := graphs.forget limit 3 0 9
      ((List.range 3).filter (graphs[·]?.isSome), first, lines)
    left 9 = ([0, 1, 2], 0, 9) ∧ left 8 = ([1, 2], 1, 7) ∧ left 6 = ([2], 2, 4) ∧ left 3 = ([], 3, 0) := by
  decide +kernel

/-- A graph with one universe parameter `p`: the lines `Sort p : Sort (p + 1)` and `Prop : Type`, and
`Sort p → Prop`. -/
def polymorphic : Reading :=
  let p := VLevel.param 0
  { levels := 1, term := .forallE (.sort p) prop, type := .sort (.imax (.succ p) (.succ .zero))
    graph := #[.core (.sortEq p p), typeProp, .core (.weak 1 1), .core (.pi 0 2)] }

/-- A line may come from a declaration with more universe parameters, if it mentions none of those, and
from one with fewer. -/
theorem earlier_levels :
    let cite (levels line : Nat) (term type : Expr) : Bool :=
      inOrder [polymorphic, { levels, term, type, graph := #[.earlier 0 0 line] }]
    let p := VLevel.param 0
    cite 1 0 (.sort p) (.sort (.succ p)) = true ∧ cite 2 0 (.sort p) (.sort (.succ p)) = true ∧
    cite 0 1 prop type = true ∧
    cite 0 0 (.sort p) (.sort (.succ p)) = false ∧
    cite 0 3 polymorphic.term polymorphic.type = false := by decide +kernel

/-! ## Claims of lets -/

/-- The `let` claim of `fun (A : Type) (x : A) => let B : Type := value; body`, whether or not the
body uses `B`. It is read in the scope of its `let`. -/
def letClaim (value : Nat) (small : value < 2) : ProjLetObligationM (.compact 0 0) where
  uvars := 0
  ctx := [.bvar 0, type]
  val := .bvar value
  type := type
  ctxClosed := by simp [SpecCtxClosed, type, Expr.ClosedN]
  valClosed := by simpa [Expr.ClosedN] using small
  typeClosed := trivial
  ctxLevelWF := by simp [SpecCtxLevelWF, type, Expr.LevelWF, VLevel.WF]
  valLevelWF := trivial
  typeLevelWF := trivial
  ctxNoLetLit := by simp [SpecCtxTargetOk, type]; decide
  valNoLetLit := by rfl
  typeNoLetLit := by rfl

def readsLet (value : Nat) (small : value < 2) (graphs : List (Array Step)) : Bool :=
  ((readLets 0 [letClaim value small] graphs).run start).isSome

/-- With `B := A`, a weakening removes the entry `x` from the claim. The claim must be proved even
if `B` is not used, and the graph proves nothing about the changed definition `B := x`. -/
theorem weak_in_let : readsLet 1 (by decide) [#[.core (.var 0), .core (.weak 1 0)]] = true ∧
    readsLet 1 (by decide) [] = false ∧
    readsLet 0 (by decide) [#[.core (.var 0), .core (.weak 1 0)]] = false ∧
    readsLet 1 (by decide) [#[.core (.var 0), .core (.weak 3 0)]] = false := by decide +kernel

def annotated (value : Nat) (small : value < 2) (graphs : List (Array Step)) : Bool :=
  ((readAnnotations 0 [letClaim value small] graphs).run start).isSome

/-- `fun A : Type => A`, `fun (A : Type) (x : A) => A` and `fun (A : Type) (x : A) => x`. -/
def functionA : Array Step := #[typeType, .core (.var 0), .core (.lam 0 1)]
def functionAxA : Array Step :=
  #[typeType, .core (.var 0), .core (.var 1), .core (.lam 1 2), .core (.lam 0 3)]
def functionAxx : Array Step :=
  #[typeType, .core (.var 0), .core (.var 0), .core (.lam 1 2), .core (.lam 0 3)]

/-- The claim of `B : Type := A` is about `A` alone, so the closed proof is `fun A => A`. Further proofs
do no harm, in any order. A proof about more variables than the claim mentions is not the claim. -/
theorem let_closed : annotated 1 (by decide) [functionA] = true ∧
    annotated 1 (by decide) [functionAxx, functionA, functionA] = true ∧
    annotated 1 (by decide) [functionAxA] = false ∧
    annotated 1 (by decide) [functionAxx] = false ∧
    annotated 1 (by decide) [#[typeProp]] = false := by decide +kernel

/-- The proof of one occurrence may be an earlier line, at the scope of the `let`. -/
theorem let_earlier :
    let cite (k : Nat) : Bool := ((do
      discard (readProof 0 [.bvar 0, type] (.bvar 1) (.bvar 1) type #[.core (.var 1)])
      readAnnotations 0 [letClaim 1 (by decide)] [#[.earlier k 0 0]]).run start).isSome
    cite 0 = true ∧ cite 1 = false := by decide +kernel

/-- `B : Type := x` has no proof: `x` has the type `A`, and not `Type`. -/
theorem let_wrong : annotated 0 (by decide) [functionA] = false ∧
    annotated 0 (by decide) [functionAxx] = false ∧
    annotated 0 (by decide) [functionAxA] = false ∧
    annotated 0 (by decide) [] = false := by decide +kernel

/-! ## Literal operations and families -/

open Mettapedia.Languages.Lean.Spec.Block (blockInfos blockEqns)
open NatLitArith (natE succC)

/-- `Nat`, as the block that declares it. -/
def natBlock : InductDecl where
  uvars := 0
  params := []
  types := [{
    name := natName, type := type, indices := [], level := .succ .zero,
    ctors := [⟨natZeroName, [], [], []⟩,
      ⟨natSuccName, [], [⟨natE, natE, .succ .zero, .recursive [] 0 []⟩], []⟩] }]

/-- `fun x y => Nat.rec.{1} (fun _ => Nat) x (fun _ sum => Nat.succ sum) y`. -/
def addValue : Expr :=
  let constant := .lam natE natE
  let succMinor := .lam natE (.lam (.app constant (.bvar 0)) (.app succC (.bvar 0)))
  .lam natE (.lam natE ((Expr.const (recName natName) [.succ .zero]).appN
    [constant, .bvar 1, succMinor, .bvar 0]))

def define (c : Lean.Name) (value : Expr) : ProjAdmittedEntry :=
  ⟨[.defnInfo c 0 (NatLitArith.binTy natE) value .safe], [], []⟩

/-- `Nat`, and after it `Nat.add` by recursion, or `fun x _ => x` under the same name. -/
def nat : ProjAdmittedEntry := ⟨blockInfos natBlock false, blockEqns natBlock false, []⟩
def add : ProjAdmittedEntry := define `Nat.add addValue
def wrongAdd : ProjAdmittedEntry := define `Nat.add (.lam natE (.lam natE (.bvar 1)))
def later : ProjAdmittedEntry := ⟨[.axiomInfo `c 0 prop false], [], []⟩

/-- `2 + n` as the literal step derives it: the value is computed where `Nat.add` satisfies its
defining equations, whatever was declared after it, and only there. -/
def computes (h : History) (scope : h.all entryScoped = true) (n value : Nat) : Bool :=
  ((readProof 0 [] (NatLitArith.app2 `Nat.add (NatLitArith.litE 2) (NatLitArith.litE n))
    (NatLitArith.litE value) NatLitArith.natE #[.natOp "add" [2, n] none]).run
      (known h scope)).isSome

theorem computes_add : computes [nat, add] (by decide +kernel) 3 5 = true ∧
    computes [nat, add] (by decide +kernel) 3 6 = false ∧
    computes [nat, add, later] (by decide +kernel) 3 5 = true ∧
    computes [nat, wrongAdd] (by decide +kernel) 3 5 = false ∧
    computes [nat, wrongAdd] (by decide +kernel) 3 2 = false ∧
    computes [nat] (by decide +kernel) 3 5 = false := by decide +kernel

/-- Can the graph be read where `Nat` is declared, its last step as a judgment of the given scope, or
as a family? -/
def reads (scope : Option (List Expr)) (graph : Array Step) : Bool :=
  let slot : Slot := match scope with
    | some Γ => .ctx (SharedTerms.internAll Γ {}).1
    | none => .family
  ((DerivationReplay.readGraphCache (Result [nat] 0) Slot.agrees apply slot graph).run
    (known [nat] (by decide +kernel))).isSome

/-- `fun x : Nat => x` returns its argument: a family that needs nothing but `Nat`. -/
def eagerId : Array Step :=
  #[.core (.const natName [] []), .core (.var 0), .core (.lam 0 1), .core (.var 0),
    .core (.beta 3 1), .family "eagerId" none [("eager", 2), ("eq", 4)]]

/-- A family has no scope. It is neither weakened nor read as a judgment. The typing in it can
be. -/
theorem weak_family :
    reads none eagerId = true ∧
    reads (some []) eagerId = false ∧
    reads (some [prop]) (eagerId.push (.core (.weak 1 5))) = false ∧
    reads none (eagerId.push (.core (.weak 1 5))) = false ∧
    reads (some [prop]) ((eagerId.take 3).push (.core (.weak 1 2))) = true := by
  decide +kernel

/-! ## Declarations -/

def theoremOf (type value : Expr) (ok : type.ClosedN 0 ∧ value.ClosedN 0 ∧ type.LevelWF 0 ∧
    value.LevelWF 0 ∧ specNoLet type = true ∧ specNoLet value = true) :
    ArenaProjDeclM (.compact 0 0) :=
  .thm ⟨`t, [], type, value, ok.1, ok.2.1, ok.2.2.1, ok.2.2.2.1, ok.2.2.2.2.1, ok.2.2.2.2.2,
    .ofTargetOk ok.1 ok.2.2.1 ok.2.2.2.2.1, .ofTargetOk ok.2.1 ok.2.2.2.1 ok.2.2.2.2.2⟩

def licensed (d : ArenaProjDeclM (.compact 0 0)) (formation value : Array Step) : Bool :=
  (license d { formation, value } start).toOption.isSome

/-- `theorem t : ∀ p : Prop, p → p := fun _ h => h`, with a proof that the type is a proposition and
one that the value has the type. Neither can be left out. -/
theorem formation_and_value :
    let type := .forallE prop (.forallE (.bvar 0) (.bvar 1))
    let t := theoremOf type (.lam prop (.lam (.bvar 0) (.bvar 0))) (by decide +kernel)
    -- `p → p` is in `imax 0 0`, and the whole type in `imax 1 (imax 0 0)`, so it is converted
    let formation := #[typeProp, .core (.var 0), .core (.var 0), .core (.weak 1 2), .core (.pi 1 3),
      .core (.pi 0 4), .core (.sortEq (.imax (.succ .zero) (.imax .zero .zero)) .zero),
      .core (.conv 6 5)]
    let value := #[typeProp, .core (.var 0), .core (.var 0), .core (.lam 1 2), .core (.lam 0 3)]
    licensed t formation value = true ∧ licensed t #[] value = false ∧
    licensed t formation #[] = false ∧ licensed t value formation = false := by decide +kernel

/-- `theorem t : Type := Prop`. The value has the type, but the type is no proposition. -/
theorem no_proposition : licensed (theoremOf type prop (by decide +kernel)) #[typeType]
    #[typeProp] = false := by decide +kernel

end Mettapedia.Validation.Lean.ProjectionReplay.Controls
