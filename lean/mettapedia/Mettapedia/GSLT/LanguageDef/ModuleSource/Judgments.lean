module

public import Mettapedia.OSLF.MeTTaIL.Syntax

/-!
# Judgments and inferences of a `.module` theory, as data

A theory may declare judgment forms and the inferences that derive them, beside its language:

```
Judgments {
  eq(Expr, Expr, Expr);
  typing(Expr) -> (Expr);
}
Inferences {
  Var . x:Expr, T:Expr | lookup(x, T) |- eq(x, x, T);
  Lam . A:Expr, C:Expr, u:Level, b:Expr -> Expr, d:Expr -> Expr, B:Expr -> Expr |
    eq(A, C, "Sort"(u)),
    fresh x:Expr in {with lookup(x, A) in {eq(?b[x], ?d[x], ?B[x])}}
    |- eq("Lam"(A, ^x.?b[x]), "Lam"(C, ^x.?d[x]), "Pi"(A, ^x.?B[x]));
}
```

* **A judgment declaration** (`Declaration`) names a judgment form and the sorts of its places:
  the inputs, then the outputs after `->`, `~>`, `~>*` or `==`. Which places are inputs is how a query
  reads the judgment; the judgment is the relation over all its places. A computation can
  observe one step (`~>`), reachability (`~>*`) or an equation (`==`) between its two
  places (`Observation`).
* **An inference** (`Inference`) has a name, a typed context of formals (a formal of sort `A -> B`
  is a metavariable over one bound variable, applied as `?b[x]`), premises, and a conclusion, a
  call of a declared judgment (`Call`).
* **A premise** (`Premise`) is a call; `fresh x:A in {…}`, premises over a fresh variable `x` of
  sort `A`; `with j(…) in {…}`, premises under the hypothesis `j(…)`; or the claim that one term
  reaches another by the theory's equations, one of its steps, or zero or more of its steps
  (`Claim`: `[A] l == r`, `[A] l ~> r`, `[A, B] l ~> r`, `[A] l ~>* r`, `[A, B] l ~>* r`).
  The premise `[A] l /= r` asks for structural apartness of two values at one sort.

The grammar productions are those of the `.module` grammar's `Judgments` and `Inferences` blocks:
`BJudgments`, `BInferences`, `JInputs`, `JOutputs`, `JStep`, `JPath`, `JEquation`, `IConclusion`,
`IConditional`, `JApply`, `JPCall`, `JPFresh`, `JPWith`, `JPEquation`, `JPApart`, `JPStep`, `JPStepBetween`,
`JPPath`, `JPPathBetween`, and the pattern `PApplyFormal` (`?b[x]`). The application `?b[x]` is the existing application of an
authored abstraction, `(subst b x)`.

Controls (`Controls`): a declaration, a binder premise and an inference compare equal to themselves
and differ from their variants.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments

open Mettapedia.OSLF.MeTTaIL.Syntax

/-- What a judgment observes between its inputs and its outputs. -/
inductive Observation where
  /-- `j(A, B);` or `j(A) -> (B);`: a relation over the places. -/
  | ordinary
  /-- `j(A) ~> (B);`: a step from the inputs to the outputs. -/
  | step
  /-- `j(A) == (B);`: an equation between the inputs and the outputs. -/
  | equation
  /-- `j(A) ~>* (B);`: reachability, including the empty path at one sort. -/
  | path
  deriving DecidableEq, Repr

/-- **A judgment declaration**: its name and the sorts of its places. -/
structure Declaration where
  name : String
  inputs : List TypeExpr
  outputs : List TypeExpr := []
  observation : Observation := .ordinary
  deriving DecidableEq, Repr

/-- A call of a judgment: its name and one pattern per place. -/
structure Call where
  head : String
  args : List Pattern
  deriving DecidableEq, Repr

/-- A relation of the theory between two terms: its equations, or one of its steps. -/
inductive Relation where
  | equation
  | step
  deriving DecidableEq, Repr

/-- A premise can cite a relation (`==`, `~>`), a path (`~>*`), or structural apartness (`/=`). -/
inductive Claim where
  | holds (relation : Relation)
  | path
  /-- Two values of one sort stay structurally distinct under ambient renaming. -/
  | apart
  deriving DecidableEq, Repr

/-- **A premise of an inference.** -/
inductive Premise where
  /-- `j(p, …)`. -/
  | call (judgment : Call)
  /-- `fresh x:A in {…}`: the premises hold over a fresh variable `x` of sort `A`. -/
  | fresh (name : String) (sort : TypeExpr) (body : List Premise)
  /-- `with j(p, …) in {…}`: the premises hold under the hypothesis `j(p, …)`. -/
  | assuming (fact : Call) (body : List Premise)
  /-- A claim between `l` (of sort `A`) and `r` (of sort `B`). Equations and apartness use one sort. -/
  | proving (claim : Claim) (input output : TypeExpr) (left right : Pattern)
  deriving Repr

mutual
  /-- Equality of premises is decidable (a nested inductive, so by hand). -/
  def decEqPremise : (a b : Premise) → Decidable (a = b)
    | .call j₁, .call j₂ =>
        if h : j₁ = j₂ then isTrue (by subst h; rfl)
        else isFalse (by intro e; cases e; exact h rfl)
    | .fresh n₁ s₁ b₁, .fresh n₂ s₂ b₂ =>
        if hn : n₁ = n₂ then
          if hs : s₁ = s₂ then
            match decEqPremises b₁ b₂ with
            | isTrue hb => isTrue (by subst hn; subst hs; subst hb; rfl)
            | isFalse hb => isFalse (by intro e; cases e; exact hb rfl)
          else isFalse (by intro e; cases e; exact hs rfl)
        else isFalse (by intro e; cases e; exact hn rfl)
    | .assuming f₁ b₁, .assuming f₂ b₂ =>
        if hf : f₁ = f₂ then
          match decEqPremises b₁ b₂ with
          | isTrue hb => isTrue (by subst hf; subst hb; rfl)
          | isFalse hb => isFalse (by intro e; cases e; exact hb rfl)
        else isFalse (by intro e; cases e; exact hf rfl)
    | .proving r₁ i₁ o₁ l₁ s₁, .proving r₂ i₂ o₂ l₂ s₂ =>
        if h : r₁ = r₂ ∧ i₁ = i₂ ∧ o₁ = o₂ ∧ l₁ = l₂ ∧ s₁ = s₂ then
          isTrue (by obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; rfl)
        else isFalse (by intro e; cases e; exact h ⟨rfl, rfl, rfl, rfl, rfl⟩)
    | .call _, .fresh _ _ _ | .call _, .assuming _ _ | .call _, .proving _ _ _ _ _
    | .fresh _ _ _, .call _ | .fresh _ _ _, .assuming _ _ | .fresh _ _ _, .proving _ _ _ _ _
    | .assuming _ _, .call _ | .assuming _ _, .fresh _ _ _ | .assuming _ _, .proving _ _ _ _ _
    | .proving _ _ _ _ _, .call _ | .proving _ _ _ _ _, .fresh _ _ _
    | .proving _ _ _ _ _, .assuming _ _ => isFalse (by intro e; cases e)

  /-- Equality of premise lists is decidable. -/
  def decEqPremises : (a b : List Premise) → Decidable (a = b)
    | [], [] => isTrue rfl
    | [], _ :: _ => isFalse (by intro e; cases e)
    | _ :: _, [] => isFalse (by intro e; cases e)
    | p :: ps, q :: qs =>
        match decEqPremise p q, decEqPremises ps qs with
        | isTrue hp, isTrue hs => isTrue (by subst hp; subst hs; rfl)
        | isFalse hp, _ => isFalse (by intro e; cases e; exact hp rfl)
        | _, isFalse hs => isFalse (by intro e; cases e; exact hs rfl)
end

instance : DecidableEq Premise := decEqPremise

/-- **An inference**: its name, the typed formals, the premises and the conclusion. -/
structure Inference where
  name : String
  context : List (String × TypeExpr)
  premises : List Premise
  conclusion : Call
  deriving DecidableEq, Repr

/-- Ordered declarations, formation annotations and inference rules owned by one theory. -/
structure Blocks where
  declarations : List Declaration := []
  formation : List (String × String) := []
  inferences : List Inference := []
  deriving DecidableEq

/-! ## Sorts -/

mutual
  /-- A premise with a map applied to every sort it writes. -/
  def Premise.mapTypes (f : TypeExpr → TypeExpr) : Premise → Premise
    | .call j => .call j
    | .fresh name sort body => .fresh name (f sort) (Premise.mapTypesList f body)
    | .assuming fact body => .assuming fact (Premise.mapTypesList f body)
    | .proving claim input output left right => .proving claim (f input) (f output) left right

  /-- `Premise.mapTypes` on each premise of a list. -/
  def Premise.mapTypesList (f : TypeExpr → TypeExpr) : List Premise → List Premise
    | [] => []
    | p :: ps => p.mapTypes f :: Premise.mapTypesList f ps
end

theorem Premise.mapTypesList_eq (f : TypeExpr → TypeExpr) :
    ∀ ps : List Premise, Premise.mapTypesList f ps = ps.map (Premise.mapTypes f)
  | [] => rfl
  | p :: ps => by rw [Premise.mapTypesList, Premise.mapTypesList_eq f ps, List.map_cons]

/-- A declaration with a map applied to the sorts of its places. -/
def Declaration.mapTypes (f : TypeExpr → TypeExpr) (row : Declaration) : Declaration :=
  { row with inputs := row.inputs.map f, outputs := row.outputs.map f }

/-- An inference with a map applied to the sorts of its formals and of its premises. -/
def Inference.mapTypes (f : TypeExpr → TypeExpr) (row : Inference) : Inference :=
  { row with context := row.context.map fun entry => (entry.1, f entry.2),
             premises := row.premises.map (Premise.mapTypes f) }

/-! ## Controls -/

namespace Controls

/-- `eq(x, x, A)`. -/
def eqCall : Call := ⟨"eq", [.fvar "x", .fvar "x", .fvar "A"]⟩

/-- `lookup(x, A)`. -/
def lookupCall : Call := ⟨"lookup", [.fvar "x", .fvar "A"]⟩

/-- `fresh x:Expr in {with lookup(x, A) in {eq(x, x, A)}}`. -/
def binderPremise : Premise :=
  .fresh "x" (.base "Expr") [.assuming lookupCall [.call eqCall]]

example : binderPremise = binderPremise := by decide

/-- The same premise over a variable of another sort is another premise. -/
example : binderPremise ≠ .fresh "x" (.base "Level") [.assuming lookupCall [.call eqCall]] := by
  decide

/-- Without its hypothesis the premise is another premise. -/
example : binderPremise ≠ .fresh "x" (.base "Expr") [.call eqCall] := by
  decide

/-- `Var . x:Expr, T:Expr | lookup(x, T) |- eq(x, x, T);` -/
def var : Inference :=
  ⟨"Var", [("x", .base "Expr"), ("T", .base "Expr")], [.call ⟨"lookup", [.fvar "x", .fvar "T"]⟩],
    ⟨"eq", [.fvar "x", .fvar "x", .fvar "T"]⟩⟩

example : var = var := by decide

/-- The rule with its conclusion's places exchanged is another rule. -/
example : var ≠ { var with conclusion := ⟨"eq", [.fvar "x", .fvar "T", .fvar "x"]⟩ } := by decide

/-- Renaming the sort `Expr` reaches the binder premise's sort. -/
example : binderPremise.mapTypes (fun t => if t = .base "Expr" then .base "Term" else t) =
    .fresh "x" (.base "Term") [.assuming lookupCall [.call eqCall]] := by
  decide

/-- `j(A) -> (B);` and `j(A, B);` are different declarations: they differ in what a query reads. -/
example : (⟨"typing", [.base "Expr"], [.base "Expr"], .ordinary⟩ : Declaration) ≠
    ⟨"typing", [.base "Expr", .base "Expr"], [], .ordinary⟩ := by decide

end Controls

end Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
