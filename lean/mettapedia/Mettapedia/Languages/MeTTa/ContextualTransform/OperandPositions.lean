module

public import Mettapedia.Languages.MeTTa.ContextualTransform.PeTTaApplicationContexts
public import Mettapedia.Languages.MeTTa.ContextualTransform.HEArgumentContexts
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ContextHosting
public import Mettapedia.GSLT.Compilation.EvaluationMetagraphValues
public import Mettapedia.Languages.MeTTa.OSLFCore.Bridge

/-! # Operand positions are not evaluation permissions

One ordered encoding serves both dialects; only expressions have operand
positions. Entering an operand in PeTTa still requires the source frame
compiler to select it. HE consults demand and the occurrence's evaluation
status; an observable child does not force its interpretation. These are
operand-entry laws, not reductions of whole effectful runs to tree edits. -/

@[expose] public section

namespace Mettapedia.Languages.MeTTa.ContextualTransform.OperandPositions
open OSLFCore (Atom)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open Mettapedia.GSLT.Compilation.EvaluationMetagraphValues (tree term? term_tree)

mutual
def value : Atom → Tree
  | .expression xs => .node [true] (values xs)
  | a => .node [false] [tree (OSLFCore.Bridge.GroundData.encode a)]
def values : List Atom → List Tree
  | [] => []
  | x :: xs => value x :: values xs
end

mutual
def read? : Tree → Option Atom
  | .node [true] xs => Atom.expression <$> reads? xs
  | .node [false] [v] => (term? v).bind OSLFCore.Bridge.GroundData.decode
  | _ => none
def reads? : List Tree → Option (List Atom)
  | [] => some []
  | x :: xs => do return (← read? x) :: (← reads? xs)
end

mutual
theorem read_value (a : Atom) : read? (value a) = some a := by
  cases a <;> simp [value,read?,term_tree,read_values]
theorem read_values (xs : List Atom) : reads? (values xs) = some xs := by
  cases xs with
  | nil => rfl
  | cons a xs => simp [reads?,values,read_value a,read_values xs]
end

def callShell (left : List Atom) (inner : Shell) (right : List Atom) : Shell :=
  .underLink [true] (values left) inner (values right)

def siteShell : PeTTaApplicationContexts.Site → Shell → Shell
  | .call h rest,c => callShell [.symbol h] c rest
  | .shell (.letValue pat body),c => callShell [.symbol "let",pat] c [body]
  | .shell (.caseValue cs),c => callShell [.symbol "case"] c [.expression cs]
  | .shell (.condition yes no),c => callShell [.symbol "if"] c [yes,no]
  | .shell .collect,c => callShell [.symbol "collapse"] c []
  | .shell (.matchSpace pat body),c => callShell [.symbol "match"] c [pat,body]

private theorem site_fill (site : PeTTaApplicationContexts.Site) (c : Shell) (a : Atom) (v : Tree)
    (eq : c.fill v = value a) : (siteShell site c).fill v = value (site.plug a) := by
  cases site with
  | call h rest => simp [siteShell,callShell,Shell.fill,PeTTaApplicationContexts.Site.plug,value,values,eq]
  | shell s => cases s <;> simp [siteShell,callShell,Shell.fill,PeTTaApplicationContexts.Site.plug,
      PeTTaContexts.Shell.plug,value,values,eq]

def contextShell : PeTTaApplicationContexts.Context → Shell
  | [] => .hole
  | s::ss => siteShell s (contextShell ss)

theorem petta_plug (c : PeTTaApplicationContexts.Context) (a : Atom) :
    (contextShell c).fill (value a) = value (PeTTaApplicationContexts.plug c a) := by
  induction c with
  | nil => rfl
  | cons s ss ih => exact site_fill s _ _ _ ih

open PeTTa PeTTa.Unifying
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)

/-- Exact focus plus the independent source runner, retaining bindings,
caller frames and the source's administrative fuel charge. -/
theorem petta_entry (registry : SpaceSemantics.Program) (c : PeTTaApplicationContexts.Context)
    (base : Configuration) (bindings : Subst) (a : Atom) (frames : List Frame)
    (ready : PeTTaApplicationContexts.compile registry bindings c a = some frames) :
    part? (value (PeTTaApplicationContexts.plug c a)) (contextShell c).path = some (value a) ∧
    ∀ fuel, run registry (PeTTaApplicationContexts.cost c + fuel)
      (PeTTaContexts.atExpression base bindings (PeTTaApplicationContexts.plug c a)) =
      run registry fuel (PeTTaContexts.atExpression {base with frames := frames ++ base.frames} bindings a) := by
  exact ⟨by rw [← petta_plug]; exact Shell.focus ..,
    PeTTaApplicationContexts.run_context registry c base bindings a frames ready⟩

open HE.Spec.Eval

/-- Even when the operand is reached at exactly the same port, the HE entry
judgment need not interpret it. The equivalence is for nonempty clean
expressions, not for errors or empty expressions. -/
theorem he_interpret_iff (head : Atom) (rest : List Atom) (expected : Atom)
    (pol : Entry.ReentryPolicy) (status : Entry.Status)
    (clean : ¬ IsEmptyOrErrorRel (.expression (head::rest))) :
    Entry.Rel pol status (.expression (head::rest)) expected .interpret ↔
      (expected ≠ Atom.atomType ∧ expected ≠ Atom.expressionType) ∧
      (pol = .reinterpret ∨ status = .active) := by
  constructor
  · intro step
    cases step with
    | expression _ demand reenter => exact ⟨⟨fun h => demand (.inl h),fun h => demand (.inr (.inl h))⟩,reenter⟩
  · rintro ⟨⟨h₁,h₂⟩,reenter⟩
    exact .expression clean (fun h => h.elim h₁ (fun e => e.elim h₂ (by decide))) reenter

theorem same_operand_different_he_entry (outer head : String) (rest : List Atom)
    (clean : ¬ IsEmptyOrErrorRel (.expression (.symbol head :: rest))) :
    let a := Atom.expression (.symbol head :: rest)
    part? (value (.expression [.symbol outer,a])) [1] = some (value a) ∧
      Entry.Rel .reuse .active a Atom.undefinedType .interpret ∧
      ¬ Entry.Rel .reuse .held a Atom.undefinedType .interpret ∧
      ¬ Entry.Rel .reuse .active a Atom.atomType .interpret := by
  dsimp only
  refine ⟨rfl,(he_interpret_iff _ _ Atom.undefinedType .reuse .active clean).mpr ⟨by decide,Or.inr rfl⟩,?_,?_⟩
  · rw [he_interpret_iff _ _ _ _ _ clean]; simp
  · rw [he_interpret_iff _ _ _ _ _ clean]; simp

end Mettapedia.Languages.MeTTa.ContextualTransform.OperandPositions
