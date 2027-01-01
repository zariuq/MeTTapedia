module

public import Mettapedia.GSLT.Compilation.ProgramText.Directed
import Mettapedia.Tools.KernelReflexivity
import all Init.Prelude
import all Init.Data.String.Basic
import all Init.Data.List.Basic

/-!
# An equated constructor and two incompatible readings

The first equation exposes the ordinary constructor `Equal(A,B)` as
the persistent direction from A to B. The second proposes C instead.
The readings can each be taken alone, but no deterministic interpretation
can combine them on the same description.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.ProgramText.Directed.Examples

open Mettapedia.GSLT.LanguageDef.EquationSemantics
open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source Pattern GrammarRule Equation)
open Mettapedia.OSLF.MeTTaIL.ContextualStep (BasePremiseEvaluator)
open Mettapedia.OSLF.MeTTaIL.Match (matchPattern matchArgs mergeBindings applyBindings)
open Mettapedia.OSLF.Binding (Term)
open Mettapedia.OSLF.Binding.ContextualFamily (observe)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.Reflection.Acting
open Scoped (sig action Form ScopedRule Canonical description)

def constant (n : String) : Pattern := .apply n []

def declaration := Pattern.apply "Equal" [constant "A",constant "B"]

def law (n : String) : Equation :=
  ⟨"to" ++ n,[],[],declaration,.apply "~>" [constant "A",constant n],none⟩

def symbol (s : String) : GrammarRule where
  label := s
  category := "Term"
  params := []
  syntaxPattern := []

def binary (s : String) : GrammarRule where
  label := s
  category := "Entry"
  params := [.simple "x" (.base "Term"),.simple "y" (.base "Term")]
  syntaxPattern := []

def definitions : LanguageDef.Source := LanguageDef.Source.ofRows "Definitions" [.plain "Term",.plain "Entry"]
  [symbol "A",symbol "B",symbol "C",binary "Equal",binary "~>"] [law "B",law "C"] []

variable (base : BasePremiseEvaluator)

theorem equation (n : String) (written : law n ∈ definitions.equations) :
    EquationInstance base definitions declaration (.apply "~>" [constant "A",constant n]) := by
  refine ⟨0, .forward (equation := law n) (initialBindings := []) written rfl ?_ (.nil []) ?_ ?_⟩
  · simp [law,declaration,constant,matchPattern,matchArgs,mergeBindings]
  · simp [law,constant,applyBindings]
  · rfl

def first : Alias base definitions :=
  fromEquation .hole (equation base "B" List.mem_cons_self)

def second : Alias base definitions :=
  fromEquation .hole (equation base "C" (List.mem_cons_of_mem _ List.mem_cons_self))

mutual
  def display : Display
    | .apply op args => do return .list (.sym op :: (← fields args))
    | .lambda _ inner => (display inner).map .lam
    | .multiLambda n _ inner => (display inner).map (nest n)
    | .bvar i => some (.bound i)
    | .fvar name => some (.hole (.free name))
    | _ => none

  def fields : List Pattern → Option (List Form)
    | [] => some []
    | x :: xs => do return (← display x) :: (← fields xs)
end

def form (s : String) := Form.list [.sym s]

def code : Term sig [] () :=
  (Scoped.closed (.list [.sym "Equal",form "A",form "B"])).get (by kernel_reflexivity)

def value (s : String) : Scoped.Field [] :=
  observe (.op (.inl (.tuple 1)) (.cons (.op (.inl (.symbol s)) .nil) .nil) : Scoped.Tree [] [])

def direction (s : String) := replace (value "A") (value s)

theorem normal : Canonical code := by
  unfold Canonical
  kernel_reflexivity

theorem no_intrinsic_reading : Scoped.decode code = none := by kernel_reflexivity

theorem written_first : spelling display (first base) = some code := by rfl
theorem written_second : spelling display (second base) = some code := by rfl
theorem toB : exposedRule display (first base) = some (direction "B") := by rfl
theorem toC : exposedRule display (second base) = some (direction "C") := by rfl

theorem compatible : (offers display {first base} code).Subsingleton := by
  have one : ∀ u ∈ offers display {first base} code, u = (.whenever,direction "B") := by
    rintro ⟨m,r⟩ (read | ⟨a,member,_,mode,body⟩)
    · rw [no_intrinsic_reading] at read
      contradiction
    · obtain rfl := Set.mem_singleton_iff.mp member
      exact Prod.ext mode (Option.some.inj (body.symm.trans (toB base)))
  exact fun _ h _ k => (one _ h).trans (one _ k).symm

/-- The selected reading checks its own actual constructor. -/
theorem exposed :
    description code .whenever (direction "B") ∈ (interpretation display {first base}).reads ∧
    (description code .whenever (direction "B")).stored.body =
      ⟨[value "A"],[HigherOrder.atom code (Scoped.frame [])],[],[],[value "B"]⟩ :=
  ⟨(alias_iff (Set.mem_singleton _) (written_first base) (toB base) normal).mpr (compatible base),
    stored_rewrite _ _ _⟩

theorem disagree : direction "B" ≠ direction "C" := by
  intro same
  have sides : [value "B"] = [value "C"] :=
    congrArg (fun body : RuleInstance (Scoped.Field []) => body.produce)
      (eq_of_heq (RuleSyntax.Rule.mk.inj same).2.1)
  have impossible := congrArg (fun x : Scoped.Field [] => Scoped.meaning (Scoped.project x.2.2))
    (List.cons.inj sides).1
  change Form.list [.sym "B"] = .list [.sym "C"] at impossible
  simp at impossible

theorem incompatible : ¬ (offers display {first base,second base} code).Subsingleton :=
  conflict (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    (written_first base) (written_second base) (toB base) (toC base) disagree

theorem refused :
    description code .whenever (direction "B") ∉ (interpretation display {first base,second base}).reads :=
  fun accepted => incompatible base ((alias_iff (Set.mem_insert _ _) (written_first base)
    (toB base) normal).mp accepted)

end Mettapedia.GSLT.Compilation.ProgramText.Directed.Examples
