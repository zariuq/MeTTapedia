module

public import Mettapedia.Languages.MeTTa.Relay.FamilyQuestions
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.IndexComparison
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.ExecutableNumbersWithIdentity
import all Init.Prelude

/-!
# Changing the indices of an installed equation

Read the operation after its parameters, motive and methods are fixed.
The checker takes the two sequences of indices as written terms. A
typed instance of the generated equation is still required separately.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.ConstructorIndices

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open TypedEquality TypedEquality.Normalization
open ExecutableWrittenChecking (SourceContext)
open WrittenPrefix (spine)
open NumbersWithIdentity

variable {m : Nat}

def inspect (l : Levels) (fuel depth : Nat) (C : SourceContext Tower.Head m)
    (op : ATm Tower.Head m) (xs ys : List (ATm Tower.Head m)) :=
  IndexComparison.read (setting l) (facts l) (roots l) (heads l) (algebra l) (formed l)
    (ExecutableNumbersWithIdentity.choices l) (ExecutableNumbersWithIdentity.reducer l)
    ComparisonPlan.introductions fuel depth C op xs ys

section Interpret

open Declaration.IndexedFamily Paths
open InductionArticle (Term Valid)
open InductionClient (Request)
open InductionEquations (Arguments Equation law)
open ConstructorLayer (EquationAt supply supply_agrees at_constructor)
open SignatureFormation (sortAt)
open ConstantSubstitution
open ProductRecursion (send)

theorem erased (f : ATm Tower.Head m) (xs : List (ATm Tower.Head m)) :
    (spine f xs).erase = applyArgs f.erase (xs.map ATm.erase) := by
  induction xs generalizing f with
  | nil => simp [WrittenPrefix.spine]
  | cons x xs ih =>
    rw [List.map_cons,applyArgs_cons]
    exact ih (.app f x)

variable {l : Levels} {fuel depth n : Nat} {C : SourceContext Tower.Head m}
    {f : ATm Tower.Head m} {xs ys : List (ATm Tower.Head m)}
    {ds : List (Tm Tower.Head m)} {D : Tm Tower.Head m} {B : Tm Tower.Head (m+1)}
    {v : Values Tower.Head m} {ρ : Sub Tower.Head n m}

/-- The receiving interpretation validates the equation and its
instantiation. Instead of assuming an index congruence, compute it
from the written operator and both index lists. -/
theorem supplied {eq : Equation 0} {args indices : List (Term n)}
    {A op major rhs : Term n}
    (lawful : EquationAt (rules l) C.erase v ρ (eq.change Fin.elim0))
    (instanceAt : supply (eq.change Fin.elim0) args =
      some ⟨A, .app (applyArgs op indices) major, rhs⟩)
    (inputs : Arguments (rules l) C.erase (send sortAt v ρ (eq.change Fin.elim0).type)
      (args.map (send sortAt v ρ)) (args.map (send sortAt v ρ))
      (inst0 (send sortAt v ρ major) B))
    (subject : Typed (rules l) C.erase (send sortAt v ρ major) D)
    (head : f.erase = send sortAt v ρ op)
    (coords : xs.map ATm.erase = indices.map (send sortAt v ρ))
    (yes : inspect l fuel depth C f xs ys = some (ds,.pi D B)) :
    Equal (rules l) C.erase (.app (spine f ys).erase (send sortAt v ρ major))
      (send sortAt v ρ rhs) (inst0 (send sortAt v ρ major) B) := by
  have ctx := (IndexComparison.sound (setting l) (facts l) (roots l) (heads l) (algebra l)
    (formed l) (ExecutableNumbersWithIdentity.choices l)
    (ExecutableNumbersWithIdentity.reducer l) ComparisonPlan.introductions fuel depth yes).1
  obtain ⟨ty,step⟩ := supply_agrees (S := setting l) (facts l)
    ctx.erase lawful inputs instanceAt
  apply IndexComparison.reindex (setting l) (facts l) (roots l) (heads l) (algebra l)
    (formed l) (ExecutableNumbersWithIdentity.choices l) (ExecutableNumbersWithIdentity.reducer l)
    ComparisonPlan.introductions fuel depth yes subject
  rw [erased,head,coords,← FamilyQuestions.send_apps]
  unfold EquationAt at step
  rw [ty] at step
  exact step

/-- For every declared constructor, the rule and both lists used by
the receiver come from the declaration and actual fields. No ambient
equality of indices or arbitrary join oracle is assumed. -/
theorem generated {q : Request} (ok : Valid q.family)
    (tag : Fin q.family.constructors.length) (header fields : List (Term n))
    (length : header.length = q.family.params + 1 + q.family.constructors.length)
    (count : fields.length = q.family.constructors[tag].printed.length) :
    let row := q.family.constructors[tag]
    let op := applyArgs (.const q.key) header
    let major := applyArgs (.const row.label) (header.take q.family.params ++ fields)
    let readTerm := send sortAt v ρ
    let args := (header ++ fields).map readTerm
    ∃ eq arm, ∃ indices calls : List (Term n),
      law q tag.val = some eq ∧ header[q.family.params+1+tag.val]? = some arm ∧
      (EquationAt (rules l) C.erase v ρ (eq.change Fin.elim0) →
       Arguments (rules l) C.erase (readTerm (eq.change Fin.elim0).type)
         args args (inst0 (readTerm major) B) →
       Typed (rules l) C.erase (readTerm major) D →
       f.erase = readTerm op → xs.map ATm.erase = indices.map readTerm →
       inspect l fuel depth C f xs ys = some (ds,.pi D B) →
       Equal (rules l) C.erase (.app (spine f ys).erase (readTerm major))
         (readTerm (applyArgs arm (fields ++ calls))) (inst0 (readTerm major) B)) := by
  intro row op major readTerm args
  obtain ⟨eq,_,_,arm,indices,calls,built,_,_,method,_,instanceAt⟩ :=
    at_constructor ok tag header fields length count
  refine ⟨eq,arm,indices,calls,built,method,?_⟩
  intro valid typed subject head coords yes
  exact supplied valid instanceAt typed subject head coords yes

end Interpret

namespace Clock

open TowerNumbersModel (num zero succ)
def l : Levels := ⟨.const 0,.const 0,.const 0⟩
abbrev nat : ATm Tower.Head m := .const num
abbrev act : ATm Tower.Head m := .pi nat nat
-- The result after both indices is still a dependent function of
-- the chosen clock. Its value need not be synthesized to compare it.
def family : ATm Tower.Head 0 :=
  .pi act (.pi (.id act (.var 0) (.var 0))
    (.pi nat (.id nat (.app (.var 2) (.var 0)) (.app (.var 2) (.var 0)))))
def ctx : SourceContext Tower.Head 2 := .snoc (.snoc .nil family) act
def tick : ATm Tower.Head 2 := .var 0
def eta : ATm Tower.Head 2 := .lamTyped nat (.app (.var 1) (.var 0))
def next : ATm Tower.Head 2 := .lamTyped nat (.app (.const succ) (.var 0))
def args (f : ATm Tower.Head 2) := [f,.refl f]

def report (f : ATm Tower.Head 2) :=
  inspect l 64 6 ctx (.var 1) (args tick) (args f)

def trace : List (Tm Tower.Head 2) × Tm Tower.Head 2 :=
  ([act.erase, .id act.erase tick.erase tick.erase],
   .pi (.const num) (.id (.const num) (.app (.var 1) (.var 0)) (.app (.var 1) (.var 0))))

theorem function_index : report eta = some trace := by decide +kernel

/-- The second operand is checked at the identity of the first,
not at an unrelated identity with the same carrier. -/
theorem wrong_evidence :
    inspect l 64 6 ctx (.var 1) (args tick) [eta,.refl next] = none := by decide +kernel

def wronglyWritten : ATm Tower.Head 2 := .lamTyped (.head (.sort (.const 0))) (.app (.var 1) (.var 0))

theorem annotation_matters :
    wronglyWritten.erase = eta.erase ∧ report wronglyWritten = none := by decide +kernel

theorem short : inspect l 64 6 ctx (.var 1) (args tick) [eta] = none := by decide +kernel

theorem at_clock :
    AEqual (rules l) ctx.erase
      (spine (.var 1) (args tick)) (spine (.var 1) (args eta)) trace.2 :=
  (IndexComparison.sound (setting l) (facts l) (roots l) (heads l) (algebra l)
    (formed l) (ExecutableNumbersWithIdentity.choices l)
    (ExecutableNumbersWithIdentity.reducer l) ComparisonPlan.introductions 64 6
      (C := ctx) (op := .var 1) (xs := args tick) (ys := args eta)
      (ds := trace.1) (U := trace.2) function_index).2.2

end Clock

end Mettapedia.Languages.MeTTa.Relay.ConstructorIndices
