module

public import Mettapedia.Languages.MM0.GSLTAlphaExtract
public import Mettapedia.Languages.MM0.Kernel.DefinitionFreeConversion
public import Mettapedia.Languages.Micromath.Implication

/-!
# Interpreting MM0 proofs in Micromath

An interpretation chooses a meaning for formulas and supplies one
Micromath theorem per source declaration. At each application it must
exhibit the substitution on the constituent terms. The compiler builds
the proof of the result, including detaching every premise. It uses
the existing checked Micromath derivations throughout.

Literal proofs need evidence for conversion. The native-binder route
instead needs a meaning invariant under alpha and fresh context extension.
No converse follows: distinct source statements may have the same meaning.
The finite target facts and the mathematical meaning of the chosen
interpretation remain explicit parameters.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.MicromathInterpretation

open Kernel GSLTAlphaExtract GSLTCompleteness
open Micromath (Claim Symbol symbolEquality)
open Micromath.Implication (Evidence Reading Inputs trans)

variable {T : Theory} {facts : List Claim}

/-- The obligations of a theory interpretation. The library proofs are
chosen independently of the arguments at an application. A reading gives
the instantiation equations without supplying the goal as a premise. -/
structure Interpretation (T : Theory) (facts : List Claim) where
  truth : Symbol
  implication : Symbol
  denote : Context → Preterm → Symbol
  law : Nat → Symbol
  library : ∀ i d, T.theoremSignature i = some d → Evidence facts (symbolEquality truth (law i))
  instantiate : ∀ c i d args inst, T.theoremSignature i = some d →
    TheoremDecl.Instantiates T.termSignature c d args inst →
    Reading facts truth implication (law i) (inst.hypotheses.map (denote c))
      (denote c inst.conclusion)

namespace Interpretation

variable (E : Interpretation T facts)

abbrev Proof (c : Context) (a : Preterm) :=
  Evidence facts (symbolEquality E.truth (E.denote c a))

abbrev Premises (c : Context) (hs : List Preterm) :=
  ∀ i : Fin hs.length, E.Proof c (hs.get i)

def applyLaw (ctx : Context) (i : Nat) (d : TheoremDecl) (args : List Preterm)
    (inst : TheoremInstance) (found : T.theoremSignature i = some d)
    (ok : TheoremDecl.Instantiates T.termSignature ctx d args inst)
    (ps : E.Premises ctx inst.hypotheses) : E.Proof ctx inst.conclusion :=
  (E.instantiate ctx i d args inst found ok).apply (E.library i d found) (fun k => by
    rw [List.get_eq_getElem,List.getElem_map]
    exact ps ⟨k.val,by simpa using k.isLt⟩)

/-- The literal route permits defined symbols if their conversion
witnesses act by proved Micromath equalities. -/
abbrev OnConversion :=
  ∀ c (w : ConvWitness) result,
    w.conversion? T.termSignature T.definitionSignature c = some result →
    Evidence facts (symbolEquality (E.denote c result.left) (E.denote c result.right))

def definitionFree (empty : ∀ i, T.definitionSignature i = none) : E.OnConversion := by
  intro c w r h
  have eq := (ConvWitness.conversion_sound h).derives.eq_of_no_definitions empty
  rw [eq]
  exact Micromath.Implication.refl facts _

section Literal

variable (conversion : E.OnConversion) (ctx : Context) (hs : List Preterm)
  (inputs : E.Premises ctx hs)

mutual

/-- Fold a literal MM0 proof. The data inspected here belong to the
proof itself. The acceptance certificate is used only for well-formedness. -/
def literal (p : ProofWitness) (goal : Preterm)
    (ok : ProofWitness.proof? T.termSignature T.definitionSignature T.theoremSignature ctx hs p =
      some goal) : E.Proof ctx goal := by
  cases p with
  | hyp i =>
    have lookup : hs[i]? = some goal := by simpa [ProofWitness.proof?] using ok
    have lt := (List.getElem?_eq_some_iff.mp lookup).choose
    rw [List.getElem?_eq_getElem lt] at lookup
    exact (Option.some.inj lookup) ▸ inputs ⟨i,lt⟩
  | theoremApp i args children =>
    cases found : T.theoremSignature i with
    | none => simp [ProofWitness.proof?,found] at ok
    | some d =>
      cases hit : d.instantiate? T.termSignature ctx args with
      | none => simp [ProofWitness.proof?,found,hit] at ok
      | some inst =>
        cases sub : ProofWitness.children? T.termSignature T.definitionSignature
            T.theoremSignature ctx hs children with
        | none => simp [ProofWitness.proof?,found,sub] at ok
        | some ps =>
          have both : ps = inst.hypotheses ∧ inst.conclusion = goal := by
            by_cases same : ps = inst.hypotheses
            · exact ⟨same,by simpa [ProofWitness.proof?,found,hit,sub,same] using ok⟩
            · simp [ProofWitness.proof?,found,hit,sub,same] at ok
          rw [← both.2]
          exact E.applyLaw ctx i d args inst found
            ((TheoremDecl.instantiate_eq_some_iff ..).mp hit)
            (literalList children inst.hypotheses (by rw [sub,both.1]))
  | conversion w child =>
    cases hit : w.conversion? T.termSignature T.definitionSignature ctx with
    | none => simp [ProofWitness.proof?,hit] at ok
    | some r =>
      cases sub : ProofWitness.proof? T.termSignature T.definitionSignature T.theoremSignature
          ctx hs child with
      | none => simp [ProofWitness.proof?,hit,sub] at ok
      | some a =>
        by_cases same : a = r.left
        · have endEq : r.right = goal := by simpa [ProofWitness.proof?,hit,sub,same] using ok
          rw [← endEq]
          exact trans (literal child r.left (by rw [sub,same])) (conversion ctx w r hit)
        · simp [ProofWitness.proof?,hit,sub,same] at ok
termination_by structural p

def literalList (ps : List ProofWitness) (goals : List Preterm)
    (ok : ProofWitness.children? T.termSignature T.definitionSignature T.theoremSignature ctx hs ps =
      some goals) : E.Premises ctx goals := by
  cases ps with
  | nil =>
    have empty : [] = goals := by simpa [ProofWitness.children?] using ok
    subst goals
    exact fun i => Fin.elim0 i
  | cons p ps =>
    cases hit : ProofWitness.proof? T.termSignature T.definitionSignature T.theoremSignature ctx hs p with
    | none => simp [ProofWitness.children?,hit] at ok
    | some a =>
      cases sub : ProofWitness.children? T.termSignature T.definitionSignature T.theoremSignature
          ctx hs ps with
      | none => simp [ProofWitness.children?,hit,sub] at ok
      | some as =>
        have same : a :: as = goals := by simpa [ProofWitness.children?,hit,sub] using ok
        subst goals
        exact fun i => Fin.cases (literal p a hit) (literalList ps as sub) i
termination_by structural ps

end

end Literal

/-- A proof accepted at the requested MM0 conclusion yields a checked
proof at its independently chosen interpretation. -/
def ofChecked (conversion : E.OnConversion) {ctx : Context} {hs : List Preterm}
    (inputs : E.Premises ctx hs) (p : ProofWitness) (goal : Preterm)
    (accepted : p.check T.termSignature T.definitionSignature T.theoremSignature ctx hs goal = true) :
    E.Proof ctx goal :=
  E.literal conversion ctx hs inputs p goal (of_decide_eq_true accepted)

/-- Binder-sensitive obligations for the route from the native GSLT.
The meaning of an outer statement survives appending an unused binder. -/
structure Scope where
  alpha : ∀ c a b, AlphaEq T c a b →
    Evidence facts (symbolEquality (E.denote c a) (E.denote c b))
  weaken : ∀ c s a, DummyAllowedVal T s → Preterm.VarsBelow c.length a →
    Evidence facts (symbolEquality (E.denote c a) (E.denote (c ++ [.bound s]) a))

variable (scope : E.Scope)

mutual

/-- This takes the proof-relevant output of `derivFromToAlphaDeriv`.
Hypotheses keep their index even if two occurrences have equal formulas. -/
def native {ctx : Context} {hs : List Preterm} {goal : Preterm}
    (d : AlphaDeriv T ctx hs goal)
    (bounded : ∀ h ∈ hs, Preterm.VarsBelow ctx.length h)
    (inputs : E.Premises ctx hs) : E.Proof ctx goal :=
  match d with
  | .hyp i hi => inputs ⟨i,hi⟩
  | .app i args inst found ok ds =>
    E.applyLaw ctx i _ args inst found ok (nativeList ds bounded inputs)
  | .alpha eq step =>
    trans (native step bounded inputs) (scope.alpha ctx _ _ eq)
  | .dummy s allowed closed step =>
    let grow : E.Premises (ctx ++ [.bound s]) hs := fun i =>
      trans (inputs i) (scope.weaken ctx s _ allowed (bounded _ (List.get_mem _ i)))
    let inner := native step (fun a ha => varsBelow_mono (by simp) (bounded a ha)) grow
    trans inner (Micromath.Implication.symm (scope.weaken ctx s _ allowed closed))
termination_by structural d

def nativeList {ctx : Context} {hs goals : List Preterm}
    (ds : AlphaDerivList T ctx hs goals)
    (bounded : ∀ h ∈ hs, Preterm.VarsBelow ctx.length h)
    (inputs : E.Premises ctx hs) : E.Premises ctx goals :=
  match ds with
  | .nil => fun i => Fin.elim0 i
  | .cons step rest => fun i =>
    Fin.cases (native step bounded inputs) (nativeList rest bounded inputs) i
termination_by structural ds

end

/-- A derived target theorem has its stated meaning in every model of
the published Micromath starting facts. -/
theorem valid {D : Type*} (φ : Micromath.Assignment D) (proj : Micromath.Projects φ)
    (model : ∀ c ∈ facts, Micromath.Holds φ c) {ctx : Context} {goal : Preterm}
    (p : E.Proof ctx goal) (a b : D) : φ E.truth a b = φ (E.denote ctx goal) a b :=
  (Micromath.symbolEquality_holds_iff φ proj _ _).mp (Evidence.holds p φ proj model) a b


end Interpretation

end Mettapedia.Languages.MM0.MicromathInterpretation
