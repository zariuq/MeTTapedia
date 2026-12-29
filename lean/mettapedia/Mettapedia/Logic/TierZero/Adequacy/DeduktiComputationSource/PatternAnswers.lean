module

public import Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.RuleTold
public import Mettapedia.GSLT.Dedukti.PatternConditions
public meta import Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.Page
import all Init.Data.Repr

/-!
# Pattern conditions on the Dedukti page

A successful answer to the pattern judgment gives a completed expression,
its type and a collection of facts about any assignment that makes the
expression typable. The conditions must apply to the very same assignment
even when they are nested below another binder.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.PatternAnswers

open Mettapedia.GSLT
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Theory Value
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.LFTyping (Ctx)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.GSLT.Dedukti (Theory Conv RuleTypingLaws PatternFact)
open Mettapedia.Logic.Relation (Confluent IsNormalFormOf)
open Mettapedia.OSLF.Binding hiding instantiate Ctx
open CodedDerivations
open FamilyFormation.WrittenOut (T noSorts)
open RuleValues
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

variable {V : Type} {Γ : List (Ty K V)}

abbrev TreeAt (Γ : List (Ty K V)) (s : Ty K V) := T (names (V := V)) Γ s

def pairAt (F G : TreeAt Γ fact) : TreeAt Γ fact :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Both"), noSorts⟩, rfl⟩) (.cons F (.cons G .nil))

def hasAt (a A : TreeAt Γ expr) : TreeAt Γ fact :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Has"), noSorts⟩, rfl⟩) (.cons a (.cons A .nil))

def givesAt (d : TreeAt Γ depth) (a b : TreeAt Γ expr) : TreeAt Γ fact :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Gives"), noSorts⟩, rfl⟩) (.cons d (.cons a (.cons b .nil)))

def areAt (a b : TreeAt Γ expr) : TreeAt Γ fact :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Are"), noSorts⟩, rfl⟩) (.cons a (.cons b .nil))

def eachAt (A : TreeAt Γ expr) (F : TreeAt (expr :: Γ) fact) : TreeAt Γ fact :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Each"), noSorts⟩, rfl⟩)
    (show Args (ParametricSource.ParameterTerms Terms names) [([], expr), ([expr], fact)] Γ from
      .cons (bs := []) A (.cons F .nil))

def depthAt : Nat → TreeAt Γ depth
  | 0 => Here
  | n + 1 => Below (depthAt n)

def factAt : {Γ : List (Ty K V)} → Choice Γ → PatternFact → TreeAt Γ fact
  | _, _, .nothing => Nothing
  | _, κ, .both F G => pairAt (factAt κ F) (factAt κ G)
  | _, κ, .has t A => hasAt (instanceAt κ t) (instanceAt κ A)
  | _, κ, .gives d a b => givesAt (depthAt d) (instanceAt κ a) (instanceAt κ b)
  | _, κ, .are a b => areAt (instanceAt κ a) (instanceAt κ b)
  | _, κ, .each D F => eachAt (instanceAt κ D) (factAt κ.bound F)

def patternAt (p q A : TreeAt Γ expr) (F : TreeAt Γ fact) : J names Γ :=
  ⟨⟨.inl (judgment% "pattern"), noSorts⟩, .cons p (.cons q (.cons A (.cons F .nil)))⟩

def variableAt (a : TreeAt Γ expr) : J names Γ :=
  ⟨⟨.inl (judgment% "variable"), noSorts⟩, .cons a .nil⟩

section
variable (name : Nat → String) (m : String → Nat)

theorem depth_read (ν : Nat → Value) (n : Nat) :
    (valueOf name m ν (depthAt (Γ := Γ) n)).here.depth = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact kernel! congrArg Nat.succ ih

variable (named : ∀ c, name (m c) = c)
include named

theorem fact_read : ∀ (F : PatternFact) {Γ : List (Ty K V)} (κ : Choice Γ) (ν : Nat → Value),
    (valueOf name m ν (factAt κ F)).here.fact = F.inst fun i => (valueOf name m ν (κ i)).here.term
  | .nothing, _, _, _ => rfl
  | .both F G, _, κ, ν => by
    rw [PatternFact.inst, ← fact_read F κ ν, ← fact_read G κ ν]
    kernel_rfl
  | .has t A, _, κ, ν | .are t A, _, κ, ν => by
    rw [PatternFact.inst, ← valueOf_instanceAt name m named t κ ν, ← valueOf_instanceAt name m named A κ ν]
    kernel_rfl
  | .gives d a b, Γ, κ, ν => by
    rw [PatternFact.inst, ← valueOf_instanceAt name m named a κ ν, ← valueOf_instanceAt name m named b κ ν]
    exact kernel! congrArg (fun z => PatternFact.gives z
      (valueOf name m ν (instanceAt κ a)).here.term (valueOf name m ν (instanceAt κ b)).here.term)
      (depth_read (Γ := Γ) name m ν d)
  | .each D F, _, κ, ν => by
    rw [PatternFact.inst, ← valueOf_instanceAt name m named D κ ν, ← valueOf_bound name m κ ν,
      ← fact_read F κ.bound (fresh ν)]
    kernel_rfl
end

variable [DecidableEq V] {Θ θ : Theory} {fixed : String → Prop}
  (L : RuleTypingLaws Θ θ fixed) (bodies : Θ.ClosedBodies) (types : Θ.ClosedTypes)
  {C : GuardedPremises.Interpretation (names (V := V))}
  {p : TreeAt Γ expr} {q A : LF.Term} {F : PatternFact} {κ : Choice Γ} {Δ : Ctx}

include bodies types

set_option smartUnfolding false in
/-- Each answer of the authored pattern judgment gives necessary conditions
on every assignment of the variables in its question. -/
theorem necessary (name : Nat → String) (m : String → Nat) (named : ∀ c, name (m c) = c)
    (locals : ∀ s ∈ Γ, s = expr) (vs : List (TreeAt Γ expr))
    (answered : AnswersWith kernel C (TellsForRules Θ fixed)
      ⟨Γ, vs.map variableAt, patternAt p (instanceAt κ q) (instanceAt κ A) (factAt κ F)⟩)
    (ν : Nat → Value) (entries : L.Entries Δ) (B : LF.Term) :
    let σ := fun i => (valueOf name m ν (κ i)).here.term
    L.Ty Δ (Dedukti.inst σ q) B →
      L.Ty Δ (Dedukti.inst σ q) (Dedukti.inst σ A) ∧ (F.inst σ).Holds L Δ := by
  have holds := holds_of_answer L name (told_holds L bodies types named) answered
  have question : Pattern L ⟨Δ, true⟩ (valueOf name m ν (instanceAt κ q))
      (valueOf name m ν (instanceAt κ A)) (valueOf name m ν (factAt κ F)) := by
    refine kernel! holds ⟨Δ, true⟩ ν ?_ ?_
    · intro i code found
      change (Γ.map (codeTy formers (fun _ => 0)))[i]? = some code at found
      rw [List.getElem?_map] at found
      obtain ⟨s, atVar, rfl⟩ := Option.map_eq_some_iff.mp found
      rw [locals s (List.mem_of_getElem? atVar)]
      intro univ
      have impossible : SortCode.former 0 [] = SortCode.former 1 [] := kernel! univ
      cases impossible
    · intro h mem
      obtain ⟨j, inItems, rfl⟩ := List.mem_map.mp mem
      obtain ⟨k, inPage, rfl⟩ := List.mem_map.mp inItems
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp inPage
      exact fun _ _ _ => trivial
  have result := question rfl entries B
  rw [valueOf_instanceAt name m named, valueOf_instanceAt name m named, fact_read name m named] at result
  exact result

open Dedukti.PatternConflict
set_option smartUnfolding false

variable {d : Nat} (locals : ∀ s ∈ Γ, s = expr) (vs : List (TreeAt Γ expr))
  (answered : AnswersWith kernel C (TellsForRules Θ fixed)
    ⟨Γ, vs.map variableAt, patternAt p (instanceAt κ q) (instanceAt κ A) (factAt κ F)⟩)
  (positions : Variables κ d) (qs : LF.WellScoped d q) (ascope : LF.WellScoped d A)
  (fs : Scoped d F) (σ : Nat → LF.Term) (entries : L.Entries Δ)
include locals answered positions qs ascope fs entries

/-- The pattern variables stand for arbitrary terms in the receiving
context. The computed type and all conditions use their joint instance. -/
theorem arbitrary_instance {B : LF.Term} (typed : L.Ty Δ (Dedukti.inst σ q) B) :
    L.Ty Δ (Dedukti.inst σ q) (Dedukti.inst σ A) ∧ (F.inst σ).Holds L Δ := by
  obtain ⟨m, apart⟩ := exists_numbers
  let name := Function.invFun m
  have named : ∀ c, name (m c) = c := Function.leftInverse_invFun apart
  let ν : Nat → Value := fun i => {here := {term := σ i}}
  have eq : ∀ i < d, (valueOf name m ν (κ i)).here.term = σ i := by
    intro i small
    obtain ⟨v, atName, index⟩ := positions i small
    have read : treeOf m (κ i) = .idx i :=
      (congrArg (treeOf m) atName).trans (congrArg SignatureIndexedABT.Term.idx index)
    rw [valueOf, read]
    rfl
  have result := necessary L bodies types name m named locals vs answered ν entries B
  dsimp only at result
  rw [Dedukti.inst_congr qs eq, Dedukti.inst_congr ascope eq, fs.congr eq] at result
  exact result typed

/-- A cyclic demand in the answer excludes typing this left side at
every assignment normalizing at the given variable. -/
theorem no_cyclic_instance (conf : Confluent (Dedukti.Step θ)) (head : θ.Headed)
    {i j : Nat} {n : LF.Term} (edge : Edge θ fixed F true i j)
    (back : Connected θ fixed F j i) (normal : IsNormalFormOf (Dedukti.Step θ) (σ i) n)
    (B : LF.Term) : ¬ L.Ty Δ (Dedukti.inst σ q) B := by
  intro typed
  have claim := arbitrary_instance L bodies types locals vs answered positions qs ascope fs σ entries typed
  exact conflict conf head edge back normal claim.2

theorem no_missing_instance (conf : Confluent (Dedukti.Step θ)) (head : θ.Headed)
    {f g a b : LF.Term} {s : Bool} (eq : Demand fixed F (.lam f a) (.lam g b))
    (path : At θ 1 0 a s) (absent : Dedukti.Commutativity.occurs 0 b = false)
    (B : LF.Term) : ¬ L.Ty Δ (Dedukti.inst σ q) B := by
  intro typed
  have claim := arbitrary_instance L bodies types locals vs answered positions qs ascope fs σ entries typed
  exact missing_under conf head eq path absent claim.2

theorem repeated (B : LF.Term) (typed : L.Ty Δ (Dedukti.inst σ q) B)
    {x a b : LF.Term} (one : Assigned F x a) (two : Assigned F x b) :
    Conv θ (Dedukti.inst σ a) (Dedukti.inst σ b) := by
  have claim := arbitrary_instance L bodies types locals vs answered positions qs ascope fs σ entries typed
  exact one.agree two claim.2

end Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.PatternAnswers
