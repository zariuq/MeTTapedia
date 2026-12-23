module

public import Mettapedia.GSLT.Equations.RelationalPlan
public import Mettapedia.Logic.DerivationGraph
public import Mettapedia.UniversalAlgebra.Certificate

/-!
# Certifying a relational equality catalogue

A row records an operation, its argument classes and a result class.
A local certificate relates the operation on the chosen representatives
to the representative of the result. A conjunctive query can use many
rows, including the same row at different occurrences of the pattern.

Only local certificates are needed for sound answers. The converse uses
a flat pattern with one variable per argument. Completeness for a
specific instance additionally depends on coverage and class separation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.CertifiedMatching

open Mettapedia.UniversalAlgebra
open Mettapedia.Logic.DerivationGraph
open Mettapedia.GSLT.Equations.RecipeMatching
open Mettapedia.GSLT.Equations.RelationalPlan

variable {S : Signature} [DecidableEq S.Operation] {C : Type*}

/-- The proof graph may share subderivations. Its final claim is read
from a checked position. Metadata on nodes grants no authority. -/
def HasProof (E : EquationSystem S) (x y : Term S) : Prop :=
  ∃ (nodes : List (Node (Equation S) (EquationalRuleWitness E) Nat))
    (cache : Array (Equation S)) (root : Nat),
    replay (equationalRuleInterface E) nodes = some cache ∧ cache[root]? = some (x, y)

theorem hasProof_iff (E : EquationSystem S) (x y : Term S) :
    HasProof E x y ↔ EquationalConsequence E (x, y) :=
  (derives_iff_checked_graph (equationalRuleInterface E) (0 : Nat) (x, y)).symm

def Certified (g : Catalogue S C) (E : EquationSystem S) (rep : C → Term S) : Prop :=
  ∀ f c args, (c, args) ∈ g.rows f → HasProof E (.op f (rep ∘ args)) (rep c)

variable {g : Catalogue S C} {E : EquationSystem S} {rep : C → Term S}

/-- Compile a matching witness into a claim with a replayable derivation.
The argument on the right of each child proof is the representative
required on the left of the parent row proof. -/
theorem witness_of_query (ok : Certified g E rep) (ρ : Nat → C) (p : Term S) (c : C)
    (answer : query g ρ p c) : HasProof E (p.subst (rep ∘ ρ)) (rep c) := by
  rw [query_iff] at answer
  rw [hasProof_iff]
  induction p generalizing c with
  | var v =>
    change ρ v = c at answer
    subst c
    exact EquationalConsequence.refl E _
  | op f ps ih =>
    obtain ⟨args, present, children⟩ := answer
    exact EquationalConsequence.trans
      (EquationalConsequence.operation f _ _ (fun i => ih i _ (children i)))
      ((hasProof_iff ..).mp (ok f c args present))

/-- The local obligations are also necessary. Distinct formal variables
can still be valued at the same class. The construction covers nullary
operations without an inhabitance assumption on the class type. -/
theorem certified_iff_all_queries :
    Certified g E rep ↔
      ∀ ρ p c, query g ρ p c → HasProof E (p.subst (rep ∘ ρ)) (rep c) := by
  refine ⟨witness_of_query, ?_⟩
  intro valid f c args present
  let ρ (n : Nat) := if h : n < S.arity f then args ⟨n,h⟩ else c
  let p : Term S := .op f (fun i => .var i.val)
  have hits : query g ρ p c := by
    rw [query_iff]
    exact ⟨args, present, fun i => by simp [Catalogue.Matches, ρ, i.isLt]⟩
  have instantiated : p.subst (rep ∘ ρ) = .op f (rep ∘ args) := by
    simp only [p, Term.subst_op, Term.subst_var]
    apply congrArg (Term.op f)
    funext i
    simp [ρ, i.isLt]
  rw [← instantiated]
  exact valid ρ p c hits

/-- The model here is the free algebra of the input equations, independent
of both the relation evaluator and the retained rows. -/
theorem certified_iff_sound :
    Certified g E rep ↔
      g.Sound (TermQuotient.model E) (TermQuotient.classOf E ∘ rep) := by
  unfold Certified Catalogue.Sound
  refine forall_congr' fun f => forall_congr' fun c => forall_congr' fun args => ?_
  refine imp_congr_right fun _ => ?_
  change HasProof E _ _ ↔
    (TermQuotient.model E).interpret f
        (fun i => TermQuotient.classOf E ((rep ∘ args) i)) = TermQuotient.classOf E (rep c)
  rw [TermQuotient.model_interpret_classOf, TermQuotient.classOf_eq_iff, hasProof_iff]

/-- Exactly the represented instances with proofs are found, provided
distinct class identifiers have distinct denotations. -/
theorem query_iff_covered_proof [DecidableEq C] (ok : Certified g E rep)
    (separate : Function.Injective (TermQuotient.classOf E ∘ rep))
    (ρ : Nat → C) (p : Term S) (c : C) :
    query g ρ p c ↔
      g.Covered (TermQuotient.model E) (TermQuotient.classOf E ∘ rep) ρ p ∧
        HasProof E (p.subst (rep ∘ ρ)) (rep c) := by
  rw [query_iff, ← g.mem_roots_iff, hasProof_iff]
  exact g.roots_iff_generated E rep (certified_iff_sound.mp ok) separate ρ p c

/-- A new presentation may discharge the old axioms by derivation. This
transfers the existence of evidence without reusing stale input indices. -/
theorem transfer {F : EquationSystem S} (ok : Certified g E rep)
    (preserve : ∀ e ∈ E, HasProof F e.1 e.2) : Certified g F rep := by
  intro f c args present
  apply (hasProof_iff ..).mpr
  apply EquationalConsequence.translate_axioms (target := E)
  · exact fun e h => (hasProof_iff ..).mp (preserve e h)
  · exact (hasProof_iff ..).mp (ok f c args present)

namespace Examples

inductive Op where
  | a | f
  deriving DecidableEq

def signature : Signature where
  Operation := Op
  arity
    | .a => 0
    | .f => 1

instance : DecidableEq signature.Operation := inferInstanceAs (DecidableEq Op)

def a : Term signature := .op Op.a Fin.elim0
def f (t : Term signature) : Term signature := .op Op.f fun _ => t
def erase : EquationSystem signature := ⟨[(f (.var 0), .var 0)]⟩

abbrev Step := Node (Equation signature) (EquationalRuleWitness erase) Nat

/-- The first conclusion is used both under the constructor and in the
final transitivity. Changing the first parent of the last step breaks it. -/
def chain (first : Nat) : List Step :=
  [⟨(f a, a), .systemInstance ⟨0, by decide⟩ (fun _ => a), [], 10⟩,
   ⟨(f (f a), f a), .congruence Op.f (fun _ => f a) (fun _ => a), [0], 11⟩,
   ⟨(f (f a), a), .trans (f (f a)) (f a) a, [first, 0], 12⟩]

theorem shared_graph : HasProof erase (f (f a)) a := by
  refine ⟨chain 1, #[(f a, a), (f (f a), f a), (f (f a), a)], 2, ?_, ?_⟩ <;> decide

theorem wrong_parent : replay (equationalRuleInterface erase) (chain 0) = none := by
  decide

theorem future_parent : replay (equationalRuleInterface erase) (chain 2) = none := by
  decide

/-- The two representatives are provably equal. Only one result label
has been installed in the catalogue. -/
def representative : Bool → Term signature
  | false => a
  | true => f a

def table : Catalogue signature Bool where
  rows
    | .a => []
    | .f => [(false, fun _ => true)]

theorem installed : Certified table erase representative := by
  intro op c args present
  cases op with
  | a => cases present
  | f =>
    simp [table] at present
    rcases present with ⟨rfl, rfl⟩
    exact shared_graph

theorem flat_hit : query table (fun _ => true) (f (.var 0)) false := by
  rw [query_iff]
  exact ⟨fun _ => true, List.mem_singleton_self _, fun _ => rfl⟩

theorem separation_matters :
    table.Covered (TermQuotient.model erase) (TermQuotient.classOf erase ∘ representative)
        (fun _ => true) (f (.var 0)) ∧
    HasProof erase (f (f a)) (representative true) ∧
    ¬ query table (fun _ => true) (f (.var 0)) true := by
  refine ⟨⟨fun _ => ⟨true, rfl⟩, false, fun _ => true, List.mem_singleton_self _,
    fun _ => rfl⟩, ?_, ?_⟩
  · refine ⟨(chain 1).take 2, #[(f a, a), (f (f a), f a)], 1, ?_, ?_⟩ <;> decide
  · rw [query_iff]
    rintro ⟨args, member, _⟩
    simp [table] at member

/-- Replacing the erase law by a three-cycle separates the representatives.
The same shared proof would assert that applying the successor twice is
the identity. The cyclic model refutes this claim. -/
def periodThree : EquationSystem signature :=
  ⟨[(f (f (f (.var 0))), .var 0)]⟩

def rotation : Model signature (Fin 3) where
  interpret
    | .a, _ => 0
    | .f, args => args ⟨0, by decide⟩ + 1

theorem rotation_model : rotation.Satisfies periodThree := by
  intro e member
  change e ∈ [(f (f (f (.var 0))), .var 0)] at member
  rw [List.mem_singleton] at member
  subst e
  intro ρ
  change ρ 0 + 1 + 1 + 1 = ρ 0
  exact (by decide : ∀ i : Fin 3, i + 1 + 1 + 1 = i) (ρ 0)

theorem retraction_matters : ¬ HasProof periodThree (f (f a)) a := by
  intro proof
  have wrong := ((hasProof_iff ..).mp proof).holdsInModel rotation rotation_model (fun _ => 0)
  exact (by decide : (0 : Fin 3) + 1 + 1 ≠ 0) wrong

def splitRep : Bool → Term signature
  | false => a
  | true => f (f a)

theorem separated : Function.Injective (TermQuotient.classOf periodThree ∘ splitRep) := by
  intro x y same
  have consequence := (TermQuotient.classOf_eq_iff periodThree (splitRep x) (splitRep y)).mp same
  cases x <;> cases y
  · rfl
  · exact (retraction_matters ((hasProof_iff ..).mpr consequence.symm)).elim
  · exact (retraction_matters ((hasProof_iff ..).mpr consequence)).elim
  · rfl

theorem reinstalled : Certified table periodThree splitRep := by
  intro op c args present
  cases op with
  | a => cases present
  | f =>
    simp [table] at present
    rcases present with ⟨rfl, rfl⟩
    refine ⟨[⟨(f (f (f a)), a), .systemInstance ⟨0, by decide⟩ (fun _ => a), [], 11⟩],
      #[(f (f (f a)), a)], 0, ?_, ?_⟩ <;> decide

/-- Even with separated labels and a certified application row, the
missing nullary row cannot be recovered by any join order. -/
theorem coverage_matters :
    HasProof periodThree a (splitRep false) ∧
    ¬ table.Covered (TermQuotient.model periodThree) (TermQuotient.classOf periodThree ∘ splitRep)
      (fun _ => false) a ∧
    ¬ query table (fun _ => false) a false := by
  have absent : ¬ table.Covered (TermQuotient.model periodThree)
      (TermQuotient.classOf periodThree ∘ splitRep) (fun _ => false) a := by
    rintro ⟨_, c, args, member, _⟩
    cases member
  refine ⟨(hasProof_iff ..).mpr (EquationalConsequence.refl _ _), absent, ?_⟩
  exact fun q => absent ((query_iff_covered_proof reinstalled separated _ _ _).mp q).1

end Examples

end Mettapedia.Validation.GSLT.CertifiedMatching
