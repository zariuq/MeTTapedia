module

public import Mettapedia.Validation.GSLT.FormationLawBeta
public import Mettapedia.GSLT.Compilation.Correctness.ResolvedEquationUseSearch

/-!
# The raw beta instance and its source-indexed obstruction
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.FormationLaws.Boundary

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FormationLaws
open Patterns.Closed

open Beta
open Patterns (model Guards)
open InferenceSearch (Goal Tests)
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType)
open ReferenceStep (equivalentSetoid)

variable (p : Program)

/-- Give the original occurrence checker exactly the visits selected
by the assembled program, including the ones subsequently promoted.
Its movement table still comes from the same application. -/
def table : ResolvedEquations.Tables p.input.family.source.literals p.input.family.reading :=
  ⟨p.rows.map (·.visit),
    ResolvedCollections.table p.input.family.source.literals p.input.family.reading 0⟩

def prior (r : Record) (x y : Pattern) : Bool :=
  let check := OpenTypingSearch.typed p.input.family.signature (fun _ => none)
  (ResolvedEquations.Use.readings check .empty [] x (table p) 0).any fun z =>
    (project p.input.proof p.input.family z.1).toOption == some (some r) &&
      z.2.1 == .forward && z.2.2.2 == y

def Raw (r : Record) (x y : Pattern) :=
  ∃ row ∈ p.rows, row.result = some r ∧
    Issued p.input.proof p.input.family row.visit r ∧
    ∃ d, ResolvedEquations.Use.Instance row.visit .forward
      (HasType p.input.family.signature (fun _ => none)) [] x y d .empty (table p).language
      (equivalentSetoid .empty (table p).language)

variable {p} {r : Record}

theorem prior_sound {x y : Pattern} (yes : prior p r x y) : Raw p r x y := by
  obtain ⟨⟨v,side,d,t⟩,seen,checks⟩ := List.any_eq_true.mp yes
  simp only [Bool.and_eq_true,beq_iff_eq] at checks
  obtain ⟨⟨read,rfl⟩,rfl⟩ := checks
  have issued : project p.input.proof p.input.family v = .ok (some r) := by
    cases h : project p.input.proof p.input.family v <;> rw [h] at read <;> cases read
    rfl
  obtain ⟨present,used⟩ := (ResolvedEquations.Use.readings_exact
    (OpenTypingSearch.typed p.input.family.signature (fun _ => none)) .empty [] x
    (table p)).sound 0 _ seen
  obtain ⟨row,mem,eq⟩ := List.mem_map.mp present
  change row.visit = v at eq
  subst v
  exact ⟨row,mem,Except.ok.inj (row.assigned.symm.trans issued),projected issued,d,used⟩

variable (p) {g : Guards}

/-- Only the immediate producers in the first diagonal are required
to be the direct application, abstraction and sort schemas. -/
def Direct (test : Tests (model g)) (r : Record) (q : Goal (model g) p.declarations) :=
  ∃ (i : Nat) (a : Judgments.Meaning.Assign Pattern) (n : Nat)
      (cs : List (Receipt (model g))) (first : Receipt (model g)), p.inferences[i]? = some r.inference ∧
    cs[Replay.guardCount r]? = some first ∧
    Patterns.Fields.direct "lean:sort" "lean:succ" p.inferences first ∧
    Replay.verify test p.declarations p.inferences (.rule i a n cs) q

def both : Bool :=
  p.conversions.any fun r => prior p r (app (lam ty) prop) prop &&
    prior p r (app (lam prop) ty) ty

/-- The old matcher can really emit both results at one marked law.
There is no direct typed use of that law on the ill-typed redex, even
allowing arbitrary deeper proofs and any producer of the right diagonal. -/
theorem separates (yes : both p) :
    ∃ r ∈ p.conversions, Raw p r (app (lam ty) prop) prop ∧ Raw p r (app (lam prop) ty) ty ∧
      ∀ (g : Guards) (test : Tests (model g)) (q : Goal (model g) p.declarations)
        (is : List Pattern), q.concl.2 = app (lam prop) ty :: ty :: is → ¬ Direct p test r q := by
  obtain ⟨r,mem,hit⟩ := List.any_eq_true.mp yes
  obtain ⟨good,bad⟩ := Bool.and_eq_true_iff.mp hit
  refine ⟨r,mem,prior_sound good,prior_sound bad,?_⟩
  rintro g test q is indices ⟨i,a,n,cs,c,origin,lhs,form,ran⟩
  obtain ⟨_,x,y,js,shape,_,ask,_⟩ := diagonals mem (Replay.conclusion ran origin)
  obtain ⟨rfl,same⟩ := List.cons.inj (indices.symm.trans shape)
  obtain ⟨rfl,rfl⟩ := List.cons.inj same
  obtain ⟨z,seen,asked⟩ := Replay.linked ran origin (Replay.left_slot r) lhs
  have conclusion := Option.some.inj (asked.symm.trans ask)
  exact Inversion.ill_typed (test := test) (q := z) (rest := app (lam prop) ty :: is)
    (congrArg Prod.snd conclusion) form seen

#print axioms prior_sound
#print axioms separates

end Mettapedia.Validation.GSLT.FormationLaws.Boundary
