module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.CheckedPages
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.Legible

/-!
# A page by its readings

The inferences of a definition are indexed by sites, which the kernel does not list. The readings are a list that it
computes (`FamilyFormation.readings`), and every site has one of them. `page_inference` applies an inference of the page
of a definition, given by its reading. `checker_inference` does this for the page with proofs: from some proof of every
premise it gives some proof of the conclusion.

`writtenProofs` is a way of writing the proofs from one term for every inference that concludes a declared judgment.
`proofs_of_readings` finds these terms by going through the readings. `constantProofs` takes one closed term for all of
them, so a page has proofs of every sort that has a closed term.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt)
open GuardedPremises (Facts Query Requires supply unit empty)
open ParametricDecode (Declarations)
open ParametricSource (objects relations arities Condition ParameterTerms)
open SortInstantiation (atContext)
open SuppliedJudgments
open FamilyFormation

variable {H : Sorts} {V : Type}

/-! ## A way of writing the proofs -/

section Written
variable {cs : Schemes H Constructor} {decl tests : Schemes H Relation} (L : Page cs decl tests) (P : ProofSort H)

/-- What a proof of the conclusion of an inference is written with: its unknowns and the proofs of its premises. -/
abbrev Page.ProofTerm (s : L.Site) :=
  Term (ParameterTerms (CollectionSplices.extend cs) (extended (L.frame s) (L.proofs P s))) [] (P.at (L.Parameters s))

/-- **Proofs from one term for every inference** that concludes a declared judgment. -/
def Page.writtenProofs (term : ∀ s, Proved (L.conclusion s) → L.ProofTerm P s) : L.Proofs P where
  answer s := complete (lifted (L.proofs P s) P 0 (bs := []) (L.conclusion s)) fun proved => term s (by
    revert proved
    generalize L.conclusion s = j
    obtain ⟨⟨i, τ⟩, xs⟩ := j
    cases i <;> exact id)
  forgets _ := forget_complete _ _

/-- **Constant proofs**: one closed term of the sort `P` is the proof of every conclusion. The page with these proofs
says what is derivable. A proof does not show which inference it stands for. -/
def Page.constantProofs (term : ∀ {U : Type} (F : Frame (Constructor.signature (CollectionSplices.extend cs) U)),
    Term (ParameterTerms (CollectionSplices.extend cs) F) [] (P.at U)) : L.Proofs P :=
  L.writtenProofs P fun _ _ => term _
end Written

/-! ## One inference, given by its reading -/

section Definition
variable {d : Declarations H}

set_option smartUnfolding false in
/-- The page that has one inference, given by its reading. -/
abbrev single (r : Reading d) : Page (.ofList d.constructors) (declared d.judgments) (claims H) where
  Site := Unit
  Parameters _ := Parameter r.names
  frame _ := ParametricSource.frame r.scope
  asks _ := r.body.1.filterMap askOf
  checks _ := r.body.1.filterMap checkOf
  conclusion _ := r.body.2

/-- **A page has proofs of the sort `P` as soon as every reading has a term for one.** -/
theorem proofs_of_readings {rs : List (Reading d)} (read : readings d = .ok rs) (P : ProofSort H)
    (terms : ∀ r ∈ rs, Nonempty (Proved ((single r).conclusion ()) → (single r).ProofTerm P ())) :
    Nonempty ((pageOf d).Proofs P) := by
  have each (s : Site d) : Nonempty (Proved ((pageOf d).conclusion s) → (pageOf d).ProofTerm P s) :=
    terms _ ((reading_mem read _).mpr ⟨s, rfl⟩)
  exact ⟨(pageOf d).writtenProofs P fun s => (each s).some⟩

section Inferences
variable [DecidableEq V] {B : Frame (objects d V)} {C : GuardedPremises.Interpretation B} {rs : List (Reading d)}

set_option smartUnfolding false in
/-- **An inference of the page of a definition.** The page asks only for the premises that are judgments. -/
theorem page_inference (read : readings d = .ok rs) {D : Query (relations d) B → Prop}
    (closed : ClosedOf (pageOf d).logic B C (fun _ _ => True) D) {r : Reading d} (mem : r ∈ rs) (Ω : List (Ty H V))
    (σ : Parameter r.names → Ty H V)
    (θ : OpenAssignment ((SortInstantiation.change (ParametricSource.constructors d) (relations d) σ).frame
      (ParametricSource.frame r.scope)).arity B.arity Ω) (hs : Facts (relations d) B Ω)
    (given : ∀ p ∈ r.body.1, (∃ q, p = .claim q) → Requires C σ θ D p (unit B) (empty B) hs) :
    D ⟨Ω, hs, supply θ (unit B) (empty B) (atContext σ r.body.2)⟩ := by
  obtain ⟨s, rfl⟩ := (reading_mem read r).mp mem
  refine closed.rule s Ω trivial σ θ hs fun p inside => given p (premises_sub inside) ?_
  rcases List.mem_append.mp inside with claim | claim <;> obtain ⟨a, _, rfl⟩ := List.mem_map.mp claim <;>
    exact ⟨_, rfl⟩

omit [DecidableEq V] in
/-- **An inference of the page with proofs**: from some proof of every premise, some proof of the conclusion. -/
theorem checker_inference (read : readings d = .ok rs) {P : ProofSort H} (W : (pageOf d).Proofs P)
    {D : Query (table (withProofs P (declared d.judgments)) (claims H)) B → Prop}
    (closed : (pageOf d).ClosedWithProofs B W D) {r : Reading d} (mem : r ∈ rs) (Ω : List (Ty H V))
    (σ : Parameter r.names → Ty H V) (θ : (single r).Values B Ω () σ)
    (hs : Facts (table (withProofs P (declared d.judgments)) (claims H)) B Ω)
    (asks : ∀ a ∈ (single r).asks (), ∃ p, D ⟨_, provedFacts σ a.hypotheses θ hs,
      asked p (renamed (across P σ _ _) (SuppliedJudgments.read (rs := declared d.judgments) σ θ _ a.judgment))⟩)
    (checks : ∀ c ∈ (single r).checks (), D ⟨_, provedFacts σ c.hypotheses θ hs,
      tested (renamed (across P σ _ _) (SuppliedJudgments.read (rs := claims H) σ θ _ c.judgment))⟩) :
    ∃ j', forget j' = answer (rs := table (declared d.judgments) (claims H)) σ θ ((single r).conclusion ()) ∧
      D ⟨Ω, hs, j'⟩ := by
  obtain ⟨s, rfl⟩ := (reading_mem read r).mp mem
  have proofs (k : Fin ((pageOf d).asks s).length) := asks _ (List.get_mem _ k)
  choose p derived using proofs
  exact ⟨_, (pageOf d).forget_conclusion W (s := s) ⟨σ, θ⟩ p, closed.rule s σ θ p hs derived checks⟩
end Inferences
end Definition

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
