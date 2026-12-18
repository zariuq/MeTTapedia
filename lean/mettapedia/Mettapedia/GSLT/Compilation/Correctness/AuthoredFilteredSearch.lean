module

public import Mettapedia.GSLT.Compilation.Correctness.AuthoredSearch
public import Mettapedia.GSLT.Compilation.Correctness.PresentedSearch

/-!
# Search over a filtered family of authored languages

A trial picks an index diagram cone, checks every requested equation
between routes, then uses the resulting leg at each occurrence of its
origin. Every local question sees a single receiving program. A larger
trial can enlarge the cone, the equality proofs or the local search.
There is no test here for nonexistence of a proof.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages

open _root_.CategoryTheory
open scoped _root_.CategoryTheory
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram (Represents)
open IndexedOperational IndexedOperational.OperationalColimits

universe v

namespace Stage.Guide

variable {A : Stage} (g : A.Guide)
  {m : Nat} (first last : Fin m → Pattern) (query : Fin m → Test)

/-- A finite network at a single reading. Repeated questions remain
distinct obligations. -/
def batch (n : Nat) : Bool :=
  (List.finRange m).all fun e => decide (last e ∈ g.answers n (first e) (query e))

theorem batch_ok (n : Nat) :
    g.batch first last query n = true ↔ ∀ e, last e ∈ g.answers n (first e) (query e) := by
  simp [batch]

/-- Every edge can have its own finite witness. Taking a common bound
uses persistence at all later levels. -/
theorem batch_iff :
    (∃ n, g.batch first last query n = true) ↔
      ∀ e, (query e).holds A.source (first e) (last e) := by
  constructor
  · rintro ⟨n, yes⟩ e
    exact (g.answers_exact _ _).sound n _ ((g.batch_ok _ _ _ n).mp yes e)
  · intro yes
    choose bounds enough using
      fun e => (g.answers_exact _ _).complete _ (yes e)
    refine ⟨Finset.univ.sup bounds,(g.batch_ok _ _ _ _).mpr ?_⟩
    exact fun e => enough e _ (Finset.le_sup (f := bounds) (Finset.mem_univ e))

theorem batch_run {L : Language} (guide : (data L).Guide) :
    (∃ n, guide.batch first last query n = true) ↔ Run L first last query :=
  (guide.batch_iff _ _ _).trans ((data L).one_program _ _ _)

end Stage.Guide

namespace Network

variable {I : Type} [SmallCategory I] [DecidableEq I]
  (R : PresentedRoutes.Presentation I)
  (F : I ⥤ Language) (guides : ∀ i, (data (F.obj i)).Guide)
  {V : Type v} {m : Nat}
  (origins : List I) (ne : origins ≠ []) (gens : List Nat)
  (origin : V → I) (inside : ∀ a, origin a ∈ origins.toFinset)
  (terms : V → Pattern) (src dst : Fin m → V) (query : Fin m → Test)

/-- No finiteness assumption on the presentation. Only the support
and the requested diagram of observations must be finite. -/
def search : Nat → Bool :=
  R.search origins ne gens fun k r =>
    (guides k).batch
      (fun e => (F.map (r _ (inside (src e)))).hom.mapTerm (terms (src e)))
      (fun e => (F.map (r _ (inside (dst e)))).hom.mapTerm (terms (dst e))) query

/-- A trial is sound even on a partial diagram. It supplies explicit
index certificates and a single translation supporting all the local
observations, including trace witnesses for primitive contractions. -/
theorem search_iff :
    (∃ n, search R F guides origins ne gens origin inside terms src dst query n = true) ↔
    R.Inside origins.toFinset gens ∧
      ∃ k w r, R.Certified origins.toFinset gens k w r ∧ Run (F.obj k)
        (fun e => (F.map (r _ (inside (src e)))).hom.mapTerm (terms (src e)))
        (fun e => (F.map (r _ (inside (dst e)))).hom.mapTerm (terms (dst e))) query := by
  unfold search
  refine (R.search_iff _ _ _ _).trans ?_
  refine and_congr_right (fun _ => exists_congr fun k => exists_congr fun w =>
    exists_congr fun r => and_congr_right fun _ => ?_)
  exact Stage.Guide.batch_run _ _ _ (guides k)

variable (free : R.Free) (certs : R.Supported) (h : R.Respects F)
  (good : R.Inside origins.toFinset gens) [Finite V]

include good in
/-- Equality in the colimit may first arise at a later stage. Likewise
a finite reduction can use declarations arriving from different branches.
Every such observation eventually has a successful executable trial. -/
theorem colimit_iff :
    let X := R.diagram free certs F h
    (∃ n, search R F guides origins ne gens origin inside terms src dst query n = true) ↔
    ∀ e, (query e).holds (theory (original X))
      (atSource X (R.project.obj (origin (src e))) (terms (src e)))
      (atSource X (R.project.obj (origin (dst e))) (terms (dst e))) := by
  intro X
  refine (search_iff R F guides origins ne gens origin inside terms src dst query).trans ?_
  exact (and_iff_right good).trans
    (named_routes R free certs F h good origin inside terms src dst query).symm

include good in
/-- An ind-morphism permits different representatives at each vertex.
Transport only asks for preservation of the displayed observation. -/
theorem carried {X : IndDiagram Language} (stage : V → X.I)
    (given : ∀ e, (query e).holds (theory (original X))
      (atSource X (stage (src e)) (terms (src e))) (atSource X (stage (dst e)) (terms (dst e))))
    (map : X.value ⟶ (R.diagram free certs F h).value)
    (leg : ∀ v, X.F.obj (stage v) ⟶ F.obj (origin v))
    (rep : ∀ v, Represents map (stage v) (R.project.obj (origin v)) (leg v)) :
    ∃ n, search R F guides origins ne gens origin inside
      (fun v => (leg v).hom.mapTerm (terms v)) src dst query n = true := by
  apply (search_iff R F guides origins ne gens origin inside _ src dst query).mpr
  exact ⟨good,carry_network R free certs F h good origin inside terms src dst query
    stage given map leg rep⟩

end Network

#print axioms Stage.Guide.batch_iff
#print axioms Network.search_iff
#print axioms Network.colimit_iff
#print axioms Network.carried

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages
