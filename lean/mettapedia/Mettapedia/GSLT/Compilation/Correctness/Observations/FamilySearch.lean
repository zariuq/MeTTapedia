module

public import Mettapedia.GSLT.Compilation.Correctness.Observations.FamilyMovements

/-!
# Finding operational observations at one receiver

A finite search index chooses the words and their commutations, then
a separate finite derivation for each requested observation. A missing
derivation at that index rules out only this choice. In particular a
nonterminating branch cannot block a different finite derivation.

A run ends up to the equations. A path may also go through intermediate
sort displays. Searching for the latter uses the original ordered list
of typed path premises.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation.Positive

open _root_.CategoryTheory
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.GSLT.IndexedOperational
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open PresentedRoutes IndCompiler IndCompiler.Contextual DependentJudgments
open Receiving (ActionOf PositiveImages positive positive_image positive_observed)
open Program (Reads Reading)
open Motion (observe)

open Mettapedia.Computability.PrefixEnumeration (Enumeration)
open OperationalColimits (inject theory Test)

namespace Search

variable (A : Program)

/-- A state is recoverable from a typed equation. A fixed endpoint
fills the unused slots in the enumeration of claims. -/
def endpoints (x : A.State) : Enumeration A.State :=
  A.code.claims.image (fun q => match A.view q with
    | .equation a _ => a
    | _ => x) (by
      intro y
      refine ⟨reflClaim A y,?_⟩
      simp only [(A.view_equation ..).mpr (reflClaim_observe A y)])

def lines : Enumeration A.Packet := A.code.claims.product A.code.proposals

def equations : Enumeration A.Conversion :=
  ((lines A).product (Enumeration.encodable Bool)).lists

def actions (x : A.State) : Enumeration A.Action :=
  let points := endpoints A x
  let sides := (points.product points).product (equations A)
  (sides.product ((lines A).product sides)).image
    (fun ⟨⟨⟨s,a⟩,l⟩,p,⟨b,t⟩,r⟩ => ⟨s,a,b,t,l,p,r⟩)
    (fun w => ⟨⟨⟨⟨w.start,w.left⟩,w.before⟩,w.central,⟨w.right,w.finish⟩,w.after⟩,rfl⟩)

def candidates (x : A.State) : ∀ t : Test, Enumeration (A.Evidence t)
  | .same => Enumeration.encodable Unit
  | .equivalent => equations A
  | .contraction => actions A x
  | .reach => (actions A x).lists
  | .modulo => (endpoints A x).product ((actions A x).lists.product (equations A))

def probe (x y : A.State) (t : Test) (n : Nat) : Bool :=
  ((candidates A x t).atRank n).any (A.verify x y t)

theorem probe_iff (x y : A.State) (t : Test) :
    (∃ n, probe A x y t n) ↔ t.holds A.sourceGraph x y :=
  (Enumeration.search_iff _ _).trans (A.verifies t x y)

end Search

/-- An effective presentation of the operational tests at scale `r`. -/
structure Probes (r : ∀ A : Program, Reading A) where
  check : ∀ A : Program, A.State → A.State → Test → Nat → Bool
  exact_at : ∀ A x y t, (∃ n, check A x y t n) ↔ t.holds (graph (r A)) x y

namespace Probes

def one : Probes Reading.one := ⟨Search.probe,Search.probe_iff⟩

/-- A path of paths can be flattened, retaining both endpoints. -/
def transitive (r : ∀ A : Program, Reading A)
    (refl : ∀ A x, (r A).step x x)
    (compose : ∀ A {x y z}, (r A).step x y → (r A).step y z → (r A).step x z)
    (tryEdge : ∀ A : Program, A.State → A.State → Nat → Bool)
    (found : ∀ A x y, (∃ n, tryEdge A x y n) ↔ (r A).step x y) : Probes r where
  check A x y t := match t with
    | .same => Search.probe A x y .same
    | .equivalent => Search.probe A x y .equivalent
    | _ => tryEdge A x y
  exact_at A x y t := by
    have collapse (a b : A.State) : (graph (r A)).MultiStep a b → (r A).step a b :=
      GSLT.MultiStep.rec (S := graph (r A)) (motive := fun s t _ => (r A).step s t)
        (refl A) (fun p _ h => compose A p h)
    have lift (p : (r A).step x y) : (graph (r A)).MultiStep x y := .step p (.refl _)
    cases t with
    | same => exact Search.probe_iff A x y .same
    | equivalent => exact Search.probe_iff A x y .equivalent
    | contraction => exact found A x y
    | reach => exact (found A x y).trans ⟨lift,collapse x y⟩
    | modulo =>
      refine (found A x y).trans ⟨fun p => ⟨y,lift p,.refl _⟩,?_⟩
      rintro ⟨z,run,same⟩
      exact (r A).around (.refl _) (collapse x z run) same

def runs : Probes Reading.run :=
  transitive Reading.run (fun A x => GSLT.closure_step_refl (S := A.sourceGraph) x)
    (fun _ _ _ _ => GSLT.closure_step_trans)
    (fun A x y => Search.probe A x y .modulo) (fun A x y => Search.probe_iff A x y .modulo)

def paths : Probes Reading.any :=
  transitive Reading.any (fun _ _ => .refl)
    (fun _ _ _ _ p q => Relation.ReflTransGen.trans p q) Program.joins Program.joins_iff

end Probes

namespace Family

open ListedRepresentatives (ranks ranks_onto)

variable {J : Type} [SmallCategory J] [DecidableEq J] {P : Presentation J}
    (F : Family P) {r : ∀ A : Program, Reading A} (test : Probes r)
    {V : Type*} [Finite V] {m : Nat} (sites : List J) (ne : sites ≠ []) (links : List Nat)
    (origin : V → J) (mem : ∀ v, origin v ∈ sites.toFinset)
    (x : ∀ v, (F.input (origin v)).program.State) (src dst : Fin m → V) (ask : Fin m → Test)

def discover : Nat → Bool :=
  P.search sites ne links fun k legs n =>
    let point v := (F.action (legs _ (mem v))).state (x v)
    (List.finRange m).all fun e =>
      test.check (F.input k).program (point (src e)) (point (dst e)) (ask e) (ranks m n e)

/-- The input contains no chosen receiver. The search ranges over
admissible cones and derivations together, including on an infinite
diagram with several possible representatives of each term. -/
theorem discover_iff (free : P.Free) (support : P.Supported) (keeps : F.Carries r)
    (inside : P.Inside sites.toFinset links) :
    let D := F.system free keeps support
    (∃ n, F.discover test sites ne links origin mem x src dst ask n) ↔
      ∀ e, (ask e).holds (theory D)
        (inject D (P.project.obj (origin (src e))) (x (src e)))
        (inject D (P.project.obj (origin (dst e))) (x (dst e))) := by
  intro D
  unfold discover
  rw [P.search_iff,and_iff_right inside]
  refine Iff.trans ?_ (F.common_stage free keeps support inside origin mem x src dst ask).symm
  refine exists_congr fun k => exists_congr fun _ => exists_congr fun legs =>
    and_congr_right (fun _ => ?_)
  rw [and_iff_right (F.input k).witnessed]
  simp only [List.all_eq_true,List.mem_finRange,forall_const]
  constructor
  · rintro ⟨n,h⟩ e
    exact (test.exact_at ..).mp ⟨_,h e⟩
  · intro done
    choose choices ok using fun e => (test.exact_at ..).mpr (done e)
    obtain ⟨n,same⟩ := ranks_onto _ choices
    exact ⟨n,fun e => by rw [same]; exact ok e⟩

section Execution

variable {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Interface.Frames Tm Hom) (a : Obj) (prior : G)

include ne in
/-- Individual steps, literal equality, conversion, runs and runs up to
conversion may be mixed, provided the actions preserve single steps. -/
theorem execute_at_once (free : P.Free) (support : P.Supported) (keeps : F.Carries Reading.one)
    (inside : P.Inside sites.toFinset links) :
    (∃ n, F.discover .one sites ne links origin mem x src dst ask n) ↔
      ∃ k word legs, P.Certified sites.toFinset links k word legs ∧ (F.input k).Witnessed ∧
        ∀ e, (ask e).holds ((F.input k).program.executionGraph X a prior)
          ((F.action (legs _ (mem (src e)))).state (x (src e)))
          ((F.action (legs _ (mem (dst e)))).state (x (dst e))) := by
  refine (F.discover_iff .one sites ne links origin mem x src dst ask free support keeps inside).trans ?_
  refine (F.common_stage free keeps support inside origin mem x src dst ask).trans ?_
  refine exists_congr fun k => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right (fun _ => and_congr_right (fun _ => forall_congr' (fun e => ?_)))
  exact (F.input k).program.observed X a prior _ _ _

/-- At the most permissive scale the receiver chooses a list of typed
paths for every edge of the question graph. It schedules their ordered
concatenation in a single execution of the compiled program. -/
theorem execute_paths (free : P.Free) (support : P.Supported)
    (inside : P.Inside sites.toFinset links) :
    (∃ n, F.discover .paths sites ne links origin mem x src dst (fun _ => .contraction) n) ↔
      ∃ k word legs, P.Certified sites.toFinset links k word legs ∧ (F.input k).Witnessed ∧
        ∃ paths : Fin m → List (F.input k).Claim,
          (∀ e, (F.input k).program.linked
            ((F.action (legs _ (mem (dst e)))).state (x (dst e))).val
            ((F.action (legs _ (mem (src e)))).state (x (src e))).val (paths e)) ∧
          ordered X a prior (F.input k).program.system (List.ofFn paths).flatten := by
  refine (F.discover_iff .paths sites ne links origin mem x src dst (fun _ => .contraction)
    free support F.carries_paths inside).trans ?_
  refine (F.common_stage free F.carries_paths support inside origin mem x src dst
    (fun _ => .contraction)).trans ?_
  refine exists_congr fun k => exists_congr fun _ => exists_congr fun legs =>
    and_congr_right (fun _ => and_congr_right (fun _ => ?_))
  let B := (F.input k).program
  let p v := (F.action (legs _ (mem v))).state (x v)
  change (∀ e, B.Reaches (p (src e)) (p (dst e))) ↔ _
  simp only [Program.reaches_iff,Program.closed_iff,ordered_iff]
  constructor
  · intro each
    choose paths agrees issued using each
    refine ⟨paths,agrees,fun q h => ?_⟩
    obtain ⟨part,seen,hq⟩ := List.mem_flatten.mp h
    obtain ⟨e,rfl⟩ := List.mem_ofFn.mp seen
    exact issued e q hq
  · rintro ⟨paths,seen,done⟩ e
    exact ⟨paths e,seen e,fun q h =>
      done q (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨e,rfl⟩,h⟩)⟩

end Execution

#print axioms execute_at_once
#print axioms execute_paths

#print axioms discover_iff
#print axioms Probes.one
#print axioms Probes.runs
#print axioms Probes.paths

end Family
end Mettapedia.GSLT.FamilyInterpretation.Positive
