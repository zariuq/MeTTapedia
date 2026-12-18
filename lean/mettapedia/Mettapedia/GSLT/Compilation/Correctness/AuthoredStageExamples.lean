module

public import Mettapedia.GSLT.Compilation.Correctness.AuthoredObservations
public meta import Mettapedia.GSLT.Compilation.Correctness.AuthoredObservations

/-!
# Controls for authored contextual programs

The examples keep an occurrence at an exact argument or binder port,
and compare the admitted profile with the additional compatible places.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Examples

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.Control (FrameSet FramedAt)
open EvaluationScopedValues (scope scope_injective)
open ContextualReduction (execute execute_iff)
open ModuleGrammar (Files)

def returning (x : Pattern) := Pattern.apply "Return" [x]
def echo : RewriteRule := ⟨"Echo",[("p",.base "T")],[],returning (.fvar "p"),.fvar "p",none⟩
def witness (i : Nat) (x : Pattern) := Witness.rule i [("p",x)] []
def before (name : String) := Pattern.apply "Bind" [.lambda (some name) (returning (.bvar 0))]
def after (name : String) := Pattern.apply "Bind" [.lambda (some name) (.bvar 0)]
def visit : Visit := ⟨[.port 0],2⟩

/-- A port must actually be present. Conversion congruence by itself
does not give a permission for this observation. -/
theorem binder_iff (A : Stage) (name : String) (m : A.reading = .presentation)
    (declared : A.definition.rewrites[2]? = some echo) :
    execute A.reading A.select A.places A.result.program visit.observe
      (scope (before name)) (scope (after name)) ↔
    (A.places.port () "Bind" [.lambda (some name) (returning (.bvar 0))] 0).isSome := by
  refine Iff.trans (execute_iff A.provider A.definition A.reading A.select A.places
    visit.observe (before name) (scope (after name))) ?_
  constructor
  · rintro ⟨z,framed,_⟩
    cases framed with
    | port _ openAt => exact Option.isSome_iff_exists.mpr ⟨_,openAt⟩
  · intro allowed
    obtain ⟨opener,openAt⟩ := Option.isSome_iff_exists.mp allowed
    refine ⟨after name,?_,rfl⟩
    rw [m]
    refine FramedAt.port (n := 1) (b := .lambda (some name) (returning (.bvar 0)))
      (body := returning (.bvar 0)) (body' := .bvar 0) [] openAt rfl rfl ?_
    intro names length _ _
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp length
    refine FramedAt.root ⟨witness 2 (.fvar x),⟨_,_,rfl⟩,?_⟩
    simp [LanguageDef.NamedFreeContext.openNames, Substitution.openBVar, returning]
    change StepValid A.provider A.definition (returning (.fvar x)) (witness 2 (.fvar x)) (.fvar x)
    exact .rule (rule := echo) (final := [("p",.fvar x)])
      declared (List.mem_singleton_self _) (.nil _) rfl

theorem compatible_binder (A : Stage) (m : A.reading = .presentation)
    (declared : A.definition.rewrites[2]? = some echo) (name : String) :
    execute A.reading A.select (ContextualReduction.compatible A.definition) A.result.program
      visit.observe (scope (before name)) (scope (after name)) :=
  (binder_iff {A with places := ContextualReduction.compatible A.definition} name m declared).mpr rfl

theorem blocked_binder (A : Stage) (m : A.reading = .presentation)
    (declared : A.definition.rewrites[2]? = some echo) (name : String)
    (blocked : A.places.port () "Bind" [.lambda (some name) (returning (.bvar 0))] 0 = none) :
    ¬ execute A.reading A.select A.places A.result.program visit.observe
      (scope (before name)) (scope (after name)) := by
  rw [binder_iff A name m declared,blocked]
  decide



theorem charged_binder (A : Stage) (m : A.reading = .presentation)
    (declared : A.definition.rewrites[2]? = some echo) (name : String) :
    let B := { A with places := ContextualReduction.compatible A.definition }
    ∃ (t : AuthoredCompilation.DeclaredImage) (N : Nat) (bill : List (Charge ℕ)),
      (∀ n ≥ N, B.Offered n t) ∧
      ContextualReduction.Trace
        (ContextualReduction.segment B.reading B.select B.places t.program)
        [visit.observe] (scope (before name)) (scope (after name)) ∧
      [visit].mapM (charge [⟨"Echo",3⟩] .inert t) = some bill ∧
      (bill.map Charge.value).prod = 3 := by
  intro B
  apply (priced_iff [⟨"Echo",3⟩] .inert B [visit] (before name) (after name) 3).mpr
  constructor
  · have act := compatible_binder A m declared name
    obtain ⟨z,h,e⟩ := (execute_iff _ _ _ _ _ _ _ _).mp act
    obtain rfl := scope_injective e
    have same := B.source.equations.iseqv
    exact .cons ⟨_,_,same.refl _,h,same.refl _⟩ (.nil _)
  · change ScopedGrades.cost ⟨A.definition,[⟨"Echo",3⟩]⟩ .inert [2] = some 3
    simp [ScopedGrades.cost,ScopedGrades.charges,ScopedGrades.lookup,declared]
    rfl


section Parallel

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open WalkingParallelPair
open Mettapedia.GSLT.Control.ListedStageRoutes (StageArrow readRoute)

def arrows : Nat → Option (StageArrow WalkingParallelPair)
  | 0 => some ⟨zero,one,WalkingParallelPairHom.left⟩
  | 1 => some ⟨zero,one,WalkingParallelPairHom.right⟩
  | _ => none

def parallel (identify : Bool) : PresentedRoutes.Presentation WalkingParallelPair where
  arrows := arrows
  equations n := if identify && n == 0 then some ⟨zero,one,[0],[1]⟩ else none

def spell {i j : WalkingParallelPair} : (i ⟶ j) → List Nat
  | .left => [0]
  | .right => [1]
  | .id _ => []

private theorem from_end (n : Nat) (tail : List Nat) :
    readRoute arrows one (n :: tail) = none := by
  rcases n with _ | _ | n <;> simp [arrows,readRoute]

theorem reads {i j : WalkingParallelPair} {f : i ⟶ j} {w : List Nat}
    (read : readRoute arrows i w = some ⟨j,f⟩) :
    spell f = w := by
  rcases w with _ | ⟨n,tail⟩
  · have eq : (⟨i,𝟙 i⟩ : Σ j,i ⟶ j) = ⟨j,f⟩ := Option.some.inj read
    cases eq
    rfl
  · cases i with
    | one => rw [from_end] at read; contradiction
    | zero =>
      cases tail with
      | nil =>
        rcases n with _ | _ | n
        · have eq : (⟨one,WalkingParallelPairHom.left⟩ : Σ j,zero ⟶ j) = ⟨j,f⟩ :=
            Option.some.inj (by simpa [arrows,readRoute] using read)
          cases eq
          rfl
        · have eq : (⟨one,WalkingParallelPairHom.right⟩ : Σ j,zero ⟶ j) = ⟨j,f⟩ :=
            Option.some.inj (by simpa [arrows,readRoute] using read)
          cases eq
          rfl
        · simp [readRoute,arrows] at read
      | cons m rest =>
        rw [readRoute] at read
        rcases n with _ | _ | n <;> simp [arrows,from_end] at read

theorem free (identify : Bool) : (parallel identify).Free where
  generated := by
    intro i j f
    cases f with
    | id => exact .id _
    | left => exact .of _ ⟨0,rfl⟩
    | right => exact .of _ ⟨1,rfl⟩
  unique hx hy := (reads hx).symm.trans (reads hy)

def route : WalkingParallelPair → List Nat
  | .zero => [0]
  | .one => []

def replace : List PresentedRoutes.Edit := [(0,[],[])]

theorem joined : (parallel true).Supported := by
  intro _ _ _
  refine ⟨one,route,?_,?_⟩
  · intro i _
    cases i
    · exact ⟨WalkingParallelPairHom.left,by simp [parallel,PresentedRoutes.Presentation.read,
        readRoute,route,arrows]⟩
    · exact ⟨𝟙 one, rfl⟩
  · intro n _ edge h
    rcases n with _ | _ | n
    · cases h
      exact ⟨Encodable.encode ([] : List PresentedRoutes.Edit), by
        rw [PresentedRoutes.Presentation.tryRank,Encodable.encodek]; rfl⟩
    · cases h
      exact ⟨Encodable.encode replace, by
        rw [PresentedRoutes.Presentation.tryRank,Encodable.encodek]; rfl⟩
    · contradiction

private theorem fixed {i : WalkingParallelPair} {w u : List Nat}
    (proof : ∃ n, (parallel false).tryRank i w n = some u) : w = u := by
  obtain ⟨n,h⟩ := proof
  obtain ⟨edits,_,applied⟩ := Option.bind_eq_some_iff.mp h
  cases edits with
  | nil => exact Option.some.inj applied
  | cons e es =>
    obtain ⟨v,h,_⟩ := Option.bind_eq_some_iff.mp applied
    simp [PresentedRoutes.Presentation.change,PresentedRoutes.Presentation.pair,parallel] at h

theorem apart : ¬ (parallel false).Supported := by
  intro cones
  have inside : (parallel false).Inside {zero,one} [0,1] := by
    intro n hn
    simp at hn
    rcases hn with rfl | rfl <;> exact ⟨_,rfl,by simp,by simp⟩
  obtain ⟨_,w,_,squares⟩ := cones _ _ inside
  have a : 0 :: w one = w zero := fixed (squares 0 (by simp) _ rfl)
  have b : 1 :: w one = w zero := fixed (squares 1 (by simp) _ rfl)
  exact Nat.zero_ne_one (List.cons.inj (a.trans b.symm)).1

/-- Two distinct parallel arrows have identical syntax actions in a
constant diagram. Filteredness still depends on the path equation. -/
theorem parallel_iff (identify : Bool) :
    IsFiltered (Quotient (parallel identify).relation) ↔ identify = true := by
  rw [(parallel identify).filtered_iff (free identify)]
  cases identify
  · exact iff_of_false apart (by decide)
  · exact iff_of_true joined rfl

end Parallel



section Regions

open Mettapedia.GSLT.Ultrainfinite (StepCover)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)

/-- The target changes only point two, outside the selected closed
pair of points. The longer path changes the first proper move. -/
def immediately : Nat → List Nat
  | 0 => [1]
  | _ => []

def outside : Nat → List Nat
  | 0 => [1]
  | 2 => [0]
  | _ => []

def delayed : Nat → List Nat
  | 0 => [2]
  | 2 => [1]
  | _ => []

def asSystem (out : Nat → List Nat) := equalityGSLT Nat (fun x y => y ∈ out x)

abbrev S := asSystem immediately
abbrev T := asSystem outside

theorem local_cover :
    Region.Closed S ([0,1] : List Nat) ∧
      Nonempty (StepCover (Region.graph S ([0,1] : List Nat)) T (fun x => x.val)) ∧
      ¬ Nonempty (StepCover S T id) := by
  let _ : DecidableEq S.Term := inferInstanceAs (DecidableEq Nat)
  let _ : DecidableEq T.Term := inferInstanceAs (DecidableEq Nat)
  have ok := (Region.check_iff (S := S) (T := T) ([0,1] : List Nat) id immediately outside
    (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl)).mp (by decide +kernel)
  refine ⟨ok.1,ok.2,?_⟩
  rintro ⟨full⟩
  obtain ⟨y,h,_⟩ := full.liftStep (sourceTerm := (2 : Nat)) (targetTerm := (0 : Nat))
    (show (0 : Nat) ∈ outside 2 from List.mem_singleton_self _)
  exact List.not_mem_nil (a := (y : Nat)) h

theorem two_only :
    (asSystem delayed).MultiStep (0 : Nat) (1 : Nat) ∧
      ¬ (asSystem delayed).Step (0 : Nat) (1 : Nat) := by
  refine ⟨.step (u := (2 : Nat)) (List.mem_singleton_self _)
    (.step (List.mem_singleton_self _) (.refl _)),?_⟩
  exact show (1 : Nat) ∉ delayed 0 by decide

#guard Region.accepts [0,1] id immediately outside
#guard !Region.accepts [0] id immediately outside
#guard !Region.accepts [0,1] id immediately delayed
#guard !Region.accepts [0,1,2] id immediately outside
#guard !Region.accepts [0,1,1] id immediately outside
#guard !Region.accepts [] id immediately outside

end Regions


/-- The same module used in direct execution. Its Echo rule is available
at the root. The declaration itself gives no permission to reduce a Bind
body, which the compatible observer can open. -/
def input := include_str "../../../../../../metta/gslt/examples/ScopedInteractions.module"

def stageTests : Option Bool := do
  let [A] ← Stage.packed .empty ModuleGrammar.Notation.source ⟨[],input⟩ .nominal
      (AuthoredCompilation.selections [.source []]) .presentation
      (fun _ => true) FrameSet.declared 1024 | none
  let x := Pattern.fvar "parameter"
  let charged := (charge [⟨"Echo",3⟩] .inert A.result visit).map Charge.value
  return A.definition.rewrites[2]? == some echo &&
    (checkStep A.provider A.definition (returning x) (witness 2 x) == some x) &&
    (checkStep A.provider A.definition (returning x) (witness 3 x)).isNone &&
    (A.places.port () "Bind" [.lambda (some "x") (returning (.bvar 0))] 0).isNone &&
    charged == some 3 && (charge [] (.inert (V := Nat)) A.result visit).isNone

#guard stageTests == some true
#guard (parallel true).applyEdits .zero replace [1] == some [0]
#guard (parallel false).applyEdits .zero replace [1] == none
#guard (parallel true).applyEdits .one replace [1] == none

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Examples
