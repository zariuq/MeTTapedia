module

public import Mettapedia.GSLT.Compilation.Correctness.AuthoredCoverage
public import Mettapedia.GSLT.Core.OperationalColimitExecutionExamples

/-! # Local and eventual coverage can disagree in either direction

At stage k every positive counter can reset. Only a counter at most k
can increment. Moving to the next stage always adds an observable
successor. Shifting the whole presentation by one stage preserves every
successor class, while staying at zero misses later increments.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.Correctness.EventualCoverage.Controls
open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram (Represents)
open IndexedOperational IndexedOperational.OperationalColimits
open Counter (system step)

inductive Move (k x : ℕ) : ℕ → Type where
  | reset (positive : 0 < x) : Move k x 0
  | increment (positive : 0 < x) (within : x ≤ k) : Move k x (x+1)

theorem move_iff (k x y : ℕ) : Nonempty (Move k x y) ↔ step k x y := by
  constructor
  · rintro ⟨e⟩
    cases e with
    | reset h => exact ⟨h,.inl rfl⟩
    | increment h room => exact ⟨h,.inr ⟨room,rfl⟩⟩
  · rintro ⟨h,rfl | ⟨room,rfl⟩⟩
    · exact ⟨.reset h⟩
    · exact ⟨.increment h room⟩

def moves : Witnesses system where
  steps k := ⟨Move k,move_iff k⟩
  Conversion _ x y := PLift (x = y)
  converts _ _ _ := ⟨fun ⟨h⟩ => h.down,fun e => ⟨⟨e⟩⟩⟩

abbrev line : IndDiagram ℕ where
  I := ℕ
  F := 𝟭 ℕ

theorem mono : Monotone Nat.succ := fun _ _ h => Nat.succ_le_succ h
abbrev shift := mono.functor
local instance : shift.Final := mono.final_functor_iff.mpr (fun k => ⟨k,Nat.le_succ k⟩)
abbrev tail := line.reindex shift

noncomputable def forward : line.value ⟶ tail.value := (line.reindexIso shift).inv

abbrev leg (i : ℕ) : line.F.obj i ⟶ tail.F.obj i := homOfLE (Nat.le_succ i)

theorem represents (i : ℕ) : Represents forward i i (leg i) := by
  have back : tail.ι i ≫ (line.reindexIso shift).hom = line.ι (i+1) := by
    simpa [Represents] using (line.reindex_rep shift i).symm
  unfold Represents forward
  apply (cancel_mono (line.reindexIso shift).hom).mp
  rw [Category.assoc,Category.assoc,back,Iso.inv_hom_id,Category.comp_id]
  exact line.ι_naturality (homOfLE (Nat.le_succ i))

private theorem too_early (k : ℕ) {z : ℕ} (move : step k (k+1) z) (same : z = k+2) : False := by
  unfold step at move
  omega

/-- Every indicated representative fails the local test, even though
the induced map admits a commuting lift for every later move. -/
theorem later_lifts :
    moves.Lifts .outgoing forward ∧ ∀ i, ¬ (system.map (leg i)).CoversClasses := by
  constructor
  · exact moves.lifts_iso .outgoing (line.reindexIso shift).symm
  · intro i lift
    have later : step (i+1) (i+1) (i+2) := ⟨Nat.succ_pos i,.inr ⟨le_rfl,rfl⟩⟩
    obtain ⟨z,prior,same⟩ := lift (i+1) (i+2) later
    exact too_early i prior same

abbrev frozen : IndDiagram ℕ where
  I := ℕ
  F := (Functor.const ℕ).obj 0

def first : IndDiagram.Family frozen line where
  stage _ := 0
  leg _ := 𝟙 0
  commutes _ := ⟨0,𝟙 _,𝟙 _,Subsingleton.elim _ _⟩

/-- Each chosen leg covers the immediate target. None can recover
the increment that appears at the next stage of the receiver. -/
theorem later_missing :
    (∀ i, (system.map (first.leg i)).CoversClasses) ∧ ¬ moves.Lifts .outgoing first.hom := by
  constructor
  · exact fun _ _ y h => ⟨y,h,rfl⟩
  · intro lift
    obtain ⟨l,w,z,⟨move⟩,_,_,_,_,_,⟨eq⟩⟩ :=
      lift (first.rep 0) (1 : ℕ) (homOfLE (Nat.zero_le 1)) (2 : ℕ)
        ⟨Move.increment (Nat.succ_pos 0) le_rfl⟩
    exact too_early 0 ((move_iff _ _ _).mp ⟨move⟩) eq.down

private def read (a : Term (tail.F ⋙ system)) : ℕ :=
  Quot.lift (fun t : StageTerm (tail.F ⋙ system) => t.2)
    (by rintro _ _ ⟨_,_⟩; rfl) a

private theorem read_eq {a b} (same : Equivalent (tail.F ⋙ system) a b) : read a = read b := by
  obtain ⟨_,_,_,rfl,rfl,eq⟩ := (equivalent_iff_has_stage_equation _).mp same
  exact eq

def ascending (n : ℕ) := inject (tail.F ⋙ system) n (n+1)

/-- The lift must actually visit unboundedly many stages. At a fixed
stage the counter could reset but it could not keep incrementing. -/
theorem unbounded :
    ∃ run : moves.Paired forward,
      run.left.state 0 = ⟨0,(1 : ℕ)⟩ ∧
      (∀ n, project (tail.F ⋙ system) (run.right.state n) = ascending n) ∧
      ∀ n, (run.left.state n).2 = n+1 ∧ n ≤ (run.left.state n).1 := by
  have start : Equivalent (tail.F ⋙ system)
      ((transport system forward).mapTerm (inject (line.F ⋙ system) 0 (1 : ℕ))) (ascending 0) := by
    rw [transport_inject system (represents 0) (1 : ℕ)]
    exact .refl _
  have next (n : ℕ) : Reduction (tail.F ⋙ system) (ascending n) (ascending (n+1)) := by
    refine advance_step (tail.F ⋙ system) (x := ⟨n,n+1⟩) (y := ⟨n+1,n+2⟩)
      ⟨homOfLE (Nat.le_succ n),?_⟩
    exact (move_iff (n+2) (n+1) (n+2)).mp ⟨.increment (Nat.succ_pos n) (Nat.le_succ _)⟩
  obtain ⟨run,initial,observed⟩ :=
    (moves.paired_iff later_lifts.1 ⟨0,(1 : ℕ)⟩ ascending).mp ⟨start,next⟩
  have position (n : ℕ) : (run.left.state n).2 = n+1 := by
    have h := run.aligned n
    rw [observed n] at h
    unfold project at h
    rw [transport_inject system (represents _)] at h
    exact read_eq h
  refine ⟨run,initial,observed,fun n => ⟨position n,?_⟩⟩
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    have actual : step (run.left.state (n+1)).1 (run.left.state n).2 (run.left.state (n+1)).2 :=
      (moves.steps _).erase (run.left.fire n)
    rw [position n,position (n+1)] at actual
    exact (actual.2.resolve_left (Nat.succ_ne_zero _)).1

namespace Alias

/-- Two equivalent results and two inequivalent predecessors. The
second coordinate distinguishes the predecessors alone. -/
def key (s : Bool × Bool) := (s.1,!s.1 && s.2)

def before : OperationalTheory := ⟨SemanticCoveredTranslation.QuotientCanary.source⟩

def after : OperationalTheory where
  theory :=
    { Term := Bool × Bool
      equations := Setoid.ker key
      rewrites := fun x y => x.1 = false ∧ y.1 = true
      rewrites_resp_left := by
        intro x y z eq step
        exact ⟨z,⟨(congrArg Prod.fst (show key x = key y from eq)).symm.trans step.1,step.2⟩,rfl⟩
      rewrites_resp_right := by
        intro x y z step eq
        exact ⟨step.1,(congrArg Prod.fst (show key y = key z from eq)).symm.trans step.2⟩ }

def embed : before ⟶ after where
  mapTerm x := (x,false)
  mapEquiv := by rintro x y (rfl : x = y); rfl
  mapStep := fun h => h

abbrev point (A : OperationalTheory) : IndDiagram OperationalTheory where
  I := ℕ
  F := (Functor.const ℕ).obj A

def family : IndDiagram.Family (point before) (point after) where
  stage := id
  leg _ := embed
  commutes := by
    intro i j f
    exact ⟨j,𝟙 _,f,OperationalTranslation.ext rfl⟩

def facts : Witnesses (𝟭 OperationalTheory) where
  steps A := ⟨fun x y => PLift (A.theory.Step x y),fun _ _ =>
    ⟨fun ⟨h⟩ => h.down,fun e => ⟨⟨e⟩⟩⟩⟩
  Conversion A x y := PLift (A.theory.Equiv x y)
  converts _ _ _ := ⟨fun ⟨h⟩ => h.down,fun e => ⟨⟨e⟩⟩⟩

/-- The extra spelling of a result can be matched by conversion. The
extra predecessor of that same result cannot. -/
theorem one_direction :
    facts.Lifts .outgoing family.hom ∧ ¬ facts.Lifts .incoming family.hom := by
  constructor
  · apply (facts.family_iff .outgoing family).mpr
    intro i x k route y event
    have fired : x = false ∧ y.1 = true := event.some.down
    refine ⟨k,route,true,⟨⟨fired.1,rfl⟩⟩,k,𝟙 _,embed,family.rep k,
      OperationalTranslation.ext rfl,⟨⟨?_⟩⟩⟩
    change key (true,false) = key y
    simp [key,fired.2]
  · intro lift
    obtain ⟨l,w,z,_,m,v,b,_,square,⟨eq⟩⟩ :=
      lift (family.rep 0) true (𝟙 _) (false,true) ⟨⟨rfl,rfl⟩⟩
    change 𝟙 before ≫ b = embed ≫ 𝟙 after at square
    have fixed : b = embed := by simpa using square
    subst b
    have impossible : key (z,false) = key (false,true) := eq.down
    simpa [key] using congrArg Prod.snd impossible

/-- The extra spelling is an actual successor outside the literal
image of the induced map, even after arbitrary further transport. -/
theorem extra_representative :
    let m := transport (𝟭 OperationalTheory) family.hom
    ∃ x y, (theory ((point after).F ⋙ 𝟭 OperationalTheory)).Step (m.mapTerm x) y ∧
      ∀ z, m.mapTerm z ≠ y := by
  intro m
  let S := (point before).F ⋙ 𝟭 OperationalTheory
  let T := (point after).F ⋙ 𝟭 OperationalTheory
  have atPoint (i : ℕ) (x : Bool) :
      m.mapTerm (inject S i x) = inject T i (x,false) :=
    transport_inject (𝟭 OperationalTheory) (family.rep i) x
  refine ⟨inject S 0 false,inject T 0 (true,true),?_,?_⟩
  · rw [atPoint]
    exact (inclusion T 0).mapStep ⟨rfl,rfl⟩
  · intro z eq
    obtain ⟨i,t,rfl⟩ := term_from_stage S z
    obtain ⟨_,_,_,same⟩ := (inject_eq_iff_eventually_equal T _ _).mp ((atPoint i t).symm.trans eq)
    exact Bool.false_ne_true (congrArg Prod.snd same)

end Alias

#print axioms Alias.one_direction
#print axioms Alias.extra_representative
#print axioms later_lifts
#print axioms later_missing
#print axioms unbounded

end Mettapedia.GSLT.Compilation.Correctness.EventualCoverage.Controls
