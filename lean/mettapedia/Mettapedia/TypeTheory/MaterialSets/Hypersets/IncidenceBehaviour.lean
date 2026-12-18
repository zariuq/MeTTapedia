module

public import Mettapedia.TypeTheory.MaterialSets.Hypersets.Finality
public import Mettapedia.GraphTheory.Representation.PortIncidence
public import Mettapedia.Logic.Metaphysics.ObservableContinuations

/-!
# Three readings of one cyclic source

Reading ordered incidence preserves the entire graph, reading behaviour
keeps the emitted labels, reading unlabelled membership need keep neither.
A circular reference is admissible data, not an inductive proof.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.MaterialSets.Hypersets.IncidenceBehaviour

open Mettapedia.GraphTheory.Representation.Metagraph
open Mettapedia.GraphTheory.Representation.PortIncidence
open Mettapedia.Coalgebra.StreamFinality
open Mettapedia.Logic.Metaphysics.Ultrainfinite

variable {N R E : Type}

/-- Forgetting all marks and multiplicity collapses every serial
metagraph, not only a particular self loop. -/
theorem serial (G : Rep N R E) (total : ∀ i, ∃ j, Linked G i j) (i : N) :
    HSet.decorate (Linked G) i = HSet.quineAtom := by
  have morph : IsBoundedMorphism (Linked G) HSet.selfLoop.{0} (fun _ => PUnit.unit) := by
    refine ⟨fun _ _ _ => trivial, ?_⟩
    intro x y _
    obtain ⟨z,e⟩ := total x
    exact ⟨z,e,Subsingleton.elim _ _⟩
  exact (morph.decorate_apply i).symm.trans (HSet.decorate_selfLoop _)

def diagram (C : Coalgebra.{0,0} Bool) : Rep C.Carrier Bool ℕ where
  ports x := [⟨C.next x, C.observe x, 0⟩]

theorem diagram_observation (C : Coalgebra.{0,0} Bool) (x : C.Carrier) (y : C.Carrier) (b : Bool) :
    incidence (diagram C) x 0 ⟨y,b,0⟩ ↔ C.next x = y ∧ C.observe x = b := by
  rw [read_iff]
  simp [diagram]

theorem blank (C : Coalgebra.{0,0} Bool) (x : C.Carrier) :
    HSet.decorate (Linked (diagram C)) x = HSet.quineAtom :=
  serial _ (fun i => ⟨C.next i,⟨C.next i, C.observe i, 0⟩,List.mem_cons_self,rfl⟩) x

/-- A trace is read from the incidence model, independently of unfold. -/
def Trace (G : Rep N Bool ℕ) (x : N) (s : Stream Bool) :=
  ∃ path : ℕ → N, path 0 = x ∧
    ∀ n, incidence G (path n) 0 ⟨path (n+1),s n,0⟩

theorem trace_iff (C : Coalgebra.{0,0} Bool) (x : C.Carrier) (s : Stream Bool) :
    Trace (diagram C) x s ↔ s = unfold C x := by
  constructor
  · rintro ⟨path,start,obs⟩
    have read (k : ℕ) := (diagram_observation ..).mp (obs k)
    have h (n k : ℕ) : s (k+n) = unfold C (path k) n := by
      induction n generalizing k with
      | zero => exact (read k).2.symm
      | succ n ih =>
        rw [unfold_succ,(read k).1, ← ih (k+1)]
        congr 1
        omega
    funext n
    simpa [start] using h n 0
  · rintro rfl
    let path := fun k => C.next^[k] x
    refine ⟨path,rfl,fun k => (diagram_observation ..).mpr ⟨?_,?_⟩⟩
    · exact (Function.iterate_succ_apply' C.next k x).symm
    · change C.observe (C.next^[k] x) = unfold C x k
      induction k generalizing x with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply, unfold_succ, ih]

theorem traces_of_shadows (C : Coalgebra.{0,0} Bool) (x : C.Carrier) (report : ShadowLimit) :
    Trace (diagram C) x (ofShadowLimit report) ↔ report = toShadowLimit (unfold C x) := by
  rw [trace_iff]
  exact ⟨fun h => (toShadowLimit_ofShadowLimit report).symm.trans (congrArg toShadowLimit h),
    fun h => h.symm ▸ ofShadowLimit_toShadowLimit _⟩

/-- A grounded explanation follows dependencies to a supplied base. -/
inductive Grounded (G : Rep N R E) (base : Set N) : N → Prop
  | source {x} (e : x ∈ base) : Grounded G base x
  | cite {x y} (link : Linked G x y) (reason : Grounded G base y) : Grounded G base x

theorem needs_source {G : Rep N R E} {base : Set N} {x : N} (proof : Grounded G base x) :
    ∃ y ∈ base, Relation.ReflTransGen (Linked G) x y := by
  induction proof with
  | source h => exact ⟨_,h,.refl⟩
  | cite e _ ih =>
    obtain ⟨y,h,path⟩ := ih
    exact ⟨y,h,path.head e⟩

namespace Controls

def oscillator (observe : Bool → Bool) : Coalgebra Bool :=
  ⟨Bool,observe,not⟩

theorem distinct_behaviour :
    let C := oscillator id
    HSet.decorate (Linked (diagram C)) false = HSet.decorate (Linked (diagram C)) true ∧
    toShadowLimit (unfold C false) ≠ toShadowLimit (unfold C true) := by
  intro C
  refine ⟨(blank C _).trans (blank C _).symm,fun h => ?_⟩
  exact Bool.false_ne_true (congrFun (congrArg ofShadowLimit h) 0)

theorem one_behaviour_two_origins :
    let C := oscillator (fun _ => true)
    unfold C false = unfold C true ∧
    incidence (diagram C) false 0 ⟨true,true,0⟩ ∧
    ¬ incidence (diagram C) true 0 ⟨true,true,0⟩ := by
  intro C
  refine ⟨?_,(diagram_observation ..).mpr ⟨rfl,rfl⟩,
    fun h => Bool.false_ne_true ((diagram_observation ..).mp h).1⟩
  have eq (n) (x y : C.Carrier) : unfold C x n = unfold C y n := by
    induction n generalizing x y with
    | zero => rfl
    | succ n ih => rw [unfold_succ,unfold_succ,ih _ (C.next y)]
  exact funext fun n => eq n _ _

theorem citation_cycle :
    let g := diagram (oscillator id)
    Grounded g {true} false ∧ ¬ Grounded g ∅ false := by
  intro g
  exact ⟨.cite (y := true) ⟨⟨true,false,0⟩, List.mem_cons_self,rfl⟩ (.source rfl),
    fun h => by obtain ⟨_,bad,_⟩ := needs_source h; exact bad⟩

end Controls
end Mettapedia.TypeTheory.MaterialSets.Hypersets.IncidenceBehaviour
