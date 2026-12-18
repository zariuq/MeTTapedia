module

public import Mettapedia.GSLT.Compilation.Correctness.FormationIndRepresentatives

/-!
# A common bound for the receiving replay checks
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FormationLaws.Transport.Limit

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram

open DirectedEventually (Eventually)
open Patterns.Closed (Checked)

variable {P Q : Stage}

theorem eventual_replay (a : P ⟶ Q) (x : Certified P) :
    (x.move a).isSome ↔ Eventually
      (fun n => Q.replay (a.forward n x.proof) (a.goal x.goal) = true) := by
  constructor
  · intro ok
    obtain ⟨m,verified⟩ := x.replay
    have stays : a.enabled x.proof := by
      unfold Certified.move at ok
      split at ok
      · assumption
      · contradiction
    have active := ((Arrow.identity P).enabled_comp a m _).mp
      (by rw [Arrow.unit_left]; exact stays)
    have fired := a.replay_image verified active.2
    simpa only [Arrow.forward_comp,Arrow.unit_left] using fired
  · rintro ⟨n,later⟩
    exact (x.move_iff a).mpr ⟨n,later n le_rfl⟩

theorem stable_replay (a : P ⟶ Q) (x : Certified P) :
    Eventually fun n => (x.move a).isSome ↔
      Q.replay (a.forward n x.proof) (a.goal x.goal) := by
  by_cases ok : (x.move a).isSome
  · exact ((eventual_replay a x).mp ok).mono fun _ yes => ⟨fun _ => yes,fun _ => ok⟩
  · exact ⟨0,fun n _ => ⟨fun h => (ok h).elim,fun hit =>
      (ok ((x.move_iff a).mpr ⟨n,hit⟩)).elim⟩⟩

noncomputable section

variable {X Y : IndDiagram Stage}

/-- One can keep the original scheduler on the submitted proof.
Only the receiving bound may have to grow along a continuation. -/
theorem supplied {f : X.value ⟶ Y.value} {i : X.I} {j : Y.I}
    {a : X.F.obj i ⟶ Y.F.obj j} (rep : Represents f i j a)
    (Γ : List TypeExpr) (q : (X.F.obj i).goal) (c : (X.F.obj i).receipt)
    (size : q.vars = Γ.length) (typed : Checked (X.F.obj i).program .empty Γ c)
    (seen : (X.F.obj i).replay c q) :
    action.map f (present X i (some (Certified.ofReceipt Γ q c size typed seen))) ≠ loss Y.value ↔
      ∀ k (b : j ⟶ k), ∃ n, (a ≫ Y.F.map b).check q c n := by
  rw [Ne,later_iff rep]
  simp only [not_exists]
  exact forall_congr' fun k => forall_congr' fun b =>
    Option.isSome_iff_ne_none.symm.trans (Certified.ofReceipt_iff (a ≫ Y.F.map b) Γ q c size typed seen)

/-- A finite family needs no prior choice of representatives. At a
common stage, and after every continuation, one test bound works
simultaneously for all the surviving proofs. The same stage detects
their equalities, including the common failure point. -/
theorem shared_bound {E : Type*} [Finite E] (f : X.value ⟶ Y.value)
    (s : E → X.I) (x : ∀ i, Certified (X.F.obj (s i)))
    (edges : List (Σ i j : E, s i ⟶ s j)) :
    ∃ (k : Y.I) (a : ∀ i, X.F.obj (s i) ⟶ Y.F.obj k),
      (∀ i, Represents f (s i) k (a i)) ∧
      (∀ e ∈ edges, X.F.map e.2.2 ≫ a e.2.1 = a e.1) ∧
      ∀ l (u : k ⟶ l),
        let route := fun i => a i ≫ Y.F.map u
        (∀ i h, action.map f (present X (s i) (some (x i))) =
          action.map f (present X (s h) (some (x h))) ↔
          (x i).move (route i) = (x h).move (route h)) ∧
        ∃ n, ∀ m ≥ n, ∀ i, action.map f (present X (s i) (some (x i))) ≠ loss Y.value ↔
          (Y.F.obj l).replay ((route i).forward m (x i).proof) ((route i).goal (x i).goal) := by
  classical
  let _ := Fintype.ofFinite E
  choose t arrows represented using fun i => exists_rep f (s i)
  obtain ⟨k,p,_,commute,total⟩ := simultaneous f s x t edges [] id arrows represented
  refine ⟨k,fun i => arrows i ≫ Y.F.map (p i),fun i => (represented i).post _,commute,?_⟩
  intro l u
  obtain ⟨_,live,equal⟩ := total l u
  dsimp only [id] at live equal ⊢
  simp only [Functor.map_comp,Category.assoc] at live equal ⊢
  refine ⟨equal,?_⟩
  let route := fun i => arrows i ≫ Y.F.map (p i) ≫ Y.F.map u
  have stable := Eventually.forall_mem (xs := (Finset.univ : Finset E).toList)
    (p := fun i n => ((x i).move (route i)).isSome ↔
      (Y.F.obj l).replay ((route i).forward n (x i).proof) ((route i).goal (x i).goal))
    (fun i _ => stable_replay (route i) (x i))
  obtain ⟨n,known⟩ := stable
  exact ⟨n,fun m le i => (live i).trans (((x i).move_iff (route i)).symm.trans
    (known m le i (by simp)))⟩

#print axioms eventual_replay
#print axioms supplied
#print axioms shared_bound

end

end Mettapedia.GSLT.Compilation.Correctness.FormationLaws.Transport.Limit
