module

public import Mettapedia.SetTheory.Profiles.FiniteIncidencePresentation
public import Mettapedia.SetTheory.Hyperuniverse.Partition
public import Mettapedia.SetTheory.Hyperuniverse.FrontierRepresentation

/-!
# Which questions may forget their source?

For the finite material presentations, the criterion at a fixed depth
is invariance under the projection to that depth. The factor through
canonical reports is unique: even the reports with no finite bound on
the possible completions have some finite representative.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.SetTheory.Hyperuniverse.Frontier

open Mettapedia.SetTheory.Profiles.ProfileGraphReadout.Presentations
open Mettapedia.TypeTheory.MaterialSets.Hypersets

/-- Even a well-founded graph of bounded height is enough to
realize one view. It need not agree at the following stage. -/
theorem truncated (n : ℕ) (s : Stage n) :
    IdentifiedAt (n+1)
      (HSet.decorate (stageGraph n s).edge (stageGraph n s).point) := by
  induction n with
  | zero =>
    rw [identifiedAt_succ]
    intro y hy
    obtain ⟨b,hb,_⟩ := HSet.mem_decorate.mp hy
    exact False.elim (AccessiblePointedGraph.not_edge_empty b hb)
  | succ n ih =>
    rw [identifiedAt_succ]
    intro y hy
    obtain ⟨b,hb,rfl⟩ := HSet.mem_decorate.mp hy
    obtain ⟨a,rfl⟩ := (stageGraph_edge_iff n s b).mp hb
    rw [← HSet.bisimilar_iff_decorate_eq.mp (stageGraph_bisimilar_child n s a)]
    exact ih _

theorem finite_bounded_source (n : ℕ) (s : Stage n) :
    ∃ p : Checked, shadowAt (material p) n = s ∧ IdentifiedAt (n+1) (material p) := by
  let g := stageGraph n s
  obtain ⟨p,h⟩ := Numbering.realizable g.edge g.point
  refine ⟨p,?_,h.symm ▸ truncated n s⟩
  rw [h]
  change proj n (shadow (HSet.decorate g.edge g.point)) = s
  rw [shadow_decorate]
  exact stageGraph_approx n s

theorem finite_source (n : ℕ) (s : Stage n) :
    ∃ p : Checked, shadowAt (material p) n = s := by
  obtain ⟨p,h,_⟩ := finite_bounded_source n s
  exact ⟨p,h⟩

noncomputable def report (n : ℕ) (p : Checked) : Report n :=
  (representation n).symm (shadowAt (material p) n)

theorem report_eq (n : ℕ) (p q : Checked) :
    report n p = report n q ↔ shadowAt (material p) n = shadowAt (material q) n :=
  (representation n).symm.injective.eq_iff

theorem report_onto (n : ℕ) : Function.Surjective (report n) := by
  intro d
  obtain ⟨p,h⟩ := finite_source n (representation n d)
  exact ⟨p,by rw [report,h,Equiv.symm_apply_apply]⟩

universe u

variable {Y : Type u}

/-- The question is posed on pictures, without assuming that it
forgets sharing, repetition, or renaming. -/
def Resolves (n : ℕ) (f : Checked → Y) : Prop :=
  ∀ p q, shadowAt (material p) n = shadowAt (material q) n → f p = f q

theorem factors (n : ℕ) (f : Checked → Y) :
    Resolves n f ↔ ∃! g : Report n → Y, ∀ p, g (report n p) = f p := by
  constructor
  · intro h
    obtain ⟨choose,right⟩ := (report_onto n).hasRightInverse
    refine ⟨f ∘ choose,fun p => h _ _ ((report_eq n _ _).mp (right _)),?_⟩
    intro g eq
    funext d
    exact (congrArg g (right d)).symm.trans (eq (choose d))
  · rintro ⟨g,eq,_⟩ p q same
    rw [← eq,← eq,(report_eq n _ _).mpr same]

/-- Continuous observations need not be given with the same bound.
Agreement on finite pictures alone forces them to agree everywhere. -/
theorem determine [TopologicalSpace Y] [DiscreteTopology Y] {g h : N → Y}
    (cg : Continuous g) (ch : Continuous h)
    (same : ∀ p : Checked, g (shadow (material p)) = h (shadow (material p))) :
    g = h := by
  obtain ⟨i,u,rfl⟩ := (continuous_iff_finite_observation g).mp cg
  obtain ⟨j,v,rfl⟩ := (continuous_iff_finite_observation h).mp ch
  funext x
  obtain ⟨p,hp⟩ := finite_source (max i j) (proj _ x)
  change proj (max i j) (shadow (material p)) = _ at hp
  have lower (k : ℕ) (hk : k ≤ max i j) :
      proj k x = proj k (shadow (material p)) := by
    rw [← proj_below _ _ _ hk,← hp,proj_below]
  simp only [Function.comp_apply,lower i (le_max_left ..),lower j (le_max_right ..)]
  exact same p

/-- A discrete-valued question on finite presentations extends
continuously to all coherent wholes exactly when one fixed depth
suffices for all of its finite inputs. -/
theorem continuous_extension [TopologicalSpace Y] [DiscreteTopology Y]
    (f : Checked → Y) :
    (∃ n, Resolves n f) ↔
      ∃! g : N → Y, Continuous g ∧ ∀ p, g (shadow (material p)) = f p := by
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨u,hu,_⟩ := (factors n f).mp h
    let g := u ∘ (representation n).symm ∘ proj n
    have cg : Continuous g :=
      (continuous_iff_finite_observation _).mpr ⟨n,u ∘ (representation n).symm,rfl⟩
    refine ⟨g,⟨cg,hu⟩,fun v eq => determine eq.1 cg fun p => ?_⟩
    exact (eq.2 p).trans (hu p).symm
  · rintro ⟨g,⟨cg,eq⟩,_⟩
    obtain ⟨n,u,rfl⟩ := (continuous_iff_finite_observation g).mp cg
    refine ⟨n,fun p q same => ?_⟩
    exact (eq p).symm.trans ((congrArg u same).trans (eq q))

theorem eventual_bound_precludes_loop {n : ℕ} {x : HSet.{0}}
    (h : IdentifiedAt n x) : x ∉ x := by
  induction n with
  | zero => exact (not_identifiedAt_zero x h).elim
  | succ n ih => exact fun hx => ih ((identifiedAt_succ n x).mp h x hx) hx

/-- Complete coherent information, with no effectiveness claim, does
suffice for self-membership of a finite presentation. -/
theorem whole_self_test :
    ∃ g : N → Bool, ∀ p : Checked, g (shadow (material p)) = membership p p := by
  classical
  refine ⟨fun y => decide (member y y),fun p => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,Partition.finite_test]

/-- A decision procedure on *finite input graphs* need not define a
continuous test, even when it ignores multiplicity and graph names. -/
theorem no_self_test :
    ¬ ∃ g : N → Bool, Continuous g ∧
        ∀ p : Checked, g (shadow (material p)) = membership p p := by
  rintro ⟨g,cg,eq⟩
  obtain ⟨n,u,rfl⟩ := (continuous_iff_finite_observation g).mp cg
  obtain ⟨p,h,finite⟩ := finite_bounded_source n (shadowAt (material Controls.loop) n)
  have yes : membership p p = true := by
    exact (eq p).symm.trans ((congrArg u h).trans
      ((eq Controls.loop).trans Controls.loop_self_member))
  exact eventual_bound_precludes_loop finite ((membership_eq_true p p).mp yes)

/-- Counting source occurrences fails earlier: not even the *whole*
observation of membership determines how often an edge occurred. -/
theorem no_port_count :
    ¬ ∃ f : N → ℕ, ∀ p : Checked,
        f (shadow (material p)) = (row p (root p)).length := by
  rintro ⟨f,eq⟩
  have same := (equality_eq_true _ _).mp Controls.repeated_members_same_material
  have counts := (eq Controls.duplicate).symm.trans
    ((congrArg (f ∘ shadow) same).trans (eq Controls.chain))
  exact (by decide : (2 : ℕ) ≠ 1) counts

end Mettapedia.SetTheory.Hyperuniverse.Frontier
