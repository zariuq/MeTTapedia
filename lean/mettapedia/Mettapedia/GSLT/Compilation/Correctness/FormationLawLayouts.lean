module

public import Mettapedia.GSLT.Compilation.Correctness.FormationLawPrograms
public import Mettapedia.GSLT.Compilation.Correctness.DirectedEventually
public import Mettapedia.Data.List.ExceptMapM

/-!
# All readings of a formation law in one program

Each visit fixes both endpoint operations and all the guard ports.
A proof can use two different visits to the same equation. No global
selection of one view per equation is required.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FormationLaws

open DirectedEventually (Eventually)
open ResolvedEquations (atLevel)

namespace Source

variable (s : Source)

theorem route_iff (v : s.family.LawVisit) (row : s.Route) :
    s.route v = .ok row ↔ row.visit = v := by
  constructor
  · intro read
    unfold route at read
    split at read
    · contradiction
    · cases read; rfl
  · rintro rfl
    obtain ⟨visit,r,valid⟩ := row
    dsimp only [route]
    split <;> rename_i result
    · rw [valid] at result; contradiction
    · cases Except.ok.inj (valid.symm.trans result)
      rfl

theorem visits_iff (level : Nat) (v : s.family.LawVisit) :
    v ∈ s.visits level ↔ v ∈
      atLevel s.family.source.literals s.family.reading v.offer.position level := by
  rw [visits,List.mem_flatMap]
  constructor
  · rintro ⟨i,_,hit⟩
    rwa [ResolvedEquations.at_origin _ _ hit]
  · exact fun hit => ⟨_,List.mem_finRange _,hit⟩

theorem ordered {level : Nat} {rows : List s.Route}
    (read : s.readings level = .ok rows) :
    rows.map Route.visit = s.visits level := by
  have align := Mettapedia.Data.List.mapM_success_forall₂ _ _ _ read
  clear read
  generalize s.visits level = vs at *
  induction align with
  | nil => rfl
  | cons first _ ih =>
    rw [List.map_cons,ih,(s.route_iff ..).mp first]

theorem at_level {level : Nat} {rows : List s.Route}
    (read : s.readings level = .ok rows) (r : s.Route) :
    r ∈ rows ↔ r.visit ∈
      atLevel s.family.source.literals s.family.reading r.visit.offer.position level := by
  rw [← s.visits_iff level,← s.ordered read,List.mem_map]
  refine ⟨fun h => ⟨_,h,rfl⟩,?_⟩
  rintro ⟨t,member,same⟩
  have eq := Except.ok.inj (((s.route_iff t.visit t).mpr rfl).symm.trans
    ((s.route_iff t.visit r).mpr same.symm))
  exact eq ▸ member

/-- All visits needed by a finite proof are available together, even
when several of them belong to one source position. -/
theorem finite (rows : List s.Route) :
    Eventually fun level => ∀ r ∈ rows, ∃ v ∈ s.visits level, s.route v = .ok r := by
  apply Eventually.forall_mem
  intro r _
  refine (show Eventually (fun n => r.visit ∈ atLevel s.family.source.literals
    s.family.reading r.visit.offer.position n) from ResolvedEquations.eventually _ _ _).mono ?_
  exact fun n h => ⟨r.visit,(s.visits_iff n _).mpr h,(s.route_iff ..).mpr rfl⟩

end Source

namespace Program

variable (p : Program)

theorem recompile : compile p.input p.level = .ok p := by
  obtain ⟨s,n,rows,issued,complete,typed,read,extra,actions,ready⟩ := p
  dsimp only
  unfold compile
  split <;> rename_i found
  · rw [issued] at found; contradiction
  · cases Except.ok.inj (issued.symm.trans found)
    rw [dite_eq_left complete]
    split <;> rename_i checked
    · rw [read] at checked; contradiction
    · cases Except.ok.inj (read.symm.trans checked)
      split <;> rename_i written
      · rw [actions] at written; contradiction
      · cases Except.ok.inj (actions.symm.trans written)
        rw [dite_eq_left ready]

theorem offered (r : p.input.Route) :
    r ∈ p.rows ↔ r.visit ∈ atLevel p.input.family.source.literals
      p.input.family.reading r.visit.offer.position p.level :=
  p.input.at_level p.issued r

theorem eventually :
    Eventually fun level => ∀ rows, p.input.readings level = .ok rows → p.rows ⊆ rows := by
  refine (p.input.finite p.rows).mono ?_
  intro n found rows read r present
  obtain ⟨v,seen,valid⟩ := found r present
  apply (p.input.at_level read _).mpr
  rw [← p.input.visits_iff n,(p.input.route_iff ..).mp valid]
  exact seen

end Program

#print axioms Source.ordered
#print axioms Source.finite
#print axioms Program.recompile
#print axioms Program.offered
#print axioms Program.eventually

end Mettapedia.GSLT.Compilation.Correctness.FormationLaws
