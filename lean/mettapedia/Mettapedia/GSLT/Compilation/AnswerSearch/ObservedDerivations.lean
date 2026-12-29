module

public import Mettapedia.GSLT.Compilation.AnswerSearch.Multiplicity
public import Mettapedia.GSLT.Compilation.AnswerSearch.Observations

/-!
# Multiplicity with observed premises

An ordinary call counts each of its successful derivations. In
contrast, a premise observing a bag contributes the continuation
for that bag once. First success also contributes at most one
continuation, including when its unfinished tail has no end.

We prove the counting theorem whenever the observations are coherent.
The written schedule has this property for every definition, including
recursive definitions. If a scheduler allows more than one winner,
the general bag theorem applies separately to its possible outcomes.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch

universe u v
variable {Q : Type u} {V : Type v}

namespace Stream

theorem unique_first (P : Equations Q V) (q : Q) {xs ys : List V}
    (l : Search.once (P.runs .written q) (.done xs))
    (r : Search.once (P.runs .written q) (.done ys)) : xs = ys := by
  obtain ⟨a,ha,e⟩ := l
  obtain ⟨b,hb,g⟩ := r
  obtain ⟨n,both⟩ := (run_covers P q _ ha).both (run_covers P q _ hb)
  obtain ⟨l,r⟩ := both n le_rfl
  have one := l.first
  have two := r.first
  rw [← e] at one
  rw [← g] at two
  exact Report.done.inj (one.complete.symm.trans two.complete)

end Stream

theorem written_coherent (D : Definition Q V) : Coherent (Reported (D.step .written)) := by
  rw [← compile_reports]
  constructor
  · rintro q _ _ ⟨xs,a,rfl⟩ ⟨ys,b,rfl⟩
    rw [Stream.unique_end (compile D) q a b]
  · exact fun q => Stream.unique_first (compile D) q

/-- In a fixed written order this includes every aggregate, with no
stratification or termination condition on the called definitions.
Completion of the enclosing call alone is assumed. -/
theorem count_observed [DecidableEq V] (D : Definition Q V) (q : Q)
    {b : Multiset V} (done : (compile D).Returns .written q b) (v : V) :
    let proves := DerivesUsing D (Reported (D.step .written)) (D q) v
    Finite {t // proves t} ∧ b.count v = Nat.card {t // proves t} ∧
      (v ∈ b ↔ ∃ t, proves t) := by
  obtain ⟨xs,h,rfl⟩ := (compile_iff ..).mp done
  have listed := (written_coherent D).enumerate h
  obtain ⟨fin,count⟩ := listed.fibre v
  exact ⟨fin,by rw [Multiset.coe_count];exact count, by rw [Multiset.mem_coe];exact listed.support v⟩

end Mettapedia.GSLT.Compilation.AnswerSearch
