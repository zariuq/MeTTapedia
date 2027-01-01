module

public import Mettapedia.Languages.Lean.Spec.Versions.Publication

/-!
# Replaying an ordered file after the initial library changes

A later segment may use a value published by an earlier segment.
The external observations of the whole file are the observations
of the first segment together with those of the second that it
does not supply. Name availability and policy are still checked
at each intermediate environment. A failed optimization says nothing
about whether a fresh proof search would succeed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision

open Theory Evidence Independent
open _root_.Lean (DefinitionSafety)

namespace Independent

variable {t u : Theory} {cs : List ConstInfo} {facts : Footprint}

def outside (cs : List ConstInfo) (facts : Footprint) : Footprint :=
  facts.filter fun x => !supplied cs x.2

theorem keeps_outside (ok : Valid t) (seen : keeps (t.append cs) facts) :
    keeps t (outside cs facts) := by
  intro s d found
  obtain ⟨mem, foreign⟩ := List.mem_filter.mp found
  have one : Matches (t.append cs) s [d] := by
    intro x h
    obtain rfl := List.mem_singleton.mp h
    exact seen _ _ mem
  exact external_before ok.active one d (mem_external.mpr
    ⟨List.mem_cons_self, by simpa only [Bool.not_eq_true'] using foreign⟩)

theorem restore (seen : keeps (t.append cs) facts) (same : SameProfile t u)
    (distinct : (cs.map ConstInfo.name).Nodup)
    (fresh : ∀ c ∈ cs, u.env.lookup c.name = none)
    (earlier : keeps u (outside cs facts)) :
    keeps (u.append cs) facts := by
  intro s d found
  cases h : supplied cs d with
  | true => exact (supplied_iff same distinct h).mp (seen s d found)
  | false =>
    exact keep_more (grows_append fresh distinct) earlier s d
      (List.mem_filter.mpr ⟨found, by simp [h]⟩)

end Independent

namespace Publication

/-- Apply the specified test at each actual prefix. -/
inductive Across (R : Theory → Publication → Prop) : Theory → List Publication → Prop
  | empty (t) : Across R t []
  | next {t b bs} : R t b → Across R (t.append b.records) bs → Across R t (b :: bs)

def install (t : Theory) (bs : List Publication) :=
  bs.foldl (fun u b => u.append b.records) t

variable {t u : Theory} {p q : AxiomPolicy} {bs : List Publication}

theorem Across.history (done : Across (Checked p) t bs) (prior : History p t) :
    History p (install t bs) := by
  induction done with
  | empty => exact prior
  | next yes _ ih => exact ih (prior.step yes.step)

theorem across_iff (R : Theory → Publication → Prop) (t : Theory)
    (b : Publication) (bs : List Publication) :
    Across R t (b :: bs) ↔ R t b ∧ Across R (t.append b.records) bs :=
  ⟨fun h => by cases h with | next yes rest => exact ⟨yes, rest⟩,
    fun h => .next h.1 h.2⟩

/-- After retaining just the external observations, the two runs are
equivalent for every receiving policy. A policy check is made only
after installing its preceding records. No distinctness assumption
is required on the concatenated file. -/
theorem Across.support (done : Across (Checked p) t bs) (ok : Valid t) :
    ∃ facts, keeps t facts ∧ ∀ u, SameProfile t u → keeps u facts →
      ∀ q, Across (Checked q) u bs ↔ Across (Available q) u bs := by
  induction done with
  | empty =>
    exact ⟨[], (by intro _ _ mem; cases mem), fun _ _ _ _ =>
      ⟨fun _ => .empty _, fun _ => .empty _⟩⟩
  | @next t b bs yes rest ih =>
    obtain ⟨head, seen, first⟩ := yes.reads ok
    obtain ⟨tail, later, again⟩ := ih (yes.step.preserves ok).2
    refine ⟨head ++ outside b.records tail, ?_, ?_⟩
    · intro s d mem
      exact (List.mem_append.mp mem).elim (seen _ _) (keeps_outside ok later s d)
    intro u same reads q
    have one := first u same (fun s d m => reads s d (List.mem_append_left _ m)) q
    rw [across_iff, across_iff, one]
    apply and_congr_right
    intro free
    exact again (u.append b.records) ⟨same.revision, same.projection⟩
      (restore later same yes.distinct free.fresh fun s d m =>
        reads s d (List.mem_append_right _ m)) q

/-- A successful finite read test provides a criterion for the entire
file, including blocks whose domains depend on earlier submissions. -/
theorem Across.replay (prior : History p t) (done : Across (Checked p) t bs)
    {eqL : List Equation} (complete : Core.Complete t eqL) :
    ∃ facts, recheck t eqL facts = true ∧
      ∀ u es, SameProfile t u → Core.Complete u es → recheck u es facts = true →
        ∀ q, (Across (Checked q) u bs ↔ Across (Available q) u bs) ∧
          (History q u → Across (Available q) u bs → History q (install u bs)) := by
  obtain ⟨facts, seen, again⟩ := done.support prior.valid
  refine ⟨facts, (recheck_iff complete).mpr seen, ?_⟩
  intro u es same target inspected q
  have use := again u same ((recheck_iff target).mp inspected) q
  exact ⟨use, fun old allow => (use.mpr allow).history old⟩

end Publication

end Mettapedia.Languages.Lean.Spec.Revision
