module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.ActingAtoms
public import Mathlib.Data.Set.Finite.Lattice

/-!
# Installing a transform the first time its atom appears

An execution can retain everything it has ever seen. It needs no list of
future transforms. Even when a transform is removed or appears again,
every firing still names a live occurrence. The stored set after any
finite run is finite. For growth of the space itself, `retained_live`
shows exactly where the absence of deletion is used.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.Acting

open Interface (Frames)
open Relation (ReflTransGen)
open MeTTaCalculus.OccurrenceCommits (mem_fire)

universe u v w e i
variable {Obj : Type u} {Tm : Obj → Type v} {Hom : Obj → Obj → Type w}
  {X : Frames Tm Hom} {O : Type i} {E : Extensions.{u,w,e} Hom}
  {P : Program Tm} {L : Language X} {s s' : State Tm O}

/-- At most one reading per occurrence. -/
theorem reading_unique (consistent : X.Solvable s.knowledge) {o : O}
    {t r : Transform X} (ht : t ∈ L.reads) (hr : r ∈ L.reads)
    (first : t.Known s o) (second : r.Known s o) : t = r := by
  obtain ⟨b, σ, solved⟩ := consistent
  exact L.unique ht hr ((X.equivalence b).trans (first b σ solved)
    ((X.equivalence b).symm (second b σ solved)))

theorem live_finite (L : Language X) (consistent : X.Solvable s.knowledge) :
    (live L s).Finite := by
  let atRow (o : O) := {t | t ∈ L.reads ∧ t.Known s o}
  have single : ∀ o ∈ s.present, (atRow o).Subsingleton :=
    fun _ _ _ a _ b => reading_unique consistent a.1 b.1 a.2 b.2
  apply (s.present.finite_toSet.biUnion (t := atRow) (fun i h => (single i h).finite)).subset
  rintro t ⟨member, o, present, known⟩
  exact Set.mem_biUnion present ⟨member, known⟩

variable [DecidableEq O] {cache later : Set (Transform X)}

/-- Discovering another transform can add a step but never removes one
at the very same space. -/
theorem Step.mono (add : cache ⊆ later) (one : Step E P cache s s') :
    Step E P later s s' := by
  rcases one with fixed | ⟨t, h, fires⟩
  · exact .inl fixed
  · exact .inr ⟨t, add h, fires⟩

theorem Step.consistent (one : Step E P cache s s') : X.Solvable s'.knowledge := by
  rcases one with ⟨f, ad, rfl⟩ | ⟨t, _, d, _, ad, rfl⟩
  · exact (show f.Admits X s from ad).2.2.1
  · exact ad.2.2.1

/-- Only the descriptions present now are needed. Previously installed,
now absent descriptions cannot introduce a step. -/
theorem cache_exact (covered : live L s ⊆ cache) (valid : cache ⊆ L.reads) :
    Step E P cache s s' ↔ Step E P L.reads s s' := by
  refine ⟨Step.mono valid, ?_⟩
  rintro (fixed | ⟨t, read, d, known, ad, reached⟩)
  · exact .inl fixed
  · exact .inr ⟨t, covered ⟨read, d.own, d.present ad, known⟩, d, known, ad, reached⟩

/-- In particular, adding new descriptions cannot change the answers at
a space whose descriptions were already installed. -/
theorem earlier_space (covered : live L s ⊆ cache) (add : cache ⊆ later)
    (valid : later ⊆ L.reads) : Step E P later s s' ↔ Step E P cache s s' :=
  (cache_exact (covered.trans add) valid).trans (cache_exact covered (add.trans valid)).symm

/-- On determined spaces ordinary Transform suffices even for a cache
which contains descriptions of absent transforms. -/
theorem cached_program (covered : live L s ⊆ cache) (valid : cache ⊆ L.reads)
    (closed : Determined L s) :
    Transition X O E (program P cache) s s' ↔ Step E P L.reads s s' := by
  let sub : Language X := ⟨cache, fun _ ht _ hr => L.unique (valid ht) (valid hr)⟩
  have known : Determined sub s := fun t h => closed t (valid h)
  exact (step_iff_program sub E P known).symm.trans (cache_exact covered valid)

/-- A finite set of installed transforms, ordered by inclusion. -/
structure Installed (L : Language X) (O : Type i) where
  space : State Tm O
  cache : Set (Transform X)
  finite : cache.Finite
  covered : live L space ⊆ cache
  valid : cache ⊆ L.reads

def start (L : Language X) (s : State Tm O) (consistent : X.Solvable s.knowledge) :
    Installed L O :=
  ⟨s, live L s, live_finite L consistent, Set.Subset.rfl, fun _ h => h.1⟩

/-- The update consults the space *after* the firing. It never removes
or replaces an earlier transform. -/
def Next (E : Extensions.{u,w,e} Hom) (P : Program Tm) (a b : Installed L O) : Prop :=
  Step E P a.cache a.space b.space ∧ b.cache = a.cache ∪ live L b.space

theorem next_iff (a : Installed L O) :
    Step E P L.reads a.space s' ↔ ∃ b, Next E P a b ∧ b.space = s' := by
  constructor
  · intro step
    refine ⟨⟨s', a.cache ∪ live L s', a.finite.union (live_finite L step.consistent),
      Set.subset_union_right, Set.union_subset a.valid (fun _ h => h.1)⟩,
      ⟨(cache_exact a.covered a.valid).mpr step, rfl⟩, rfl⟩
  · rintro ⟨b, ⟨one, _⟩, rfl⟩
    exact one.mono a.valid

theorem installed_grows {a b : Installed L O} (run : ReflTransGen (Next E P) a b) :
    a.cache ⊆ b.cache := by
  induction run with
  | refl => exact Set.Subset.rfl
  | tail _ step ih =>
    rw [step.2]
    exact ih.trans Set.subset_union_left

/-- A run with all descriptions in advance and a run compiling only on
first appearance reach exactly the same spaces, including knowledge,
scopes, occurrence identities and labels. -/
theorem run_iff (a : Installed L O) :
    ReflTransGen (Step E P L.reads) a.space s' ↔
      ∃ b, ReflTransGen (Next E P) a b ∧ b.space = s' := by
  constructor
  · intro run
    induction run with
    | refl => exact ⟨a, .refl, rfl⟩
    | tail _ step ih =>
      obtain ⟨b, earlier, rfl⟩ := ih
      obtain ⟨c, next, rfl⟩ := (next_iff b).mp step
      exact ⟨c, earlier.tail next, rfl⟩
  · rintro ⟨b, run, rfl⟩
    induction run with
    | refl => exact .refl
    | @tail b c _ step ih => exact ih.tail (step.1.mono b.valid)

/-- If an occurrence survives a firing, the refinement of knowledge
keeps its old reading. -/
theorem survives {t : Transform X} {o : O} (h : t.Known s o)
    (old : o ∈ s.present) (f : Firing O E P s.frame) (ad : f.Admits X s)
    (kept : o ∉ f.selection.taken) :
    o ∈ (f.result X s).present ∧ t.Known (f.result X s) o := by
  have fresh : o ∉ f.selection.made :=
    fun made => Finset.disjoint_left.mp ad.2.1.fresh (List.mem_toFinset.mpr made) old
  refine ⟨mem_fire.mpr (.inl ⟨old, fun got => kept (List.mem_toFinset.mp got)⟩), ?_⟩
  intro b σ solved
  rw [f.result_label_other (X := X) fresh]
  have prior := h b (X.comp σ (E.weaken f.ext)) (f.knowledge_solved solved)
  change X.E (t.atom b) (X.act (X.comp σ (E.weaken f.ext)) (s.label o)) at prior
  erw [X.act_comp] at prior
  exact prior

/-- Repeated copies matter. Every reading for which at least one copy
was spared remains in the next stage. -/
theorem retained_live (L : Language X) (f : Firing O E P s.frame) (ad : f.Admits X s)
    (keeps : ∀ t ∈ live L s, ∃ o ∈ s.present, t.Known s o ∧ o ∉ f.selection.taken) :
    live L s ⊆ live L (f.result X s) := by
  intro t ht
  obtain ⟨o, old, known, kept⟩ := keeps t ht
  exact ⟨ht.1, o, survives known old f ad kept⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.Acting
