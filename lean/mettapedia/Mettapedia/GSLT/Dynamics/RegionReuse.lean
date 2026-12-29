module

public import Mettapedia.GSLT.Dynamics.RegionPortfolio

/-!
# Which old answers can be retained?

An observer may ask different questions with different answer types.
A policy names the pairs of a question and its previous reply for which
the old reply can be used without asking again. All other questions are
answered in the current context. A context can contain a change of observer,
a change of input representation or a new budget.

For this class of plans the applicable policies form a principal ideal.
The greatest one is a semantic specification. Checking membership in it may
be harder than recomputing. A computable guard need only be sound on the
cases and questions in use.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.ObservationQualified.Applicability.Reuse

open RegionObservations

universe u v w

section
variable {I Q : Type u} {Reply : Q → Type v} {View : Q → Type w}

/-- The public answer to an asked question may hide part of the stored
reply. The policy can still distinguish those replies internally. -/
def observeAs (project : (q : Q) → Reply q → View q) (asked : Set Q) :
    Family.{max u v,u,w} ((q : Q) → Reply q) where
  Question := asked
  Answer q := View q.val
  read q f := project q.val (f q.val)

def observe (Reply : Q → Type v) (asked : Set Q) :
    Family.{max u v,u,v} ((q : Q) → Reply q) :=
  observeAs (Reply := Reply) (View := Reply) (fun _ => id) asked

variable (old fresh : I → (q : Q) → Reply q)

/-- Rechecking an unlicensed answer is part of this plan's semantics. -/
noncomputable def run (keep : Set (Sigma Reply)) (i : I) (q : Q) : Reply q := by
  classical
  exact if (⟨q, old i q⟩ : Sigma Reply) ∈ keep then old i q else fresh i q

/-- A refusal to retain a reply leaves the current computation available.
The guard needs only the requested question and its old answer. -/
def guarded (keep : (q : Q) → Reply q → Bool) (i : I) (q : Q) : Reply q :=
  let a := old i q
  if keep q a then a else fresh i q

end

variable {I Q : Type u} {Reply View : Q → Type u} (old fresh : I → (q : Q) → Reply q)

/-- The maximal reuse policy, restricted by the possible changes. A question
outside the demand places no condition on the policy. -/
def safeAs (project : (q : Q) → Reply q → View q) (cases : Set I) (asked : Set Q) :
    Set (Sigma Reply) :=
  {entry | entry.1 ∈ asked → ∀ i ∈ cases,
    old i entry.1 = entry.2 → project entry.1 (fresh i entry.1) = project entry.1 entry.2}

def safe (cases : Set I) (asked : Set Q) : Set (Sigma Reply) :=
  safeAs old fresh (View := Reply) (fun _ => id) cases asked

theorem projected_iff (project : (q : Q) → Reply q → View q)
    {cases : Set I} {asked : Set Q} {keep : Set (Sigma Reply)} :
    keep ∈ available (run old fresh) fresh (observeAs project asked) cases ↔
      keep ⊆ safeAs old fresh project cases asked := by
  classical
  constructor
  · intro valid entry kept hq i hi prior
    obtain ⟨q, a⟩ := entry
    change old i q = a at prior
    subst a
    have same : project q (run old fresh keep i q) = project q (fresh i q) := valid hi ⟨q,hq⟩
    simpa [run, kept] using same.symm
  · intro sound i hi q
    change project q.val (run old fresh keep i q.val) = project q.val (fresh i q.val)
    unfold run
    split
    · rename_i retained
      exact (sound retained q.property i hi rfl).symm
    · rfl

theorem applicable_iff {cases : Set I} {asked : Set Q} {keep : Set (Sigma Reply)} :
    keep ∈ available (run old fresh) fresh (observe Reply asked) cases ↔
      keep ⊆ safe old fresh cases asked :=
  projected_iff old fresh (View := Reply) (fun _ => id)

theorem applicable_policies (cases : Set I) (asked : Set Q) :
    available (run old fresh) fresh (observe Reply asked) cases =
      Set.Iic (safe old fresh cases asked) := by
  ext
  exact applicable_iff old fresh

theorem maximal (cases : Set I) (asked : Set Q) :
    IsGreatest (available (run old fresh) fresh (observe Reply asked) cases)
      (safe old fresh cases asked) := by
  rw [applicable_policies]
  exact ⟨Set.Subset.rfl, fun _ h => h⟩

theorem guard_iff {cases : Set I} {asked : Set Q}
    {keep : (q : Q) → Reply q → Bool} :
    keep ∈ available (guarded old fresh) fresh (observe Reply asked) cases ↔
      {e : Sigma Reply | keep e.1 e.2 = true} ⊆ safe old fresh cases asked := by
  rw [← applicable_iff]
  have same : guarded old fresh keep =
      run old fresh {e : Sigma Reply | keep e.1 e.2 = true} := by
    funext i q
    simp [guarded, run]
  constructor <;> intro ok i hi q
  · change run _ _ _ i q.val = _
    rw [← same]
    exact ok hi q
  · change guarded _ _ _ i q.val = _
    rw [same]
    exact ok hi q

/-- A complete account of why a policy fails. This supplies a case and a
permitted question where using the saved answer changes the observation. -/
theorem rejected_iff {cases : Set I} {asked : Set Q} {keep : Set (Sigma Reply)} :
    keep ∉ available (run old fresh) fresh (observe Reply asked) cases ↔
    ∃ i ∈ cases, ∃ q ∈ asked, (⟨q, old i q⟩ : Sigma Reply) ∈ keep ∧
      old i q ≠ fresh i q := by
  classical
  rw [applicable_iff]
  constructor
  · intro bad
    obtain ⟨⟨q, a⟩, kept, broken⟩ := Set.not_subset.mp bad
    change ¬ (q ∈ asked → ∀ i ∈ cases, old i q = a → fresh i q = a) at broken
    push Not at broken
    obtain ⟨hq, i, hi, rfl, different⟩ := broken
    exact ⟨i,hi,q,hq,kept,Ne.symm different⟩
  · rintro ⟨i,hi,q,hq,kept,different⟩ sound
    exact different (sound kept hq i hi rfl).symm

theorem alternatives (left right : Set I) (asked : Set Q) :
    safe old fresh (left ∪ right) asked =
      safe old fresh left asked ∩ safe old fresh right asked := by
  ext e
  constructor
  · intro h
    exact ⟨fun hq i hi => h hq i (.inl hi), fun hq i hi => h hq i (.inr hi)⟩
  · rintro ⟨a,b⟩ hq i (hi|hi)
    · exact a hq i hi
    · exact b hq i hi

theorem narrow {small large : Set I} {few many : Set Q}
    (inputs : small ⊆ large) (questions : few ⊆ many) :
    safe old fresh large many ⊆ safe old fresh small few :=
  fun _ h hq i hi => h (questions hq) i (inputs hi)

/-- A chain of changes can retain a particular saved entry as long as
each link preserves it whenever it is present. -/
theorem through (middle : I → (q : Q) → Reply q) (cases : Set I) (asked : Set Q) :
    safe old middle cases asked ∩ safe middle fresh cases asked ⊆
      safe old fresh cases asked :=
  fun _ h hq i hi atStart => h.2 hq i hi (h.1 hq i hi atStart)

section Predicates

-- A question may quantify over a signature in a higher universe even
-- when the only observation is whether that question is derivable.
variable {X Test : Type u} (earlier current : X → Test → Prop)

def misses (Test : Type u) : Set (Sigma fun _ : Test => Prop) := {e | ¬e.2}

def hits (Test : Type u) : Set (Sigma fun _ : Test => Prop) := {e | e.2}

theorem prune (x : X) (q : Test) :
    run earlier current (misses Test) x q ↔ earlier x q ∧ current x q := by
  by_cases h : earlier x q <;> simp [run, misses, h]

theorem accept (x : X) (q : Test) :
    run earlier current (hits Test) x q ↔ earlier x q ∨ current x q := by
  by_cases h : earlier x q <;> simp [run, hits, h]

theorem prune_iff {cases : Set X} {asked : Set Test} :
    misses Test ∈ available (run earlier current) current
      (observe (fun _ => Prop) asked) cases ↔
      ∀ i ∈ cases, ∀ q ∈ asked, current i q → earlier i q := by
  constructor
  · intro ok i hi q hq h
    have eq : run earlier current (misses Test) i q = current i q := ok hi ⟨q,hq⟩
    exact ((prune earlier current i q).mp (Eq.mpr eq h)).1
  · intro h i hi q
    exact propext ((prune earlier current i q.val).trans
      ⟨And.right, fun now => ⟨h i hi _ q.property now, now⟩⟩)

theorem accept_iff {cases : Set X} {asked : Set Test} :
    hits Test ∈ available (run earlier current) current
      (observe (fun _ => Prop) asked) cases ↔
      ∀ i ∈ cases, ∀ q ∈ asked, earlier i q → current i q := by
  constructor
  · intro ok i hi q hq h
    have eq : run earlier current (hits Test) i q = current i q := ok hi ⟨q,hq⟩
    exact Eq.mp eq ((accept earlier current i q).mpr (.inl h))
  · intro h i hi q
    exact propext ((accept earlier current i q.val).trans
      ⟨fun y => y.elim (h i hi _ q.property) id, Or.inr⟩)

theorem both_iff {cases : Set X} {asked : Set Test} :
    Set.univ ∈ available (run earlier current) current
      (observe (fun _ => Prop) asked) cases ↔
      ∀ i ∈ cases, ∀ q ∈ asked, earlier i q ↔ current i q := by
  constructor
  · intro ok i hi q hq
    have eq : run earlier current Set.univ i q = current i q := ok hi ⟨q,hq⟩
    exact iff_of_eq (by simpa [run] using eq)
  · intro h i hi q
    change run earlier current Set.univ i q.val = current i q.val
    simpa [run] using propext (h i hi q.val q.property)

end Predicates

end Mettapedia.GSLT.Dynamics.ObservationQualified.Applicability.Reuse
