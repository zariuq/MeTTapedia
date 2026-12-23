module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Preparation

/-!
# Which rivals must be reconsidered?

A prepared decision can remain executable but lose a competition.
When keeping the selected event, it suffices to compare the newly
represented rival keys. A key can retain occurrence identity, or be
coarser when the price factors through it. The competition itself
can inspect both the current cut and the proposed event.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Preparation.Competition

open Interface (Frames)
open LocalProgram (System Event Pricing best evaluate)
open Locality (Choice)

universe uO uOp uSite uArg uK
variable {Obj : Type uO} {Tm : Obj → Type} {Hom : Obj → Obj → Type}
  {O Q : Type} [DecidableEq O] {Local : Obj → Type → Type → Type uOp}
  (X : Frames Tm Hom) (P : LocalProgram.Policy Tm Q)
  (L : System.{uO,uOp,uSite,uArg} Local Tm Hom O Q)
  {V : Type} [Monoid V] [Preorder V] (W : Pricing L V)
  (rival : (s : Snapshot Tm O Q) → Event L s → Event L s → Prop)

/-- Only admitted rivals enter a comparison. The key permits the
client to forget distinctions irrelevant to this comparison alone. -/
structure Key (L : System.{uO,uOp,uSite,uArg} Local Tm Hom O Q) (W : Pricing L V)
    (K : Type uK) where
  identify : (s : Snapshot Tm O Q) → Event L s → K
  value : K → V
  factors : ∀ s e, evaluate L s W e = value (identify s e)

variable {K : Type uK} (key : Key L W K) (s : Snapshot Tm O Q)
  (saved : Choice X P L s)

def field (k : K) :=
  ∃ e : Choice X P L s, rival s saved.val e.val ∧ key.identify s e.val = k

theorem maximal :
    (best X P L W rival).allows saved.val ↔
      ∀ k, field X P L W rival key s saved k →
        ¬ evaluate L s W saved.val < key.value k := by
  constructor
  · rintro w k ⟨e,competes,rfl⟩
    rw [← key.factors]
    exact w.2 _ e.property competes
  · intro no
    refine ⟨saved.property,?_⟩
    intro e ok competes
    change ¬ evaluate L s W saved.val < evaluate L s W e
    rw [key.factors _ e]
    exact no _ ⟨⟨e,ok⟩,competes,rfl⟩

variable (facts : Access.Store (Tm s.frame) Q) (live : Finset O) (labels : O → Tm s.frame)
  (valid : validates X P L s saved facts live labels)

/-- Withdrawals need no comparisons. A new eligibility decision or
changed rivalry can introduce a key even with unchanged resources. -/
theorem changes (previous : (best X P L W rival).allows saved.val) :
    let t := now s facts live labels
    let retained := reuse X P L s saved facts live labels valid
    (best X P L W rival).allows retained.val ↔
      ∀ k, field X P L W rival key t retained k →
        ¬ field X P L W rival key s saved k →
        ¬ evaluate L s W saved.val < key.value k := by
  dsimp only
  rw [maximal X P L W rival key]
  constructor
  · exact fun h k inside _ => h k inside
  · intro test k inside
    by_cases earlier : field X P L W rival key s saved k
    · exact (maximal X P L W rival key s saved).mp previous k earlier
    exact test k inside earlier

/-- A finite update list can contain repeated keys and already known
rivals. Every listed key must have a current witness. -/
theorem check_changes [DecidableLT V]
    (previous : (best X P L W rival).allows saved.val)
    (updates : List K)
    (current : ∀ k ∈ updates, field X P L W rival key (now s facts live labels)
      (reuse X P L s saved facts live labels valid) k)
    (covers : ∀ k, field X P L W rival key (now s facts live labels)
      (reuse X P L s saved facts live labels valid) k →
        field X P L W rival key s saved k ∨ k ∈ updates) :
    updates.all (fun k => decide (¬ evaluate L s W saved.val < key.value k)) = true ↔
      (best X P L W rival).allows (reuse X P L s saved facts live labels valid).val := by
  rw [List.all_eq_true]
  simp only [decide_eq_true_eq]
  constructor
  · intro pass
    apply (changes X P L W rival key s saved facts live labels valid previous).mpr
    exact fun k now' absent => pass k ((covers k now').resolve_left absent)
  · intro good k present
    exact (maximal X P L W rival key _ _).mp good k (current k present)

/-- Every pricing scheme has at least one such key. A computationally
useful key can be cheaper to discover than evaluating the entire log. -/
def price : Key L W V where
  identify t := evaluate L t W
  value := id
  factors _ _ := rfl

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Preparation.Competition
