module

public import Mettapedia.Logic.TierZero.QDag.Postorder
public import Mettapedia.Logic.Derivation

/-!
# Proof authority of stack programs with shared premises

A shared input cites a proved judgment in the bank. Every local instruction
has a witness and a proposed conclusion. The receiver checks the witness
against the actual ordered values read, including repetitions. This gives
a correspondence with finitary derivability for any exact witness language.
The completeness direction may emit a tree with no shared inputs. It does
not assert a bound on the size of the smallest proof.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.QDag.Authority

variable {S J : Type} {rules : List J → J → Prop} (w : RuleWitness.{0,0} rules)

abbrev Proof (S : Type) := Tree S (w.W × J)

def interpret (op : w.W × J) (premises : List J) : Option J :=
  if w.isInstance op.1 premises op.2 then some op.2 else none

theorem preserves : Tree.Preserves (interpret w) (Derives rules) := by
  intro op xs y children h
  unfold interpret at h
  split at h
  · cases h
    exact .node xs op.2 (w.sound op.1 xs op.2 (by assumption)) children
  · contradiction

/-- Each occupied cut address is justified at this theory and policy. -/
def Licensed (rules : List J → J → Prop) (b : S → Bank J) : Prop :=
  ∀ s i j, Bank.lookup (b s) i = some j → Derives rules j

theorem realize_list {b : S → Bank J} (xs : List J)
    (ih : ∀ x ∈ xs, ∃ t : Proof w S, t.meaning (interpret w) b = some x) :
    ∃ ts : List (Proof w S), Tree.arguments (interpret w) b ts = some xs := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x xs rest =>
    obtain ⟨t, h⟩ := ih x (by simp)
    obtain ⟨ts, hs⟩ := rest (fun y mem => ih y (List.mem_cons_of_mem _ mem))
    exact ⟨t :: ts, by simp [Tree.arguments, h, hs]⟩

theorem realize (sort : J → S) (b : S → Bank J) {j : J}
    (d : Derives rules j) :
    ∃ t : Proof w S, t.meaning (interpret w) b = some j := by
  induction d with
  | node xs y law _ ih =>
    obtain ⟨witness, yes⟩ := w.complete xs y law
    obtain ⟨ts,ht⟩ := realize_list w xs ih
    refine ⟨.node (sort y) (witness,y) ts, ?_⟩
    rw [Tree.meaning, ht]
    simp [interpret, yes]

variable [DecidableEq S]

def evaluate (m : Store S J) (t : Proof w S) : Option (J × Store S J) :=
  Tree.readOne (Tree.reverseArgs (interpret w)) m t.mirror

theorem sound {m : Store S J} (inputs : Licensed rules m.bank) {t : Proof w S}
    {j : J} {n} (ok : evaluate w m t = some (j,n)) :
    Derives rules j ∧ n = m := by
  rw [evaluate, Tree.postorder] at ok
  simp at ok
  obtain ⟨h,rfl⟩ := ok
  exact ⟨Tree.invariant (preserves w) inputs t h, rfl⟩

theorem exact_at (sort : J → S) (m : Store S J) (inputs : Licensed rules m.bank) (j : J) :
    (∃ t : Proof w S, evaluate w m t = some (j,m)) ↔ Derives rules j := by
  constructor
  · rintro ⟨_,ok⟩
    exact (sound w inputs ok).1
  · intro d
    obtain ⟨t,ht⟩ := realize w sort m.bank d
    exact ⟨t, by rw [evaluate, Tree.postorder, ht]; rfl⟩

/-- Publishing one checked result at a fresh low slot keeps every other
certificate available, even if a different slot was just freed. -/
theorem save {m : Store S J} (inputs : Licensed rules m.bank) {t : Proof w S}
    {j : J} {n} (ok : evaluate w m t = some (j,n)) (s : S) :
    Licensed rules (n.write (s,.save) j).bank := by
  obtain ⟨d,hn⟩ := sound w inputs ok
  subst n
  intro u i y h
  by_cases eq : u = s
  · subst u
    simp only [Store.write, Store.setBank, ↓reduceIte] at h
    by_cases free : Bank.firstFree (m.bank s) = i
    · subst i
      rw [Bank.saved] at h
      cases h
      exact d
    · rw [Bank.untouched j _ i free] at h
      exact inputs s i y h
  · simp [Store.write, Store.setBank, eq] at h
    exact inputs u i y h

end Mettapedia.Logic.TierZero.QDag.Authority
