module

public import Mettapedia.GSLT.Dynamics.RuleChange.OpenFacts

/-!
# The same texts, read by another reader

The rules of a system are written down, and something reads them: an interpreter, a compiler. When this reader is
replaced by a new version of it, nobody has touched a rule. And yet other rules may be in force afterwards.

`inForce read program` are the rules that the reader makes of the texts of a program. A text that it cannot read gives
no rule. A new reader is a change of rules like any other (`newReader`): the rules that both make of the same text
stay. So all that is said about changes can be said about a new reader.

* If both read each text of the program alike, nothing is changed (`inForce_congr`).
* For "never", to check are the texts that the new reader reads otherwise than the old one did (`never_after_reader`).
  This includes the texts that the old one couldn't read, and that came to life only now.
* **A text that only the old reader understood** gives no rule any more. "Never" is safe then. But what the rule was
  there for doesn't happen any more, and nobody is told: the program is the same, and there is no error. The facts that
  only this rule used up are orphans now (`unread_orphan`).

## What can be done

* **Look at it before**: read the whole program with the new reader and compare. If a text gives no rule or another one,
  say so and don't start.
* **Translate** the texts, so that the new reader makes of them what the old one did (`translated`).
* **Let each text name its reader**, and keep the old ones (`each_its_reader`). In the library:
  `GSLT.Dynamics.PinnedInterpretation`.

## Which reader does the judge have?

Whoever judges a change reads it, too. A judge that reads it as the old version does, while the new version will be in
force, may judge another change than the one that is made (`judged_with_old_reader`). What has to be judged are the
rules that will be in force.

## Literature

What a program does is not in its text alone, but also in what reads it: K. Thompson, *Reflections on trusting trust*,
Communications of the ACM 27(8), 1984.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.RuleChange

universe u v w

namespace Readers

variable {Text : Type w} {Rule : Type u} {old new : Text → Option Rule} {program : Set Text}

/-- **The rules in force**: what the reader makes of the texts. A text that it can't read gives no rule. -/
def inForce (read : Text → Option Rule) (program : Set Text) : Set Rule := {r | ∃ x ∈ program, read x = some r}

variable (old new program) in
/-- **A new reader is a change of rules.** What stays are the rules that both make of the same text. -/
def newReader : Change (inForce old program) (inForce new program) where
  shared := {r | ∃ x ∈ program, old x = some r ∧ new x = some r}
  old := fun _ ⟨x, there, before, _⟩ => ⟨x, there, before⟩
  new := fun _ ⟨x, there, _, after⟩ => ⟨x, there, after⟩

/-- What comes with the new reader, it reads in a text that the old one read otherwise or not at all. -/
theorem mem_added {r : Rule} (isNew : r ∈ (newReader old new program).added) :
    ∃ x ∈ program, new x = some r ∧ old x ≠ some r := by
  obtain ⟨⟨x, there, after⟩, notBoth⟩ := isNew
  exact ⟨x, there, after, fun before => notBoth ⟨x, there, before, after⟩⟩

/-- What goes with the old reader, it read in a text that the new one reads otherwise or not at all. -/
theorem mem_removed {r : Rule} (goes : r ∈ (newReader old new program).removed) :
    ∃ x ∈ program, old x = some r ∧ new x ≠ some r := by
  obtain ⟨⟨x, there, before⟩, notBoth⟩ := goes
  exact ⟨x, there, before, fun after => notBoth ⟨x, there, before, after⟩⟩

/-- **If both read each text of the program alike, nothing is changed.** -/
theorem inForce_congr (alike : ∀ x ∈ program, new x = old x) : inForce new program = inForce old program := by
  ext r
  exact exists_congr fun x => and_congr_right fun there => by rw [alike x there]

/-- **To check for "never" are the texts that are read otherwise now.** -/
theorem never_after_reader {State : Type v} {fires : Book Rule State} {I P : State → Prop} {s : State}
    (before : fires.Keeps (inForce old program) I)
    (otherwise : ∀ x ∈ program, ∀ r, new x = some r → old x ≠ some r → fires.Keeps {r} I) (start : I s)
    (excludes : ∀ t, I t → ¬ P t) : fires.Never (inForce new program) P s := by
  refine Book.never_after (newReader old new program) before (fun r isNew => ?_) start excludes
  obtain ⟨x, there, after, differ⟩ := mem_added isNew
  exact otherwise x there r after differ r rfl

/-- **A text that only the old reader understood.** If only its rule used up a fact, the fact is an orphan now. -/
theorem unread_orphan {Fact : Type v} {table : Table Rule Fact} {f : Fact} {x : Text} {r : Rule} (there : x ∈ program)
    (understood : old x = some r) (uses : table.UsesUp r f) (only : ∀ q, table.UsesUp q f → q = r)
    (nowhere : ∀ y ∈ program, new y ≠ some r) : table.Orphan (newReader old new program) f := by
  refine ⟨⟨r, ⟨x, there, understood⟩, uses⟩, ?_⟩
  rintro q ⟨y, among, after⟩ uses'
  exact nowhere y among (only q uses' ▸ after)

/-! ## What can be done -/

/-- **Translated texts**: the new reader makes of each translated text what the old one made of the text itself. Then
nothing is changed. -/
theorem translated (translate : Text → Text) (faithful : ∀ x ∈ program, new (translate x) = old x) :
    inForce new (translate '' program) = inForce old program := by
  ext r
  constructor
  · rintro ⟨_, ⟨x, there, rfl⟩, after⟩
    exact ⟨x, there, faithful x there ▸ after⟩
  · rintro ⟨x, there, before⟩
    exact ⟨_, ⟨x, there, rfl⟩, (faithful x there).trans before⟩

/-- **Each text names its reader.** A program that was written for the reader `v`, beside one that was written for
another reader `w`: each is read as it was meant. -/
theorem each_its_reader {Version : Type v} (readers : Version → Text → Option Rule) (v w : Version)
    (first second : Set Text) :
    inForce (fun p : Version × Text => readers p.1 p.2) ((v, ·) '' first ∪ (w, ·) '' second) =
      inForce (readers v) first ∪ inForce (readers w) second := by
  ext r
  constructor
  · rintro ⟨_, ⟨x, there, rfl⟩ | ⟨x, there, rfl⟩, read⟩
    · exact .inl ⟨x, there, read⟩
    · exact .inr ⟨x, there, read⟩
  · rintro (⟨x, there, read⟩ | ⟨x, there, read⟩)
    · exact ⟨(v, x), .inl ⟨x, there, rfl⟩, read⟩
    · exact ⟨(w, x), .inr ⟨x, there, rfl⟩, read⟩

/-! ## The reader of the judge -/

/-- The rule of the name `n` sets the state to `n`. -/
def set : Book ℕ ℕ := fun n _ t => t = n

/-- **Judged with the old reader.** There is one text. The old reader makes of it a rule that keeps the state below
`10`, so a judge who reads it like this finds it good. The new reader makes something else of it. -/
theorem judged_with_old_reader : ∃ old new : Unit → Option ℕ,
    set.Keeps (inForce old Set.univ) (· < 10) ∧ ¬ set.Never (inForce new Set.univ) (¬ · < 10) 0 := by
  refine ⟨fun _ => some 1, fun _ => some 11, ?_, fun never => ?_⟩
  · rintro r ⟨_, -, made⟩ s t (same : t = r) -
    obtain rfl : 1 = r := Option.some.inj made
    exact same.symm ▸ (by decide : 1 < 10)
  · exact never 11 (.single ⟨11, ⟨(), trivial, rfl⟩, rfl⟩) (by decide)

end Readers

#print axioms Readers.never_after_reader
#print axioms Readers.unread_orphan
#print axioms Readers.translated
#print axioms Readers.each_its_reader
#print axioms Readers.judged_with_old_reader

end Mettapedia.GSLT.Dynamics.RuleChange
