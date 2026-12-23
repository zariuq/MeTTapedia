module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Controls
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.SampleStamp

/-! # A changing observation, an empty observation, and a restored observation -/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.SampleControls
open Examples (X Tm)
open Worlds.Packages (extend)
open Controls.Readings (batch)
open Collect RegionStamp CollectionCut SampleStamp

abbrev Table := Snapshot (Data Tm ℕ ℤ) ℕ ℕ
abbrev Edit (s : Table) :=
  Proposal (Hom := fun _ _ : PUnit => Mettapedia.Logic.LP.Subst RuleSyntax.Controls.atoms) s
abbrev Y := extend X (Row ℕ ℤ)
abbrev sensor := samples (O := ℕ) (V := ℤ) X

def reserve : Edit batch := answer batch X 4 0 3
def removeOne : Edit batch := ⟨batch.frame,X.id PUnit.unit,⟨[1],[],[]⟩,[],[],[]⟩
def later := publish Y batch removeOne
def replaceOne (v : ℤ) : Edit later :=
  ⟨later.frame,X.id PUnit.unit,⟨[],[],[1]⟩,[],[.inr (.sample v)],[]⟩
def restored (v : ℤ) := publish Y later (replaceOne v)
def insertReport : Edit batch :=
  ⟨batch.frame,X.id PUnit.unit,⟨[],[],[4]⟩,[],[.inr (.report ∅ 0)],[]⟩
def alongside := publish Y batch insertReport

/-- Slot 0 and the output remain available. Checking them alone would
authorize the stale total. The recorded regional read forbids that. -/
theorem removed :
    reserve.Legal batch ∧ reserve.commit.learnedFrom = {0,1,2} ∧
    total batch = -6 ∧ total later = -3 ∧
    MeTTaCalculus.OccurrenceCommits.Enabled (fun _ : ℕ => ()) later.present
      (reserve.selection.commit (T := Unit)) ∧
    ¬ reserve.Legal later := by decide +kernel

theorem intervening (v : ℤ) :
    removeOne.Legal batch ∧ (replaceOne v).Legal later := by
  constructor <;> refine ⟨by simp [removeOne,replaceOne],by simp [removeOne,replaceOne],
    rfl,?_,?_,?_,?_,?_⟩ <;>
      simp [Change.commit,Selection.commit,removeOne,replaceOne,later,publish,
        MeTTaCalculus.OccurrenceCommits.fire,batch]

def replacePath (v : ℤ) : Edits Y batch (restored v) :=
  .step removeOne (intervening v).1 <|
    .step (replaceOne v) (intervening v).2 (.nil _)

/-- Replacing a value in two steps can keep every slot and every
threshold test, yet change the total. -/
theorem changed_payload :
    reserve.Legal (restored 9) ∧ total (restored 9) = 6 ∧
    (replacePath 9).version sensor 0 = 2 ∧
    ¬ accepted (restored 9) X 0 3 4 (-6) 9 (· = ·) reserve := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  have shape : reserve = issue (restored 9) X 0 3 4 (observe batch) := rfl
  rw [shape,accepted_iff]
  intro h
  have values := congrArg Reading.amount h.2.2.2.2
  exact (by decide +kernel : total (restored 9) ≠ total batch) values

/-- Versions distinguish intervening edits even if the same visible data
came back. Direct comparison could still confirm the aggregate. -/
theorem returned :
    observe (restored (-3)) = observe batch ∧
    (replacePath (-3)).version sensor 0 ≠ 0 := by
  refine ⟨?_, by decide +kernel⟩
  rw [observe,observe,
    show rows (restored (-3)) = rows batch by decide +kernel,
    show total (restored (-3)) = total batch by decide +kernel]

theorem unrelated :
    insertReport.Legal batch ∧ quiet sensor batch insertReport = true ∧
    meter sensor batch insertReport = (true,1) ∧ reserve.Legal alongside := by decide +kernel

theorem after_unrelated :
    finish alongside X 0 3 4 (-6) (observe batch) = some reserve ∧
    accepted alongside X 0 3 4 (-6) 9 (· = ·) reserve := by
  let changes : Edits Y batch alongside := .step insertReport unrelated.1 (.nil _)
  have f : finish alongside X 0 3 4 (-6) (observe batch) = some reserve := rfl
  exact ⟨f,(across X batch alongside changes 0 (by rfl) 0 3 4 (-6) 9 (· = ·) reserve).mp f⟩

def emptyTable : Table := {batch with present := {0}}
def firstSample : Edit emptyTable :=
  ⟨emptyTable.frame,X.id PUnit.unit,⟨[],[],[2]⟩,[],[.inr (.sample 0)],[]⟩
def withSample := publish Y emptyTable firstSample

/-- Inserting a zero sample invalidates an empty collection although the
numeric total is unchanged. The returned source addresses are observable. -/
theorem absence :
    let p : Edit emptyTable := answer emptyTable X 4 0 3
    p.Legal emptyTable ∧ firstSample.Legal emptyTable ∧
    total emptyTable = total withSample ∧ rows emptyTable = ∅ ∧
    rows withSample = {2} ∧ ¬ p.Legal withSample ∧
    tick sensor emptyTable firstSample 0 = 1 := by decide +kernel

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.SampleControls
