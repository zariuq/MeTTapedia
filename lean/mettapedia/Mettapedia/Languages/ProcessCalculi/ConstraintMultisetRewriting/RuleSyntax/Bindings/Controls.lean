module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Atomic
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Weights
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Reuse

/-! # Signed measurements, competition and negative controls -/
@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Controls

open Examples (X Tm)
open Worlds.Packages (extend)

namespace Readings

open Collect
/-- Two occurrences of the same negative reading. Slot 3 is absent. -/
def batch : Snapshot (Data Tm ℕ ℤ) ℕ ℕ :=
  ⟨PUnit.unit,[],{0,1,2},fun i => if i = 0 then .inr .request else .inr (.sample (-3))⟩

theorem signed :
    total batch = -6 ∧ maximum batch = ((-3 : ℤ) : WithBot ℤ) ∧
    (Scan.scan batch [2,0,1]).keys = [2,1] ∧ (Scan.scan batch [2,0,1]).work = 5 := by
  decide +kernel

abbrev get (cut : ℤ) :=
  Atomic.call (extend X _) (Atomic.Aggregate.region X (· = ·) cut 4 9) batch ((),0,3)

theorem succeeds : (get (-6)).1.label 3 = .inr (.report {1,2} (-6)) ∧
    (get (-6)).1.facts.map Prod.snd = [4] := by
  have label : (get (-6)).1.label 3 = .inr (.report (rows batch) (total batch)) := by
    rfl
  rw [label,signed.1,show rows batch = {1,2} by decide +kernel]
  exact ⟨rfl,rfl⟩

theorem rejected : get (-5) = (batch,.refused) := by
  rfl

theorem external_open :
    let p : Body (Op (Proposal (Hom := fun _ _ : PUnit => Mettapedia.Logic.LP.Subst RuleSyntax.Controls.atoms) batch) ℕ ℤ ℕ) ℤ ℤ :=
      .bind .call .here (.ret (.snd .here))
    p.accepts known = false ∧ p.Yields (meaning batch X (fun x y => y = x+1)) 3 4 := by
  exact ⟨rfl,⟨4,rfl,rfl⟩⟩

noncomputable example (s : Snapshot (Data Tm ℕ ℝ) ℕ ℕ) : ℝ × WithBot ℝ :=
  (total s,maximum s)

end Readings

namespace Choice

open Admission

/-- Two independent jobs with a third offer competing for the first.
The three sites and their priorities are on the same program. -/
inductive Job where
  | clean | draw | priority
  deriving DecidableEq

def slot : Job → ℕ
  | .draw => 1
  | _ => 0

def score : Job → ℕ
  | .clean => 2
  | .draw => 9
  | .priority => 5

def table : Snapshot (Collect.Data Tm ℕ ℤ) ℕ ℕ :=
  ⟨PUnit.unit,[],{0,1},fun _ => .inr .request⟩

/-- A site binds the address to the job. The same collection and sum
are available to all three proposals. -/
def jobs : Language (Collect.Ops (Tm := Tm) (O := ℕ) (V := ℤ) (Q := ℕ) (Hom := fun _ _ : PUnit => Mettapedia.Logic.LP.Subst RuleSyntax.Controls.atoms))
    (Collect.Data Tm ℕ ℤ) (fun _ _ : PUnit => Mettapedia.Logic.LP.Subst RuleSyntax.Controls.atoms) ℕ ℕ (ℕ × ℕ) :=
  {Collect.language X (· = ·) 0 1 1 with
    Site := fun _ => ULift.{1} Job
    lookup := fun _ i => Collect.rule 0 1 (score i.down)}

abbrev A := jobs.execution (extend X _)
def assigned (s : Snapshot (Collect.Data Tm ℕ ℤ) ℕ ℕ) (f : Occurrence jobs s) :=
  f.input.1 = slot f.site.down

abbrev fixed := A.restrict assigned

theorem offered (j : Job) :
    ∃ f : Occurrence jobs table, fixed.allows f ∧ f.site.down = j ∧
      f.change.selection.taken = [slot j] := by
  let c := Collect.answer table X 1 (slot j) 2
  have y : (jobs.lookup table ⟨j⟩).code.Yields (jobs.meaning table)
      ((0,1),slot j,2) c :=
    (Collect.binds table X (· = ·) 0 1 (score j) (slot j) 2 _).mpr ⟨rfl,by decide +kernel,rfl⟩
  obtain ⟨d⟩ := (derives_iff ..).mpr y
  have ok : c.Legal table := by
    refine ⟨List.nodup_singleton _,List.nodup_singleton _,rfl,?_,?_,?_,?_,?_⟩ <;>
      cases j <;> simp [c,Collect.answer,Change.commit,Collect.record,Selection.commit,slot,table,
        MeTTaCalculus.OccurrenceCommits.PredicateQuery.Holds,MeTTaCalculus.OccurrenceCommits.regionOf,Collect.rows]
  exact ⟨⟨⟨j⟩,_,_,d⟩,⟨ok,rfl⟩,rfl,rfl⟩

def price (s : Snapshot (Collect.Data Tm ℕ ℤ) ℕ ℕ) (f : Occurrence jobs s) := f.weight

theorem winners :
    (∃ f : Occurrence jobs table, f.site.down = .priority ∧
      (prefer fixed (shared fixed) price).allows f ∧
      ¬ (prefer fixed (fun _ _ _ => True) price).allows f) ∧
    (∀ f : Occurrence jobs table, f.site.down = .clean →
      ¬ (prefer fixed (shared fixed) price).allows f) := by
  obtain ⟨high,ok,site,pick⟩ := offered .priority
  obtain ⟨other,valid,name,_⟩ := offered .draw
  have taken (g : Occurrence jobs table) (h : fixed.allows g) :
      g.change.selection.taken = [slot g.site.down] := by
    have yields := (derives_iff ..).mp (Nonempty.intro g.proof)
    obtain ⟨_,_,eq⟩ := (Collect.binds table X (· = ·) 0 1 (score g.site.down) g.input.1 g.input.2 _).mp yields
    rw [← eq,show g.input.1 = slot g.site.down from h.2]
    rfl
  have value (f : Occurrence jobs table) : price table f = score f.site.down := rfl
  refine ⟨⟨high,site,⟨ok,?_⟩,?_⟩,?_⟩
  · intro g hg
    change (∃ i ∈ high.change.selection.taken, i ∈ g.change.selection.taken) → _
    rw [pick,taken g hg,value,value,site]
    cases g.site.down <;> simp [slot,score]
  · intro h
    apply h.2 other valid trivial
    rw [value,value,site,name]
    decide
  · intro g cheap h
    apply h.2 high ok
    · change ∃ i ∈ g.change.selection.taken, i ∈ high.change.selection.taken
      rw [pick,taken g h.1,cheap]
      exact ⟨0,List.mem_singleton_self _,List.mem_singleton_self _⟩
    · rw [value,value,site,cheap]
      decide

end Choice
end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Controls
