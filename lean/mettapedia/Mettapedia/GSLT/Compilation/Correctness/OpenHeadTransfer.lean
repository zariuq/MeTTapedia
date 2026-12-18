module

public import Mettapedia.GSLT.Compilation.Correctness.OpenHeadFormation

/-!
# Receiving a typed proof through an operation expression

A checked receiver supplies a formation at the designated target
position. Its input, output and local assignments are verified before
seeing a substitution. Given a typed source application, the actual
target proof then follows by re-matching. In particular there is no
assumption of a type-correct receiving proof in the transport theorem.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.HeadRule

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open LanguageDef.WellSorted (HasType)
open ContextualReduction (Judgment)
open ModuleReplay (Offer accept record)
open TypedOccurrences (Formation Assigned)
open TypedFirings (visits portVisits)

variable {A B : Stage} {f : Specification} {x y : Pattern} {j : Judgment}

abbrev Receiver (B : Stage) := B.entry.installation.receiver
abbrev Site (B : Stage) := Offer (Receiver B)

def fits (B : Stage) (j : Judgment) (i : (Receiver B).Selection) :=
  let R := Receiver B
  let r := R.sites.rule i
  let p := R.sites.formation i
  B.entry.source.retains R [i] &&
    decide (j.input = p.input) && decide (j.output = p.output) &&
    p.premises.isEmpty && (read r).any (fun h => aligned B.definition h p)

def accepts (B : Stage) (j : Judgment) (o : Site B) : Bool :=
  (accept (Receiver B) o).any (fits B j)

theorem position {o : Site B} (checked : accepts B j o) :
    ∃ i : (Receiver B).Selection, record _ i = o ∧ fits B j i := by
  unfold accepts at checked
  cases h : accept (Receiver B) o with
  | none => rw [h] at checked;contradiction
  | some i =>
    rw [h] at checked
    exact ⟨i,(ModuleReplay.accept_iff _ _ _).mp h,checked⟩

private theorem empty {env l sites free Γ frame locals bs ps ds final}
    (p : TypedOccurrences.Ports env l sites free Γ frame locals bs ps ds [] final) :
    portVisits p = [] := by cases p;rfl

private theorem witnessed {i : (Receiver B).Selection} {bs : Bindings}
    (source : HasType B.definition j.free j.ambient x j.input)
    (target : HasType B.definition j.free j.ambient y j.output)
    (ok : fits B j i)
    (root : StepValid B.provider B.definition x (.rule i.position.val bs []) y) :
    AuthoredFormation.Observed B.provider j.free j.ambient j.input j.output x
      (.rule i.position.val bs []) y B.entry.installation [record _ i] := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq,List.isEmpty_iff] at ok
  obtain ⟨⟨⟨⟨kept,same⟩,out⟩,nop⟩,checked⟩ := ok
  let R := Receiver B
  let r := R.sites.rule i
  have shape : ∃ h : Shape r, aligned B.definition h (R.sites.formation i) := by
    change (read r).any _ = true at checked
    cases readR : read r with
    | none => rw [readR] at checked; contradiction
    | some h => rw [readR] at checked; exact ⟨h,checked⟩
  obtain ⟨h,legal⟩ := shape
  rw [same] at source
  rw [out] at target
  have actual : bs ∈ Inputs.schematic.matchLeft r x ∧ ruleReduct? r bs .schematic = some y := by
    cases root with
    | @rule _ _ _ selected _ _ _ present matchLeft steps answer =>
      have atChoice : B.definition.rewrites[i.position.val]? = some r :=
        List.getElem?_eq_some_iff.mpr ⟨i.position.isLt,rfl⟩
      have coincide := Option.some.inj (present.symm.trans atChoice)
      subst selected
      rw [h.premises] at steps
      cases steps
      exact ⟨matchLeft,answer⟩
  obtain ⟨initial,complete⟩ := locally legal source actual.1
  obtain ⟨values⟩ := TypedOccurrences.fillers_iff.mpr complete
  let noChildren : TypedOccurrences.Ports B.provider B.definition R.sites j.free j.ambient
      (Inputs.schematic.start r) (R.sites.formation i).locals bs r.premises
      (R.sites.formation i).premises [] bs := by
    rw [h.premises,nop]
    exact .nil values
  let tr := TypedOccurrences.WithTyping.Trace.rule (env := B.provider) (sites := R.sites) i
    source actual.1 initial noChildren actual.2 target
  have sites : visits tr = [i] := by
    unfold tr
    erw [visits,empty]
    rfl
  rw [same,out]
  refine ⟨tr,?_,?_⟩
  · erw [sites]
    exact (B.entry.source.retains_iff _ _).mp kept
  · erw [sites]
    rfl

theorem received {o : Site B} {d : Witness} (ok : accepts B j o)
    (source : HasType B.definition j.free j.ambient x j.input)
    (target : HasType B.definition j.free j.ambient y j.output)
    (selected : replay B.definition o.position x = some d)
    (root : StepValid B.provider B.definition x d y) :
    (⟨j,x,d,y,[o]⟩ : B.Visit).observed := by
  obtain ⟨i,rfl,ready⟩ := position ok
  obtain ⟨r,_,written⟩ := Option.bind_eq_some_iff.mp selected
  split at written
  · rename_i bs found
    cases written
    exact witnessed source target ready root
  · contradiction

/-- All the parameters checked here are static, including the mapping
of the source occurrence and the type displayed in the question. -/
def sends (f : Specification) (B : Stage) (j : Judgment) (index : Nat) (o : Site B) : Bool :=
  decide (f.positions[index]? = some o.position) && accepts B j o

def apply (f : Specification) (B : Stage) (p : A.Visit) (o : Site B) : Option B.Visit := do
  let .rule i _ _ := p.proof | none
  guard (sends f B p.question i o)
  let d ← f.proof B.definition p.before p.proof
  return ⟨p.question,f.image p.before,d,f.image p.after,[o]⟩

theorem transfer (sorted : Sorted A B f) (transfer : Checked A B f)
    (p : A.Visit) {n : Nat} (accepted : p.verify n)
    {i : Nat} {bs : Bindings} {children : List Witness} (atSource : p.proof = .rule i bs children)
    {o : Site B} (available : sends f B p.question i o) :
    ∃ q, apply f B p o = some q ∧ (∃ start, ∀ k ≥ start, q.verify k) ∧
      q.question = p.question ∧ q.before = f.image p.before ∧ q.after = f.image p.after ∧
      q.sites = [o] := by
  obtain ⟨_,actual,_,start,finish⟩ := p.checked accepted
  obtain ⟨u,params,j,w,shape,placed,seen,proof⟩ :=
    occurrence (next := B.provider) (last := .presentation) transfer.rules actual
  have id := Witness.rule.inj (atSource.symm.trans shape)
  obtain rfl := id.1
  obtain ⟨whereTo,verified⟩ := Bool.and_eq_true_iff.mp available
  obtain rfl := Option.some.inj (placed.symm.trans (of_decide_eq_true whereTo))
  let q : B.Visit := ⟨p.question,f.image p.before,w,f.image p.after,[o]⟩
  have submitted : q.observed := received verified (sorted.typed start) (sorted.typed finish) seen proof
  refine ⟨q,?_,q.eventually submitted,rfl,rfl,rfl,rfl⟩
  simp [apply,atSource,available,Specification.proof,placed,seen,q]

#print axioms received
#print axioms transfer

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.HeadRule
