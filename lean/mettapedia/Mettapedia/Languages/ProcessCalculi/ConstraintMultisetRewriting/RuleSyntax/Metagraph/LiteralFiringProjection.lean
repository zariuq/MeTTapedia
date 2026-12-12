module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionPublication
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AddressedConfluenceCheck

/-! # Exact data projection of a ground one-take/one-replacement program
The pure local step and the actual addressed firing agree on the selected
part and the updated store. The firing also records a matching equation;
none of the confluence conclusions identify ordered equation histories. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiteralFiringProjection
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open RulePositions Publication RuleDomains ClosedValues
open AddressedCriticalPairs (Map choices choices_exact)

def program (rs : List AddressedCriticalPairs.Rule) : Rules Unit :=
  {clauses := {c | ∃ r ∈ rs, c = CollectionPublication.clause r.1 r.2}}

private theorem ticket {O : Type} [DecidableEq O] (sel : Selection (Slot O))
    (tk : sel.taken.length = 1) (rd : sel.read.length = 0) (mk : sel.made.length = 1)
    (placed_ : placed sel.taken [.atTake 0] sel.made = true) :
    ∃ a : Address O, sel = ⟨[.site a],[],[.output a]⟩ := by
  obtain ⟨t,r,u⟩ := sel
  obtain rfl : r = [] := List.length_eq_zero_iff.mp rd
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp tk
  obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp mk
  cases y with
  | site a => simp [placed] at placed_
  | output a => simp [placed] at placed_; exact ⟨a,by simp [placed_]⟩

theorem exact_firing {O : Type} [DecidableEq O] (s : Store O) (k : EquationStore Tree)
    (mu : Map) (rs : List AddressedCriticalPairs.Rule) (auth : Write O → Bool) (out : State T O)
    (valid : ground.Models (a := ()) (b := ()) () k) :
    Fires (E := CollectionPublication.E) (.parts (replacementMap mu) (program rs)) ground ⟨(),k,s.live,s.label⟩ out auth ↔
      ∃ (o : O) (p : Path) (r : AddressedCriticalPairs.Rule) (v : Tree),
        o ∈ s.live ∧ (p,r,v) ∈ choices mu rs (s.label o) ∧ auth (.put (o,p) r.2) = true ∧
        out = ⟨(),k++[(r.1,r.1)],s.live,Function.update s.label o v⟩ := by
  constructor
  · rintro ⟨f,c,cs,es,target,member,spec,_,_,loc,adm,_,writes,stage_,rfl⟩
    obtain ⟨r,rule,rfl⟩ := member
    have body : f.rule = (CollectionPublication.clause r.1 r.2).core := by
      simpa [CollectionPublication.clause,Clause.specialize] using spec
    have takes : f.rule.body.take = [r.1] := by rw [body]; rfl
    have reads : f.rule.body.read = [] := by rw [body]; rfl
    have makes : f.rule.body.produce = [r.2] := by rw [body]; rfl
    have tells : f.rule.body.tell = [] := by rw [body]; rfl
    obtain ⟨_,_,_,tk,rd,mk,_⟩ := adm.1
    rw [takes] at tk; rw [reads] at rd; rw [makes] at mk
    have ⟨⟨o,p⟩,sel⟩ := ticket f.selection tk.symm rd.symm mk.symm loc
    have enabled := (RootCommit.validate_iff ..).mpr adm.2.1
    simp [RootCommit.validate,sel] at enabled
    have atSite := (site_iff (replacementMap mu) ⟨(),k,s.live,s.label⟩ o p).mp enabled.1
    obtain ⟨seen,read⟩ := Option.isSome_iff_exists.mp atSite.2
    change probe (replacementMap mu) (s.label o) p = some seen at read
    have info : f.information ground (expose (replacementMap mu) ⟨(),k,s.live,s.label⟩) = k++[(r.1,seen)] := by
      simp [Firing.information,Firing.matching,Firing.opened,Firing.row,RuleInstance.map,takes,reads,tells,sel,
        Interface.Frames.applyStore,ground,expose,read]
    obtain ⟨_,_,model⟩ := adm.2.2.1
    rw [info] at model
    have same : r.1 = seen := model (r.1,seen) (by simp)
    rw [← same] at info read
    have actual : es = [.put (o,p) r.2] := by
      simpa [writes?,Firing.opened,RuleInstance.map,ground,makes,sel,
        takeWrite,makeWrite] using writes.symm
    subst es
    change stage auth s [.put (o,p) r.2] = some target at stage_
    cases (batch_exact ..).mp stage_ with
    | cons grant change tail =>
      cases tail
      cases change with
      | put live edit =>
        exact ⟨o,p,r,_,live,(choices_exact ..).mpr ⟨rule,read,edit⟩,grant,by simp [info]⟩
  · rintro ⟨o,p,r,v,live,pick,grant,rfl⟩
    obtain ⟨member,read,edit⟩ := (choices_exact ..).mp pick
    exact CollectionPublication.putLiteral s k auth (replacementMap mu) (program rs) r.1 r.2 ⟨r,member,rfl⟩ (o,p) v valid
      live read edit grant

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiteralFiringProjection
