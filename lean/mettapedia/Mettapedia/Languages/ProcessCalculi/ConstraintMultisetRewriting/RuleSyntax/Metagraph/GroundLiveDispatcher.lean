module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleRouteAdmission
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.FixedRuleReflection

/-! # One executable addressed-rule dispatcher on the closed structural frame
The caller names the code occurrence and supplies candidate selections.
This function reads, decodes and validates them; a rejected call publishes
nothing. It is not a search heuristic. The relational fixed-program theorem
also applies to other frame actions without pretending their solvers are
decidable by this particular checker. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GroundLiveDispatcher
open Publication RulePositions RuleDomains RuleData RuleDispatch LiveRuleDispatch RuleDomains.ClosedValues
open GroundRuleAdmission (Ext)
variable {C O : Type} [DecidableEq C] [DecidableEq O]

structure Request (O : Type) where
  selection : Selection (Slot O)
  seen : List (Finset (Slot O)) := []
  captures : List Captured := []

def proposal (s : State T O) (c : Clause Unit) (r : Request O) : Proposal Ext O s.frame c.core.locals :=
  ⟨PUnit.unit,(),r.selection,r.seen,r.captures⟩

omit [DecidableEq O] in
private theorem all_choices (s : State T O) (c : Clause Unit) (p : Proposal Ext O s.frame c.core.locals) :
    proposal s c ⟨p.selection,p.seen,p.captures⟩ = p := by
  obtain ⟨⟨⟩,⟨⟩,_,_,_⟩ := p; rfl

private theorem stable {P : Program T} (s : State T O) (m : Policy) (f : Firing (Slot O) Ext P s.frame)
    (yes : f.Admits ground (expose m s)) : stableSelection ground s m f := by
  intro o p member
  have inside : Slot.site (o,p) ∈ (expose m s).present := by
    rcases List.mem_append.mp member with ht|hr
    · exact yes.2.1.taken_subset (List.mem_toFinset.mpr ht)
    · exact yes.2.1.kept_subset (List.mem_toFinset.mpr hr)
  have ex := ((site_iff m s o p).mp inside).2
  change probe m (s.label o) p = some ((probe m (s.label o) p).getD (.leaf []))
  cases h : probe m (s.label o) p <;> simp_all

def allowed (m : Policy) (sym : Option SymbolCodec) (s : State T O) (c : Clause Unit) (r : Request O) : Bool :=
  RuleRouteAdmission.checked m sym s r.selection c r.captures &&
    GroundRuleAdmission.accepts (expose m s) (detached c (proposal s c r))

theorem allowed_exact (m : Policy) (sym : Option SymbolCodec) (s : State T O) (c : Clause Unit) (r : Request O) :
    allowed m sym s c r = true ↔ Admitted ground m sym s c (proposal s c r) := by
  simp only [allowed,Bool.and_eq_true,RuleRouteAdmission.checked_exact,GroundRuleAdmission.accepts_exact]
  constructor
  · rintro ⟨checked,can⟩
    exact ⟨checked,fun _ _ => ⟨rfl,fun _ _ => rfl⟩,can,stable s m _ can⟩
  · rintro ⟨checked,_,can,_⟩; exact ⟨checked,can⟩

def issueClause? (m : Policy) (sym : Option SymbolCodec) (can : Write O → Bool) (s : State T O)
    (c : Clause Unit) (r : Request O) : Option (State T O) :=
  if allowed m sym s c r then issue? ground m can s c (proposal s c r) else none

theorem clause_exact (m : Policy) (sym : Option SymbolCodec) (can : Write O → Bool) (s t : State T O) (c : Clause Unit) :
    (∃ r, issueClause? m sym can s c r = some t) ↔ Contract (E := Ext) ground m sym can s t c := by
  constructor
  · rintro ⟨r,ok⟩; unfold issueClause? at ok; split at ok
    · exact ⟨_,(allowed_exact ..).mp ‹_›,ok⟩
    · contradiction
  · rintro ⟨p,admitted,issued⟩
    let r : Request O := ⟨p.selection,p.seen,p.captures⟩
    have same : proposal s c r = p := all_choices ..
    have valid := (allowed_exact m sym s c r).mpr (same ▸ admitted)
    exact ⟨r,by simp [issueClause?,valid,same,issued]⟩

def run? (bank : Store C) (access : Address C → Bool) (site : Address C) (m : Policy) (sym : Option SymbolCodec)
    (can : Write O → Bool) (s : State T O) (r : Request O) : Option (State T O) :=
  (read? unit bank access site).bind (fun c => issueClause? m sym can s c r)

theorem run_exact (bank : Store C) (access : Address C → Bool) (site : Address C) (m : Policy) (sym : Option SymbolCodec)
    (can : Write O → Bool) (s t : State T O) :
    (∃ r, run? bank access site m sym can s r = some t) ↔ At (E := Ext) ground unit bank access site m sym can s t := by
  cases h : read? unit bank access site with
  | none => simp [run?,At,h]
  | some c => simpa [run?,At,h] using clause_exact m sym can s t c

theorem kernel_exact (bank : Store C) (access : Address C → Bool) (sites : List (Address C)) (m : Policy)
    (sym : Option SymbolCodec) (can : Write O → Bool) (s t : State T O) :
    (∃ a ∈ sites, ∃ r, run? bank access a m sym can s r = some t) ↔
      Fires (E := Ext) (.parts m (displayed unit sym bank access sites)) ground s t can := by
  rw [← live_step]; simp only [run_exact]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GroundLiveDispatcher
