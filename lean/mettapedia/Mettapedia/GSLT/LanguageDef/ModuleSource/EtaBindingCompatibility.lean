module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.EtaBindingStability

/-! # Conservative recovery of stale raw eta addresses

The existing row operation is authoritative for every accepted input.
Following a binding-address refusal, a candidate must originate at a
validated raw declaration, survive the actual endpoint spelling, and
reconstruct exactly the independent lexical reading. Conflicting explicit
and inferred dependency readings keep the original diagnostic.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.LanguageDef.ModuleSource.EtaOccurrenceAddresses
open Mettapedia.OSLF.MeTTaIL
open Syntax CaptureBindingSpec RuleBinding CoreReduction

def addressFailure (row : RewriteRule) : Failure → Bool
  | .notAdmitted n | .misdeclared n => n == row.name
  | _ => false

/-- Only sort inference may have changed the variable context between the
two supplied stages. An additional change to sides, premises or binding
metadata needs its own proved address transport. -/
def carriesEta (l : LanguageDef.Source) (raw typed : RewriteRule) : Bool :=
  let eta := etaLongRule l raw
  typed.name == raw.name && typed.bindings == raw.bindings && typed.premises == eta.premises &&
    typed.left == eta.left && typed.right == eta.right

def agreedRecovery? (l : LanguageDef.Source) (raw : RewriteRule) (grammar : LanguageDef.Source)
    (sigs : List LogicRelationDecl) (typed : RewriteRule) : Option RewriteRule := do
  let d ← raw.bindings
  guard (carriesEta l raw typed && admittedFor raw d && dependencySortsDeclared l d)
  let bare := {typed with bindings := none}
  let choice ← namedTransport? l raw d grammar sigs bare
  return {typed with bindings := choice}

/-- A comparison with the existing public operation. The production reader
can be evaluated independently on each of the same inputs. -/
def compareRead (l : LanguageDef.Source) (raw : RewriteRule) (grammar : LanguageDef.Source)
    (sigs : List LogicRelationDecl) (typed : RewriteRule) : Except Failure RewriteRule :=
  match CheckedBindingRead.rewrite sigs grammar typed with
  | .ok accepted => .ok accepted
  | .error why => if addressFailure typed why then
      (agreedRecovery? l raw grammar sigs typed).elim (.error why) Except.ok else .error why

theorem preserves_accepted {grammar : LanguageDef.Source} {sigs : List LogicRelationDecl} {typed accepted : RewriteRule}
    (l : LanguageDef.Source) (raw : RewriteRule) (old : CheckedBindingRead.rewrite sigs grammar typed = .ok accepted) :
    compareRead l raw grammar sigs typed = .ok accepted := by simp [compareRead,old]

theorem preserves_other_errors {grammar : LanguageDef.Source} {sigs : List LogicRelationDecl} {typed : RewriteRule} {why : Failure}
    (l : LanguageDef.Source) (raw : RewriteRule) (old : CheckedBindingRead.rewrite sigs grammar typed = .error why)
    (notAddress : addressFailure typed why = false) : compareRead l raw grammar sigs typed = .error why := by
  simp [compareRead,old,notAddress]

private theorem named_iff (l : LanguageDef.Source) (raw : RewriteRule) (d : RuleBindingSpec) (grammar : LanguageDef.Source)
    (sigs : List LogicRelationDecl) (typed : RewriteRule) (chosen : Option RuleBindingSpec) :
    let bare := {typed with bindings := none}
    namedTransport? l raw d grammar sigs bare = some chosen ↔
      CheckedBindingRead.alreadySpecified bare = false ∧ ∃ moved core, relocateSpec? l raw d = some moved ∧
        CheckedBindingRead.namedRow .rewrite sigs grammar bare = .ok core ∧ core.bindings = some moved ∧
        CheckedBindingRead.valid grammar core core.bindings = true ∧
        CheckedBindingRead.valid grammar bare (canonicalDeclaration core) = true ∧ canonicalDeclaration core = chosen := by
  dsimp only
  let bare := {typed with bindings := none}
  change namedTransport? l raw d grammar sigs bare = some chosen ↔ _
  constructor
  · intro test
    unfold namedTransport? at test
    split at test
    · rename_i moved core missing needs source read
      split at test
      · rename_i ok
        obtain rfl := Option.some.inj test
        obtain ⟨⟨agree,coreOk⟩,good⟩ := (by simpa only [Bool.and_eq_true,beq_iff_eq] using ok :
          (core.bindings = some moved ∧ _) ∧ _)
        exact ⟨needs,moved,core,source,read,agree,coreOk,good,rfl⟩
      · contradiction
    · contradiction
  · rintro ⟨needs,moved,core,source,read,agree,coreOk,valid,rfl⟩
    change CheckedBindingRead.alreadySpecified bare = false at needs
    change CheckedBindingRead.namedRow .rewrite sigs grammar bare = .ok core at read
    change CheckedBindingRead.valid grammar bare (canonicalDeclaration core) = true at valid
    have coreValid : CheckedBindingRead.valid grammar core (some moved) = true := agree ▸ coreOk
    simp [namedTransport?,show bare.bindings = none from rfl,needs,source,read,valid,agree,coreValid]

/-- A raw annotation is recoverable exactly when both stages retain its
spelling and the independent named reconstruction validates the transported
dependencies and occurrence arguments. -/
theorem recovery_iff (l : LanguageDef.Source) (raw : RewriteRule) (grammar : LanguageDef.Source) (sigs : List LogicRelationDecl)
    (typed output : RewriteRule) :
    let bare := {typed with bindings := none}
    agreedRecovery? l raw grammar sigs typed = some output ↔
      ∃ old moved core, raw.bindings = some old ∧ carriesEta l raw typed = true ∧ admittedFor raw old = true ∧
        dependencySortsDeclared l old = true ∧ CheckedBindingRead.alreadySpecified bare = false ∧
        relocateSpec? l raw old = some moved ∧ CheckedBindingRead.namedRow .rewrite sigs grammar bare = .ok core ∧
        core.bindings = some moved ∧ CheckedBindingRead.valid grammar core core.bindings = true ∧
        CheckedBindingRead.valid grammar bare (canonicalDeclaration core) = true ∧ output = {typed with bindings := canonicalDeclaration core} := by
  dsimp only
  let bare := {typed with bindings := none}
  constructor
  · intro recovered
    cases old : raw.bindings with
    | none => simp [agreedRecovery?,old] at recovered
    | some d =>
      by_cases good : (carriesEta l raw typed && admittedFor raw d && dependencySortsDeclared l d) = true
      · change (do let d ← raw.bindings; guard _; let c ← namedTransport? l raw d grammar sigs bare; pure {typed with bindings := c}) = some output at recovered
        simp only [old,good,guard,↓reduceIte,pure,bind,Option.bind] at recovered
        cases cmp : namedTransport? l raw d grammar sigs bare with
        | none => simp [cmp] at recovered
        | some chosen =>
          obtain rfl : output = {typed with bindings := chosen} := by simpa [cmp,eq_comm] using recovered
          obtain ⟨needs,mv,core,move,read,agree,coreOk,fits,rfl⟩ := (named_iff l raw d grammar sigs typed chosen).mp cmp
          obtain ⟨⟨shape,admitted⟩,types⟩ := (by simpa only [Bool.and_eq_true] using good : (_ ∧ _) ∧ _)
          exact ⟨d,mv,core,rfl,shape,admitted,types,needs,move,read,agree,coreOk,fits,rfl⟩
      · simp only [Bool.and_eq_true] at good
        simp [agreedRecovery?,old,guard,good] at recovered
  · rintro ⟨d,mv,core,old,shape,admitted,types,needs,move,read,agree,coreOk,fits,rfl⟩
    have cmp := (named_iff l raw d grammar sigs typed (canonicalDeclaration core)).mpr
      ⟨needs,mv,core,move,read,agree,coreOk,fits,rfl⟩
    simp [agreedRecovery?,old,shape,admitted,types,cmp,guard]

/-- Every newly accepted row is literally the old reader's result at
the unannotated source spelling. Reinstalling the recovered canonical
annotation returns that same row. -/
theorem recovered_reading {l grammar : LanguageDef.Source} {raw typed out : RewriteRule} {sigs : List LogicRelationDecl}
    {why : Failure} (failed : CheckedBindingRead.rewrite sigs grammar typed = .error why)
    (accepted : compareRead l raw grammar sigs typed = .ok out) :
    addressFailure typed why = true ∧ agreedRecovery? l raw grammar sigs typed = some out ∧
      CheckedBindingRead.rewrite sigs grammar {typed with bindings := none} = .ok out ∧
      CheckedBindingRead.rewrite sigs grammar out = .ok out := by
  unfold compareRead at accepted
  rw [failed] at accepted
  change (if addressFailure typed why then (agreedRecovery? l raw grammar sigs typed).elim (.error why) Except.ok else .error why) = .ok out at accepted
  split at accepted
  · rename_i eligible
    cases got : agreedRecovery? l raw grammar sigs typed with
    | none => simp [got] at accepted
    | some v =>
      obtain rfl : v = out := by simpa [got] using accepted
      obtain ⟨d,_,core,_,_,_,_,needs,_,read,agrees,coreOk,fits,rfl⟩ := (recovery_iff ..).mp got
      obtain ⟨eq,bare⟩ := named_agreement grammar sigs {typed with bindings := none} core rfl needs read agrees coreOk fits
      exact ⟨eligible,rfl,bare,eq.trans bare⟩
  · contradiction

#print axioms recovery_iff
#print axioms recovered_reading
end Mettapedia.GSLT.LanguageDef.ModuleSource.EtaOccurrenceAddresses
