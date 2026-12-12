module

public import Mettapedia.Logic.TierZero.Adequacy.MicromathCitedExchange

/-! Read licensed definitions from the proof's declaration suffix. The
imported symbol frontier may be any machine word, so the omitted prefix of
opaque symbols is represented by its length. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.MicromathTransport.Indexed

open Mettapedia.Languages.Micromath Mettapedia.Languages.Micromath.ModelExtension
open Mettapedia.Logic TierZero.Scoped

abbrev expanded (base : Nat) (ds : Array DeclOp) : DeclHistory := List.replicate base .opaque ++ ds.toList

def definitionAt (base : Nat) (ds : Array DeclOp) (k : Nat) : Option Claim := do
  guard (base ≤ k)
  let .define f x y ← ds[k-base]? | none
  return definition (k+1) f x y

private theorem opaque_wf (n a : Nat) : DeclHistory.wfFrom a (List.replicate n .opaque) = true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, DeclHistory.wfFrom, DeclOp.okAt, ih]

theorem definitionAt_eq (base : Nat) (ds : Array DeclOp)
    (ok : DeclHistory.wfFrom (base+1) ds.toList = true) (k : Nat) :
    definitionAt base ds k = (expanded base ds).definedAt? k := by
  have wf : (expanded base ds).wf = true := by
    simp [expanded, DeclHistory.wf, DeclHistory.wfFrom_append, opaque_wf, ok]
  unfold DeclHistory.definedAt?
  simp only [wf, ↓reduceIte]
  by_cases lt : k < base
  · simp [definitionAt, expanded, List.getElem?_append, lt, Nat.not_le.mpr lt]
  · simp [definitionAt, expanded, List.getElem?_append, lt, Nat.le_of_not_gt lt]
    cases h : ds[k-base]? with
    | none => rfl
    | some op => cases op <;> rfl

def output (decls : Nat → Option Claim) (grants : List Claim) (r : RuleRequest) : Option Claim :=
  match r with
  | .definition k => decls k
  | _ => r.output? [] grants

theorem output_eq (H : DeclHistory) (grants : List Claim) (r : RuleRequest) :
    output H.definedAt? grants r = r.output? H grants := by cases r <;> rfl

abbrev presentationFor (resolve : RuleRequest → Option Claim) : Scoped.Theory where
  Decl := Empty
  J := Claim
  Rule := RuleRequest × Claim
  lookupLocal _ _ := none
  instanceAt _ w := if decide (resolve w.1 = some w.2) then
    some (w.1.premises.map (fun c => ([],c)), w.2) else none

def localRun (resolve : RuleRequest → Option Claim) (b : Backend) (facts : List Claim) (r : Receipt) :
    Option (List (Scoped.Sequent (presentationFor resolve))) :=
  let T := presentationFor resolve
  let judgment := fun c : Claim => (([],c) : Scoped.Sequent T)
  let g : Graph T := [(.applyRule (r.witness,r.conclusion),[],r.parents.map Kid.node)]
  let lib := facts.map judgment
  match b with
  | .dag => run (P := Scoped.presentation T) [] lib g
  | .flat =>
    let rows := Flat.install T (Flat.keysOf T g)
    run (P := Flat.machine rows) [] lib (Flat.code rows (Flat.emit T 0 g))
  | .frames => if Frames.exec (T := T) lib [[judgment r.conclusion]] (frameCall r) = some []
    then some ((facts ++ [r.conclusion]).map judgment) else none

/-- Read the physical occurrence addresses on the global array, then pass
only their ordered values to the selected existing Tier-0 evaluator. -/
def accept (resolve : RuleRequest → Option Claim) (b : Backend) (cache : Array Claim) (r : Receipt) : Option (Array Claim) := do
  let facts ← DerivationGraph.lookupPremises cache r.parents
  let _ ← localRun resolve b facts { r with parents := List.range facts.length }
  return cache.push r.conclusion

theorem accept_eq (H : DeclHistory) (grants : List Claim) (b : Backend) (cache : Array Claim) (r : Receipt) :
    accept (output H.definedAt? grants) b cache r = executeAtParents H grants b cache r := by
  rw [show output H.definedAt? grants = fun w => w.output? H grants from funext (output_eq H grants)]
  cases b <;> rfl

theorem accept_expanded (base : Nat) (ds : Array DeclOp) (grants : List Claim)
    (wf : DeclHistory.wfFrom (base+1) ds.toList = true) (b : Backend) (cache : Array Claim) (r : Receipt) :
    accept (output (definitionAt base ds) grants) b cache r =
      executeAtParents (expanded base ds) grants b cache r := by
  rw [show definitionAt base ds = (expanded base ds).definedAt? from funext (definitionAt_eq base ds wf)]
  exact accept_eq ..

def replay (resolve : RuleRequest → Option Claim) (b : Backend) (cache : Array Claim) :
    List Receipt → Option (Array Claim)
  | [] => some cache
  | r :: rs => do replay resolve b (← accept resolve b cache r) rs

theorem replay_expanded (base : Nat) (ds : Array DeclOp) (grants : List Claim)
    (wf : DeclHistory.wfFrom (base+1) ds.toList = true) (b : Backend) (cache : Array Claim) (rs : List Receipt) :
    replay (output (definitionAt base ds) grants) b cache rs =
      DerivationGraph.replayFrom (ruleWitness (expanded base ds) grants) cache rs := by
  induction rs generalizing cache with
  | nil => rfl
  | cons r rs ih =>
    simp only [replay, DerivationGraph.replayFrom, accept_expanded base ds grants wf,
      executeAtParents_eq]
    cases r.replay (ruleWitness (expanded base ds) grants) cache <;> simp [ih]

/-- The receiving check used for the native return and each presentation-to-
    presentation transport. It also checks unused rows after the root. -/
def check (base : Nat) (ds : Array DeclOp) (grants : List Claim) (b : Backend)
    (claim : Claim) (cert : Certificate) : Bool :=
  DeclHistory.wfFrom (base+1) ds.toList &&
    match replay (output (definitionAt base ds) grants) b #[] cert.1 with
    | none => false
    | some cache => decide (cache[cert.2]? = some claim)

theorem check_iff_decode (base : Nat) (ds : Array DeclOp) (grants : List Claim)
    (b : Backend) (claim : Claim) (cert : Certificate) :
    check base ds grants b claim cert = true ↔
      DeclHistory.wfFrom (base+1) ds.toList = true ∧
      Exchange.decode (expanded base ds) grants claim (Exchange.encode (expanded base ds) grants b cert) = some cert := by
  rw [Exchange.decode_encode]
  by_cases wf : DeclHistory.wfFrom (base+1) ds.toList = true
  · have same : check base ds grants b claim cert = checkCertificate (expanded base ds) grants claim cert := by
      simp only [check, wf, Bool.true_and, checkCertificate, DerivationGraph.replay, replay_expanded base ds grants wf]
      split <;> split <;> simp_all
    rw [same]
    by_cases ok : checkCertificate (expanded base ds) grants claim cert = true <;> simp [certify?, wf, ok]
  · simp [check, wf]

end Mettapedia.Logic.TierZero.Adequacy.MicromathTransport.Indexed
