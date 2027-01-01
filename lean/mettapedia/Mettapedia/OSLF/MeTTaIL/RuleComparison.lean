module

public import Mettapedia.OSLF.MeTTaIL.QueryColumns

/-!
# Comparing a scoped rule with a fixed-input calculation

Check the ordered binding supply at each premise of the rule. A query
contributes its returned fields to subsequent premises. A quantified
member stays local. The final supply must cover every explicit result
occurrence, including the kind of any collection rest.

These checks concern equality of two calculations on their common
domain. They put no restriction on the scoped reference judgment.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.ReferenceStep.RuleComparison

open Syntax Match Engine BindingSupply

def after (keys : List Slot) : Premise → List Slot
  | .relationQuery _ ps => keys ++ offered (Pattern.freeFvarNamesList ps)
  | _ => keys

abbrev Test := Frame → List Slot → Premise → Bool

def check (test : Test) (f : Frame) (keys : List Slot) : List Premise → Bool
  | [] => true
  | p :: ps => test f keys p && check test (Inputs.schematic.next f) (after keys p) ps

def accepts (test : Test) (r : RewriteRule) : Bool :=
  readsByCapture r && leftByCapture r && decide r.left.freeFvarNames.Nodup &&
    coincidentDepths (captureSites r) (Inputs.schematic.sites r) &&
    (r.bindings.isNone || covers r (r.premises.foldl after (initial r))) &&
    check test (Inputs.schematic.start r) (initial r) r.premises

variable {test : Test} {r : RewriteRule} {l : LanguageDef.Source} {env : RelationEnv}
  {i j : Inputs} {s : Pattern} {keys : List Slot} {seed final : Bindings}
  {sites : Pattern} {f : Frame} {ws : List Witness}

theorem reads (h : accepts test r) : readsByCapture r ∧ leftByCapture r := by
  simp only [accepts,Bool.and_eq_true] at h
  exact h.1.1.1.1

def location : Inputs → Pattern → Frame → Frame
  | .literal,s,_ => ⟨s,none,0⟩
  | .schematic,_,f => f

theorem start (m : Inputs) :
    m.start r = location m (captureSites r) (Inputs.schematic.start r) := by cases m <;> rfl

theorem next (m : Inputs) :
    m.next (location m sites f) = location m sites (Inputs.schematic.next f) := by cases m <;> rfl

theorem matchAt (ok : accepts test r) (s : Pattern) (i : Inputs) :
    i.matchLeft r s = matchPattern r.left s := by
  have plain := (reads ok).2
  have linear := (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1).1).2
  exact (MatchedOccurrences.identical (.inr plain) (.inr (of_decide_eq_true linear)) i).trans
    (matchRule_eq_matchPattern plain s)

theorem reduct (ok : accepts test r) (i j : Inputs)
    (held : Satisfies final (r.premises.foldl after (initial r))) :
    ruleReduct? r final i = ruleReduct? r final j := by
  have byCapture := (reads ok).1
  simp only [accepts,Bool.and_eq_true,Bool.or_eq_true,Option.isNone_iff_eq_none] at ok
  have total : Fixed.CompleteRight r final := by
    intro spec h
    rcases ok.1.2 with bare | enough
    · rw [bare] at h; contradiction
    exact ⟨by simp [computedResult,byCapture],fun _ => held.outputs enough⟩
  have equal := Fixed.reduct (sameDepths ok.1.1.2) total
  cases i <;> cases j <;> simp only [equal]

/-- Prove local agreement from the actual execution of the premise list.
The output assignment only has to be covered on successful derivations. -/
theorem agreement (ok : accepts test r)
    (transfer : ∀ {a b : Bindings} {proofs : List Witness},
      Satisfies a (initial r) →
      check test (Inputs.schematic.start r) (initial r) r.premises →
      i.PremisesValid env l (i.start r) a r.premises proofs b →
      j.PremisesValid env l (j.start r) a r.premises proofs b ∧
        Satisfies b (r.premises.foldl after (initial r))) :
    LinearCongruence.LocalAgreement env l r s i j := by
  intro a b proofs hit valid
  rw [matchAt ok] at hit
  obtain ⟨answer,held⟩ := transfer (matched hit) (Bool.and_eq_true_iff.mp ok).2 valid
  exact ⟨by rwa [matchAt ok],answer,reduct ok i j held⟩

def query (f : Frame) (_ : List Slot) : Premise → Bool
  | .relationQuery n ps => QueryColumns.check f n ps
  | _ => false

/-- A guard has no supplied or returned columns. -/
def guard : Premise → Bool
  | .relationQuery _ [] => true
  | _ => false

theorem observe {n : String} {ps : List Pattern} {b : Bindings} (m : Inputs)
    (ok : QueryColumns.check f n ps) (service : ps = [] ∨ RootQueries.Echoes env) :
    b ∈ Guard.observe (m.scope (location m sites f)) env l seed (.relationQuery n ps) ↔
      b ∈ relationQueryStep env l seed n ps := by
  cases m with
  | literal => rfl
  | schematic => exact QueryColumns.compare ok service

theorem queryTransfer {n : String} {ps : List Pattern} {b : Bindings} {w : Witness}
    (ok : QueryColumns.check f n ps) (service : ps = [] ∨ RootQueries.Echoes env)
    (held : Satisfies seed keys)
    (valid : i.PremiseValid env l (location i sites f) seed (.relationQuery n ps) w b) :
    j.PremiseValid env l (location j sites f) seed (.relationQuery n ps) w b ∧
      Satisfies b (after keys (.relationQuery n ps)) := by
  cases valid with
  | step ends => cases ends
  | base kind value =>
    have reply := (observe i ok service).mp value
    exact ⟨.base kind ((observe j ok service).mpr reply),QueryColumns.supplied held ok reply⟩

theorem queries {ps : List Premise}
    (law : ps.all guard ∨ RootQueries.Echoes env) (held : Satisfies seed keys)
    (ok : check query f keys ps)
    (valid : i.PremisesValid env l (location i sites f) seed ps ws final) :
    j.PremisesValid env l (location j sites f) seed ps ws final ∧
      Satisfies final (ps.foldl after keys) := by
  induction ps generalizing f seed keys ws with
  | nil => cases valid; exact ⟨.nil _,held⟩
  | cons p ps ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    cases p <;> try cases head
    rename_i n args
    cases valid with
    | cons h more =>
      have provided : args = [] ∨ RootQueries.Echoes env := by
        apply law.imp_left
        intro no
        have first := (Bool.and_eq_true_iff.mp no).1
        cases args <;> first | rfl | cases first
      obtain ⟨reply,now⟩ := queryTransfer (j := j) head provided held h
      rw [next] at more
      obtain ⟨rest,done⟩ :=
        ih (law.imp_left fun all => (Bool.and_eq_true_iff.mp all).2) now tail more
      exact ⟨.cons reply (by rw [next]; exact rest),done⟩

theorem reading (ok : ∀ r ∈ l.rewrites, accepts query r ∧ (r.premises.all guard ∨ RootQueries.Echoes env))
    (s : Pattern) : LocalReading env l s := by
  intro r m i j
  obtain ⟨h,law⟩ := ok r m
  apply agreement h
  intro a b proofs held ready ps
  rw [start] at ps ⊢
  exact queries law held ready ps

#print axioms reading

end Mettapedia.OSLF.MeTTaIL.ReferenceStep.RuleComparison
