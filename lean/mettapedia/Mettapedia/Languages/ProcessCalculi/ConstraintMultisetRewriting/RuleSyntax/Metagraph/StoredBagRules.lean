module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionWire
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransferFiring
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GroundBagConfluence

/-! # A stored rule as a live addressed read
The interpreted class here is finite, literal take/make rules on one bag.
The stored rule is a reversible piece of Pattern data. The fixed program
below is independent of which rules are stored. It may read a rule inside
one atom and replace a collection inside another (or a different port of
the same atom). Code-shaped data do nothing in the absence of a firing. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.StoredBagRules
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (wire)
open CollectionMembers Publication RuleDomains RulePositions
open RuleDomains.ClosedValues (ground)

abbrev RuleData := GroundBagConfluence.Rule Pattern
def bag (xs : List Pattern) : Pattern := .collection .hashBag xs none
def encode (r : RuleData) := Pattern.apply "bag-rule" [bag r.1,bag r.2]
def decode : Pattern → Option RuleData
  | .apply "bag-rule" [.collection .hashBag xs none,.collection .hashBag ys none] => some (xs,ys)
  | _ => none

theorem decode_exact (p : Pattern) (r : RuleData) : decode p = some r ↔ p = encode r := by
  constructor
  · intro h; unfold decode at h; split at h
    · cases h; rfl
    · contradiction
  · rintro rfl; rfl

def evaluate : Pattern → Pattern → List Pattern
  | code_,.collection .hashBag xs none => match decode code_ with
    | none => []
    | some (take,make_) => (search take.length xs).filterMap fun (vs,rest) =>
      if vs = take then some (bag (make_ ++ rest)) else none
  | _,_ => []

theorem execution_exact (p : Pattern) (xs : List Pattern) (out : Pattern) :
    out ∈ evaluate p (bag xs) ↔ ∃ (r : RuleData) (rest : List Pattern),
      p = encode r ∧ (r.1,rest) ∈ search r.1.length xs ∧ out = bag (r.2 ++ rest) := by
  cases h : decode p with
  | none =>
    simp only [evaluate,bag,h,List.not_mem_nil]
    constructor
    · exact False.elim
    rintro ⟨r,_,written,_,_⟩; rw [(decode_exact ..).mpr written] at h; cases h
  | some r =>
    rcases r with ⟨take,make_⟩
    have written := (decode_exact ..).mp h
    constructor
    · intro yes
      simp only [evaluate,bag,h] at yes
      obtain ⟨⟨vs,rest⟩,legal,pub⟩ := List.mem_filterMap.mp yes
      split at pub
      · rename_i same; change vs = take at same; subst vs
        exact ⟨_,rest,written,legal,(Option.some.inj pub).symm⟩
      · cases pub
    · rintro ⟨⟨lhs,rhs⟩,rest,printed,legal,rfl⟩
      have eq := Option.some.inj (h.symm.trans ((decode_exact ..).mpr printed))
      cases eq
      simp only [evaluate,bag,h,List.mem_filterMap]
      exact ⟨(take,rest),legal,by simp⟩

/-- Fixed literal programs and their reflected images have exactly the
same bag transitions, including untouched resources. This compares to the
independent additive ground-bag step, not the evaluator's own definition. -/
theorem fixed_program (rs : List RuleData) (xs : List Pattern) (out : Multiset Pattern) :
    (∃ (p : Pattern) (ys : List Pattern), p ∈ rs.map encode ∧ bag ys ∈ evaluate p (bag xs) ∧ (ys : Multiset Pattern) = out) ↔
      GroundBagConfluence.Step rs (xs : Multiset Pattern) out := by
  rw [GroundBagConfluence.step_choices]
  constructor
  · rintro ⟨p,ys,stored,hit,rfl⟩
    obtain ⟨r,rest,written,selected,pub⟩ := (execution_exact ..).mp hit
    obtain ⟨r',mem,eq⟩ := List.mem_map.mp stored
    have same := Option.some.inj (((decode_exact ..).mpr eq.symm).symm.trans ((decode_exact ..).mpr written)); subst r'
    have seq : ys = r.2 ++ rest := by cases pub; rfl
    exact ⟨r,mem,(rest : Multiset Pattern),List.mem_map_of_mem (f := observe) selected,by rw [seq]; rfl⟩
  · rintro ⟨r,member,rest,selected,rfl⟩
    obtain ⟨⟨vs,rest'⟩,hit,eq⟩ := List.mem_map.mp selected
    change (vs,(rest' : Multiset Pattern)) = (r.1,rest) at eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨_,r.2++rest',List.mem_map_of_mem member,(execution_exact ..).mpr ⟨r,rest',rfl,hit,rfl⟩,rfl⟩

def universal : Rules Unit := {clauses := {c | ∃ p a b, b ∈ evaluate p a ∧ c = ScopedTransferFiring.clause (wire p) (wire a) (wire b)}}

/-- Widen only the permitted clause inventory. The witness, opening,
capture interpretation, selections and physical writes are unchanged. -/
theorem allows_more {Obj O : Type} [DecidableEq O] {H : Obj → Obj → Type} {E : Extensions H}
    (X : Interface.Frames (@Values Obj) H) (m : Policy) (l r : Rules Obj) (s t : State (@Values Obj) O)
    (can : Write O → Bool) (inc : l.clauses ⊆ r.clauses) (symbols : l.symbols = r.symbols)
    (go : Fires (E := E) (.parts m l) X s t can) : Fires (E := E) (.parts m r) X s t can := by
  obtain ⟨f,c,cs,edits,out,mem,eq,checked,h⟩ := go
  let g : Firing (Slot O) E (rulesOf r) s.frame := { f with occurrence := ⟨⟨(c, cs), inc mem⟩, eq.symm⟩ }
  exact ⟨g,c,cs,edits,out,inc mem,eq,symbols ▸ checked,h⟩

theorem publish {O : Type} [DecidableEq O] (s : Store O) (src dst : Address O) (code_ input output : Pattern)
    (updated : Mettapedia.Algorithms.Compression.FramedTree.Tree) (k) (m : Policy) (can : Write O → Bool)
    (known : ground.Models (a := ()) (b := ()) () k) (sLive : src.1 ∈ s.live) (dLive : dst.1 ∈ s.live)
    (diff : src ≠ dst) (codeHere : probe m (s.label src.1) src.2 = some (wire code_))
    (dataHere : probe m (s.label dst.1) dst.2 = some (wire input)) (legal : output ∈ evaluate code_ input)
    (put : Edit (s.label dst.1) dst.2 (wire output) updated) (grant : can (.put dst (wire output)) = true) :
    Fires (E := Extensions.identity.{0,0,0,0} ground) (.parts m universal) ground
      ⟨(),k,s.live,s.label⟩ ⟨(),k ++ [(wire input,wire input),(wire code_,wire code_)],s.live,Function.update s.label dst.1 updated⟩ can := by
  have work := ScopedTransferFiring.publish s src dst _ _ _ updated m k can known sLive dLive diff codeHere dataHere put grant
  apply allows_more ground m (ScopedTransferFiring.code (wire code_) (wire input) (wire output)) universal _ _ _ _ rfl work
  intro clause member
  exact ⟨code_,input,output,legal,member⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.StoredBagRules
