module

public import Mettapedia.Validation.GSLT.InferenceOperands

/-!
# Locating the same inferences in two presentations

One equation may issue several inferences at a single declaration
position. An ordinal from another presentation is usable only after
matching the statements. Compare both endpoints, all the indices,
premises and scopes. Keep the written rules on both sides.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.InferenceReceipt

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FormationLaws
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.MeTTaIL Syntax
open LbnfDecode (Decode)
open Mettapedia.Languages.MeTTa.PLeaTTa.Source (Atom Runtime.parseProgram)

open Judgments (Call Inference Declaration)

def signature : Atom → Decode Declaration
  | .expr [.sym "mode",label,.expr (.sym "in" :: ins),.expr (.sym "out" :: outs),
        .expr (.sym "sorts" :: sorts)] => do
    let types ← sorts.mapM typeOf
    unless ins ++ outs == (List.range types.length).map (fun i => Atom.var s!"p{i}") do
      throw "expected judgment fields in declaration order"
    return ⟨← name label,types.take ins.length,types.drop ins.length,.ordinary⟩
  | _ => throw "expected an ordinary judgment declaration"

def termKey (scope : Scope) (x : Pattern) :=
  (CoreReduction.resolve (scope.map some) x).eraseBinderMetadata

def callKey (scope : Scope) (c : Call) : Call :=
  {c with args := c.args.map (termKey scope)}

def premiseKey (scope : Scope) : Judgments.Premise → Judgments.Premise
  | .fresh x a body => .fresh "" a (body.map (premiseKey (x :: scope)))
  | .assuming h body => .assuming (callKey scope h) (body.map (premiseKey scope))
  | .call c => .call (callKey scope c)
  | .proving k a b x y => .proving k a b (termKey scope x) (termKey scope y)

def key (r : Inference) : Inference :=
  {r with premises := r.premises.map (premiseKey []),conclusion := callKey [] r.conclusion}

def marked : Atom → Decode Bool
  | .sym _ => return false
  | .gnd (.str _) => return true
  | _ => throw "an inference needs a label"

variable (p : Program)

abbrev Clause := Bool × Inference

def statement : Atom → Decode Clause
  | .expr (.sym "infer" :: label :: args) => do
    let head :: .sym "---" :: ps := args.reverse | throw "missing inference conclusion"
    let (fields,conditions) ← match ps.reverse with
      | .expr (x@(.expr _) :: xs) :: body => do
        pure (← (x :: xs).mapM typed,body)
      | raw => pure ([],raw)
    return (← marked label,⟨← name label,fields,← premises p conditions,← call p head⟩)
  | _ => throw "expected an inference"

def declarations : Decode (List Clause) := do
  let src := p.input.family.source
  let laws := (presented src.name (authoredNames src.value)).equations
  let conversions ← p.conversions.mapM fun row => do
    let some header := laws[row.position]? | throw "unknown equation ordinal"
    return (true,{row.inference with name := header.name})
  return p.original.map (false,·) ++ conversions

abbrev Slot := Fin p.inferences.length

def assumptions : Judgments.Premise → List String
  | .fresh _ _ body => body.flatMap assumptions
  | .assuming h body => h.head :: body.flatMap assumptions
  | _ => []

def family : Atom → Decode String
  | .expr [.sym "family",label,head] => do
    let j ← name head
    unless (← name label) = j do throw "the given hypothesis belongs to a different predicate"
    return j
  | _ => throw "malformed assumption family"

def matchesAt (source : List Clause) (r : Clause) (i : Slot p) :=
  source[i.val]?.any fun c => c.1 == r.1 && key c.2 == key r.2

/-- The receiving order is a permutation of the exact source table.
A repeated label is resolved by the entire scoped inference. -/
structure Order where
  source : List Clause
  emitted : List Clause
  families : List String
  slots : List (Slot p)
  origin : declarations p = .ok source
  permutation : slots.Perm (List.finRange p.inferences.length)
  reads : List.Forall₂ (fun r i => matchesAt p source r i = true) emitted slots

def locate (source : List Clause) (r : Clause) : Decode (Slot p) := do
  let [i] := (List.finRange p.inferences.length).filter (matchesAt p source r)
    | throw s!"no unique reading at {r.2.name}"
  return i

theorem located {source : List Clause} {r : Clause} {i : Slot p}
    (read : locate p source r = .ok i) : matchesAt p source r i := by
  unfold locate at read
  split at read
  · rename_i j order
    cases read
    have mem : i ∈ (List.finRange p.inferences.length).filter (matchesAt p source r) := by
      rw [order]; exact List.mem_cons_self
    exact (List.mem_filter.mp mem).2
  · contradiction

def align (raw : List Atom) : Decode (Order p) := do
  let modes ← (raw.filter (·.head? == some (.sym "mode"))).mapM signature
  unless modes = p.declarations do throw "the judgment telescope differs"
  let families ← (raw.filter (·.head? == some (.sym "family"))).mapM family
  let hs := (p.inferences.flatMap (fun r => r.premises.flatMap assumptions)).eraseDups
  unless families.Perm hs do throw "the hypothesis families differ"
  let rs ← (raw.filter (·.head? == some (.sym "infer"))).mapM (statement p)
  match read : declarations p with
  | .error msg => throw msg
  | .ok ds =>
    match found : rs.mapM (locate p ds) with
    | .error msg => throw msg
    | .ok is =>
      if perm : is.Perm (List.finRange p.inferences.length) then
        have linked := Mettapedia.Data.List.mapM_success_forall₂ _ _ _ found
        return ⟨ds,rs,families,is,read,perm,linked.imp fun _ _ h => located p h⟩
      else throw "an inference occurrence was repeated or lost"

/-- Recover the checked statement at each supplied ordinal. -/
theorem Order.at_slot (o : Order p) {i : Nat} {r : Clause}
    (hit : o.emitted[i]? = some r) :
    ∃ k c, o.slots[i]? = some k ∧ o.source[k.val]? = some c ∧
      c.1 = r.1 ∧ key c.2 = key r.2 := by
  obtain ⟨hi,eq⟩ := List.getElem?_eq_some_iff.mp hit
  have bound : i < o.slots.length := o.reads.length_eq ▸ hi
  have result := o.reads.get hi bound
  simp only [matchesAt,List.get_eq_getElem,eq,Option.any_eq_true,
    Bool.and_eq_true_iff,beq_iff_eq] at result
  obtain ⟨c,decl,view⟩ := result
  exact ⟨_,c,List.getElem?_eq_getElem bound,decl,view⟩

#print axioms Order.at_slot

end Mettapedia.Validation.GSLT.InferenceReceipt
