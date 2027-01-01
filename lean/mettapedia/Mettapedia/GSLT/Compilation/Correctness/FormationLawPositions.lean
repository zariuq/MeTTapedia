module

public import Mettapedia.GSLT.Compilation.Correctness.FormationLawReplay
public import Mettapedia.Data.List.ExceptMapM

/-!
# A formed call at the exact compiled scheme
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FormationLaws

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open ModuleGrammar.Proofs (Assembly)
open AuthoredCompilation (Family)
open LbnfDecode (Decode)
open Judgments (Declaration Inference Call Blocks)

open ModuleGrammar.Proofs (names_checked)
open Mettapedia.Data.List (mapM_success_forall₂)
open ParametricDecode (heads)
open JudgmentFormation (choose options options_iff inference)

def vocabulary (c : ParametricDecode.Context) := {c.signature with rules := []}

/-- The inference at an ordinal was compiled from a specific reading
of its collection literals. This identifies the entire scheme. -/
theorem traversal {l : LanguageDef.Source} {bs : List Blocks} {x : JudgmentFormation.Reading}
    (seen : JudgmentFormation.read l bs = .ok x) :
    List.Forall₂ (fun r s => choose l (vocabulary x.context) r 0 = .ok s)
      (bs.flatMap Blocks.inferences) x.context.signature.rules := by
  unfold JudgmentFormation.read JudgmentFormation.readAt at seen
  obtain ⟨_,_,later⟩ := Except.bind_eq_ok seen
  obtain ⟨_,_,later⟩ := Except.bind_eq_ok later
  dsimp only at later
  obtain ⟨_,selected,later⟩ := Except.bind_eq_ok later
  obtain ⟨_,_,later⟩ := Except.bind_eq_ok later
  obtain ⟨_,checked,out⟩ := Except.bind_eq_ok later
  obtain rfl := names_checked checked
  obtain rfl := Except.ok.inj out
  have mapped := mapM_success_forall₂ _ _ _ selected
  have zip : (bs.flatMap Blocks.inferences).zipIdx.map Prod.fst =
      bs.flatMap Blocks.inferences := by rw [List.zipIdx_map_fst]
  rw [← zip,List.forall₂_map_left_iff]
  exact mapped

namespace Program

variable (p : Program)

def selected (r : Inference) :=
  (options (language p.rows) (vocabulary p.typed.context) r)[0]?

def unchanged := p.inferences.all fun r => p.selected r == some r

theorem schemes :
    List.Forall₂ (fun r s => choose (language p.rows) (vocabulary p.typed.context) r 0 = .ok s)
      p.inferences p.typed.context.signature.rules := by
  simpa only [blocks,List.flatMap_singleton,
    inferences,original,conversions] using traversal p.read

theorem at_inference (i : Fin p.inferences.length) :
    ∃ (k : FamilyFormation.Site p.signature) (r : Inference), k.position.val = i.val ∧
      p.selected (p.inferences.get i) = some r ∧
      r ∈ JudgmentViews.alternatives (language p.rows) (p.inferences.get i) ∧
      inference (heads p.typed.context.families) r = .ok (p.signature.rules.get k.position) := by
  obtain ⟨k,whereAt,_⟩ := p.site i
  have bound : i.val < p.typed.context.signature.rules.length :=
    p.schemes.length_eq ▸ i.isLt
  have chosen := p.schemes.get i.isLt bound
  unfold choose at chosen
  split at chosen
  · rename_i r read
    refine ⟨k,r,whereAt,read,(options_iff ..).mp (List.mem_of_getElem? read),?_⟩
    have same : p.signature.rules.get k.position =
        p.typed.context.signature.rules.get ⟨i.val,bound⟩ := by
      change (p.typed.context.signature.rules ++ p.extra)[k.position.val] = _
      rw [List.getElem_append_left (show k.position.val < _ by rwa [whereAt])]
      exact congrArg p.typed.context.signature.rules.get (Fin.ext whereAt)
    rw [same]
    exact chosen
  · contradiction

/-- Literal preservation is checked at the selected collection view,
independently of sort reconstruction. -/
theorem at_original (same : p.unchanged) (i : Fin p.inferences.length) :
    ∃ k : FamilyFormation.Site p.signature, k.position.val = i.val ∧
      inference (heads p.typed.context.families) (p.inferences.get i) =
        .ok (p.signature.rules.get k.position) := by
  obtain ⟨k,r,pos,read,_,compiled⟩ := p.at_inference i
  have exactView := beq_iff_eq.mp (List.all_eq_true.mp same _ (List.get_mem p.inferences i))
  cases Option.some.inj (read.symm.trans exactView)
  exact ⟨k,pos,compiled⟩

/-- A direct reading of an inference has an occurrence in the joint
program, including the underlying source position and its checked scheme. -/
theorem at_choice (same : p.unchanged) (e : InferenceVisits.Choice p.input.proof)
    (accepted : p.input.accepts e) :
    ∃ k : FamilyFormation.Site p.signature,
      p.input.ordinary[k.position.val]? = some e ∧
      p.inferences[k.position.val]? = some e.2.candidate ∧
      inference (heads p.typed.context.families) e.2.candidate =
        .ok (p.signature.rules.get k.position) := by
  obtain ⟨i,read⟩ := List.mem_iff_get.mp
    ((Source.ordinary_iff p.input e).mpr accepted)
  have short : i.val < p.original.length := by simp [original]
  let j : Fin p.inferences.length := ⟨i.val,by simp [inferences]; omega⟩
  have found : p.inferences.get j = e.2.candidate := by
    change (p.original ++ _)[i.val] = _
    rw [List.getElem_append_left short]
    simpa [original] using congrArg (fun x => x.2.candidate) read
  obtain ⟨k,position,chosen⟩ := p.at_original same j
  refine ⟨k,?_,?_,?_⟩
  · rw [position,List.getElem?_eq_getElem i.isLt]
    exact congrArg some read
  · rw [position,List.getElem?_eq_getElem j.isLt]
    exact congrArg some found
  · rwa [found] at chosen

/-- The selected visit fixes the role of an equation. A different
visit at the same source position may supply structural equality. -/
theorem designated {r : Record} (included : r ∈ p.conversions) :
    ∃ row ∈ p.rows, row.visit.offer.position.val = r.position ∧
      ∀ other ∈ p.rows, other.visit.offer = row.visit.offer → other.result = some r := by
  obtain ⟨row,member,eq,issued⟩ := p.generated included
  refine ⟨row,member,issued.origin.symm,?_⟩
  intro other _ same
  have visit := Option.some.inj (((ResolvedEquations.accept_iff _ _ row.visit.offer other.visit).mpr same).symm.trans
    ((ResolvedEquations.accept_iff _ _ row.visit.offer row.visit).mpr rfl))
  have agree := other.assigned
  rw [visit] at agree
  exact (Except.ok.inj (agree.symm.trans row.assigned)).trans eq

end Program

open Judgments.Meaning (Model Assign)
open InferenceSearch (Tests Goal)

/-- For an unaltered reading, a successful conversion receipt has all
three witnesses at once, from the same source occurrence. The scheme
is the one validated at that ordinal, and both diagonal answers
refer to the initial sequent with the same indices. -/
theorem realized {M : Model} [DecidableEq M.Val] {test : Tests M}
    {p : Program} {r : Record} {q : Goal M p.declarations}
    {i n : Nat} {a : Assign M.Val} {cs : List (Receipt M)}
    (same : p.unchanged) (included : r ∈ p.conversions)
    (position : p.inferences[i]? = some r.inference)
    (accepted : Replay.verify test p.declarations p.inferences (.rule i a n cs) q) :
    (∃ row ∈ p.rows, row.result = some r ∧ Issued p.input.proof p.input.family row.visit r) ∧
    (∃ k : FamilyFormation.Site p.signature, k.position.val = i ∧
      inference (heads p.typed.context.families) r.inference =
        .ok (p.signature.rules.get k.position)) ∧
    ∃ x y is, q.concl.2 = x :: y :: is ∧ is.length = r.indices.length ∧
      Answer M p.declarations p.inferences ⟨q.vars,q.hyps,(q.concl.1,x :: x :: is)⟩ ∧
      Answer M p.declarations p.inferences ⟨q.vars,q.hyps,(q.concl.1,y :: y :: is)⟩ := by
  obtain ⟨hi,u,_,fired⟩ := Replay.entered accepted
  have origin : p.inferences.get ⟨i,hi⟩ = r.inference :=
    Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans position)
  obtain ⟨k,atIndex,compiled⟩ := p.at_original same ⟨i,hi⟩
  rw [origin] at compiled
  exact ⟨p.generated included,⟨k,atIndex,compiled⟩,formed_at included origin fired⟩

#print axioms traversal
#print axioms Program.at_inference
#print axioms Program.at_original
#print axioms Program.at_choice
#print axioms Program.designated
#print axioms realized

end Mettapedia.GSLT.Compilation.Correctness.FormationLaws
