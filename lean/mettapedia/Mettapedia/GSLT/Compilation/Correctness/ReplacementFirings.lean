module

public import Mettapedia.GSLT.Compilation.Correctness.ReplacementApplications
public import Mettapedia.GSLT.Compilation.Correctness.ReplacementCarriers

/-!
# Replaying the rules at a replacement

For rules at parameterized heads with local checks, a successful named
replacement determines the receiving declaration and the image of
every open firing. The only rule-shape check inspects the source.
The target matcher computes the new ordered witness.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match
open LanguageDef.ModuleSource LanguageDef.WellSorted
open LanguageDef.ModuleSource.ReplacementTransport (Signature TermLabelsCoherent raw_term_member)
open Control.OperatorTemplates (term)
open AuthoredStages.HeadRule (Shape reads)

variable {v w : Value} {old new : GrammarRule} (r : Image old new)

theorem member {name : String} {l : Value} {q : RewriteRule} :
    q ∈ (flattenRaw name l).rewrites ↔ ∃ i ∈ l.entries, i.body = .rewrite q := by
  simp only [flattenRaw,List.mem_filterMap]
  constructor
  · rintro ⟨i,inside,seen⟩
    refine ⟨i,inside,?_⟩
    cases row : i.body <;> rw [row] at seen <;> first | contradiction | cases seen; rfl
  · rintro ⟨i,inside,seen⟩
    exact ⟨i,inside,by rw [seen]⟩

theorem retained {items result : List Item} {i : Item}
    (checked : recheck items = .ok result) (has : i ∈ items) : i ∈ result := by
  unfold recheck at checked
  cases h : LanguageDef.ModuleAlgebra.orderedCheck? items with
  | none => rw [h] at checked; contradiction
  | some xs =>
    rw [h] at checked
    have same := Except.ok.inj checked
    subst xs
    exact List.mem_toFinset.mp ((LanguageDef.ModuleAlgebra.orderedCheck_toFinset _ _ h).symm ▸
      List.mem_toFinset.mpr has)

namespace Image

def routes (l k : Syntax.LanguageDef.Source) :=
  l.rewrites.map (fun q => k.rewrites.idxOf (r.clause q))

variable (l k : String) (coherent : TermLabelsCoherent v)
  (valid : LanguageDef.ModuleAlgebra.Valid v.entries.toFinset)
  (signature : Signature (flattenRaw l v) (flattenRaw k w) old new)
  (accepted : recheck (v.entries.map r.entry) = .ok w.entries)

include coherent valid signature accepted

theorem member_at (q : RewriteRule) (here : q ∈ (flattenRaw l v).rewrites) :
    r.clause q ∈ (flattenRaw k w).rewrites := by
  obtain ⟨i,inside,body⟩ := member.mp here
  obtain ⟨p,hp,termAt⟩ := (raw_term_member _ _ _).mp signature.selected
  have other : i.label ≠ (.term,old.label) := by
    intro same
    have eq := valid i (List.mem_toFinset.mpr inside) p (List.mem_toFinset.mpr hp)
      (.inr (same.trans (coherent _ hp _ termAt).symm))
    subst p
    rw [body] at termAt
    contradiction
  apply member.mpr
  refine ⟨r.entry i,retained accepted (List.mem_map_of_mem inside),?_⟩
  simp [entry,other,body,declaration]

theorem operational (named : namedArguments? old new)
    (source : ∀ q ∈ (flattenRaw l v).rewrites, Nonempty (Shape q)) :
    reads r.action (r.routes (flattenRaw l v) (flattenRaw k w)) (flattenRaw l v) (flattenRaw k w) := by
  rw [reads,Bool.and_eq_true]
  refine ⟨by simp [routes],List.all_eq_true.mpr (fun i _ => ?_)⟩
  let q := (flattenRaw l v).rewrites.get i
  have here : q ∈ (flattenRaw l v).rewrites := List.get_mem _ _
  have arrived := r.member_at l k coherent valid signature accepted q here
  obtain ⟨head⟩ := source q here
  have lt := List.idxOf_lt_length_of_mem arrived
  simp only [routes,List.getElem?_map,List.getElem?_eq_getElem i.isLt,
    Option.map_some,Option.bind_some]
  change ((flattenRaw k w).rewrites[(flattenRaw k w).rewrites.idxOf (r.clause q)]?).any
    (AuthoredStages.HeadRule.passes r.action q) = true
  rw [List.getElem?_eq_getElem lt,List.getElem_idxOf lt,Option.any_some]
  exact r.checked named head

end Image

theorem firing {row : Replacement} (ok : elaborateReplacement v row = .ok w)
    (coherent : TermLabelsCoherent v)
    (valid : LanguageDef.ModuleAlgebra.Valid v.entries.toFinset) (l k : String)
    (source : ∀ q ∈ (flattenRaw l v).rewrites, Nonempty (Guarded.Shape q)) :
    ∃ (old : GrammarRule) (image : Image old row.rule), old.label = row.old ∧
      interpret v row = some (w,image.operation w) ∧
      (namedArguments? old row.rule → ∀ {x y d env first} (next : Engine.RelationEnv)
        (last : InternalBoundaryPolicy),
        Inputs.StepValid .schematic env (flattenRaw l v) x d y first →
        ∃ i bs children j out answers,
          d = .rule i bs children ∧
          (image.routes (flattenRaw l v) (flattenRaw k w))[i]? = some j ∧
          ((flattenRaw k w).rewrites[j]?.bind fun q => Guarded.run q (term image.action x)) =
            some (out,answers,term image.action y) ∧
          Inputs.StepValid .schematic next (flattenRaw k w) (term image.action x)
            (.rule j out answers) (term image.action y) last) := by
  obtain ⟨p,op,name,parsed,signature⟩ := issued ok coherent valid l k
  obtain ⟨items,_⟩ := op.compatible ok valid name signature
  refine ⟨p,op,name,parsed,?_⟩
  intro named x y d env first next last fired
  obtain ⟨i,bs,children,q,eq,decl⟩ : ∃ i bs children q,
      d = .rule i bs children ∧ (flattenRaw l v).rewrites[i]? = some q := by
    cases fired with
    | rule atRule _ _ _ | equationalRule atRule _ _ _ | presentedRule atRule _ _ _ =>
      exact ⟨_,_,_,_,rfl,atRule⟩
  subst d
  have here := List.mem_of_getElem? decl
  obtain ⟨shape⟩ := source q here
  have arrived := op.member_at l k coherent valid signature items q here
  let j := (flattenRaw k w).rewrites.idxOf (op.clause q)
  have read : (flattenRaw k w).rewrites[j]? = some (op.clause q) := by
    have lt := List.idxOf_lt_length_of_mem arrived
    rw [List.getElem?_eq_getElem lt]
    exact congrArg some (List.getElem_idxOf lt)
  obtain ⟨target,proof,replayed,checked⟩ :=
    Guarded.replay op named (next := next) last shape decl read fired
  refine ⟨i,bs,children,j,target,proof,rfl,?_,?_,checked⟩
  · rw [Image.routes,List.getElem?_map,decl]
    rfl
  · rw [read,Option.bind_some]
    exact replayed

#print axioms Image.operational
#print axioms firing

end Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations
