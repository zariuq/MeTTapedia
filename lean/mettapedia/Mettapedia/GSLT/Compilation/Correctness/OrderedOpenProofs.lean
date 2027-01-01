module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedRuleImages

/-!
# Open derivations from the ordered premise reader

The same ordered list of caller positions is used across a family of
substitutions. Terms, witnesses, intermediate bindings, rule indices
and local frames can all vary with the assignment. The local rule
checks suffice to construct an open derivation in the existing
equational calculus. Each recursive step remains a hypothesis.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open EngineCoded.Schematic.Uniform
open Conversion (Claim rules dataOf)

def Call.claim (a : Call) := Claim.step a.start a.proof a.finish

variable {E : Engine.RelationEnv} {L K : LanguageDef.Source}
  {s : Frame} {bs t : Bindings} {p : Premise} {w : Witness}
  {ps : List Premise} {ws : List Witness} {a c : Call} {cs : List Call}

private theorem local_line (h : extract s bs p w = some (c,t)) :
    rules E (dataOf L) (.premise s bs p w t) (.premiseStep c.start c.finish c.finish) =
      some [.conv c.start c.start,c.claim,.conv c.finish c.finish,.conv c.finish c.finish] := by
  cases w <;> try contradiction
  case premiseStep d y ms result =>
    simp only [extract,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨⟨l,r⟩,ends,x,ask,_,matched,_,merged,eq,rfl⟩ := h
    cases eq
    simp only [rules,Conversion.premiseStepRule,Conversion.witnessStep,ends,ask,
      Conversion.listed_iff.mpr (passed matched),decide_eq_true (passed merged),
      decide_true,Bool.and_self,ite_true]
    rfl

private theorem empty_rows (h : ordered s bs ps ws = some ([],t)) :
    ps = [] ∧ ws = [] ∧ t = bs := by
  cases ps <;> cases ws <;> simp [ordered,Option.bind_eq_some_iff] at h
  exact ⟨rfl,rfl,h.symm⟩

private theorem split_rows (h : ordered s bs ps ws = some (c :: cs,t)) :
    ∃ p qs w us m, ps = p :: qs ∧ ws = w :: us ∧ extract s bs p w = some (c,m) ∧
      ordered (schematic.next s) m qs us = some (cs,t) := by
  cases ps <;> cases ws <;> try cases h
  simp only [ordered,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq,List.cons.injEq] at h
  obtain ⟨⟨head,m⟩,hit,⟨rest,z⟩,more,⟨rfl,rfl⟩,rfl⟩ := h
  exact ⟨_,_,_,_,_,rfl,rfl,hit,more⟩

private theorem split_rule (h : a.read L = some cs) :
    ∃ (s : Frame) (bs : Bindings) (ps : List Premise) (ws : List Witness) (t : Bindings),
      rules E (dataOf L) a.claim (.rule t) = some [.premises s bs ps ws t] ∧
      ordered s bs ps ws = some (cs,t) := by
  obtain ⟨n,x,w,y⟩ := a
  change children L x w y = some cs at h
  cases w <;> try contradiction
  case rule i bs ws =>
    simp only [children,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨r,site,_,initial,⟨calls,final⟩,read,_,out,rfl⟩ := h
    refine ⟨_,_,_,_,_,?_,read⟩
    simp only [Call.claim,rules,Conversion.stepRule,Conversion.witnessRule,dataOf,site,
      Conversion.listed_iff.mpr (passed initial),decide_eq_true (passed out),
      Bool.and_self,ite_true]

variable {D : Type} {Γ : List (D → Claim)}

/-- Introduce premises one by one. The second use of a variable sees
the first occurrence's binding and the next premise's actual frame. -/
theorem introduce (slots : List (D → Call))
    (frame : D → Frame) (initial final : D → Bindings)
    (conditions : D → List Premise) (proofs : D → List Witness)
    (read : ∀ σ, ordered (frame σ) (initial σ) (conditions σ) (proofs σ) =
      some (slots.map (· σ),final σ))
    (provided : ∀ i : Fin slots.length, Open E L Γ (fun σ => (slots.get i σ).claim)) :
    Open E L Γ (fun σ => .premises (frame σ) (initial σ) (conditions σ) (proofs σ)
      (final σ)) := by
  induction slots generalizing frame initial conditions proofs with
  | nil =>
    have empty := fun σ => empty_rows (read σ)
    have noConditions : conditions = fun _ => [] := funext fun σ => (empty σ).1
    have noProofs : proofs = fun _ => [] := funext fun σ => (empty σ).2.1
    have fixed : final = initial := funext fun σ => (empty σ).2.2
    rw [noConditions,noProofs,fixed]
    exact Open.nil frame initial
  | cons c cs ih =>
    choose p qs w us m head tail here rest using fun σ => split_rows (read σ)
    rw [funext head,funext tail]
    refine Open.cons frame initial m final p qs w us ?_
      (ih (schematic.next ∘ frame) m qs us rest (fun i => provided i.succ))
    exact Open.premise _ (fun σ => (c σ).start) (fun σ => (c σ).start)
      (fun σ => (c σ).finish) (fun σ => (c σ).finish) (fun σ => (c σ).finish)
      (fun σ => (c σ).proof) (fun σ => local_line (here σ))
      (Open.refl _) (provided ⟨0,Nat.zero_lt_succ _⟩) (Open.refl _) (Open.refl _)

/-- The requested child proofs are the only open obligations. The
root rule and the ordered spine are recovered from the read result. -/
theorem derive (a : D → Call) (slots : List (D → Call))
    (read : ∀ σ, (a σ).read L = some (slots.map (· σ)))
    (provided : ∀ i : Fin slots.length, Open E L Γ (fun σ => (slots.get i σ).claim)) :
    Open E L Γ (fun σ => (a σ).claim) := by
  choose frame bs ps ws t line calls using fun σ => split_rule (E := E) (read σ)
  exact Open.rule (fun σ => (a σ).start) (fun σ => (a σ).finish) (fun σ => (a σ).proof)
    t (fun σ => .premises (frame σ) (bs σ) (ps σ) (ws σ) (t σ)) line
    (introduce slots frame bs t ps ws calls provided)

def hypotheses (f : Plan) (slots : List (D → Call)) :=
  slots.map fun c σ => (f.send (c σ)).claim

/-- Translated obligations remain positional, including equal siblings. -/
theorem open_image (E : Engine.RelationEnv) (f : Plan) (a : D → Call)
    (slots : List (D → Call))
    (localReads : ∀ σ, (f.send (a σ)).read K = some ((slots.map (· σ)).map f.send)) :
    Open E K (hypotheses f slots) (fun σ => (f.send (a σ)).claim) := by
  apply derive _ (slots.map (fun c => f.send ∘ c))
  · intro σ
    rw [localReads,List.map_map,List.map_map]
    rfl
  · intro i
    let j : Fin (hypotheses f slots).length := ⟨i.val,by simpa [hypotheses] using i.isLt⟩
    have same : (fun σ => ((slots.map (fun c => f.send ∘ c)).get i σ).claim) =
        (hypotheses f slots).get j := by
      funext σ
      simp [hypotheses,j]
    rw [same]
    exact .caller j

/-- Use a single local image for the whole family. Only the actual
children at the chosen assignment need recursive images. Their proof
trees are supplied at the very positions returned by the reader. -/
theorem specialize (source target : Engine.RelationEnv) (f : Plan)
    (a : D → Call) (slots : List (D → Call))
    (localReads : ∀ σ, (f.send (a σ)).read K = some ((slots.map (· σ)).map f.send))
    (σ : D) (parent : (a σ).read L = some (slots.map (· σ)))
    (carried : ∀ i : Fin slots.length, Linked f L K (slots.get i σ)) :
    (a σ).valid source L ∧ accepts f L K (a σ) ∧
      (f.send (a σ)).claim.Holds target K := by
  have joined : Linked f L K (a σ) := by
    refine .rule parent (localReads σ) ?_
    intro c member
    obtain ⟨fn,mem,rfl⟩ := List.mem_map.mp member
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
    exact carried i
  refine ⟨(joined.sound source target).1,accepts_iff.mpr joined,?_⟩
  apply (open_image target f a slots localReads).holds σ
  intro i
  let j : Fin slots.length := ⟨i.val,by simpa [hypotheses] using i.isLt⟩
  have eq : (hypotheses f slots).get i σ = (f.send (slots.get j σ)).claim := by
    erw [List.get_eq_getElem,List.getElem_map]
    rfl
  rw [eq]
  exact stepValid_equational_of_presentation _ _
    ((carried j).sound source target).2

#print axioms specialize
#print axioms introduce
#print axioms derive
#print axioms open_image

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered
