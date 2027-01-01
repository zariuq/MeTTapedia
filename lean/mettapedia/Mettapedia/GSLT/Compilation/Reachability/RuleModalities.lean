module

public import Mettapedia.GSLT.Compilation.Reachability.NormalForms
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.Equivalence
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.Generated

/-!
# Asking for a normal form using only the declared rules

The finite language offers a box and a diamond for each rule. A box
over all moves is their conjunction. The dual gives a disjunction
of diamonds. In the witnessed reading even a step taken at a different
spelling of the source identifies its outer rule. A step in a premise
need not be counted again.

The argument applies to the reference reading. An interpretation
that discards the identity of the rule needs a separate labelling
argument before it can use this expansion.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Reachability

open Mettapedia.OSLF.MeTTaIL
open Syntax
open Engine (RelationEnv)
open Mettapedia.OSLF.NativeTypes.GeneratedLogic
open Mettapedia.GSLT.LanguageDef.WellSorted (OpenPatternWellSorted FreeTypeContext)

namespace RuleModalities

variable {L : LanguageDef.Source} {env : RelationEnv} {q : EquationReading}
  {s t : Pattern} {n : ℕ} {rules : List ℕ}

theorem step_iff :
    (referenceStructure env L {equations := q}).step s .any t ↔
      ∃ i < L.rewrites.length, (referenceStructure env L {equations := q}).step s (.rule i) t := by
  constructor
  · rintro ⟨hs,ht,x,y,w,placed,hx,fire,hy,eq,_⟩
    have root : ∃ i < L.rewrites.length, ruleOf w = some i := by
      change ReferenceStep.StepValid env L x w y at fire
      cases fire with
      | rule index _ _ _ =>
        obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp index
        exact ⟨_,bound,rfl⟩
    obtain ⟨i,bound,label⟩ := root
    exact ⟨i,bound,hs,ht,x,y,w,placed,hx,fire,hy,eq,
      by simp [StepLabel.base, StepLabel.admits, label]⟩
  · rintro ⟨_,_,hs,ht,x,y,w,placed,hx,fire,hy,eq,_⟩
    exact ⟨hs,ht,x,y,w,placed,hx,fire,hy,eq,rfl⟩

def boxes (rules : List ℕ) (p : Formula n) : Formula n :=
  .conj (rules.map fun i => .necessarily (.rule i) p)

def diamonds (rules : List ℕ) (p : Formula n) : Formula n :=
  (boxes rules p.dual).dual

def question (rules : List ℕ) (goal : Pattern) : Formula 0 :=
  .mu (.or (.and (.is goal) (boxes rules .bot)) (diamonds rules (.var 0)))

theorem boxes_generated {p : Formula n} (hp : GeneratedBy L p)
    {rules : List ℕ} (declared : ∀ i ∈ rules, i < L.rewrites.length) :
    GeneratedBy L (boxes rules p) := by
  induction rules with
  | nil => simp [boxes, Formula.conj, GeneratedBy]
  | cons i rest ih =>
    simp only [boxes, List.map_cons, Formula.conj, List.foldr_cons, GeneratedBy, LabelOf]
    exact ⟨⟨declared i List.mem_cons_self,hp⟩,ih fun j h => declared j (List.mem_cons_of_mem _ h)⟩

theorem generated {ty : TypeExpr} (typed : OpenPatternWellSorted L FreeTypeContext.empty [] ty t)
    (declared : ∀ i ∈ rules, i < L.rewrites.length) :
    GeneratedBy L (question rules t) := by
  simp only [question, GeneratedBy, diamonds, generatedBy_dual]
  exact ⟨⟨⟨ty,typed⟩,boxes_generated (by simp [GeneratedBy]) declared⟩,
    boxes_generated (by simp [Formula.dual, GeneratedBy]) declared⟩

section
variable {S : NativeStructure Pattern}
  (split : ∀ x y, S.step x .any y ↔ ∃ i < L.rewrites.length, S.step x (.rule i) y)
  (allRules : ∀ i, i ∈ rules ↔ i < L.rewrites.length)

include split allRules

theorem sat_boxes (ρ : Env Pattern n) (p : Formula n) :
    S.sat ρ (boxes rules p) s ↔ S.sat ρ (.necessarily .any p) s := by
  rw [boxes, NativeStructure.sat_conj, NativeStructure.sat]
  constructor
  · intro all y step
    obtain ⟨i,bound,byRule⟩ := (split _ _).mp step
    exact all _ (List.mem_map.mpr ⟨i,(allRules i).mpr bound,rfl⟩) y byRule
  · intro each f hf
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hf
    exact fun y step => each y ((split _ _).mpr ⟨i,(allRules i).mp hi,step⟩)

theorem sat_diamonds (ρ : Env Pattern n) (p : Formula n) :
    S.sat ρ (diamonds rules p) s ↔ S.sat ρ (.possibly .any p) s := by
  have twice : ρ.complement.complement = ρ := by
    funext j
    exact compl_compl _
  have h := (S.sat_dual (boxes rules p.dual) ρ.complement s).trans
    ((not_congr (sat_boxes split allRules ρ.complement p.dual)).trans
      (S.sat_dual (.necessarily .any p.dual) ρ.complement s).symm)
  simpa only [diamonds, twice, Formula.dual, Formula.dual_dual] using h

/-- The order and repetitions in a rule list do not affect reachability. -/
theorem expand :
    S.sat Env.closed (question rules t) s ↔ S.sat Env.closed (normalForm t) s := by
  simp only [question, normalForm, NativeStructure.sat, sat_boxes split allRules, sat_diamonds split allRules]

end

theorem equivalent (allRules : ∀ i, i ∈ rules ↔ i < L.rewrites.length) :
    (referenceStructure env L {equations := q}).sat Env.closed (question rules t) s ↔
    (referenceStructure env L {equations := q}).sat Env.closed (normalForm t) s :=
  expand (L := L) (fun _ _ => step_iff) allRules

end RuleModalities

open RuleModalities

universe u
variable {K : Type u} {env : RelationEnv} {L : LanguageDef.Source} {q : EquationReading}
  (C : Catalogue env L K q) {s t : Pattern}

theorem Catalogue.decides_by_rule [DecidableEq K] {budget visits : ℕ} {runnable : Bool}
    {rules : List ℕ} (allRules : ∀ i, i ∈ rules ↔ i < L.rewrites.length)
    (source : IsState s) (done : status (C.evaluate budget visits s) runnable = .complete)
    (target : IsState t) :
    C.key t ∈ (C.evaluate budget visits s).forms ↔
      (referenceStructure env L {equations := q}).sat Env.closed (question rules t) s :=
  (C.decides source done target).trans (equivalent allRules).symm

include C in
/-- Omitting all enabled rules reports a false normal form. -/
theorem Catalogue.omitted {rules : List ℕ}
    (fires : (referenceStructure env L {equations := q}).step s .any t)
    (miss : ∀ i ∈ rules, ∀ y, ¬ (referenceStructure env L {equations := q}).step s (.rule i) y) :
    (referenceStructure env L {equations := q}).sat Env.closed (question rules s) s ∧
    ¬ (referenceStructure env L {equations := q}).sat Env.closed (normalForm s) s := by
  constructor
  · intro closed prefixed
    refine prefixed s (.inl ⟨⟨fires.1.2, Relation.EqvGen.refl _⟩, ?_⟩)
    rw [boxes, NativeStructure.sat_conj]
    intro f h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    exact miss i hi
  · intro holds
    exact ((C.sat_normalForm fires.1 fires.1).mp holds).2 t fires

end Mettapedia.GSLT.Compilation.Reachability
