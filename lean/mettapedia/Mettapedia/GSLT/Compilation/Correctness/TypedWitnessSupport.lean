module

public import Mettapedia.GSLT.Compilation.Correctness.TypedProofChecks
public import Mettapedia.GSLT.Compilation.Correctness.VisitCharges
public import Mettapedia.GSLT.Control.SignatureActions

/-!
# Finite reads of a typed proof interpretation

The syntax action is read at the two endpoints, at intermediate
replies and at the values of the matching assignments. Its action
on names is read at the sorts of the question, including unused
ambient entries. Rule positions are read throughout the proof.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match
open Mettapedia.GSLT.LanguageDef (mapTypeExpr)
open LanguageDef.WellSorted (FreeTypeContext)
open Control.OperatorTemplates (Action term)
open RuleObservations (positions sequence)
open ReplacementInterpretations Readback

namespace Reads

def valuesOf (bs : Bindings) := bs.map Prod.snd

mutual
def inside : Witness → List Pattern
  | .base bs => valuesOf bs
  | .premiseStep d y bs out => y :: (inside d ++ valuesOf bs ++ valuesOf out)
  | .rule _ bs ds => valuesOf bs ++ below ds
  | .forAll ds => below ds
termination_by structural d => d

def below : List Witness → List Pattern
  | [] => []
  | d :: ds => inside d ++ below ds
termination_by structural ds => ds
end

variable {f g : Action} {i j : Nat → Nat}

theorem values_eq {bs : Bindings} (same : ∀ t ∈ valuesOf bs, term f t = term g t)
    (cs : Bindings) : Readback.values f bs cs = Readback.values g bs cs := by
  have eq : Replies.image f bs = Replies.image g bs :=
    List.map_congr_left fun p m =>
      Prod.ext rfl (same p.2 (List.mem_map.mpr ⟨_,m,rfl⟩))
  unfold Readback.values
  rw [eq]

mutual
theorem related_eq (p q : Witness)
    (same : ∀ t ∈ inside p, term f t = term g t)
    (atRule : ∀ k ∈ positions p, i k = j k) : related f i p q = related g j p q := by
  cases p <;> cases q <;> simp only [related]
  · exact values_eq same _
  · simp only [inside,List.forall_mem_cons,List.forall_mem_append] at same
    rw [related_eq _ _ same.2.1.1 atRule,same.1,values_eq same.2.1.2,values_eq same.2.2]
  · simp only [inside,List.forall_mem_append] at same
    simp only [RuleObservations.positions,List.forall_mem_cons] at atRule
    rw [atRule.1,values_eq same.1,forest_eq _ _ same.2 atRule.2]
  · exact forest_eq _ _ same atRule
termination_by structural p

theorem forest_eq (ps qs : List Witness)
    (same : ∀ t ∈ below ps, term f t = term g t)
    (atRule : ∀ k ∈ sequence ps, i k = j k) : forest f i ps qs = forest g j ps qs := by
  cases ps <;> cases qs <;> simp only [forest]
  simp only [below,RuleObservations.sequence,List.forall_mem_append] at same atRule
  rw [related_eq _ _ same.1 atRule.1,forest_eq _ _ same.2 atRule.2]
termination_by structural ps
end

variable {u v : Interpretation}

theorem type_eq (t : TypeExpr) (same : ∀ x ∈ t.baseNames, u.sort x = v.sort x) :
    mapTypeExpr u.types t = mapTypeExpr v.types t := by
  induction t with
  | base x => exact congrArg TypeExpr.base (same x List.mem_cons_self)
  | arrow a b ih jk =>
    simp only [TypeExpr.baseNames,List.forall_mem_append] at same
    exact congrArg₂ TypeExpr.arrow (ih same.1) (jk same.2)
  | multiBinder _ ih => exact congrArg TypeExpr.multiBinder (ih same)
  | collection k _ ih => exact congrArg (TypeExpr.collection k) (ih same)

theorem free_eq (c : Context)
    (same : ∀ x ∈ c.flatMap (fun p => p.2.baseNames), u.sort x = v.sort x) :
    (free c).map u.types = (free c).map v.types := by
  funext x
  unfold FreeTypeContext.map free
  cases eq : c.lookup x with
  | none => rfl
  | some t =>
    obtain ⟨l,r,parts,_⟩ := List.lookup_eq_some_iff.mp eq
    have mem : (x,t) ∈ c := parts ▸ List.mem_append_right _ List.mem_cons_self
    exact congrArg some (type_eq t (fun _ m => same _ (List.mem_flatMap.mpr ⟨_,mem,m⟩)))

variable {A B : Stage} (p : Record A)

def sorts := p.data.question.input.baseNames ++ p.data.question.output.baseNames ++
  p.data.question.ambient.flatMap TypeExpr.baseNames ++ p.context.flatMap (fun x => x.2.baseNames)

def patterns := p.data.before :: p.data.after :: inside p.data.proof

theorem question_eq (same : ∀ x ∈ sorts p, u.sort x = v.sort x) :
    u.question p.data.question = v.question p.data.question := by
  simp only [sorts,List.forall_mem_append] at same
  have ambient : FormationImages.types u.types p.data.question.ambient =
      FormationImages.types v.types p.data.question.ambient :=
    List.map_congr_left fun t h => type_eq t (fun _ m => same.1.2 _ (List.mem_flatMap.mpr ⟨_,h,m⟩))
  rw [Interpretation.question,Interpretation.question,p.states,free_eq p.context same.2,ambient,
    type_eq _ same.1.1.1,type_eq _ same.1.1.2]

theorem check_iff (q : Record B)
    (syntaxEq : ∀ t ∈ patterns p, term u.images t = term v.images t)
    (sortEq : ∀ x ∈ sorts p, u.sort x = v.sort x)
    (ruleEq : ∀ i ∈ positions p.data.proof, u.index i = v.index i) :
    Record.check u p q ↔ Record.check v p q := by
  simp only [patterns,List.forall_mem_cons] at syntaxEq
  simp only [Record.check,Bool.and_eq_true,Record.question_iff,related_eq _ _ syntaxEq.2.2 ruleEq,
    question_eq p sortEq,syntaxEq.1,syntaxEq.2.1]

#print axioms related_eq
#print axioms question_eq
#print axioms check_iff

end Reads
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots
