module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Hosting.Rules
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.AnswerCounts

/-!
# Programs are bags at the source and at the step

A program of the source is a list of equations, and a call makes one alternative per equation, so two
equations that differ only in their binder site make two alternatives with the same answers. A
program of the step (`RuleSyntax.Program`) is a bag of rule occurrences, and the translation gives
each equation its own site (`Hosting.schemas`). An equation's schema does not mention its site
(`schema_site_free`), so two such equations have one schema, and the translation of the program with
both holds that schema twice.

* `multiplicity_translate`: the multiplicity of a rule in a translation is its multiplicity among the
  control rules plus the number of equations whose schema it is.
* `translate_duplicate_multiplicity`: adding an equation that differs from one of the program's only
  in its site adds one occurrence of its schema, so the step has one more firing for it
  (`RuleSyntax.AnswerCounts.answerCount_eq_sum_multiplicity`).
* `translate_duplicate_support`: the set view of the translation (`Program.support`) does not see the
  duplicate. When programs were sets, this was all the step had.

`source_duplicate_card` counts the alternatives a call makes, dead ones included: one more per
duplicate, as the multiplicity of the schema is one more. That the source's bag of answers has the
duplicate is `Answers.Bags.p2_answers`.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Hosting

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open SourceLanguage

variable {S : Signature} {Γ : Ctx S} {star : S.Srt} (N : Nodes S Γ star)
variable {κ : Keys S} {Ty : Type}

/-- An equation's schema does not depend on its site. -/
theorem schema_site_free (s₁ s₂ : κ.Site) (lhs : Data κ Γ star) (rhs : Comp κ Γ star Ty) :
    schema N (⟨s₁, lhs, rhs⟩ : SourceLanguage.Equation κ Γ star Ty) = schema N ⟨s₂, lhs, rhs⟩ :=
  rfl

/-- **The multiplicity of a rule in a translation**: its multiplicity among the control rules and the
number of equations whose schema it is. -/
theorem multiplicity_translate [DecidableEq (RuleSyntax.Rule (RuleSyntax.Contextual.Terms S))]
    (P : SourceLanguage.Program κ Γ star Ty) (r : RuleSyntax.Rule (RuleSyntax.Contextual.Terms S)) :
    (translate N P).multiplicity r =
      (controlRules N).multiplicity r + ((P.equations.map (schema N)).count r : Cardinal) := by
  rw [translate, RuleSyntax.Program.multiplicity_add, schemas, RuleSyntax.Program.multiplicity_ofList]

/-- **The step counts an equation's duplicate**: adding an equation that differs from one of the
program's only in its site adds one occurrence of its schema. -/
theorem translate_duplicate_multiplicity
    (P : SourceLanguage.Program κ Γ star Ty) (e : SourceLanguage.Equation κ Γ star Ty) (s : κ.Site) :
    (translate N ⟨P.equations ++ [⟨s, e.lhs, e.rhs⟩], P.reflect⟩).multiplicity (schema N e) =
      (translate N P).multiplicity (schema N e) + 1 := by
  classical
  have same : schema N (⟨s, e.lhs, e.rhs⟩ : SourceLanguage.Equation κ Γ star Ty) = schema N e := rfl
  rw [multiplicity_translate, multiplicity_translate, List.map_append, List.map_singleton, same,
    List.count_append, List.count_singleton_self, Nat.cast_add, Nat.cast_one, add_assoc]

/-- **The set view does not see the duplicate**: the rules that occur in the translation with the
duplicate are those of the translation without it. -/
theorem translate_duplicate_support (P : SourceLanguage.Program κ Γ star Ty)
    {e : SourceLanguage.Equation κ Γ star Ty} (member : e ∈ P.equations) (s : κ.Site) :
    (translate N ⟨P.equations ++ [⟨s, e.lhs, e.rhs⟩], P.reflect⟩).support = (translate N P).support := by
  ext r
  simp only [RuleSyntax.Program.mem_support, mem_translate]
  constructor
  · rintro (control | ⟨e', member', rfl⟩)
    · exact .inl control
    · rcases List.mem_append.mp member' with old | new
      · exact .inr ⟨e', old, rfl⟩
      · rw [List.mem_singleton.mp new]
        exact .inr ⟨e, member, rfl⟩
  · rintro (control | ⟨e', member', rfl⟩)
    · exact .inl control
    · exact .inr ⟨e', List.mem_append_left _ member', rfl⟩

/-- **The source makes one alternative per equation**: the program with the duplicate makes one more
alternative than the program without it. This counts the alternatives a call makes, live or dead; it
is not a statement about answers (for those, `Answers.Bags.p2_answers`). -/
theorem source_duplicate_card (D : Discipline S Γ star) (P : SourceLanguage.Program κ Γ star D.Ty)
    (e : SourceLanguage.Equation κ Γ star D.Ty) (n : ℕ) (K : List (Constraint κ Γ star)) (t : Data κ Γ star)
    (fs : List (SourceLanguage.Frame κ Γ star D.Ty)) (ps : List (Data κ Γ star × Comp κ Γ star D.Ty)) :
    (((P.equations ++ [e]).map (callBranch D n K t fs ps) : List (Branch κ Γ star D.Ty)) :
        Multiset (Branch κ Γ star D.Ty)).card =
      ((P.equations.map (callBranch D n K t fs ps) : List (Branch κ Γ star D.Ty)) :
        Multiset (Branch κ Γ star D.Ty)).card + 1 := by
  simp

#print axioms schema_site_free
#print axioms multiplicity_translate
#print axioms translate_duplicate_multiplicity
#print axioms translate_duplicate_support
#print axioms source_duplicate_card

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Hosting
