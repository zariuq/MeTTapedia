module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LambdaDomainQuestions
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypingLaws
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NamedArticle

/-!
# Proving a proposition and checking the proposed proof

The same proposition may be submitted with a valid proof, with a value
of a different type, or without any evidence available to the checker.
A rejection can say exactly which obligation is impossible. In
particular, writing a universe as a witness never works, even for
a theorem with a proof. This uses sort inversion and sort uniqueness,
without requiring the statement to be a literal product.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Lean4Lean (VLevel)
open _root_.Lean (Name DefinitionSafety)
open ReadbackTerms (Entered)
open TypeGeneration

namespace TheoremProposals

variable {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}
    {P : Name → Prop} {A B v : Expr} {l : VLevel}

local notation "J" => Revision.Derives t U s

/-- Can this particular value prove any proposition in this context? -/
def ProvesSome (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl) (v : Expr) :=
  ∃ A, Proposition t U s Γ A ∧ Revision.Derives t U s Γ v v A

variable (ok : Generation t s) (ctx : Entered .introduced U P t s Γ)
section
include ok ctx

/-- A known principal type need only be classified once. -/
theorem principal_iff (levels : SortsUnique t U s P)
    (primary : Principal t U s Γ v B) (typed : J Γ v v B) :
    ProvesSome t U s Γ v ↔ Proposition t U s Γ B := by
  constructor
  · rintro ⟨A,prop,used⟩
    exact levels.proposition ok ctx prop (primary used).symm
  · exact fun prop => ⟨_,prop,typed⟩

/-- With proof-valued projection choices it is enough to know *one*
type. Distinct presentations of a proof type cause no difficulty. -/
theorem at_type (laws : ShapeLaws t U s P) (proofs : ProofRecords t)
    (typed : J Γ v v B) : ProvesSome t U s Γ v ↔ Proposition t U s Γ B := by
  constructor
  · rintro ⟨A,prop,used⟩
    rcases laws.compare ok proofs ctx used typed with path | pair
    · exact laws.levels.proposition ok ctx prop path
    · exact pair.2
  · exact fun prop => ⟨_,prop,typed⟩

/-- A sort has a fixed principal type. No hypothesis about the
availability or coherence of projections is needed for this case. -/
theorem sort_excluded (inv : Inversion t U s P) (levels : SortsUnique t U s P) (l : VLevel) :
    ¬ ProvesSome t U s Γ (.sort l) := by
  rintro ⟨A,prop,used⟩
  obtain ⟨_,shape,path⟩ := (ok.recover ctx used).1
  cases shape with
  | sort => exact ok.sort_not_proposition inv ctx _ (levels.proposition ok ctx prop path.symm)

end

open PublicArticle

variable {policy : AxiomPolicy} {eqL : List Equation} {d : _root_.Lean.TheoremVal}
    {fuel : Nat} {entry : Check.Decl}

theorem questions (name : Name) (A v : Expr) :
    (∀ q ∈ ordinary policy (.constant (.thmInfo name U A v)), q.holds t) ↔
      Proposition t U .safe [] A ∧ Revision.Derives t U .safe [] v v A := by
  simp only [ordinary,RawArticle.obligations,RawArticle.terms,List.map_cons,List.map_nil]
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  rfl

theorem submitted (ready : Generation t .safe) (rules : ∀ df ∈ eqL, t.equations df)
    (readType : Source.read d.levelParams 0 d.type = some A)
    (readBody : Source.read d.levelParams 0 d.value = some v)
    (yes : Source.submit false t.guard policy t.visible eqL [] fuel (.thmDecl d) = .admitted entry) :
    ∀ q ∈ ordinary policy (.constant (.thmInfo d.name d.levelParams.length A v)), q.holds t := by
  apply (questions ..).mpr
  obtain ⟨reading,test⟩ := Source.admitted_iff.mp yes
  cases reading with
  | proof unique ty val =>
    obtain rfl := Option.some.inj (ty.symm.trans readType)
    obtain rfl := Option.some.inj (val.symm.trans readBody)
    simp only [Check.checkDecl,Bool.and_eq_true] at test
    obtain ⟨⟨_,sort⟩,value⟩ := test
    split at sort
    · next w hw =>
      have formation := Revision.Core.lift (Check.sortChecked_sound (arithL := []) rules
        (fun _ no => nomatch no) hw)
      exact ⟨ready.lower (P := fun _ => False) .initial formation
        (@of_decide_eq_true _ (VLevel.instDecidableRelEquiv w .zero) sort),
        Revision.Core.typed rules value⟩
    · contradiction

theorem excluded (ready : Generation t .safe) (rules : ∀ df ∈ eqL, t.equations df)
    (readType : Source.read d.levelParams 0 d.type = some A)
    (readBody : Source.read d.levelParams 0 d.value = some v)
    (wrong : ¬ ProvesSome t d.levelParams.length .safe [] v) :
    ¬ Source.submit false t.guard policy t.visible eqL [] fuel (.thmDecl d) = .admitted entry := by
  intro yes
  have result := (questions ..).mp (submitted ready rules readType readBody yes)
  exact wrong ⟨A,result⟩

end TheoremProposals
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
