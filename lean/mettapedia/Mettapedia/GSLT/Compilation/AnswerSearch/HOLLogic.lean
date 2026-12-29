module

public import Mettapedia.GSLT.Compilation.AnswerSearch.ProofInputs
public import Mettapedia.GSLT.Compilation.AnswerSearch.Linking
public import Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource

/-!
# HOLLogic with a supplied proof

The unfocused TRANS rule has no input that determines the intermediate
term. In this reading the input is a finite tree of requests to the
ten inference operations of HOL Light. Its children are checked by
recursive calls. The connection to the loaded HOLLogic page is at
the level of sequents. The program does not enumerate all proofs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.HOL

open Mettapedia.Languages.OpenTheory
open Mettapedia.Languages.HOLLight (ruleWitness)
open Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding

def noAxioms : AxiomPolicy := fun _ => False
instance : DecidablePred noAxioms := fun _ => isFalse id

abbrev Article := ProofInputs.Request (ruleWitness noAxioms)
def equations : Equations Article Theorem := compile (ProofInputs.page (ruleWitness noAxioms))

/-- The output is the checked theorem, including its hypotheses. -/
theorem article_result (o : Order) (p : Article) (b : Multiset Theorem) :
    equations.Returns o p b ↔
      (if p.valid (ruleWitness noAxioms) then ({p.concl} : Multiset Theorem) else 0) = b :=
  ProofInputs.returns_iff _ _ _ _

/-- An article with a mismatched child sequent or a spurious axiom
produces the empty bag, with a completed search. -/
theorem invalid_article (o : Order) (p : Article) (bad : p.valid (ruleWitness noAxioms) = false) :
    equations.Returns o p 0 ∧ ∀ t, ¬equations.Returns o p {t} := by
  simp [article_result,bad]

/-- Every permutation and every choice of edges to inline has the
same proof-directed answer. -/
theorem inline_result (o : Order) (which : Article → Article → Bool)
    (p : Article) (b : Multiset Theorem) :
    (equations.inlineProgram which).Returns o p b ↔ equations.Returns .written p b := by
  rw [Equations.Returns, Equations.inline_correct]
  exact (article_result o p b).trans (article_result .written p b).symm

def Answers (o : Order) (hs : Finset CanonicalTerm) (a : CanonicalTerm) : Prop :=
  ∃ (p : Article) (out : Theorem), equations.Returns o p {out} ∧ out.sequent = ⟨hs,a⟩

theorem answers_iff (o : Order) (hs : Finset CanonicalTerm) (a : CanonicalTerm) :
    Answers o hs a ↔ Proves noAxioms hs a := by
  constructor
  · rintro ⟨p,t,h,e⟩
    exact ⟨t,(ProofInputs.derives_iff (ruleWitness noAxioms) o t).mpr ⟨p,h⟩,e⟩
  · rintro ⟨t,h,e⟩
    obtain ⟨p,hp⟩ := (ProofInputs.derives_iff (ruleWitness noAxioms) o t).mp h
    exact ⟨p,t,hp,e⟩

variable [DecidableEq AtomicTy] (S : Constants primitive)
    (C : GuardedPremises.Interpretation S.frame) {Γ : List (Srt primitive)} (names : Naming Γ)

/-- Both directions for the theorem judgment of the read page. -/
theorem theorem_iff (o : Order) (hs : List (T S.frame Γ bool)) (p : T S.frame Γ bool)
    (plain : ∀ q ∈ p :: hs, Plain S q) :
    FamilyFormation.Derives (signature primitive) S.frame C
      ⟨Γ, hs.map «theorem», «theorem» p⟩ ↔
      Answers o (hs.map (names.term S)).toFinset (names.term S p) :=
  (Primitive.agreement S C names hs p plain).trans (answers_iff o _ _).symm

/-- Both directions for typed equality. The same hypotheses must be
available at the very same lexical depth. -/
theorem equal_iff (o : Order) (hs : List (T S.frame Γ bool)) {a : Srt primitive}
    (sort : PlainSort a) (s t : T S.frame Γ a)
    (plainS : Plain S s) (plainT : Plain S t) (plain : ∀ q ∈ hs, Plain S q) :
    FamilyFormation.Derives (signature primitive) S.frame C
      ⟨Γ, hs.map «theorem», equal s t⟩ ↔
      Answers o (hs.map (names.term S)).toFinset (names.term S (Comb (Comb (Equal a) s) t)) :=
  (Primitive.agreement_equal S C names hs sort s t plainS plainT plain).trans (answers_iff o _ _).symm

end Mettapedia.GSLT.Compilation.AnswerSearch.HOL
