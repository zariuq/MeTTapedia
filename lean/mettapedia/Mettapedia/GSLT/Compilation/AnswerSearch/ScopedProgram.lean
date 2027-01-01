module

public import Mettapedia.GSLT.Compilation.AnswerSearch.ScopeSyntax
public import Mettapedia.GSLT.Compilation.AnswerSearch.StreamingAdequacy

/-!
# A finite realization of a scoped rule with no context bound

The rule recognizes the identity abstraction. Its premise checks the
bound variable under one fresh declaration, in a family local to
that premise. Both the initial and the recursive calls use the same
two equations for reading the environment.

The inputs can include an arbitrary number of local assumptions and
the provider's finite list of separate facts. The provider does not
supply any facts for the newly introduced variable. No derivation is
evaluated to prepare the input. The PeTTa program has four equations,
independently of the size and multiplicity of the caller's context.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.Scoped.Identity

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Term)
open Hosting.Premises
open ModedInferences
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst matchAtom)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (Program matchValue matchBinding)
open CompletedEquations PeTTaExecution

abbrev T := Term Unit
abbrev Q := Question Unit

open Syntax (numeral)

/-- In this single-operation signature the fields determine the node. -/
def encode : T → Atom := Syntax.encode (fun _ args => args)

theorem injective : Function.Injective encode :=
  Syntax.faithful _ (fun a b _ _ h => ⟨Subsingleton.elim a b,h⟩)

def base : T := .node () .nil
def identity : T := .node () (.cons 1 (.idx 0) .nil)
def schemeBase : Term (Unit ⊕ Empty) := .node (.inl ()) .nil
def schemeIdentity : Term (Unit ⊕ Empty) := .node (.inl ()) (.cons 1 (.idx 0) .nil)

def premise : Premise Unit Empty where
  binders := [schemeBase]
  hypotheses := [⟨⟨.idx 0,schemeBase⟩,0⟩]
  keeps := fun _ => false
  judgment := ⟨.idx 0,schemeBase⟩

def introduction : Inference Unit Empty where
  premises := [premise]
  conclusion := ⟨schemeIdentity,schemeBase⟩

def syntaxPage : Inferences Unit where
  Site := Unit
  Names _ := Empty
  inference _ := introduction

instance (s : syntaxPage.Site) : DecidableEq (syntaxPage.Names s) :=
  inferInstanceAs (DecidableEq Empty)

theorem wellModed : ∀ s, (syntaxPage.inference s).WellModed :=
  fun _ => (by decide : introduction.WellModed)

def tests : Tests syntaxPage where
  check _ _ _ := true
  correct _ _ _ := iff_of_true rfl trivial

def localType : Hypothesis T := ⟨⟨.idx 0,base⟩,0⟩

def below (q : Q) : Q := ⟨base :: q.context,[localType],.idx 0⟩

structure Provider where
  rows : Q → List T
  distinct : ∀ q, (rows q).Nodup
  local_scope : ∀ q, rows (below q) = []

def page (f : Provider) : Page syntaxPage where
  sites := [()]
  distinct := (by decide : ([()] : List Unit).Nodup)
  covers := by
    change ∀ x : Unit, x ∈ [()]
    decide
  facts := f.rows
  oncePerFact := f.distinct

variable (f : Provider)

theorem child (q : Q) (v : Empty → T) :
    premise.question v q = below q := by
  simp [Premise.question,premise,below,localType,Hypothesis.map,
    LanguageDef.SignatureIndexedABT.Scheme.scope]
  exact ⟨rfl,⟨rfl,rfl⟩,rfl⟩

theorem code (q : Q) :
    (page f).ruleCode tests q =
      if identity = q.input then
        .superpose (.letE (.call (below q)) fun a =>
          if base = a then .quote base else .empty) .empty
      else .empty := by
  have known (s : Found Unit Empty) :
      LanguageDef.SignatureIndexedABT.Scheme.fill id s.value 0 schemeIdentity = identity := rfl
  have knownBase (s : Found Unit Empty) :
      LanguageDef.SignatureIndexedABT.Scheme.fill id s.value 1 schemeBase = base := rfl
  unfold Page.ruleCode compile Page.authored
  change translate (([Citation.inference (F := syntaxPage) ()].filterMap (pick tests q)).foldr _ _) = _
  have choose :
      pick tests q (.inference ()) =
        if identity = q.input then
          some (Clause.use (below q) fun a => if base = a then .give base else .fail)
        else none := by
    change (Found.matched ([] : Found Unit Empty) 0 schemeIdentity q.input).map
      (emit introduction q (fun _ => true) [premise]) = _
    rw [Found.matched,known]
    split
    · simp only [Option.map_some,emit,child,↓reduceIte]
      congr 2
      funext a
      have m (s : Found Unit Empty) :
          s.matched premise.binders.length premise.judgment.output a =
            if base = a then some (s ++ LanguageDef.SignatureIndexedABT.Scheme.proposals 1 schemeBase a)
            else none := by
        change s.matched 1 schemeBase a = _
        rw [Found.matched,knownBase]
      rw [m]
      by_cases good : base = a
      · rw [ite_eq_left good,ite_eq_left good]
        rfl
      · rw [ite_eq_right good,ite_eq_right good]
    · rfl
  by_cases hit : identity = q.input
  · simp only [List.filterMap_cons,choose,hit,↓reduceIte,List.filterMap_nil,
      List.foldr_cons,List.foldr_nil,translate]
    congr 2
    funext a
    split <;> rfl
  · simp only [List.filterMap_cons,choose,hit,↓reduceIte,List.filterMap_nil,List.foldr_nil,translate]

end Mettapedia.GSLT.Compilation.AnswerSearch.Scoped.Identity
