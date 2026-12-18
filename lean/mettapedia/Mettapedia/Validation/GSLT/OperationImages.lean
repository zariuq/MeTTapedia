module

public import Mettapedia.GSLT.Control.SignatureActions

/-!
# Finite at each signature, infinite across all signatures

Every ordinary binary constructor is interpreted by a binder that
exchanges its two arguments and uses its newly bound variable. The
formal syntax operations keep their heads. This one interpretation
cannot have a global table of finite support.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.OperationImages

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef (LanguageDefSymbolMap mapPattern mapPatternList_eq_map)
open Mettapedia.GSLT.Control (SignatureActions SyntaxAction Alphabet OperationSupport genericApplication)
open Mettapedia.GSLT.Control.OperatorTemplates (Rule Action term)

def symbols : LanguageDefSymbolMap := {LanguageDefSymbolMap.id with
  constructor := fun c =>
    if c = Pattern.evalHead ∨ c = Pattern.mapHead ∨ c = Pattern.zipHead then c else "K"}

def body := Pattern.lambda (some "z") (.apply "Combine" [.bvar 2,.bvar 1,.bvar 0])
def wrap : Action := [Rule.named "K" 2 body rfl]
def interpret := term wrap ∘ mapPattern symbols

theorem natural : SyntaxAction interpret :=
  (SyntaxAction.symbolic symbols).comp (SyntaxAction.templates wrap)

theorem at_binary {c : String}
    (ordinary : c ≠ Pattern.evalHead ∧ c ≠ Pattern.mapHead ∧ c ≠ Pattern.zipHead) :
    interpret (genericApplication c 2) = body := by
  obtain ⟨e,m,z⟩ := ordinary
  have mapped : mapPattern symbols (genericApplication c 2) = genericApplication "K" 2 := by
    simp [genericApplication,mapPattern,mapPatternList_eq_map,symbols,e,m,z]
  rw [interpret,Function.comp_apply,mapped]
  rfl

theorem no_global_support : ¬ Nonempty (OperationSupport interpret) := by
  rintro ⟨a⟩
  obtain ⟨c,h⟩ := Infinite.exists_notMem_finset
    (Pattern.evalHead :: Pattern.mapHead :: Pattern.zipHead :: a.symbols).toFinset
  simp only [List.mem_toFinset,List.mem_cons,not_or] at h
  have h₁ := at_binary (c := c) ⟨h.1,h.2.1,h.2.2.1⟩
  have h₂ := a.defaultAt c 2 (.inl h.2.2.2)
  cases h₁.symm.trans h₂

/-- Even allowing one table to be chosen after the interpretation has
been fixed cannot cover every future presentation. -/
theorem no_single_table : ¬ ∃ rules : Action, ∀ sig x, Alphabet.admits sig x →
    term rules x = interpret x := by
  rintro ⟨rules,works⟩
  have agrees : term rules = interpret :=
    SyntaxAction.determines (SyntaxAction.templates rules) natural
      (fun c n => works [(c,n)] _ (Alphabet.formal _ List.mem_cons_self))
  exact no_global_support ⟨agrees ▸ OperationSupport.templates rules⟩

theorem each_signature (sig : Alphabet) :
    ∃ rules : Action, rules.length ≤ sig.length ∧ ∀ x, Alphabet.admits sig x →
      term rules x = interpret x :=
  ⟨natural.images sig,natural.size sig,fun _ h => natural.realize h⟩

def small : Alphabet := [("Pair",2)]
def large : Alphabet := ("Apply",2) :: small

theorem binder_shift :
    let a := Pattern.fvar "parameter"
    let x := Pattern.lambda (some "free") (.apply "Pair" [.bvar 0,a])
    let y := Pattern.lambda (some "free")
      (.lambda (some "z") (.apply "Combine" [a,.bvar 1,.bvar 0]))
    term (natural.images small) x = y ∧
      term (natural.images large) x = y ∧
      term (natural.images small) (.apply "Apply" [a,a]) ≠
        term (natural.images large) (.apply "Apply" [a,a]) := by
  decide +kernel

/-- A new label may not change the meaning of an old operation. -/
theorem incompatible_tables :
    ¬ ∃ L : SignatureActions, L.table small = [] ∧ L.table large = natural.images large := by
  rintro ⟨L,early,later⟩
  have law := L.agrees (show small ⊆ large from fun _ m => List.mem_cons_of_mem _ m)
  rw [early,later] at law
  exact (by decide +kernel : ¬ Alphabet.equal small (term []) (term (natural.images large))) law

/-- Only one finite set of argument values is needed for each use,
even for assignments that introduce fresh operators at unbounded indices. -/
theorem simultaneous (σ : ContextSubstitution.Assignment) (x : Pattern) :
    let a := SignatureActions.restrict interpret natural
    (a.comp a).read (ContextSubstitution.substitute σ x) =
      ContextSubstitution.substitute (interpret ∘ interpret ∘ σ) (interpret (interpret x)) := by
  simp only [SignatureActions.natural, SignatureActions.read_comp, SignatureActions.read_restrict,
    Function.comp_def]

#print axioms incompatible_tables
#print axioms simultaneous
#print axioms no_global_support
#print axioms no_single_table
#print axioms each_signature
#print axioms binder_shift

end Mettapedia.Validation.GSLT.OperationImages
