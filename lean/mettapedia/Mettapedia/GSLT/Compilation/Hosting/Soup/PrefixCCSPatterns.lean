module

public import Mettapedia.GSLT.Compilation.Hosting.Soup.BagRuleSteps
public import Mettapedia.GSLT.Compilation.Hosting.Soup.PrefixCCS

/-!
# Prefix CCS: the terms of the presentation as patterns of the language definition

The derived presentation of prefix CCS has typed closed terms; the language definition `ccsPrefix` has patterns, its
equations (the laws its bag declares) and its step. This module reads the first as the second.

* **Reading** (`Ccs.read`): the pattern of a term, in the language definition's own constructors. A member list
  reads as the bag of its members, and parallel composition as that bag.
* **The patterns read** (`Ccs.IsProc`, `Ccs.IsName`, `Ccs.isProc_read`): the grammar of the language definition, as
  predicates on patterns. They are sorted (`Ccs.admissible_of_isProc`), so the normal form decides the equations on
  them (`Ccs.equiv_of_components`).
* **The equations keep the grammar** (`Ccs.kinds_of_equiv`): a pattern equivalent to a process is a process, in
  both directions of every law, in every context.
* **Components** (`Ccs.components_read`): the normal components of the pattern of a term are the normal forms of the
  patterns of its members.
* **Names** (`Ccs.normal_of_isName`, `Ccs.read_name_injective`): no law applies inside a name; equal patterns come
  from equal names.
* Negative examples: a name is no process (`Ccs.name_not_proc`); the two arrangements of a bag under a prefix are
  different terms with one normal form (`Ccs.arranged_distinct`, `Ccs.arranged_normal`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Soup

open Mettapedia.GSLT
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.ContextualStep (BasePremiseEvaluator)
open Mettapedia.OSLF.MeTTaIL.DerivedContexts (OneHoleContext)
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.EquationSemantics
open Mettapedia.GSLT.LanguageDef.BagNormalForm
open Mettapedia.GSLT.Compilation.BagRewritesOnTheStep (bag)
open LanguageSteps

namespace Ccs

/-! ## Reading terms as patterns -/

section Reading

variable {V : Type} {D : V → MetaArity sig}

/-- The pattern of a former applied to the patterns of its arguments. A member list reads as the bag of its
members. -/
def build : {s : Srt} → (signature sig D).Op s → List Pattern → Pattern
  | _, .inl Op.nil, _ => .apply "CNil" []
  | _, .inl Op.par, [l] => l
  | _, .inl Op.act, [a, p] => .apply "CAct" [a, p]
  | _, .inl Op.coact, [a, p] => .apply "CCoAct" [a, p]
  | _, .inl Op.tau, [p] => .apply "CTau" [p]
  | _, .inl Op.zero, _ => .apply "NZero" []
  | _, .inl Op.next, [a] => .apply "NNext" [a]
  | _, .inl Op.lnil, _ => bag []
  | _, .inl Op.lcons, [p, l] => bag (p :: splice l)
  | _, _, _ => .fvar "unknown"

mutual
  /-- **The pattern of a term**, in the constructors of the language definition. -/
  def read : {Γ : Ctx sig} → {s : Srt} → Term (signature sig D) Γ s → Pattern
    | _, _, .var _ => .fvar "variable"
    | _, _, .op o args => build o (readArgs args)

  /-- The patterns of the arguments, in order. -/
  def readArgs : {as : List (List Srt × Srt)} → {Γ : Ctx sig} → Args (signature sig D) as Γ → List Pattern
    | _, _, .nil => []
    | _, _, .cons head tail => read head :: readArgs tail
end

mutual
  /-- The number of formers of a term. -/
  def size : {Γ : Ctx sig} → {s : Srt} → Term (signature sig D) Γ s → ℕ
    | _, _, .var _ => 0
    | _, _, .op _ args => sizeArgs args + 1

  /-- The number of formers of the arguments. -/
  def sizeArgs : {as : List (List Srt × Srt)} → {Γ : Ctx sig} → Args (signature sig D) as Γ → ℕ
    | _, _, .nil => 0
    | _, _, .cons head tail => size head + sizeArgs tail
end

end Reading

theorem read_unitT : read (former.unitT : ClosedTerm sig former.proc) = .apply "CNil" [] := rfl

theorem read_bagT (l : ClosedTerm sig former.list) : read (former.bagT l) = read l := rfl

theorem read_nilT : read (former.nilT : ClosedTerm sig former.list) = bag [] := rfl

theorem read_consT (p : ClosedTerm sig former.proc) (l : ClosedTerm sig former.list) :
    read (former.consT p l) = bag (read p :: splice (read l)) := rfl

theorem read_actT (a : ClosedTerm sig Srt.name) (p : ClosedTerm sig former.proc) :
    read (actT a p) = .apply "CAct" [read a, read p] := rfl

theorem read_coactT (a : ClosedTerm sig Srt.name) (p : ClosedTerm sig former.proc) :
    read (coactT a p) = .apply "CCoAct" [read a, read p] := rfl

theorem read_tauT (p : ClosedTerm sig former.proc) : read (tauT p) = .apply "CTau" [read p] := rfl

/-! ## The shapes of closed terms -/

/-- A closed process is the null process, a bag, or a prefix. -/
theorem proc_shape : ∀ v : ClosedTerm sig Srt.proc,
    v = former.unitT ∨ (∃ l, v = former.bagT l) ∨ (∃ a p, v = actT a p) ∨ (∃ a p, v = coactT a p) ∨
      ∃ p, v = tauT p
  | .var v => nomatch v
  | .op (.inl Op.nil) .nil => .inl rfl
  | .op (.inl Op.par) (.cons l .nil) => .inr (.inl ⟨l, rfl⟩)
  | .op (.inl Op.act) (.cons a (.cons p .nil)) => .inr (.inr (.inl ⟨a, p, rfl⟩))
  | .op (.inl Op.coact) (.cons a (.cons p .nil)) => .inr (.inr (.inr (.inl ⟨a, p, rfl⟩)))
  | .op (.inl Op.tau) (.cons p .nil) => .inr (.inr (.inr (.inr ⟨p, rfl⟩)))
  | .op (.inr o) _ => o.key.elim

/-- A closed member list is empty or has a first member. -/
theorem list_shape : ∀ l : ClosedTerm sig Srt.list, l = former.nilT ∨ ∃ p l', l = former.consT p l'
  | .var v => nomatch v
  | .op (.inl Op.lnil) .nil => .inl rfl
  | .op (.inl Op.lcons) (.cons p (.cons l .nil)) => .inr ⟨p, l, rfl⟩
  | .op (.inr o) _ => o.key.elim

/-- **A member is a prefix.** -/
theorem member_shape {v : ClosedTerm sig former.proc} (isMember : former.IsMember v) :
    (∃ a p, v = actT a p) ∨ (∃ a p, v = coactT a p) ∨ ∃ p, v = tauT p := by
  rcases proc_shape v with rfl | ⟨l, rfl⟩ | shape
  · exact absurd rfl isMember.1
  · rcases list_shape l with rfl | ⟨p, l', rfl⟩
    · exact absurd rfl isMember.2.1
    · exact absurd rfl (isMember.2.2 p l')
  · exact shape

/-! ## The grammar, on patterns -/

/-- **The patterns of names**: `a`, and `n'` for a name `n`. -/
inductive IsName : Pattern → Prop
  | zero : IsName (.apply "NZero" [])
  | next {a : Pattern} : IsName a → IsName (.apply "NNext" [a])

/-- **The patterns of processes**: the null process, the prefixes, and the bags of processes. -/
inductive IsProc : Pattern → Prop
  | nil : IsProc (.apply "CNil" [])
  | act {a p : Pattern} : IsName a → IsProc p → IsProc (.apply "CAct" [a, p])
  | coact {a p : Pattern} : IsName a → IsProc p → IsProc (.apply "CCoAct" [a, p])
  | tau {p : Pattern} : IsProc p → IsProc (.apply "CTau" [p])
  | par {elements : List Pattern} : (∀ element ∈ elements, IsProc element) → IsProc (bag elements)

/-- What the pattern of a closed term of each sort is. -/
def Reads : Srt → Pattern → Prop
  | .proc, pattern => IsProc pattern
  | .name, pattern => IsName pattern
  | .list, pattern => ∃ elements, pattern = bag elements ∧ ∀ element ∈ elements, IsProc element

/-- **Reading lands in the grammar.** -/
theorem reads_read : ∀ {s : Srt} (t : ClosedTerm sig s), Reads s (read t)
  | _, .var v => nomatch v
  | _, .op (.inl Op.nil) .nil => IsProc.nil
  | _, .op (.inl Op.par) (.cons l .nil) => by
      obtain ⟨elements, shape, all⟩ := reads_read l
      have whole : IsProc (read l) := shape ▸ IsProc.par all
      exact whole
  | _, .op (.inl Op.act) (.cons a (.cons p .nil)) => IsProc.act (reads_read a) (reads_read p)
  | _, .op (.inl Op.coact) (.cons a (.cons p .nil)) => IsProc.coact (reads_read a) (reads_read p)
  | _, .op (.inl Op.tau) (.cons p .nil) => IsProc.tau (reads_read p)
  | _, .op (.inl Op.zero) .nil => IsName.zero
  | _, .op (.inl Op.next) (.cons a .nil) => IsName.next (reads_read a)
  | _, .op (.inl Op.lnil) .nil => ⟨[], rfl, fun _ inside => absurd inside List.not_mem_nil⟩
  | _, .op (.inl Op.lcons) (.cons p (.cons l .nil)) => by
      obtain ⟨elements, shape, all⟩ := reads_read l
      refine ⟨read p :: elements, ?_, ?_⟩
      · have unfolded : read (former.consT p l) = bag (read p :: splice (read l)) := rfl
        rw [shape] at unfolded
        exact unfolded
      · intro element inside
        rcases List.mem_cons.mp inside with rfl | later
        · exact reads_read p
        · exact all element later
  | _, .op (.inr o) _ => o.key.elim
termination_by s t => size t
decreasing_by all_goals (simp only [size, sizeArgs]; omega)

/-- The pattern of a closed process is a process. -/
theorem isProc_read (u : ClosedTerm sig former.proc) : IsProc (read u) := reads_read u

/-- The pattern of a closed name is a name. -/
theorem isName_read (a : ClosedTerm sig Srt.name) : IsName (read a) := reads_read a

/-- The pattern of a closed member list is a bag of processes. -/
theorem read_list (l : ClosedTerm sig former.list) :
    ∃ elements, read l = bag elements ∧ ∀ element ∈ elements, IsProc element := reads_read l

/-! ### Inversions -/

theorem isName_apply_inv {label : String} {arguments : List Pattern} (named : IsName (.apply label arguments)) :
    (label = "NZero" ∧ arguments = []) ∨ ∃ a, label = "NNext" ∧ arguments = [a] ∧ IsName a := by
  cases named with
  | zero => exact .inl ⟨rfl, rfl⟩
  | next inner => exact .inr ⟨_, rfl, rfl, inner⟩

theorem isProc_apply_inv {label : String} {arguments : List Pattern} (holds : IsProc (.apply label arguments)) :
    (label = "CNil" ∧ arguments = []) ∨
      (∃ a p, label = "CAct" ∧ arguments = [a, p] ∧ IsName a ∧ IsProc p) ∨
      (∃ a p, label = "CCoAct" ∧ arguments = [a, p] ∧ IsName a ∧ IsProc p) ∨
      ∃ p, label = "CTau" ∧ arguments = [p] ∧ IsProc p := by
  cases holds with
  | nil => exact .inl ⟨rfl, rfl⟩
  | act named inner => exact .inr (.inl ⟨_, _, rfl, rfl, named, inner⟩)
  | coact named inner => exact .inr (.inr (.inl ⟨_, _, rfl, rfl, named, inner⟩))
  | tau inner => exact .inr (.inr (.inr ⟨_, rfl, rfl, inner⟩))

theorem isProc_collection_inv {kind : CollType} {elements : List Pattern} {rest : Option String}
    (holds : IsProc (.collection kind elements rest)) :
    kind = .hashBag ∧ rest = none ∧ ∀ element ∈ elements, IsProc element := by
  cases holds with
  | par all => exact ⟨rfl, rfl, all⟩

theorem not_isName_collection {kind : CollType} {elements : List Pattern} {rest : Option String} :
    ¬ IsName (.collection kind elements rest) := fun named => nomatch named

/-- The parts of an action prefix. -/
theorem isProc_act_inv {a p : Pattern} (holds : IsProc (.apply "CAct" [a, p])) : IsName a ∧ IsProc p := by
  rcases isProc_apply_inv holds with ⟨label, -⟩ | ⟨a', p', -, pair, named, inner⟩ | ⟨a', p', label, -⟩ |
    ⟨p', label, -⟩
  · exact absurd label (by decide)
  · injection pair with first tail
    injection tail with second _
    exact ⟨first ▸ named, second ▸ inner⟩
  · exact absurd label (by decide)
  · exact absurd label (by decide)

/-- The parts of a coaction prefix. -/
theorem isProc_coact_inv {a p : Pattern} (holds : IsProc (.apply "CCoAct" [a, p])) : IsName a ∧ IsProc p := by
  rcases isProc_apply_inv holds with ⟨label, -⟩ | ⟨a', p', label, -⟩ | ⟨a', p', -, pair, named, inner⟩ |
    ⟨p', label, -⟩
  · exact absurd label (by decide)
  · exact absurd label (by decide)
  · injection pair with first tail
    injection tail with second _
    exact ⟨first ▸ named, second ▸ inner⟩
  · exact absurd label (by decide)

/-- The continuation of a silent prefix. -/
theorem isProc_tau_inv {p : Pattern} (holds : IsProc (.apply "CTau" [p])) : IsProc p := by
  rcases isProc_apply_inv holds with ⟨label, -⟩ | ⟨a', p', label, -⟩ | ⟨a', p', label, -⟩ |
    ⟨p', -, single, inner⟩
  · exact absurd label (by decide)
  · exact absurd label (by decide)
  · exact absurd label (by decide)
  · injection single with first _
    exact first ▸ inner

/-- **Control**: the null process is no name. -/
theorem not_isName_nil : ¬ IsName (.apply "CNil" []) := by
  intro named
  rcases isName_apply_inv named with ⟨label, -⟩ | ⟨_, label, -⟩
  · exact absurd label (by decide)
  · exact absurd label (by decide)

/-! ## The language definition's bag -/

/-- The null process of the language definition. -/
def nilRule : GrammarRule := ccsPrefix.terms[0]

/-- Parallel composition of the language definition: its bag. -/
def parRule : GrammarRule := ccsPrefix.terms[1]

/-- The action prefix of the language definition. -/
def actRule : GrammarRule := ccsPrefix.terms[2]

/-- The coaction prefix of the language definition. -/
def coactRule : GrammarRule := ccsPrefix.terms[3]

/-- The silent prefix of the language definition. -/
def tauRule : GrammarRule := ccsPrefix.terms[4]

/-- The first name of the language definition. -/
def zeroRule : GrammarRule := ccsPrefix.terms[5]

/-- The next name of the language definition. -/
def nextRule : GrammarRule := ccsPrefix.terms[6]

/-- **The static laws of prefix CCS are those of its bag**, with the null process as unit, on bare bags. -/
theorem laws : BareBagTheory ccsPrefix parRule (some "CNil") :=
  (bagTheory_of_check (by decide +kernel)).asBare rfl

/-- The declared algebra of the language definition is the bag's, with the null process as unit. -/
theorem algebra_facts {rule : GrammarRule} {kind : CollType} {algebra : CollectionAlgebra}
    (declared : AlgebraRule ccsPrefix rule kind algebra) :
    kind = .hashBag ∧ ∀ unit, algebra.unit = some unit → unit = "CNil" := by
  obtain ⟨name, shape⟩ := declared.selfSorted
  obtain ⟨rfl, rfl, -⟩ := laws.toBagPresentation.eq_bag_of_collectionParameter declared.authored shape
  refine ⟨rfl, fun unit unitIs => ?_⟩
  have same : some algebra = some ({ flatten := true, unit := some "CNil" } : CollectionAlgebra) :=
    declared.declared.symm
  obtain rfl := Option.some.inj same
  exact (Option.some.inj unitIs).symm

/-! ## The grammar is sorted -/

section Sorting

variable {free : FreeTypeContext}

/-- A typed constructor application has the sort of a declared constructor with its label. -/
theorem hasType_apply_inv {bound : List TypeExpr} {label : String} {arguments : List Pattern} {type : TypeExpr}
    (typed : HasType ccsPrefix free bound (.apply label arguments) type) :
    ∃ rule ∈ ccsPrefix.terms, rule.label = label ∧ type = .base rule.category := by
  generalize same : Pattern.apply label arguments = pattern at typed
  cases typed with
  | constructor member _ _ =>
      injection same with labels _
      exact ⟨_, member, labels.symm, rfl⟩
  | bvar _ => cases same
  | fvar _ => cases same
  | lambda _ => cases same
  | multiLambda _ => cases same
  | subst _ _ => cases same
  | collection _ => cases same
  | collectionConstructor _ _ _ => cases same

/-- **Control**: a name is no process. -/
theorem name_not_proc {bound : List TypeExpr} {a : Pattern} (named : IsName a) :
    ¬ HasType ccsPrefix free bound a (.base "Proc") := by
  intro typed
  have separate : ∀ rule ∈ ccsPrefix.terms, rule.label = "NZero" ∨ rule.label = "NNext" →
      rule.category ≠ "Proc" := by decide
  cases named with
  | zero =>
      obtain ⟨rule, member, label, category⟩ := hasType_apply_inv typed
      exact separate rule member (.inl label) (TypeExpr.base.inj category).symm
  | next _ =>
      obtain ⟨rule, member, label, category⟩ := hasType_apply_inv typed
      exact separate rule member (.inr label) (TypeExpr.base.inj category).symm

/-- A name is sorted. -/
theorem admissible_of_isName {a : Pattern} (named : IsName a) :
    Admissible ccsPrefix free [] (.base "Name") a := by
  induction named with
  | zero =>
      refine ⟨?_, rfl, rfl⟩
      exact HasType.constructor (rule := zeroRule) (List.getElem_mem _)
        (by rintro ⟨_, _, _, shape⟩; cases shape) .nil
  | next _ inner =>
      refine ⟨?_, ?_, ?_⟩
      · exact HasType.constructor (rule := nextRule) (List.getElem_mem _)
          (by rintro ⟨_, _, _, shape⟩; cases shape) (.cons trivial rfl inner.typed .nil)
      · simpa [Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList] using inner.canonical
      · simpa [isObjectPattern, isObjectPatternList] using inner.object

/-- A bag of sorted processes is sorted. -/
theorem admissible_bag {elements : List Pattern}
    (all : ∀ element ∈ elements, Admissible ccsPrefix free [] (.base "Proc") element) :
    Admissible ccsPrefix free [] (.base "Proc") (bag elements) := by
  refine ⟨?_, ?_, ?_⟩
  · exact HasType.collectionConstructor (rule := parRule) (List.getElem_mem _) rfl
      (elementsHaveType_iff.mpr fun element inside => (all element inside).typed)
  · have pointwise := hasCanonicalBinderMetadataList_iff.mpr fun element inside => (all element inside).canonical
    simpa [Pattern.hasCanonicalBinderMetadata] using pointwise
  · have pointwise := isObjectPatternList_iff.mpr fun element inside => (all element inside).object
    simpa [isObjectPattern] using pointwise

/-- **A process is sorted.** -/
theorem admissible_of_isProc {p : Pattern} (holds : IsProc p) :
    Admissible ccsPrefix free [] (.base "Proc") p := by
  induction holds with
  | nil =>
      refine ⟨?_, rfl, rfl⟩
      exact HasType.constructor (rule := nilRule) (List.getElem_mem _)
        (by rintro ⟨_, _, _, shape⟩; cases shape) .nil
  | act named _ inner =>
      have name := admissible_of_isName (free := free) named
      refine ⟨?_, ?_, ?_⟩
      · exact HasType.constructor (rule := actRule) (List.getElem_mem _)
          (by rintro ⟨_, _, _, shape⟩; cases shape)
          (.cons trivial rfl name.typed (.cons trivial rfl inner.typed .nil))
      · simpa [Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList] using
          And.intro name.canonical inner.canonical
      · simpa [isObjectPattern, isObjectPatternList] using And.intro name.object inner.object
  | coact named _ inner =>
      have name := admissible_of_isName (free := free) named
      refine ⟨?_, ?_, ?_⟩
      · exact HasType.constructor (rule := coactRule) (List.getElem_mem _)
          (by rintro ⟨_, _, _, shape⟩; cases shape)
          (.cons trivial rfl name.typed (.cons trivial rfl inner.typed .nil))
      · simpa [Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList] using
          And.intro name.canonical inner.canonical
      · simpa [isObjectPattern, isObjectPatternList] using And.intro name.object inner.object
  | tau _ inner =>
      refine ⟨?_, ?_, ?_⟩
      · exact HasType.constructor (rule := tauRule) (List.getElem_mem _)
          (by rintro ⟨_, _, _, shape⟩; cases shape) (.cons trivial rfl inner.typed .nil)
      · simpa [Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList] using inner.canonical
      · simpa [isObjectPattern, isObjectPatternList] using inner.object
  | par _ inner => exact admissible_bag inner

end Sorting

/-! ## The equations keep the grammar -/

/-- The two kinds of pattern. -/
inductive Kind where
  | proc
  | name

/-- A pattern of a kind. -/
def Is : Kind → Pattern → Prop
  | .proc => IsProc
  | .name => IsName

theorem split_one {before after : List Pattern} {z a : Pattern} (same : before ++ z :: after = [a]) :
    before = [] ∧ z = a ∧ after = [] := by
  match before, same with
  | [], same =>
      injection same with head tail
      exact ⟨rfl, head, tail⟩
  | _ :: rest, same =>
      injection same with _ tail
      exact absurd tail (by simp)

theorem split_two {before after : List Pattern} {z a p : Pattern} (same : before ++ z :: after = [a, p]) :
    (before = [] ∧ z = a ∧ after = [p]) ∨ (before = [a] ∧ z = p ∧ after = []) := by
  match before, same with
  | [], same =>
      injection same with head tail
      exact .inl ⟨rfl, head, tail⟩
  | first :: rest, same =>
      injection same with head tail
      obtain ⟨rfl, rfl, rfl⟩ := split_one tail
      exact .inr ⟨by rw [head], rfl, rfl⟩

/-- **The kind at an argument of a constructor**: an argument has a kind, and any pattern of that kind may stand
for it. -/
theorem apply_inv {label : String} {before after : List Pattern} {z : Pattern} :
    ∀ kind, Is kind (.apply label (before ++ z :: after)) →
      ∃ inner, Is inner z ∧ ∀ y, Is inner y → Is kind (.apply label (before ++ y :: after))
  | .name, holds => by
      rcases isName_apply_inv holds with ⟨-, empty⟩ | ⟨a, rfl, single, named⟩
      · exact absurd empty (by simp)
      · obtain ⟨rfl, rfl, rfl⟩ := split_one single
        exact ⟨.name, named, fun y good => IsName.next good⟩
  | .proc, holds => by
      rcases isProc_apply_inv holds with ⟨-, empty⟩ | ⟨a, p, rfl, pair, named, inner⟩ |
        ⟨a, p, rfl, pair, named, inner⟩ | ⟨p, rfl, single, inner⟩
      · exact absurd empty (by simp)
      · rcases split_two pair with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact ⟨.name, named, fun y good => IsProc.act good inner⟩
        · exact ⟨.proc, inner, fun y good => IsProc.act named good⟩
      · rcases split_two pair with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact ⟨.name, named, fun y good => IsProc.coact good inner⟩
        · exact ⟨.proc, inner, fun y good => IsProc.coact named good⟩
      · obtain ⟨rfl, rfl, rfl⟩ := split_one single
        exact ⟨.proc, inner, fun y good => IsProc.tau good⟩

/-- **The kind at the hole of a context**: what fills a context of a kind has a kind, and any pattern of that kind
may fill it. -/
theorem fill_inv : ∀ (context : OneHoleContext) (kind : Kind) (x : Pattern), Is kind (context.fill x) →
    ∃ inner, Is inner x ∧ ∀ y, Is inner y → Is kind (context.fill y)
  | .hole, kind, _, holds => ⟨kind, holds, fun _ kept => kept⟩
  | .apply label before inner after, kind, x, holds => by
      obtain ⟨middle, atHole, rebuild⟩ := apply_inv kind holds
      obtain ⟨innermost, holdsInner, rebuildInner⟩ := fill_inv inner middle x atHole
      exact ⟨innermost, holdsInner, fun y good => rebuild _ (rebuildInner y good)⟩
  | .collection kindC before inner after rest, .name, x, holds => absurd holds not_isName_collection
  | .collection kindC before inner after rest, .proc, x, holds => by
      obtain ⟨rfl, rfl, all⟩ := isProc_collection_inv holds
      obtain ⟨innermost, holdsInner, rebuild⟩ :=
        fill_inv inner .proc x (all _ (List.mem_append_right _ List.mem_cons_self))
      refine ⟨innermost, holdsInner, fun y good => IsProc.par fun element inside => ?_⟩
      rcases List.mem_append.mp inside with early | late
      · exact all element (List.mem_append_left _ early)
      · rcases List.mem_cons.mp late with rfl | later
        · exact rebuild y good
        · exact all element (List.mem_append_right _ (List.mem_cons_of_mem _ later))
  | .lambda _ _, .proc, _, holds => nomatch holds
  | .lambda _ _, .name, _, holds => nomatch holds
  | .multiLambda _ _ _, .proc, _, holds => nomatch holds
  | .multiLambda _ _ _, .name, _, holds => nomatch holds
  | .substBody _ _, .proc, _, holds => nomatch holds
  | .substBody _ _, .name, _, holds => nomatch holds
  | .substReplacement _ _, .proc, _, holds => nomatch holds
  | .substReplacement _ _, .name, _, holds => nomatch holds

/-- **Each law of the bag relates processes to processes**, in both directions, and neither side is a name. -/
theorem derived_kinds {source target : Pattern} (derived : DerivedInstance ccsPrefix source target) :
    (IsProc source ↔ IsProc target) ∧ ¬ IsName source ∧ ¬ IsName target := by
  cases source, target, derived using DerivedInstance.casesBare laws.toBareBagPresentation.algebra_bare with
  | bagPerm _ _ permutation =>
      refine ⟨⟨fun holds => ?_, fun holds => ?_⟩, not_isName_collection, not_isName_collection⟩
      · exact IsProc.par fun element inside =>
          (isProc_collection_inv holds).2.2 element (permutation.mem_iff.mpr inside)
      · exact IsProc.par fun element inside =>
          (isProc_collection_inv holds).2.2 element (permutation.mem_iff.mp inside)
  | setPerm _ _ _ =>
      exact ⟨⟨fun holds => absurd (isProc_collection_inv holds).1 (by decide),
        fun holds => absurd (isProc_collection_inv holds).1 (by decide)⟩, not_isName_collection,
        not_isName_collection⟩
  | setDedup _ _ =>
      exact ⟨⟨fun holds => absurd (isProc_collection_inv holds).1 (by decide),
        fun holds => absurd (isProc_collection_inv holds).1 (by decide)⟩, not_isName_collection,
        not_isName_collection⟩
  | @flatten rule kind algebra pre inner post declared _ _ =>
      obtain ⟨rfl, -⟩ := algebra_facts declared
      refine ⟨⟨fun holds => ?_, fun holds => ?_⟩, not_isName_collection, not_isName_collection⟩
      · have all := (isProc_collection_inv holds).2.2
        refine IsProc.par fun element inside => ?_
        rcases List.mem_append.mp inside with early | late
        · rcases List.mem_append.mp early with first | nested
          · exact all element (List.mem_append_left _ first)
          · exact (isProc_collection_inv (all _ (List.mem_append_right _ List.mem_cons_self))).2.2 element nested
        · exact all element (List.mem_append_right _ (List.mem_cons_of_mem _ late))
      · have all := (isProc_collection_inv holds).2.2
        refine IsProc.par fun element inside => ?_
        rcases List.mem_append.mp inside with early | late
        · exact all element (List.mem_append_left _ (List.mem_append_left _ early))
        · rcases List.mem_cons.mp late with rfl | later
          · exact IsProc.par fun nested inNested =>
              all nested (List.mem_append_left _ (List.mem_append_right _ inNested))
          · exact all element (List.mem_append_right _ later)
  | @singleton rule kind algebra _ declared _ sorted =>
      obtain ⟨rfl, -⟩ := algebra_facts declared
      refine ⟨⟨fun holds => (isProc_collection_inv holds).2.2 target List.mem_cons_self,
        fun holds => IsProc.par fun inner inside => (List.mem_singleton.mp inside) ▸ holds⟩,
        not_isName_collection, fun named => ?_⟩
      obtain ⟨free, bound, typed⟩ := sorted
      obtain ⟨-, -, elements⟩ := bag_typing laws.toBareBagPresentation typed rfl
      exact name_not_proc named (elementsHaveType_iff.mp elements target List.mem_cons_self)
  | @unitElim rule kind algebra unit pre post declared unitIs _ =>
      obtain ⟨rfl, units⟩ := algebra_facts declared
      obtain rfl := units unit unitIs
      refine ⟨⟨fun holds => ?_, fun holds => ?_⟩, not_isName_collection, not_isName_collection⟩
      · have all := (isProc_collection_inv holds).2.2
        refine IsProc.par fun element inside => ?_
        rcases List.mem_append.mp inside with early | late
        · exact all element (List.mem_append_left _ early)
        · exact all element (List.mem_append_right _ (List.mem_cons_of_mem _ late))
      · have all := (isProc_collection_inv holds).2.2
        refine IsProc.par fun element inside => ?_
        rcases List.mem_append.mp inside with early | late
        · exact all element (List.mem_append_left _ early)
        · rcases List.mem_cons.mp late with rfl | later
          · exact IsProc.nil
          · exact all element (List.mem_append_right _ later)
  | @emptyUnit rule kind algebra unit declared unitIs _ =>
      obtain ⟨rfl, units⟩ := algebra_facts declared
      obtain rfl := units unit unitIs
      exact ⟨⟨fun _ => IsProc.nil, fun _ => IsProc.par fun _ inside => absurd inside List.not_mem_nil⟩,
        not_isName_collection, not_isName_nil⟩

/-- **The equations keep the grammar**: equivalent patterns are processes together, and names together. -/
theorem kinds_of_equiv {base : BasePremiseEvaluator} {x y : Pattern}
    (equivalent : EquationEquiv base ccsPrefix x y) : (IsProc x ↔ IsProc y) ∧ (IsName x ↔ IsName y) := by
  have transfer : ∀ (context : OneHoleContext) (first second : Pattern),
      (∀ kind, Is kind first → Is kind second) → ∀ kind, Is kind (context.fill first) →
        Is kind (context.fill second) := by
    intro context first second moves kind holds
    obtain ⟨inner, atHole, rebuild⟩ := fill_inv context kind first holds
    exact rebuild second (moves inner atHole)
  have same := equationEquiv_invariant (base := base) (language := ccsPrefix)
    (fun pattern => (IsProc pattern, IsName pattern))
    (fun context first second equal => by
      have procs : IsProc first ↔ IsProc second := iff_of_eq (congrArg Prod.fst equal)
      have names : IsName first ↔ IsName second := iff_of_eq (congrArg Prod.snd equal)
      have forward : ∀ kind, Is kind first → Is kind second
        | .proc => procs.mp
        | .name => names.mp
      have backward : ∀ kind, Is kind second → Is kind first
        | .proc => procs.mpr
        | .name => names.mpr
      exact Prod.ext
        (propext ⟨transfer context first second forward .proc, transfer context second first backward .proc⟩)
        (propext ⟨transfer context first second forward .name, transfer context second first backward .name⟩))
    (fun source target generator => by
      rcases generator with authored | derived
      · exact absurd authored (no_equationInstance_of_equations_eq_nil rfl source target)
      · obtain ⟨procs, notSource, notTarget⟩ := derived_kinds derived
        exact Prod.ext (propext procs)
          (propext ⟨fun named => absurd named notSource, fun named => absurd named notTarget⟩))
    equivalent
  exact ⟨iff_of_eq (congrArg Prod.fst same), iff_of_eq (congrArg Prod.snd same)⟩

/-! ## Normal forms and components -/

/-- The normal form of a pattern for the laws of parallel composition. -/
abbrev normal (pattern : Pattern) : Pattern := normalForm (some "CNil") pattern

/-- The normal components of a pattern. -/
abbrev components (pattern : Pattern) : Multiset Pattern := componentMultiset "CNil" pattern

/-- **On processes, the normal components decide the equations.** -/
theorem equiv_of_components (base : BasePremiseEvaluator) {s t : Pattern} (procS : IsProc s) (procT : IsProc t)
    (same : components s = components t) : EquationEquiv base ccsPrefix s t :=
  (equationEquiv_iff_componentMultiset_eq laws base (free := FreeTypeContext.empty)
    (admissible_of_isProc procS) (admissible_of_isProc procT) rfl).mpr same

/-- Equivalent patterns have the same normal components. -/
theorem components_of_equiv {base : BasePremiseEvaluator} {s t : Pattern}
    (equivalent : EquationEquiv base ccsPrefix s t) : components s = components t :=
  components_congr "CNil" (normalForm_eq_of_equationEquiv laws equivalent)

/-- **The components of the pattern of a term** are the normal forms of the patterns of its members. -/
theorem heats_components {u : ClosedTerm sig former.proc} {m : Multiset (ClosedTerm sig former.proc)} {n : ℕ}
    (heats : former.Heats u m n) : components (read u) = m.map fun v => normal (read v) := by
  induction heats with
  | unit => exact (components_unit "CNil").trans (Multiset.map_zero _).symm
  | empty => exact (components_bag "CNil" []).trans (Multiset.map_zero _).symm
  | @cons p l m n a b _ _ first rest =>
      obtain ⟨elements, shape, -⟩ := read_list l
      have whole : read (former.bagT (former.consT p l)) = bag (read p :: elements) := by
        have unfolded : read (former.bagT (former.consT p l)) = bag (read p :: splice (read l)) := rfl
        rw [shape] at unfolded
        exact unfolded
      have tail : read (former.bagT l) = bag elements := shape
      have split : components (bag (read p :: elements)) = components (read p) + components (bag elements) :=
        (components_bag "CNil" (read p :: elements)).trans
          (List.sum_cons.trans (congrArg (components (read p) + ·) (components_bag "CNil" elements).symm))
      have onTail : components (bag elements) = n.map fun v => normal (read v) := tail ▸ rest
      exact (congrArg components whole).trans
        (split.trans ((congrArg₂ (· + ·) first onTail).trans (Multiset.map_add _ _ _).symm))
  | @member v isMember =>
      rcases member_shape isMember with ⟨a, p, rfl⟩ | ⟨a, p, rfl⟩ | ⟨p, rfl⟩
      · have shape : normal (read (actT a p)) = .apply "CAct" ([read a, read p].map normal) :=
          normalForm_apply _ _ _
        exact (components_apply "CNil" (Or.inl (by decide))).trans
          ((congrArg (fun x : Pattern => ({x} : Multiset Pattern)) shape.symm).trans
            (Multiset.map_singleton _ _).symm)
      · have shape : normal (read (coactT a p)) = .apply "CCoAct" ([read a, read p].map normal) :=
          normalForm_apply _ _ _
        exact (components_apply "CNil" (Or.inl (by decide))).trans
          ((congrArg (fun x : Pattern => ({x} : Multiset Pattern)) shape.symm).trans
            (Multiset.map_singleton _ _).symm)
      · have shape : normal (read (tauT p)) = .apply "CTau" ([read p].map normal) := normalForm_apply _ _ _
        exact (components_apply "CNil" (Or.inl (by decide))).trans
          ((congrArg (fun x : Pattern => ({x} : Multiset Pattern)) shape.symm).trans
            (Multiset.map_singleton _ _).symm)

/-- The components of the pattern of a term, by its members. -/
theorem components_read (u : ClosedTerm sig former.proc) :
    components (read u) = (former.members u).map fun v => normal (read v) :=
  heats_components (former.heats_members u)

/-! ## Names -/

/-- **No law applies inside a name.** -/
theorem normal_of_isName {a : Pattern} (named : IsName a) : normal a = a := by
  induction named with
  | zero => exact normalForm_apply _ _ _
  | next _ inner =>
      exact (normalForm_apply _ _ _).trans (congrArg (fun inside : Pattern => Pattern.apply "NNext" [inside]) inner)

/-- **Equal patterns come from equal names.** -/
theorem read_name_injective : ∀ a b : ClosedTerm sig Srt.name, read a = read b → a = b
  | .var v, _, _ => nomatch v
  | .op (.inr o) _, _, _ => o.key.elim
  | .op (.inl Op.zero) .nil, .var v, _ => nomatch v
  | .op (.inl Op.zero) .nil, .op (.inr o) _, _ => o.key.elim
  | .op (.inl Op.zero) .nil, .op (.inl Op.zero) .nil, _ => rfl
  | .op (.inl Op.zero) .nil, .op (.inl Op.next) (.cons b .nil), same => by
      have unfolded : Pattern.apply "NZero" [] = Pattern.apply "NNext" [read b] := same
      injection unfolded with labels _
      exact absurd labels (by decide)
  | .op (.inl Op.next) (.cons a .nil), .var v, _ => nomatch v
  | .op (.inl Op.next) (.cons a .nil), .op (.inr o) _, _ => o.key.elim
  | .op (.inl Op.next) (.cons a .nil), .op (.inl Op.zero) .nil, same => by
      have unfolded : Pattern.apply "NNext" [read a] = Pattern.apply "NZero" [] := same
      injection unfolded with labels _
      exact absurd labels (by decide)
  | .op (.inl Op.next) (.cons a .nil), .op (.inl Op.next) (.cons b .nil), same => by
      have unfolded : Pattern.apply "NNext" [read a] = Pattern.apply "NNext" [read b] := same
      injection unfolded with _ arguments
      injection arguments with inner _
      rw [read_name_injective a b inner]
termination_by a => size a
decreasing_by
  simp only [size, sizeArgs]
  omega

/-! ## Controls -/

/-- `a.{τ.0 | a.0}`: a prefix over a bag in one arrangement. -/
def arrangedLeft : ClosedTerm sig former.proc :=
  actT zeroT (former.bagOf [tauT former.unitT, actT zeroT former.unitT])

/-- `a.{a.0 | τ.0}`: the same prefix over the other arrangement. -/
def arrangedRight : ClosedTerm sig former.proc :=
  actT zeroT (former.bagOf [actT zeroT former.unitT, tauT former.unitT])

/-- The pattern of the first arrangement. -/
theorem read_arrangedLeft : read arrangedLeft =
    .apply "CAct" [.apply "NZero" [], bag [.apply "CTau" [.apply "CNil" []],
      .apply "CAct" [.apply "NZero" [], .apply "CNil" []]]] := rfl

/-- The pattern of the second arrangement. -/
theorem read_arrangedRight : read arrangedRight =
    .apply "CAct" [.apply "NZero" [], bag [.apply "CAct" [.apply "NZero" [], .apply "CNil" []],
      .apply "CTau" [.apply "CNil" []]]] := rfl

/-- **Control**: the two arrangements are different terms. -/
theorem arranged_distinct : arrangedLeft ≠ arrangedRight := by
  intro same
  have patterns := congrArg read same
  rw [read_arrangedLeft, read_arrangedRight] at patterns
  injection patterns with _ arguments
  injection arguments with _ tail
  injection tail with bags _
  injection bags with _ elements _
  injection elements with first _
  injection first with labels _
  exact absurd labels (by decide)

/-- **The laws apply under a prefix**: the normal form of a prefix over a bag of two does not depend on the
arrangement. -/
theorem normal_act_bag (a x y : Pattern) :
    normal (.apply "CAct" [a, bag [x, y]]) = normal (.apply "CAct" [a, bag [y, x]]) := by
  have inner : normal (bag [x, y]) = normal (bag [y, x]) :=
    (componentMultiset_eq_iff_normalForm_eq "CNil" _ _).mp (by
      rw [components_bag, components_bag]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      exact add_comm _ _)
  exact (normalForm_apply (some "CNil") "CAct" [a, bag [x, y]]).trans
    ((congrArg (fun inside : Pattern => Pattern.apply "CAct" [normal a, inside]) inner).trans
      (normalForm_apply (some "CNil") "CAct" [a, bag [y, x]]).symm)

/-- **Control**: their patterns have one normal form: the language's equations apply under a prefix. -/
theorem arranged_normal : normal (read arrangedLeft) = normal (read arrangedRight) := by
  rw [read_arrangedLeft, read_arrangedRight]
  exact normal_act_bag _ _ _

#print axioms reads_read
#print axioms laws
#print axioms admissible_of_isProc
#print axioms kinds_of_equiv
#print axioms equiv_of_components
#print axioms components_read
#print axioms read_name_injective
#print axioms arranged_distinct
#print axioms arranged_normal

end Ccs

end Mettapedia.GSLT.Compilation.Hosting.Soup
