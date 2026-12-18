module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.NativeResultTrinity
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ScopedAnswerConversion

/-!
# Conversion and open result graphs

Interpreting the answers after conversion gives a second comparison
on the same programs and typed results. The two comparisons identify
different inputs. A failure at an open index need not persist through
a substitution that identifies the two indices.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.NativeResultConversion

open _root_.CategoryTheory Opposite
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId
open Mettapedia.Languages.MeTTa.PrimeCandidates
open SharedJudgmentFragment DeclarationBased
open Presentation FormationSensitiveContextual ScopedComputation
open Mettapedia.Computability.ComputationalTrinity
open Mettapedia.CategoryTheory.OccurrenceGraphs
open NativeResultTrinity

abbrev regular : FormationSensitive.UniverseRegularity common.rules := OpaqueRelatorExtension.universes
abbrev Space := graphs (Answers.points common.rules)

def byRun : Programs ⟶ Space where
  app Γ := TypeCat.ofHom (fun p => Answers.meaning Γ.unop (byExecution p))
  naturality {X Y} f := by
    apply ConcreteCategory.hom_ext
    intro x
    have mem : Answers.Legal X.unop (byExecution x) :=
      (representable_iff _).mpr ⟨x,rfl⟩
    exact (congrArg (Answers.meaning Y.unop) (NatTrans.naturality_apply machine f x)).trans
      (Answers.legal_commutes regular f.unop _ mem).symm

def comparison : Comparison C where
  program := Programs
  logic := Logic
  space := Space
  programToLogic := logic
  logicToSpace := Answers.classes regular
  programToSpace := byRun
  coherence := by
    apply NatTrans.ext
    funext X
    apply ConcreteCategory.hom_ext
    intro p
    exact congrArg (Answers.meaning X.unop) (agrees p).symm

open NativeExamples (older newer ground signature)

def collapse : openContext ⟶ openContext :=
  ⟨fun _ => newer, by
    intro i
    exact Fin.cases (.var 0) (fun j => Fin.cases (.var 0) (fun z => Fin.elim0 z) j) i⟩

def wrong : Answers.PairAt openContext := (signature.result .reflexivity newer, .refl older)

theorem failed : ¬ FormationSensitive.Typing common.rules openContext.raw wrong.2 wrong.1 :=
  OpaqueRelatorScopedComputation.wrong_selected_index_not_admitted
    HOLNativeRelatorCompatibility.opacity

theorem repaired : FormationSensitive.Typing common.rules openContext.raw
    (subst collapse.substitution wrong.2) (subst collapse.substitution wrong.1) :=
  .reflIntro (.var 0)

theorem no_raw_naturality :
    ¬ ∀ g, push (fun q => QTerm.reindex q collapse) (Answers.meaning openContext g) =
      Answers.meaning openContext (push (Answers.reindexPair collapse) g) := by
  intro h
  exact failed (((Answers.commute_iff regular _).mp h) wrong repaired)

/-- No selection of a normal form is needed to compare two
independently admitted literal programs at the two observations. -/
def single {Γ : C} {A t : Tower.Tm Γ.arity}
    (h : FormationSensitive.Typing common.rules Γ.raw t A) : Inputs Γ :=
  ⟨.returnValue t,A,.returnValue h⟩

theorem single_run {Γ : C} {A t : Tower.Tm Γ.arity}
    (h : FormationSensitive.Typing common.rules Γ.raw t A) :
    byExecution (single (Γ := Γ) h) = graph [(A,t)] := by
  rw [agrees]
  change graph [(A,subst ids t)] = _
  rw [subst_ids]

section Selection

open ReviewPresheaf (source closed fill byProjection)
open PolarizedNeedInferenceService (Wire)

abbrev collapseMeaning : Logic ⟶ Space := Answers.classes regular

def generic : Answers source :=
  ⟨NativeWireData.dataType,[.var 0], by simp, by
    intro x h
    rw [List.mem_singleton.mp h]
    exact .var 0⟩

def literal (x : Wire) : Answers closed :=
  ⟨NativeWireData.dataType,[NativeWireData.encode x], by simp, by
    intro t h
    rw [List.mem_singleton.mp h]
    exact HOLNativeRelatorCompatibility.wire_typing (NativeWireData.encode_typing _ x)⟩

theorem at_literal (x : Wire) : generic.reindex (fill x) = literal x := rfl

theorem classes_agree (a : Answers source) (x : Wire) :
    collapseMeaning.app (op closed) (a.reindex (fill x)) =
      collapseMeaning.app (op closed) (a.reindex (byProjection x)) := by
  have pointwise := (quotientProjection_map_eq_iff ..).mp (ReviewPresheaf.quotient_identifies x)
  have f (k : closed ⟶ source) :
      collapseMeaning.app (op closed) (a.reindex k) =
        push (fun q => QTerm.reindex q k) (collapseMeaning.app (op source) a) :=
    NatTrans.naturality_apply collapseMeaning k.op a
  rw [f,f]
  exact congrArg (fun act => push act (collapseMeaning.app (op source) a))
    (funext fun q => q.reindex_pointwise pointwise)

/-- Any natural operation producing raw batches and equalizing
conversion already identifies every pair of closed literal inputs.
The test uses only one literal/projected pair of substitutions. -/
theorem equalizes_literals (N : Logic ⟶ Logic)
    (descends : ∀ Γ (a b : Answers Γ),
      collapseMeaning.app (op Γ) a = collapseMeaning.app (op Γ) b →
        N.app (op Γ) a = N.app (op Γ) b) (x y : Wire) :
    N.app (op closed) (literal x) = N.app (op closed) (literal y) := by
  let before : Answers source := N.app (op source) generic
  have natural (f : closed ⟶ source) :
      N.app (op closed) (generic.reindex f) = before.reindex f :=
    NatTrans.naturality_apply N f.op generic
  let test : Wire := .natural 0
  have same := descends closed _ _ (classes_agree generic test)
  rw [natural, natural] at same
  rw [← at_literal, ← at_literal, natural, natural]
  apply Answers.refine_test _ _ _ _ _ same
  intro i
  refine Fin.cases ?_ (fun j => Fin.elim0 j) i
  intro h
  change NativeWireData.encode (n := 0) (.natural 0) = Tm.snd _ at h
  simp [NativeWireData.encode] at h

theorem literal_injective :
    Function.Injective (fun x => collapseMeaning.app (op closed) (literal x)) := by
  intro x y same
  have covers := ((Answers.equality_iff regular (literal x) (literal y)).mp same).1
  obtain ⟨b,hb,related⟩ := covers 0 (NativeWireData.dataType,NativeWireData.encode x) rfl
  change some (NativeWireData.dataType,NativeWireData.encode y) = some b at hb
  obtain rfl := Option.some.inj hb
  exact (NativeWireRelatorReflection.literal_conv_iff (n := 0) x y).mp
    ((OpaqueRelatorExtension.conversion_iff HOLNativeRelatorCompatibility.opacity).mp related.2)

abbrev attained := (Subfunctor.range collapseMeaning).toFunctor
abbrev represent : Logic ⟶ attained := Subfunctor.toRange collapseMeaning

/-- Not even a section restricted to the attained semantic points
exists, if the selected raw terms must commute with substitution. -/
theorem no_section (choose : attained ⟶ Logic) : choose ≫ represent ≠ 𝟙 attained := by
  intro sectionLaw
  have invariant (Γ : C) (a b : Answers Γ)
      (same : collapseMeaning.app (op Γ) a = collapseMeaning.app (op Γ) b) :
      (represent ≫ choose).app (op Γ) a = (represent ≫ choose).app (op Γ) b :=
    congrArg (choose.app (op Γ)) (Subtype.ext same)
  have read (x : Wire) :
      represent.app (op closed) ((represent ≫ choose).app (op closed) (literal x)) =
        represent.app (op closed) (literal x) :=
    congrArg (fun t : attained ⟶ attained => t.app (op closed)
      (represent.app (op closed) (literal x))) sectionLaw
  have bad := congrArg (represent.app (op closed))
    (equalizes_literals (represent ≫ choose) invariant (.natural 0) (.natural 1))
  rw [read,read] at bad
  have impossible : (.natural 0 : Wire) = .natural 1 := literal_injective (congrArg Subtype.val bad)
  cases impossible

/-- Every attained point is programmable, even by a canonical
choice tree. Existence at each input is strictly weaker than a
substitution-preserving choice of implementations. -/
theorem pointwise (Γ : C) (y : attained.obj (op Γ)) :
    ∃ p : Inputs Γ, normal.holds (op Γ) p ∧ byRun.app (op Γ) p = y.val := by
  obtain ⟨q,a,rfl⟩ := y
  let p := Answers.reify NativeExamples.signature a
  refine ⟨p,normal_reify a,?_⟩
  have eq := NatTrans.congr_app comparison.coherence (op Γ)
  have coherent := congrArg (fun t : Programs.obj (op Γ) ⟶ Space.obj (op Γ) => t p) eq
  exact coherent.symm.trans (congrArg (collapseMeaning.app (op Γ))
    (Answers.collect_reify handler false [] safe a))

theorem no_program_selection (choose : attained ⟶ Programs) :
    ¬ ∀ Γ (y : attained.obj (op Γ)),
      byRun.app (op Γ) (choose.app (op Γ) y) = y.val := by
  intro selection
  apply no_section (choose ≫ logic)
  apply NatTrans.ext
  funext Γ
  apply ConcreteCategory.hom_ext
  intro x
  apply Subtype.ext
  have eq := comparison.coherence_apply Γ (choose.app Γ x)
  exact eq.trans (selection Γ.unop x)

end Selection

end Mettapedia.Languages.MeTTa.PrimeComparisons.NativeResultConversion
