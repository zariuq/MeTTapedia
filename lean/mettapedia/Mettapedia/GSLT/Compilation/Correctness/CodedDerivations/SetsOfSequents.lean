module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Semantics
public import Mettapedia.GSLT.LanguageDef.SchemeSubstitution

/-!
# Sets of sequents and inferences in numbers

A page derives a sequent if every set of sequents that is closed under its inferences contains it. Where the inferences
are given in numbers, one can say in numbers whether a set is closed.

* `InferenceCode.KeptBy`: a set of sequents keeps an inference in numbers if it has the conclusion wherever it has the
  premises, whatever terms stand for the unknowns.
* `closed_iff_kept`: a set is closed under a page exactly if it has all hypotheses and keeps the inferences of the page
  in numbers.
* `closed_text_iff`: the same for a text.
* `keptBy_iff_plain`: for inferences whose premises have no variables and no hypotheses this can be said for one context
  at a time.
* `closed_text_of_keeps`: a set that is given in numbers is closed if it keeps the inferences for all trees, whether
  they are terms or not.
* `InferenceCode.KeptBy.has`: what a plain inference concludes is a judgment again.
* `Page.AsksFor`: what a page asks for a question, one premise after the other. A judgment that no premise assumes is
  not assumed on the way (`hypotheses_asked`).

So there are two uses. A set that is closed under a text keeps its inferences in numbers, and this derives something.
And a set that keeps them contains everything that the text derives, so what is not in the set is not derived.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.CommonABT.Coding

variable {S : Signature} {Q K : Type} (E : Coding S Q K)

open Classical in
/-- The fields and the result of the operation with the number `k`, if there is one. -/
noncomputable def fieldsOf (k : K) : Option (List (List Q × Q) × Q) :=
  if h : ∃ p, E.head p = k then some (E.declared h.choose) else none

theorem fieldsOf_head (p : Head S) : E.fieldsOf (E.head p) = some (E.declared p) := by
  have there : ∃ p', E.head p' = E.head p := ⟨p, rfl⟩
  unfold fieldsOf
  split
  · rename_i h
    exact congrArg (fun p => some (E.declared p)) (E.head_injective h.choose_spec)
  · rename_i none
    exact (none there).elim

theorem exists_head (k : K) (x : List (List Q × Q) × Q) (found : E.fieldsOf k = some x) :
    ∃ p, E.head p = k ∧ E.declared p = x := by
  unfold fieldsOf at found
  split at found
  · rename_i h
    exact ⟨_, h.choose_spec, Option.some.inj found⟩
  · cases found

end Mettapedia.OSLF.Binding.CommonABT.Coding

namespace Mettapedia.GSLT.Compilation.Correctness.CodedDerivations

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme (fill lift_nothing)
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt)
open SortInstantiation (arities)
open GuardedPremises (Facts Query)
open ParametricSource (ParameterTerms)
open SuppliedJudgments
open JudgmentsWithProofs

/-! ## Values -/

section Values
variable {H : Sorts} {cs : Schemes H Constructor} {decl tests : Schemes H Relation} {N : Numbers H cs decl tests}
  {V : Type} {X : Places V} {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} {M : Places B.Names}
  {Ω : List (Ty H V)}

variable (B Ω) in
/-- **A value for an unknown**: the sorts of its variables, its own sort, and a term. -/
abbrev Value :=
  (a : List (Ty H V) × Ty H V) × Term (ParameterTerms (CollectionSplices.extend cs) B) (a.1 ++ Ω) a.2

variable (N X M) in
/-- The trees of values. -/
def valueTrees (us : List (Value B Ω)) : List Tree := us.map fun u => (coding N X M).tree u.2

variable (N X) in
/-- The sorts of values, in numbers. -/
def valueFields (us : List (Value B Ω)) : List Arity := us.map fun u => codeField N X.number u.1

theorem allSorted_values : ∀ us : List (Value B Ω), allSorted (coding N X M).fieldsOf
    (Ω.map (codeTy N.formers X.number)) (valueTrees N X M us) (valueFields N X us) = true
  | [] => rfl
  | u :: us => Bool.and_eq_true_iff.mpr ⟨List.map_append (f := codeTy N.formers X.number) ▸
      (coding N X M).sorted_tree (coding N X M).fieldsOf_head u.2, allSorted_values us⟩

theorem codeSequent_injective : Function.Injective (codeSequent (A := B) X M N) := by
  rintro ⟨Γ, hs, j⟩ ⟨Δ, is, i⟩ same
  obtain ⟨contexts, lists, conclusions⟩ := SequentCode.mk.inj same
  obtain rfl := List.map_injective_iff.mpr (codeTy_injective N.formers X) contexts
  obtain rfl := List.map_injective_iff.mpr (codeJudgment_injective N X M) lists
  obtain rfl := codeJudgment_injective N X M conclusions
  rfl

/-- A sequent belongs to a set exactly if it does in numbers. -/
theorem inNumbers_iff {D : Query (table decl tests) B → Prop} (q : Query (table decl tests) B) :
    InNumbers X M N D (codeSequent X M N q) ↔ D q :=
  ⟨fun holds => holds q rfl, fun holds _ same => codeSequent_injective same ▸ holds⟩

/-- Values of the right sorts are an instance of an inference. -/
theorem exists_instance_of_values {W : Type} (Y : Listed W)
    {F : Frame (Constructor.signature (CollectionSplices.extend cs) W)} (L : Listed F.Names) {τ : List (Ty H V)}
    {us : List (Value B Ω)} (count : τ.length = Y.all.length)
    (fields : valueFields N X us = (L.all.map fun n => codeField N Y.number (F.arity n)).map
      (fieldAt (τ.map (codeTy N.formers X.number)))) :
    ∃ (σ : W → Ty H V) (θ : RecordedProofs.Values (table decl tests) F B Ω σ),
      SortsAre N.formers Y.number X.number (τ.map (codeTy N.formers X.number)) σ ∧
        ValuesAre N X M L.number (valueTrees N X M us) θ := by
  have inside (w : W) : Y.number w < τ.length := by
    rw [count]
    exact (List.getElem?_eq_some_iff.mp (Y.found w)).1
  have known : SortsAre N.formers Y.number X.number (τ.map (codeTy N.formers X.number))
      fun w => τ[Y.number w]'(inside w) := fun w => by simp [inside w]
  have passes := allSorted_values (N := N) (X := X) (M := M) us
  have same : (L.all.map fun n => codeField N Y.number (F.arity n)).map
      (fieldAt (τ.map (codeTy N.formers X.number))) =
        (L.all.map fun n => ((F.arity n).1.map (Ty.subst fun w => τ[Y.number w]'(inside w)),
          (F.arity n).2.subst fun w => τ[Y.number w]'(inside w))).map (codeField N X.number) := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun n _ => fieldAt_codeField known _
  rw [fields, same] at passes
  obtain ⟨_, found⟩ := exists_values X M (coding N X M).exists_head passes
  have each (n : F.Names) := found (L.number n) _ (by rw [List.getElem?_map, L.found n]; rfl)
  choose θ valuesAre using each
  exact ⟨_, θ, known, valuesAre⟩

/-- **What a premise in numbers asks**, for these sorts and values, in a context and under hypotheses. -/
def PremiseCode.sequent (a : PremiseCode) (sorts : List SortCode) (values : List Tree) (Γ : List SortCode)
    (hs : List Tree) : SequentCode :=
  ⟨SortCode.substAll sorts a.binders ++ Γ,
    a.hypotheses.map (instanceOf sorts values a.binders.length) ++ hs.map (·.lift 0 a.binders.length),
    instanceOf sorts values a.binders.length a.judgment⟩

theorem codeSequent_premise {W : Type} {Y : Listed W}
    {F : Frame (Constructor.signature (CollectionSplices.extend cs) W)} {L : Listed F.Names} {sorts : List SortCode}
    {values : List Tree} {σ : W → Ty H V} {θ : RecordedProofs.Values (table decl tests) F B Ω σ}
    (known : SortsAre N.formers Y.number X.number sorts σ) (valuesAre : ValuesAre N X M L.number values θ)
    (a : Claim (CollectionSplices.extend cs) (table decl tests) decl F) (hs : Facts (table decl tests) B Ω) :
    codeSequent X M N (premise σ a.hypotheses (plain a.judgment) θ hs) =
      (codePremise N Y L a).sequent sorts values (Ω.map (codeTy N.formers X.number))
        (hs.map (codeJudgment N X M)) := by
  refine congr (congrArg₂ SequentCode.mk ?_ ?_) ?_
  · change (a.binders.map (Ty.subst σ) ++ Ω).map (codeTy N.formers X.number) =
      SortCode.substAll sorts (a.binders.map (codeTy N.formers Y.number)) ++ Ω.map (codeTy N.formers X.number)
    rw [List.map_append, code_binders known]
  · change (a.hypotheses.map (read (rs := table decl tests) σ θ a.binders) ++
        hs.map (·.weaken (a.binders.map (Ty.subst σ)))).map (codeJudgment N X M) =
      (a.hypotheses.map (codeScheme N Y.number L.number)).map
        (fill _ _ (a.binders.map (codeTy N.formers Y.number)).length) ++
        (hs.map (codeJudgment N X M)).map (·.lift 0 (a.binders.map (codeTy N.formers Y.number)).length)
    rw [List.map_append, List.map_map, List.map_map, List.map_map, List.map_map, List.length_map]
    refine congrArg₂ (· ++ ·) (List.map_congr_left fun h _ => code_read known valuesAre _ h)
      (List.map_congr_left fun h _ => ?_)
    exact (code_weaken _ h).trans (by rw [List.length_map]; rfl)
  · change codeJudgment N X M (read (rs := table decl tests) σ θ a.binders (plain a.judgment)) =
      fill _ _ (a.binders.map (codeTy N.formers Y.number)).length (codeScheme N Y.number L.number (plain a.judgment))
    rw [List.length_map]
    exact code_read known valuesAre _ _
end Values

/-! ## Closed sets -/

section Closed
variable {H : Sorts} {cs : Schemes H Constructor} {own : Schemes H Relation} (N : Numbers H cs own (nothing H))
  {V : Type} (X : Places V) {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} (M : Places B.Names)

/-- **The set `D` keeps the inference `c`**: for all sorts and all values it has the conclusion if it has the
premises. -/
def InferenceCode.KeptBy (c : InferenceCode) (D : Query (table own (nothing H)) B → Prop) : Prop :=
  ∀ {Ω : List (Ty H V)} (hs : Facts (table own (nothing H)) B Ω) (τ : List (Ty H V)) (us : List (Value B Ω)),
    τ.length = c.parameters →
    valueFields N X us = c.unknowns.map (fieldAt (τ.map (codeTy N.formers X.number))) →
    (∀ a ∈ c.premises, InNumbers X M N D (a.sequent (τ.map (codeTy N.formers X.number)) (valueTrees N X M us)
      (Ω.map (codeTy N.formers X.number)) (hs.map (codeJudgment N X M)))) →
    InNumbers X M N D ⟨Ω.map (codeTy N.formers X.number), hs.map (codeJudgment N X M),
      instanceOf (τ.map (codeTy N.formers X.number)) (valueTrees N X M us) 0 c.conclusion⟩

variable {N X M} {K : Page cs own (nothing H)} {s : K.Site} {c : InferenceCode}
  {D : Query (table own (nothing H)) B → Prop}

/-- **A set is closed under an inference of a page exactly if it keeps the inference in numbers.** -/
theorem kept_iff (code : CodeOf N K s c) :
    c.KeptBy N X M D ↔ ∀ {Ω : List (Ty H V)} (σ : K.Parameters s → Ty H V) (θ : K.Values B Ω s σ)
      (hs : Facts (table own (nothing H)) B Ω),
      (∀ a ∈ K.asks s, D (premise σ a.hypotheses (plain a.judgment) θ hs)) →
        D ⟨Ω, hs, answer (rs := table own (nothing H)) σ θ (K.conclusion s)⟩ := by
  obtain ⟨Y, L, rfl⟩ := code
  constructor
  · intro kept Ω σ θ hs premises
    have known : SortsAre N.formers Y.number X.number ((Y.all.map σ).map (codeTy N.formers X.number)) σ := fun w => by
      rw [List.map_map, List.getElem?_map, Y.found]
      rfl
    let us : List (Value B Ω) := L.all.map fun n =>
      ⟨(((K.frame s).arity n).1.map (Ty.subst σ), ((K.frame s).arity n).2.subst σ), θ n⟩
    have valuesAre : ValuesAre N X M L.number (valueTrees N X M us) (rs := table own (nothing H)) θ := fun n => by
      rw [valueTrees, List.map_map, List.getElem?_map, L.found]
      rfl
    refine kept hs (Y.all.map σ) us (List.length_map _) ?_ (fun p mem => ?_) _
      (congrArg (SequentCode.mk _ _) (code_answer known valuesAre _).symm)
    · refine Eq.trans ?_ (List.map_map (l := L.all)).symm
      exact List.map_map.trans (List.map_congr_left fun n _ => (fieldAt_codeField known _).symm)
    · obtain ⟨a, there, rfl⟩ := List.mem_map.mp mem
      intro q same
      exact codeSequent_injective ((codeSequent_premise known valuesAre a hs).trans same) ▸ premises a there
  · intro rule Ω hs τ us count fields premises q same
    obtain ⟨σ, θ, known, valuesAre⟩ :=
      exists_instance_of_values (decl := own) (tests := nothing H) (M := M) Y L count fields
    have here : codeSequent X M N ⟨Ω, hs, answer (rs := table own (nothing H)) σ θ (K.conclusion s)⟩ =
        codeSequent X M N q :=
      (congrArg (SequentCode.mk _ _) (code_answer known valuesAre _)).trans same
    refine codeSequent_injective here ▸ rule σ θ hs fun a mem => ?_
    exact premises _ (List.mem_map_of_mem mem) _ (codeSequent_premise known valuesAre a hs).symm

/-- **A set is closed under a page exactly if it has all hypotheses and keeps the inferences in numbers.** -/
theorem closed_iff_kept {c : K.Site → InferenceCode} (codes : ∀ s, CodeOf N K s (c s)) :
    K.Closed B D ↔ (∀ {Γ : List (Ty H V)} {hs : Facts (table own (nothing H)) B Γ} {j}, j ∈ hs → D ⟨Γ, hs, j⟩) ∧
      ∀ s, (c s).KeptBy N X M D :=
  ⟨fun closed => ⟨closed.hypothesis, fun s => (kept_iff (codes s)).mpr fun σ θ hs premises =>
      closed.rule s σ θ hs premises fun _ mem => (checks_nothing mem).elim⟩,
    fun ⟨assumed, kept⟩ => ⟨assumed, fun s _ σ θ hs premises _ => (kept_iff (codes s)).mp (kept s) σ θ hs premises⟩⟩
end Closed

/-! ## Plain inferences

Many inferences have no sort parameters, and their premises have no variables and no hypotheses. Whether a set keeps
such an inference can be said for one context and one list of hypotheses at a time. -/

section Plain
variable {H : Sorts} {cs : Schemes H Constructor} {own : Schemes H Relation} (N : Numbers H cs own (nothing H))
  {V : Type} (X : Places V) {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} (M : Places B.Names)

/-- **The set `D` has the judgment with the tree `t`** under the hypotheses `hs`. -/
def HasTree (D : Query own B → Prop) {Ω : List (Ty H V)} (hs : Facts own B Ω) (t : Tree) : Prop :=
  ∀ j, codeJudgment N X M (plain (tests := nothing H) j) = t → D ⟨Ω, hs, j⟩

/-- **`P` holds of the trees of all values with these sorts.** -/
def ForValues (Ω : List (Ty H V)) (P : List Tree → Prop) (fields : List Arity) : Prop :=
  ∀ us : List (Value B Ω), valueFields N X us = fields → P (valueTrees N X M us)

/-- Whether an inference has no sort parameters, and premises without variables and hypotheses. -/
def InferenceCode.isPlain (c : InferenceCode) : Bool :=
  Nat.beq c.parameters 0 && c.premises.all fun a => a.binders.isEmpty && a.hypotheses.isEmpty

variable {N X M} {D : Query own B → Prop} {Ω : List (Ty H V)} {hs : Facts own B Ω}

theorem map_plain_injective : Function.Injective (List.map (plain (tests := nothing H)) :
    Facts own B Ω → Facts (table own (nothing H)) B Ω) := fun hs is same => by
  rw [← map_alone hs, same, map_alone]

theorem hasTree_iff (j : JudgmentAt (arities (CollectionSplices.extend cs) own V) B Ω) :
    HasTree N X M D hs (codeJudgment N X M (plain j)) ↔ D ⟨Ω, hs, j⟩ :=
  ⟨fun has => has j rfl, fun given i same => by
    obtain rfl : i = j := congrArg alone (codeJudgment_injective N X M same)
    exact given⟩

theorem inNumbers_recorded (t : Tree) : InNumbers X M N (Recorded D) ⟨Ω.map (codeTy N.formers X.number),
    (hs.map plain).map (codeJudgment N X M), t⟩ ↔ HasTree N X M D hs t := by
  constructor
  · intro has j same
    exact (recorded_allProved (D := D) ⟨Ω, hs, j⟩).mp
      (has (allProved ⟨Ω, hs, j⟩) (congrArg (SequentCode.mk _ _) same.symm))
  · intro has q same
    obtain ⟨⟨Γ, is, j⟩, rfl⟩ := exists_allProved q
    obtain ⟨contexts, lists, rfl⟩ := SequentCode.mk.inj same
    obtain rfl := List.map_injective_iff.mpr (codeTy_injective N.formers X) contexts
    obtain rfl := map_plain_injective (List.map_injective_iff.mpr (codeJudgment_injective N X M) lists)
    exact (recorded_allProved (D := D) ⟨_, _, j⟩).mpr (has j rfl)

theorem codeField_injective : Function.Injective (codeField N X.number) := by
  intro a a' same
  obtain ⟨first, second⟩ := Prod.mk.inj same
  exact Prod.ext (List.map_injective_iff.mpr (codeTy_injective N.formers X) first)
    (codeTy_injective N.formers X second)

theorem forValues_nil {P : List Tree → Prop} : ForValues N X M Ω P [] ↔ P [] :=
  ⟨fun all => all [] rfl, fun holds us none => by obtain rfl := List.map_eq_nil_iff.mp none; exact holds⟩

theorem forValues_cons {P : List Tree → Prop} {fields : List Arity} (a : List (Ty H V) × Ty H V) :
    ForValues N X M Ω P (codeField N X.number a :: fields) ↔
      ∀ t : Term (ParameterTerms (CollectionSplices.extend cs) B) (a.1 ++ Ω) a.2,
        ForValues N X M Ω (fun us => P ((coding N X M).tree t :: us)) fields := by
  constructor
  · exact fun all t us same => all (⟨a, t⟩ :: us) (congrArg (_ :: ·) same)
  · rintro all (_ | ⟨⟨b, t⟩, us⟩) same
    · cases same
    · obtain ⟨first, rest⟩ := List.cons.inj same
      obtain rfl : b = a := codeField_injective first
      exact all t us rest

/-- **Whether a set keeps a plain inference** is said for each context and each list of hypotheses. -/
theorem keptBy_iff_plain {c : InferenceCode} (is : c.isPlain = true) :
    c.KeptBy N X M (Recorded D) ↔ ∀ {Ω : List (Ty H V)} (hs : Facts own B Ω),
      ForValues N X M Ω (fun us => (∀ a ∈ c.premises, HasTree N X M D hs (instanceOf [] us 0 a.judgment)) →
        HasTree N X M D hs (instanceOf [] us 0 c.conclusion)) (c.unknowns.map (fieldAt [])) := by
  obtain ⟨parameters, premises⟩ := Bool.and_eq_true_iff.mp is
  have none : c.parameters = 0 := Nat.eq_of_beq_eq_true parameters
  have sequent (a) (mem : a ∈ c.premises) (values : List Tree) (Γ : List SortCode) (hs : List Tree) :
      a.sequent [] values Γ hs = ⟨Γ, hs, instanceOf [] values 0 a.judgment⟩ := by
    obtain ⟨bs, is, j⟩ := a
    obtain ⟨first, second⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp premises _ mem)
    obtain rfl := List.isEmpty_iff.mp first
    obtain rfl := List.isEmpty_iff.mp second
    refine congrArg (SequentCode.mk Γ · _) ?_
    exact (List.map_congr_left fun t _ => lift_nothing t).trans (List.map_id _)
  constructor
  · intro kept Ω hs us fields given
    refine (inNumbers_recorded _).mp (kept (hs.map plain) [] us none.symm fields fun a mem => ?_)
    exact (sequent a mem _ _ _).symm ▸ (inNumbers_recorded _).mpr (given a mem)
  · intro all Ω hs τ us count fields given
    obtain rfl := List.length_eq_zero_iff.mp (count.trans none)
    obtain ⟨hs, rfl⟩ : ∃ is : Facts own B Ω, is.map plain = hs := ⟨hs.map alone, by
      rw [List.map_map]
      exact (List.map_congr_left fun j _ => plain_alone j).trans (List.map_id _)⟩
    refine (inNumbers_recorded _).mpr (all hs us fields fun a mem => (inNumbers_recorded _).mp ?_)
    exact sequent a mem _ _ _ ▸ given a mem
end Plain

/-! ## Sets that are given in numbers

To show that something is not derived one needs one set that is closed. If it is given in numbers, it is enough that
it keeps every inference for all trees. They need not be terms. -/

/-- **The set `P` of sequents in numbers keeps the inference `c`**, whatever trees stand for the unknowns. -/
def InferenceCode.Keeps (c : InferenceCode) (P : SequentCode → Prop) : Prop :=
  ∀ (sorts : List SortCode) (values : List Tree) (Γ : List SortCode) (hs : List Tree),
    (∀ a ∈ c.premises, P (a.sequent sorts values Γ hs)) → P ⟨Γ, hs, instanceOf sorts values 0 c.conclusion⟩

section Given
variable {H : Sorts} {cs : Schemes H Constructor} {own : Schemes H Relation} {N : Numbers H cs own (nothing H)}
  {V : Type} {X : Places V} {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} {M : Places B.Names}
  {K : Page cs own (nothing H)}

/-- **A set in numbers that keeps every inference of a page is closed under the page.** -/
theorem closed_of_keeps {c : K.Site → InferenceCode} (codes : ∀ s, CodeOf N K s (c s)) {P : SequentCode → Prop}
    (assumed : ∀ Γ hs, ∀ t ∈ hs, P ⟨Γ, hs, t⟩) (kept : ∀ s, (c s).Keeps P) :
    K.Closed B fun q => P (codeSequent X M N q) where
  hypothesis mem := assumed _ _ _ (List.mem_map_of_mem mem)
  rule s Ω σ θ hs premises _ := by
    obtain ⟨Y, L, same⟩ := codes s
    obtain ⟨sorts, values, known, valuesAre⟩ := exists_codes N X M Y L σ θ
    have made := kept s sorts values (Ω.map (codeTy N.formers X.number)) (hs.map (codeJudgment N X M))
    rw [← same] at made
    refine cast (congrArg (fun t => P ⟨_, _, t⟩) (code_answer known valuesAre _).symm) (made fun p mem => ?_)
    obtain ⟨a, there, rfl⟩ := List.mem_map.mp mem
    exact codeSequent_premise known valuesAre a hs ▸ premises a there

variable (N X M) in
/-- **The set `D` has a judgment with the tree `t`** under the hypotheses `hs`. -/
def Has (D : Query own B → Prop) {Ω : List (Ty H V)} (hs : Facts own B Ω) (t : Tree) : Prop :=
  ∃ j, codeJudgment N X M (plain (tests := nothing H) j) = t ∧ D ⟨Ω, hs, j⟩

variable {D : Query own B → Prop} {Ω : List (Ty H V)} {hs : Facts own B Ω} {s : K.Site} {c : InferenceCode}

theorem Has.hasTree {t : Tree} (has : Has N X M D hs t) : HasTree N X M D hs t := by
  obtain ⟨j, rfl, holds⟩ := has
  exact (hasTree_iff j).mpr holds

/-- **So a plain inference of a page can be used in numbers**, and what it concludes is a judgment. -/
theorem InferenceCode.KeptBy.has (kept : c.KeptBy N X M (Recorded D)) (code : CodeOf N K s c) (is : c.isPlain = true)
    (hs : Facts own B Ω) :
    ForValues N X M Ω (fun us => (∀ a ∈ c.premises, Has N X M D hs (instanceOf [] us 0 a.judgment)) →
      Has N X M D hs (instanceOf [] us 0 c.conclusion)) (c.unknowns.map (fieldAt [])) := by
  intro us fields given
  have holds := (keptBy_iff_plain is).mp kept hs us fields fun a mem => (given a mem).hasTree
  have none : c.parameters = 0 := Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp is).1
  obtain ⟨Y, L, rfl⟩ := code
  obtain ⟨σ, θ, known, valuesAre⟩ :=
    exists_instance_of_values (decl := own) (tests := nothing H) (M := M) Y L (τ := []) none.symm fields
  have here := (congrArg (codeJudgment N X M) (plain_alone _)).trans (code_answer known valuesAre (K.conclusion s))
  exact ⟨_, here, holds _ here⟩
end Given

/-! ## What is asked on the way -/

section Asking
variable {H : Sorts} {V : Type} {cs : Schemes H Constructor}

/-- **What a page asks for the question `q`**: `q` itself, and the premises of each inference whose conclusion it
asks. -/
inductive _root_.Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.Page.AsksFor
    {decl tests : Schemes H Relation} {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)}
    (K : Page cs decl tests) (q : Query (table decl tests) B) : Query (table decl tests) B → Prop
  | question : K.AsksFor q q
  | premise (s : K.Site) {Ω : List (Ty H V)} {σ : K.Parameters s → Ty H V} {θ : K.Values B Ω s σ}
      {hs : Facts (table decl tests) B Ω}
      (asked : K.AsksFor q ⟨Ω, hs, answer (rs := table decl tests) σ θ (K.conclusion s)⟩) {a} (mem : a ∈ K.asks s) :
      K.AsksFor q (JudgmentsWithProofs.premise σ a.hypotheses (plain a.judgment) θ hs)
  | test (s : K.Site) {Ω : List (Ty H V)} {σ : K.Parameters s → Ty H V} {θ : K.Values B Ω s σ}
      {hs : Facts (table decl tests) B Ω}
      (asked : K.AsksFor q ⟨Ω, hs, answer (rs := table decl tests) σ θ (K.conclusion s)⟩) {c} (mem : c ∈ K.checks s) :
      K.AsksFor q (JudgmentsWithProofs.premise σ c.hypotheses (tested c.judgment) θ hs)

/-- Whether no premise of an inference assumes a judgment with a number in `p`. -/
def InferenceCode.assumesNo (p : Nat → Bool) (c : InferenceCode) : Bool :=
  c.premises.all fun a => a.hypotheses.all fun h => !(judgmentOf h).any p

/-- The hypotheses under which a premise is asked are its own and those of the question. -/
theorem hypotheses_premise {U : Type} {rs : Schemes H Relation} {A : Frame (Constructor.signature cs U)}
    {B : Frame (Constructor.signature cs V)} {Ω : List (Ty H V)} {σ : U → Ty H V} {bs : List (Ty H U)}
    {hyps : List (JudgmentAt (arities cs rs U) A (bs ++ []))} {j : JudgmentAt (arities cs rs U) A (bs ++ [])}
    {θ : ContextualFamily.OpenAssignment ((SortInstantiation.change cs rs σ).frame A).arity B.arity Ω}
    {hs : Facts rs B Ω} {P : rs.Site → Prop} (own : ∀ h ∈ hyps, P h.head.index) (given : ∀ h ∈ hs, P h.head.index) :
    ∀ h ∈ (premise σ hyps j θ hs).hypotheses, P h.head.index := by
  intro h mem
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨h', there, rfl⟩ := List.mem_map.mp mem
    exact own h' there
  · obtain ⟨h', there, rfl⟩ := List.mem_map.mp mem
    exact given h' there
end Asking

/-! ## Texts -/

section Texts
open Mettapedia.GSLT.LanguageDef.ModuleSource
open ParametricDecode (Declarations)
open FamilyFormation (Reading Site readings)
open ParametricSource (objects)

variable {K : Sorts} {d : Declarations K} (F : FormerPlaces K)

/-- An inference of a text has the code that is computed from what the reader finds. -/
def codeOfSite (s : Site d) : CodeOf (provedNumbers F d.constructors d.judgments) (pageOf d).proving s
    (codeProved (d := d) (js := d.judgments) (is := d.rules) F s.reading) :=
  ⟨.parameters s.reading.names, (Places.fin s.reading.scope.context.length).toListed, codeProved_site F s⟩

variable {F} {V : Type} {B : Frame (objects d V)} {X : Places V} {M : Places B.Names}
  {D : Query (table (declared d.judgments) (claims K)) B → Prop}

/-- **A set is closed under a text exactly if it has all hypotheses and keeps the inferences of the text in
numbers.** -/
theorem closed_text_iff {rs : List (Reading d)} (read : readings d = .ok rs) :
    (pageOf d).Closed B D ↔
      (∀ {Γ : List (Ty K V)} {hs : Facts (table (declared d.judgments) (claims K)) B Γ} {j}, j ∈ hs → D ⟨Γ, hs, j⟩) ∧
        ∀ c ∈ rs.map (codeProved (d := d) (js := d.judgments) (is := d.rules) F),
          c.KeptBy (provedNumbers F d.constructors d.judgments) X M (Recorded D) := by
  rw [← (pageOf d).closed_recorded, closed_iff_kept (X := X) (M := M) (codeOfSite F)]
  refine and_congr ⟨fun assumed Γ hs j mem => ?_, fun assumed Γ hs j mem => assumed (List.mem_map_of_mem mem)⟩
    ⟨fun kept c mem => ?_, fun kept s => kept _ (List.mem_map_of_mem ((reading_mem read _).mpr ⟨s, rfl⟩))⟩
  · exact (recorded_allProved (D := D) ⟨Γ, hs, j⟩).mp (assumed (List.mem_map_of_mem mem))
  · obtain ⟨r, inside, rfl⟩ := List.mem_map.mp mem
    obtain ⟨s, rfl⟩ := (reading_mem read r).mp inside
    exact kept s

/-- **A set in numbers that keeps every inference of a text is closed under the text.** -/
theorem closed_text_of_keeps {rs : List (Reading d)} (read : readings d = .ok rs) {P : SequentCode → Prop}
    (assumed : ∀ Γ hs, ∀ t ∈ hs, P ⟨Γ, hs, t⟩)
    (kept : ∀ c ∈ rs.map (codeProved (d := d) (js := d.judgments) (is := d.rules) F), c.Keeps P) :
    (pageOf d).Closed B fun q =>
      P (codeSequent X M (provedNumbers F d.constructors d.judgments) (allProved q)) := by
  have closed : (pageOf d).proving.Closed B fun q =>
      P (codeSequent X M (provedNumbers F d.constructors d.judgments) q) :=
    closed_of_keeps (codeOfSite F) assumed fun s => kept _ (List.mem_map_of_mem ((reading_mem read _).mpr ⟨s, rfl⟩))
  exact ((pageOf d).closed_proving ..).mp closed
/-- **What no premise assumes is never assumed on the way.** If no inference of a text assumes a judgment with a number
in `p`, and the question `q` has no such hypothesis, then nothing that the page asks for `q` has one. -/
theorem hypotheses_asked {rs : List (Reading d)} (read : readings d = .ok rs) {p : Nat → Bool}
    (none : ∀ c ∈ rs.map (codeProved (d := d) (js := d.judgments) (is := d.rules) F), c.assumesNo p = true)
    {q q' : Query (table (declared d.judgments) (claims K)) B} (asks : (pageOf d).AsksFor q q')
    (given : ∀ h ∈ q.hypotheses, p ((provedNumbers F d.constructors d.judgments).judgment h.head.index) = false) :
    ∀ h ∈ q'.hypotheses, p ((provedNumbers F d.constructors d.judgments).judgment h.head.index) = false := by
  have own (s : Site d) {a} (mem : a ∈ (pageOf d).proving.asks s) {h} (inside : h ∈ a.hypotheses) :
      p ((provedNumbers F d.constructors d.judgments).place h.head.index) = false := by
    have code := none _ (List.mem_map_of_mem ((reading_mem read _).mpr ⟨s, rfl⟩))
    have passes := List.all_eq_true.mp (List.all_eq_true.mp code _ ((codeOfSite F s).premise mem)) _
      (List.mem_map_of_mem inside)
    rwa [judgmentOf_code, Option.any_some, Bool.not_eq_true'] at passes
  induction asks with
  | question => exact given
  | premise s _ mem known =>
      exact hypotheses_premise (P := fun i => p ((provedNumbers F d.constructors d.judgments).judgment i) = false)
        (fun h inside => own s (List.mem_append_left _ (List.mem_map_of_mem mem)) (List.mem_map_of_mem inside)) known
  | test s _ mem known =>
      exact hypotheses_premise (P := fun i => p ((provedNumbers F d.constructors d.judgments).judgment i) = false)
        (fun h inside => own s (List.mem_append_right _ (List.mem_map_of_mem mem)) (List.mem_map_of_mem inside)) known
end Texts

end Mettapedia.GSLT.Compilation.Correctness.CodedDerivations
