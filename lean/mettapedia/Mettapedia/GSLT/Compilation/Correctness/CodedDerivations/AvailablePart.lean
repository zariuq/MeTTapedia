module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.AnswersInNumbers
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.SetsOfSequents

/-!
# Restricting a presentation in the absence of a dependency

A judgment may be introduced both by local reasoning and by
consulting a library. Without the library, a smaller presentation
can have exactly the same answers even though it omits some of
the introductions of the queried judgment.

For an omitted alternative we need a premise which cannot be
established, including under the hypotheses of that premise.
Checking only the names at the outermost sequent is insufficient.
-/

@[expose] public section

set_option autoImplicit false
set_option smartUnfolding false

namespace Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.AvailablePart

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation (Reading readings Instances EqualityLaw closed_iff_readings equality_iff)
open GuardedPremises (Query Facts)
open ParametricDecode (Declarations)
open ParametricSource (objects)

variable {K : Sorts} {k : Declarations K} {F : FormerPlaces K}
   {live absent : Nat → Bool} {places : List Nat} {r : Reading k}
   {V : Type} {B : Frame (objects k V)}
   {D : Query (table (declared k.judgments) (claims K)) B → Prop}

/-- Only the new hypotheses of the decisive premise have to be
checked here. Its variables and substitution are unrestricted. -/
def possibleWithout (absent : Nat → Bool) (a : PremiseCode) : Bool :=
  a.hypotheses.all fun j => !(judgmentOf j).any absent

def blocked (absent : Nat → Bool) (c : InferenceCode) : Bool :=
  c.premises.any fun a => (judgmentOf a.judgment).any absent && possibleWithout absent a

def passes (live absent : Nat → Bool) (places : List Nat) (i : Nat) (c : InferenceCode) : Bool :=
  blocked absent c ||
    (!c.concludes absent &&
      (!c.concludes live || (places.contains i && c.staysIn live && c.assumesNo absent)))

def clear (F : FormerPlaces K) (absent : Nat → Bool)
    (q : Query (table (declared k.judgments) (claims K)) B) : Prop :=
  ∀ h ∈ q.hypotheses, absent (numberOf F h) = false

def restrict (F : FormerPlaces K) (live absent : Nat → Bool)
    (D : Query (table (declared k.judgments) (claims K)) B → Prop)
    (q : Query (table (declared k.judgments) (claims K)) B) : Prop :=
  clear F absent q → absent (numberOf F q.conclusion) = false ∧ (Concerns F live q → D q)

theorem encoded {q} (mem : .claim q ∈ premisesOf (d := k) (js := k.judgments) (is := k.rules) r) :
    premiseCode F r q ∈ (clauseOf F r).premises := by
  suffices ∃ a ∈ (clauseOf F r).premises, a = premiseCode F r q by
    obtain ⟨_,there,rfl⟩ := this
    exact there
  obtain ⟨bs, hs, ⟨⟨i, τ⟩, xs⟩⟩ := q
  cases i with
  | inl i =>
    exact ⟨_, List.mem_map_of_mem (List.mem_append_left _
      (List.mem_map_of_mem (List.mem_filterMap.mpr ⟨_, mem, rfl⟩))),rfl⟩
  | inr c =>
    exact ⟨_, List.mem_map_of_mem (List.mem_append_right _
      (List.mem_map_of_mem (List.mem_filterMap.mpr ⟨_, mem, rfl⟩))),rfl⟩

variable [DecidableEq V] {C : GuardedPremises.Interpretation B}

theorem keeps {i : Nat} (fits : fitting r = true)
    (safe : passes live absent places i (clauseOf F r) = true)
    (retained : i ∈ places → r.Holds B C D) :
    r.Holds B C (restrict F live absent D) := by
  intro Ω σ θ hs premises clean
  have supply : ∀ q, .claim q ∈ premisesOf (d := k) (js := k.judgments) (is := k.rules) r →
      possibleWithout absent (premiseCode F r q) = true →
      absent (numberOf F q.judgment) = false ∧
        (live (numberOf F q.judgment) = true → D (premise σ q.hypotheses q.judgment θ hs)) := by
    intro q there fresh
    have result := (requires_claim C σ θ (restrict F live absent D) hs q).mp (premises _ there)
    refine result ?_
    intro h mem
    rcases List.mem_append.mp mem with own | old
    · obtain ⟨a,known,rfl⟩ := List.mem_map.mp own
      have outside := List.all_eq_true.mp fresh _ (List.mem_map_of_mem (List.mem_map_of_mem known))
      rwa [judgmentOf_code,Option.any_some,Bool.not_eq_true'] at outside
    · obtain ⟨a,known,rfl⟩ := List.mem_map.mp old
      exact clean a known
  rcases Bool.or_eq_true_iff.mp safe with impossible | ordinary
  · obtain ⟨a,there,needed⟩ := List.any_eq_true.mp impossible
    obtain ⟨q,given,rfl⟩ := premise_of_code there
    obtain ⟨tag,fresh⟩ := Bool.and_eq_true_iff.mp needed
    have no := (supply q given fresh).1
    rw [premiseCode,judgmentOf_code,Option.any_some] at tag
    exact absurd (no.symm.trans tag) Bool.false_ne_true
  · obtain ⟨allowed,choose⟩ := Bool.and_eq_true_iff.mp ordinary
    rw [Bool.not_eq_true',concludes_code] at allowed
    refine ⟨allowed,fun here => ?_⟩
    have used : (clauseOf F r).concludes live = true := (concludes_code r).trans here
    rw [used,Bool.not_true,Bool.false_or,Bool.and_eq_true,Bool.and_eq_true,
      List.contains_iff_mem,InferenceCode.staysIn,used,Bool.not_true,Bool.false_or] at choose
    obtain ⟨⟨selected,asks⟩,free⟩ := choose
    refine retained selected Ω σ θ hs fun a mem => ?_
    obtain ⟨q,rfl⟩ := claims_of_fitting fits a mem
    exact (requires_claim C σ θ D hs q).mpr
      ((supply q mem (List.all_eq_true.mp free _ (encoded mem))).2 (premise_stays asks mem))


/-- Every way of deriving a relevant conclusion is accounted for.
A new assumption made inside a premise can enable it independently
of the context of its conclusion. -/
structure Cut (F : FormerPlaces K) (k : Declarations K)
    (live absent : Nat → Bool) (places : List Nat) : Prop where
  fit : JudgmentsWithProofs.fits k = true
  within : ∀ i ∈ places, i < k.rules.length
  checked : ((found k).map (clauseOf F)).zipIdx.all
    (fun c => passes live absent places c.2 c.1) = true
  equations : absent k.judgments.length = false
  separate : live k.judgments.length = false

variable (cut : Cut F k live absent places)
    {told : Instances (table (declared k.judgments) (claims K)) B}

include cut

omit [DecidableEq V] in
theorem Cut.accepted : (readings k).isOk = true := by
  obtain ⟨_,read⟩ := read_of_fits cut.fit
  rw [read]
  rfl

omit [DecidableEq V] in
theorem Cut.fits : JudgmentsWithProofs.fits (withRules k (part k.rules places)) = true := by
  refine fits_of_found (accepted_part cut.accepted cut.within) fun r mem => ?_
  rw [found_part cut.accepted cut.within] at mem
  obtain ⟨s,there,rfl⟩ := List.mem_map.mp mem
  exact fitting_found cut.fit _ (mem_of_part there)

theorem Cut.closed
    (closed : FamilyFormation.ClosedOf (FamilyFormation.reconstructed (withRules k (part k.rules places)))
      B C (fun _ _ => True) D) :
    FamilyFormation.ClosedOf (FamilyFormation.reconstructed k)
      B C (fun _ _ => True) (restrict F live absent D) := by
  obtain ⟨assumed,holds⟩ :=
    (closed_iff_readings (readings_part cut.accepted cut.within) B C D).mp closed
  refine (closed_iff_readings (readings_found cut.accepted) B C _).mpr
    ⟨fun mem clean => ⟨clean _ mem,fun _ => assumed mem⟩,fun r mem => ?_⟩
  obtain ⟨i,index⟩ := List.getElem?_of_mem mem
  have present : ((found k).map (clauseOf F))[i]? = some (clauseOf F r) := by
    rw [List.getElem?_map,index]; rfl
  have yes := List.all_eq_true.mp cut.checked (clauseOf F r,i)
    (List.mem_zipIdx_iff_getElem?.mpr present)
  exact keeps (fitting_found cut.fit r mem) yes fun inside =>
    holds _ (List.mem_map_of_mem (List.mem_filterMap.mpr ⟨i,inside,index⟩))

omit [DecidableEq V] in
theorem Cut.equality : (EqualityLaw (js := k.judgments)).Holds (restrict F live absent D) := by
  have silent {Γ : List (Ty K V)} {hs : Facts (table (declared k.judgments) (claims K)) B Γ}
      {j : HypotheticalJudgments.JudgmentAt
        (SortInstantiation.arities (CollectionSplices.extend (.ofList k.constructors))
          (table (declared k.judgments) (claims K)) V) B Γ}
      (eq : numberOf F j = k.judgments.length) :
      restrict F live absent D ⟨Γ, hs, j⟩ := by
    intro _
    refine ⟨eq.symm ▸ cut.equations, fun h => ?_⟩
    exact absurd (cut.separate.symm.trans ((congrArg live eq).symm.trans h)) Bool.false_ne_true
  exact (equality_iff _).mpr ⟨fun _ _ _ => silent rfl,fun _ => silent rfl,
    fun _ _ => silent rfl,fun {_ _ _} _ {_ _} _ => silent rfl⟩


/-- Additional inferences have to preserve the same absence.
For a conclusion in the observed fragment they may ask only
questions in that fragment, under equally admissible assumptions. -/
def Admissible (F : FormerPlaces K) (live absent : Nat → Bool)
    (told : Instances (table (declared k.judgments) (claims K)) B) : Prop :=
  ∀ ps q, told ps q → clear F absent q →
    absent (numberOf F q.conclusion) = false ∧
    (Concerns F live q → ∀ a ∈ ps, clear F absent a ∧ Concerns F live a)

variable {q : Query (table (declared k.judgments) (claims K)) B}

theorem Cut.restricts (ok : Admissible F live absent told) (none : clear F absent q)
    (answer : AnswersWith k C told q) :
    absent (numberOf F q.conclusion) = false ∧
      (Concerns F live q → AnswersWith (withRules k (part k.rules places)) C
        (fun ps q => told ps q ∧ Concerns F live q) q) := by
  let selected := AnswersWith (withRules k (part k.rules places)) C
    (fun ps q => told ps q ∧ Concerns F live q)
  have closed := FamilyFormation.derivesWith_closed
    (FamilyFormation.reconstructed (withRules k (part k.rules places))) B C
    (EqualityLaw ⊔ fun ps q => told ps q ∧ Concerns F live q)
  refine answer (restrict F live absent selected) (cut.closed closed.1) ?_ none
  refine (Instances.holds_sup _ _ _).mpr ⟨cut.equality,?_⟩
  intro ps goal law done free
  obtain ⟨outside,asks⟩ := ok ps goal law free
  refine ⟨outside,fun wanted D model more => (Instances.holds_sup _ _ _ |>.mp more).2
    ps goal ⟨law,wanted⟩ ?_⟩
  intro a mem
  obtain ⟨clean,localGoal⟩ := asks wanted a mem
  exact (done a mem clean).2 localGoal D model more

theorem Cut.extend (answer : AnswersWith (withRules k (part k.rules places)) C
    (fun ps q => told ps q ∧ Concerns F live q) q) :
    AnswersWith k C told q := by
  intro D closed further
  obtain ⟨laws,lines⟩ := (Instances.holds_sup _ _ _).mp further
  obtain ⟨assumed,holds⟩ := (closed_iff_readings (readings_found cut.accepted) B C D).mp closed
  refine answer D ((closed_iff_readings (readings_part cut.accepted cut.within) B C D).mpr
    ⟨assumed,fun r mem => ?_⟩) ((Instances.holds_sup _ _ _).mpr
      ⟨laws,fun ps q it => lines ps q it.1⟩)
  obtain ⟨r,inside,rfl⟩ := List.mem_map.mp mem
  exact holds r (mem_of_part inside)

theorem Cut.answers_iff (ok : Admissible F live absent told)
    (none : clear F absent q) (wanted : Concerns F live q) :
    AnswersWith k C told q ↔ AnswersWith (withRules k (part k.rules places)) C
      (fun ps q => told ps q ∧ Concerns F live q) q :=
  ⟨fun answer => (cut.restricts ok none answer).2 wanted,cut.extend⟩

theorem Cut.impossible (ok : Admissible F live absent told)
    (none : clear F absent q) (unavailable : Concerns F absent q) :
    ¬ AnswersWith k C told q :=
  fun answer => Bool.false_ne_true ((cut.restricts ok none answer).1.symm.trans unavailable)


omit cut [DecidableEq V] in
theorem Cut.of_test (fit : JudgmentsWithProofs.fits k = true)
    (bounds : places.all (Nat.blt · k.rules.length) = true)
    (valid : ((found k).map (clauseOf F)).zipIdx.all
      (fun c => passes live absent places c.2 c.1) = true)
    (equations : absent k.judgments.length = false)
    (separate : live k.judgments.length = false) :
    Cut F k live absent places :=
  ⟨fit,fun _ h => Nat.blt_eq.mp (List.all_eq_true.mp bounds _ h),valid,equations,separate⟩

omit cut [DecidableEq V] in
theorem assumes_dependency (h : SchemeTree) (a : PremiseCode)
    (needed : (judgmentOf h).any absent = true) (provided : h ∈ a.hypotheses) :
    possibleWithout absent a = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have wrong := List.all_eq_true.mp ok h provided
  rw [needed] at wrong
  cases wrong


/-- A window onto the authored declarations. Check every
introduction at its original position, including omitted ones. -/
def portion (F : FormerPlaces K) (k : Declarations K)
    (live absent : Nat → Bool) (places : List Nat) (size block : Nat) : Bool :=
  (List.range size).all fun j =>
    let i := block * size + j
    if h : i < k.rules.length then
      testedAt k (fun r => passes live absent places i (clauseOf F r)) ⟨i,h⟩
    else true

omit cut [DecidableEq V] in
theorem Cut.of_portions (fit : JudgmentsWithProofs.fits k = true)
    (bounds : places.all (Nat.blt · k.rules.length) = true)
    (equations : absent k.judgments.length = false)
    (separate : live k.judgments.length = false)
    (size count : Nat) (positive : 0 < size) (length : k.rules.length ≤ count * size)
    (checked : ∀ i < count, portion F k live absent places size i = true) :
    Cut F k live absent places := by
  refine Cut.of_test fit bounds ?_ equations separate
  obtain ⟨_,read⟩ := read_of_fits fit
  have accepted : (readings k).isOk = true := by rw [read]; rfl
  apply List.all_eq_true.mpr
  rintro ⟨c,i⟩ mem
  have index := List.mem_zipIdx_iff_getElem?.mp mem
  change ((found k).map (clauseOf F))[i]? = some c at index
  rw [List.getElem?_map,Option.map_eq_some_iff] at index
  obtain ⟨r,there,rfl⟩ := index
  obtain ⟨within,parsed⟩ := reading_found accepted there
  have chunk : i / size < count :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.lt_of_lt_of_le within length)
  have ok := List.all_eq_true.mp (checked _ chunk) (i % size)
    (List.mem_range.mpr (Nat.mod_lt i positive))
  have split : i / size * size + i % size = i := by rw [Nat.mul_comm,Nat.div_add_mod]
  simp only [split,within,dite_true,testedAt,parsed] at ok
  exact ok

end Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.AvailablePart
