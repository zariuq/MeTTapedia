module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.AnswersInWorlds

/-!
# Induction over derivations in numbers

What a page derives from lines is the least set of sequents that contains the lines and is closed under the inferences
of the page. So something holds of every sequent that is derived, if it holds of the hypotheses and of the lines, and if
every inference keeps it. Here this is said for inferences and judgments in numbers. Often one wants to know something
only about some judgments. Then only the inferences for these judgments have to be looked at.

* `derivesBy_numbers`: the induction over derivations.
* `given_of_derived`: a judgment that no inference concludes stands in the list, or a line states it.
* `holds_plain_instance`: a premise without variables and hypotheses is asked where the conclusion stands.
* `holds_of_derived`: what is derived from a list of a logic holds there.
* `holds_by_induction`: an induction for what holds in the lists of a logic, for judgments that hold only by inferences.
* `CodedWorlds.Valid.used`: a valid clause is used with values for its unknowns.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CodedDerivations

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt)
open SortInstantiation (arities)
open GuardedPremises (Local Facts Query)
open ParametricSource (ParameterTerms)
open SuppliedJudgments
open JudgmentsWithProofs hiding supplied

section Induction
variable {H : Sorts} {cs : Schemes H Constructor} {own : Schemes H Relation} {N : Numbers H cs own (nothing H)}
  {V : Type} {X : Places V} {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} {M : Places B.Names}
  {K : Page cs own (nothing H)} {A' : ClosedJudgment (table own (nothing H)) B → Prop}

/-- **Induction over derivations, in numbers.** Something is claimed of the judgments with the numbers `about`. It holds
of all that is derived, if it holds of the hypotheses and of the lines, and if each inference for one of these judgments
keeps it. An inference is used with values for its unknowns. Each of its premises is asked below new variables `bs` and
under new hypotheses `js`. It is derived there, and the claim holds of it, if it states one of these judgments. -/
theorem derivesBy_numbers {about : Nat → Bool} {rules : List InferenceCode}
    (coded : ∀ s : K.Site, about (N.place (K.conclusion s).head.index) = true →
      ∃ c ∈ rules, Nonempty (CodeOf N K s c) ∧ c.parameters = 0)
    {P : ∀ {Γ : List (Ty H V)}, Facts (table own (nothing H)) B Γ → Tree → Prop}
    (given : ∀ {Γ : List (Ty H V)} {hs : Facts (table own (nothing H)) B Γ} {j}, j ∈ hs →
      about (N.place j.head.index) = true → P hs (codeJudgment N X M j))
    (line : ∀ {Γ : List (Ty H V)} (hs : Facts (table own (nothing H)) B Γ) {j}, A' j →
      about (N.place j.head.index) = true → P hs (codeJudgment N X M (everywhere Γ j)))
    (step : ∀ c ∈ rules, ∀ {Γ : List (Ty H V)} (hs : Facts (table own (nothing H)) B Γ) (ρ : Nat → Tree),
      (∀ n a, c.unknowns[n]? = some a →
        (ρ n).sorted (treeArity N X M) (a.1 ++ Γ.map (codeTy N.formers X.number)) a.2 = true) →
      (judgmentOf c.conclusion).any about = true →
      (∀ p ∈ c.premises, ∃ (bs : List (Ty H V)) (js : Facts (table own (nothing H)) B (bs ++ Γ)),
        bs.length = p.binders.length ∧
          js.map (codeJudgment N X M) = p.hypotheses.map (fill id ρ p.binders.length) ∧
          derivedFrom N X M (K.DerivesBy (Lines A')) (js ++ hs.map (·.weaken bs))
            (fill id ρ p.binders.length p.judgment) ∧
          ((judgmentOf p.judgment).any about = true →
            P (js ++ hs.map (·.weaken bs)) (fill id ρ p.binders.length p.judgment))) →
      P hs (fill id ρ 0 c.conclusion))
    {Γ : List (Ty H V)} {hs : Facts (table own (nothing H)) B Γ} {t : Tree}
    (derived : derivedFrom N X M (K.DerivesBy (Lines A')) hs t) (states : (statedBy t).any about = true) : P hs t := by
  obtain ⟨j, rfl, derived⟩ := derived
  rw [statedBy_code, Option.any_some] at states
  have closed := K.derivesBy_closed (I := Lines A')
  refine (derived (fun q => K.DerivesBy (Lines A') q ∧ (about (N.place q.conclusion.head.index) = true →
    P q.hypotheses (codeJudgment N X M q.conclusion)))
      ⟨fun mem => ⟨closed.hypothesis mem, given mem⟩, fun s _ σ θ hs asks checks =>
        ⟨closed.rule s σ θ hs (fun a mem => (asks a mem).1) fun c mem => (checks c mem).1, fun is => ?_⟩⟩
      ?_).2 states
  · obtain ⟨c, mem, ⟨code⟩, none⟩ := coded s is
    obtain ⟨ρ, values, conclusion, reads⟩ := code.exists_values (X := X) (M := M) none θ
    refine conclusion ▸ step c mem hs ρ values ?_ fun p inside => ?_
    · rw [← code.conclusion_eq, judgmentOf_code, Option.any_some]
      exact is
    obtain ⟨a, there, rfl⟩ := code.exists_premise inside
    have same (j) : codeJudgment N X M (read (rs := table own (nothing H)) σ θ a.binders j) =
        fill id ρ (codePremise N code.parameters code.names a).binders.length
          (codeScheme N code.parameters.number code.names.number j) := by
      rw [reads, codePremise, List.length_map]
    obtain ⟨made, holds⟩ := asks a there
    refine ⟨a.binders.map (Ty.subst σ), a.hypotheses.map (read (rs := table own (nothing H)) σ θ a.binders),
      ?_, ?_, ⟨_, same _, made⟩, fun is => ?_⟩
    · rw [codePremise, List.length_map, List.length_map]
    · change _ = (a.hypotheses.map _).map _
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun h _ => same h
    · refine same (plain a.judgment) ▸ holds ?_
      rwa [codePremise, judgmentOf_code, Option.any_some] at is
  · rintro _ _ @⟨Γ, hs, j, there⟩ -
    exact ⟨K.derivesBy_holds _ _ (.line hs there) fun _ none => (List.not_mem_nil none).elim, line hs there⟩

/-- **A judgment that no inference concludes** is derived only where it stands in the list, or where a line states
it. -/
theorem given_of_derived {about : Nat → Bool}
    (none : ∀ s : K.Site, about (N.place (K.conclusion s).head.index) = false) {Γ : List (Ty H V)}
    {hs : Facts (table own (nothing H)) B Γ} {t : Tree}
    (derived : derivedFrom N X M (K.DerivesBy (Lines A')) hs t) (states : (statedBy t).any about = true) :
    (∃ j ∈ hs, codeJudgment N X M j = t) ∨ ∃ j, A' j ∧ codeJudgment N X M j = t :=
  derivesBy_numbers (about := about) (rules := []) (P := fun hs t => (∃ j ∈ hs, codeJudgment N X M j = t) ∨
      ∃ j, A' j ∧ codeJudgment N X M j = t)
    (fun s is => absurd ((none s).symm.trans is) Bool.false_ne_true) (fun mem _ => .inl ⟨_, mem, rfl⟩)
    (fun {Γ} _ j line _ => .inr ⟨j, line, (code_everywhere Γ j).symm⟩) (fun _ no => (List.not_mem_nil no).elim)
    derived states

/-- **A premise without variables and hypotheses is asked where the conclusion stands.** -/
theorem holds_plain_instance {P : ∀ {Γ : List (Ty H V)}, Facts (table own (nothing H)) B Γ → Tree → Prop}
    {Γ : List (Ty H V)} {hs : Facts (table own (nothing H)) B Γ} {bs : List (Ty H V)}
    {js : Facts (table own (nothing H)) B (bs ++ Γ)} (none : bs.length = 0)
    (empty : js.map (codeJudgment N X M) = []) {t : Tree} (holds : P (js ++ hs.map (·.weaken bs)) t) : P hs t := by
  obtain rfl := List.length_eq_zero_iff.mp none
  obtain rfl := List.map_eq_nil_iff.mp empty
  exact cast (congrArg (fun is : Facts (table own (nothing H)) B Γ => P is t) (JudgmentAt.map_weaken_nil hs)) holds

/-- A judgment is not changed if each variable stays what it is. -/
theorem moved_variables {rs : Schemes H Relation} {cs' : Schemes H Constructor}
    {G : Frame (Constructor.signature cs' V)} {Γ : List (Ty H V)} (j : JudgmentAt (arities cs' rs V) G Γ) :
    moved (fun _ v => .var v) j = j :=
  congrArg (JudgmentAt.mk j.head) (bindArgs_id j.arguments)

variable {m : Semantics} {kinds : LogicKinds}

/-- **What is derived from a list of a logic holds there**, if the inferences of its page are valid where a list may
have more. Nothing is said of the judgments `other`. -/
theorem holds_of_derived [IsEmpty V] {wide : LogicKinds} (more : kinds.Wider wide)
    {A : HeadCode → Option (List Arity × SortCode)} {other : Nat → Bool}
    (sites : ∀ s : K.Site, other (N.place (K.conclusion s).head.index) = true ∨
      ∃ c, Nonempty (CodeOf N K s c) ∧ c.sorted A = true ∧ c.consistsOf (fun i => !other i) = true ∧
        (logicWorlds N X M m wide (K.DerivesBy (Lines A'))).Valid LogicWorld.Holds c)
    (lines : ∀ j, A' j → m.usual (N.place j.head.index) = true) {Γ : List (Ty H V)}
    {hs : Facts (table own (nothing H)) B Γ} (given : Given N X M m kinds (K.DerivesBy (Lines A')) hs) {t : Tree}
    {i : Nat} (states : statedBy t = some i) (is : other i = false)
    (derived : derivedFrom N X M (K.DerivesBy (Lines A')) hs t) :
    LogicWorld.Holds (⟨Γ, .inl ⟨hs, given⟩⟩ : LogicWorld N X M m kinds (K.DerivesBy (Lines A'))) t := by
  obtain ⟨j, rfl, made⟩ := derived
  have kept : (logicWorlds N X M m wide (K.DerivesBy (Lines A'))).Kept LogicWorld.Holds :=
    fun later t holds => later.2 t holds
  have all := holdsInWorlds_of_derived (A := A) (excepting_kept (p := other) kept) (fun s => ?_)
    (fun j line w => Or.inr (holds_of_line line (lines j line) w)) made
  · have same (h : JudgmentAt (arities (CollectionSplices.extend cs) (table own (nothing H)) V) B Γ) :
        codeJudgment N X M (moved (fun _ v => .var v) h) = codeJudgment N X M h := congrArg _ (moved_variables h)
    have here := all (LogicWorld.widened more ⟨Γ, .inl ⟨hs, given⟩⟩) (fun _ v => .var v) fun h mem =>
      Or.inr ((same h).symm ▸ given.holds h mem)
    exact (LogicWorld.widened_holds more _ _).mp ((excepting_iff states is _).mp (same j ▸ here))
  · rcases sites s with is | ⟨c, code, sorted, consists, valid⟩
    · exact .inr fun w t states => Or.inl (by rw [states]; exact is)
    · exact .inl ⟨c, c, code, c.asksNoMore_self, sorted, valid_excepting consists valid⟩

/-- **Induction in the lists of a logic.** The judgments `about` stand in no list, and no line states them. A claim `Q`
holds of all of them that hold in a list, if every inference for them keeps it. The premises without variables and
hypotheses hold in the same list, and the claim holds of those that state such a judgment. -/
theorem holds_by_induction {about : Nat → Bool} {rules : List InferenceCode}
    (coded : ∀ s : K.Site, about (N.place (K.conclusion s).head.index) = true →
      ∃ c ∈ rules, Nonempty (CodeOf N K s c) ∧ c.parameters = 0)
    (old : ∀ i, about i = true → m.old i = true) (apart : ∀ i, about i = true → kinds.given i = false)
    (lines : ∀ j, A' j → about (N.place j.head.index) = false)
    {R Q : LogicWorld N X M m kinds (K.DerivesBy (Lines A')) → Tree → Prop}
    (right : ∀ {Γ : List (Ty H V)} {hs : Facts (table own (nothing H)) B Γ}
      (given : Given N X M m kinds (K.DerivesBy (Lines A')) hs) {t : Tree},
        derivedFrom N X M (K.DerivesBy (Lines A')) hs t → R ⟨Γ, .inl ⟨hs, given⟩⟩ t)
    (step : ∀ c ∈ rules, (judgmentOf c.conclusion).any about = true →
      ∀ w : LogicWorld N X M m kinds (K.DerivesBy (Lines A')), w.given.isRight = false → ∀ ρ : Nat → Tree,
        (logicWorlds N X M m kinds (K.DerivesBy (Lines A'))).Values c.unknowns w ρ →
        (∀ t, plainPremise t ∈ c.premises → R w (fill id ρ 0 t) ∧
          ((judgmentOf t).any about = true → Q w (fill id ρ 0 t))) → Q w (fill id ρ 0 c.conclusion))
    {w : LogicWorld N X M m kinds (K.DerivesBy (Lines A'))} (list : w.given.isRight = false) {t : Tree}
    (states : (statedBy t).any about = true) (holds : w.Holds t) : Q w t := by
  match w, list with
  | ⟨Γ, .inl ⟨hs, given⟩⟩, _ =>
    have derived := Semantics.Holds.derived holds (by
      cases said : statedBy t with
      | none => rw [said] at states; cases states
      | some i => rw [said] at states; exact old i states)
    refine derivesBy_numbers (P := fun {Γ} hs t => ∀ given : Given N X M m kinds (K.DerivesBy (Lines A')) hs,
      Q ⟨Γ, .inl ⟨hs, given⟩⟩ t) coded (fun mem is given => ?_) (fun hs j line is => ?_)
        (fun c mem Γ hs ρ values is premises given => ?_) derived states given
    · obtain ⟨i, said, _, may, _⟩ := given.assumed _ mem
      rw [statedBy_code, Option.some.injEq] at said
      exact absurd ((apart _ is).symm.trans (said ▸ may)) Bool.false_ne_true
    · exact absurd ((lines j line).symm.trans is) Bool.false_ne_true
    · refine step c mem is ⟨Γ, .inl ⟨hs, given⟩⟩ rfl ρ values fun t inside => ?_
      obtain ⟨bs, js, none, empty, made, claim⟩ := premises _ inside
      exact ⟨right given (holds_plain_instance (P := fun hs t => derivedFrom N X M (K.DerivesBy (Lines A')) hs t)
          none empty made),
        fun is => holds_plain_instance (P := fun {Γ} hs t => ∀ given : Given N X M m kinds
          (K.DerivesBy (Lines A')) hs, Q ⟨Γ, .inl ⟨hs, given⟩⟩ t) none empty (claim is) given⟩
end Induction

/-- **A valid clause is used** with values for its unknowns. None of its premises has variables or hypotheses. -/
theorem CodedWorlds.Valid.used {W : CodedWorlds} {T : W.World → Tree → Prop}
    {A : HeadCode → Option (List Arity × SortCode)} {c : InferenceCode} (valid : W.Valid T c) (kept : W.Kept T)
    (sorted : c.sorted A = true) {w : W.World} (ρ : Nat → Tree) (values : W.Values c.unknowns w ρ)
    (premises : ∀ p ∈ c.premises, p.binders = [] ∧ p.hypotheses = [] ∧ T w (fill id ρ 0 p.judgment)) :
    T w (fill id ρ 0 c.conclusion) := by
  refine valid w ρ values fun p mem => ?_
  obtain ⟨direct, empty, holds⟩ := premises p mem
  have passes := PremiseCode.sorted_judgment (c.sorted_premise sorted mem)
  obtain ⟨bs, hyps, j⟩ := p
  obtain rfl : bs = [] := direct
  obtain rfl : hyps = [] := empty
  exact (stands_plain kept passes).mpr holds

end Mettapedia.GSLT.Compilation.Correctness.CodedDerivations
