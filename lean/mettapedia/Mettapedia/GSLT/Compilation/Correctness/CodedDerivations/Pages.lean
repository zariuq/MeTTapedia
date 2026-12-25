module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Judgments
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.DefinedJudgments

/-!
# A page in numbers

`Coded P defs T` says that the table `T` in numbers contains inferences of the page `P`, and that those which are
definitions in `T` are among the definitions `defs` of the page. Then a derivation in numbers is a derivation on the
page.

* `inference_inNumbers`: an inference of a page in numbers can be used at trees that are terms.
* `derives_sound`: let a set of sequents be closed under the inferences of the page, let the definitions unfold in it,
  and let the premises of a clause be usable in it at all terms. If a derivation in numbers passes for a sequent over
  the unknowns of the clause, then the sequent is in this set.
* `derivesClause_sound`: so if a derivation in numbers passes for a clause, then the clause is derivable on the page
  (`Page.DerivesInference`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CodedDerivations

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme (fill supplied)
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.CommonABT (index)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt)
open SortInstantiation (arities)
open GuardedPremises (Local Facts Query)
open ParametricSource (ParameterTerms)
open SuppliedJudgments
open JudgmentsWithProofs

section Coded
variable {H : Sorts} {cs : Schemes H Constructor} {decl tests : Schemes H Relation} (N : Numbers H cs decl tests)

/-- The sorts of a field in numbers. -/
def codeField {V : Type} (x : V → Nat) (a : List (Ty H V) × Ty H V) : Arity :=
  (a.1.map (codeTy N.formers x), codeTy N.formers x a.2)

/-- An operation of the terms in numbers. -/
def codeOperation (i : cs.Site) : OperationCode where
  parameters := (cs.entry i).names.length
  fields := (cs.entry i).body.fields.map fun p => codeField N (Listed.parameters (cs.entry i).names).number p.arity
  result := codeTy N.formers (Listed.parameters (cs.entry i).names).number (cs.entry i).body.result

section Inference
variable {W : Type} (Y : Listed W) {F : Frame (Constructor.signature (CollectionSplices.extend cs) W)}
  (L : Listed F.Names)

/-- A premise in numbers. -/
def codePremise (a : Claim (CollectionSplices.extend cs) (table decl tests) decl F) : PremiseCode where
  binders := a.binders.map (codeTy N.formers Y.number)
  hypotheses := a.hypotheses.map (codeScheme N Y.number L.number)
  judgment := codeScheme N Y.number L.number (plain a.judgment)

/-- **An inference in numbers.** -/
def codeInference (asks : List (Claim (CollectionSplices.extend cs) (table decl tests) decl F))
    (j : JudgmentAt (arities (CollectionSplices.extend cs) (table decl tests) W) F []) : InferenceCode where
  parameters := Y.all.length
  unknowns := L.all.map fun n => codeField N Y.number (F.arity n)
  premises := asks.map (codePremise N Y L)
  conclusion := codeScheme N Y.number L.number j
end Inference

/-- **`T` contains operations and inferences of the page `P` in numbers.** The inferences ask for no test, and those
that are definitions in `T` are among the definitions `defs` of the page. -/
structure Coded (P : Page cs decl tests) (defs : P.Site → Prop) (T : DefinitionCode) : Prop where
  formers : T.formers = N.formers.arities
  operations : ∀ (i : Nat) o, T.operations[i]? = some o → ∃ s, N.operations.number s = i ∧ codeOperation N s = o
  inferences : ∀ (i : Nat) r, T.inferences[i]? = some r → ∃ (s : P.Site) (Y : Listed (P.Parameters s))
    (L : Listed (P.frame s).Names), codeInference N Y L (P.asks s) (P.conclusion s) = r ∧ P.checks s = [] ∧
      (T.definitions ≤ i → defs s)

variable {N} {P : Page cs decl tests} {defs : P.Site → Prop} {T : DefinitionCode} (coded : Coded N P defs T)
  {U : Type} (X : Places U) {A : Frame (Constructor.signature (CollectionSplices.extend cs) U)} (M : Places A.Names)

/-- The sort arguments that a list gives. -/
theorem codeArguments_eq {names : List String} (distinct : names.Nodup) {x : U → Nat} {sorts : List SortCode}
    (count : sorts.length = names.length) {τ : Parameter names → Ty H U}
    (known : SortsAre N.formers (Listed.parameters names).number x sorts τ) : codeArguments N x τ = sorts := by
  refine List.ext_getElem? fun i => ?_
  rw [codeArguments, List.getElem?_map]
  by_cases inside : i < names.length
  · have there : names.attach[i]? = some (names.attach[i]'(by rwa [List.length_attach])) :=
      List.getElem?_eq_getElem _
    have place := (Places.parameters names distinct).once i _ there
    rw [there, Option.map_some, ← known]
    exact congrArg (sorts[·]?) place
  · rw [List.getElem?_eq_none (by rw [List.length_attach]; omega), List.getElem?_eq_none (by omega)]
    rfl

theorem fieldAt_codeField {V : Type} {y : V → Nat} {x : U → Nat} {sorts : List SortCode} {σ : V → Ty H U}
    (known : SortsAre N.formers y x sorts σ) (a : List (Ty H V) × Ty H V) :
    fieldAt sorts (codeField N y a) = codeField N x (a.1.map (Ty.subst σ), a.2.subst σ) := by
  refine Prod.ext ?_ (codeTy_subst known a.2)
  change SortCode.substAll sorts (a.1.map (codeTy N.formers y)) = (a.1.map (Ty.subst σ)).map (codeTy N.formers x)
  rw [substAll_map, List.map_map, List.map_map]
  exact List.map_congr_left fun b _ => codeTy_subst known b

theorem code_binders {V : Type} {y : V → Nat} {x : U → Nat} {sorts : List SortCode} {σ : V → Ty H U}
    (known : SortsAre N.formers y x sorts σ) (bs : List (Ty H V)) :
    SortCode.substAll sorts (bs.map (codeTy N.formers y)) = (bs.map (Ty.subst σ)).map (codeTy N.formers x) := by
  rw [substAll_map, List.map_map, List.map_map]
  exact List.map_congr_left fun b _ => codeTy_subst known b

theorem passed {R : Type} {b : Bool} {x y : R} (found : (bif b then some x else none) = some y) : b = true ∧ x = y := by
  cases b with
  | false => cases found
  | true => exact ⟨rfl, Option.some.inj found⟩

include coded in
/-- **The fields and the result that the program computes for an operation are right**, where the clause has the
parameters `X` and the unknowns `M`. -/
theorem arityOf_right (premises : List PremiseCode) (conclusion : SchemeTree) (k : HeadCode) (x : List Arity × SortCode)
    (found : arityOf T ⟨X.all.length, M.all.map fun n => codeField N X.number (A.arity n), premises, conclusion⟩ k =
      some x) : ∃ h, (coding N X M).head h = k ∧ (coding N X M).declared h = x := by
  match k with
  | .operation i sorts =>
      simp only [arityOf] at found
      split at found
      · rename_i o there
        obtain ⟨s, rfl, rfl⟩ := coded.operations i o there
        cases ok : Nat.beq sorts.length (codeOperation N s).parameters &&
            SortCode.formedAll T.formers X.all.length sorts with
        | false => rw [ok] at found; cases found
        | true =>
          rw [ok] at found
          obtain ⟨count, formed⟩ := Bool.and_eq_true_iff.mp ok
          have count : sorts.length = (cs.entry s).names.length := Nat.eq_of_beq_eq_true count
          rw [coded.formers] at formed
          obtain ⟨τ, known⟩ := exists_sorts N.formers X (.parameters (cs.entry s).names)
            (count.trans List.length_attach.symm) formed
          have same := codeArguments_eq (N := N) (cs.entry s).distinct count known
          refine ⟨⟨_, .inl ⟨.declared ⟨.inl s, τ⟩, rfl⟩⟩, congrArg (HeadCode.operation _) same, ?_⟩
          rw [← Option.some.inj found]
          refine Prod.ext ?_ (codeTy_subst known _).symm
          change (((cs.entry s).body.fields.map (Field.map (Ty.subst τ))).map Field.arity).map (codeField N X.number) =
            ((cs.entry s).body.fields.map fun p => codeField N _ p.arity).map (fieldAt sorts)
          rw [List.map_map, List.map_map, List.map_map]
          refine List.map_congr_left fun p _ => ?_
          exact (congrArg (codeField N X.number) (Field.arity_map (Ty.subst τ) p)).trans
            (fieldAt_codeField known p.arity).symm
      · cases found
  | .splice k n [a] =>
      simp only [arityOf] at found
      cases ok : a.formed T.formers X.all.length with
      | false => rw [ok] at found; cases found
      | true =>
        rw [ok] at found
        rw [coded.formers] at ok
        obtain ⟨t, rfl⟩ := exists_ty N.formers X ok
        refine ⟨⟨_, .inl ⟨.declared (CollectionSplices.spread cs ⟨k, n⟩ t), rfl⟩⟩, rfl, ?_⟩
        rw [← Option.some.inj found]
        refine Prod.ext ?_ ?_
        · change ((CollectionSplices.spread cs ⟨k, n⟩ t).arity Constructor.fields).map (codeField N X.number) = _
          rw [CollectionSplices.spread_arity, List.map_append, List.map_replicate]
          rfl
        · exact congrArg (codeTy N.formers X.number) (CollectionSplices.spread_result cs ⟨k, n⟩ t)
  | .lambda a b =>
      simp only [arityOf] at found
      cases ok : a.formed T.formers X.all.length &&
          b.formed T.formers X.all.length with
      | false => rw [ok] at found; cases found
      | true =>
        rw [ok] at found
        rw [coded.formers] at ok
        obtain ⟨first, second⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨t, rfl⟩ := exists_ty N.formers X first
        obtain ⟨u, rfl⟩ := exists_ty N.formers X second
        exact ⟨⟨_, .inl ⟨.lambda t u, rfl⟩⟩, rfl, Option.some.inj found⟩
  | .multiLambda a b n =>
      simp only [arityOf] at found
      cases ok : a.formed T.formers X.all.length &&
          b.formed T.formers X.all.length with
      | false => rw [ok] at found; cases found
      | true =>
        rw [ok] at found
        rw [coded.formers] at ok
        obtain ⟨first, second⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨t, rfl⟩ := exists_ty N.formers X first
        obtain ⟨u, rfl⟩ := exists_ty N.formers X second
        refine ⟨⟨_, .inl ⟨.multiLambda t u n, rfl⟩⟩, rfl, Eq.trans ?_ (Option.some.inj found)⟩
        refine Prod.ext ?_ rfl
        change [((List.replicate n t).map (codeTy N.formers X.number), codeTy N.formers X.number u)] = _
        rw [List.map_replicate]
  | .substitute a b =>
      simp only [arityOf] at found
      cases ok : a.formed T.formers X.all.length &&
          b.formed T.formers X.all.length with
      | false => rw [ok] at found; cases found
      | true =>
        rw [ok] at found
        rw [coded.formers] at ok
        obtain ⟨first, second⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨t, rfl⟩ := exists_ty N.formers X first
        obtain ⟨u, rfl⟩ := exists_ty N.formers X second
        exact ⟨⟨_, .inl ⟨.substitute t u, rfl⟩⟩, rfl, Option.some.inj found⟩
  | .collection k a n =>
      simp only [arityOf] at found
      cases ok : a.formed T.formers X.all.length with
      | false => rw [ok] at found; cases found
      | true =>
        rw [ok] at found
        rw [coded.formers] at ok
        obtain ⟨t, rfl⟩ := exists_ty N.formers X ok
        refine ⟨⟨_, .inl ⟨.collection k t n, rfl⟩⟩, rfl, Eq.trans ?_ (Option.some.inj found)⟩
        refine Prod.ext ?_ rfl
        change (List.replicate n ([], t)).map (codeField N X.number) = _
        rw [List.map_replicate]
        rfl
  | .unknown i =>
      simp only [arityOf] at found
      split at found
      · rename_i a there
        obtain ⟨n, place, rfl⟩ := Option.map_eq_some_iff.mp (List.getElem?_map.symm.trans there)
        obtain rfl := M.once i n place
        refine ⟨⟨_, .inr (.mk n)⟩, rfl, Eq.trans ?_ (Option.some.inj found)⟩
        refine Prod.ext ?_ rfl
        change ((A.arity n).1.map fun s => ([], s)).map (codeField N X.number) =
          ((A.arity n).1.map (codeTy N.formers X.number)).map _
        rw [List.map_map, List.map_map]
        rfl
      · cases found
  | .splice _ _ [] | .splice _ _ (_ :: _ :: _) | .judgment _ _ | .test _ _ => cases found

/-- **Trees that pass are values.** -/
theorem exists_values {arity : HeadCode → Option (List Arity × SortCode)}
    (right : ∀ k x, arity k = some x → ∃ h, (coding N X M).head h = k ∧ (coding N X M).declared h = x)
    {Ω : List (Ty H U)} : ∀ {ts : List Tree} {as : List (List (Ty H U) × Ty H U)},
      allSorted arity (Ω.map (codeTy N.formers X.number)) ts (as.map (codeField N X.number)) = true →
        ts.length = as.length ∧ ∀ (i : Nat) (a : List (Ty H U) × Ty H U), as[i]? = some a →
          ∃ u : Term (ParameterTerms (CollectionSplices.extend cs) A) (a.1 ++ Ω) a.2,
            ts[i]? = some ((coding N X M).tree u)
  | [], [], _ => ⟨rfl, fun _ _ no => by simp at no⟩
  | t :: ts, (bs, q) :: as, passes => by
      obtain ⟨first, others⟩ := Bool.and_eq_true_iff.mp passes
      obtain ⟨count, all⟩ := exists_values right others
      refine ⟨congrArg (· + 1) count, fun i a there => ?_⟩
      match i with
      | 0 =>
          obtain rfl : (bs, q) = a := by simpa using there
          obtain ⟨u, same⟩ := (coding N X M).exists_term right t (bs ++ Ω) q
            (List.map_append (f := codeTy N.formers X.number) ▸ first)
          exact ⟨u, congrArg some same.symm⟩
      | i + 1 => exact all i a (by simpa using there)
  | [], _ :: _, passes => by cases passes
  | _ :: _, [], passes => by cases passes

/-- **Trees for the first variables of a context are a substitution**, which leaves the others as they are. -/
theorem exists_supplied {arity : HeadCode → Option (List Arity × SortCode)}
    (right : ∀ k x, arity k = some x → ∃ h, (coding N X M).head h = k ∧ (coding N X M).declared h = x)
    {bs Ω : List (Ty H U)} {terms : List Tree} (passes : allSorted arity (Ω.map (codeTy N.formers X.number)) terms
      ((bs.map (codeTy N.formers X.number)).map fun b => ([], b)) = true) :
    ∃ ε : Local A (bs ++ Ω) Ω,
      (∀ j : JudgmentAt (arities (CollectionSplices.extend cs) (table decl tests) U) A (bs ++ Ω),
        codeJudgment N X M (moved ε j) = (codeJudgment N X M j).substituteMany
          (supplied 0 (terms ++ (List.range (Ω.map (codeTy N.formers X.number)).length).map .idx))) ∧
        ∀ j : JudgmentAt (arities (CollectionSplices.extend cs) (table decl tests) U) A Ω,
          moved ε (j.weaken bs) = j := by
  have fields : ((bs.map (codeTy N.formers X.number)).map fun b => (([], b) : Arity)) =
      (bs.map fun b => (([], b) : List (Ty H U) × Ty H U)).map (codeField N X.number) := by
    rw [List.map_map, List.map_map]
    rfl
  obtain ⟨count, values⟩ := exists_values X M right (fields ▸ passes)
  rw [List.length_map] at count
  let all : List Tree := terms ++ (List.range (Ω.map (codeTy N.formers X.number)).length).map .idx
  have here (v) (inside : v < Ω.length) : all[v + terms.length]? = some (.idx v) := by
    rw [List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel, List.getElem?_map, List.length_map,
      List.getElem?_range inside]
    rfl
  have each (t) (x : Var (bs ++ Ω) t) : ∃ u : Term (ParameterTerms (CollectionSplices.extend cs) A) Ω t,
      all[index (S := ParameterTerms (CollectionSplices.extend cs) A) x]? = some ((coding N X M).tree u) := by
    have found := (coding N X M).variable_found x
    rw [List.getElem?_map] at found
    obtain ⟨b, place, same⟩ := Option.map_eq_some_iff.mp found
    obtain rfl := codeTy_injective N.formers X same
    by_cases inside : index (S := ParameterTerms (CollectionSplices.extend cs) A) x < bs.length
    · obtain ⟨u, known⟩ := values _ ([], b) (by
        rw [List.getElem?_map, (List.getElem?_append_left inside).symm.trans place]
        rfl)
      exact ⟨u, (List.getElem?_append_left (count ▸ inside)).trans known⟩
    · have below : bs.length ≤ index (S := ParameterTerms (CollectionSplices.extend cs) A) x := Nat.le_of_not_lt inside
      have place := (List.getElem?_append_right below).symm.trans place
      obtain ⟨v, same⟩ := (coding N X M).exists_variable (Γ := Ω) (i := _) (by
        rw [List.getElem?_map, place]
        rfl)
      refine ⟨.var v, ?_⟩
      have := here _ (List.getElem?_eq_some_iff.mp place).choose
      rw [count, Nat.sub_add_cancel below] at this
      exact this.trans (congrArg (fun i => some (Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Term.idx i)) same.symm)
  choose ε known using each
  refine ⟨ε, fun j => code_moved ε ?_ known j, fun j => ?_⟩
  · rw [List.length_append, List.length_map, List.length_range, List.length_map, count, List.length_append]
  · refine (moved_weakened bs ε j).trans
      ((congrArg (moved · j) (funext fun t => funext fun v => ?_)).trans (moved_unit j))
    refine (coding N X M).tree_injective ?_
    have first := known t (weakenVar (S := ParameterTerms (CollectionSplices.extend cs) A) bs v)
    rw [CommonABT.index_weaken, ← count] at first
    exact Option.some.inj (first.symm.trans
      (here _ (CommonABT.index_lt (S := ParameterTerms (CollectionSplices.extend cs) A) v)))

/-- **Sorts and trees that pass are an instance of an inference.** -/
theorem exists_instance {arity : HeadCode → Option (List Arity × SortCode)}
    (right : ∀ k x, arity k = some x → ∃ h, (coding N X M).head h = k ∧ (coding N X M).declared h = x)
    {W : Type} (Y : Listed W) {F : Frame (Constructor.signature (CollectionSplices.extend cs) W)} (L : Listed F.Names)
    {Ω : List (Ty H U)} {sorts : List SortCode} {values : List Tree} (count : Nat.beq sorts.length Y.all.length = true)
    (formed : SortCode.formedAll N.formers.arities X.all.length sorts = true)
    (passes : allSorted arity (Ω.map (codeTy N.formers X.number)) values
      ((L.all.map fun n => codeField N Y.number (F.arity n)).map (fieldAt sorts)) = true) :
    ∃ (σ : W → Ty H U) (θ : RecordedProofs.Values (table decl tests) F A Ω σ),
      SortsAre N.formers Y.number X.number sorts σ ∧ ValuesAre N X M L.number values θ := by
  obtain ⟨σ, known⟩ := exists_sorts N.formers X Y (Nat.eq_of_beq_eq_true count) formed
  have fields : (L.all.map fun n => codeField N Y.number (F.arity n)).map (fieldAt sorts) =
      (L.all.map fun n => ((F.arity n).1.map (Ty.subst σ), (F.arity n).2.subst σ)).map (codeField N X.number) := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun n _ => fieldAt_codeField known _
  obtain ⟨_, found⟩ := exists_values X M right (fields ▸ passes)
  have each (n : F.Names) := found (L.number n) _ (by rw [List.getElem?_map, L.found n]; rfl)
  choose θ valuesAre using each
  exact ⟨σ, θ, known, valuesAre⟩

/-- A sequent in numbers. -/
def codeSequent (N : Numbers H cs decl tests) (q : Query (table decl tests) A) : SequentCode where
  context := q.context.map (codeTy N.formers X.number)
  hypotheses := q.hypotheses.map (codeJudgment N X M)
  conclusion := codeJudgment N X M q.conclusion

/-- The set `D`, read in numbers. -/
def InNumbers (N : Numbers H cs decl tests) (D : Query (table decl tests) A → Prop) (r : SequentCode) : Prop :=
  ∀ q : Query (table decl tests) A, r = codeSequent X M N q → D q

variable {X M} in
/-- **An inference in numbers can be used at trees that are terms.** -/
theorem inference_inNumbers {D : Query (table decl tests) A → Prop} (closed : P.Closed A D)
    {arity : HeadCode → Option (List Arity × SortCode)}
    (right : ∀ k x, arity k = some x → ∃ h, (coding N X M).head h = k ∧ (coding N X M).declared h = x)
    {s : P.Site} {Y : Listed (P.Parameters s)} {L : Listed (P.frame s).Names} {r : InferenceCode}
    (same : codeInference N Y L (P.asks s) (P.conclusion s) = r) (untested : P.checks s = []) {Γ : List SortCode}
    {hs : List Tree} {sorts : List SortCode} {values : List Tree} (count : Nat.beq sorts.length r.parameters = true)
    (formed : SortCode.formedAll N.formers.arities X.all.length sorts = true)
    (passes : allSorted arity Γ values (r.unknowns.map (fieldAt sorts)) = true)
    (all : ∀ a ∈ r.premises, InNumbers X M N D ⟨SortCode.substAll sorts a.binders ++ Γ,
      a.hypotheses.map (fill (HeadCode.subst sorts) (fun n => values[n]?.getD (.idx 0)) a.binders.length) ++
        hs.map (·.lift 0 a.binders.length),
      fill (HeadCode.subst sorts) (fun n => values[n]?.getD (.idx 0)) a.binders.length a.judgment⟩) :
    InNumbers X M N D ⟨Γ, hs, fill (HeadCode.subst sorts) (fun n => values[n]?.getD (.idx 0)) 0 r.conclusion⟩ := by
  rintro ⟨Ω, hs', h'⟩ same'
  obtain ⟨rfl, rfl, conclusion⟩ : Γ = Ω.map (codeTy N.formers X.number) ∧ hs = hs'.map (codeJudgment N X M) ∧
    fill (HeadCode.subst sorts) (fun n => values[n]?.getD (.idx 0)) 0 r.conclusion = codeJudgment N X M h' :=
      SequentCode.mk.inj same'
  subst same
  obtain ⟨σ, θ, known, valuesAre⟩ := exists_instance (decl := decl) (tests := tests) X M right Y L count formed passes
  obtain rfl : answer (rs := table decl tests) σ θ (P.conclusion s) = h' :=
    codeJudgment_injective N X M ((code_answer known valuesAre _).trans conclusion)
  refine closed.rule s σ θ hs' (fun a mem => ?_) (by rw [untested]; exact fun _ no => (List.not_mem_nil no).elim)
  refine all _ (List.mem_map_of_mem mem) (premise σ a.hypotheses (plain a.judgment) θ hs') ?_
  refine congr (congrArg₂ SequentCode.mk ?_ ?_) ?_
  · change SortCode.substAll sorts (a.binders.map (codeTy N.formers Y.number)) ++
      Ω.map (codeTy N.formers X.number) = (a.binders.map (Ty.subst σ) ++ Ω).map (codeTy N.formers X.number)
    rw [List.map_append, code_binders known]
  · change (a.hypotheses.map (codeScheme N Y.number L.number)).map
      (fill _ _ (a.binders.map (codeTy N.formers Y.number)).length) ++
      (hs'.map (codeJudgment N X M)).map (·.lift 0 (a.binders.map (codeTy N.formers Y.number)).length) =
        (a.hypotheses.map (read (rs := table decl tests) σ θ a.binders) ++
          hs'.map (·.weaken (a.binders.map (Ty.subst σ)))).map (codeJudgment N X M)
    rw [List.map_append, List.map_map, List.map_map, List.map_map, List.map_map, List.length_map]
    refine congrArg₂ (· ++ ·) (List.map_congr_left fun h _ => (code_read known valuesAre _ h).symm)
      (List.map_congr_left fun h _ => ?_)
    exact Eq.symm ((code_weaken _ h).trans (by rw [List.length_map]; rfl))
  · change fill _ _ (a.binders.map (codeTy N.formers Y.number)).length
      (codeScheme N Y.number L.number (plain a.judgment)) =
      codeJudgment N X M (read (rs := table decl tests) σ θ a.binders (plain a.judgment))
    rw [List.length_map]
    exact (code_read known valuesAre _ _).symm

include coded in
/-- **A derivation in numbers is a derivation on the page**, from the inferences of the page and the premises, where the
definitions are also used backwards. -/
theorem derives_sound {D : Query (table decl tests) A → Prop} (closed : P.Closed A D)
    (unfolded : (P.Unfolding defs A).Holds D)
    {asks : List (Claim (CollectionSplices.extend cs) (table decl tests) decl A)}
    (usable : (Citing (Asking asks)).Holds D)
    (j : JudgmentAt (arities (CollectionSplices.extend cs) (table decl tests) U) A []) (p : Derivation)
    (q : Query (table decl tests) A)
    (derived : p.derives T (codeInference N X.toListed M.toListed asks j) (codeSequent X M N q) = true) : D q := by
  have right := arityOf_right coded X M (codeInference N X.toListed M.toListed asks j).premises
    (codeInference N X.toListed M.toListed asks j).conclusion
  have hypothesis (Γ hs) (h : Tree) (mem : h ∈ hs) : InNumbers X M N D ⟨Γ, hs, h⟩ := by
    rintro ⟨Ω, hs', h'⟩ same
    obtain ⟨rfl, rfl, rfl⟩ := SequentCode.mk.inj same
    obtain ⟨g, there, codes⟩ := List.mem_map.mp mem
    exact closed.hypothesis ((codeJudgment_injective N X M codes : g = h') ▸ there)
  have step (Γ hs) (s : Step) (h : Tree) (qs)
      (found : asked T (codeInference N X.toListed M.toListed asks j) Γ hs s = some (h, qs))
      (all : ∀ r ∈ qs, InNumbers X M N D r) : InNumbers X M N D ⟨Γ, hs, h⟩ := by
    rintro ⟨Ω, hs', h'⟩ same
    obtain ⟨rfl, rfl, rfl⟩ := SequentCode.mk.inj same
    match s with
    | .given k values =>
        simp only [asked] at found
        split at found
        · rename_i a' there
          obtain ⟨a, place, rfl⟩ := Option.map_eq_some_iff.mp (List.getElem?_map.symm.trans there)
          obtain ⟨ok, same⟩ := passed found
          obtain ⟨conclusion, rfl⟩ := Prod.mk.inj same
          have binders : ((codePremise N X.toListed M.toListed a).binders.map fun b => (([], b) : Arity)) =
              (a.binders.map fun b => (([], b) : List (Ty H U) × Ty H U)).map (codeField N X.number) := by
            change (a.binders.map _).map _ = _
            rw [List.map_map, List.map_map]
            rfl
          rw [binders] at ok
          obtain ⟨count, values'⟩ := exists_values X M right ok
          have each (t) (x : Var (a.binders ++ []) t) : ∃ u : Term (ParameterTerms (CollectionSplices.extend cs) A) Ω t,
              values[index (S := ParameterTerms (CollectionSplices.extend cs) A) x]? =
                some ((coding N X M).tree u) := by
            refine values' _ ([], t) ?_
            have := (coding N X M).variable_found x
            rw [List.getElem?_map] at this ⊢
            obtain ⟨b, first, second⟩ := Option.map_eq_some_iff.mp this
            obtain rfl := codeTy_injective N.formers X second
            rw [(congrArg (fun bs : List (Ty H U) => bs[index (S := ParameterTerms (CollectionSplices.extend cs) A) x]?)
              (List.append_nil a.binders)).symm.trans first]
            rfl
          choose δ known using each
          have count : values.length = (a.binders ++ []).length := by rw [count, List.length_map, List.append_nil]
          obtain rfl : moved δ (plain a.judgment) = h' := by
            refine codeJudgment_injective N X M ?_
            rw [code_moved δ count known, ← own_codeScheme]
            exact conclusion
          refine usable _ _ (.use (p := a.asking) ⟨a, List.mem_of_getElem? place, rfl⟩ δ hs') fun q inside => ?_
          obtain ⟨h, mem, rfl⟩ := List.mem_map.mp inside
          refine all _ (List.mem_map_of_mem (List.mem_map_of_mem mem)) ⟨Ω, hs', moved δ h⟩ ?_
          refine congrArg (SequentCode.mk _ _) ?_
          rw [code_moved δ count known, ← own_codeScheme]
        · cases found
    | .inference i sorts values =>
        simp only [asked] at found
        split at found
        · rename_i r there
          obtain ⟨s, Y, L, code, untested, _⟩ := coded.inferences i r there
          obtain ⟨ok, same⟩ := passed found
          obtain ⟨conclusion, rfl⟩ := Prod.mk.inj same
          obtain ⟨count, ok⟩ := Bool.and_eq_true_iff.mp ok
          obtain ⟨formed, ok⟩ := Bool.and_eq_true_iff.mp ok
          rw [coded.formers] at formed
          exact inference_inNumbers closed right code untested count formed ok
            (fun a mem => all _ (List.mem_map_of_mem mem)) ⟨Ω, hs', h'⟩ (congrArg (SequentCode.mk _ _) conclusion)
        · cases found
    | .unfold i k sorts values terms =>
        simp only [asked] at found
        split at found
        · rename_i r there
          split at found
          · rename_i a' asked
            obtain ⟨s, Y, L, rfl, _, definition⟩ := coded.inferences i r there
            obtain ⟨a, place, rfl⟩ := Option.map_eq_some_iff.mp (List.getElem?_map.symm.trans asked)
            obtain ⟨ok, same⟩ := passed found
            obtain ⟨conclusion, rfl⟩ := Prod.mk.inj same
            obtain ⟨later, ok⟩ := Bool.and_eq_true_iff.mp ok
            obtain ⟨count, ok⟩ := Bool.and_eq_true_iff.mp ok
            obtain ⟨formed, ok⟩ := Bool.and_eq_true_iff.mp ok
            obtain ⟨ok, passes⟩ := Bool.and_eq_true_iff.mp ok
            rw [coded.formers] at formed
            obtain ⟨σ, θ, known, valuesAre⟩ :=
              exists_instance (decl := decl) (tests := tests) X M right Y L count formed ok
            have passes : allSorted (arityOf T (codeInference N X.toListed M.toListed asks j))
                (Ω.map (codeTy N.formers X.number)) terms
                (((a.binders.map (Ty.subst σ)).map (codeTy N.formers X.number)).map fun b => ([], b)) = true :=
              code_binders known a.binders ▸ passes
            obtain ⟨ε, codes, stays⟩ := exists_supplied (decl := decl) (tests := tests) X M right passes
            have read_ (h : JudgmentAt (arities (CollectionSplices.extend cs) (table decl tests) (P.Parameters s))
                (P.frame s) (a.binders ++ [])) :
                codeJudgment N X M (moved ε (read (rs := table decl tests) σ θ a.binders h)) =
                  (fill (HeadCode.subst sorts) (fun n => values[n]?.getD (.idx 0))
                    (a.binders.map (codeTy N.formers Y.number)).length
                    (codeScheme N Y.number L.number h)).substituteMany
                      (supplied 0 (terms ++ (List.range (Ω.map (codeTy N.formers X.number)).length).map .idx)) := by
              rw [codes, code_read known valuesAre, List.length_map (codeTy N.formers Y.number)]
            obtain rfl : moved ε (read (rs := table decl tests) σ θ a.binders (plain a.judgment)) = h' :=
              codeJudgment_injective N X M ((read_ _).trans conclusion)
            refine unfolded _ _ (.mk (definition (Nat.le_of_ble_eq_true later)) (List.mem_of_getElem? place) σ θ ε hs')
              fun q inside => ?_
            rcases List.mem_cons.mp inside with rfl | inside
            · refine all _ List.mem_cons_self _ (congrArg (SequentCode.mk _ _) ?_)
              rw [stays]
              exact (code_answer known valuesAre _).symm
            · obtain ⟨h, mem, rfl⟩ := List.mem_map.mp inside
              exact all _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_map_of_mem mem))) _
                (congrArg (SequentCode.mk _ _) (read_ h).symm)
          · cases found
        · cases found
  exact Derivation.holds hypothesis step p _ derived q rfl

include coded in
/-- **A derivation in numbers that passes for a clause derives it on the page.** -/
theorem derivesClause_sound (asks : List (Claim (CollectionSplices.extend cs) (table decl tests) decl A))
    (j : JudgmentAt (arities (CollectionSplices.extend cs) (table decl tests) U) A []) (p : Derivation)
    (derived : derivesClause T (codeInference N X.toListed M.toListed asks j) p = true) :
    P.DerivesInference defs A asks j := fun _ closed unfolded usable =>
  derives_sound coded X M closed unfolded usable j p ⟨[], [], j⟩
    ((congrArg (fun t => p.derives T _ ⟨[], [], t⟩) (own_codeScheme N X M j)).symm.trans derived)
end Coded

end Mettapedia.GSLT.Compilation.Correctness.CodedDerivations
