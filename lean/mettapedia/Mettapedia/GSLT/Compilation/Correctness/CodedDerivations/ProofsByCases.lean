module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.MeaningsByInferences
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.EquationsOfSchemes

/-!
# Proofs by cases and by induction

A clause is valid if its conclusion holds in every world in which its premises stand. This file has proofs of such
statements as data, and a checker for them.

A state of a proof is a clause itself: its unknowns are fixed, its premises are known, and its conclusion is to be
shown. A step leads from a state to the states that are left. It uses a premise or a clause that is known to be valid,
it shows something else first, or it looks at the inferences by which a premise can hold: one state for each of them,
and for an induction the state has the hypothesis of the induction as well.

* `ProofStep` and `Reasoning.asked`: the steps, and what each of them leaves.
* `Reasoning.asked_right`: if the clauses that are left are valid, the clause is.
* `Reasoning.Proof`, `Proof.proves` and `Proof.valid`: a clause with a proof is valid.
* `Reasoning.all_valid`: so are all clauses of a list, if each has a proof from the ones before it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CodedDerivations

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Term Fields)
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns (underBinders
  underBinders_zero)
open CodedWorlds (Kept Stands Valid)

/-! ## Values in a list -/

/-- Whether schemes are values of the given sorts, below the variables `Γ`. -/
def sortedAll (A : HeadCode → Option (List Arity × SortCode)) (us : List Arity) (Γ : List SortCode) :
    List SchemeTree → List Arity → Bool
  | [], [] => true
  | t :: ts, a :: as => t.sorted (schemeArity A us) (a.1 ++ Γ) a.2 && sortedAll A us Γ ts as
  | _, _ => false

/-- The scheme at a place of a list. -/
def valueOf (values : List SchemeTree) (n : Nat) : SchemeTree := values[n]?.getD (.idx 0)

/-- Unknowns without arguments. -/
abbrev plainArities (qs : List SortCode) : List Arity := qs.map fun q => ([], q)

section Values
variable {A : HeadCode → Option (List Arity × SortCode)} {us vs : List Arity} {Γ : List SortCode}

theorem sortedAll_at : ∀ {ts : List SchemeTree} {as : List Arity}, sortedAll A us Γ ts as = true →
    ts.length = as.length ∧ ∀ (n : Nat) (a : Arity), as[n]? = some a →
      ∃ t : SchemeTree, ts[n]? = some t ∧ t.sorted (schemeArity A us) (a.1 ++ Γ) a.2 = true
  | [], [], _ => ⟨rfl, fun _ _ no => by simp at no⟩
  | t :: ts, a :: as, passes => by
      obtain ⟨first, rest⟩ := Bool.and_eq_true_iff.mp passes
      obtain ⟨count, all⟩ := sortedAll_at rest
      refine ⟨congrArg (· + 1) count, fun n b found => ?_⟩
      match n with
      | 0 => exact ⟨t, rfl, Option.some.inj found ▸ first⟩
      | n + 1 => exact all n b found
  | [], _ :: _, no | _ :: _, [], no => nomatch no

theorem valueOf_conform {ts : List SchemeTree} {as : List Arity} (passes : sortedAll A us Γ ts as = true) (n : Nat) :
    Term.conforms (bindings (SignatureIndexedABT.boundBy A) (argumentsOf us)) (valueOf ts n) = true := by
  obtain ⟨count, all⟩ := sortedAll_at passes
  cases found : as[n]? with
  | none =>
      rw [valueOf, List.getElem?_eq_none (by rw [count]; exact List.getElem?_eq_none_iff.mp found)]
      rfl
  | some a =>
      obtain ⟨t, there, sorted⟩ := all n a found
      rw [valueOf, there]
      exact conforms_of_sorted sorted

theorem values_right {ts : List SchemeTree} (passes : sortedAll A vs [] ts us = true) :
    SchemesFor A us vs (valueOf ts) := by
  refine ⟨fun n a found => ?_, valueOf_conform passes⟩
  obtain ⟨t, there, sorted⟩ := (sortedAll_at passes).2 n a found
  rw [valueOf, there, Option.getD_some, ← List.append_nil a.1]
  exact sorted

/-- What a scheme says for schemes in the place of the unknowns and of the variables. -/
theorem fill_within {ts : List SchemeTree} {qs : List SortCode} (passes : sortedAll A vs qs ts us = true)
    (plain : ∀ a ∈ us, a.1 = []) {terms : List Tree} {ρ : Nat → Tree} {t : SchemeTree} {q : SortCode}
    (sorted : t.sorted (schemeArity A us) [] q = true) :
    schemeAt ρ terms (fill Sum.inl (valueOf ts) 0 t) = fill id (fun n => schemeAt ρ terms (valueOf ts n)) 0 t := by
  have none (n : Nat) : argumentsOf us n = 0 := by
    cases found : us[n]? with
    | none => rw [argumentsOf, found]
    | some a => rw [argumentsOf_eq found, plain a (List.mem_of_getElem? found), List.length_nil]
  have law := fill_fill (id : HeadCode → HeadCode) (id : HeadCode → HeadCode) (valueOf ts) ρ terms.length 0
    (valueOf_conform passes) (fun _ => rfl) t (conforms_of_sorted sorted)
  have moved := instance_moved (operation := (id : HeadCode → HeadCode))
    (fun n => fill id ρ (terms.length + argumentsOf us n) (valueOf ts n)) (supplied 0 terms) sorted
  rw [List.length_nil, underBinders_zero] at moved
  refine (congrArg (Term.substituteMany (supplied 0 terms)) law).trans (moved.trans ?_)
  congr 1
  funext n
  rw [none n, underBinders_zero]
  rfl

/-- Further terms play no part. -/
theorem schemeAt_first {Δ : List SortCode} {terms more : List Tree} (count : terms.length = Δ.length) {ρ : Nat → Tree}
    {t : SchemeTree} {q : SortCode} (sorted : t.sorted (schemeArity A us) Δ q = true) :
    schemeAt ρ (terms ++ more) t = schemeAt ρ terms t := by
  have law := fill_substitute (id : HeadCode → HeadCode) ρ Δ.length (Δ.length + more.length)
    (τ := fun i => .idx (if i < Δ.length then i else i + more.length))
    (σ := fun i => .idx (if i < Δ.length then i else i + more.length))
    (fun i b => by rw [lift_idx, lift_idx, fill])
    (fun i => by rw [ite_eq_right (by omega)]; congr 1; omega) t (conforms_of_sorted sorted)
  have same : t.substituteMany (fun i => .idx (if i < Δ.length then i else i + more.length)) = t := by
    conv_rhs => rw [← Term.substituteMany_ids t]
    exact Term.substituteMany_congr_scoped (depth := Δ.length) (fun i below => by rw [ite_eq_left below]) t
      (t.supported_of_sorted Δ q sorted)
  rw [same] at law
  rw [schemeAt, schemeAt, List.length_append, count, law, Term.substituteMany_comp]
  congr 1
  funext i
  rw [Term.substituteMany_idx]
  by_cases below : i < Δ.length
  · rw [ite_eq_left below, supplied, supplied, List.getElem?_append_left (count ▸ below)]
    rw [List.getElem?_eq_getElem (count ▸ below)]
    rfl
  · rw [ite_eq_right below, supplied_above (by rw [List.length_append]; omega), supplied_above (by omega),
      List.length_append]
    congr 1
    omega

/-- A scheme with more variables around it. -/
theorem sorted_around {Δ : List SortCode} {t : SchemeTree} {q : SortCode}
    (sorted : t.sorted (schemeArity A us) Δ q = true) (more : List SortCode) :
    t.sorted (schemeArity A us) (Δ ++ more) q = true := by
  have law := t.sorted_renaming Δ (Δ ++ more) id q (fun i p found => by
    rwa [id, List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).1]) sorted
  have same : t.substituteMany (fun i => .idx (id i)) = t := Term.substituteMany_ids t
  rwa [same] at law
end Values

/-! ## States -/

namespace InferenceCode

/-- The same state with something else to show. -/
def concluding (g : InferenceCode) (t : SchemeTree) : InferenceCode := ⟨0, g.unknowns, g.premises, t⟩

/-- **What has to be shown for a premise**: its variables are further unknowns, and its hypotheses are known. -/
def below (g : InferenceCode) (p : PremiseCode) : InferenceCode :=
  ⟨0, g.unknowns ++ plainArities p.binders,
    g.premises ++ p.hypotheses.map fun h => plainPremise (opened g.unknowns.length p.binders.length h),
    opened g.unknowns.length p.binders.length p.judgment⟩

/-- A state with schemes for its unknowns. -/
def replaced (s : Nat → SchemeTree) (g : InferenceCode) : InferenceCode :=
  ⟨0, g.unknowns, g.premises.map (·.replaced s), fill Sum.inl s 0 g.conclusion⟩

/-- A state with a further clause and further premises over its unknowns. -/
def joined (g r : InferenceCode) (more : List PremiseCode) : InferenceCode :=
  ⟨0, g.unknowns ++ r.unknowns, g.premises ++ (r.premises ++ more).map (·.renumbered g.unknowns.length), g.conclusion⟩

/-- **The case that the judgment `h` holds by the clause `r`**, if it is possible, with further premises over the
unknowns of `r`. -/
def caseOf (A : HeadCode → Option (List Arity × SortCode)) (fuel : Nat) (g : InferenceCode) (h : SchemeTree)
    (r : InferenceCode) (more : List PremiseCode) : Option InferenceCode :=
  (solve A (g.unknowns ++ r.unknowns) fuel [⟨0, renumbered g.unknowns.length r.conclusion, h⟩] []
    (itself (g.unknowns ++ r.unknowns))).map fun s => (g.joined r more).replaced s

end InferenceCode

section States
variable {A : HeadCode → Option (List Arity × SortCode)} {g r : InferenceCode} {p : PremiseCode}

theorem sorted_state {us : List Arity} {ps : List PremiseCode} {t : SchemeTree} :
    InferenceCode.sorted A ⟨0, us, ps, t⟩ = true ↔
      (∀ p ∈ ps, p.sorted A us = true) ∧ t.sorted (schemeArity A us) [] stated = true := by
  rw [InferenceCode.sorted, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true]
  exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

theorem sorted_plain {us : List Arity} {t : SchemeTree} (passes : t.sorted (schemeArity A us) [] stated = true) :
    (plainPremise t).sorted A us = true := PremiseCode.sorted_iff.mpr ⟨fun _ no => (nomatch no), passes⟩

theorem PremiseCode.sorted_append (p : PremiseCode) (vs : List Arity) {us : List Arity}
    (passes : p.sorted A us = true) : p.sorted A (us ++ vs) = true := by
  obtain ⟨hyps, judgment⟩ := PremiseCode.sorted_iff.mp passes
  exact PremiseCode.sorted_iff.mpr ⟨fun h mem => CodedDerivations.sorted_append vs (hyps h mem),
    CodedDerivations.sorted_append vs judgment⟩

theorem PremiseCode.sorted_renumbered (p : PremiseCode) (us : List Arity) {vs : List Arity}
    (passes : p.sorted A vs = true) : (p.renumbered us.length).sorted A (us ++ vs) = true := by
  obtain ⟨hyps, judgment⟩ := PremiseCode.sorted_iff.mp passes
  exact PremiseCode.sorted_iff.mpr ⟨List.forall_mem_map.mpr fun h mem =>
    CodedDerivations.sorted_renumbered us (hyps h mem), CodedDerivations.sorted_renumbered us judgment⟩

theorem PremiseCode.sorted_replaced (p : PremiseCode) {us vs : List Arity} {s : Nat → SchemeTree}
    (right : SchemesFor A us vs s) (passes : p.sorted A us = true) : (p.replaced s).sorted A vs = true := by
  obtain ⟨hyps, judgment⟩ := PremiseCode.sorted_iff.mp passes
  exact PremiseCode.sorted_iff.mpr ⟨List.forall_mem_map.mpr fun h mem => right.fill_sorted (hyps h mem),
    right.fill_sorted judgment⟩

theorem sorted_concluding (sorted : g.sorted A = true) {t : SchemeTree}
    (passes : t.sorted (schemeArity A g.unknowns) [] stated = true) : (g.concluding t).sorted A = true :=
  sorted_state.mpr ⟨fun _ mem => g.sorted_premise sorted mem, passes⟩

theorem sorted_below (sorted : g.sorted A = true) (passes : p.sorted A g.unknowns = true) :
    (g.below p).sorted A = true := by
  obtain ⟨hyps, judgment⟩ := PremiseCode.sorted_iff.mp passes
  exact sorted_state.mpr ⟨List.forall_mem_append.mpr ⟨fun p mem => p.sorted_append _ (g.sorted_premise sorted mem),
    List.forall_mem_map.mpr fun h mem => sorted_plain (sorted_opened (hyps h mem))⟩, sorted_opened judgment⟩

theorem sorted_replaced (sorted : g.sorted A = true) {s : Nat → SchemeTree}
    (right : SchemesFor A g.unknowns g.unknowns s) : (g.replaced s).sorted A = true :=
  sorted_state.mpr ⟨List.forall_mem_map.mpr fun p mem => p.sorted_replaced right (g.sorted_premise sorted mem),
    right.fill_sorted (g.sorted_conclusion sorted)⟩

theorem sorted_joined (sorted : g.sorted A = true) (sorted' : r.sorted A = true) {more : List PremiseCode}
    (others : ∀ p ∈ more, p.sorted A r.unknowns = true) : (g.joined r more).sorted A = true :=
  sorted_state.mpr ⟨List.forall_mem_append.mpr ⟨fun p mem => p.sorted_append _ (g.sorted_premise sorted mem),
    List.forall_mem_map.mpr fun p mem => p.sorted_renumbered _
      ((List.mem_append.mp mem).elim (r.sorted_premise sorted') (others p))⟩,
        CodedDerivations.sorted_append _ (g.sorted_conclusion sorted)⟩

section Worlds
variable {W : CodedWorlds} {T : W.World → Tree → Prop} {w : W.World} {ρ ρ' : Nat → Tree}

/-- The instance of a scheme in a world has the sort of the scheme. -/
theorem sorted_instance (known : ∀ h x, A h = some x → W.arity h = some x) {us : List Arity}
    (values : W.Values us w ρ) {t : SchemeTree} {Δ : List SortCode} {q : SortCode}
    (passes : t.sorted (schemeArity A us) Δ q = true) :
    (fill id ρ Δ.length t).sorted W.arity (Δ ++ W.context w) q = true :=
  sorted_fill known values t Δ q passes

theorem sorted_schemeAt (known : ∀ h x, A h = some x → W.arity h = some x) {us : List Arity}
    (values : W.Values us w ρ) {terms : List Tree} {Δ : List SortCode}
    (sorts : TermsOf W.arity (W.context w) terms Δ) {t : SchemeTree} {q : SortCode}
    (passes : t.sorted (schemeArity A us) Δ q = true) : (schemeAt ρ terms t).sorted W.arity (W.context w) q = true := by
  rw [schemeAt, sorts.1]
  exact Term.sorted_substitute _ (Δ ++ W.context w) _ _ _ (sorted_supplied (Δ := []) sorts.1 sorts.2)
    (sorted_instance known values passes)

/-- Schemes for the variables of a premise are terms of the right sorts. -/
theorem terms_of (known : ∀ h x, A h = some x → W.arity h = some x) {us : List Arity} (values : W.Values us w ρ)
    {ts : List SchemeTree} {qs : List SortCode} (passes : sortedAll A us [] ts (plainArities qs) = true) :
    TermsOf W.arity (W.context w) (ts.map (fill id ρ 0)) qs := by
  obtain ⟨count, all⟩ := sortedAll_at passes
  refine ⟨by rw [List.length_map, count, List.length_map], fun i q found => ?_⟩
  obtain ⟨t, there, sorted⟩ := all i ([], q) (by rw [List.getElem?_map, found]; rfl)
  exact ⟨fill id ρ 0 t, by rw [List.getElem?_map, there]; rfl, sorted_instance known values (Δ := []) sorted⟩

theorem fill_terms {us : List Arity} {ts : List SchemeTree} {as : List Arity} (passes : sortedAll A us [] ts as = true)
    {t : SchemeTree} {Δ : List SortCode} {q : SortCode} (sorted : t.sorted (schemeArity A us) Δ q = true) :
    fill id ρ 0 (t.substituteMany (supplied 0 ts)) = schemeAt ρ (ts.map (fill id ρ 0)) t := by
  rw [schemeAt, List.length_map]
  refine instance_supplied ρ (fun u mem => ?_) (conforms_of_sorted sorted)
  obtain ⟨n, there⟩ := List.mem_iff_getElem?.mp mem
  have law := valueOf_conform passes n
  rwa [valueOf, there] at law

/-- **A premise stands if what it asks for is valid.** -/
theorem stands_of_below (kept : Kept T) (sorted : g.sorted A = true) (passes : p.sorted A g.unknowns = true)
    (valid : Valid T (g.below p)) (values : W.Values g.unknowns w ρ)
    (premises : ∀ p ∈ g.premises, Stands T g.unknowns w ρ p) : Stands T g.unknowns w ρ p := by
  intro v δ later terms sorts hyps
  have old : ∀ n < g.unknowns.length, bothValues g.unknowns.length (movedValues g.unknowns δ ρ)
      (fun i => terms[i]?.getD (.idx 0)) n = movedValues g.unknowns δ ρ n :=
    fun n below => by rw [bothValues, ite_eq_left below]
  have new : ∀ i u, terms[i]? = some u → bothValues g.unknowns.length (movedValues g.unknowns δ ρ)
      (fun i => terms[i]?.getD (.idx 0)) (g.unknowns.length + i) = u := fun i u found => by
    rw [bothValues, ite_eq_right (by omega), Nat.add_sub_cancel_left, found, Option.getD_some]
  obtain ⟨sortedHyps, sortedJudgment⟩ := PremiseCode.sorted_iff.mp passes
  have shown := valid v _ ((values.moved later).opened sorts) (List.forall_mem_append.mpr ⟨fun p mem => ?_,
    List.forall_mem_map.mpr fun h mem => ?_⟩)
  · change T v (fill id _ 0 (opened g.unknowns.length p.binders.length p.judgment)) at shown
    rwa [schemeAt_opened sorts.1 old new sortedJudgment] at shown
  · exact (CodedWorlds.stands_congr (fun n below => (old n below).symm) (g.sorted_premise sorted mem)).mp
      ((premises p mem).moved later)
  · refine (CodedWorlds.stands_plain kept (sorted_opened (sortedHyps h mem))).mpr ?_
    rw [schemeAt_opened sorts.1 old new (sortedHyps h mem)]
    exact hyps h mem

/-- **The conclusion of a state holds if it is valid with schemes that have the values of its unknowns.** -/
theorem holds_of_replaced (sorted : g.sorted A = true) {s : Nat → SchemeTree}
    (right : SchemesFor A g.unknowns g.unknowns s) (fits : Fits g.unknowns ρ ρ s) (valid : Valid T (g.replaced s))
    (values : W.Values g.unknowns w ρ) (premises : ∀ p ∈ g.premises, Stands T g.unknowns w ρ p) :
    T w (fill id ρ 0 g.conclusion) := by
  have law := right.fill_eq fits (g.sorted_conclusion sorted)
  rw [List.length_nil] at law
  rw [← law]
  exact valid w ρ values (List.forall_mem_map.mpr fun p mem => (CodedWorlds.stands_replaced right.sorted right.conform
    fits (g.sorted_premise sorted mem)).mpr (premises p mem))

/-- The state of a case has sorts. -/
theorem sorted_caseOf {fuel : Nat} {h : SchemeTree} {more : List PremiseCode} (sorted : g.sorted A = true)
    (sorted' : r.sorted A = true) (others : ∀ p ∈ more, p.sorted A r.unknowns = true)
    (judgment : h.sorted (schemeArity A g.unknowns) [] stated = true) {g' : InferenceCode}
    (found : g.caseOf A fuel h r more = some g') : g'.sorted A = true := by
  obtain ⟨s, solved, rfl⟩ := Option.map_eq_some_iff.mp found
  refine sorted_replaced (sorted_joined sorted sorted' others) ((solve_right fuel _ [] _ itself_right
    (List.forall_mem_singleton.mpr ⟨[], stated, rfl, sorted_renumbered _ (r.sorted_conclusion sorted'),
      sorted_append _ judgment⟩) fun _ no => nomatch no).1 s solved)

/-- **The case of a clause is enough** where the judgment holds by this clause. -/
theorem holds_of_case {fuel : Nat} {h : SchemeTree} {more : List PremiseCode} (sorted : g.sorted A = true)
    (sorted' : r.sorted A = true) (others : ∀ p ∈ more, p.sorted A r.unknowns = true)
    (judgment : h.sorted (schemeArity A g.unknowns) [] stated = true)
    (valid : ∀ g', g.caseOf A fuel h r more = some g' → Valid T g') (values : W.Values g.unknowns w ρ)
    (values' : W.Values r.unknowns w ρ') (same : (fill id ρ' 0 r.conclusion : Tree) = fill id ρ 0 h)
    (premises : ∀ p ∈ g.premises, Stands T g.unknowns w ρ p)
    (premises' : ∀ p ∈ r.premises ++ more, Stands T r.unknowns w ρ' p) : T w (fill id ρ 0 g.conclusion) := by
  have old : ∀ n < g.unknowns.length, ρ n = bothValues g.unknowns.length ρ ρ' n :=
    fun n below => by rw [bothValues, ite_eq_left below]
  have holds : (⟨0, renumbered g.unknowns.length r.conclusion, h⟩ : Equation).Holds
      (bothValues g.unknowns.length ρ ρ') := by
    refine (fill_renumbered g.unknowns ρ ρ' 0 r.conclusion).trans (same.trans ?_)
    exact instance_congr (Δ := []) old judgment
  obtain ⟨first, second⟩ := solve_right (A := A) fuel [⟨0, renumbered g.unknowns.length r.conclusion, h⟩] []
    (itself (g.unknowns ++ r.unknowns)) itself_right (List.forall_mem_singleton.mpr ⟨[], stated, rfl,
      sorted_renumbered _ (r.sorted_conclusion sorted'), sorted_append _ judgment⟩) fun _ no => nomatch no
  obtain ⟨s, solved, fits⟩ := second _ (itself_fits _) (List.forall_mem_singleton.mpr holds) fun _ no => nomatch no
  have there := holds_of_replaced (sorted_joined sorted sorted' others) (first s solved) fits
    (valid _ (Option.map_eq_some_iff.mpr ⟨s, solved, rfl⟩)) (values.both values') (List.forall_mem_append.mpr
      ⟨fun p mem => (CodedWorlds.stands_congr old (g.sorted_premise sorted mem)).mp (premises p mem),
        List.forall_mem_map.mpr fun p mem => CodedWorlds.stands_renumbered.mpr (premises' p mem)⟩)
  have law := instance_congr (operation := (id : HeadCode → HeadCode)) old (g.sorted_conclusion sorted)
  rw [List.length_nil] at law
  rw [law]
  exact there
end Worlds
end States

/-! ## Steps -/

/-- **A step of a proof.** -/
inductive ProofStep where
  /-- The premise of the state at this place, with values for its variables. -/
  | given (place : Nat) (values : List SchemeTree)
  /-- The known clause at this place, with values for its unknowns. -/
  | clause (place : Nat) (values : List SchemeTree)
  /-- A premise that is shown first. -/
  | cut (premise : PremiseCode)
  /-- The inferences by which the premise at this place can hold. -/
  | cases (place : Nat)
  /-- The two terms of the premise at this place are the same. -/
  | identify (place : Nat)
  /-- Further variables with hypotheses about them, and terms of their sorts. -/
  | extend (sorts : List SortCode) (hypotheses values : List SchemeTree)
  /-- The premise at this place holds nowhere. -/
  | absurd (place : Nat)
  /-- An induction over the inferences by which the premise at this place can hold. -/
  | induction (place : Nat)

/-- The inferences that conclude the judgment with the number `i`. -/
def inferencesFor (i : Nat) (rs : List InferenceCode) : List InferenceCode :=
  rs.filter fun r => (judgmentOf r.conclusion).any (Nat.beq i)

/-- The scheme at the place in the second fields at which the unknown `n` stands in the first ones. -/
def argumentAt : Fields (HeadCode ⊕ Nat) → Fields (HeadCode ⊕ Nat) → Nat → Option SchemeTree
  | .cons _ (.node (.inr m) .nil) fs, .cons _ t gs, n => bif Nat.beq m n then some t else argumentAt fs gs n
  | _, _, _ => none

/-- The fields of a scheme. -/
def fieldsIn : SchemeTree → Fields (HeadCode ⊕ Nat)
  | .node _ fields => fields
  | .idx _ => .nil

/-- What the unknowns of a state are in the hypothesis of an induction over the judgment `h`, for the judgment `t` below
`b` variables: the terms of `t` for the unknowns in `h`, and a variable for every other one. -/
def inductionValues (count : Nat) (h t : SchemeTree) (b : Nat) : List SchemeTree :=
  (List.range count).map fun n => (argumentAt (fieldsIn h) (fieldsIn t) n).getD (.idx (b + n))

/-- **The hypothesis of an induction** over the premise `h` at the place `k` of a state, for a premise of an inference
with the unknowns `vs`: what is to be shown, for this premise in the place of `h`. -/
def inductionHypothesis (A : HeadCode → Option (List Arity × SortCode)) (g : InferenceCode) (k : Nat) (h : SchemeTree)
    (vs : List Arity) (p : PremiseCode) : Option PremiseCode :=
  bif sortedAll A vs (p.binders ++ g.unknowns.map (·.2))
        (inductionValues g.unknowns.length h p.judgment p.binders.length) g.unknowns &&
      (fill Sum.inl (valueOf (inductionValues g.unknowns.length h p.judgment p.binders.length)) 0 h).equal p.judgment
    then some ⟨p.binders ++ g.unknowns.map (·.2),
      p.hypotheses ++ (g.premises.eraseIdx k).map fun o =>
        fill Sum.inl (valueOf (inductionValues g.unknowns.length h p.judgment p.binders.length)) 0 o.judgment,
      fill Sum.inl (valueOf (inductionValues g.unknowns.length h p.judgment p.binders.length)) 0 g.conclusion⟩
    else none

/-- **What proofs by cases rest on.** -/
structure Reasoning where
  /-- The fields and the results of the operations, and the fields of the judgments. -/
  arity : HeadCode → Option (List Arity × SortCode)
  kinds : Kinds
  /-- The inferences of the logic. -/
  logic : List InferenceCode
  /-- The inferences by which the other judgments hold. -/
  layers : Layers
  /-- Judgments about texts. -/
  text : Nat → Bool
  /-- How many equations are looked at for one case. -/
  fuel : Nat

namespace Reasoning
variable (R : Reasoning)

/-- The inferences by which alone a judgment holds, if this is known. -/
def only (i : Nat) : Option (List InferenceCode) :=
  bif Nat.beq (R.layers.rank i) 0 then
    bif R.kinds.own i && R.kinds.settled i then some (inferencesFor i R.logic) else none
  else some (inferencesFor i R.layers.inferences)

/-- Whether a judgment about two terms of one sort holds only of a term and itself. -/
def reflexive (i : Nat) : Bool :=
  (match R.arity (.judgment i []) with
    | some ([([], q), ([], q')], _) => q.same q'
    | _ => false) &&
  match R.only i with
    | some rs => rs.all fun r => match r.conclusion with
      | .node (.inl _) (.cons 0 (.node (.inr n) .nil) (.cons 0 (.node (.inr m) .nil) .nil)) => Nat.beq n m
      | _ => false
    | none => false

/-- Whether the conclusion of a state holds in all states of the logic. -/
def quiet (g : InferenceCode) : Bool := (judgmentOf g.conclusion).any R.kinds.quiet

/-- What is left of a premise with values for its variables: its hypotheses. -/
def leftOf (g : InferenceCode) (p : PremiseCode) (values : List SchemeTree) : Option (List InferenceCode) :=
  bif sortedAll R.arity g.unknowns [] values (plainArities p.binders) &&
      (p.judgment.substituteMany (supplied 0 values)).equal g.conclusion then
    some (p.hypotheses.map fun h => g.concluding (h.substituteMany (supplied 0 values)))
  else none

/-- What is left of a clause with values for its unknowns: its premises. -/
def leftOfClause (g r : InferenceCode) (values : List SchemeTree) : Option (List InferenceCode) :=
  bif sortedAll R.arity g.unknowns [] values r.unknowns &&
      (fill Sum.inl (valueOf values) 0 r.conclusion).equal g.conclusion then
    some (r.premises.map fun p => g.below (p.replaced (valueOf values)))
  else none

/-- The states for the inferences by which the judgment `h` can hold. -/
def casesOf (g : InferenceCode) (h : SchemeTree) : Option (List InferenceCode) :=
  match judgmentOf h with
  | some i => (R.only i).map (·.filterMap fun r => g.caseOf R.arity R.fuel h r [])
  | none => none

/-- The state that is left when both terms of a judgment are the same. -/
def identified (g : InferenceCode) (p : PremiseCode) : Option (List InferenceCode) :=
  match p.judgment with
  | .node (.inl (.judgment i [])) (.cons 0 l (.cons 0 r .nil)) =>
      bif R.reflexive i && (p.binders.all R.kinds.sort && p.hypotheses.all (R.kinds.assumable p.binders)) then
        some ((solve R.arity g.unknowns R.fuel [⟨p.binders.length, l, r⟩] [] (itself g.unknowns)).toList.map
          fun s => g.replaced s)
      else none
  | _ => none

/-- The state with further variables. -/
def extended (g : InferenceCode) (sorts : List SortCode) (hypotheses values : List SchemeTree) :
    Option (List InferenceCode) :=
  bif (judgmentOf g.conclusion).any R.text && (sorts.all R.kinds.sort &&
      (hypotheses.all (fun h => R.kinds.assumable sorts h && h.sorted (schemeArity R.arity g.unknowns) sorts stated) &&
        sortedAll R.arity g.unknowns [] values (plainArities sorts))) then
    some [⟨0, g.unknowns ++ plainArities sorts,
      g.premises ++ hypotheses.map fun h => plainPremise (opened g.unknowns.length sorts.length h), g.conclusion⟩]
  else none

/-- Whether a judgment holds nowhere, since its first term is no variable. -/
def nowhere : SchemeTree → Bool
  | .node (.inl (.judgment i _)) (.cons _ (.node (.inl _) _) _) =>
      R.kinds.declares i && Nat.beq (R.layers.rank i) 0
  | _ => false

/-- The states of an induction. -/
def inductionOver (g : InferenceCode) (k : Nat) (h : SchemeTree) : Option (List InferenceCode) :=
  match judgmentOf h with
  | some i =>
      bif Nat.blt 0 (R.layers.rank i) && (g.unknowns.all (·.1.isEmpty) &&
          (g.premises.eraseIdx k).all fun o => o.binders.isEmpty && o.hypotheses.isEmpty) then
        some ((inferencesFor i R.layers.inferences).filterMap fun r =>
          g.caseOf R.arity R.fuel h r (r.premises.filterMap (inductionHypothesis R.arity g k h r.unknowns)))
      else none
  | none => none

/-- **What a step leaves of a state**, if the step is right. `known` has the clauses that are known to be valid. -/
def asked (known : Nat → Option InferenceCode) (g : InferenceCode) : ProofStep → Option (List InferenceCode)
  | .given k values => (g.premises[k]?).bind fun p => R.leftOf g p values
  | .clause k values => (known k).bind fun r => R.leftOfClause g r values
  | .cut p => bif p.sorted R.arity g.unknowns then
      some [g.below p, ⟨0, g.unknowns, g.premises ++ [p], g.conclusion⟩] else none
  | .cases k => match g.premises[k]? with
    | some ⟨[], [], h⟩ => bif R.quiet g then R.casesOf g h else none
    | _ => none
  | .identify k => (g.premises[k]?).bind fun p => bif R.quiet g then R.identified g p else none
  | .extend sorts hypotheses values => bif R.quiet g then R.extended g sorts hypotheses values else none
  | .absurd k => match g.premises[k]? with
    | some ⟨[], [], h⟩ => bif R.quiet g && R.nowhere h then some [] else none
    | _ => none
  | .induction k => match g.premises[k]? with
    | some ⟨[], [], h⟩ => bif R.quiet g then R.inductionOver g k h else none
    | _ => none

/-- What has to be right about the texts. -/
structure Right : Prop where
  fits : R.layers.fits R.arity = true
  /-- The judgments of the logic have no further inferences. -/
  apart : ∀ i, R.kinds.own i = true → R.layers.rank i = 0
  sorted : ∀ c ∈ R.logic, c.sorted R.arity = true
  consists : ∀ c ∈ R.logic, c.consistsOf R.kinds.own = true
  textual : R.layers.textual R.text = true
  ranked : ∀ i, R.text i = true → R.layers.rank i ≠ 0
end Reasoning

/-! ## The steps are right -/

theorem mem_inferencesFor {i : Nat} {rs : List InferenceCode} {r : InferenceCode} :
    r ∈ inferencesFor i rs ↔ r ∈ rs ∧ judgmentOf r.conclusion = some i := by
  rw [inferencesFor, List.mem_filter]
  refine and_congr_right fun _ => ⟨fun is => ?_, fun is => ?_⟩
  · obtain ⟨j, states, same⟩ := exists_judgment is
    rw [states, Nat.eq_of_beq_eq_true same]
  · rw [is]
    exact Nat.beq_refl i

theorem judgmentOf_fill (s : Nat → SchemeTree) (depth : Nat) : ∀ {t : SchemeTree} {i : Nat},
    judgmentOf t = some i → judgmentOf (fill Sum.inl s depth t) = some i
  | .node (.inl (.judgment _ _)) _, _, rfl => rfl

/-- States with sorts from which a state with sorts follows. -/
structure Leads {W : CodedWorlds} (A : HeadCode → Option (List Arity × SortCode)) (T : W.World → Tree → Prop)
    (gs : List InferenceCode) (g : InferenceCode) : Prop where
  sorted : ∀ g' ∈ gs, g'.sorted A = true
  valid : (∀ g' ∈ gs, Valid T g') → Valid T g

section Hypothesis
variable {A : HeadCode → Option (List Arity × SortCode)} {W : CodedWorlds} {T : W.World → Tree → Prop}
  {g : InferenceCode} {k : Nat} {h : SchemeTree} {vs : List Arity} {p p' : PremiseCode}

/-- What the hypothesis of an induction is. -/
theorem inductionHypothesis_some (found : inductionHypothesis A g k h vs p = some p') :
    ∃ ts : List SchemeTree, sortedAll A vs (p.binders ++ g.unknowns.map (·.2)) ts g.unknowns = true ∧
      fill Sum.inl (valueOf ts) 0 h = p.judgment ∧ p' = ⟨p.binders ++ g.unknowns.map (·.2),
        p.hypotheses ++ (g.premises.eraseIdx k).map fun o => fill Sum.inl (valueOf ts) 0 o.judgment,
        fill Sum.inl (valueOf ts) 0 g.conclusion⟩ := by
  unfold inductionHypothesis at found
  rw [Bool.cond_eq_ite] at found
  split at found
  · rename_i passes
    obtain ⟨sorts, same⟩ := Bool.and_eq_true_iff.mp passes
    exact ⟨_, sorts, (Term.equal_iff _ _).mp same, (Option.some.inj found).symm⟩
  · cases found

theorem sorted_inductionHypothesis (sorted : g.sorted A = true) (sorted' : p.sorted A vs = true)
    (others : ∀ o ∈ g.premises.eraseIdx k, o.binders = []) (found : inductionHypothesis A g k h vs p = some p') :
    p'.sorted A vs = true := by
  obtain ⟨ts, sorts, _, rfl⟩ := inductionHypothesis_some found
  have within {t : SchemeTree} (passes : t.sorted (schemeArity A g.unknowns) [] stated = true) :
      (fill Sum.inl (valueOf ts) 0 t).sorted (schemeArity A vs) (p.binders ++ g.unknowns.map (·.2)) stated = true :=
    sorted_fill (operation := (Sum.inl : HeadCode → HeadCode ⊕ Nat)) (arity' := schemeArity A vs)
      (fun _ _ found => found) (Γ := p.binders ++ g.unknowns.map (·.2)) (fun n a found => by
        obtain ⟨t, there, passes⟩ := (sortedAll_at sorts).2 n a found
        rwa [valueOf, there]) t [] stated passes
  refine PremiseCode.sorted_iff.mpr ⟨List.forall_mem_append.mpr ⟨fun h mem =>
    sorted_around (p.sorted_hypothesis sorted' mem) _, List.forall_mem_map.mpr fun o mem => within ?_⟩,
      within (g.sorted_conclusion sorted)⟩
  have passes := o.sorted_judgment (g.sorted_premise sorted (List.mem_of_mem_eraseIdx mem))
  rwa [others o mem] at passes

/-- **The hypothesis of an induction stands**, if what it says holds for the judgments of the premise. -/
theorem stands_inductionHypothesis (known : ∀ h x, A h = some x → W.arity h = some x) (sorted : g.sorted A = true)
    (sorted' : p.sorted A vs = true) (judgment : h.sorted (schemeArity A g.unknowns) [] stated = true)
    (plain : ∀ a ∈ g.unknowns, a.1 = []) (others : ∀ o ∈ g.premises.eraseIdx k, o.binders = [])
    (found : inductionHypothesis A g k h vs p = some p') {w : W.World} {ρ : Nat → Tree} (values : W.Values vs w ρ)
    (ih : ∀ v δ, W.Later w v δ → ∀ terms, TermsOf W.arity (W.context v) terms p.binders →
      (∀ h ∈ p.hypotheses, T v (schemeAt (movedValues vs δ ρ) terms h)) → ∀ ρ', W.Values g.unknowns v ρ' →
        fill id ρ' 0 h = schemeAt (movedValues vs δ ρ) terms p.judgment →
          (∀ o ∈ g.premises.eraseIdx k, T v (fill id ρ' 0 o.judgment)) → T v (fill id ρ' 0 g.conclusion)) :
    Stands T vs w ρ p' := by
  obtain ⟨ts, sorts, same, rfl⟩ := inductionHypothesis_some found
  intro v δ later terms terms' hyps
  obtain ⟨count, terms_at⟩ := terms'
  have fewer : p.binders.length ≤ terms.length := by rw [count, List.length_append]; omega
  have first : (terms.take p.binders.length).length = p.binders.length := by rw [List.length_take]; omega
  have firsts {t : SchemeTree} {q : SortCode} (passes : t.sorted (schemeArity A vs) p.binders q = true) :
      schemeAt (movedValues vs δ ρ) terms t = schemeAt (movedValues vs δ ρ) (terms.take p.binders.length) t := by
    conv_lhs => rw [← List.take_append_drop p.binders.length terms]
    exact schemeAt_first first passes
  have result := ih v δ later (terms.take p.binders.length) ⟨first, fun i q there => ?_⟩ (fun h mem => ?_)
    (fun n => schemeAt (movedValues vs δ ρ) terms (valueOf ts n)) (fun n a there => ?_) ?_ fun o mem => ?_
  · rw [← fill_within sorts plain (g.sorted_conclusion sorted)] at result
    exact result
  · have below := (List.getElem?_eq_some_iff.mp there).1
    obtain ⟨u, here, passes⟩ := terms_at i q (by rwa [List.getElem?_append_left below])
    exact ⟨u, by rwa [List.getElem?_take_of_lt below], passes⟩
  · rw [← firsts (p.sorted_hypothesis sorted' mem)]
    exact hyps h (List.mem_append_left _ mem)
  · obtain ⟨t, here, passes⟩ := (sortedAll_at sorts).2 n a there
    change (schemeAt (movedValues vs δ ρ) terms (valueOf ts n)).sorted W.arity (a.1 ++ W.context v) a.2 = true
    rw [plain a (List.mem_of_getElem? there)] at passes ⊢
    rw [valueOf, here]
    exact sorted_schemeAt known (values.moved later) ⟨count, terms_at⟩ passes
  · rw [← fill_within sorts plain judgment, same]
    exact firsts (p.sorted_judgment sorted')
  · have passes := o.sorted_judgment (g.sorted_premise sorted (List.mem_of_mem_eraseIdx mem))
    rw [others o mem] at passes
    rw [← fill_within sorts plain passes]
    exact hyps _ (List.mem_append_right _ (List.mem_map_of_mem mem))
end Hypothesis

namespace Reasoning
section Steps
variable {R : Reasoning} {W : CodedWorlds} (G : Ground W R.arity R.kinds R.logic) (right : R.Right)
  {g : InferenceCode} {gs : List InferenceCode}

include right in
theorem kept : Kept (R.layers.Holds G.Holds) := Layers.kept right.fits G.kept

theorem holds_quiet (quiet : R.quiet g = true) {w : W.World} (state : G.State w) (ρ : Nat → Tree) :
    R.layers.Holds G.Holds w (fill id ρ 0 g.conclusion) := by
  obtain ⟨i, states, is⟩ := exists_judgment quiet
  exact G.holds_state state (statedBy_fill ρ 0 states) is

include right in
theorem sorted_only {i : Nat} {rs : List InferenceCode} (found : R.only i = some rs) :
    ∀ r ∈ rs, r.sorted R.arity = true := by
  unfold only at found
  cases zero : Nat.beq (R.layers.rank i) 0 with
  | true =>
      rw [zero, Bool.cond_true, Bool.cond_eq_ite] at found
      split at found
      · obtain rfl := Option.some.inj found
        exact fun r mem => right.sorted r (mem_inferencesFor.mp mem).1
      · cases found
  | false =>
      rw [zero, Bool.cond_false] at found
      obtain rfl := Option.some.inj found
      exact fun r mem => Layers.fits_sorted right.fits (mem_inferencesFor.mp mem).1

include right in
/-- **Outside the states a judgment holds only by one of these inferences.** -/
theorem only_right {w : W.World} (list : ¬ G.State w) {t : Tree} {i : Nat} (states : statedBy t = some i)
    {rs : List InferenceCode} (found : R.only i = some rs) (holds : R.layers.Holds G.Holds w t) :
    ∃ r ∈ rs, ∃ ρ, W.Values r.unknowns w ρ ∧ fill id ρ 0 r.conclusion = t ∧
      ∀ p ∈ r.premises, Stands (R.layers.Holds G.Holds) r.unknowns w ρ p := by
  unfold only at found
  cases zero : Nat.beq (R.layers.rank i) 0 with
  | true =>
      rw [zero, Bool.cond_true, Bool.cond_eq_ite] at found
      split at found
      · rename_i kind
        obtain ⟨own, settled⟩ := Bool.and_eq_true_iff.mp kind
        obtain rfl := Option.some.inj found
        obtain ⟨r, mem, concludes, rest⟩ :=
          G.only_by_logic right.apart right.consists list states own settled holds
        exact ⟨r, mem_inferencesFor.mpr ⟨mem, concludes⟩, rest⟩
      · cases found
  | false =>
      rw [zero, Bool.cond_false] at found
      obtain rfl := Option.some.inj found
      obtain ⟨r, mem, concludes, rest⟩ := G.only_by_inference right.fits right.apart list states
        (Nat.ne_of_beq_eq_false zero) holds
      exact ⟨r, mem_inferencesFor.mpr ⟨mem, concludes⟩, rest⟩

theorem leftOf_right (sorted : g.sorted R.arity = true) {p : PremiseCode} (mem : p ∈ g.premises)
    {values : List SchemeTree} (found : R.leftOf g p values = some gs) :
    Leads R.arity (R.layers.Holds G.Holds) gs g := by
  unfold leftOf at found
  rw [Bool.cond_eq_ite] at found
  split at found
  · rename_i passes
    obtain ⟨sorts, same⟩ := Bool.and_eq_true_iff.mp passes
    have same := (Term.equal_iff _ _).mp same
    obtain rfl := Option.some.inj found
    have sortedP := g.sorted_premise sorted mem
    obtain ⟨count, all⟩ := sortedAll_at sorts
    refine ⟨List.forall_mem_map.mpr fun h inside => sorted_concluding sorted ?_, fun valid w ρ values' premises => ?_⟩
    · refine Term.sorted_substitute h (p.binders ++ []) [] _ stated (sorted_supplied (Δ := [])
        (count.trans (List.length_map ..)) fun i q found => all i ([], q) (by rw [List.getElem?_map, found]; rfl)) ?_
      rw [List.append_nil]
      exact p.sorted_hypothesis sortedP inside
    · rw [← same, fill_terms sorts (p.sorted_judgment sortedP)]
      refine (premises p mem).use (terms_of G.arity values' sorts) fun h inside => ?_
      rw [← fill_terms sorts (p.sorted_hypothesis sortedP inside)]
      exact valid _ (List.mem_map_of_mem inside) w ρ values' premises
  · cases found

include right in
theorem leftOfClause_right (sorted : g.sorted R.arity = true) {r : InferenceCode} (sorted' : r.sorted R.arity = true)
    (known : Valid (R.layers.Holds G.Holds) r) {values : List SchemeTree}
    (found : R.leftOfClause g r values = some gs) : Leads R.arity (R.layers.Holds G.Holds) gs g := by
  unfold leftOfClause at found
  rw [Bool.cond_eq_ite] at found
  split at found
  · rename_i passes
    obtain ⟨sorts, same⟩ := Bool.and_eq_true_iff.mp passes
    have same := (Term.equal_iff _ _).mp same
    obtain rfl := Option.some.inj found
    have schemes := values_right sorts
    refine ⟨List.forall_mem_map.mpr fun p mem => sorted_below sorted (p.sorted_replaced schemes
      (r.sorted_premise sorted' mem)), fun valid w ρ values' premises => ?_⟩
    have fits : Fits r.unknowns ρ (fun n => fill id ρ (argumentsOf r.unknowns n) (valueOf values n)) (valueOf values) :=
      fun n a found => congrArg (fill id ρ · (valueOf values n)) (argumentsOf_eq found).symm
    have law := schemes.fill_eq fits (r.sorted_conclusion sorted')
    rw [List.length_nil, same] at law
    rw [law]
    refine known w _ (fun n a found => ?_) fun p mem => (CodedWorlds.stands_replaced schemes.sorted schemes.conform fits
      (r.sorted_premise sorted' mem)).mp (stands_of_below (kept G right) sorted (p.sorted_replaced schemes
        (r.sorted_premise sorted' mem)) (valid _ (List.mem_map_of_mem mem)) values' premises)
    rw [argumentsOf_eq found]
    exact sorted_instance G.arity values' (schemes.sorted n a found)
  · cases found

include right in
theorem cut_right (sorted : g.sorted R.arity = true) {p : PremiseCode} (passes : p.sorted R.arity g.unknowns = true) :
    Leads R.arity (R.layers.Holds G.Holds) [g.below p, ⟨0, g.unknowns, g.premises ++ [p], g.conclusion⟩] g := by
  refine ⟨List.forall_mem_cons.mpr ⟨sorted_below sorted passes, List.forall_mem_singleton.mpr (sorted_state.mpr
    ⟨List.forall_mem_append.mpr ⟨fun _ mem => g.sorted_premise sorted mem, List.forall_mem_singleton.mpr passes⟩,
      g.sorted_conclusion sorted⟩)⟩, fun valid w ρ values premises => ?_⟩
  obtain ⟨first, rest⟩ := List.forall_mem_cons.mp valid
  exact List.forall_mem_singleton.mp rest w ρ values (List.forall_mem_append.mpr ⟨premises,
    List.forall_mem_singleton.mpr (stands_of_below (g := g) (kept G right) sorted passes first values premises)⟩)

include right in
theorem casesOf_right (sorted : g.sorted R.arity = true) (quiet : R.quiet g = true) {h : SchemeTree}
    (mem : plainPremise h ∈ g.premises) (found : R.casesOf g h = some gs) :
    Leads R.arity (R.layers.Holds G.Holds) gs g := by
  have judgment := PremiseCode.sorted_judgment (g.sorted_premise sorted mem)
  unfold casesOf at found
  split at found
  · rename_i i states
    obtain ⟨rs, only, rfl⟩ := Option.map_eq_some_iff.mp found
    refine ⟨fun g' inside => ?_, fun valid w ρ values premises => ?_⟩
    · obtain ⟨r, there, case⟩ := List.mem_filterMap.mp inside
      exact sorted_caseOf (more := []) sorted (sorted_only right only r there) (fun _ no => nomatch no) judgment case
    · by_cases state : G.State w
      · exact holds_quiet G quiet state ρ
      · obtain ⟨r, there, ρ', values', same, stand⟩ := only_right G right state (statedBy_fill ρ 0 states) only
          ((CodedWorlds.stands_plain (kept G right) judgment).mp (premises _ mem))
        exact holds_of_case (more := []) sorted (sorted_only right only r there) (fun _ no => nomatch no) judgment
          (fun g' case => valid g' (List.mem_filterMap.mpr ⟨r, there, case⟩)) values values' same premises
          (List.forall_mem_append.mpr ⟨stand, fun _ no => (nomatch no)⟩)
  · cases found

theorem nowhere_right {h : SchemeTree} (quiet : R.quiet g = true) (mem : plainPremise h ∈ g.premises)
    (never : R.nowhere h = true) : Leads R.arity (R.layers.Holds G.Holds) [] g := by
  refine ⟨fun _ no => (nomatch no), fun _ w ρ values premises => ?_⟩
  by_cases state : G.State w
  · exact holds_quiet G quiet state ρ
  · exfalso
    unfold nowhere at never
    split at never
    · rename_i i sorts n o fields rest
      obtain ⟨declares, zero⟩ := Bool.and_eq_true_iff.mp never
      have holds := (premises _ mem).use (terms := []) ⟨rfl, fun _ _ no => by simp [plainPremise] at no⟩
        fun _ no => nomatch no
      rw [schemeAt_nil] at holds
      obtain ⟨x, is⟩ := G.declared state declares
        ((Layers.holds_already (statedBy_fill ρ 0 rfl) (Nat.eq_of_beq_eq_true zero)).mp holds)
      cases is
    · cases never

include right in
theorem identified_right (sorted : g.sorted R.arity = true) (quiet : R.quiet g = true) {p : PremiseCode}
    (mem : p ∈ g.premises) (found : R.identified g p = some gs) : Leads R.arity (R.layers.Holds G.Holds) gs g := by
  have sortedP := g.sorted_premise sorted mem
  obtain ⟨bs, hs, j⟩ := p
  unfold identified at found
  split at found
  · rename_i i l r is
    subst is
    rw [Bool.cond_eq_ite] at found
    split at found
    · rename_i passes
      obtain ⟨reflexive, rest⟩ := Bool.and_eq_true_iff.mp passes
      obtain ⟨sorts, assumable⟩ := Bool.and_eq_true_iff.mp rest
      obtain rfl := Option.some.inj found
      obtain ⟨fields, alone⟩ := Bool.and_eq_true_iff.mp reflexive
      have equation : (⟨bs.length, l, r⟩ : Equation).Sorted R.arity g.unknowns := by
        obtain ⟨as, known, inner⟩ := Term.sorted_node.mp (PremiseCode.sorted_judgment sortedP)
        have known : R.arity (.judgment i []) = some (as, stated) := known
        rw [known] at fields
        obtain ⟨bs₁, q₁, others₁, rfl, none₁, first, inner⟩ := Fields.sorted_cons.mp inner
        obtain ⟨bs₂, q₂, others₂, rfl, none₂, second, inner⟩ := Fields.sorted_cons.mp inner
        obtain rfl := Fields.sorted_nil.mp inner
        obtain rfl := List.length_eq_zero_iff.mp none₁.symm
        obtain rfl := List.length_eq_zero_iff.mp none₂.symm
        obtain rfl := (SortCode.same_iff q₁ q₂).mp fields
        exact ⟨bs, q₁, rfl, first, second⟩
      have solved := solve_right (A := R.arity) R.fuel [⟨bs.length, l, r⟩] [] (itself g.unknowns) itself_right
        (List.forall_mem_singleton.mpr equation) fun _ no => nomatch no
      refine ⟨List.forall_mem_map.mpr fun s there => sorted_replaced sorted (solved.1 s (Option.mem_toList.mp there)),
        fun valid w ρ values premises => ?_⟩
      by_cases state : G.State w
      · exact holds_quiet G quiet state ρ
      · obtain ⟨v, list, context, later, hold⟩ := G.extended state values bs hs (List.all_eq_true.mp sorts)
          fun h inside => ⟨List.all_eq_true.mp assumable h inside, PremiseCode.sorted_hypothesis sortedP inside⟩
        have shown := premises _ mem v _ later ((List.range bs.length).map .idx) ⟨by
            rw [List.length_map, List.length_range], fun x q there => ⟨.idx x, by
              rw [List.getElem?_map, List.getElem?_range (List.getElem?_eq_some_iff.mp there).1]; rfl,
              Term.sorted_idx.mpr (by
                rw [context, List.getElem?_append_left (List.getElem?_eq_some_iff.mp there).1]; exact there)⟩⟩
          fun h inside => by
            rw [schemeAt_variables ρ (PremiseCode.sorted_hypothesis sortedP inside)]
            exact Layers.holds_of_already (hold h inside)
        rw [schemeAt_variables ρ (PremiseCode.sorted_judgment sortedP)] at shown
        cases one : R.only i with
        | none => simp only [one, Bool.false_eq_true] at alone
        | some rs =>
            simp only [one] at alone
            obtain ⟨r', there, ρ', _, same, _⟩ := only_right G right list (statedBy_fill ρ _ rfl) one shown
            have form := List.all_eq_true.mp alone r' there
            have holds : (⟨bs.length, l, r⟩ : Equation).Holds ρ := by
              split at form
              · rename_i h n m is
                obtain rfl := Nat.eq_of_beq_eq_true form
                rw [is] at same
                obtain ⟨_, inner⟩ := Term.node.inj same
                obtain ⟨_, first, inner⟩ := Fields.cons.inj inner
                obtain ⟨_, second, _⟩ := Fields.cons.inj inner
                exact first.symm.trans second
              · cases form
            obtain ⟨s, found, fits⟩ := solved.2 ρ (itself_fits ρ) (List.forall_mem_singleton.mpr holds)
              fun _ no => nomatch no
            exact holds_of_replaced sorted (solved.1 s found) fits (valid _ (List.mem_map_of_mem
              (Option.mem_toList.mpr found))) values premises
    · cases found
  · cases found

include right in
theorem extended_right (sorted : g.sorted R.arity = true) (quiet : R.quiet g = true) {qs : List SortCode}
    {hs values : List SchemeTree} (found : R.extended g qs hs values = some gs) :
    Leads R.arity (R.layers.Holds G.Holds) gs g := by
  unfold extended at found
  rw [Bool.cond_eq_ite] at found
  split at found
  · rename_i passes
    obtain ⟨textual, rest⟩ := Bool.and_eq_true_iff.mp passes
    obtain ⟨sorts, rest⟩ := Bool.and_eq_true_iff.mp rest
    obtain ⟨hyps, inside⟩ := Bool.and_eq_true_iff.mp rest
    obtain rfl := Option.some.inj found
    have hyps (h : SchemeTree) (mem : h ∈ hs) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hyps h mem)
    refine ⟨List.forall_mem_singleton.mpr (sorted_state.mpr ⟨List.forall_mem_append.mpr
      ⟨fun p mem => p.sorted_append _ (g.sorted_premise sorted mem), List.forall_mem_map.mpr fun h mem =>
        sorted_plain (sorted_opened (hyps h mem).2)⟩, sorted_append _ (g.sorted_conclusion sorted)⟩),
      fun valid w ρ values' premises => ?_⟩
    by_cases state : G.State w
    · exact holds_quiet G quiet state ρ
    · obtain ⟨v, list, context, later, hold⟩ := G.extended state values' qs hs (List.all_eq_true.mp sorts)
        fun h mem => hyps h mem
      have terms : TermsOf W.arity (W.context v) ((List.range qs.length).map .idx) qs := ⟨by
        rw [List.length_map, List.length_range], fun x q there => ⟨.idx x, by
          rw [List.getElem?_map, List.getElem?_range (List.getElem?_eq_some_iff.mp there).1]; rfl,
          Term.sorted_idx.mpr (by
            rw [context, List.getElem?_append_left (List.getElem?_eq_some_iff.mp there).1]; exact there)⟩⟩
      have old : ∀ n < g.unknowns.length, bothValues g.unknowns.length
          (movedValues g.unknowns (fun i => .idx (qs.length + i)) ρ)
          (fun i => ((List.range qs.length).map Term.idx)[i]?.getD (.idx 0)) n =
            movedValues g.unknowns (fun i => .idx (qs.length + i)) ρ n :=
        fun n below => by rw [bothValues, ite_eq_left below]
      have new : ∀ i u, ((List.range qs.length).map Term.idx)[i]? = some u → bothValues g.unknowns.length
          (movedValues g.unknowns (fun i => .idx (qs.length + i)) ρ)
          (fun i => ((List.range qs.length).map Term.idx)[i]?.getD (.idx 0)) (g.unknowns.length + i) = u :=
        fun i u found => by
          rw [bothValues, ite_eq_right (by omega), Nat.add_sub_cancel_left, found, Option.getD_some]
      have shown := List.forall_mem_singleton.mp valid v _ ((values'.moved later).opened terms)
        (List.forall_mem_append.mpr ⟨fun p mem => (CodedWorlds.stands_congr (fun n below => (old n below).symm)
          (g.sorted_premise sorted mem)).mp ((premises p mem).moved later), List.forall_mem_map.mpr fun h mem => by
            refine (CodedWorlds.stands_plain (kept G right) (sorted_opened (hyps h mem).2)).mpr ?_
            rw [schemeAt_opened terms.1 old new (hyps h mem).2, schemeAt_variables ρ (hyps h mem).2]
            exact Layers.holds_of_already (hold h mem)⟩)
      have law := instance_congr (operation := (id : HeadCode → HeadCode)) old (g.sorted_conclusion sorted)
      rw [List.length_nil] at law
      obtain ⟨i, states, is⟩ := exists_judgment textual
      obtain ⟨count, all⟩ := terms_of G.arity values' inside
      have back := G.moved_text right.fits right.apart right.textual right.ranked list (statedBy_fill _ 0 states) is
        shown w (δ := supplied 0 (values.map (fill id ρ 0))) (by
          rw [context]
          exact sorted_supplied (Δ := []) count all)
      change R.layers.Holds G.Holds w (Term.substituteMany _ (fill id _ 0 g.conclusion)) at back
      rw [law, ← g.conclusion_moved sorted, Term.substituteMany_comp] at back
      have same : (fun i => Term.substituteMany (supplied 0 (values.map (fill id ρ 0)))
          (.idx (qs.length + i) : Tree)) = .idx := funext fun i => by
        rw [Term.substituteMany_idx, supplied_above (by omega), count]
        congr 1
        omega
      rwa [same, Term.substituteMany_ids] at back
  · cases found

include right in
theorem inductionOver_right (sorted : g.sorted R.arity = true) (quiet : R.quiet g = true) {k : Nat} {h : SchemeTree}
    (there : g.premises[k]? = some (plainPremise h)) (found : R.inductionOver g k h = some gs) :
    Leads R.arity (R.layers.Holds G.Holds) gs g := by
  have mem := List.mem_of_getElem? there
  have judgment := PremiseCode.sorted_judgment (g.sorted_premise sorted mem)
  unfold inductionOver at found
  split at found
  · rename_i i states
    rw [Bool.cond_eq_ite] at found
    split at found
    · rename_i passes
      obtain ⟨positive, rest⟩ := Bool.and_eq_true_iff.mp passes
      obtain ⟨plain, others⟩ := Bool.and_eq_true_iff.mp rest
      obtain ⟨n, rank⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_ble_eq_true positive)
      have plain : ∀ a ∈ g.unknowns, a.1 = [] := fun a mem => List.isEmpty_iff.mp (List.all_eq_true.mp plain a mem)
      have others : ∀ o ∈ g.premises.eraseIdx k, o.binders = [] ∧ o.hypotheses = [] := fun o mem =>
        (Bool.and_eq_true_iff.mp (List.all_eq_true.mp others o mem)).imp List.isEmpty_iff.mp List.isEmpty_iff.mp
      have single : ∀ o ∈ g.premises.eraseIdx k, o = plainPremise o.judgment := fun o mem => by
        obtain ⟨bs, hs, j⟩ := o
        obtain ⟨rfl, rfl⟩ := others _ mem
        rfl
      obtain rfl := Option.some.inj found
      have more {r : InferenceCode} (sorted' : r.sorted R.arity = true) :
          ∀ p ∈ r.premises.filterMap (inductionHypothesis R.arity g k h r.unknowns),
            p.sorted R.arity r.unknowns = true :=
        fun p' inside => by
          obtain ⟨p, from', is⟩ := List.mem_filterMap.mp inside
          exact sorted_inductionHypothesis sorted (r.sorted_premise sorted' from') (fun o mem => (others o mem).1) is
      have fine {r : InferenceCode} (inside : r ∈ inferencesFor i R.layers.inferences) : r.sorted R.arity = true :=
        Layers.fits_sorted right.fits (mem_inferencesFor.mp inside).1
      refine ⟨fun g' inside => ?_, fun valid w ρ values premises => ?_⟩
      · obtain ⟨r, from', case⟩ := List.mem_filterMap.mp inside
        exact sorted_caseOf sorted (fine from') (more (fine from')) judgment case
      · have all := G.induction right.fits right.apart (n := n)
          (C := fun w t => ∀ ρ, W.Values g.unknowns w ρ → fill id ρ 0 h = t →
            (∀ o ∈ g.premises.eraseIdx k, R.layers.Holds G.Holds w (fill id ρ 0 o.judgment)) →
              R.layers.Holds G.Holds w (fill id ρ 0 g.conclusion))
          (fun state _ ρ _ _ _ => holds_quiet G quiet state ρ)
          (fun r from' is w ρ' _ values' stand ih ρ values same hold => ?_) (statedBy_fill ρ 0 states) rank
          ((CodedWorlds.stands_plain (kept G right) judgment).mp (premises _ mem)) ρ values rfl fun o mem => by
            have stands := premises o (List.mem_of_mem_eraseIdx mem)
            rw [single o mem] at stands
            exact (CodedWorlds.stands_plain (kept G right) (PremiseCode.sorted_judgment
              (single o mem ▸ g.sorted_premise sorted (List.mem_of_mem_eraseIdx mem)))).mp stands
        · exact all
        · obtain ⟨j, states', _⟩ := exists_ranked is
          obtain rfl := Option.some.inj ((statedBy_fill ρ' 0 states').symm.trans
            ((congrArg statedBy same.symm).trans (statedBy_fill ρ 0 states)))
          have from'' := mem_inferencesFor.mpr ⟨from', states'⟩
          refine holds_of_case sorted (fine from'') (more (fine from'')) judgment
            (fun g' case => valid g' (List.mem_filterMap.mpr ⟨r, from'', case⟩)) values values' same.symm
            (fun p mem => ?_) (List.forall_mem_append.mpr ⟨stand, fun p' inside => ?_⟩)
          · obtain ⟨x, at'⟩ := List.mem_iff_getElem?.mp mem
            by_cases here : x = k
            · subst here
              obtain rfl := Option.some.inj (there.symm.trans at')
              refine (CodedWorlds.stands_plain (kept G right) judgment).mpr ?_
              change R.layers.Holds G.Holds w (fill id ρ 0 h)
              rw [same]
              exact Layers.valid right.fits from' w ρ' values' stand
            · have mem := List.mem_eraseIdx_iff_getElem?.mpr ⟨x, here, at'⟩
              have sortedO := g.sorted_premise sorted (List.mem_of_mem_eraseIdx mem)
              rw [single p mem] at sortedO ⊢
              exact (CodedWorlds.stands_plain (kept G right) (PremiseCode.sorted_judgment sortedO)).mpr (hold p mem)
          · obtain ⟨p, from₂, is₂⟩ := List.mem_filterMap.mp inside
            obtain ⟨ts, sorts, same₂, _⟩ := inductionHypothesis_some is₂
            refine stands_inductionHypothesis G.arity sorted (r.sorted_premise (fine from'') from₂) judgment plain
              (fun o mem => (others o mem).1) is₂ values' fun v δ later terms sorts hyps ρ'' values'' same₃ hold' =>
                ih p from₂ ?_ v δ later terms sorts hyps ρ'' values'' same₃ hold'
            exact (rankOf_eq (rank := R.layers.rank) (same₂ ▸ judgmentOf_fill _ 0 states)).trans rank
    · cases found
  · cases found

/-- **If what a step leaves is valid, the state is.** -/
theorem asked_right (right : R.Right) {known : Nat → Option InferenceCode}
    (valid : ∀ k r, known k = some r → r.sorted R.arity = true ∧ Valid (R.layers.Holds G.Holds) r)
    (sorted : g.sorted R.arity = true) (step : ProofStep) (found : R.asked known g step = some gs) :
    Leads R.arity (R.layers.Holds G.Holds) gs g := by
  cases step with
  | given k values =>
      obtain ⟨p, there, found⟩ := Option.bind_eq_some_iff.mp found
      exact leftOf_right G sorted (List.mem_of_getElem? there) found
  | clause k values =>
      obtain ⟨r, there, found⟩ := Option.bind_eq_some_iff.mp found
      exact leftOfClause_right G right sorted (valid k r there).1 (valid k r there).2 found
  | cut p =>
      dsimp only [asked] at found
      rw [Bool.cond_eq_ite] at found
      split at found
      · rename_i passes
        obtain rfl := Option.some.inj found
        exact cut_right G right sorted passes
      · cases found
  | cases k =>
      dsimp only [asked] at found
      split at found
      · rename_i h there
        rw [Bool.cond_eq_ite] at found
        split at found
        · rename_i quiet
          exact casesOf_right G right sorted quiet (List.mem_of_getElem? there) found
        · cases found
      · cases found
  | identify k =>
      obtain ⟨p, there, found⟩ := Option.bind_eq_some_iff.mp found
      rw [Bool.cond_eq_ite] at found
      split at found
      · rename_i quiet
        exact identified_right G right sorted quiet (List.mem_of_getElem? there) found
      · cases found
  | extend qs hs values =>
      dsimp only [asked] at found
      rw [Bool.cond_eq_ite] at found
      split at found
      · rename_i quiet
        exact extended_right G right sorted quiet found
      · cases found
  | absurd k =>
      dsimp only [asked] at found
      split at found
      · rename_i h there
        rw [Bool.cond_eq_ite] at found
        split at found
        · rename_i passes
          obtain ⟨quiet, never⟩ := Bool.and_eq_true_iff.mp passes
          obtain rfl := Option.some.inj found
          exact nowhere_right G quiet (List.mem_of_getElem? there) never
        · cases found
      · cases found
  | induction k =>
      dsimp only [asked] at found
      split at found
      · rename_i h there
        rw [Bool.cond_eq_ite] at found
        split at found
        · rename_i quiet
          exact inductionOver_right G right sorted quiet there found
        · cases found
      · cases found
end Steps

/-! ## Proofs -/

mutual
/-- **A proof of a clause**: a step, and a proof for every state that it leaves. -/
inductive Proof where
  | step (step : ProofStep) (parts : Proofs)

inductive Proofs where
  | nil
  | cons (first : Proof) (rest : Proofs)
end

mutual
/-- **Whether a proof proves a clause** from the clauses that are known. -/
def Proof.proves (R : Reasoning) (known : Nat → Option InferenceCode) : Proof → InferenceCode → Bool
  | .step step parts, g => match R.asked known g step with
    | some gs => parts.prove R known gs
    | none => false
termination_by structural p => p

def Proofs.prove (R : Reasoning) (known : Nat → Option InferenceCode) : Proofs → List InferenceCode → Bool
  | .nil, [] => true
  | .cons first rest, g :: gs => first.proves R known g && rest.prove R known gs
  | _, _ => false
termination_by structural ps => ps
end

section Valid
variable {R : Reasoning} {W : CodedWorlds} {known : Nat → Option InferenceCode}

mutual
/-- **A clause with a proof is valid.** -/
theorem Proof.valid (G : Ground W R.arity R.kinds R.logic) (right : R.Right)
    (valid : ∀ k r, known k = some r → r.sorted R.arity = true ∧ Valid (R.layers.Holds G.Holds) r) :
    ∀ (p : Proof) (g : InferenceCode), g.sorted R.arity = true → p.proves R known g = true →
      Valid (R.layers.Holds G.Holds) g
  | .step step parts, g, sorted, proves => by
      unfold Proof.proves at proves
      split at proves
      · rename_i gs found
        have leads := asked_right G right valid sorted step found
        exact leads.valid (Proofs.valid G right valid parts gs leads.sorted proves)
      · cases proves
termination_by structural p => p

theorem Proofs.valid (G : Ground W R.arity R.kinds R.logic) (right : R.Right)
    (valid : ∀ k r, known k = some r → r.sorted R.arity = true ∧ Valid (R.layers.Holds G.Holds) r) :
    ∀ (ps : Proofs) (gs : List InferenceCode), (∀ g ∈ gs, g.sorted R.arity = true) →
      ps.prove R known gs = true → ∀ g ∈ gs, Valid (R.layers.Holds G.Holds) g
  | .nil, [], _, _ => fun _ no => nomatch no
  | .cons first rest, g :: gs, sorted, proves => by
      obtain ⟨here, there⟩ := Bool.and_eq_true_iff.mp proves
      exact List.forall_mem_cons.mpr ⟨Proof.valid G right valid first g (sorted g List.mem_cons_self) here,
        Proofs.valid G right valid rest gs (fun g mem => sorted g (List.mem_cons_of_mem _ mem)) there⟩
  | .nil, _ :: _, _, no | .cons .., [], _, no => nomatch no
termination_by structural ps => ps
end
end Valid

/-- The clauses of a list before a place. -/
def before (cs : List InferenceCode) (limit k : Nat) : Option InferenceCode := bif Nat.blt k limit then cs[k]? else none

/-- **All clauses of a list are valid**, if the first ones are and every further one has a proof from clauses before
it. -/
theorem all_valid {R : Reasoning} {W : CodedWorlds} (G : Ground W R.arity R.kinds R.logic) (right : R.Right)
    {cs : List InferenceCode} (sorted : ∀ c ∈ cs, c.sorted R.arity = true) {first : Nat}
    (known : ∀ (k : Nat) (c : InferenceCode), k < first → cs[k]? = some c → Valid (R.layers.Holds G.Holds) c)
    (proved : ∀ (k : Nat) (c : InferenceCode), first ≤ k → cs[k]? = some c →
      ∃ limit ≤ k, ∃ p : Proof, p.proves R (before cs limit) c = true) :
    ∀ c ∈ cs, Valid (R.layers.Holds G.Holds) c := by
  have all : ∀ (k : Nat) (c : InferenceCode), cs[k]? = some c → Valid (R.layers.Holds G.Holds) c := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
        intro c there
        by_cases is : k < first
        · exact known k c is there
        · obtain ⟨limit, below, p, proves⟩ := proved k c (Nat.le_of_not_lt is) there
          refine Proof.valid G right (fun j r found => ?_) p c (sorted c (List.mem_of_getElem? there)) proves
          rw [before, Bool.cond_eq_ite] at found
          split at found
          · rename_i less
            exact ⟨sorted r (List.mem_of_getElem? found),
              ih j (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true less) below) r found⟩
          · cases found
  intro c mem
  obtain ⟨k, there⟩ := List.mem_iff_getElem?.mp mem
  exact all k c there
end Reasoning

end Mettapedia.GSLT.Compilation.Correctness.CodedDerivations
