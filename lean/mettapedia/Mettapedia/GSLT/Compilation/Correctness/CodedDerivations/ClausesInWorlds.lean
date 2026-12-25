module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.SortedInstances

/-!
# Clauses in worlds

A judgment in numbers may hold in some worlds and not in others. A world has variables, and it has later worlds, in
which terms stand for them. For a list of judgments these are the lists from which all of them are derived.

* `CodedWorlds`: worlds with sorts for their variables, and the terms that lead from a world to a later one.
* `CodedWorlds.Stands`: a premise stands in a world if in every later world its judgment holds for all terms for which
  its hypotheses do.
* `CodedWorlds.Valid`: a clause is valid if its conclusion holds in every world in which its premises stand, whatever
  terms stand for its unknowns.

The unknowns of a clause can be treated as the variables that are fixed, and a clause as what is known and what is to be
shown. The laws here say how what is known changes on the way.

* `Stands.moved`: a premise that stands in a world stands in every later one.
* `schemeAt_opened`: the variables of a premise can be made unknowns.
* `schemeAt_variables`: what a scheme says at new variables.
* `stands_replaced`: an unknown can be replaced by a scheme that has the same value.
* `stands_renumbered`: the unknowns of a second clause can be added.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CodedDerivations

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Term mapHeads)
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns (underBinders
  underBinders_zero)

/-- The place of the sort in the fields of a judgment. A judgment has none, and this stands for it. -/
abbrev stated : SortCode := .variable 0

/-- The fields and the results of the operations of a text without sort parameters, and the fields of its judgments. -/
def arityIn (T : DefinitionCode) (judgments : List (List Arity)) : HeadCode → Option (List Arity × SortCode)
  | .judgment i [] => (judgments[i]?).map fun as => (as, stated)
  | .judgment _ (_ :: _) => none
  | h => arityOf T ⟨0, [], [], .idx 0⟩ h

/-- **Worlds for judgments in numbers.** -/
structure CodedWorlds where
  /-- The fields and the result of every operation, and the fields of every judgment. -/
  arity : HeadCode → Option (List Arity × SortCode)
  World : Type
  /-- The sorts of the variables of a world. -/
  context : World → List SortCode
  /-- The second world is later than the first one, where these terms stand for its variables. -/
  Later : World → World → (Nat → Tree) → Prop
  here : ∀ w, Later w w .idx
  after : ∀ {u v w δ ε}, Later u v δ → Later v w ε → Later u w fun i => (δ i).substituteMany ε
  sorted : ∀ {v w δ}, Later v w δ → ∀ i q, (context v)[i]? = some q → (δ i).sorted arity (context w) q = true

/-! ## Values and terms -/

/-- The values of the unknowns `us` in a later world. -/
def movedValues (us : List Arity) (δ ρ : Nat → Tree) (n : Nat) : Tree :=
  (ρ n).substituteMany (underBinders (argumentsOf us n) δ)

/-- **What a scheme says** for these values of its unknowns and these terms for its variables. -/
def schemeAt (ρ : Nat → Tree) (terms : List Tree) (t : SchemeTree) : Tree :=
  (fill id ρ terms.length t).substituteMany (supplied 0 terms)

/-- Terms of the sorts `qs` in a context. -/
def TermsOf (arity : HeadCode → Option (List Arity × SortCode)) (Γ : List SortCode) (terms : List Tree)
    (qs : List SortCode) : Prop :=
  terms.length = qs.length ∧
    ∀ (i : Nat) (q : SortCode), qs[i]? = some q → ∃ u : Tree, terms[i]? = some u ∧ u.sorted arity Γ q = true

/-- An unknown without arguments for each of `n` variables, from the number `k` on. -/
def opening (k n : Nat) : List SchemeTree := (List.range n).map fun i => .node (.inr (k + i)) .nil

/-- A scheme below `n` variables, with unknowns in their place. -/
def opened (k n : Nat) (t : SchemeTree) : SchemeTree := t.substituteMany (supplied 0 (opening k n))

/-- The values of the unknowns of two clauses, the second ones from the number `k` on. -/
def bothValues (k : Nat) (ρ ρ' : Nat → Tree) (n : Nat) : Tree := if n < k then ρ n else ρ' (n - k)

/-- A scheme of the second clause, with its unknowns from the number `k` on. -/
def renumbered (k : Nat) (t : SchemeTree) : SchemeTree := mapHeads (Sum.map id (k + ·)) t

/-- The values `ρ'` of the unknowns `us` are those of the schemes, for the values `ρ` of their unknowns. -/
def Fits (us : List Arity) (ρ ρ' : Nat → Tree) (schemes : Nat → SchemeTree) : Prop :=
  ∀ n a, us[n]? = some a → fill id ρ a.1.length (schemes n) = ρ' n

theorem supplied_nil : (supplied 0 [] : Nat → Tree) = .idx := by
  funext i
  rw [supplied_above (Nat.zero_le i)]
  rfl

theorem schemeAt_nil (ρ : Nat → Tree) (t : SchemeTree) : schemeAt ρ [] t = fill id ρ 0 t := by
  rw [schemeAt, supplied_nil, Term.substituteMany_ids]
  rfl

theorem movedValues_idx (us : List Arity) (ρ : Nat → Tree) : movedValues us .idx ρ = ρ := by
  funext n
  rw [movedValues, underBinders_idx, Term.substituteMany_ids]

theorem movedValues_movedValues (us : List Arity) (δ ε ρ : Nat → Tree) :
    movedValues us ε (movedValues us δ ρ) = movedValues us (fun i => (δ i).substituteMany ε) ρ := by
  funext n
  rw [movedValues, movedValues, movedValues, Term.substituteMany_comp, substitute_underBinders]

theorem argumentsOf_append {us vs : List Arity} {n : Nat} (below : n < us.length) :
    argumentsOf (us ++ vs) n = argumentsOf us n := by
  rw [argumentsOf, argumentsOf, List.getElem?_append_left below]

theorem argumentsOf_after (us vs : List Arity) (n : Nat) :
    argumentsOf (us ++ vs) (us.length + n) = argumentsOf vs n := by
  rw [argumentsOf, argumentsOf, List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left]

section Schemes
variable {A : HeadCode → Option (List Arity × SortCode)} {us vs : List Arity} {t : SchemeTree} {Δ : List SortCode}
  {q : SortCode}

/-! ### Schemes over more unknowns -/

theorem schemeArity_append (vs : List Arity) (h : HeadCode ⊕ Nat) (x : List Arity × SortCode)
    (found : schemeArity A us h = some x) : schemeArity A (us ++ vs) h = some x := by
  match h with
  | .inl _ => exact found
  | .inr n =>
      obtain ⟨a, there, rfl⟩ := schemeArity_unknown found
      simp only [schemeArity, List.getElem?_append_left (List.getElem?_eq_some_iff.mp there).1, there]

theorem schemeArity_after (us : List Arity) (h : HeadCode ⊕ Nat) (x : List Arity × SortCode)
    (found : schemeArity A vs h = some x) : schemeArity A (us ++ vs) (Sum.map id (us.length + ·) h) = some x := by
  match h with
  | .inl _ => exact found
  | .inr n =>
      obtain ⟨a, there, rfl⟩ := schemeArity_unknown found
      simp only [Sum.map_inr, schemeArity, List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left,
        there]

theorem sorted_append (vs : List Arity) (passes : t.sorted (schemeArity A us) Δ q = true) :
    t.sorted (schemeArity A (us ++ vs)) Δ q = true :=
  Term.sorted_mono (schemeArity_append vs) passes

theorem sorted_renumbered (us : List Arity) (passes : t.sorted (schemeArity A vs) Δ q = true) :
    (renumbered us.length t).sorted (schemeArity A (us ++ vs)) Δ q = true :=
  t.sorted_mapHeads (schemeArity_after us) Δ q passes

theorem fill_renumbered (us : List Arity) (ρ ρ' : Nat → Tree) (depth : Nat) (t : SchemeTree) :
    fill id (bothValues us.length ρ ρ') depth (renumbered us.length t) = fill id ρ' depth t := by
  rw [renumbered, fill_renamed]
  congr 1
  funext n
  rw [Function.comp_apply, bothValues, ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-! ### Variables of a premise as unknowns -/

theorem opening_sorted (us : List Arity) (qs : List SortCode) :
    ∀ (i : Nat) (q : SortCode), qs[i]? = some q → ∃ u : SchemeTree, (opening us.length qs.length)[i]? = some u ∧
      u.sorted (schemeArity A (us ++ qs.map fun q => ([], q))) [] q = true := by
  intro i q found
  have below := (List.getElem?_eq_some_iff.mp found).1
  refine ⟨.node (.inr (us.length + i)) .nil, ?_, Term.sorted_node.mpr ⟨[], ?_, rfl⟩⟩
  · rw [opening, List.getElem?_map, List.getElem?_range below]
    rfl
  · have there : (us ++ qs.map fun q => (([] : List SortCode), q))[us.length + i]? = some ([], q) := by
      rw [List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left, List.getElem?_map, found]
      rfl
    simp only [schemeArity, there, List.map_nil]

theorem length_opening (k n : Nat) : (opening k n).length = n := by
  rw [opening, List.length_map, List.length_range]

theorem sorted_opened (passes : t.sorted (schemeArity A us) Δ q = true) :
    (opened us.length Δ.length t).sorted (schemeArity A (us ++ Δ.map fun q => ([], q))) [] q = true := by
  refine Term.sorted_substitute t (Δ ++ []) [] _ q
    (sorted_supplied (Δ := []) (length_opening ..) (opening_sorted us Δ)) ?_
  rw [List.append_nil]
  exact sorted_append _ passes

/-- **The variables of a premise can be made unknowns**, with the terms as their values. -/
theorem schemeAt_opened {ρ ρ' : Nat → Tree} {terms : List Tree} (count : terms.length = Δ.length)
    (old : ∀ n < us.length, ρ' n = ρ n) (new : ∀ i u, terms[i]? = some u → ρ' (us.length + i) = u)
    (passes : t.sorted (schemeArity A us) Δ q = true) :
    fill id ρ' 0 (opened us.length Δ.length t) = schemeAt ρ terms t := by
  have conform := conforms_of_sorted (sorted_append (Δ.map fun q => (([] : List SortCode), q)) passes)
  have names : ∀ u ∈ opening us.length Δ.length, Term.conforms (bindings (SignatureIndexedABT.boundBy A)
      (argumentsOf (us ++ Δ.map fun q => (([] : List SortCode), q)))) u = true := by
    intro u mem
    obtain ⟨i, there⟩ := List.mem_iff_getElem?.mp mem
    have below : i < Δ.length := length_opening us.length Δ.length ▸ (List.getElem?_eq_some_iff.mp there).1
    obtain ⟨u', here, sorted⟩ := opening_sorted (A := A) us Δ i _ (List.getElem?_eq_getElem below)
    obtain rfl := Option.some.inj (there.symm.trans here)
    exact conforms_of_sorted sorted
  have values : (opening us.length Δ.length).map (fill id ρ' 0) = terms := by
    refine List.ext_getElem? fun i => ?_
    rw [opening, List.map_map, List.getElem?_map]
    by_cases below : i < Δ.length
    · rw [List.getElem?_range below, List.getElem?_eq_getElem (count ▸ below)]
      refine congrArg some ?_
      rw [Function.comp_apply, fill_unknown, lift_nothing]
      exact new i _ (List.getElem?_eq_getElem (count ▸ below))
    · rw [List.getElem?_eq_none (by simpa using below), List.getElem?_eq_none (by omega)]
      rfl
  rw [opened, instance_supplied ρ' names conform, values, schemeAt, length_opening, count,
    instance_congr old passes]

/-- What a scheme says depends only on the values of its unknowns. -/
theorem schemeAt_congr {ρ ρ' : Nat → Tree} {terms : List Tree} (count : terms.length = Δ.length)
    (same : ∀ n < us.length, ρ n = ρ' n) (passes : t.sorted (schemeArity A us) Δ q = true) :
    schemeAt ρ terms t = schemeAt ρ' terms t := by rw [schemeAt, schemeAt, count, instance_congr same passes]

/-- **What a scheme says at new variables is its instance below them.** -/
theorem schemeAt_variables (ρ : Nat → Tree) (passes : t.sorted (schemeArity A us) Δ q = true) :
    schemeAt (movedValues us (fun i => .idx (Δ.length + i)) ρ) ((List.range Δ.length).map .idx) t =
      fill id ρ Δ.length t := by
  have law := instance_moved (operation := (id : HeadCode → HeadCode)) ρ (fun i => .idx (Δ.length + i)) passes
  rw [schemeAt, List.length_map, List.length_range]
  refine (congrArg _ law.symm).trans ((Term.substituteMany_comp ..).trans ?_)
  refine Eq.trans (congrArg (Term.substituteMany · _) (funext fun i => ?_)) (Term.substituteMany_ids _)
  by_cases below : i < Δ.length
  · rw [underBinders_below _ below, Term.substituteMany_idx, supplied, List.getElem?_map, List.getElem?_range below]
    rfl
  · rw [underBinders_above _ (by omega), lift_idx, Term.substituteMany_idx,
      supplied_above (by rw [List.length_map, List.length_range]; omega), List.length_map, List.length_range]
    congr 1
    omega

/-! ### Schemes for the unknowns -/

theorem conforms_schemes {schemes : Nat → SchemeTree}
    (sorted : ∀ n a, us[n]? = some a → (schemes n).sorted (schemeArity A vs) a.1 a.2 = true)
    (others : ∀ n, us[n]? = none → schemes n = .idx 0) (n : Nat) :
    Term.conforms (bindings (SignatureIndexedABT.boundBy A) (argumentsOf vs)) (schemes n) = true := by
  cases found : us[n]? with
  | none =>
      rw [others n found]
      rfl
  | some a => exact conforms_of_sorted (sorted n a found)

/-- **A scheme may be replaced by the one with schemes for its unknowns**, if these have the same values. -/
theorem schemeAt_replaced {schemes : Nat → SchemeTree}
    (conform : ∀ n, Term.conforms (bindings (SignatureIndexedABT.boundBy A) (argumentsOf vs)) (schemes n) = true)
    {ρ ρ' : Nat → Tree} (fits : Fits us ρ ρ' schemes) {terms : List Tree} (count : terms.length = Δ.length)
    (passes : t.sorted (schemeArity A us) Δ q = true) :
    schemeAt ρ terms (fill Sum.inl schemes Δ.length t) = schemeAt ρ' terms t := by
  rw [schemeAt, schemeAt, count, instance_twice ρ conform rfl passes]
  refine congrArg _ (instance_congr (fun n below => ?_) passes)
  have found := List.getElem?_eq_getElem below
  rw [argumentsOf_eq found]
  exact fits n _ found

/-- The schemes for the unknowns have the same values in every later world. -/
theorem fits_moved {schemes : Nat → SchemeTree}
    (sorted : ∀ n a, us[n]? = some a → (schemes n).sorted (schemeArity A vs) a.1 a.2 = true) {ρ ρ' : Nat → Tree}
    (fits : Fits us ρ ρ' schemes) (δ : Nat → Tree) :
    Fits us (movedValues vs δ ρ) (movedValues us δ ρ') schemes := by
  intro n a found
  have law := instance_moved (operation := (id : HeadCode → HeadCode)) ρ δ (sorted n a found)
  rw [fits n a found] at law
  rw [movedValues, argumentsOf_eq found, law]
  rfl
end Schemes

/-! ## Premises and clauses with sorts -/

/-- Whether the hypotheses and the judgment of a premise are judgments over the unknowns `us`. -/
def PremiseCode.sorted (A : HeadCode → Option (List Arity × SortCode)) (us : List Arity) (p : PremiseCode) : Bool :=
  p.hypotheses.all (·.sorted (schemeArity A us) p.binders stated) &&
    p.judgment.sorted (schemeArity A us) p.binders stated

/-- **Whether a clause has no sort parameters, and consists of judgments over its unknowns.** -/
def InferenceCode.sorted (A : HeadCode → Option (List Arity × SortCode)) (c : InferenceCode) : Bool :=
  Nat.beq c.parameters 0 && (c.premises.all (·.sorted A c.unknowns) &&
    c.conclusion.sorted (schemeArity A c.unknowns) [] stated)

section Sorted
variable {A : HeadCode → Option (List Arity × SortCode)} {us : List Arity} {p : PremiseCode} {c : InferenceCode}

theorem PremiseCode.sorted_judgment (sorted : p.sorted A us = true) :
    p.judgment.sorted (schemeArity A us) p.binders stated = true := (Bool.and_eq_true_iff.mp sorted).2

theorem PremiseCode.sorted_hypothesis (sorted : p.sorted A us = true) {h : SchemeTree} (mem : h ∈ p.hypotheses) :
    h.sorted (schemeArity A us) p.binders stated = true :=
  List.all_eq_true.mp (Bool.and_eq_true_iff.mp sorted).1 h mem

theorem PremiseCode.sorted_iff : p.sorted A us = true ↔
    (∀ h ∈ p.hypotheses, h.sorted (schemeArity A us) p.binders stated = true) ∧
      p.judgment.sorted (schemeArity A us) p.binders stated = true := by
  rw [PremiseCode.sorted, Bool.and_eq_true, List.all_eq_true]

theorem InferenceCode.sorted_premise (sorted : c.sorted A = true) {p : PremiseCode} (mem : p ∈ c.premises) :
    p.sorted A c.unknowns = true :=
  List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp sorted).2).1 p mem

theorem InferenceCode.sorted_conclusion (sorted : c.sorted A = true) :
    c.conclusion.sorted (schemeArity A c.unknowns) [] stated = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp sorted).2).2

/-- A premise without variables and hypotheses. -/
def plainPremise (t : SchemeTree) : PremiseCode := ⟨[], [], t⟩

/-- A premise with schemes for the unknowns. -/
def PremiseCode.replaced (schemes : Nat → SchemeTree) (p : PremiseCode) : PremiseCode :=
  ⟨p.binders, p.hypotheses.map (fill Sum.inl schemes p.binders.length),
    fill Sum.inl schemes p.binders.length p.judgment⟩

/-- A premise with its unknowns from the number `k` on. -/
def PremiseCode.renumbered (k : Nat) (p : PremiseCode) : PremiseCode :=
  ⟨p.binders, p.hypotheses.map (CodedDerivations.renumbered k), CodedDerivations.renumbered k p.judgment⟩
end Sorted

namespace CodedWorlds
variable {W : CodedWorlds}

/-- What holds in a world holds in every later one. -/
def Kept (T : W.World → Tree → Prop) : Prop :=
  ∀ {v w δ}, W.Later v w δ → ∀ t, T v t → T w (t.substituteMany δ)

variable (W) in
/-- Values of the unknowns `us` in a world. -/
def Values (us : List Arity) (w : W.World) (ρ : Nat → Tree) : Prop :=
  ∀ n a, us[n]? = some a → (ρ n).sorted W.arity (a.1 ++ W.context w) a.2 = true

/-- **A premise stands in a world**: in every later world its judgment holds for all terms for which its hypotheses
hold. -/
def Stands (T : W.World → Tree → Prop) (us : List Arity) (w : W.World) (ρ : Nat → Tree) (p : PremiseCode) : Prop :=
  ∀ v δ, W.Later w v δ → ∀ terms, TermsOf W.arity (W.context v) terms p.binders →
    (∀ h ∈ p.hypotheses, T v (schemeAt (movedValues us δ ρ) terms h)) →
      T v (schemeAt (movedValues us δ ρ) terms p.judgment)

/-- **A clause is valid**: its conclusion holds in every world in which its premises stand. -/
def Valid (T : W.World → Tree → Prop) (c : InferenceCode) : Prop :=
  ∀ w ρ, W.Values c.unknowns w ρ → (∀ p ∈ c.premises, Stands T c.unknowns w ρ p) → T w (fill id ρ 0 c.conclusion)

variable {T : W.World → Tree → Prop} {us vs : List Arity} {v w : W.World} {δ ρ ρ' : Nat → Tree} {p : PremiseCode}
  {A : HeadCode → Option (List Arity × SortCode)}

theorem Values.moved_terms (values : W.Values us w ρ)
    (terms : ∀ i q, (W.context w)[i]? = some q → (δ i).sorted W.arity (W.context v) q = true) :
    W.Values us v (movedValues us δ ρ) := by
  intro n a found
  rw [movedValues, argumentsOf_eq found]
  exact Term.sorted_substitute _ _ _ _ _ (sorted_underBinders terms a.1) (values n a found)

theorem Values.moved (values : W.Values us w ρ) (later : W.Later w v δ) : W.Values us v (movedValues us δ ρ) :=
  values.moved_terms (W.sorted later)

/-- **A premise that stands in a world stands in every later one.** -/
theorem Stands.moved (stands : Stands T us w ρ p) (later : W.Later w v δ) :
    Stands T us v (movedValues us δ ρ) p := by
  intro u ε next terms sorts hyps
  rw [movedValues_movedValues] at hyps ⊢
  exact stands u _ (W.after later next) terms sorts hyps

/-- A premise that stands can be used in the same world. -/
theorem Stands.use (stands : Stands T us w ρ p) {terms : List Tree}
    (sorts : TermsOf W.arity (W.context w) terms p.binders) (hyps : ∀ h ∈ p.hypotheses, T w (schemeAt ρ terms h)) :
    T w (schemeAt ρ terms p.judgment) := by
  have used := stands w .idx (W.here w) terms sorts
  rw [movedValues_idx] at used
  exact used hyps

/-- **A premise without variables and hypotheses stands where its judgment holds.** -/
theorem stands_plain (kept : Kept T) {t : SchemeTree} (passes : t.sorted (schemeArity A us) [] stated = true) :
    Stands T us w ρ (plainPremise t) ↔ T w (fill id ρ 0 t) := by
  constructor
  · intro stands
    have used := stands.use (terms := []) ⟨rfl, fun _ _ no => by simp [plainPremise] at no⟩ fun _ no => nomatch no
    rwa [schemeAt_nil] at used
  · intro holds v δ later terms sorts _
    obtain rfl := List.length_eq_zero_iff.mp sorts.1
    have there := kept later _ holds
    have law := instance_moved (operation := (id : HeadCode → HeadCode)) ρ δ passes
    rw [List.length_nil, underBinders_zero] at law
    rw [law] at there
    rw [schemeAt_nil]
    exact there

/-- Whether a premise stands depends only on the values of its unknowns, and further unknowns play no part. -/
theorem stands_congr (same : ∀ n < us.length, ρ n = ρ' n) (passes : p.sorted A us = true) :
    Stands T us w ρ p ↔ Stands T (us ++ vs) w ρ' p := by
  have values (δ : Nat → Tree) : ∀ n < us.length, movedValues us δ ρ n = movedValues (us ++ vs) δ ρ' n :=
    fun n below => by rw [movedValues, movedValues, argumentsOf_append below, same n below]
  constructor
  · intro stands v δ later terms sorts hyps
    rw [← schemeAt_congr sorts.1 (values δ) (p.sorted_judgment passes)]
    exact stands v δ later terms sorts fun h mem => by
      rw [schemeAt_congr sorts.1 (values δ) (p.sorted_hypothesis passes mem)]
      exact hyps h mem
  · intro stands v δ later terms sorts hyps
    rw [schemeAt_congr sorts.1 (values δ) (p.sorted_judgment passes)]
    exact stands v δ later terms sorts fun h mem => by
      rw [← schemeAt_congr sorts.1 (values δ) (p.sorted_hypothesis passes mem)]
      exact hyps h mem

/-- **Schemes with the same values may stand for the unknowns of a premise.** -/
theorem stands_replaced {schemes : Nat → SchemeTree}
    (sorted : ∀ n a, us[n]? = some a → (schemes n).sorted (schemeArity A vs) a.1 a.2 = true)
    (conform : ∀ n, Term.conforms (bindings (SignatureIndexedABT.boundBy A) (argumentsOf vs)) (schemes n) = true)
    (fits : Fits us ρ ρ' schemes) (passes : p.sorted A us = true) :
    Stands T vs w ρ (p.replaced schemes) ↔ Stands T us w ρ' p := by
  have same {δ : Nat → Tree} {terms : List Tree} (count : terms.length = p.binders.length) {t : SchemeTree}
      (sorts : t.sorted (schemeArity A us) p.binders stated = true) :
      schemeAt (movedValues vs δ ρ) terms (fill Sum.inl schemes p.binders.length t) =
        schemeAt (movedValues us δ ρ') terms t :=
    schemeAt_replaced conform (fits_moved sorted fits δ) count sorts
  constructor
  · intro stands v δ later terms sorts hyps
    rw [← same sorts.1 (p.sorted_judgment passes)]
    refine stands v δ later terms sorts (List.forall_mem_map.mpr fun h mem => ?_)
    rw [same sorts.1 (p.sorted_hypothesis passes mem)]
    exact hyps h mem
  · intro stands v δ later terms sorts hyps
    rw [PremiseCode.replaced, same sorts.1 (p.sorted_judgment passes)]
    refine stands v δ later terms sorts fun h mem => ?_
    rw [← same sorts.1 (p.sorted_hypothesis passes mem)]
    exact hyps _ (List.mem_map_of_mem mem)

/-- **The unknowns of a second clause can be added to those of the first.** -/
theorem stands_renumbered : Stands T (us ++ vs) w (bothValues us.length ρ ρ') (p.renumbered us.length) ↔
    Stands T vs w ρ' p := by
  have moved (δ : Nat → Tree) : movedValues (us ++ vs) δ (bothValues us.length ρ ρ') =
      bothValues us.length (movedValues (us ++ vs) δ (bothValues us.length ρ ρ')) (movedValues vs δ ρ') := by
    funext n
    by_cases below : n < us.length
    · rw [bothValues, ite_eq_left below]
    · rw [bothValues, ite_eq_right below, movedValues, movedValues, bothValues, ite_eq_right below]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt below)
      rw [Nat.add_sub_cancel_left, argumentsOf_after]
  have same (δ : Nat → Tree) (terms : List Tree) (t : SchemeTree) :
      schemeAt (movedValues (us ++ vs) δ (bothValues us.length ρ ρ')) terms (renumbered us.length t) =
        schemeAt (movedValues vs δ ρ') terms t := by
    rw [moved, schemeAt, schemeAt, fill_renumbered]
  constructor
  · intro stands v δ later terms sorts hyps
    rw [← same]
    refine stands v δ later terms sorts (List.forall_mem_map.mpr fun h mem => ?_)
    rw [same]
    exact hyps h mem
  · intro stands v δ later terms sorts hyps
    rw [PremiseCode.renumbered, same]
    refine stands v δ later terms sorts fun h mem => ?_
    rw [← same]
    exact hyps _ (List.mem_map_of_mem mem)

/-- Values for the unknowns of two clauses. -/
theorem Values.both (values : W.Values us w ρ) (others : W.Values vs w ρ') :
    W.Values (us ++ vs) w (bothValues us.length ρ ρ') := by
  intro n a found
  by_cases below : n < us.length
  · rw [List.getElem?_append_left below] at found
    rw [bothValues, ite_eq_left below]
    exact values n a found
  · rw [List.getElem?_append_right (Nat.le_of_not_lt below)] at found
    rw [bothValues, ite_eq_right below]
    exact others _ a found

/-- The terms for the variables of a premise as values of new unknowns. -/
theorem Values.opened (values : W.Values us w ρ) {terms : List Tree} {qs : List SortCode}
    (sorts : TermsOf W.arity (W.context w) terms qs) :
    W.Values (us ++ qs.map fun q => ([], q)) w (bothValues us.length ρ fun i => terms[i]?.getD (.idx 0)) := by
  refine values.both fun i a found => ?_
  rw [List.getElem?_map, Option.map_eq_some_iff] at found
  obtain ⟨q, there, rfl⟩ := found
  obtain ⟨u, here, passes⟩ := sorts.2 i q there
  rw [here]
  exact passes
end CodedWorlds

end Mettapedia.GSLT.Compilation.Correctness.CodedDerivations
