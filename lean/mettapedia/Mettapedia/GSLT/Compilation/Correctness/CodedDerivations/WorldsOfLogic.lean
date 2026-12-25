module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.MeaningsByInferences
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.SetsOfSequents

/-!
# The worlds of a logic

`Ground` says in numbers what holds in the worlds of a logic. This file proves it for a page `K` whose inferences are
given in numbers, and for the set of all sequents that `K` derives from some lines. Some judgments may have their
meaning in Lean (`Semantics`).

* `LogicWorld`: a world has variables, and it is a list of judgments or a state. Where a list is given, a judgment of
  the logic holds if it is derived from the list. In a state every judgment holds that does not speak about states.
* `exists_judgment_of_sorted`: a tree with the fields of a judgment is the tree of a judgment. So what is said about
  trees in numbers is said about the judgments of the page.
* `Semantics.Grounds`: what is asked of the inferences of the page and of the lines. It is said in numbers.
* `Semantics.ground`: then the page has a ground.
* `declared_fails`, `inverted_fails`: the conditions on lines are needed. If a line states a judgment that only a
  hypothesis may state, or one that only an inference may state, then a field of `Ground` fails.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.CommonABT.Coding

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Fields)

variable {S : Signature} {Q K : Type} (E : Coding S Q K) [DecidableEq Q] {arity : K → Option (List (List Q × Q) × Q)}

mutual
/-- **A tree at a sort of the signature uses the operations of the signature only**, if no other head gives such a
sort. -/
theorem sorted_fieldsOf (only : ∀ k as s, arity k = some (as, E.sort s) → E.fieldsOf k = some (as, E.sort s))
    (t : SignatureIndexedABT.Term K) (Γ : List Q) (s : S.Srt) :
    t.sorted arity Γ (E.sort s) = true → t.sorted E.fieldsOf Γ (E.sort s) = true := by
  match t with
  | .idx i =>
      exact fun passes => SignatureIndexedABT.Term.sorted_idx.mpr (SignatureIndexedABT.Term.sorted_idx.mp passes)
  | .node k fields =>
      intro passes
      obtain ⟨as, found, inner⟩ := SignatureIndexedABT.Term.sorted_node.mp passes
      have found := only k as s found
      obtain ⟨h, _, same⟩ := E.exists_head _ _ found
      obtain ⟨rfl, _⟩ := Prod.mk.inj same
      exact SignatureIndexedABT.Term.sorted_node.mpr ⟨_, found, sorted_fieldsOf_fields only fields Γ _ inner⟩

theorem sorted_fieldsOf_fields
    (only : ∀ k as s, arity k = some (as, E.sort s) → E.fieldsOf k = some (as, E.sort s)) (fields : Fields K)
    (Γ : List Q) (as : List (MetaArity S)) :
    fields.sorted arity Γ (as.map E.field) = true → fields.sorted E.fieldsOf Γ (as.map E.field) = true := by
  match fields, as with
  | .nil, [] => exact fun _ => rfl
  | .nil, _ :: _ => exact fun no => nomatch no
  | .cons .., [] => exact fun no => nomatch no
  | .cons n t rest, a :: as =>
      intro passes
      obtain ⟨bs, q, others, same, count, first, inner⟩ := Fields.sorted_cons.mp passes
      obtain ⟨here, rfl⟩ := List.cons.inj same
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj here
      exact Fields.sorted_cons.mpr ⟨_, _, _, rfl, count, sorted_fieldsOf only t _ _ first,
        sorted_fieldsOf_fields only rest Γ as inner⟩
end
end Mettapedia.OSLF.Binding.CommonABT.Coding

namespace Mettapedia.GSLT.Compilation.Correctness.CodedDerivations

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.CommonABT (index)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns (underBinders
  lift_zero_eq_renameMany)
open HypotheticalJudgments (JudgmentAt)
open SortInstantiation (arities)
open GuardedPremises (Local Facts Query)
open ParametricSource (ParameterTerms)
open SuppliedJudgments
open JudgmentsWithProofs hiding supplied
open CodedWorlds (Kept Stands Valid)

/-! ## Inferences without sort parameters -/

mutual
theorem SortCode.subst_nothing : ∀ q : SortCode, q.subst [] = q
  | .variable _ => rfl
  | .former _ as => by rw [SortCode.subst, SortCode.substAll_nothing as]
  | .arrow a b => by rw [SortCode.subst, SortCode.subst_nothing a, SortCode.subst_nothing b]
  | .binders a => by rw [SortCode.subst, SortCode.subst_nothing a]
  | .collection _ a => by rw [SortCode.subst, SortCode.subst_nothing a]

theorem SortCode.substAll_nothing : ∀ as : List SortCode, SortCode.substAll [] as = as
  | [] => rfl
  | a :: as => by rw [SortCode.substAll, SortCode.subst_nothing a, SortCode.substAll_nothing as]
end

theorem HeadCode.subst_nothing : HeadCode.subst [] = id := by
  funext h
  cases h <;> simp only [HeadCode.subst, SortCode.subst_nothing, SortCode.substAll_nothing, id_eq]

theorem fieldAt_nothing (a : Arity) : fieldAt [] a = a := by
  rw [fieldAt, SortCode.subst_nothing, SortCode.substAll_nothing]

section Schemes
variable {A : HeadCode → Option (List Arity × SortCode)} {us : List Arity} {t : SchemeTree} {qs : List SortCode}
  {q : SortCode}

/-- An instance depends on the values of the listed unknowns only. -/
theorem instanceOf_range (passes : t.sorted (schemeArity A us) qs q = true) (ρ : Nat → Tree) :
    instanceOf [] ((List.range us.length).map ρ) qs.length t = fill id ρ qs.length t := by
  rw [instanceOf, HeadCode.subst_nothing]
  exact instance_congr (fun n below => by rw [List.getElem?_map, List.getElem?_range below]; rfl) passes

/-- Terms for the first variables, and other terms for those behind them. -/
def joined (terms : List Tree) (δ : Nat → Tree) (i : Nat) : Tree := terms[i]?.getD (δ (i - terms.length))

theorem substitute_joined_lift (terms : List Tree) (δ : Nat → Tree) (t : Tree) :
    (t.lift 0 terms.length).substituteMany (joined terms δ) = t.substituteMany δ := by
  rw [lift_zero_eq_renameMany, SignatureIndexedABT.Term.substituteMany_rename]
  refine congrArg (SignatureIndexedABT.Term.substituteMany · t) (funext fun i => ?_)
  rw [joined, List.getElem?_eq_none (by omega), Nat.add_sub_cancel_left]
  rfl

/-- **What a premise says in a later world** is said by its instance below its own variables. -/
theorem schemeAt_joined (passes : t.sorted (schemeArity A us) qs q = true) {terms : List Tree}
    (count : terms.length = qs.length) (ρ δ : Nat → Tree) :
    schemeAt (movedValues us δ ρ) terms t = (fill id ρ qs.length t).substituteMany (joined terms δ) := by
  have law := instance_moved (operation := (id : HeadCode → HeadCode)) ρ δ passes
  rw [schemeAt, count]
  refine (congrArg _ law.symm).trans ((SignatureIndexedABT.Term.substituteMany_comp ..).trans ?_)
  refine congrArg (SignatureIndexedABT.Term.substituteMany · _) (funext fun i => ?_)
  by_cases below : i < qs.length
  · rw [underBinders_below _ below, SignatureIndexedABT.Term.substituteMany_idx, supplied, joined,
      List.getElem?_eq_getElem (by omega)]
    rfl
  · rw [underBinders_above _ (by omega), ← count, substitute_supplied_lift, lift_nothing, joined,
      List.getElem?_eq_none (by omega)]
    rfl
end Schemes

/-! ## Trees of terms and of judgments -/

section Trees
variable {H : Sorts} {cs : Schemes H Constructor} {own : Schemes H Relation} (N : Numbers H cs own (nothing H))
  {V : Type} (X : Places V) {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} (M : Places B.Names)

/-- The fields of a judgment in numbers. -/
def siteFields (o : Occurrence (table own (nothing H)) V) : List Arity :=
  (arities (CollectionSplices.extend cs) (table own (nothing H)) V o).map (codeField N X.number)

open Classical in
/-- **The fields and the results of the operations over the names of `B`, and the fields of the judgments.** -/
noncomputable def treeArity (h : HeadCode) : Option (List Arity × SortCode) :=
  if is : ∃ o : Occurrence (table own (nothing H)) V, codeSite N X.number o = h then
    some (siteFields N X is.choose, stated)
  else (coding N X M).fieldsOf h

/-- No operation has the number of a judgment. -/
theorem codeSite_ne_head (o : Occurrence (table own (nothing H)) V)
    (p : CommonABT.Head (ParameterTerms (CollectionSplices.extend cs) B)) :
    codeSite N X.number o ≠ codeHead N X.number M.number p := by
  obtain ⟨i | e, τ⟩ := o
  · obtain ⟨_, ⟨o, rfl⟩ | n⟩ := p
    · match o with
      | .declared ⟨.inl _, _⟩ | .declared ⟨.inr _, _⟩ | .lambda _ _ | .multiLambda _ _ _ | .substitute _ _
      | .collection _ _ _ => exact fun same => by cases same
    · exact fun same => by cases same
  · exact nomatch e

theorem treeArity_site (o : Occurrence (table own (nothing H)) V) :
    treeArity N X M (codeSite N X.number o) = some (siteFields N X o, stated) := by
  have is : ∃ o', codeSite N X.number o' = codeSite N X.number o := ⟨o, rfl⟩
  unfold treeArity
  rw [dite_eq_left is]
  exact congrArg (fun o => some (siteFields N X o, stated)) (codeSite_injective N X is.choose_spec)

theorem treeArity_operation {h : HeadCode} {x : List Arity × SortCode} (found : (coding N X M).fieldsOf h = some x) :
    treeArity N X M h = some x := by
  obtain ⟨p, rfl, _⟩ := (coding N X M).exists_head _ _ found
  unfold treeArity
  rw [dite_eq_right]
  · exact found
  · rintro ⟨o, same⟩
    exact codeSite_ne_head N X M o p same

/-- The tree of a term has the sort of the term. -/
theorem sorted_term {Γ : List (Ty H V)} {s : Ty H V}
    (u : Term (ParameterTerms (CollectionSplices.extend cs) B) Γ s) :
    ((coding N X M).tree u).sorted (treeArity N X M) (Γ.map (codeTy N.formers X.number))
      (codeTy N.formers X.number s) = true :=
  SignatureIndexedABT.Term.sorted_mono (fun _ _ => treeArity_operation N X M)
    ((coding N X M).sorted_tree (coding N X M).fieldsOf_head u)

/-- The tree of a judgment has no other variables than those of its context. -/
theorem supported_judgment {Γ : List (Ty H V)}
    (j : JudgmentAt (arities (CollectionSplices.extend cs) (table own (nothing H)) V) B Γ) :
    SignatureIndexedABT.Term.supportedAt Γ.length (codeJudgment N X M j) = true := by
  have inside := SignatureIndexedABT.Fields.supported_of_sorted _ _ _
    ((coding N X M).sorted_trees (coding N X M).fieldsOf_head j.arguments)
  rwa [List.length_map] at inside

section Empty
variable [IsEmpty V]

/-- The place of the sort in a judgment is no sort of the page. -/
theorem codeTy_ne_stated (s : Ty H V) : codeTy N.formers X.number s ≠ stated := by
  obtain ⟨e, _⟩ := s
  cases e with
  | param v => exact isEmptyElim v
  | con | arrow | multiBinder | collection => exact fun same => by cases same

theorem treeArity_sort (h : HeadCode) (as : List Arity) (s : Ty H V)
    (found : treeArity N X M h = some (as, codeTy N.formers X.number s)) :
    (coding N X M).fieldsOf h = some (as, codeTy N.formers X.number s) := by
  unfold treeArity at found
  split at found
  · exact (codeTy_ne_stated N X s (Prod.mk.inj (Option.some.inj found)).2.symm).elim
  · exact found

/-- **A tree with a sort of the page is the tree of a term.** -/
theorem exists_term_of_sorted {t : Tree} {Γ : List (Ty H V)} {s : Ty H V}
    (passes : t.sorted (treeArity N X M) (Γ.map (codeTy N.formers X.number)) (codeTy N.formers X.number s) = true) :
    ∃ u : Term (ParameterTerms (CollectionSplices.extend cs) B) Γ s, (coding N X M).tree u = t :=
  (coding N X M).exists_term (coding N X M).exists_head t Γ s
    ((coding N X M).sorted_fieldsOf (treeArity_sort N X M) t _ s passes)

/-- **A tree with the fields of a judgment is the tree of a judgment.** -/
theorem exists_judgment_of_sorted {t : Tree} {Γ : List (Ty H V)}
    (passes : t.sorted (treeArity N X M) (Γ.map (codeTy N.formers X.number)) stated = true) :
    ∃ j : JudgmentAt (arities (CollectionSplices.extend cs) (table own (nothing H)) V) B Γ,
      codeJudgment N X M j = t := by
  match t with
  | .idx i =>
      have found := SignatureIndexedABT.Term.sorted_idx.mp passes
      rw [List.getElem?_map] at found
      obtain ⟨s, _, same⟩ := Option.map_eq_some_iff.mp found
      exact (codeTy_ne_stated N X s same).elim
  | .node h fields =>
      obtain ⟨as, found, inner⟩ := SignatureIndexedABT.Term.sorted_node.mp passes
      unfold treeArity at found
      split at found
      · rename_i is
        obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj found)
        obtain ⟨xs, same⟩ := (coding N X M).exists_args (coding N X M).exists_head fields Γ _
          ((coding N X M).sorted_fieldsOf_fields (treeArity_sort N X M) fields _ _ inner)
        exact ⟨⟨is.choose, xs⟩, congrArg₂ SignatureIndexedABT.Term.node is.choose_spec same⟩
      · obtain ⟨p, _, same⟩ := (coding N X M).exists_head _ _ found
        exact (codeTy_ne_stated N X p.1 (Prod.mk.inj same).2).elim

/-- **Terms of the right sorts for the variables of `Γ` are a substitution.** -/
theorem exists_substitution {Γ Δ : List (Ty H V)} {ε : Nat → Tree}
    (sorts : ∀ i q, (Γ.map (codeTy N.formers X.number))[i]? = some q →
      (ε i).sorted (treeArity N X M) (Δ.map (codeTy N.formers X.number)) q = true) :
    ∃ μ : Local B Γ Δ, ∀ j : JudgmentAt (arities (CollectionSplices.extend cs) (table own (nothing H)) V) B Γ,
      codeJudgment N X M (moved μ j) = (codeJudgment N X M j).substituteMany ε := by
  have each (s) (v : Var Γ s) := exists_term_of_sorted N X M (sorts _ _ ((coding N X M).variable_found v))
  choose μ known using each
  refine ⟨μ, fun j => ?_⟩
  refine (code_moved μ (values := (List.range Γ.length).map ε) (by rw [List.length_map, List.length_range])
    (fun s v => ?_) j).trans (SignatureIndexedABT.Term.substituteMany_congr_scoped (fun i below => ?_) _
      (supported_judgment N X M j))
  · have inside := (List.getElem?_eq_some_iff.mp ((coding N X M).variable_found v)).1
    rw [List.length_map] at inside
    rw [List.getElem?_map, List.getElem?_range inside]
    exact congrArg some (known s v).symm
  · rw [supplied, List.getElem?_map, List.getElem?_range below]
    rfl

/-- **So are terms for the variables `bs` of a premise, together with terms for those of its world.** -/
theorem exists_joined {Γ Δ bs : List (Ty H V)} {terms : List Tree} {δ : Nat → Tree}
    (sorts : TermsOf (treeArity N X M) (Δ.map (codeTy N.formers X.number)) terms (bs.map (codeTy N.formers X.number)))
    (others : ∀ i q, (Γ.map (codeTy N.formers X.number))[i]? = some q →
      (δ i).sorted (treeArity N X M) (Δ.map (codeTy N.formers X.number)) q = true) :
    ∃ μ : Local B (bs ++ Γ) Δ,
      ∀ j : JudgmentAt (arities (CollectionSplices.extend cs) (table own (nothing H)) V) B (bs ++ Γ),
        codeJudgment N X M (moved μ j) = (codeJudgment N X M j).substituteMany (joined terms δ) := by
  refine exists_substitution N X M fun i q found => ?_
  rw [List.map_append] at found
  by_cases below : i < terms.length
  · rw [List.getElem?_append_left (sorts.1 ▸ below)] at found
    obtain ⟨u, here, passes⟩ := sorts.2 i q found
    rw [joined, here]
    exact passes
  · rw [List.getElem?_append_right (sorts.1 ▸ Nat.le_of_not_lt below), ← sorts.1] at found
    rw [joined, List.getElem?_eq_none (Nat.le_of_not_lt below)]
    exact others _ q found
end Empty
end Trees

/-! ## What a page derives from lines -/

section Cases
variable {H : Sorts} {V : Type} {cs : Schemes H Constructor} {decl tests : Schemes H Relation}
  {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} (L : Page cs decl tests)
  {A : ClosedJudgment (table decl tests) B → Prop}

/-- **What a page derives from lines** is a hypothesis, or a line, or the conclusion of an inference whose premises it
derives. -/
theorem _root_.Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.Page.derivesBy_cases
    {q : Query (table decl tests) B} (derived : L.DerivesBy (Lines A) q) :
    q.conclusion ∈ q.hypotheses ∨ (∃ j, A j ∧ everywhere q.context j = q.conclusion) ∨
      ∃ (s : L.Site) (σ : L.Parameters s → Ty H V) (θ : L.Values B q.context s σ),
        answer (rs := table decl tests) σ θ (L.conclusion s) = q.conclusion ∧
          ∀ a ∈ L.asks s, L.DerivesBy (Lines A) (premise σ a.hypotheses (plain a.judgment) θ q.hypotheses) := by
  refine (derived (fun q => L.DerivesBy (Lines A) q ∧ (q.conclusion ∈ q.hypotheses ∨
    (∃ j, A j ∧ everywhere q.context j = q.conclusion) ∨
      ∃ (s : L.Site) (σ : L.Parameters s → Ty H V) (θ : L.Values B q.context s σ),
        answer (rs := table decl tests) σ θ (L.conclusion s) = q.conclusion ∧
          ∀ a ∈ L.asks s, L.DerivesBy (Lines A) (premise σ a.hypotheses (plain a.judgment) θ q.hypotheses)))
    ⟨fun mem => ⟨L.derivesBy_closed.hypothesis mem, .inl mem⟩, fun s _ σ θ hs asks checks =>
      ⟨L.derivesBy_closed.rule s σ θ hs (fun a mem => (asks a mem).1) fun c mem => (checks c mem).1,
        .inr (.inr ⟨s, σ, θ, rfl, fun a mem => (asks a mem).1⟩)⟩⟩ ?_).2
  rintro _ _ @⟨Γ, hs, j, line⟩ -
  exact ⟨L.derivesBy_holds _ _ (.line hs line) fun _ none => (List.not_mem_nil none).elim, .inr (.inl ⟨j, line, rfl⟩)⟩
end Cases

/-! ## The kinds of judgments -/

/-- **The kinds of judgments of a logic**, by their numbers. -/
structure LogicKinds where
  /-- The judgments of the logic. -/
  logic : Nat → Bool
  /-- Those that a list may have. -/
  given : Nat → Bool
  /-- Those that only the inferences state. -/
  settled : Nat → Bool
  /-- Those that declare a variable: it is their first term. -/
  declares : Nat → Bool

/-- Whether the first term of a judgment is a variable. -/
def beginsWithVariable : SchemeTree → Bool
  | .node _ (.cons _ (.idx _) _) => true
  | _ => false

namespace LogicKinds
variable (k : LogicKinds) (m : Semantics) (formers : List Nat)

/-- **The kinds for a ground.** The judgments that are not old have their meaning in the semantics. A list is over the
sorts of the page, where `formers` are the numbers of arguments of the sort formers. -/
def kinds : Kinds where
  own i := !m.old i || (k.logic i || k.given i)
  quiet := m.old
  settled i := m.old i && (k.settled i && !k.given i)
  declares i := m.old i && k.declares i
  sort q := q.formed formers 0
  assumable bs h := m.assumes bs h && (judgmentOf h).any fun i =>
    k.given i && (!k.declares i || beginsWithVariable h)

/-- **What may stand in a list.** -/
def Assumed (t : Tree) : Prop :=
  ∃ i, statedBy t = some i ∧ m.old i = true ∧ k.given i = true ∧
    (k.declares i = true → ∃ h n x rest, t = .node h (.cons n (.idx x) rest))

variable {k m formers}

theorem Assumed.lift {t : Tree} (n : Nat) : k.Assumed m t → k.Assumed m (t.lift 0 n) := by
  rintro ⟨i, states, old, given, first⟩
  refine ⟨i, by rwa [statedBy_lift], old, given, fun declares => ?_⟩
  obtain ⟨h, n', x, rest, rfl⟩ := first declares
  have moved : ∃ y, SignatureIndexedABT.Term.lift (0 + n') n (.idx x : Tree) = .idx y := by
    unfold SignatureIndexedABT.Term.lift
    split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  obtain ⟨y, same⟩ := moved
  exact ⟨h, n', y, _, by rw [SignatureIndexedABT.Term.lift, SignatureIndexedABT.Term.Fields.lift, same]⟩

/-- What a scheme may assume can stand in a list, for all values. -/
theorem assumed_of_assumable {bs : List SortCode} {h : SchemeTree}
    (passes : (k.kinds m formers).assumable bs h = true) (ρ : Nat → Tree) (depth : Nat) :
    k.Assumed m (fill id ρ depth h) := by
  obtain ⟨assumes, passes⟩ := Bool.and_eq_true_iff.mp passes
  obtain ⟨i, states, passes⟩ := exists_judgment passes
  obtain ⟨given, first⟩ := Bool.and_eq_true_iff.mp passes
  have old : m.old i = true := by
    rcases Bool.or_eq_true_iff.mp assumes with usual | other
    · rw [Semantics.isUsual, states] at usual
      exact m.usual_old usual
    · have old := (Bool.and_eq_true_iff.mp other).1
      rwa [Semantics.isOld, states] at old
  refine ⟨i, statedBy_fill ρ depth states, old, given, fun declared => ?_⟩
  have begins := (Bool.or_eq_true_iff.mp first).resolve_left (by rw [declared]; exact Bool.false_ne_true)
  match h, states, begins with
  | .node (.inl (.judgment j sorts)) (.cons n (.idx x) rest), _, _ => exact ⟨_, _, _, _, rfl⟩
end LogicKinds

/-! ## The worlds -/

section Worlds
variable {H : Sorts} {cs : Schemes H Constructor} {own : Schemes H Relation} (N : Numbers H cs own (nothing H))
  {V : Type} (X : Places V) {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} (M : Places B.Names)
  (m : Semantics) (kinds : LogicKinds) (D : Query (table own (nothing H)) B → Prop)

/-- **A list of judgments that can be given.** Each of them holds where the list is given. -/
structure Given {Γ : List (Ty H V)} (hs : Facts (table own (nothing H)) B Γ) : Prop where
  assumed : ∀ h ∈ hs, kinds.Assumed m (codeJudgment N X M h)
  holds : ∀ h ∈ hs,
    m.Holds (Γ.map (codeTy N.formers X.number)) (derivedFrom N X M D hs) (codeJudgment N X M h)

/-- **A world of a logic**: the sorts of its variables, and a list of judgments or a state. -/
structure LogicWorld where
  scope : List (Ty H V)
  given : {hs : Facts (table own (nothing H)) B scope // Given N X M m kinds D hs} ⊕ m.State

variable {N X M m kinds D}

/-- **What holds in a world**: in a list what is derived from it, and in a state what is true of it. -/
def LogicWorld.Holds : LogicWorld N X M m kinds D → Tree → Prop
  | ⟨Γ, .inl hs⟩, t => m.Holds (Γ.map (codeTy N.formers X.number)) (derivedFrom N X M D hs.1) t
  | ⟨_, .inr r⟩, t => m.Says r t

variable (N X M m kinds D) in
/-- **The worlds of a logic.** A world is later than another one if there are terms for the variables of the other, and
what holds there stays true for these terms. -/
noncomputable abbrev logicWorlds : CodedWorlds where
  arity := treeArity N X M
  World := LogicWorld N X M m kinds D
  context w := w.scope.map (codeTy N.formers X.number)
  Later v w δ := (∀ i q, (v.scope.map (codeTy N.formers X.number))[i]? = some q →
    (δ i).sorted (treeArity N X M) (w.scope.map (codeTy N.formers X.number)) q = true) ∧
      ∀ t, v.Holds t → w.Holds (t.substituteMany δ)
  here w := ⟨fun _ _ found => SignatureIndexedABT.Term.sorted_idx.mpr found, fun t holds => by
    rwa [SignatureIndexedABT.Term.substituteMany_ids]⟩
  after first next := ⟨fun i q found =>
      SignatureIndexedABT.Term.sorted_substitute _ _ _ _ _ next.1 (first.1 i q found), fun t holds => by
    rw [← SignatureIndexedABT.Term.substituteMany_comp]
    exact next.2 _ (first.2 t holds)⟩
  sorted later := later.1

/-- A state is later than every list over the same variables. -/
theorem later_state {Γ : List (Ty H V)}
    (hs : {hs : Facts (table own (nothing H)) B Γ // Given N X M m kinds D hs}) (r : m.State) :
    (logicWorlds N X M m kinds D).Later ⟨Γ, .inl hs⟩ ⟨Γ, .inr r⟩ .idx :=
  ⟨fun _ _ found => SignatureIndexedABT.Term.sorted_idx.mpr found, fun t holds => by
    rw [SignatureIndexedABT.Term.substituteMany_ids]
    exact Semantics.Holds.truth holds r⟩

section Lists
variable (cut : Cut D)
  (assumed : ∀ {Γ : List (Ty H V)} {hs : Facts (table own (nothing H)) B Γ} {j}, j ∈ hs → D ⟨Γ, hs, j⟩)
  {Γ : List (Ty H V)} {hs : Facts (table own (nothing H)) B Γ}
include cut assumed

/-- What holds where a list is given holds below more variables and under more judgments. -/
theorem holds_weaken {t : Tree}
    (holds : m.Holds (Γ.map (codeTy N.formers X.number)) (derivedFrom N X M D hs) t) (bs : List (Ty H V))
    (js : Facts (table own (nothing H)) B (bs ++ Γ)) :
    m.Holds ((bs ++ Γ).map (codeTy N.formers X.number)) (derivedFrom N X M D (js ++ hs.map (·.weaken bs)))
      (t.lift 0 bs.length) := by
  have count : (bs.map (codeTy N.formers X.number)).length = bs.length := List.length_map _
  have more (u : Tree) (derived : derivedFrom N X M D hs u) :
      derivedFrom N X M D (js ++ hs.map (·.weaken bs)) (u.lift 0 (bs.map (codeTy N.formers X.number)).length) := by
    obtain ⟨i, rfl, derived⟩ := derived
    exact ⟨i.weaken bs, by rw [count]; exact code_weaken bs i, derived_weaken cut assumed derived bs js⟩
  rw [List.map_append, ← count]
  exact ⟨fun known => more _ (holds.derived (by rwa [statedBy_lift] at known)), m.formed_lift holds.formed _ more,
    m.says_lift holds.truth _⟩

/-- **Judgments that may be assumed can be added to a list**, below more variables. -/
theorem Given.grown (given : Given N X M m kinds D hs) (bs : List (Ty H V))
    {js : Facts (table own (nothing H)) B (bs ++ Γ)} (new : ∀ j ∈ js, kinds.Assumed m (codeJudgment N X M j) ∧
      ∀ d : Tree → Prop, d (codeJudgment N X M j) →
        m.Formed ((bs ++ Γ).map (codeTy N.formers X.number)) d (codeJudgment N X M j)) :
    Given N X M m kinds D (js ++ hs.map (·.weaken bs)) where
  assumed h mem := by
    rcases List.mem_append.mp mem with mem | mem
    · exact (new h mem).1
    · obtain ⟨j, there, rfl⟩ := List.mem_map.mp mem
      rw [code_weaken]
      exact (given.assumed j there).lift _
  holds h mem := by
    rcases List.mem_append.mp mem with fresh | before
    · obtain ⟨i, states, old, _⟩ := (new h fresh).1
      have derived := (derivedFrom_code N X M).mpr (assumed mem)
      exact ⟨fun _ => derived, (new h fresh).2 _ derived, m.says_old states old⟩
    · obtain ⟨j, there, rfl⟩ := List.mem_map.mp before
      rw [code_weaken]
      exact holds_weaken cut assumed (given.holds j there) bs js

/-- **The list that has grown is a later world.** -/
theorem later_grown (given : Given N X M m kinds D hs) (bs : List (Ty H V))
    {js : Facts (table own (nothing H)) B (bs ++ Γ)}
    (given' : Given N X M m kinds D (js ++ hs.map (·.weaken bs))) :
    (logicWorlds N X M m kinds D).Later ⟨Γ, .inl ⟨hs, given⟩⟩ ⟨bs ++ Γ, .inl ⟨_, given'⟩⟩
      fun i => .idx (bs.length + i) := by
  refine ⟨fun i q found => SignatureIndexedABT.Term.sorted_idx.mpr ?_, fun t holds => ?_⟩
  · rw [List.map_append, List.getElem?_append_right (by rw [List.length_map]; omega), List.length_map,
      Nat.add_sub_cancel_left]
    exact found
  · have same : t.substituteMany (fun i => .idx (bs.length + i)) = t.lift 0 bs.length := by
      rw [lift_zero_eq_renameMany, ← SignatureIndexedABT.Term.substituteMany_renaming]
    rw [same]
    exact holds_weaken cut assumed holds bs js
end Lists
end Worlds

/-! ## Inferences in the worlds -/

section Inferences
variable {H : Sorts} {cs : Schemes H Constructor} {own : Schemes H Relation} {N : Numbers H cs own (nothing H)}
  {V : Type} {X : Places V} {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} {M : Places B.Names}
  {m : Semantics} {kinds : LogicKinds} {D : Query (table own (nothing H)) B → Prop} {K : Page cs own (nothing H)}
  {s : K.Site} {c : InferenceCode} {A : HeadCode → Option (List Arity × SortCode)} {Γ : List (Ty H V)}
  {hs : Facts (table own (nothing H)) B Γ} {ρ : Nat → Tree}

theorem InferenceCode.sorted_parameters (sorted : c.sorted A = true) : c.parameters = 0 :=
  Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp sorted).1

theorem CodeOf.no_parameters (code : CodeOf N K s c) (none : c.parameters = 0) (v : K.Parameters s) : False := by
  have found := code.parameters.found v
  have count : code.parameters.all.length = 0 := (congrArg InferenceCode.parameters code.same).trans none
  rw [List.length_eq_zero_iff.mp count] at found
  simp at found

theorem CodeOf.unknowns_eq (code : CodeOf N K s c) :
    c.unknowns = code.names.all.map fun n => codeField N code.parameters.number ((K.frame s).arity n) :=
  (congrArg InferenceCode.unknowns code.same).symm

/-- **Values in numbers are an instance of the inference.** -/
theorem CodeOf.exists_instance [IsEmpty V] (code : CodeOf N K s c) (none : c.parameters = 0)
    (values : ∀ n a, c.unknowns[n]? = some a →
      (ρ n).sorted (treeArity N X M) (a.1 ++ Γ.map (codeTy N.formers X.number)) a.2 = true) :
    ∃ (σ : K.Parameters s → Ty H V) (θ : K.Values B Γ s σ), SortsAre N.formers code.parameters.number X.number [] σ ∧
      ValuesAre N X M code.names.number ((List.range c.unknowns.length).map ρ) (rs := table own (nothing H)) θ := by
  let σ : K.Parameters s → Ty H V := fun v => (code.no_parameters none v).elim
  have known : SortsAre N.formers code.parameters.number X.number [] σ := fun v => (code.no_parameters none v).elim
  have each (n : (K.frame s).Names) : ∃ u : Term (ParameterTerms (CollectionSplices.extend cs) B)
      (((K.frame s).arity n).1.map (Ty.subst σ) ++ Γ) (((K.frame s).arity n).2.subst σ),
        ((List.range c.unknowns.length).map ρ)[code.names.number n]? = some ((coding N X M).tree u) := by
    have found : c.unknowns[code.names.number n]? =
        some (codeField N code.parameters.number ((K.frame s).arity n)) := by
      rw [code.unknowns_eq, List.getElem?_map, code.names.found]
      rfl
    have passes := values _ _ found
    rw [← fieldAt_nothing (codeField N _ _), fieldAt_codeField known] at passes
    obtain ⟨u, same⟩ := exists_term_of_sorted N X M (Γ := ((K.frame s).arity n).1.map (Ty.subst σ) ++ Γ)
      (s := ((K.frame s).arity n).2.subst σ) (by rw [List.map_append]; exact passes)
    refine ⟨u, ?_⟩
    rw [List.getElem?_map, List.getElem?_range (List.getElem?_eq_some_iff.mp found).1, same]
    rfl
  choose θ valuesAre using each
  exact ⟨σ, θ, known, valuesAre⟩

/-- A hypothesis that asks nothing has what it asks, wherever it is derived. -/
theorem formed_of_assumes {us : List Arity} {qs : List SortCode} {h : SchemeTree}
    (passes : h.sorted (schemeArity A us) qs stated = true) (assumes : m.assumes qs h = true) (Δ : List SortCode)
    {d : Tree → Prop} (holds : d (fill id ρ qs.length h)) : m.Formed (qs ++ Δ) d (fill id ρ qs.length h) := by
  rw [← instanceOf_range passes ρ] at holds ⊢
  rcases Bool.or_eq_true_iff.mp assumes with usual | other
  · obtain ⟨i, states, usual⟩ := exists_judgment usual
    exact m.formed_usual (statedBy_instanceOf _ _ _ states) usual _ _
  · have made := m.formed_assumable (Bool.and_eq_true_iff.mp other).2 [] ((List.range us.length).map ρ) Δ d holds
    rwa [SortCode.substAll_nothing] at made

/-- **A premise without variables holds where it stands.** -/
theorem holds_plain {us : List Arity} {w : LogicWorld N X M m kinds D} {p : PremiseCode} (sorted : p.sorted A us = true)
    (stands : Stands (W := logicWorlds N X M m kinds D) LogicWorld.Holds us w ρ p) (direct : p.binders = [])
    (given : ∀ h ∈ p.hypotheses, w.Holds (instanceOf [] ((List.range us.length).map ρ) 0 h)) :
    w.Holds (instanceOf [] ((List.range us.length).map ρ) 0 p.judgment) := by
  obtain ⟨bs, hyps, j⟩ := p
  obtain rfl : bs = [] := direct
  have used := stands.use (terms := []) ⟨rfl, fun _ _ no => by simp at no⟩ fun h mem => by
    rw [schemeAt_nil]
    exact instanceOf_range (qs := []) (PremiseCode.sorted_hypothesis sorted mem) ρ ▸ given h mem
  rw [schemeAt_nil] at used
  exact (instanceOf_range (qs := []) (PremiseCode.sorted_judgment sorted) ρ).symm ▸ used

/-- **An inference that keeps the semantics is valid**, if its conclusion is derived where that is needed. -/
theorem valid_of_keeps (sorted : c.sorted A = true) (keeps : m.Keeps c) (concludes : (judgmentOf c.conclusion).isSome)
    (derived : m.isOld c.conclusion = true → ∀ {Γ : List (Ty H V)} {hs : Facts (table own (nothing H)) B Γ}
      (given : Given N X M m kinds D hs) {ρ : Nat → Tree},
      (logicWorlds N X M m kinds D).Values c.unknowns ⟨Γ, .inl ⟨hs, given⟩⟩ ρ →
        (∀ p ∈ c.premises, Stands (W := logicWorlds N X M m kinds D) LogicWorld.Holds c.unknowns
          ⟨Γ, .inl ⟨hs, given⟩⟩ ρ p) → derivedFrom N X M D hs (fill id ρ 0 c.conclusion)) :
    Valid (W := logicWorlds N X M m kinds D) LogicWorld.Holds c := by
  intro w ρ values stands
  have same := instanceOf_range (qs := []) (c.sorted_conclusion sorted) ρ
  have truth {Γ : List (Ty H V)} (r : m.State) (all : ∀ p ∈ c.premises,
      Stands (W := logicWorlds N X M m kinds D) LogicWorld.Holds c.unknowns ⟨Γ, .inr r⟩ ρ p) :
      m.Says r (fill id ρ 0 c.conclusion) :=
    same ▸ keeps.truth [] _ r fun p mem direct given =>
      holds_plain (w := ⟨Γ, .inr r⟩) (c.sorted_premise sorted mem) (all p mem) direct given
  match w with
  | ⟨Γ, .inr r⟩ => exact truth r stands
  | ⟨Γ, .inl ⟨hs, given⟩⟩ =>
      refine ⟨fun old => derived ?_ given values stands, ?_, fun r => truth (Γ := Γ) r fun p mem => ?_⟩
      · obtain ⟨i, states⟩ := Option.isSome_iff_exists.mp concludes
        rw [statedBy_fill ρ 0 states] at old
        rw [Semantics.isOld, states]
        exact old
      · refine same ▸ keeps.formed [] _ _ _ fun p mem direct none => ?_
        exact (holds_plain (w := ⟨Γ, .inl ⟨hs, given⟩⟩) (c.sorted_premise sorted mem) (stands p mem) direct
          fun h inside => by rw [none] at inside; cases inside).formed
      · have moved := (stands p mem).moved (later_state ⟨hs, given⟩ r)
        rwa [movedValues_idx] at moved

theorem CodeOf.binders_eq (code : CodeOf N K s c) {σ : K.Parameters s → Ty H V}
    (known : SortsAre N.formers code.parameters.number X.number [] σ)
    (a : Claim (CollectionSplices.extend cs) (table own (nothing H)) own (K.frame s)) :
    (codePremise N code.parameters code.names a).binders =
      (a.binders.map (Ty.subst σ)).map (codeTy N.formers X.number) := by
  rw [← code_binders known, SortCode.substAll_nothing]
  rfl

/-- **An inference of the page can be used where its premises stand.** A premise is used below its variables and under
its hypotheses, and this is a later world. -/
theorem derived_of_stands [IsEmpty V] (code : CodeOf N K s c) (sorted : c.sorted A = true) (closed : K.Closed B D)
    (cut : Cut D) (asks : ∀ p ∈ c.premises, m.isOld p.judgment = true ∧ ∀ h ∈ p.hypotheses,
      m.assumes p.binders h = true ∧ ∀ ρ, kinds.Assumed m (fill id ρ p.binders.length h))
    (given : Given N X M m kinds D hs)
    (values : (logicWorlds N X M m kinds D).Values c.unknowns ⟨Γ, .inl ⟨hs, given⟩⟩ ρ)
    (stands : ∀ p ∈ c.premises, Stands (W := logicWorlds N X M m kinds D) LogicWorld.Holds c.unknowns
      ⟨Γ, .inl ⟨hs, given⟩⟩ ρ p) : derivedFrom N X M D hs (fill id ρ 0 c.conclusion) := by
  obtain ⟨σ, θ, known, valuesAre⟩ := code.exists_instance (InferenceCode.sorted_parameters sorted) values
  refine ⟨_, (code.answered known valuesAre).trans (instanceOf_range (qs := []) (c.sorted_conclusion sorted) ρ),
    closed.rule s σ θ hs (fun a mem => ?_) fun _ mem => (checks_nothing mem).elim⟩
  have there := code.premise mem
  have passes := c.sorted_premise sorted there
  obtain ⟨old, hyps⟩ := asks _ there
  have binders := code.binders_eq known a
  have count : (codePremise N code.parameters code.names a).binders.length =
      (a.binders.map (Ty.subst σ)).length := by rw [binders, List.length_map]
  have same {j} (sorts : (codeScheme N code.parameters.number code.names.number j).sorted (schemeArity A c.unknowns)
      (codePremise N code.parameters code.names a).binders stated = true) :
      codeJudgment N X M (read (rs := table own (nothing H)) σ θ a.binders j) =
        fill id ρ (codePremise N code.parameters code.names a).binders.length
          (codeScheme N code.parameters.number code.names.number j) := by
    rw [← instanceOf_range sorts ρ, code_read known valuesAre, codePremise, List.length_map]
  have given' := Given.grown cut closed.hypothesis given (a.binders.map (Ty.subst σ))
    (js := a.hypotheses.map (read (rs := table own (nothing H)) σ θ a.binders))
    (List.forall_mem_map.mpr fun h inside => by
      have here := List.mem_map_of_mem (f := codeScheme N code.parameters.number code.names.number) inside
      obtain ⟨assumes, assumed⟩ := hyps _ here
      have sorts := PremiseCode.sorted_hypothesis passes here
      rw [same sorts]
      refine ⟨assumed ρ, fun d holds => ?_⟩
      rw [List.map_append, ← binders]
      exact formed_of_assumes sorts assumes _ holds)
  have later := later_grown cut closed.hypothesis given _ given'
  rw [← count] at later
  have holds := stands _ there ⟨_, .inl ⟨_, given'⟩⟩ _ later
    ((List.range (codePremise N code.parameters code.names a).binders.length).map .idx)
    ⟨by rw [List.length_map, List.length_range], fun i q found => by
      have below := (List.getElem?_eq_some_iff.mp found).1
      refine ⟨.idx i, by rw [List.getElem?_map, List.getElem?_range below]; rfl,
        SignatureIndexedABT.Term.sorted_idx.mpr ?_⟩
      change ((a.binders.map (Ty.subst σ) ++ Γ).map (codeTy N.formers X.number))[i]? = some q
      rw [List.map_append, ← binders, List.getElem?_append_left below]
      exact found⟩ fun h inside => by
    obtain ⟨h₀, mem₀, rfl⟩ := List.mem_map.mp inside
    rw [schemeAt_variables ρ (PremiseCode.sorted_hypothesis passes inside),
      ← same (PremiseCode.sorted_hypothesis passes inside)]
    exact given'.holds _ (List.mem_append_left _ (List.mem_map_of_mem mem₀))
  rw [schemeAt_variables ρ (PremiseCode.sorted_judgment passes)] at holds
  obtain ⟨i, states, old⟩ := exists_judgment old
  have made := Semantics.Holds.derived holds (by rw [statedBy_fill ρ _ states]; exact old)
  exact (derivedFrom_code N X M).mp ((same (PremiseCode.sorted_judgment passes)).symm ▸ made)

/-- **So can an inference whose conclusion the page derives** where the premises without variables hold. -/
theorem derived_of_derives [IsEmpty V] (arity : ∀ h x, A h = some x → treeArity N X M h = some x)
    (sorted : c.sorted A = true) (closed : K.Closed B D) (cut : Cut D) {Q : Page cs own (nothing H)}
    {defs : Q.Site → Prop} {T : DefinitionCode} (coded : Coded N Q defs T) {known : List InferenceCode}
    (inside : ∀ r ∈ known, InPage N K r) (derives : m.Derives T known c) (given : Given N X M m kinds D hs)
    (values : (logicWorlds N X M m kinds D).Values c.unknowns ⟨Γ, .inl ⟨hs, given⟩⟩ ρ)
    (stands : ∀ p ∈ c.premises, Stands (W := logicWorlds N X M m kinds D) LogicWorld.Holds c.unknowns
      ⟨Γ, .inl ⟨hs, given⟩⟩ ρ p) : derivedFrom N X M D hs (fill id ρ 0 c.conclusion) := by
  obtain ⟨j, same⟩ := exists_judgment_of_sorted N X M
    (sorted_fill (operation := id) arity values c.conclusion [] stated (c.sorted_conclusion sorted))
  refine ⟨j, same, derives _ _ _ _ _ [] ((List.range c.unknowns.length).map ρ)
    (Semantics.derivedIn_numbers cut closed.hypothesis closed coded inside hs c.conclusion)
    (fun p mem direct none => holds_plain (w := ⟨Γ, .inl ⟨hs, given⟩⟩) (c.sorted_premise sorted mem) (stands p mem)
      direct fun h there => by rw [none] at there; cases there) ⟨Γ, hs, j⟩ (congrArg (SequentCode.mk _ _) ?_)⟩
  exact (instanceOf_range (qs := []) (c.sorted_conclusion sorted) ρ).trans same.symm

/-- **An instance of an inference in numbers**: there are values for the unknowns, and with them the inference says what
the instance says. -/
theorem CodeOf.exists_values (code : CodeOf N K s c) (none : c.parameters = 0) {σ : K.Parameters s → Ty H V}
    (θ : K.Values B Γ s σ) : ∃ ρ : Nat → Tree,
      (∀ n a, c.unknowns[n]? = some a →
        (ρ n).sorted (treeArity N X M) (a.1 ++ Γ.map (codeTy N.formers X.number)) a.2 = true) ∧
      fill id ρ 0 c.conclusion = codeJudgment N X M (answer (rs := table own (nothing H)) σ θ (K.conclusion s)) ∧
      ∀ (bs : List (Ty H (K.Parameters s))) (j : JudgmentAt (arities (CollectionSplices.extend cs)
          (table own (nothing H)) (K.Parameters s)) (K.frame s) (bs ++ [])),
        codeJudgment N X M (read (rs := table own (nothing H)) σ θ bs j) =
          fill id ρ bs.length (codeScheme N code.parameters.number code.names.number j) := by
  have known : SortsAre N.formers code.parameters.number X.number [] σ := fun v => (code.no_parameters none v).elim
  let values : List Tree := code.names.all.map fun n => (coding N X M).tree (θ n)
  have valuesAre : ValuesAre N X M code.names.number values (rs := table own (nothing H)) θ := fun n => by
    rw [List.getElem?_map, code.names.found]
    rfl
  refine ⟨fun n => values[n]?.getD (.idx 0), fun n a found => ?_, ?_, fun bs j => ?_⟩
  · rw [code.unknowns_eq, List.getElem?_map, Option.map_eq_some_iff] at found
    obtain ⟨name, there, rfl⟩ := found
    have here : values[n]? = some ((coding N X M).tree (θ name)) := by
      rw [List.getElem?_map, there]
      rfl
    have passes := sorted_term N X M (θ name)
    rw [List.map_append] at passes
    change (values[n]?.getD (.idx 0)).sorted _ _ _ = true
    rw [← fieldAt_nothing (codeField N _ _), fieldAt_codeField known, here]
    exact passes
  · rw [code.answered known valuesAre, instanceOf, HeadCode.subst_nothing]
  · rw [code_read known valuesAre, HeadCode.subst_nothing]

/-- **A premise of an instance in a later world**: the terms for its variables give a substitution. With it the premise
says there what it says in numbers, and every judgment of the first world is moved as the world is. -/
theorem CodeOf.exists_reading [IsEmpty V] (code : CodeOf N K s c) (none : c.parameters = 0)
    {σ : K.Parameters s → Ty H V} {θ : K.Values B Γ s σ}
    (reads : ∀ (bs : List (Ty H (K.Parameters s))) (j : JudgmentAt (arities (CollectionSplices.extend cs)
        (table own (nothing H)) (K.Parameters s)) (K.frame s) (bs ++ [])),
      codeJudgment N X M (read (rs := table own (nothing H)) σ θ bs j) =
        fill id ρ bs.length (codeScheme N code.parameters.number code.names.number j))
    (a : Claim (CollectionSplices.extend cs) (table own (nothing H)) own (K.frame s)) {us : List Arity}
    (passes : (codePremise N code.parameters code.names a).sorted A us = true) {Δ : List (Ty H V)} {δ : Nat → Tree}
    (later : ∀ i q, (Γ.map (codeTy N.formers X.number))[i]? = some q →
      (δ i).sorted (treeArity N X M) (Δ.map (codeTy N.formers X.number)) q = true) {terms : List Tree}
    (sorts : TermsOf (treeArity N X M) (Δ.map (codeTy N.formers X.number)) terms
      (codePremise N code.parameters code.names a).binders) :
    ∃ μ : Local B (a.binders.map (Ty.subst σ) ++ Γ) Δ,
      codeJudgment N X M (moved μ (read (rs := table own (nothing H)) σ θ a.binders (plain a.judgment))) =
        schemeAt (movedValues us δ ρ) terms (codePremise N code.parameters code.names a).judgment ∧
      (∀ h ∈ a.hypotheses, codeJudgment N X M (moved μ (read (rs := table own (nothing H)) σ θ a.binders h)) =
        schemeAt (movedValues us δ ρ) terms (codeScheme N code.parameters.number code.names.number h)) ∧
      ∀ h : JudgmentAt (arities (CollectionSplices.extend cs) (table own (nothing H)) V) B Γ,
        codeJudgment N X M (moved μ (h.weaken (a.binders.map (Ty.subst σ)))) =
          (codeJudgment N X M h).substituteMany δ := by
  have binders := code.binders_eq (X := X) (σ := σ) (fun v => (code.no_parameters none v).elim) a
  obtain ⟨μ, moves⟩ := exists_joined N X M (B := B) (bs := a.binders.map (Ty.subst σ)) (binders ▸ sorts) later
  have same {j} (inner : (codeScheme N code.parameters.number code.names.number j).sorted
      (schemeArity A us) (codePremise N code.parameters code.names a).binders stated = true) :
      codeJudgment N X M (moved μ (read (rs := table own (nothing H)) σ θ a.binders j)) =
        schemeAt (movedValues us δ ρ) terms (codeScheme N code.parameters.number code.names.number j) := by
    rw [moves, schemeAt_joined inner sorts.1, reads, codePremise, List.length_map]
  refine ⟨μ, same (PremiseCode.sorted_judgment passes), fun h mem =>
    same (PremiseCode.sorted_hypothesis passes (List.mem_map_of_mem mem)), fun h => ?_⟩
  have count : (a.binders.map (Ty.subst σ)).length = terms.length := by
    rw [sorts.1, binders, List.length_map (as := a.binders.map (Ty.subst σ))]
  rw [moves, code_weaken, count, substitute_joined_lift]

/-- **Where the premises of an inference are derived, they stand**, since the set admits cuts. -/
theorem stands_of_derived [IsEmpty V] (code : CodeOf N K s c) (sorted : c.sorted A = true) (cut : Cut D)
    (unfoldable : m.unfoldable c = true) (given : Given N X M m kinds D hs) {σ : K.Parameters s → Ty H V}
    {θ : K.Values B Γ s σ} (derived : ∀ a ∈ K.asks s, D (premise σ a.hypotheses (plain a.judgment) θ hs)) :
    ∃ ρ, (logicWorlds N X M m kinds D).Values c.unknowns ⟨Γ, .inl ⟨hs, given⟩⟩ ρ ∧
      fill id ρ 0 c.conclusion = codeJudgment N X M (answer (rs := table own (nothing H)) σ θ (K.conclusion s)) ∧
        ∀ p ∈ c.premises, Stands (W := logicWorlds N X M m kinds D) LogicWorld.Holds c.unknowns
          ⟨Γ, .inl ⟨hs, given⟩⟩ ρ p := by
  have none := InferenceCode.sorted_parameters sorted
  obtain ⟨ρ, values, conclusion, reads⟩ := code.exists_values (X := X) (M := M) none θ
  refine ⟨ρ, values, conclusion, fun p mem v δ later terms sorts hyps => ?_⟩
  obtain ⟨a, there, rfl⟩ := code.exists_premise mem
  have passes := c.sorted_premise sorted mem
  obtain ⟨usual, olds⟩ := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp unfoldable).2 _ mem)
  obtain ⟨i, states, usual⟩ := exists_judgment usual
  match v with
  | ⟨Δ, .inr r⟩ => exact m.says_old (statedBy_schemeAt _ _ states) (m.usual_old usual) r
  | ⟨Δ, .inl ⟨is, given'⟩⟩ =>
    obtain ⟨μ, judges, assumes, moves⟩ := code.exists_reading none reads a passes later.1 sorts
    have made : D ⟨Δ, is, moved μ (read (rs := table own (nothing H)) σ θ a.binders (plain a.judgment))⟩ := by
      refine cut μ (derived a there) fun h inside => (derivedFrom_code N X M).mp ?_
      rcases List.mem_append.mp inside with inside | inside
      · obtain ⟨h₀, mem₀, rfl⟩ := List.mem_map.mp inside
        have here := List.mem_map_of_mem (f := codeScheme N code.parameters.number code.names.number) mem₀
        obtain ⟨_, states, old⟩ := exists_judgment (List.all_eq_true.mp olds _ here)
        rw [assumes h₀ mem₀]
        exact Semantics.Holds.derived (hyps _ here) (by rw [statedBy_schemeAt _ _ states]; exact old)
      · obtain ⟨h₀, mem₀, rfl⟩ := List.mem_map.mp inside
        obtain ⟨_, states, old, _⟩ := given.assumed h₀ mem₀
        rw [moves]
        exact Semantics.Holds.derived (later.2 _ (given.holds h₀ mem₀))
          (by rw [statedBy_substitute _ states]; exact old)
    exact ⟨fun _ => ⟨_, judges, made⟩, m.formed_usual (statedBy_schemeAt _ _ states) usual _ _,
      m.says_old (statedBy_schemeAt _ _ states) (m.usual_old usual)⟩
end Inferences

/-! ## The ground -/

section Grounds
variable {H : Sorts} {cs : Schemes H Constructor} {own : Schemes H Relation} (N : Numbers H cs own (nothing H))
  (m : Semantics) (kinds : LogicKinds)

/-- **What is asked of a page `K` and of the inferences `rules`**, over the operations `A`. `known` are inferences of
the page, and `T` is the table to which it belongs. -/
structure Semantics.Grounds (K : Page cs own (nothing H)) (T : DefinitionCode) (known : List InferenceCode)
    (A : HeadCode → Option (List Arity × SortCode)) (rules : List InferenceCode) : Prop where
  /-- Each inference is about judgments over the operations `A`. -/
  sorted : ∀ c ∈ rules, c.sorted A = true
  concludes : ∀ c ∈ rules, (judgmentOf c.conclusion).isSome = true
  keeps : ∀ c ∈ rules, m.Keeps c
  /-- An inference with an old conclusion is one of the page, and a list may have its hypotheses. Or the page derives
  its conclusion where its premises hold. -/
  derived : ∀ c ∈ rules, m.isOld c.conclusion = true →
    (∃ s, Nonempty (CodeOf N K s c) ∧ ∀ p ∈ c.premises, m.isOld p.judgment = true ∧
      ∀ h ∈ p.hypotheses, (kinds.kinds m N.formers.arities).assumable p.binders h = true) ∨ m.Derives T known c
  /-- What the page concludes is a judgment of the logic. It declares no variable, and if it is settled, its inference
  is one of these, and its premises hold wherever they are derived. -/
  sites : ∀ s : K.Site, m.old (N.place (K.conclusion s).head.index) = true →
    kinds.logic (N.place (K.conclusion s).head.index) = true ∧
      kinds.declares (N.place (K.conclusion s).head.index) = false ∧
        (kinds.settled (N.place (K.conclusion s).head.index) = true →
          ∃ c ∈ rules, Nonempty (CodeOf N K s c) ∧ m.unfoldable c = true)

/-- **What is asked of a line** that states the judgment number `i`: it belongs to the logic, it is not settled, and it
declares no variable. -/
def LogicKinds.Admits (i : Nat) : Prop :=
  m.old i = true → kinds.logic i = true ∧ kinds.settled i = false ∧ kinds.declares i = false

variable {N m kinds} {V : Type} {X : Places V}
  {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} {M : Places B.Names}
  {K : Page cs own (nothing H)} {A' : ClosedJudgment (table own (nothing H)) B → Prop}

/-- **How an old judgment comes to hold where a list is given**: it stands in the list, or a line states it, or an
inference of the page concludes it from premises that are derived. -/
theorem old_cases {Γ : List (Ty H V)} {hs : Facts (table own (nothing H)) B Γ}
    (given : Given N X M m kinds (K.DerivesBy (Lines A')) hs) {t : Tree} {i : Nat} (states : statedBy t = some i)
    (old : m.old i = true)
    (holds : m.Holds (Γ.map (codeTy N.formers X.number)) (derivedFrom N X M (K.DerivesBy (Lines A')) hs) t) :
    kinds.Assumed m t ∨ (∃ j, A' j ∧ N.place j.head.index = i) ∨
      ∃ (s : K.Site) (σ : K.Parameters s → Ty H V) (θ : K.Values B Γ s σ),
        N.place (K.conclusion s).head.index = i ∧
          codeJudgment N X M (answer (rs := table own (nothing H)) σ θ (K.conclusion s)) = t ∧
            ∀ a ∈ K.asks s, K.DerivesBy (Lines A') (premise σ a.hypotheses (plain a.judgment) θ hs) := by
  obtain ⟨j, rfl, derived⟩ := holds.derived (by rw [states]; exact old)
  rw [statedBy_code, Option.some.injEq] at states
  rcases K.derivesBy_cases derived with mem | ⟨j₀, line, same⟩ | ⟨s, σ, θ, same, asks⟩
  · exact .inl (given.assumed j mem)
  · refine .inr (.inl ⟨j₀, line, ?_⟩)
    rw [← states, ← show _ = j from same]
    rfl
  · refine .inr (.inr ⟨s, σ, θ, ?_, congrArg _ same, asks⟩)
    rw [← states, ← show _ = j from same]
    rfl

theorem formedAll_of_forall {formers : List Nat} {n : Nat} : ∀ {qs : List SortCode},
    (∀ q ∈ qs, q.formed formers n = true) → SortCode.formedAll formers n qs = true
  | [], _ => rfl
  | _ :: _, all => Bool.and_eq_true_iff.mpr ⟨all _ List.mem_cons_self,
      formedAll_of_forall fun q mem => all q (List.mem_cons_of_mem _ mem)⟩

variable [IsEmpty V] {T : DefinitionCode} {known rules : List InferenceCode}
  {A : HeadCode → Option (List Arity × SortCode)} {Q : Page cs own (nothing H)} {defs : Q.Site → Prop}
  (arity : ∀ h x, A h = some x → treeArity N X M h = some x)

section Fields
variable {Γ : List (Ty H V)} {hs : Facts (table own (nothing H)) B Γ}
  (given : Given N X M m kinds (K.DerivesBy (Lines A')) hs)

include arity in
/-- **A list can be extended** by variables of all sorts of the page, and by judgments that may be assumed. -/
theorem exists_extension {us : List Arity} {ρ : Nat → Tree}
    (values : (logicWorlds N X M m kinds (K.DerivesBy (Lines A'))).Values us
      ⟨Γ, .inl ⟨hs, given⟩⟩ ρ) (qs : List SortCode) (js : List SchemeTree)
    (sorts : ∀ q ∈ qs, q.formed N.formers.arities 0 = true)
    (fits : ∀ h ∈ js, (kinds.kinds m N.formers.arities).assumable qs h = true ∧
      h.sorted (schemeArity A us) qs stated = true) :
    ∃ v : LogicWorld N X M m kinds (K.DerivesBy (Lines A')),
      v.given.isRight = false ∧ v.scope.map (codeTy N.formers X.number) = qs ++ Γ.map (codeTy N.formers X.number) ∧
        (logicWorlds N X M m kinds (K.DerivesBy (Lines A'))).Later ⟨Γ, .inl ⟨hs, given⟩⟩ v
          (fun i => .idx (qs.length + i)) ∧ ∀ h ∈ js, v.Holds (fill id ρ qs.length h) := by
  have none : X.all.length = 0 :=
    List.length_eq_zero_iff.mpr (List.eq_nil_iff_forall_not_mem.mpr fun v => isEmptyElim v)
  obtain ⟨bs, rfl⟩ := exists_tys N.formers X (qs := qs) (formedAll_of_forall (by rwa [none]))
  have each (h) (mem : h ∈ js) := exists_judgment_of_sorted N X M (Γ := bs ++ Γ)
    (by rw [List.map_append]; exact sorted_fill (operation := id) arity values h _ stated (fits h mem).2)
  choose f same using each
  have cut : Cut (K.DerivesBy (Lines A')) := K.derivesBy_cut (lines_stable A')
  have closed := K.derivesBy_closed (I := Lines A')
  have given' := Given.grown cut closed.hypothesis given bs (js := js.attach.map fun h => f h.1 h.2) fun j there => by
    obtain ⟨⟨h, mem⟩, _, rfl⟩ := List.mem_map.mp there
    rw [same h mem]
    refine ⟨LogicKinds.assumed_of_assumable (fits h mem).1 ρ _, fun d holds => ?_⟩
    rw [List.map_append]
    exact formed_of_assumes (fits h mem).2 (Bool.and_eq_true_iff.mp (fits h mem).1).1 _ holds
  refine ⟨⟨bs ++ Γ, .inl ⟨_, given'⟩⟩, rfl, List.map_append, ?_, fun h mem => ?_⟩
  · rw [List.length_map]
    exact later_grown cut closed.hypothesis given bs given'
  · rw [← same h mem]
    exact given'.holds _ (List.mem_append_left _ (List.mem_map.mpr ⟨⟨h, mem⟩, List.mem_attach _ _, rfl⟩))
end Fields

variable (coded : Coded N Q defs T) (inside : ∀ r ∈ known, InPage N K r)
  (grounds : m.Grounds N kinds K T known A rules)
  (lines : ∀ j, A' j → kinds.Admits m (N.place j.head.index))

include arity coded inside grounds in
theorem ground_valid : ∀ c ∈ rules,
    Valid (W := logicWorlds N X M m kinds (K.DerivesBy (Lines A')))
      LogicWorld.Holds c := by
  intro c mem
  have cut : Cut (K.DerivesBy (Lines A')) := K.derivesBy_cut (lines_stable A')
  have closed := K.derivesBy_closed (I := Lines A')
  refine valid_of_keeps (grounds.sorted c mem) (grounds.keeps c mem) (grounds.concludes c mem) ?_
  intro old Γ hs given ρ values stands
  rcases grounds.derived c mem old with ⟨s, ⟨code⟩, asks⟩ | derives
  · refine derived_of_stands code (grounds.sorted c mem) closed cut (fun p there => ?_) given values stands
    obtain ⟨old, hyps⟩ := asks p there
    exact ⟨old, fun h inside => ⟨(Bool.and_eq_true_iff.mp (hyps h inside)).1,
      fun ρ => LogicKinds.assumed_of_assumable (hyps h inside) ρ _⟩⟩
  · exact derived_of_derives arity (grounds.sorted c mem) closed cut coded inside derives given values stands

/-- **The judgments of a page have a ground**: they hold in the worlds of the page as they are derived from the lines
`A'`. -/
def Semantics.ground : Ground
    (logicWorlds N X M m kinds (K.DerivesBy (Lines A'))) A
    (kinds.kinds m N.formers.arities) rules where
  Holds := LogicWorld.Holds
  kept later t holds := later.2 t holds
  arity := arity
  valid := ground_valid arity coded inside grounds
  State w := w.given.isRight = true
  states {w} state _ _ states quiet := by
    match w, state with
    | ⟨_, .inr r⟩, _ => exact m.says_old states quiet r
  owned {w} list t i states holds := by
    match w, list with
    | ⟨_, .inr _⟩, list => exact absurd rfl list
    | ⟨Γ, .inl ⟨hs, given⟩⟩, _ =>
      cases old : m.old i with
      | false => exact Bool.or_eq_true_iff.mpr (.inl (by rw [old]; rfl))
      | true =>
        refine Bool.or_eq_true_iff.mpr (.inr ?_)
        rcases old_cases given states old holds with ⟨j, same, _, is, _⟩ | ⟨j, line, rfl⟩ | ⟨s, _, _, rfl, _⟩
        · obtain rfl := Option.some.inj (states.symm.trans same)
          exact Bool.or_eq_true_iff.mpr (.inr is)
        · exact Bool.or_eq_true_iff.mpr (.inl (lines j line old).1)
        · exact Bool.or_eq_true_iff.mpr (.inl (grounds.sites s old).1)
  inverted {w} list t i states kind holds := by
    obtain ⟨old, kind⟩ := Bool.and_eq_true_iff.mp kind
    obtain ⟨kind, never⟩ := Bool.and_eq_true_iff.mp kind
    match w, list with
    | ⟨_, .inr _⟩, list => exact absurd rfl list
    | ⟨Γ, .inl ⟨hs, given⟩⟩, _ =>
      rcases old_cases given states old holds with ⟨j, same, _, is, _⟩ | ⟨j, line, rfl⟩ | ⟨s, σ, θ, rfl, same, asks⟩
      · obtain rfl := Option.some.inj (states.symm.trans same)
        rw [is] at never
        cases never
      · exact absurd ((lines j line old).2.1.symm.trans kind) Bool.false_ne_true
      · obtain ⟨c, mem, ⟨code⟩, unfoldable⟩ := (grounds.sites s old).2.2 kind
        obtain ⟨ρ, values, conclusion, stands⟩ := stands_of_derived code (grounds.sorted c mem)
          (K.derivesBy_cut (lines_stable A')) unfoldable given asks
        refine ⟨c, mem, ?_, ρ, values, conclusion.trans same, stands⟩
        rw [← code.conclusion_eq, judgmentOf_code]
  declared {w} list i sorts n t rest kind holds := by
    obtain ⟨old, kind⟩ := Bool.and_eq_true_iff.mp kind
    match w, list with
    | ⟨_, .inr _⟩, list => exact absurd rfl list
    | ⟨Γ, .inl ⟨hs, given⟩⟩, _ =>
      rcases old_cases given (i := i) rfl old holds with ⟨j, same, _, _, first⟩ | ⟨j, line, rfl⟩ | ⟨s, _, _, rfl, _⟩
      · obtain rfl := Option.some.inj same
        obtain ⟨_, _, x, _, same⟩ := first kind
        injection same with _ same
        injection same with _ same
        exact ⟨x, same⟩
      · exact absurd ((lines j line old).2.2.symm.trans kind) Bool.false_ne_true
      · exact absurd ((grounds.sites s old).2.1.symm.trans kind) Bool.false_ne_true
  extended {w} list us ρ values qs js sorts fits := by
    match w, list, values with
    | ⟨_, .inr _⟩, list, _ => exact absurd rfl list
    | ⟨Γ, .inl ⟨hs, given⟩⟩, _, values =>
      obtain ⟨v, list, scope, later, holds⟩ := exists_extension arity given values qs js sorts fits
      exact ⟨v, by rw [list]; exact Bool.false_ne_true, scope, later, holds⟩
end Grounds

/-! ## What holds in the worlds -/

section Holding
variable {H : Sorts} {cs : Schemes H Constructor} {own : Schemes H Relation} {N : Numbers H cs own (nothing H)}
  {V : Type} {X : Places V} {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} {M : Places B.Names}
  {m : Semantics} {kinds : LogicKinds} {D : Query (table own (nothing H)) B → Prop}

/-- **The world without variables where nothing is given.** -/
def LogicWorld.nothingGiven : LogicWorld N X M m kinds D :=
  ⟨[], .inl ⟨[], fun _ none => (List.not_mem_nil none).elim, fun _ none => (List.not_mem_nil none).elim⟩⟩

/-- A closed judgment has the same tree below all variables. -/
theorem code_everywhere (Γ : List (Ty H V)) (j : ClosedJudgment (table own (nothing H)) B) :
    codeJudgment N X M (everywhere Γ j) = codeJudgment N X M j := by
  rw [everywhere, renamed_eq_moved]
  refine (code_moved _ (values := []) rfl (fun _ (v : Var [] _) => nomatch v) j).trans ?_
  refine (SignatureIndexedABT.Term.substituteMany_congr_scoped (τ := .idx) (fun _ below => ?_) _
    (supported_judgment N X M j)).trans (SignatureIndexedABT.Term.substituteMany_ids _)
  exact (Nat.not_lt_zero _ below).elim

/-- **An old judgment that holds where a list is given is derived from it.** -/
theorem derived_of_holds {Γ : List (Ty H V)} {hs : {hs : Facts (table own (nothing H)) B Γ // Given N X M m kinds D hs}}
    {j : JudgmentAt (arities (CollectionSplices.extend cs) (table own (nothing H)) V) B Γ}
    (old : m.old (N.place j.head.index) = true)
    (holds : LogicWorld.Holds (⟨Γ, .inl hs⟩ : LogicWorld N X M m kinds D) (codeJudgment N X M j)) : D ⟨Γ, hs.1, j⟩ :=
  (derivedFrom_code N X M).mp (Semantics.Holds.derived holds (by rwa [any_code]))

/-- **A usual judgment holds exactly where it is derived.** -/
theorem holds_iff_derived {Γ : List (Ty H V)}
    {hs : {hs : Facts (table own (nothing H)) B Γ // Given N X M m kinds D hs}}
    {j : JudgmentAt (arities (CollectionSplices.extend cs) (table own (nothing H)) V) B Γ}
    (usual : m.usual (N.place j.head.index) = true) :
    LogicWorld.Holds (⟨Γ, .inl hs⟩ : LogicWorld N X M m kinds D) (codeJudgment N X M j) ↔ D ⟨Γ, hs.1, j⟩ :=
  ⟨derived_of_holds (m.usual_old usual), fun derived => ⟨fun _ => (derivedFrom_code N X M).mpr derived,
    m.formed_usual (statedBy_code N X M j) usual _ _, m.says_old (statedBy_code N X M j) (m.usual_old usual)⟩⟩

variable {K : Page cs own (nothing H)} {A' : ClosedJudgment (table own (nothing H)) B → Prop}

/-- **A line holds in all worlds**, if its judgment is usual. -/
theorem holds_of_line {j : ClosedJudgment (table own (nothing H)) B} (line : A' j)
    (usual : m.usual (N.place j.head.index) = true) (w : LogicWorld N X M m kinds (K.DerivesBy (Lines A'))) :
    w.Holds (codeJudgment N X M j) := by
  match w with
  | ⟨_, .inr r⟩ => exact m.says_old (statedBy_code N X M j) (m.usual_old usual) r
  | ⟨Γ, .inl hs⟩ =>
      rw [← code_everywhere Γ j]
      exact (holds_iff_derived (hs := hs) (j := everywhere Γ j) usual).mpr
        (K.derivesBy_holds _ _ (.line hs.1 line) fun _ none => (List.not_mem_nil none).elim)
end Holding

/-! ## The operations of a table -/

section Table
variable {H : Sorts} {cs : Schemes H Constructor} {own : Schemes H Relation} {N : Numbers H cs own (nothing H)}
  {V : Type} [IsEmpty V] {X : Places V} {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)}
  {M : Places B.Names} {Q : Page cs own (nothing H)} {defs : Q.Site → Prop} {T : DefinitionCode}

variable (N) in
/-- The fields of a declared judgment in numbers. -/
def codeDeclared (s : own.Site) : List Arity :=
  (own.entry s).body.fields.map fun p => codeField N (Listed.parameters (own.entry s).names).number p.arity

variable (N X) in
omit [IsEmpty V] in
/-- **A judgment without sort parameters has an occurrence**, with the declared fields. -/
theorem exists_occurrence (s : own.Site) (plain : (own.entry s).names = []) :
    ∃ o : Occurrence (table own (nothing H)) V, codeSite N X.number o = .judgment (N.judgment s) [] ∧
      siteFields N X o = codeDeclared N s := by
  have none (v : Parameter (own.entry s).names) : False := by
    obtain ⟨v, mem⟩ := v
    rw [plain] at mem
    exact List.not_mem_nil mem
  let τ : Parameter (own.entry s).names → Ty H V := fun v => (none v).elim
  have known : SortsAre N.formers (Listed.parameters (own.entry s).names).number X.number [] τ := fun v =>
    (none v).elim
  refine ⟨⟨.inl s, τ⟩, congrArg (HeadCode.judgment _) (codeArguments_eq (N := N) (own.entry s).distinct
    (by rw [plain]; rfl) known), ?_⟩
  change (((own.entry s).body.fields.map (Field.map (Ty.subst τ))).map Field.arity).map (codeField N X.number) = _
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun p _ => ?_
  exact (congrArg (codeField N X.number) (Field.arity_map (Ty.subst τ) p)).trans
    ((fieldAt_codeField known p.arity).symm.trans (fieldAt_nothing _))

/-- **The operations of a table and the fields of its judgments are those of the page.** -/
theorem treeArity_of_table (coded : Coded N Q defs T) {judgments : List (List Arity)}
    (listed : ∀ i as, judgments[i]? = some as → ∃ o : Occurrence (table own (nothing H)) V,
      codeSite N X.number o = .judgment i [] ∧ siteFields N X o = as) :
    ∀ h x, arityIn T judgments h = some x → treeArity N X M h = some x := by
  have none : X.all.length = 0 :=
    List.length_eq_zero_iff.mpr (List.eq_nil_iff_forall_not_mem.mpr fun v => isEmptyElim v)
  have right (h : HeadCode) (x : List Arity × SortCode) (found : arityOf T ⟨0, [], [], .idx 0⟩ h = some x)
      (known : ∀ i, h ≠ .unknown i) : treeArity N X M h = some x := by
    obtain ⟨p, rfl, rfl⟩ := arityOf_right coded X M [] (.idx 0) h x (by
      rw [none, ← found]
      match h, known with
      | .unknown i, known => exact (known i rfl).elim
      | .operation _ _, _ | .splice _ _ [], _ | .splice _ _ [_], _ | .splice _ _ (_ :: _ :: _), _ | .lambda _ _, _
      | .multiLambda _ _ _, _ | .substitute _ _, _ | .collection _ _ _, _ | .judgment _ _, _ | .test _ _, _ => rfl)
    exact treeArity_operation N X M ((coding N X M).fieldsOf_head p)
  intro h x found
  match h with
  | .judgment i [] =>
      obtain ⟨as, there, rfl⟩ := Option.map_eq_some_iff.mp found
      obtain ⟨o, same, rfl⟩ := listed i as there
      rw [← same]
      exact treeArity_site N X M o
  | .judgment _ (_ :: _) => cases found
  | .unknown i => cases found
  | .operation _ _ | .splice _ _ _ | .lambda _ _ | .multiLambda _ _ _ | .substitute _ _ | .collection _ _ _
  | .test _ _ =>
      exact right _ x found fun _ same => by cases same
end Table

/-! ## The conditions on lines are needed -/

section Twins
variable {H : Sorts} {cs : Schemes H Constructor} {own : Schemes H Relation} {N : Numbers H cs own (nothing H)}
  {V : Type} {X : Places V} {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} {M : Places B.Names}
  {m : Semantics} {kinds : LogicKinds} {K : Page cs own (nothing H)}
  {A' : ClosedJudgment (table own (nothing H)) B → Prop} {j : ClosedJudgment (table own (nothing H)) B}
  (line : A' j) (usual : m.usual (N.place j.head.index) = true)
include line usual

/-- **A line may not state a judgment that declares a variable.** Its first term is closed, so it is no variable, and
where nothing is given the line holds. So the field `declared` of a ground fails. -/
theorem declared_fails {i : Nat} {sorts : List SortCode} {t : Tree} {rest : SignatureIndexedABT.Fields HeadCode}
    (declares : kinds.declares i = true) (same : codeJudgment N X M j = .node (.judgment i sorts) (.cons 0 t rest)) :
    ¬ ∀ {i sorts n t rest}, kinds.declares i = true →
      (LogicWorld.nothingGiven : LogicWorld N X M m kinds (K.DerivesBy (Lines A'))).Holds
        (.node (.judgment i sorts) (.cons n t rest)) → ∃ x, t = .idx x := by
  intro declared
  obtain ⟨x, rfl⟩ := declared declares (same ▸ holds_of_line line usual .nothingGiven)
  have closed := supported_judgment N X M j
  rw [same] at closed
  simp [SignatureIndexedABT.Term.supportedAt, SignatureIndexedABT.Term.Fields.supportedAt] at closed

/-- **A line may not state a settled judgment.** If it is no instance of what the inferences conclude, then it holds,
but not by an inference. So the field `inverted` of a ground fails. -/
theorem inverted_fails {rules : List InferenceCode} (settled : kinds.settled (N.place j.head.index) = true)
    (never : ∀ c ∈ rules, ∀ ρ : Nat → Tree, fill id ρ 0 c.conclusion ≠ codeJudgment N X M j) :
    ¬ ∀ {t i}, statedBy t = some i → kinds.settled i = true →
      (LogicWorld.nothingGiven : LogicWorld N X M m kinds (K.DerivesBy (Lines A'))).Holds t →
        ∃ c ∈ rules, ∃ ρ : Nat → Tree, fill id ρ 0 c.conclusion = t := by
  intro inverted
  obtain ⟨c, mem, ρ, same⟩ := inverted (statedBy_code N X M j) settled (holds_of_line line usual .nothingGiven)
  exact never c mem ρ same
end Twins

end Mettapedia.GSLT.Compilation.Correctness.CodedDerivations
