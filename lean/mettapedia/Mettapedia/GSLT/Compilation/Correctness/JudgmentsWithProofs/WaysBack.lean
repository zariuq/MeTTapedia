module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.NewSorts
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.TranslatedLaws
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.Developments

/-!
# The way back for a caller with further names

A page is used with names that the caller supplies, such as the constants of a file. If the page is read in a larger
vocabulary, then the caller can have names of new sorts, and the old names at new sorts. `Page.derivesWith_back` takes
every derivation back to the small vocabulary. It asks for three things.

* The new sorts have a way back. `Retraction.onto h p` sends every new sort former, with its arguments, to one old
  sort `p`.
* Each new operation has a closed old term, and each name of the caller becomes an old name, an old operation or a
  closed old term.
* The further inferences for tests are carried back, and every line of the caller becomes a line.
-/

@[expose] public section

set_option autoImplicit false

/-! ## All new sorts at once -/

namespace Mettapedia.GSLT.LanguageDef.Parametric

variable {H K : Sorts} {U V : Type}

namespace SortExpr

mutual
/-- Every sort former that `H` does not have becomes `p`, together with its arguments. -/
def within (H : Sorts) (p : SortExpr V) : SortExpr V → SortExpr V
  | .param x => .param x
  | .con c args => if (H c).isSome then .con c (withinArgs H p args) else p
  | .arrow a b => .arrow (within H p a) (within H p b)
  | .multiBinder a => .multiBinder (within H p a)
  | .collection k a => .collection k (within H p a)
termination_by structural s => s

def withinArgs (H : Sorts) (p : SortExpr V) : List (SortExpr V) → List (SortExpr V)
  | [] => []
  | t :: ts => within H p t :: withinArgs H p ts
termination_by structural ts => ts
end

theorem withinArgs_map (H : Sorts) (p : SortExpr V) (ts : List (SortExpr V)) :
    withinArgs H p ts = ts.map (within H p) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => rw [withinArgs, ih, List.map_cons]

theorem formed_within (h : Extends H K) {p : SortExpr V} {names : V → Bool} (valid : p.formed H names)
    {s : SortExpr V} (ok : s.formed K names) : (within H p s).formed H names := by
  induction s using structuralCases with
  | constructorCase c args ih =>
    simp only [formed, formedArgs_all, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
    cases old : H c with
    | none => simpa only [within, old, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] using valid
    | some n =>
      obtain rfl : n = args.length := Option.some.inj ((h c n old).symm.trans ok.1)
      simp only [within, old, Option.isSome_some, ↓reduceIte, formed, formedArgs_all, withinArgs_map, List.length_map,
        beq_self_eq_true, Bool.true_and, List.all_eq_true, List.forall_mem_map]
      exact fun t mem => ih t mem (ok.2 t mem)
  | _ => simp_all [formed, within]

/-- What is written with the sort formers of `H` stays, whatever is chosen for its parameters. -/
theorem within_subst (p : SortExpr V) (σ : U → SortExpr V) {names : U → Bool} {s : SortExpr U}
    (ok : s.formed H names) : within H p (s.subst σ) = s.subst fun x => within H p (σ x) := by
  induction s using structuralCases with
  | constructorCase c args ih =>
    simp only [formed, formedArgs_all, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
    simp only [subst, within, ok.1, Option.isSome_some, ↓reduceIte, substArgs_map, withinArgs_map, List.map_map,
      con.injEq, true_and]
    exact List.map_congr_left fun t mem => ih t mem (ok.2 t mem)
  | _ => simp_all [formed, subst, within]

/-- Whether a sort is built by a sort former that `H` does not have. -/
def isNew (H : Sorts) : SortExpr V → Bool
  | .con c _ => (H c).isNone
  | _ => false
end SortExpr

/-- **All new sorts go to one old sort**, and every old one stays what it is. -/
def Retraction.onto (h : Extends H K) (p : Ty H V) : Retraction h V where
  back s := ⟨SortExpr.within H p.expr s.expr, SortExpr.formed_within h p.valid s.valid⟩
  natural s σ := Ty.ext (SortExpr.within_subst p.expr (fun x => (σ x).expr) s.valid)
  param _ := rfl

theorem Retraction.onto_new (h : Extends H K) (p : Ty H V) {c : String} (new : H c = none) {args : List (Ty K V)}
    (declared : K c = some args.length) : (onto h p).back (.con c args declared) = p :=
  Ty.ext (by simp only [onto, Ty.con, SortExpr.within, new, Option.isSome_none, Bool.false_eq_true, ↓reduceIte])

/-- So does every sort that is built by a new sort former, at any sorts for its parameters. -/
theorem Retraction.onto_isNew (h : Extends H K) (p : Ty H V) {s : Ty K U} (new : s.expr.isNew H = true)
    (σ : U → Ty K V) : (onto h p).back (s.subst σ) = p := by
  obtain ⟨expr, valid⟩ := s
  cases expr with
  | con c args =>
    have none : H c = none := Option.isNone_iff_eq_none.mp new
    exact Ty.ext (by simp only [onto, Ty.subst, SortExpr.subst, SortExpr.within, none, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte])
  | _ => cases new

variable {h : Extends H K} (r : Retraction h V) {cs : Schemes H Constructor} {ds : Schemes K Constructor}
  {f : Inclusion h cs ds}

/-- An operation that does not come from the small vocabulary is a declared one and none of the old ones. -/
theorem Retraction.operator_none : ∀ {o : Constructor.Operator ds V}, r.operator f o = none →
    ∃ i τ, o = .declared ⟨i, τ⟩ ∧ ∀ j, f.site j ≠ i
  | .declared ⟨i, τ⟩, missing => by
      refine ⟨i, τ, rfl, fun j found => ?_⟩
      have there : ∃ j, f.site j = i := ⟨j, found⟩
      simp only [operator, dite_eq_left there] at missing
      contradiction
  | .lambda _ _, missing | .multiLambda _ _ _, missing | .substitute _ _, missing | .collection _ _ _, missing => by
      simp only [operator] at missing
      contradiction

end Mettapedia.GSLT.LanguageDef.Parametric

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Fields SingleSort.decodeFields SingleSort.decode_encodeFields)
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns (substituteFields)
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.CommonABT (Translation lower Head)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt)
open SortInstantiation (arities)
open GuardedPremises (Facts Query)
open ParametricSource (ParameterTerms)
open RecordedProofs (tree treeAt tree_injective)
open FamilyFormation (Instances DerivesWith)

variable {H K : Sorts} {h : Extends H K} {V : Type}

/-! ## Terms -/

section Terms
variable {cs : Schemes H Constructor} {ds : Schemes K Constructor} (f : Inclusion h cs ds) (r : Retraction h V)
  (B' : Frame (Constructor.signature ds V)) (B : Frame (Constructor.signature cs V))

/-- What the names of a caller become. -/
abbrev NamesBack := ∀ n : B'.Names, Translation.Image (S := ParameterTerms ds B') (ParameterTerms cs B) r.back
  (.inr (.mk n) : (ParameterTerms ds B').Op (B'.arity n).2)

variable {B' B} (given : Replacements f r B) (names : NamesBack r B' B)

/-- What an operation becomes, when `x` is the operation from which it comes. -/
def operationBack {s : Ty K V} (o : Constructor.Operator ds V) (sorted : o.result = s) :
    (x : Option (Constructor.Operator cs V)) → r.operator f o = x →
      Translation.Image (S := ParameterTerms ds B') (ParameterTerms cs B) r.back
        (.inl ⟨o, sorted⟩ : (ParameterTerms ds B').Op s)
  | some o', found => .inl
      ⟨.inl ⟨o', (r.operator_result found).trans (congrArg r.back sorted)⟩, r.operator_arity found⟩
  | none, found => .inr (sorted ▸ given o found)

theorem operationBack_old {s : Ty K V} {o : Constructor.Operator ds V} {sorted : o.result = s}
    {o' : Constructor.Operator cs V} (found : r.operator f o = some o') :
    ∀ x (e : r.operator f o = x), operationBack (B' := B') f r given o sorted x e = .inl
      ⟨.inl ⟨o', (r.operator_result found).trans (congrArg r.back sorted)⟩, r.operator_arity found⟩ := by
  intro x e
  obtain rfl : x = some o' := e.symm.trans found
  rfl

/-- What an operation or a name becomes. -/
noncomputable def callerHead {s : Ty K V} : (o : (ParameterTerms ds B').Op s) →
    Translation.Image (S := ParameterTerms ds B') (ParameterTerms cs B) r.back o
  | .inl ⟨o, sorted⟩ => operationBack f r given o sorted _ rfl
  | .inr (.mk n) => names n

/-- **The way back for terms.** -/
noncomputable def callersBack : Translation (ParameterTerms ds B') (ParameterTerms cs B) :=
  Translation.partial r.back (callerHead f r given names)

theorem callersBack_operation {s : Ty K V} {o : Constructor.Operator ds V} {sorted : o.result = s}
    {o' : Constructor.Operator cs V} (found : r.operator f o = some o')
    (fields : Fields (Head (ParameterTerms ds B'))) :
    (callersBack f r given names).tree (.node ⟨s, .inl ⟨o, sorted⟩⟩ fields) =
      .node ⟨o'.result, .inl ⟨o', rfl⟩⟩ (Fields.map (callersBack f r given names).tree fields) :=
  (Translation.partial_node (operationBack_old f r given found _ rfl) fields).trans
    (congrArg (fun head => Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Term.node head _) (packed o' _ _))
end Terms

/-! ## Judgments -/

section Judgments
variable {cs : Schemes H Constructor} {ds : Schemes K Constructor}
  (f : Inclusion h (CollectionSplices.extend cs) (CollectionSplices.extend ds)) (r : Retraction h V)
  {B' : Frame (Constructor.signature (CollectionSplices.extend ds) V)}
  {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} (given : Replacements f r B)
  (names : NamesBack r B' B) (decl tests : Schemes H Relation)

/-- **Every judgment of a caller becomes a judgment of the small vocabulary.** -/
noncomputable def callerBack : Along (table (weakened h decl) (weakened h tests)) (table decl tests) B' B where
  terms := callersBack f r given names
  form := formBack r decl tests
  arity := arity_formBack r decl tests

variable {decl tests}

/-- **Every inference of the larger page, at the terms of a caller, is an inference of the page.** -/
theorem carries_callerBack (L : Page cs decl tests) :
    (callerBack f r given names decl tests).Carries (L.along f) L := by
  intro s Ω σ θ
  have around (t : Ty H (L.Parameters s)) : t.subst (r.back ∘ σ) = r.back ((t.weaken h).subst σ) := (r.natural t σ).symm
  obtain ⟨θ', values⟩ := exists_values (callersBack f r given names)
    (d := ((SortInstantiation.change (CollectionSplices.extend ds) (table (weakened h decl) (weakened h tests)) σ).frame
      (movedFrame f (L.frame s))).arity)
    (d' := ((SortInstantiation.change (CollectionSplices.extend cs) (table decl tests) (r.back ∘ σ)).frame
      (L.frame s)).arity)
    (fun n => Prod.ext
      (Eq.symm (List.map_map.trans (List.map_map.trans (List.map_congr_left fun t _ => (around t).symm)))) (around _)) θ
  have trees := treeAt_back f (both h decl tests) (callerBack f r given names decl tests) ⟨σ, θ⟩ ⟨r.back ∘ σ, θ'⟩
    (fun o => (form_moved r o σ).symm)
    (fun p fields => by
      obtain ⟨_, o, rfl⟩ := p
      refine (callersBack_operation f r given names (r.operator_moved f o σ) fields).trans ?_
      exact congrArg (fun head => Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Term.node head _)
        (packed (o.change (r.back ∘ σ)) _ _).symm)
    values
  have asks (bs hs) (j : JudgmentAt (arities (CollectionSplices.extend cs) (table decl tests) (L.Parameters s))
      (L.frame s) (bs ++ [])) :
      (callerBack f r given names decl tests).Asks (U := L.Parameters s) (U' := L.Parameters s)
        (A := movedFrame f (L.frame s)) (A' := L.frame s) ⟨σ, θ⟩ ⟨r.back ∘ σ, θ'⟩
        ⟨bs.map (Ty.weaken h), hs.map (carried f (both h decl tests) bs), carried f (both h decl tests) bs j⟩
        ⟨bs, hs, j⟩ := by
    refine ⟨?_, ?_, ?_⟩
    · refine Eq.symm (List.map_map.trans (List.map_map.trans (List.map_congr_left fun t _ => (around t).symm)))
    · refine Eq.symm (List.map_map.trans (List.map_congr_left fun k _ => ?_))
      change (callerBack f r given names decl tests).judgment (treeAt _ (bs.map (Ty.weaken h)).length _) =
        treeAt _ bs.length k
      rw [List.length_map]
      exact (trees _ _ _).symm
    · change treeAt _ bs.length j =
        (callerBack f r given names decl tests).judgment (treeAt _ (bs.map (Ty.weaken h)).length _)
      rw [List.length_map]
      exact trees _ _ _
  refine ⟨s, r.back ∘ σ, θ', trees 0 [] _, fun a mem => ?_, fun c mem => ?_⟩
  · exact ⟨_, List.mem_map_of_mem mem, asks a.binders a.hypotheses (plain a.judgment)⟩
  · exact ⟨_, List.mem_map_of_mem mem, asks c.binders c.hypotheses (tested c.judgment)⟩
end Judgments

/-! ## Lines -/

section Lines
variable {W : Type} {cs : Schemes H Constructor} {ds : Schemes K Constructor} {rs : Schemes H Relation}
  {ts : Schemes K Relation} {B : Frame (Constructor.signature cs V)} {B' : Frame (Constructor.signature ds W)}

/-- A substitution of every variable by itself changes no field. -/
theorem substituteFields_ids {A : Type} (fields : Fields A) : substituteFields .idx fields = fields :=
  (congrArg SingleSort.decodeFields (SortedSignatureIndexedABT.Term.Fields.parallelSubstitute_ids _)).trans
    (SingleSort.decode_encodeFields fields)

/-- A closed judgment has the same tree in every context. -/
theorem tree_everywhere (Γ : List (Ty H V)) (j : ClosedJudgment rs B) : tree (everywhere Γ j) = tree j := by
  refine Prod.ext rfl ?_
  refine (Mettapedia.OSLF.Binding.CommonABT.lowerArgs_rename (S := ParameterTerms cs B) _ id
    (fun _ (v : Var [] _) => nomatch v) j.arguments).trans ?_
  exact substituteFields_ids _

/-- **The translation takes every line of `A` to a line of `A'`.** -/
def Along.CarriesLines (φ : Along rs ts B B') (A : ClosedJudgment rs B → Prop) (A' : ClosedJudgment ts B' → Prop) :
    Prop := ∀ j, A j → ∃ j', A' j' ∧ tree j' = φ.judgment (tree j)
end Lines

section Back
variable {W : Type} {cs : Schemes H Constructor} {ds : Schemes K Constructor} {decl tests : Schemes H Relation}
  {decl' tests' : Schemes K Relation} {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)}
  {B' : Frame (Constructor.signature (CollectionSplices.extend ds) W)}

theorem Along.lines_pulled {φ : Along (table decl tests) (table decl' tests') B B'}
    {A : ClosedJudgment (table decl tests) B → Prop} {A' : ClosedJudgment (table decl' tests') B' → Prop}
    (carries : φ.CarriesLines A A') (D : Query (table decl' tests') B' → Prop) (holds : (Lines A').Holds D) :
    (Lines A).Holds (φ.pulled D) := by
  rintro _ _ @⟨Γ, hs, j, line⟩ _ ⟨Γ', hs', k⟩ ⟨scope, _, conclusion⟩
  dsimp only at scope conclusion
  subst scope
  obtain ⟨j', there, same⟩ := carries j line
  obtain rfl : everywhere _ j' = k := tree_injective (by rw [tree_everywhere, same, conclusion, tree_everywhere])
  exact holds _ _ (.line hs' there) fun _ none => (List.not_mem_nil none).elim
end Back

/-! ## The theorem -/

section Theorem
variable [DecidableEq V] {cs : Schemes H Constructor} {ds : Schemes K Constructor}
  (f : Inclusion h (CollectionSplices.extend cs) (CollectionSplices.extend ds)) (r : Retraction h V)
  {B' : Frame (Constructor.signature (CollectionSplices.extend ds) V)}
  {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} (given : Replacements f r B)
  (names : NamesBack r B' B) {decl tests : Schemes H Relation}

/-- **What a caller derives in the larger vocabulary goes back to the page**, with its lines and with the further
inferences for tests. -/
theorem Page.derivesWith_back (L : Page cs decl tests) {E' : Laws (weakened h tests) B'} {E : Laws tests B}
    (laws : (callerBack f r given names decl tests).CarriesLaws E' E)
    {A' : ClosedJudgment (table (weakened h decl) (weakened h tests)) B' → Prop}
    {A : ClosedJudgment (table decl tests) B → Prop}
    (lines : (callerBack f r given names decl tests).CarriesLines A' A) {C' : GuardedPremises.Interpretation B'}
    {C : GuardedPremises.Interpretation B} {q' : Query (table (weakened h decl) (weakened h tests)) B'}
    {q : Query (table decl tests) B} (image : (callerBack f r given names decl tests).Image q' q)
    (derived : DerivesWith (L.along f).logic B' C' (E'.instances (weakened h decl) ⊔ Lines A') q') :
    DerivesWith L.logic B C (E.instances decl ⊔ Lines A) q := by
  refine Along.derivesWith_along (carries_callerBack f r given names L) (fun D holds => ?_) image derived
  obtain ⟨first, second⟩ := (Instances.holds_sup _ _ _).mp holds
  exact (Instances.holds_sup _ _ _).mpr ⟨Along.holds_pulled laws D first, Along.lines_pulled lines D second⟩

omit [DecidableEq V] in
/-- Equality goes back. -/
theorem equality_back : (callerBack f r given names decl (claims H)).CarriesLaws (equality (cs := ds)) equality :=
  Along.equality_along (φ := callerBack f r given names decl (claims H)) (fun _ _ => rfl)
    (Translation.partial_uniform _ _)
end Theorem

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
