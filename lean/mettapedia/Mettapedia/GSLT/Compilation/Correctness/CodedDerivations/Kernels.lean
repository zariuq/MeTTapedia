module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Introducing

/-!
# Texts that compute in a logic with equations

A logic is a text whose claims are equations, and a second text imports it and adds judgments that compute. This file
collects what such a pair needs in numbers, whatever the logic is.

* `Embedding.beginning`: a text that begins with the declarations of another one imports it.
* `found`: the inferences of a text as the reader finds them.
* `equationLaws`: reflexivity, symmetry, transitivity and the congruences, as entries of the table.
* `Kernel`: the second text is a kernel for the logic. Its inferences have derivations in numbers from the inferences of
  the logic, the laws of equality, the definitions of the further judgments, and further inferences if there are any.
  `Kernel.of_tests` says which tests of written values are enough for this.
-/

@[expose] public section

set_option autoImplicit false

/-! ## A text that begins with another one -/

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricImports

open Mettapedia.GSLT.LanguageDef.Parametric
open ParametricDecode (Hypothesis)

variable {A B : Type} (f : A → B)

mutual
/-- `moveHypothesis` by recursion on the premise, so that the kernel can compute with it. -/
def premiseMoved : Hypothesis A → Hypothesis B
  | .call c => .call c
  | .fresh x a body => .fresh x (f a) (premisesMoved body)
  | .assuming c body => .assuming c (premisesMoved body)
  | .proving c bs ends l r => .proving c (bs.map f) (ends.map (Prod.map f f)) l r
  | .absent x t => .absent x t
  | .each c x p => .each c x (premiseMoved p)

def premisesMoved : List (Hypothesis A) → List (Hypothesis B)
  | [] => []
  | p :: ps => premiseMoved p :: premisesMoved ps
end

mutual
theorem moveHypothesis_eq : ∀ p, moveHypothesis f p = premiseMoved f p
  | .call c => by rw [moveHypothesis, premiseMoved]
  | .fresh x a body => by rw [moveHypothesis, premiseMoved, moveHypotheses_eq body]
  | .assuming c body => by rw [moveHypothesis, premiseMoved, moveHypotheses_eq body]
  | .proving c bs ends l r => by rw [moveHypothesis, premiseMoved]
  | .absent x t => by rw [moveHypothesis, premiseMoved]
  | .each c x p => by rw [moveHypothesis, premiseMoved, moveHypothesis_eq p]

theorem moveHypotheses_eq : ∀ ps : List (Hypothesis A), ps.map (moveHypothesis f) = premisesMoved f ps
  | [] => by rw [List.map_nil, premisesMoved]
  | p :: ps => by rw [List.map_cons, premisesMoved, moveHypothesis_eq p, moveHypotheses_eq ps]
end

/-- `moveRule` in the same way. -/
def ruleMoved (r : ParametricDecode.Rule A) : ParametricDecode.Rule B :=
  ⟨r.label, r.context.map (Prod.map id f), premisesMoved f r.hypotheses, r.goal,
   r.instances.map (fun x => ⟨x.head, x.occurrence, x.arguments.map f⟩), r.bindings, r.remainders⟩

theorem moveRule_eq (r : ParametricDecode.Rule A) : moveRule f r = ruleMoved f r := by
  rw [moveRule, ruleMoved, moveHypotheses_eq]

theorem weaken_moveRule {H K : Sorts} (h : Extends H K) (r : Scheme H ParametricDecode.Rule) :
    Scheme.weaken h moveRule r = Scheme.weaken h ruleMoved r := by
  obtain ⟨names, distinct, body⟩ := r
  exact congrArg (Scheme.mk names distinct) (moveRule_eq _ body)

end Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricImports

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyImports

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open ParametricDecode (Declarations)

/-- The declarations of a list that begins with those of another one. -/
def starting {A B : Type} (f : A → B) {xs : List A} {ys : List B} (same : ys.take xs.length = xs.map f) :
    Positions f xs ys where
  map i := ⟨i.val, by
    have count := congrArg List.length same
    rw [List.length_take, List.length_map] at count
    have := i.isLt
    omega⟩
  injective i j equal := Fin.ext (Fin.mk.inj equal)
  entry i := by
    have there : (xs.map f)[i.val]? = some (f (xs.get i)) := by
      rw [List.getElem?_map, List.getElem?_eq_getElem i.isLt]
      rfl
    rw [← same, List.getElem?_take_of_lt i.isLt] at there
    exact (List.getElem?_eq_some_iff.mp there).2

/-- **A text that begins with the operations, judgments and inferences of another one imports it.** -/
def Embedding.beginning {H K : Sorts} {h : Extends H K} {d : Declarations H} {k : Declarations K}
    (operations : k.constructors.take d.constructors.length = d.constructors.map (Scheme.weaken h Constructor.map))
    (judgments : k.judgments.take d.judgments.length = d.judgments.map (Scheme.weaken h ParametricImports.moveJudgment))
    (rules : k.rules.take d.rules.length = d.rules.map (Scheme.weaken h ParametricImports.ruleMoved)) :
    Embedding h d k where
  terms :=
    let places := starting (Scheme.weaken h Constructor.map) operations
    { site := places.map, injective := places.injective, entry := places.entry }
  heads := starting _ judgments
  rules := starting _ (rules.trans (List.map_congr_left fun r _ => (ParametricImports.weaken_moveRule h r).symm))

end Mettapedia.GSLT.Compilation.Correctness.FamilyImports

/-! ## The inferences that a reader finds -/

namespace Mettapedia.GSLT.Compilation.Correctness.CodedDerivations

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation (Reading readings DerivesWith Instances)
open FamilyImports (Embedding)
open GuardedPremises (Query)
open ParametricDecode (Declarations)

/-- The inferences of a text as the reader finds them, or none if it is refused. -/
def found {H : Sorts} (d : Declarations H) : List (Reading d) := (readings d).toOption.getD []

theorem readings_found {H : Sorts} {d : Declarations H} (accepted : (readings d).isOk = true) :
    readings d = .ok (found d) := by
  unfold found
  match readings d, accepted with
  | .ok _, _ => rfl

/-! ## Equality in the table -/

section Tables
variable {H K : Sorts} {h : Extends H K} {d : Declarations H} {k : Declarations K} (F : FormerPlaces K)
  (E : Embedding h d k)

/-- The laws of equality for the operations of a text. -/
abbrev equationsOf (k : Declarations K) : LawSchemes (.ofList k.constructors) (claims K) :=
  equalitySchemes (.ofList k.constructors)

/-- Reflexivity, symmetry, transitivity and the congruence of every declared operation. -/
def equationForms (k : Declarations K) : List (EqualityForm (.ofList k.constructors)) :=
  [.refl, .symm, .trans] ++ (List.finRange k.constructors.length).map fun i => .congr (.declared (.inl i))

/-- The laws of equality in numbers. -/
def equationLaws (forms : List (EqualityForm (.ofList k.constructors)) := equationForms k) : List InferenceCode :=
  forms.map fun x => codeLaw F E (equationsOf k) x (.parameters x.names) (.sides x)

/-- **The table**: the inferences of the logic, the laws of equality, the inferences `extra` and the definitions
`defs`. -/
def kernelTable (defs : List (Scheme K ParametricDecode.Rule)) (extra : List (Scheme K ParametricDecode.Rule) := [])
    (forms : List (EqualityForm (.ofList k.constructors)) := equationForms k) : DefinitionCode :=
  computingTable F E (found d) (equationLaws F E forms) (found (withRules k extra)) (found (withRules k defs))

variable {F E} in
/-- The table without laws of equality, for inferences that are known in numbers. -/
theorem kernelTable_of_codes {defs extra : List (Scheme K ParametricDecode.Rule)} {old further new : List InferenceCode}
    (logic : (found d).map (codeLogic F E) = old) (others : (found (withRules k extra)).map (codeProved F) = further)
    (definitions : (found (withRules k defs)).map (codeProved F) = new) :
    kernelTable F E defs extra [] = tableOf (provedNumbers F k.constructors k.judgments) (old ++ further) new := by
  subst logic others definitions
  exact congrArg (tableOf _ · _) (congrArg (· ++ _) (List.append_nil _))

/-- An inference of the computing text as a clause that is to be derived. -/
def clauseOf (r : Reading k) : InferenceCode := codeProved (d := k) (js := k.judgments) (is := k.rules) F r

/-- **The inferences `rules` of the text `k` compute in the logic `d`.** The inferences `defs` define the further
judgments of the text, at the given levels, and each of the `rules` has a derivation in numbers from the table `T`. The
inferences `extra` of the table are no definitions: they have to be proved for every set in which the kernel is used.
If nothing is said about the last three parameters, there are none of these, the `rules` are all inferences of the text,
and the table has the laws of equality for all operations. All conditions can be computed. -/
structure Kernel (levels : List Nat) (defs : List (Scheme K ParametricDecode.Rule)) (T : DefinitionCode)
    (extra : List (Scheme K ParametricDecode.Rule) := []) (rules : List (Scheme K ParametricDecode.Rule) := k.rules)
    (forms : List (EqualityForm (.ofList k.constructors)) := equationForms k) : Prop where
  logic_accepted : (readings d).isOk = true
  defines : Introducing F E levels (found (withRules k defs))
  extra_accepted : (readings (withRules k extra)).isOk = true
  table_eq : kernelTable F E defs extra forms = T
  accepted : (readings (withRules k rules)).isOk = true
  derived : ∀ r ∈ found (withRules k rules), ∃ p,
    derivesClause T (codeProved (d := k) (js := k.judgments) (is := rules) F r) p = true

variable {F E} in
/-- Other inferences with derivations from the same table compute in the logic as well. -/
theorem Kernel.change {levels : List Nat} {defs extra rules rules' : List (Scheme K ParametricDecode.Rule)}
    {T : DefinitionCode} {forms : List (EqualityForm (.ofList k.constructors))}
    (kernel : Kernel F E levels defs T extra rules forms) (accepted : (readings (withRules k rules')).isOk = true)
    (derived : ∀ r ∈ found (withRules k rules'), ∃ p,
      derivesClause T (codeProved (d := k) (js := k.judgments) (is := rules') F r) p = true) :
    Kernel F E levels defs T extra rules' forms :=
  { kernel with accepted := accepted, derived := derived }

/-- The conditions as tests of written values. `clauses` are the inferences of `k` in numbers. -/
theorem Kernel.of_tests {levels : List Nat} {defs : List (Scheme K ParametricDecode.Rule)} {T : DefinitionCode}
    {clauses : List InferenceCode} {derivations : List Derivation} (logic_accepted : (readings d).isOk = true)
    (table_eq : kernelTable F E defs = T) (accepted : (readings k).isOk = true)
    (defs_accepted : (readings (withRules k defs)).isOk = true)
    (old_levels : ∀ i, levels[(E.heads.map i).val]?.getD 0 = 0) (no_more : levels.length ≤ k.judgments.length)
    (all_settled : (found (withRules k defs)).all settled = true)
    (all_stratified : (T.inferences.drop T.definitions).all (·.stratified levels) = true)
    (all_apart : allApart ((T.inferences.drop T.definitions).map (·.conclusion)) = true)
    (clauses_eq : (found k).map (clauseOf F) = clauses) (all_derived : allDerived T clauses derivations = true) :
    Kernel F E levels defs T := by
  have codes : (found (withRules k defs)).map (codeProved F) = T.inferences.drop T.definitions :=
    (List.drop_left' rfl).symm.trans (congrArg (fun T : DefinitionCode => T.inferences.drop T.definitions) table_eq)
  refine ⟨logic_accepted, ⟨readings_found defs_accepted, old_levels, no_more, List.all_eq_true.mp all_settled,
    fun r mem => List.all_eq_true.mp all_stratified _ (codes ▸ List.mem_map_of_mem mem), ?_⟩, rfl, table_eq, accepted,
    fun r mem => derived_of_allDerived all_derived _ (clauses_eq ▸ List.mem_map_of_mem mem)⟩
  rw [← codes, List.map_map] at all_apart
  exact all_apart
end Tables

/-- The laws of equality for operations are laws of equality. -/
theorem equality_of_operations {K : Sorts} {k : Declarations K} {V : Type} {B : Frame (ParametricSource.objects k V)}
    {Γ ps j} (law : (equationsOf k).laws B Γ ps j) : equality Γ ps j := by
  rw [show (equationsOf k).laws B = operationEquality from equalitySchemes_laws] at law
  rcases law with (t | ⟨l, r⟩ | ⟨l, m, r⟩ | ⟨o, xs, ys⟩)
  · exact .refl t
  · exact .symm l r
  · exact .trans l m r
  · exact .congr (cs := .ofList k.constructors) (B := B)
      (.inl o : (ParametricSource.ParameterTerms (CollectionSplices.extend (.ofList k.constructors)) B).Op _) xs ys

end Mettapedia.GSLT.Compilation.Correctness.CodedDerivations
