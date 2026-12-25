module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.DefinitionTests
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.ComputingPages
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.CheckedPages
public import Mettapedia.GSLT.Compilation.Correctness.FamilyImports

/-!
# The inferences of a text in numbers

The sort formers, operations and judgments of a text get their places in its lists as numbers (`provedNumbers`). The
claims about computation stand behind the judgments, because here a claim is a judgment with derivations.

* `codeProved`: an inference of a text in numbers. `single` is the page with this one inference. In this form it is read
  and turned into numbers, without its position in the text.
* `codeLogic`, `codeLaw`: the inferences of a text that is imported, and the laws of its claims, in numbers of the
  longer text.
* `tableOf`: a table in numbers with inferences of two pages, of which the second one consists of definitions
  (`coded_tableOf`).
* `settled`: whether the conclusion of an inference determines all its sort parameters and unknowns (`settled_site`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open ParametricDecode (Declarations)
open FamilyFormation

/-! ## Readings and their places -/

namespace FamilyFormation
variable {H : Sorts} {d : Declarations H}

/-- A site stands at the place of its reading. -/
theorem reading_at {rs : List (Reading d)} (read : readings d = .ok rs) (s : Site d) :
    rs[s.position.val]? = some s.reading := by
  have all := List.forall₂_iff_get.mp (List.mapM_eq_ok_iff_forall₂.mp read)
  have inside : s.position.val < (List.finRange d.rules.length).length := by simp
  have found := all.2 s.position.val inside (all.1 ▸ inside)
  simp only [List.get_eq_getElem, List.getElem_finRange, Fin.cast_mk, Fin.eta] at found
  exact (List.getElem?_eq_getElem (all.1 ▸ inside)).trans (congrArg some (reading_site s found).symm)

/-- **At every place of a text stands one site.** -/
theorem site_unique {rs : List (Reading d)} (read : readings d = .ok rs) {s t : Site d}
    (same : s.position = t.position) : s = t := by
  have all := List.forall₂_iff_get.mp (List.mapM_eq_ok_iff_forall₂.mp read)
  have inside : s.position.val < (List.finRange d.rules.length).length := by simp
  have found := all.2 s.position.val inside (all.1 ▸ inside)
  simp only [List.get_eq_getElem, List.getElem_finRange, Fin.cast_mk, Fin.eta] at found
  obtain ⟨i, ts, body, checked⟩ := s
  obtain ⟨_, us, body', checked'⟩ := t
  obtain rfl : i = _ := same
  obtain ⟨⟨p, hp, solved⟩, _⟩ := (validate_iff d i ts body).mp checked
  obtain ⟨⟨p', hp', solved'⟩, _⟩ := (validate_iff d i us body').mp checked'
  obtain rfl := Except.ok.inj (hp.symm.trans hp')
  simp only [FamilyFormation.reading, hp, bind, Except.bind] at found
  cases proposed : ParametricSource.choices p with
  | error msg => rw [proposed] at found; contradiction
  | ok args =>
    obtain rfl := (proposal_eq proposed solved).symm.trans (proposal_eq proposed solved')
    obtain rfl := Except.ok.inj (checked.symm.trans checked')
    rfl

/-- The sort parameters of an inference have different names. -/
theorem names_distinct {rs : List (Reading d)} (read : readings d = .ok rs) {r : Reading d} (mem : r ∈ rs) :
    r.names.Nodup := by
  obtain ⟨s, rfl⟩ := (JudgmentsWithProofs.reading_mem read r).mp mem
  exact (d.rules.get s.position).distinct
end FamilyFormation

namespace CodedDerivations

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt)
open SortInstantiation (arities)
open ParametricImports (moveJudgment)
open FamilyImports (Embedding)
open ParametricSource (objects frame constructors Condition)
open SuppliedJudgments
open JudgmentsWithProofs

/-! ## Names as numbers -/

section Names
variable {families : List ParametricDecode.Family}

theorem head_at (distinct : (families.map (·.head.name)).Nodup) {i : Nat} {f : ParametricDecode.Family}
    (there : families[i]? = some f) : families.find? (·.head.name == f.head.name) = some f ∧
      families.findIdx (·.head.name == f.head.name) = i := by
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp there
  have apart (j : Nat) (before : j < i) : (families[j].head.name == families[i].head.name) = false := by
    refine beq_eq_false_iff_ne.mpr fun same => Nat.ne_of_lt before ?_
    refine (distinct.getElem_inj_iff (hi := by rw [List.length_map]; omega) (hj := by rwa [List.length_map])).mp ?_
    rw [List.getElem_map, List.getElem_map, same]
  exact ⟨List.find?_eq_some_iff_getElem.mpr ⟨beq_self_eq_true _, i, inside, rfl, fun j before => by
    rw [apart j before]; rfl⟩, (List.findIdx_eq inside).mpr ⟨beq_self_eq_true _, apart⟩⟩

theorem exists_family {name : String} {n : Nat} (declared : ParametricDecode.heads families name = some n) :
    ∃ (i : Nat) (f : ParametricDecode.Family), families[i]? = some f ∧ f.head.name = name ∧ f.names.length = n := by
  obtain ⟨f, found, count⟩ := Option.map_eq_some_iff.mp declared
  obtain ⟨same, i, inside, here, _⟩ := List.find?_eq_some_iff_getElem.mp found
  exact ⟨i, f, List.getElem?_eq_some_iff.mpr ⟨inside, here⟩, beq_iff_eq.mp same, count⟩

/-- The sort formers of a text in their order. -/
def FormerPlaces.heads (distinct : (families.map (·.head.name)).Nodup) :
    FormerPlaces (ParametricDecode.heads families) where
  arities := families.map (·.names.length)
  number name := families.findIdx (·.head.name == name)
  found name n declared := by
    obtain ⟨i, f, there, rfl, rfl⟩ := exists_family declared
    rw [(head_at distinct there).2, List.getElem?_map, there]
    rfl
  exact i n there := by
    obtain ⟨f, place, rfl⟩ := Option.map_eq_some_iff.mp (List.getElem?_map.symm.trans there)
    exact ⟨f.head.name, by rw [ParametricDecode.heads, (head_at distinct place).1]; rfl, (head_at distinct place).2⟩
  injective a b n m declared declared' same := by
    obtain ⟨i, f, there, rfl, _⟩ := exists_family declared
    obtain ⟨i', f', there', rfl, _⟩ := exists_family declared'
    rw [(head_at distinct there).2, (head_at distinct there').2] at same
    subst same
    rw [Option.some.inj (there.symm.trans there')]
end Names

/-- The claims about computation in numbers. -/
def claimNumber : Judgments.Claim → Nat
  | .holds .equation => 0
  | .holds .step => 1
  | .path => 2
  | .apart => 3

theorem claimNumber_injective : Function.Injective claimNumber := by
  rintro (⟨_ | _⟩ | _ | _) (⟨_ | _⟩ | _ | _) same <;> first | rfl | cases same

/-! ## The parts of an inference -/

/-- The operations and judgments of a text with other inferences. -/
abbrev withRules {K : Sorts} (k : Declarations K) (rules : List (Scheme K ParametricDecode.Rule)) : Declarations K :=
  ⟨k.constructors, k.judgments, rules⟩

section Parts
variable {H : Sorts} {d : Declarations H} {js : List (Scheme H ParametricDecode.Judgment)}
  {is : List (Scheme H ParametricDecode.Rule)}

/-- The unknowns of an inference of a text. -/
abbrev unknowns (r : Reading (⟨d.constructors, js, is⟩ : Declarations H)) : Frame (objects d (Parameter r.names)) :=
  (frame r.scope :)

set_option smartUnfolding false in
/-- The premises of an inference of a text. -/
abbrev premisesOf (r : Reading (⟨d.constructors, js, is⟩ : Declarations H)) :
    List (Condition (constructors d) (table (declared js) (claims H)) (unknowns r) []) := r.body.1

set_option smartUnfolding false in
/-- The conclusion of an inference of a text. -/
abbrev conclusionOf (r : Reading (⟨d.constructors, js, is⟩ : Declarations H)) :
    JudgmentAt (arities (constructors d) (table (declared js) (claims H)) (Parameter r.names)) (unknowns r) [] :=
  r.body.2

set_option smartUnfolding false in
/-- **Whether the conclusion of an inference determines all its sort parameters and unknowns.** -/
def settled (r : Reading (⟨d.constructors, js, is⟩ : Declarations H)) : Bool :=
  (r.names.attach.all fun x => decide (x ∈ (RecordedProofs.determined 0 (conclusionOf r)).sorts)) &&
    (List.finRange r.scope.context.length).all fun n =>
      decide (n ∈ (RecordedProofs.determined (A := unknowns r) 0 (conclusionOf r)).terms)

theorem mem_of_all {A : Type} {xs ys : List A} {inside : ∀ x, Decidable (x ∈ ys)}
    (all : (xs.all fun x => @decide (x ∈ ys) (inside x)) = true) {x : A} (mem : x ∈ xs) : x ∈ ys :=
  of_decide_eq_true (List.all_eq_true.mp all x mem)

set_option smartUnfolding false in
/-- The test is right. -/
theorem settled_site {s : Site (⟨d.constructors, js, is⟩ : Declarations H)} (passes : settled s.reading = true) :
    (pageOf (⟨d.constructors, js, is⟩ : Declarations H)).Settled s := by
  obtain ⟨sorts, terms⟩ := Bool.and_eq_true_iff.mp passes
  refine ⟨fun u => ?_, fun n => ?_⟩
  · have here := mem_of_all sorts (List.mem_attach _ u)
    exact here
  · have here := mem_of_all terms (List.mem_finRange n)
    exact here
end Parts

/-! ## Two pages in one table -/

section Pages
variable {H : Sorts} {cs : Schemes H Constructor} {decl tests : Schemes H Relation} (N : Numbers H cs decl tests)

/-- **`c` is an inference of the page `P` in numbers**, and it tests nothing. -/
def InPage (P : Page cs decl tests) (c : InferenceCode) : Prop :=
  ∃ (s : P.Site) (Y : Listed (P.Parameters s)) (L : Listed (P.frame s).Names),
    codeInference N Y L (P.asks s) (P.conclusion s) = c ∧ P.checks s = []

/-- **A table in numbers**, with the inferences `old` and the definitions `new`. -/
def tableOf (old new : List InferenceCode) : DefinitionCode where
  formers := N.formers.arities
  operations := N.operations.all.map (codeOperation N)
  inferences := old ++ new
  definitions := old.length

variable {N}

theorem coded_tableOf {P Q : Page cs decl tests} {old new : List InferenceCode} (first : ∀ c ∈ old, InPage N P c)
    (second : ∀ c ∈ new, InPage N Q c) : Coded N (P.withInferences Q) newOnes (tableOf N old new) where
  formers := rfl
  operations i o there := by
    obtain ⟨s, place, same⟩ := Option.map_eq_some_iff.mp (List.getElem?_map.symm.trans there)
    exact ⟨s, N.operations.once i s place, same⟩
  inferences i c there := by
    rcases Nat.lt_or_ge i old.length with before | after
    · have inside := List.mem_of_getElem? ((List.getElem?_append_left before).symm.trans there)
      obtain ⟨s, Y, L, same, none⟩ := first c inside
      exact ⟨.inl s, Y, L, same, none, fun later => (Nat.not_lt_of_le later before).elim⟩
    · have inside := List.mem_of_getElem? ((List.getElem?_append_right after).symm.trans there)
      obtain ⟨s, Y, L, same, none⟩ := second c inside
      exact ⟨.inr s, Y, L, same, none, fun _ => trivial⟩
end Pages

/-! ## Lists of unknowns -/

/-- Two lists, one behind the other. -/
def Listed.sum {A B : Type} (X : Listed A) (Y : Listed B) : Listed (A ⊕ B) where
  all := X.all.map .inl ++ Y.all.map .inr
  number := Sum.elim X.number fun b => X.all.length + Y.number b
  found
    | .inl a => by
        have inside := (List.getElem?_eq_some_iff.mp (X.found a)).1
        rw [Sum.elim_inl, List.getElem?_append_left (by rwa [List.length_map]), List.getElem?_map, X.found]
        rfl
    | .inr b => by
        rw [Sum.elim_inr, List.getElem?_append_right (by rw [List.length_map]; exact Nat.le_add_right _ _),
          List.length_map, Nat.add_sub_cancel_left, List.getElem?_map, Y.found]
        rfl

/-- The unknowns of an inference of equality in their order. -/
def Listed.sides {K : Sorts} {cs : Schemes K Constructor} : (e : EqualityForm cs) → Listed e.frame.Names
  | .refl => (Places.fin 1).toListed
  | .symm => (Places.fin 2).toListed
  | .trans => (Places.fin 3).toListed
  | .congr x => (Places.fin x.operator.arity.length).toListed.sum (Places.fin x.operator.arity.length).toListed

/-! ## Judgments and claims together -/

section Texts
variable {K : Sorts} (F : FormerPlaces K)

/-- **Numbers for a text on whose page everything is proved.** The claims about computation stand behind the
judgments. -/
def provedNumbers (cs : List (Scheme K Constructor)) (js : List (Scheme K ParametricDecode.Judgment)) :
    Numbers K (.ofList cs) (table (declared js) (claims K)) (nothing K) where
  formers := F
  operations := Places.fin cs.length
  judgment := Sum.elim Fin.val fun c => js.length + claimNumber c
  judgment_injective := by
    rintro (i | c) (k | c') same
    · exact congrArg Sum.inl (Fin.ext same)
    · exact absurd i.isLt (by have same : i.val = js.length + claimNumber c' := same; omega)
    · exact absurd k.isLt (by have same : js.length + claimNumber c = k.val := same; omega)
    · exact congrArg Sum.inr (claimNumber_injective (Nat.add_left_cancel same))
  test := fun e => nomatch e
  test_injective := fun e => nomatch e

section Reading
variable {d : Declarations K} {js : List (Scheme K ParametricDecode.Judgment)}
  {is : List (Scheme K ParametricDecode.Rule)}

set_option smartUnfolding false in
/-- **The page with one inference of a text.** -/
def single (r : Reading (⟨d.constructors, js, is⟩ : Declarations K)) :
    Page (.ofList d.constructors) (declared js) (claims K) where
  Site := Unit
  Parameters _ := Parameter r.names
  frame _ := unknowns r
  asks _ := (premisesOf r).filterMap askOf
  checks _ := (premisesOf r).filterMap checkOf
  conclusion _ := conclusionOf r

set_option smartUnfolding false in
/-- An inference of a text in numbers. Its tests stand among its premises. -/
def codeProved (r : Reading (⟨d.constructors, js, is⟩ : Declarations K)) : InferenceCode :=
  codeInference (provedNumbers F d.constructors js) (.parameters r.names) (Places.fin r.scope.context.length).toListed
    ((single r).proving.asks ()) ((single r).proving.conclusion ())

set_option smartUnfolding false in
theorem codeProved_site (s : Site (⟨d.constructors, js, is⟩ : Declarations K)) :
    codeInference (provedNumbers F d.constructors js) (.parameters s.reading.names)
      (Places.fin s.reading.scope.context.length).toListed
        ((pageOf (⟨d.constructors, js, is⟩ : Declarations K)).proving.asks s)
          ((pageOf (⟨d.constructors, js, is⟩ : Declarations K)).proving.conclusion s) = codeProved F s.reading := rfl

/-- The inferences of a text are inferences of its page. -/
theorem inPage_text {rs : List (Reading (⟨d.constructors, js, is⟩ : Declarations K))}
    (read : readings (⟨d.constructors, js, is⟩ : Declarations K) = .ok rs) :
    ∀ c ∈ rs.map (codeProved F), InPage (provedNumbers F d.constructors js)
      (pageOf (⟨d.constructors, js, is⟩ : Declarations K)).proving c := by
  intro c mem
  obtain ⟨r, inside, rfl⟩ := List.mem_map.mp mem
  obtain ⟨s, rfl⟩ := (reading_mem read r).mp inside
  exact ⟨s, .parameters s.reading.names, (Places.fin s.reading.scope.context.length).toListed, codeProved_site F s, rfl⟩
end Reading

/-! ## A text that is imported -/

section Imported
variable {H : Sorts} {h : Extends H K} {d : Declarations H} {k : Declarations K} (E : Embedding h d k)

/-- **The judgments of an imported text** among those of the longer one. -/
def _root_.Mettapedia.GSLT.Compilation.Correctness.FamilyImports.Embedding.declared :
    TableMap (CollectionSplices.extend (.ofList k.constructors))
      (weakened h (declared d.judgments)) (declared k.judgments) :=
  .along E.heads.map fun i => congrArg (fun s : Scheme K ParametricDecode.Judgment =>
    (⟨s.names, s.distinct, s.body.form⟩ : Scheme K Relation)) (E.heads.entry i)

/-- **The page of the imported text**, with its judgments in the longer vocabulary. -/
abbrev _root_.Mettapedia.GSLT.Compilation.Correctness.FamilyImports.Embedding.logic :
    Page (.ofList k.constructors) (weakened h (declared d.judgments)) (claims K) :=
  (pageOf d).along E.withSplices

set_option smartUnfolding false in
/-- An inference of the imported text in numbers of the longer one. -/
def codeLogic (r : Reading d) : InferenceCode :=
  codeInference (provedNumbers F k.constructors k.judgments) (.parameters r.names)
    (Places.fin r.scope.context.length).toListed
    ((((single (js := d.judgments) (is := d.rules) r).along E.withSplices).proving.within
      (tests := nothing K) (ts := table (declared k.judgments) (claims K)) (E.declared.withTests (claims K))).asks ())
    ((((single (js := d.judgments) (is := d.rules) r).along E.withSplices).proving.within
      (tests := nothing K) (ts := table (declared k.judgments) (claims K))
        (E.declared.withTests (claims K))).conclusion ())

variable (X : LawSchemes (.ofList k.constructors) (claims K))

/-- A law of the claims in numbers. -/
def codeLaw (x : X.Site) (Y : Listed (X.Parameters x)) (L : Listed (X.frame x).Names) : InferenceCode :=
  codeInference (provedNumbers F k.constructors k.judgments) Y L
    (((E.logic.recording X).within (tests := nothing K) (ts := table (declared k.judgments) (claims K))
      (E.declared.withTests (claims K))).asks (.inr x))
    (((E.logic.recording X).within (tests := nothing K) (ts := table (declared k.judgments) (claims K))
      (E.declared.withTests (claims K))).conclusion (.inr x))

set_option smartUnfolding false in
/-- The inferences of the logic are inferences of the page of the logic. -/
theorem inPage_logic {rs : List (Reading d)} (read : readings d = .ok rs) :
    ∀ c ∈ rs.map (codeLogic F E), InPage (provedNumbers F k.constructors k.judgments)
      ((E.logic.recording X).within (tests := nothing K) (E.declared.withTests (claims K))) c := by
  intro c mem
  obtain ⟨r, inside, rfl⟩ := List.mem_map.mp mem
  obtain ⟨s, rfl⟩ := (reading_mem read r).mp inside
  exact ⟨.inl s, .parameters s.reading.names, (Places.fin s.reading.scope.context.length).toListed, rfl, rfl⟩
end Imported
end Texts
end CodedDerivations

end Mettapedia.GSLT.Compilation.Correctness
