module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.SubstitutionAndCut
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.EqualitySchemes

/-!
# Pages about trees

Many pages speak only of trees: their inferences have no binders, no hypotheses and no sorts to choose. A tree has a
head and any number of parts. Such an inference is written with the trees `make f ts` and the unknowns `un x`, and its
judgments are `say j ts`.

What a page of such inferences derives (`Derivable`) is what can be made by them with trees for the unknowns
(`derivable_iff`, `Derived`). Its translated program evaluates exactly this (`execution_iff`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.PagesAboutTrees

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.OSLF.Binding.ContextualFamily.OpenAssignment (act actArgs actArgs_cast)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt)
open SortInstantiation (arities change)
open GuardedPremises (Query Facts unit liftCaller)
open ParametricSource (ParameterTerms)
open SuppliedJudgments
open FamilyFormation (Instances programWith executionWith_iff)
open Mettapedia.GSLT.Compilation.Hosting.Premises (CallReturn.Evaluation)

/-! ## Trees and judgments about them -/

/-- The only sort is that of trees. -/
def sorts : Sorts := fun name => if name = "Tree" then some 0 else none

abbrev Trees (V : Type) : Ty sorts V := .con "Tree" [] (show sorts "Tree" = some 0 by decide)

abbrev part : LanguageDef.Parametric.Field (Ty sorts (Parameter [])) := ⟨"", [], Trees _⟩

/-- Every head can have any number of parts. -/
def operations (F : Type) : Schemes sorts Constructor where
  Site := F × Nat
  entry o := ⟨[], .nil, ⟨"", List.replicate o.2 part, Trees _, []⟩⟩

def judgments (J : Type) : Schemes sorts Relation where
  Site := J × Nat
  entry j := ⟨[], .nil, ⟨"", List.replicate j.2 part, []⟩⟩

/-- There is one test: two trees are different. -/
def tests : Schemes sorts Relation where
  Site := Unit
  entry _ := ⟨[], .nil, ⟨"apart", [part, part], []⟩⟩

section Terms
variable {F J V : Type}

abbrev Tm (B : Frame (Constructor.signature (CollectionSplices.extend (operations F)) V)) (Γ : List (Ty sorts V)) :=
  Term (ParameterTerms (CollectionSplices.extend (operations F)) B) Γ (Trees V)

abbrev Judgment (J : Type) (B : Frame (Constructor.signature (CollectionSplices.extend (operations F)) V))
    (Γ : List (Ty sorts V)) := JudgmentAt (arities (CollectionSplices.extend (operations F)) (judgments J) V) B Γ

abbrev Test (B : Frame (Constructor.signature (CollectionSplices.extend (operations F)) V))
    (Γ : List (Ty sorts V)) := JudgmentAt (arities (CollectionSplices.extend (operations F)) tests V) B Γ

variable {B : Frame (Constructor.signature (CollectionSplices.extend (operations F)) V)} {Γ : List (Ty sorts V)}

def noSorts : Parameter [] → Ty sorts V := nofun

/-- The places for the parts of a tree with `n` parts. -/
abbrev partsArity (V : Type) (n : Nat) : List (List (Ty sorts V) × Ty sorts V) :=
  ((List.replicate n part).map (LanguageDef.Parametric.Field.map (Ty.subst noSorts))).map
    LanguageDef.Parametric.Field.arity

/-- The places for the `n` trees of a judgment. -/
abbrev placesArity (V : Type) (n : Nat) : List (List (Ty sorts V) × Ty sorts V) :=
  ((List.replicate n part ++ []).map (LanguageDef.Parametric.Field.map (Ty.subst noSorts))).map
    LanguageDef.Parametric.Field.arity

/-- The parts of a tree, one after the other. -/
def parts : (ts : List (Tm B Γ)) →
    Args (ParameterTerms (CollectionSplices.extend (operations F)) B) (partsArity V ts.length) Γ
  | [] => .nil
  | t :: ts => .cons (bs := []) t (parts ts)

/-- **The tree with the head `f` and the parts `ts`.** -/
def make (f : F) (ts : List (Tm B Γ)) : Tm B Γ :=
  .op (S := ParameterTerms (CollectionSplices.extend (operations F)) B)
    (.inl ⟨.declared (cs := CollectionSplices.extend (operations F)) ⟨.inl (f, ts.length), noSorts⟩, rfl⟩) (parts ts)

/-- The trees of a judgment. -/
def places : (ts : List (Tm B Γ)) →
    Args (ParameterTerms (CollectionSplices.extend (operations F)) B) (placesArity V ts.length) Γ
  | [] => .nil
  | t :: ts => .cons (bs := []) t (places ts)

/-- **The judgment `j` about the trees `ts`.** -/
def say (j : J) (ts : List (Tm B Γ)) : Judgment J B Γ := ⟨⟨(j, ts.length), noSorts⟩, places ts⟩

/-- The two trees are different. -/
def apart (x y : Tm B Γ) : Test B Γ := ⟨⟨(), noSorts⟩, .cons (bs := []) x (.cons (bs := []) y .nil)⟩

/-! ### What a tree is made of -/

/-- The parts back from the places. -/
def partsBack : (n : Nat) → Args (ParameterTerms (CollectionSplices.extend (operations F)) B) (partsArity V n) Γ →
    List (Tm B Γ)
  | 0, _ => []
  | _ + 1, .cons t rest => t :: partsBack _ rest

theorem partsBack_parts : ∀ ts : List (Tm B Γ), partsBack ts.length (parts ts) = ts
  | [] => rfl
  | t :: ts => congrArg (t :: ·) (partsBack_parts ts)

/-- The trees back from the places. -/
def placesBack : (n : Nat) → Args (ParameterTerms (CollectionSplices.extend (operations F)) B) (placesArity V n) Γ →
    List (Tm B Γ)
  | 0, _ => []
  | _ + 1, .cons t rest => t :: placesBack _ rest

theorem placesBack_places : ∀ ts : List (Tm B Γ), placesBack ts.length (places ts) = ts
  | [] => rfl
  | t :: ts => congrArg (t :: ·) (placesBack_places ts)

/-- **A tree has one head and one list of parts.** -/
theorem make_inj {f g : F} {ts us : List (Tm B Γ)} : make f ts = make g us ↔ f = g ∧ ts = us := by
  refine ⟨fun same => ?_, fun ⟨head, rest⟩ => head ▸ rest ▸ rfl⟩
  unfold make at same
  injection same with _ _ heads arguments
  have inside := Subtype.mk.inj (Sum.inl.inj heads)
  injection inside with occurrence
  injection occurrence with sites _
  obtain ⟨rfl, count⟩ := Prod.mk.inj (Sum.inl.inj sites)
  refine ⟨rfl, ?_⟩
  have back : ∀ {n m : Nat} (_ : n = m)
      {xs : Args (ParameterTerms (CollectionSplices.extend (operations F)) B) (partsArity V n) Γ}
      {ys : Args (ParameterTerms (CollectionSplices.extend (operations F)) B) (partsArity V m) Γ},
      HEq xs ys → partsBack n xs = partsBack m ys := by
    rintro n _ rfl xs ys same
    cases same
    rfl
  exact (partsBack_parts ts).symm.trans ((back count arguments).trans (partsBack_parts us))

/-- A judgment has one name and one list of trees. -/
theorem say_inj {j k : J} {ts us : List (Tm B Γ)} : say j ts = say k us ↔ j = k ∧ ts = us := by
  refine ⟨fun same => ?_, fun ⟨head, rest⟩ => head ▸ rest ▸ rfl⟩
  unfold say at same
  injection same with heads arguments
  injection heads with sites _
  obtain ⟨rfl, count⟩ := Prod.mk.inj sites
  refine ⟨rfl, ?_⟩
  have back : ∀ {n m : Nat} (_ : n = m)
      {xs : Args (ParameterTerms (CollectionSplices.extend (operations F)) B) (placesArity V n) Γ}
      {ys : Args (ParameterTerms (CollectionSplices.extend (operations F)) B) (placesArity V m) Γ},
      HEq xs ys → placesBack n xs = placesBack m ys := by
    rintro n _ rfl xs ys same
    cases same
    rfl
  exact (placesBack_places ts).symm.trans ((back count arguments).trans (placesBack_places us))

theorem apart_inj {x y x' y' : Tm B Γ} : apart x y = apart x' y' ↔ x = x' ∧ y = y' := by
  refine ⟨fun same => ?_, fun ⟨one, two⟩ => one ▸ two ▸ rfl⟩
  cases same
  exact ⟨rfl, rfl⟩
end Terms

/-! ## Inferences -/

section Inferences
variable {F J X : Type}

abbrev unknowns (F X : Type) : Frame (Constructor.signature (CollectionSplices.extend (operations F)) Empty) where
  Names := X
  arity _ := ([], Trees _)

/-- An unknown of an inference. -/
def un (x : X) : Tm (unknowns F X) [] := atOwn (unknowns F X) x

/-- An inference: the judgments that it asks for, its tests, and its conclusion. -/
structure Inference (F J X : Type) where
  asks : List (Judgment J (unknowns F X) [])
  checks : List (Test (unknowns F X) [])
  conclusion : Judgment J (unknowns F X) []

/-- **A page of such inferences.** -/
def page {I : Type} (inference : I → Inference F J X) : Page (operations F) (judgments J) tests where
  Site := I
  Parameters _ := Empty
  frame _ := unknowns F X
  asks i := (inference i).asks.map fun j => ⟨[], [], j⟩
  checks i := (inference i).checks.map fun j => ⟨[], [], j⟩
  conclusion i := plain (inference i).conclusion

/-- Nothing but the operations. -/
abbrev alone (F : Type) : Frame (Constructor.signature (CollectionSplices.extend (operations F)) Empty) where
  Names := Empty
  arity := nofun

/-- A tree without unknowns. -/
abbrev Closed (F : Type) := Tm (alone F) []

/-- The test holds of any two different trees. -/
inductive Different : Instances (table (judgments J) tests) (alone F)
  | mk {x y : Closed F} (different : x ≠ y) : Different [] ⟨[], [], tested (apart x y)⟩

/-- **What a page derives**, in the same sense as for the page of a logic (`Page.derivesBy_iff`). -/
def Derivable (L : Page (operations F) (judgments J) tests) (j : Judgment J (alone F) []) : Prop :=
  L.DerivesBy Different ⟨[], [], plain j⟩

/-- **The program of a page evaluates exactly what the page derives.** It is the program that the general translation
gives, as for the page of a logic. -/
theorem execution_iff (L : Page (operations F) (judgments J) tests) (C : GuardedPremises.Interpretation (alone F))
    (j : Judgment J (alone F) []) :
    (∃ run, CallReturn.Evaluation (programWith L.logic (alone F) C Different) (.call ⟨[], [], plain j⟩) () run) ↔
      Derivable L j :=
  (executionWith_iff _ _ _ _ _).trans (L.derivesBy_iff C _).symm

/-! ## Trees for the unknowns -/

/-- The inferences have no sort parameters. -/
def noChoice : Empty → Ty sorts Empty := nofun

/-- **A tree of an inference with the trees `v` for its unknowns.** -/
def fill (v : X → Closed F) (t : Tm (unknowns F X) []) : Closed F :=
  readTerm (cs := CollectionSplices.extend (operations F)) (A := unknowns F X) (B := alone F) (Ω := []) noChoice v [] t

/-- A judgment of an inference with trees for its unknowns. -/
def fillIn (v : X → Closed F) (j : Judgment J (unknowns F X) []) : Judgment J (alone F) [] :=
  read (cs := CollectionSplices.extend (operations F)) (rs := judgments J) (A := unknowns F X) (B := alone F) (Ω := [])
    noChoice v [] j

/-- A test of an inference with trees for its unknowns. -/
def fillTest (v : X → Closed F) (j : Test (unknowns F X) []) : Test (alone F) [] :=
  read (cs := CollectionSplices.extend (operations F)) (rs := tests) (A := unknowns F X) (B := alone F) (Ω := [])
    noChoice v [] j

@[simp] theorem fill_un (v : X → Closed F) (x : X) : fill v (un x) = v x :=
  read_atOwn (rs := tests) (unknowns F X) noChoice v x

private theorem cons_heq {S : Signature} {Γ : Ctx S} {s : S.Srt} {as bs : List (MetaArity S)} (same : as = bs)
    {x y : Term S Γ s} (first : x = y) {xs : Args S as Γ} {ys : Args S bs Γ} (rest : HEq xs ys) :
    HEq (Args.cons (bs := []) x xs) (Args.cons (bs := []) y ys) := by
  subst same first
  cases rest
  rfl

private theorem cast_heq {S : Signature} {Γ : Ctx S} {as bs : List (MetaArity S)} (same : as = bs) (xs : Args S as Γ) :
    HEq (castArgsArity (T := S) same xs) xs := by
  subst same
  rfl

section Equal
variable {V : Type} {B : Frame (Constructor.signature (CollectionSplices.extend (operations F)) V)}
  {Γ : List (Ty sorts V)}

private theorem op_eq {f : F} {n m : Nat} (count : n = m) (τ : Parameter [] → Ty sorts V)
    (formed : (Constructor.Operator.declared (cs := CollectionSplices.extend (operations F)) ⟨.inl (f, n), τ⟩).result =
      Trees V)
    {xs : Args (ParameterTerms (CollectionSplices.extend (operations F)) B)
      (Constructor.Operator.declared (cs := CollectionSplices.extend (operations F)) ⟨.inl (f, n), τ⟩).arity Γ}
    {ys : Args (ParameterTerms (CollectionSplices.extend (operations F)) B) (partsArity V m) Γ} (same : HEq xs ys) :
    (Term.op (S := ParameterTerms (CollectionSplices.extend (operations F)) B)
        (.inl ⟨.declared (cs := CollectionSplices.extend (operations F)) ⟨.inl (f, n), τ⟩, formed⟩) xs : Tm B Γ) =
      .op (S := ParameterTerms (CollectionSplices.extend (operations F)) B)
        (.inl ⟨.declared (cs := CollectionSplices.extend (operations F)) ⟨.inl (f, m), noSorts⟩, rfl⟩) ys := by
  subst count
  obtain rfl : τ = noSorts := funext nofun
  cases same
  rfl

private theorem say_eq {j : J} {n m : Nat} (count : n = m) (τ : Parameter [] → Ty sorts V)
    {xs : Args (ParameterTerms (CollectionSplices.extend (operations F)) B)
      (arities (CollectionSplices.extend (operations F)) (judgments J) V ⟨(j, n), τ⟩) Γ}
    {ys : Args (ParameterTerms (CollectionSplices.extend (operations F)) B) (placesArity V m) Γ} (same : HEq xs ys) :
    (⟨⟨(j, n), τ⟩, xs⟩ : Judgment J B Γ) = ⟨⟨(j, m), noSorts⟩, ys⟩ := by
  subst count
  obtain rfl : τ = noSorts := funext nofun
  cases same
  rfl

private theorem test_eq (τ : Parameter [] → Ty sorts V)
    {xs : Args (ParameterTerms (CollectionSplices.extend (operations F)) B)
      (arities (CollectionSplices.extend (operations F)) tests V ⟨(), τ⟩) Γ}
    {ys : Args (ParameterTerms (CollectionSplices.extend (operations F)) B)
      (arities (CollectionSplices.extend (operations F)) tests V ⟨(), noSorts⟩) Γ} (same : HEq xs ys) :
    (⟨⟨(), τ⟩, xs⟩ : Test B Γ) = ⟨⟨(), noSorts⟩, ys⟩ := by
  obtain rfl : τ = noSorts := funext nofun
  cases same
  rfl
end Equal

private theorem partsArity_subst {U V : Type} (σ : U → Ty sorts V) :
    ∀ n, mapArities (Ty.subst σ) (partsArity U n) = partsArity V n
  | 0 => rfl
  | n + 1 => congrArg (List.cons _) (partsArity_subst σ n)

private theorem placesArity_subst {U V : Type} (σ : U → Ty sorts V) :
    ∀ n, mapArities (Ty.subst σ) (placesArity U n) = placesArity V n
  | 0 => rfl
  | n + 1 => congrArg (List.cons _) (placesArity_subst σ n)

private theorem read_parts (v : X → Closed F) : (ts : List (Tm (unknowns F X) [])) →
    HEq (actArgs v (liftCaller [] (unit (alone F))) (unit (alone F))
        (mapArgs ((Constructor.change (CollectionSplices.extend (operations F)) noChoice).withFamily
          (unknowns F X).arity) (image noChoice []) (parts ts)))
      (parts (ts.map (fill v)))
  | [] => HEq.rfl
  | t :: ts => by
      have rest := read_parts v ts
      have first : _ = fill v t := read_below noChoice v [] t
      have count : partsArity Empty ts.length = partsArity Empty (ts.map (fill v)).length :=
        congrArg _ (List.length_map _).symm
      have both := cons_heq ((partsArity_subst noChoice ts.length).trans count) first rest
      exact both

private theorem read_places (v : X → Closed F) : (ts : List (Tm (unknowns F X) [])) →
    HEq (actArgs v (liftCaller [] (unit (alone F))) (unit (alone F))
        (mapArgs ((Constructor.change (CollectionSplices.extend (operations F)) noChoice).withFamily
          (unknowns F X).arity) (image noChoice []) (places ts)))
      (places (ts.map (fill v)))
  | [] => HEq.rfl
  | t :: ts => by
      have rest := read_places v ts
      have first : _ = fill v t := read_below noChoice v [] t
      have count : placesArity Empty ts.length = placesArity Empty (ts.map (fill v)).length :=
        congrArg _ (List.length_map _).symm
      have both := cons_heq ((placesArity_subst noChoice ts.length).trans count) first rest
      exact both

@[simp] theorem fill_make (v : X → Closed F) (f : F) (ts : List (Tm (unknowns F X) [])) :
    fill v (make f ts) = make f (ts.map (fill v)) := by
  refine op_eq (List.length_map _).symm _ _ ?_
  refine HEq.trans (heq_of_eq (actArgs_cast _ _ _ _ _)) ?_
  refine (cast_heq _ _).trans ?_
  exact read_parts v ts

@[simp] theorem fillIn_say (v : X → Closed F) (j : J) (ts : List (Tm (unknowns F X) [])) :
    fillIn v (say j ts) = say j (ts.map (fill v)) := by
  refine say_eq (List.length_map _).symm _ ?_
  refine HEq.trans (heq_of_eq (actArgs_cast _ _ _ _ _)) ?_
  refine (cast_heq _ _).trans ?_
  exact read_places v ts

@[simp] theorem fillTest_apart (v : X → Closed F) (x y : Tm (unknowns F X) []) :
    fillTest v (apart x y) = apart (fill v x) (fill v y) := by
  refine test_eq _ ?_
  have one : _ = fill v x := read_below noChoice v [] x
  have two : _ = fill v y := read_below noChoice v [] y
  exact heq_of_eq (congrArg₂ (Args.cons (bs := [])) one (congrArg₂ (Args.cons (bs := [])) two rfl))

/-! ## What can be made by the inferences -/

/-- **A judgment that can be made by the inferences**, with trees for their unknowns. -/
inductive Derived {I : Type} (inference : I → Inference F J X) : Judgment J (alone F) [] → Prop
  | infer (i : I) (v : X → Closed F) (asks : ∀ j ∈ (inference i).asks, Derived inference (fillIn v j))
      (checks : ∀ j ∈ (inference i).checks, ∃ x y, x ≠ y ∧ fillTest v j = apart x y) :
      Derived inference (fillIn v (inference i).conclusion)

section Made
variable {I : Type} (inference : I → Inference F J X)

/-- What is made, or a test that holds. -/
private def Good : JudgmentAt (arities (CollectionSplices.extend (operations F)) (table (judgments J) tests) Empty)
    (alone F) [] → Prop
  | ⟨⟨.inl i, τ⟩, xs⟩ => Derived inference ⟨⟨i, τ⟩, xs⟩
  | ⟨⟨.inr i, τ⟩, xs⟩ => ∃ x y, x ≠ y ∧ (⟨⟨i, τ⟩, xs⟩ : Test (alone F) []) = apart x y

private theorem read_plain (v : X → Closed F) (j : Judgment J (unknowns F X) []) :
    read (cs := CollectionSplices.extend (operations F)) (rs := table (judgments J) tests) (A := unknowns F X)
      (B := alone F) (Ω := []) noChoice v [] (plain j) = plain (fillIn v j) := rfl

private theorem answer_plain (v : X → Closed F) (j : Judgment J (unknowns F X) []) :
    answer (cs := CollectionSplices.extend (operations F)) (rs := table (judgments J) tests) (A := unknowns F X)
      (B := alone F) (Ω := []) noChoice v (plain j) = plain (fillIn v j) :=
  (answer_read (cs := CollectionSplices.extend (operations F)) (rs := table (judgments J) tests) (A := unknowns F X)
    (B := alone F) (Ω := []) noChoice v (plain j)).trans (read_plain v j)

/-- **A page derives exactly what can be made by its inferences.** -/
theorem derivable_iff (j : Judgment J (alone F) []) : Derivable (page inference) j ↔ Derived inference j := by
  constructor
  · intro derived
    refine derived (fun q => ∀ j', q = ⟨[], [], j'⟩ → Good inference j') ⟨?_, ?_⟩ ?_ _ rfl
    · intro Γ hs j mem j' same
      cases same
      exact (List.not_mem_nil mem).elim
    · intro i Ω σ v hs asks checks j' same
      obtain rfl : σ = noChoice := funext nofun
      cases same
      refine Eq.mpr (congrArg (Good inference) (answer_plain v (inference i).conclusion)) ?_
      refine Derived.infer i v (fun a mem => ?_) fun c mem => ?_
      · exact asks _ (List.mem_map_of_mem mem) _ rfl
      · exact checks _ (List.mem_map_of_mem mem) _ rfl
    · intro ps q law _ j' same
      cases law with
      | mk different =>
        cases same
        exact ⟨_, _, different, rfl⟩
  · intro made D closed holds
    induction made with
    | infer i v asks checks ih =>
      refine Eq.mp (congrArg (fun j => D ⟨[], [], j⟩) (answer_plain v (inference i).conclusion))
        (closed.rule i (Ω := []) noChoice v [] (fun a mem => ?_) fun c mem => ?_)
      · obtain ⟨j, inside, rfl⟩ := List.mem_map.mp mem
        exact ih j inside
      · obtain ⟨j, inside, rfl⟩ := List.mem_map.mp mem
        obtain ⟨x, y, different, same⟩ := checks j inside
        have test := holds _ _ (.mk different) fun _ none => (List.not_mem_nil none).elim
        exact cast (congrArg (fun j => D ⟨[], [], tested j⟩) same.symm) test
end Made

/-! ### Inferences together -/

section Together
variable {I K : Type} {inference : I → Inference F J X} {j : Judgment J (alone F) []}

/-- One inference, where its premises are known. -/
theorem Derived.of (i : I) (v : X → Closed F) (conclusion : fillIn v (inference i).conclusion = j)
    (asks : ∀ a ∈ (inference i).asks, Derived inference (fillIn v a))
    (checks : ∀ c ∈ (inference i).checks, ∃ x y, x ≠ y ∧ fillTest v c = apart x y) : Derived inference j :=
  conclusion ▸ .infer i v asks checks

/-- The last inference. -/
theorem Derived.last (derived : Derived inference j) : ∃ i v, fillIn v (inference i).conclusion = j ∧
    (∀ a ∈ (inference i).asks, Derived inference (fillIn v a)) ∧
      ∀ c ∈ (inference i).checks, ∃ x y, x ≠ y ∧ fillTest v c = apart x y := by
  cases derived with
  | infer i v asks checks => exact ⟨i, v, rfl, asks, checks⟩

/-- More inferences make more. -/
theorem Derived.along {more : K → Inference F J X} (f : I → K) (same : ∀ i, more (f i) = inference i)
    (derived : Derived inference j) : Derived more j := by
  induction derived with
  | infer i v _ checks ih =>
    have made := Derived.infer (inference := more) (f i) v
    rw [same] at made
    exact made ih checks

/-- The name of a judgment. -/
def nameOf {V : Type} {B : Frame (Constructor.signature (CollectionSplices.extend (operations F)) V)}
    {Γ : List (Ty sorts V)} (j : Judgment J B Γ) : J := j.head.index.1

/-- Some of the inferences are enough for the judgments with certain names, if they ask only for such judgments, and no
other inference has such a conclusion. -/
theorem Derived.of_own {all : K → Inference F J X} (own : J → Prop)
    (here : ∀ k, own (nameOf (all k).conclusion) → ∃ i, inference i = all k)
    (asks : ∀ i, ∀ a ∈ (inference i).asks, own (nameOf a)) (derived : Derived all j) (mine : own (nameOf j)) :
    Derived inference j := by
  induction derived with
  | infer k v _ checks ih =>
    obtain ⟨i, same⟩ := here k mine
    rw [← same] at ih checks ⊢
    exact .infer i v (fun a mem => ih a mem (asks i a mem)) checks
end Together
end Inferences

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.PagesAboutTrees
