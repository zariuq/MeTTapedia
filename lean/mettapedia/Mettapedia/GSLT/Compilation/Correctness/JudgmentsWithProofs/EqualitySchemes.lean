module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.ProvedTests
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.FurtherUnknowns
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.TranslatedLaws
public import Mettapedia.OSLF.Syntax.IntrinsicScopedLocalCongruence

/-!
# The inferences of equality, written with unknowns

Equality is reflexive, symmetric and transitive, and every operation respects it. Written with unknowns, these are
three inferences, and one for each operation of the vocabulary (`equalitySchemes`): from equal arguments, each below the
binders of its place, to equal results.

An operation has sort parameters, and it is written here at its own parameters (`Shape`). Every use of an operation is
an instance of this (`Shape.exists_operator`).

`equalitySchemes_laws`: the instances of these inferences are the laws of equality for the operations of the vocabulary
(`operationEquality`). These are all laws of `equality` if the names of the frame take no arguments
(`operationEquality_eq`). A name with arguments, such as a function that is given from outside, would need an inference
of its own, and a page cannot know it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.OSLF.MeTTaIL.Syntax (CollType)
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualAssignment (weakenSub)
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.OSLF.Binding.ContextualFamily.OpenAssignment (act actArgs act_agree actArgs_cast)
open Mettapedia.OSLF.Binding.IntrinsicScopedLocalCongruence (tabulateArgs getArg tabulateArgs_getArg)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt)
open SortInstantiation (arities change)
open GuardedPremises (Local Facts Query unit empty liftCaller)
open ParametricSource (ParameterTerms)
open SuppliedJudgments

variable {H : Sorts} {U V : Type}

/-! ## The operations of a vocabulary -/

/-- **The operations of a vocabulary**: the declared ones, and abstraction, substitution and collections. -/
inductive Shape (cs : Schemes H Constructor) where
  | declared (site : cs.Site)
  | lambda
  | multiLambda (count : Nat)
  | substitute
  | collection (kind : CollType) (count : Nat)

namespace Shape
variable {cs : Schemes H Constructor}

/-- The sort parameters of an operation. -/
def names : Shape cs → List String
  | .declared i => (cs.entry i).names
  | .lambda => ["A", "B"]
  | .multiLambda _ => ["A", "B"]
  | .substitute => ["A", "B"]
  | .collection _ _ => ["A"]

theorem distinct : ∀ x : Shape cs, x.names.Nodup
  | .declared i => (cs.entry i).distinct
  | .lambda => by simp [names]
  | .multiLambda _ => by simp [names]
  | .substitute => by simp [names]
  | .collection _ _ => by simp [names]

/-- The operation at its own sort parameters. -/
def operator : (x : Shape cs) → Constructor.Operator cs (Parameter x.names)
  | .declared i => .declared ⟨i, .param⟩
  | .lambda => .lambda (.param ⟨"A", by simp [names]⟩) (.param ⟨"B", by simp [names]⟩)
  | .multiLambda n => .multiLambda (.param ⟨"A", by simp [names]⟩) (.param ⟨"B", by simp [names]⟩) n
  | .substitute => .substitute (.param ⟨"A", by simp [names]⟩) (.param ⟨"B", by simp [names]⟩)
  | .collection k n => .collection k (.param ⟨"A", by simp [names]⟩) n

/-- **Every use of an operation is an instance of the operation at its own parameters.** -/
theorem exists_operator (o : Constructor.Operator cs V) :
    ∃ (x : Shape cs) (σ : Parameter x.names → Ty H V), x.operator.change σ = o := by
  cases o with
  | declared o =>
      refine ⟨.declared o.index, o.arguments, ?_⟩
      exact congrArg (fun τ => Constructor.Operator.declared ⟨o.index, τ⟩) (funext fun u => Ty.subst_param _ u)
  | lambda a b =>
      refine ⟨.lambda, fun u => if u.1 = "A" then a else b, ?_⟩
      simp [operator, Constructor.Operator.change]
  | multiLambda a b n =>
      refine ⟨.multiLambda n, fun u => if u.1 = "A" then a else b, ?_⟩
      simp [operator, Constructor.Operator.change]
  | substitute a b =>
      refine ⟨.substitute, fun u => if u.1 = "A" then a else b, ?_⟩
      simp [operator, Constructor.Operator.change]
  | collection k a n =>
      refine ⟨.collection k n, fun _ => a, ?_⟩
      simp [operator, Constructor.Operator.change]
end Shape

/-! ## Terms and arguments, once sorts and values are supplied -/

section Reading
variable {cs : Schemes H Constructor} {A : Frame (Constructor.signature (CollectionSplices.extend cs) U)}
  {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} {Ω : List (Ty H V)} (σ : U → Ty H V)
  (θ : OpenAssignment ((change (CollectionSplices.extend cs) (claims H) σ).frame A).arity B.arity Ω)

/-- A claim `l == r` is read by reading both sides. -/
theorem read_equal (bs : List (Ty H U)) {s : Ty H U}
    (l r : Term (ParameterTerms (CollectionSplices.extend cs) A) (bs ++ []) s) :
    read (rs := claims H) σ θ bs (equal l r) = equal (readTerm σ θ bs l) (readTerm σ θ bs r) := by
  refine congrArg (JudgmentAt.mk _) ?_
  refine (actArgs_first (S := Constructor.signature (CollectionSplices.extend cs) V) θ _ _ _ _).trans ?_
  exact congrArg (Args.cons (bs := []) _) (actArgs_first (S := Constructor.signature (CollectionSplices.extend cs) V)
    θ _ _ _ _)

/-- The arguments of an operation, from a value for each place. -/
def supplied : (as : List (List (Ty H U) × Ty H U)) →
    ((i : Fin as.length) → Term (ParameterTerms (CollectionSplices.extend cs) B)
      ((as.get i).1.map (Ty.subst σ) ++ Ω) ((as.get i).2.subst σ)) →
        Args (ParameterTerms (CollectionSplices.extend cs) B) (mapArities (Ty.subst σ) as) Ω
  | [], _ => .nil
  | _ :: as, v => .cons (v 0) (supplied as fun i => v i.succ)

/-- All arguments are of this form. -/
theorem exists_supplied : (as : List (List (Ty H U) × Ty H U)) →
    (xs : Args (ParameterTerms (CollectionSplices.extend cs) B) (mapArities (Ty.subst σ) as) Ω) →
      ∃ v, supplied σ as v = xs
  | [], .nil => ⟨fun i => i.elim0, rfl⟩
  | _ :: as, .cons x xs => by
      obtain ⟨v, rfl⟩ := exists_supplied as xs
      exact ⟨Fin.cases x v, rfl⟩

theorem lifted_image : ∀ (bs : List (Ty H U)) (s : Ty H U) (v : Var (bs ++ []) s),
    liftSub (unit B) (bs.map (Ty.subst σ)) _ (liftVarMap (Ty.subst σ) (image (Δ := Ω) σ []) bs s v) =
      unit B _ (image σ bs s v)
  | [], _, v => nomatch v
  | _ :: _, _, .zero => rfl
  | _ :: bs, s, .succ v => congrArg weaken (lifted_image bs s v)

/-- An argument below its binders is read like every other term. -/
theorem read_below (bs : List (Ty H U)) {s : Ty H U}
    (t : Term (ParameterTerms (CollectionSplices.extend cs) A) (bs ++ []) s) :
    act θ (weakenSub (S := ParameterTerms (CollectionSplices.extend cs) B) (bs.map (Ty.subst σ))
        (liftCaller [] (unit B)))
      (liftSub (unit B) (bs.map (Ty.subst σ)))
      (mapTerm ((Constructor.change (CollectionSplices.extend cs) σ).withFamily A.arity)
        (liftVarMap (Ty.subst σ) (image σ []) bs) t) = readTerm σ θ bs t := by
  have ambient : weakenSub (S := ParameterTerms (CollectionSplices.extend cs) B) (bs.map (Ty.subst σ))
      (liftCaller (Ω := Ω) (Δ := Ω) [] (unit B)) = liftCaller (bs.map (Ty.subst σ)) (unit B) := by
    unfold liftCaller
    rw [ContextualAssignment.weakenSub_nil]
  rw [ambient]
  exact act_agree (Constructor.change (CollectionSplices.extend cs) σ) θ _ _ _ _ _ (lifted_image σ bs) t

/-- **Arguments that are given place by place are read place by place.** -/
theorem read_tabulated : (as : List (List (Ty H U) × Ty H U)) →
    (own : (i : Fin as.length) → Term (ParameterTerms (CollectionSplices.extend cs) A) ((as.get i).1 ++ [])
      (as.get i).2) →
      actArgs θ (liftCaller [] (unit B)) (unit B)
        (mapArgs ((Constructor.change (CollectionSplices.extend cs) σ).withFamily A.arity) (image σ [])
          (tabulateArgs (S := ParameterTerms (CollectionSplices.extend cs) A) as own)) =
        supplied σ as fun i => readTerm σ θ (as.get i).1 (own i)
  | [], _ => rfl
  | a :: as, own => congrArg₂ Args.cons (read_below σ θ a.1 (own 0)) (read_tabulated as fun i => own i.succ)

/-- An operation is read by reading its arguments. -/
theorem read_operation (o : Constructor.Operator (CollectionSplices.extend cs) U)
    (own : (i : Fin o.arity.length) → Term (ParameterTerms (CollectionSplices.extend cs) A) ((o.arity.get i).1 ++ [])
      (o.arity.get i).2) :
    readTerm σ θ [] (.op (S := ParameterTerms (CollectionSplices.extend cs) A) (.inl ⟨o, rfl⟩)
        (tabulateArgs (S := ParameterTerms (CollectionSplices.extend cs) A) o.arity own)) =
      .op (S := ParameterTerms (CollectionSplices.extend cs) B) (.inl ⟨o.change σ, o.result_change σ⟩)
        (castArgsArity (T := ParameterTerms (CollectionSplices.extend cs) B) (o.arity_change σ).symm
          (supplied σ o.arity fun i => readTerm σ θ (o.arity.get i).1 (own i))) := by
  refine congrArg (Term.op (S := ParameterTerms (CollectionSplices.extend cs) B)
    (.inl ⟨o.change σ, o.result_change σ⟩)) ?_
  refine (actArgs_cast θ _ _ _ _).trans ?_
  exact congrArg _ (read_tabulated σ θ o.arity own)
end Reading

/-! ## The inferences -/

/-- **The inferences of equality**: the three general ones, and one for each operation. -/
inductive EqualityForm (cs : Schemes H Constructor) where
  | refl
  | symm
  | trans
  | congr (x : Shape (CollectionSplices.extend cs))

namespace EqualityForm
variable {cs : Schemes H Constructor}

/-- The sort parameters of an inference. -/
def names : EqualityForm cs → List String
  | .congr x => x.names
  | _ => ["A"]

/-- `n` unknowns of one sort. -/
abbrev unknowns (H : Sorts) (cs : Schemes H Constructor) (n : Nat) :
    Frame (Constructor.signature (CollectionSplices.extend cs) (Parameter ["A"])) :=
  ⟨Fin n, fun _ => ([], .param ⟨"A", List.mem_cons_self⟩)⟩

/-- Two unknowns for each argument of an operation. -/
abbrev sides (x : Shape (CollectionSplices.extend cs)) :
    Frame (Constructor.signature (CollectionSplices.extend cs) (Parameter x.names)) :=
  ⟨Fin x.operator.arity.length ⊕ Fin x.operator.arity.length, Sum.elim x.operator.arity.get x.operator.arity.get⟩

/-- The unknowns of an inference. -/
def frame : (e : EqualityForm cs) → Frame (Constructor.signature (CollectionSplices.extend cs) (Parameter e.names))
  | .refl => unknowns H cs 1
  | .symm => unknowns H cs 2
  | .trans => unknowns H cs 3
  | .congr x => sides x

/-- The operation `x` at the left unknowns. -/
def left (x : Shape (CollectionSplices.extend cs)) :
    Term (ParameterTerms (CollectionSplices.extend cs) (sides x)) [] x.operator.result :=
  .op (S := ParameterTerms (CollectionSplices.extend cs) (sides x)) (.inl ⟨x.operator, rfl⟩)
    (tabulateArgs (S := ParameterTerms (CollectionSplices.extend cs) (sides x)) x.operator.arity
      fun i => atOwn (sides x) (.inl i))

/-- The operation `x` at the right unknowns. -/
def right (x : Shape (CollectionSplices.extend cs)) :
    Term (ParameterTerms (CollectionSplices.extend cs) (sides x)) [] x.operator.result :=
  .op (S := ParameterTerms (CollectionSplices.extend cs) (sides x)) (.inl ⟨x.operator, rfl⟩)
    (tabulateArgs (S := ParameterTerms (CollectionSplices.extend cs) (sides x)) x.operator.arity
      fun i => atOwn (sides x) (.inr i))

/-- The claim that two unknowns of one sort are equal. -/
abbrev same {n : Nat} (i j : Fin n) :
    JudgmentAt (arities (CollectionSplices.extend cs) (claims H) (Parameter ["A"])) (unknowns H cs n) [] :=
  equal (atOwn (unknowns H cs n) i) (atOwn (unknowns H cs n) j)

/-- What an inference asks. -/
def asks : (e : EqualityForm cs) → List ((bs : List (Ty H (Parameter e.names))) ×
    JudgmentAt (arities (CollectionSplices.extend cs) (claims H) (Parameter e.names)) e.frame (bs ++ []))
  | .refl => []
  | .symm => [⟨[], same 0 1⟩]
  | .trans => [⟨[], same 0 1⟩, ⟨[], same 1 2⟩]
  | .congr x => (List.finRange x.operator.arity.length).map fun i =>
      ⟨(x.operator.arity.get i).1, equal (atOwn (sides x) (.inl i)) (atOwn (sides x) (.inr i))⟩

/-- What it concludes. -/
def conclusion : (e : EqualityForm cs) →
    JudgmentAt (arities (CollectionSplices.extend cs) (claims H) (Parameter e.names)) e.frame []
  | .refl => same 0 0
  | .symm => same 1 0
  | .trans => same 0 2
  | .congr x => equal (left x) (right x)
end EqualityForm

/-- **The inferences of equality, written with unknowns.** -/
def equalitySchemes (cs : Schemes H Constructor) : LawSchemes cs (claims H) where
  Site := EqualityForm cs
  Parameters e := Parameter e.names
  frame := EqualityForm.frame
  asks := EqualityForm.asks
  conclusion := EqualityForm.conclusion

/-! ## Their instances -/

section Instances
variable {cs : Schemes H Constructor} {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)}
  {Γ : List (Ty H V)}

/-- Unknowns of one sort are read as their values. -/
theorem read_same {n : Nat} (σ : Parameter ["A"] → Ty H V)
    (θ : OpenAssignment ((change (CollectionSplices.extend cs) (claims H) σ).frame
      (EqualityForm.unknowns H cs n)).arity B.arity Γ) (i j : Fin n) :
    read (rs := claims H) σ θ [] (EqualityForm.same i j) = equal (θ i) (θ j) :=
  (read_equal σ θ [] _ _).trans (congrArg₂ equal
    (read_atOwn (rs := claims H) (EqualityForm.unknowns H cs n) σ θ i)
    (read_atOwn (rs := claims H) (EqualityForm.unknowns H cs n) σ θ j))

theorem places_supplied (σ : U → Ty H V) : (as : List (List (Ty H U) × Ty H U)) →
    (u v : (i : Fin as.length) → Term (ParameterTerms (CollectionSplices.extend cs) B)
      ((as.get i).1.map (Ty.subst σ) ++ Γ) ((as.get i).2.subst σ)) →
      (List.finRange as.length).map (fun i => (⟨(as.get i).1.map (Ty.subst σ), equal (u i) (v i)⟩ :
        (bs : List (Ty H V)) × JudgmentAt (arities (CollectionSplices.extend cs) (claims H) V) B (bs ++ Γ))) =
          places (supplied σ as u) (supplied σ as v)
  | [], _, _ => rfl
  | a :: as, u, v => by
      refine (congrArg (List.map _) (List.finRange_succ (n := as.length))).trans ?_
      refine congrArg (List.cons _) ?_
      exact List.map_map.trans (places_supplied σ as (fun i => u i.succ) fun i => v i.succ)

/-- The use of an operation at given sorts, with values for its arguments. -/
def used (x : Shape (CollectionSplices.extend cs)) (σ : Parameter x.names → Ty H V)
    (u : (i : Fin x.operator.arity.length) → Term (ParameterTerms (CollectionSplices.extend cs) B)
      ((x.operator.arity.get i).1.map (Ty.subst σ) ++ Γ) ((x.operator.arity.get i).2.subst σ)) :
    Args (ParameterTerms (CollectionSplices.extend cs) B) (x.operator.change σ).arity Γ :=
  castArgsArity (T := ParameterTerms (CollectionSplices.extend cs) B) (x.operator.arity_change σ).symm
    (supplied σ x.operator.arity u)

theorem cast_back {T : Signature} {Γ : Ctx T} {as bs : List (MetaArity T)} (h : as = bs) (xs : Args T as Γ) :
    castArgsArity h.symm (castArgsArity h xs) = xs := by
  subst h; rfl

/-- Every use of an operation is of this form. -/
theorem exists_used (x : Shape (CollectionSplices.extend cs)) (σ : Parameter x.names → Ty H V)
    (xs : Args (ParameterTerms (CollectionSplices.extend cs) B) (x.operator.change σ).arity Γ) :
    ∃ u, used x σ u = xs := by
  obtain ⟨u, same⟩ := exists_supplied σ x.operator.arity
    (castArgsArity (T := ParameterTerms (CollectionSplices.extend cs) B) (x.operator.arity_change σ) xs)
  exact ⟨u, (congrArg (castArgsArity (T := ParameterTerms (CollectionSplices.extend cs) B)
    (x.operator.arity_change σ).symm) same).trans (cast_back _ xs)⟩

/-- **An instance of the inference for an operation** is a law of equality. -/
theorem instance_congr (x : Shape (CollectionSplices.extend cs)) (σ : Parameter x.names → Ty H V)
    (θ : OpenAssignment ((change (CollectionSplices.extend cs) (claims H) σ).frame
      (EqualityForm.sides x)).arity B.arity Γ) :
    ((EqualityForm.asks (.congr x)).map fun p =>
        (⟨p.1.map (Ty.subst σ), read (rs := claims H) (A := EqualityForm.sides x) σ θ p.1 p.2⟩ :
          (bs : List (Ty H V)) × JudgmentAt (arities (CollectionSplices.extend cs) (claims H) V) B (bs ++ Γ))) =
        places (used x σ fun i => θ (.inl i)) (used x σ fun i => θ (.inr i)) ∧
      answer (rs := claims H) (A := EqualityForm.sides x) σ θ (EqualityForm.conclusion (.congr x)) =
        equal (.op (S := ParameterTerms (CollectionSplices.extend cs) B)
            (.inl ⟨x.operator.change σ, x.operator.result_change σ⟩) (used x σ fun i => θ (.inl i)))
          (.op (S := ParameterTerms (CollectionSplices.extend cs) B)
            (.inl ⟨x.operator.change σ, x.operator.result_change σ⟩) (used x σ fun i => θ (.inr i))) := by
  constructor
  · refine Eq.trans ?_ (Along.places_cast _ _ _).symm
    refine Eq.trans ?_ (places_supplied σ x.operator.arity _ _)
    refine List.map_map.trans (List.map_congr_left fun i _ => ?_)
    refine congrArg (Sigma.mk _) ((read_equal σ θ _ _ _).trans ?_)
    exact congrArg₂ equal (read_atOwn (rs := claims H) (EqualityForm.sides x) σ θ (.inl i))
      (read_atOwn (rs := claims H) (EqualityForm.sides x) σ θ (.inr i))
  · refine (answer_read (rs := claims H) (A := EqualityForm.sides x) σ θ _).trans ((read_equal σ θ [] _ _).trans ?_)
    refine congrArg₂ equal ((read_operation σ θ x.operator _).trans ?_) ((read_operation σ θ x.operator _).trans ?_)
    · refine congrArg (fun u => Term.op (S := ParameterTerms (CollectionSplices.extend cs) B)
        (.inl ⟨x.operator.change σ, x.operator.result_change σ⟩) (used x σ u)) (funext fun i => ?_)
      exact read_atOwn (rs := claims H) (EqualityForm.sides x) σ θ (.inl i)
    · refine congrArg (fun u => Term.op (S := ParameterTerms (CollectionSplices.extend cs) B)
        (.inl ⟨x.operator.change σ, x.operator.result_change σ⟩) (used x σ u)) (funext fun i => ?_)
      exact read_atOwn (rs := claims H) (EqualityForm.sides x) σ θ (.inr i)

/-- **The laws of equality for the operations of the vocabulary.** The names of the frame have no congruence here. -/
inductive operationEquality : Laws (cs := cs) (claims H) B
  | refl {Γ : List (Ty H V)} {s : Ty H V} (t : Term (ParameterTerms (CollectionSplices.extend cs) B) Γ s) :
      operationEquality Γ [] (equal t t)
  | symm {Γ : List (Ty H V)} {s : Ty H V} (l r : Term (ParameterTerms (CollectionSplices.extend cs) B) Γ s) :
      operationEquality Γ [⟨[], equal l r⟩] (equal r l)
  | trans {Γ : List (Ty H V)} {s : Ty H V} (l m r : Term (ParameterTerms (CollectionSplices.extend cs) B) Γ s) :
      operationEquality Γ [⟨[], equal l m⟩, ⟨[], equal m r⟩] (equal l r)
  | congr {Γ : List (Ty H V)} {s : Ty H V} (o : (Constructor.signature (CollectionSplices.extend cs) V).Op s)
      (xs ys : Args (ParameterTerms (CollectionSplices.extend cs) B) o.val.arity Γ) :
      operationEquality Γ (places xs ys) (equal (.op (S := ParameterTerms (CollectionSplices.extend cs) B) (.inl o) xs)
        (.op (S := ParameterTerms (CollectionSplices.extend cs) B) (.inl o) ys))

/-- An operation without arguments. -/
theorem no_places {as : List (List (Ty H V) × Ty H V)} (none : as = []) :
    ∀ xs ys : Args (ParameterTerms (CollectionSplices.extend cs) B) as Γ, xs = ys ∧ places xs ys = [] := by
  subst none
  intro xs ys
  exact match xs, ys with
    | .nil, .nil => ⟨rfl, rfl⟩

/-- A premise without binders. -/
abbrev plainly (j : JudgmentAt (arities (CollectionSplices.extend cs) (claims H) V) B Γ) :
    (bs : List (Ty H V)) × JudgmentAt (arities (CollectionSplices.extend cs) (claims H) V) B (bs ++ Γ) := ⟨[], j⟩

/-- What an inference asks, once its sorts and unknowns have values. -/
abbrev askedAt (e : EqualityForm cs) (σ : Parameter e.names → Ty H V)
    (θ : OpenAssignment ((change (CollectionSplices.extend cs) (claims H) σ).frame e.frame).arity B.arity Γ) :
    List ((bs : List (Ty H V)) × JudgmentAt (arities (CollectionSplices.extend cs) (claims H) V) B (bs ++ Γ)) :=
  e.asks.map fun p => ⟨p.1.map (Ty.subst σ), read (rs := claims H) σ θ p.1 p.2⟩

/-- **They are all laws of equality** if the names of the frame take no arguments. -/
theorem operationEquality_eq (flat : ∀ n, (B.arity n).1 = []) :
    operationEquality (cs := cs) (B := B) = equality := by
  funext Γ ps j
  refine propext ⟨?_, ?_⟩
  · rintro (t | ⟨l, r⟩ | ⟨l, m, r⟩ | ⟨o, xs, ys⟩)
    · exact .refl t
    · exact .symm l r
    · exact .trans l m r
    · exact .congr (cs := cs) (B := B) (.inl o : (ParameterTerms (CollectionSplices.extend cs) B).Op _) xs ys
  · intro law
    cases law with
    | refl t => exact .refl t
    | symm l r => exact .symm l r
    | trans l m r => exact .trans l m r
    | congr o xs ys =>
        match o, xs, ys with
        | .inl o, xs, ys => exact .congr o xs ys
        | .inr (.mk n), xs, ys =>
            obtain ⟨rfl, none⟩ := no_places (congrArg (List.map _) (flat n)) xs ys
            exact none ▸ .refl _

/-- **The instances of these inferences are the laws of equality for the operations.** -/
theorem equalitySchemes_laws : (equalitySchemes cs).laws B = operationEquality := by
  have made (e : EqualityForm cs) (σ : Parameter e.names → Ty H V) {Γ : List (Ty H V)}
      (θ : OpenAssignment ((change (CollectionSplices.extend cs) (claims H) σ).frame e.frame).arity B.arity Γ) {ps j}
      (asked : askedAt e σ θ = ps) (concluded : answer (rs := claims H) σ θ e.conclusion = j) :
      (equalitySchemes cs).laws B Γ ps j := by
    subst asked
    subst concluded
    exact LawSchemes.laws.mk (X := equalitySchemes cs) e σ θ
  have found (e : EqualityForm cs) (σ : Parameter e.names → Ty H V) {Γ : List (Ty H V)}
      (θ : OpenAssignment ((change (CollectionSplices.extend cs) (claims H) σ).frame e.frame).arity B.arity Γ) {ps j}
      (asked : askedAt e σ θ = ps) (concluded : answer (rs := claims H) σ θ e.conclusion = j)
      (law : operationEquality (cs := cs) (B := B) Γ ps j) :
      operationEquality (cs := cs) (B := B) Γ (askedAt e σ θ) (answer (rs := claims H) σ θ e.conclusion) := by
    subst asked
    subst concluded
    exact law
  have two {Γ : List (Ty H V)} (σ : Parameter ["A"] → Ty H V)
      (θ : OpenAssignment ((change (CollectionSplices.extend cs) (claims H) σ).frame
        (EqualityForm.unknowns H cs 2)).arity B.arity Γ) :
      askedAt (B := B) (.symm (cs := cs)) σ θ = [plainly (equal (θ (0 : Fin 2)) (θ (1 : Fin 2)))] :=
    congrArg (fun j => [plainly j]) (read_same (n := 2) σ θ 0 1)
  have three {Γ : List (Ty H V)} (σ : Parameter ["A"] → Ty H V)
      (θ : OpenAssignment ((change (CollectionSplices.extend cs) (claims H) σ).frame
        (EqualityForm.unknowns H cs 3)).arity B.arity Γ) :
      askedAt (B := B) (.trans (cs := cs)) σ θ =
        [plainly (equal (θ (0 : Fin 3)) (θ (1 : Fin 3))), plainly (equal (θ (1 : Fin 3)) (θ (2 : Fin 3)))] :=
    congrArg₂ (fun j k => [plainly j, plainly k]) (read_same (n := 3) σ θ 0 1) (read_same (n := 3) σ θ 1 2)
  have said {n : Nat} {Γ : List (Ty H V)} (σ : Parameter ["A"] → Ty H V)
      (θ : OpenAssignment ((change (CollectionSplices.extend cs) (claims H) σ).frame
        (EqualityForm.unknowns H cs n)).arity B.arity Γ) (i j : Fin n) :
      answer (rs := claims H) (A := EqualityForm.unknowns H cs n) σ θ (EqualityForm.same i j) =
        equal (θ i) (θ j) :=
    (answer_read (rs := claims H) (A := EqualityForm.unknowns H cs n) σ θ _).trans (read_same σ θ i j)
  have alike {Γ : List (Ty H V)} {s : Ty H V} (t : Term (ParameterTerms (CollectionSplices.extend cs) B) Γ s) :
      (equalitySchemes cs).laws B Γ [] (equal t t) :=
    made .refl (fun _ => s) (fun _ => t) rfl (said (n := 1) (fun _ => s) (fun _ => t) 0 0)
  funext Γ ps j
  refine propext ⟨?_, ?_⟩
  · rintro @⟨Γ, e, σ, θ⟩
    cases e with
    | refl => exact found .refl σ θ rfl (said (n := 1) σ θ 0 0) (.refl (θ (0 : Fin 1)))
    | symm => exact found .symm σ θ (two σ θ) (said (n := 2) σ θ 1 0) (.symm (θ (0 : Fin 2)) (θ (1 : Fin 2)))
    | trans =>
        exact found .trans σ θ (three σ θ) (said (n := 3) σ θ 0 2)
          (.trans (θ (0 : Fin 3)) (θ (1 : Fin 3)) (θ (2 : Fin 3)))
    | congr x =>
        obtain ⟨asked, concluded⟩ := instance_congr x σ θ
        exact found (.congr x) σ θ asked concluded
          (.congr ⟨x.operator.change σ, x.operator.result_change σ⟩ _ _)
  · intro law
    cases law with
    | refl t => exact alike t
    | @symm _ s l r =>
        exact made .symm (fun _ => s) (fun i : Fin 2 => if i = 0 then l else r) (two _ _) (said (n := 2) _ _ 1 0)
    | @trans _ s l m r =>
        exact made .trans (fun _ => s) (fun i : Fin 3 => if i = 0 then l else if i = 1 then m else r) (three _ _)
          (said (n := 3) _ _ 0 2)
    | congr o xs ys =>
        obtain ⟨o, h⟩ := o
        obtain ⟨x, σ, rfl⟩ := Shape.exists_operator o
        obtain rfl := h.symm.trans (x.operator.result_change σ)
        obtain ⟨u, rfl⟩ := exists_used x σ xs
        obtain ⟨v, rfl⟩ := exists_used x σ ys
        let θ : OpenAssignment ((change (CollectionSplices.extend cs) (claims H) σ).frame
            (EqualityForm.sides x)).arity B.arity Γ :=
          fun n => match n with
            | .inl i => u i
            | .inr i => v i
        obtain ⟨asked, concluded⟩ := instance_congr x σ θ
        exact made (.congr x) σ θ asked concluded
end Instances

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
