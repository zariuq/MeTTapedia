module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.SuppliedJudgments

/-!
# Judgments that carry a proof

A table of judgments is split into judgments that are proved and judgments that are tested. `withProofs`
gives every proved judgment a further first argument, the proof, and leaves the tests as they are. `forget`
drops the proof again, and commutes with everything that a derivation does to a judgment.

The second half reads the judgments of an inference that has further unknowns, for the proofs of its
premises, and further variables, for the proofs of their hypotheses.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualAssignment (joinSub weakenSub weakenSub_nil)
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment selfArgs)
open Mettapedia.OSLF.Binding.ContextualFamily.OpenAssignment (act actArgs along alongArgs actArgs_along
  actArgs_cast alongArgs_cast mapArgs_along argsToSub_variables rename_act)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt HypotheticalPremise Sequent)
open SortInstantiation (arities change atContext atContext_strict strictAt)
open GuardedPremises (Local Facts Query supply unit empty liftCaller)
open ParametricSource (ParameterTerms)
open SuppliedJudgments

variable {H : Sorts} {U V : Type} {cs : Schemes H Constructor} {decl tests : Schemes H Relation}

/-! ## The first argument -/

section Arguments
variable {S T : Signature}

/-- The arguments after the first one. -/
def rest {Γ : Ctx S} {a : MetaArity S} {as : List (MetaArity S)} : Args S (a :: as) Γ → Args S as Γ
  | .cons _ xs => xs

theorem exists_first {Γ : Ctx S} {s : S.Srt} {as : List (MetaArity S)} (xs : Args S (([], s) :: as) Γ) :
    ∃ x : Term S Γ s, xs = .cons (bs := []) x (rest xs) := by
  cases xs with
  | cons x xs => exact ⟨x, rfl⟩

theorem rest_bindArgs {Γ Δ : Ctx S} (δ : Sub S Γ Δ) {a : MetaArity S} {as : List (MetaArity S)}
    (xs : Args S (a :: as) Γ) : rest (bindArgs δ xs) = bindArgs δ (rest xs) := by
  cases xs; rfl

theorem rest_renameArgs {Γ Δ : Ctx S} (r : Ren S Γ Δ) {a : MetaArity S} {as : List (MetaArity S)}
    (xs : Args S (a :: as) Γ) : rest (renameArgs r xs) = renameArgs r (rest xs) := by
  cases xs; rfl

theorem rest_mapArgs (F : SigMor S T) {Γ : Ctx S} {Δ : Ctx T} (ν : VarMap F.sortMap Γ Δ) {a : MetaArity S}
    {as : List (MetaArity S)} (xs : Args S (a :: as) Γ) :
    rest (S := T) (a := mapArity F.sortMap a) (as := mapArities F.sortMap as) (mapArgs F ν xs) =
      mapArgs F ν (rest xs) := by
  cases xs; rfl

theorem rest_cast {Γ : Ctx S} {a b : MetaArity S} {as bs : List (MetaArity S)} (h : a :: as = b :: bs)
    (xs : Args S (a :: as) Γ) :
    rest (castArgsArity h xs) = castArgsArity (List.cons.inj h).2 (rest xs) := by
  cases h; rfl

theorem rest_actArgs {X W : Type} {d : W → MetaArity S} {e : X → MetaArity S} {Γ Ξ Δ : Ctx S}
    (a : OpenAssignment d e Γ) (ρ : Sub (ContextualFamily.signature S e) Γ Δ)
    (κ : Sub (ContextualFamily.signature S e) Ξ Δ) {p : MetaArity S} {ps : List (MetaArity S)}
    (xs : Args (ContextualFamily.signature S d) (p :: ps) Ξ) :
    rest (actArgs a ρ κ xs) = actArgs a ρ κ (rest xs) := by
  cases xs; rfl

theorem cast_first {Γ : Ctx S} {s : S.Srt} {as bs : List (MetaArity S)} (h : ([], s) :: as = ([], s) :: bs)
    (x : Term S Γ s) (xs : Args S as Γ) :
    castArgsArity h (.cons (bs := []) x xs) = .cons (bs := []) x (castArgsArity (List.cons.inj h).2 xs) := by
  cases h; rfl
end Arguments

/-! ## Tables of judgments -/

/-- Judgments that are proved, together with judgments that are tested. -/
abbrev table (decl tests : Schemes H Relation) : Schemes H Relation where
  Site := decl.Site ⊕ tests.Site
  entry := Sum.elim decl.entry tests.entry

/-- A declared sort without parameters, for proofs. -/
structure ProofSort (H : Sorts) where
  name : String
  declared : H name = some 0

/-- The sort of proofs over any sort parameters. -/
abbrev ProofSort.at (P : ProofSort H) (V : Type) : Ty H V := .con P.name [] P.declared

/-- Every judgment with a proof as its first argument. -/
abbrev withProofs (P : ProofSort H) (decl : Schemes H Relation) : Schemes H Relation where
  Site := decl.Site
  entry i := ⟨(decl.entry i).names, (decl.entry i).distinct,
    ⟨(decl.entry i).body.label, ⟨"proof", [], P.at _⟩ :: (decl.entry i).body.inputs,
      (decl.entry i).body.outputs⟩⟩

section Judgments
variable {P : ProofSort H} {B : Frame (Constructor.signature cs V)} {Γ Δ : List (Ty H V)}

/-- A proved judgment, in the table that also has the tests. -/
def plain (j : JudgmentAt (arities cs decl V) B Γ) : JudgmentAt (arities cs (table decl tests) V) B Γ :=
  ⟨⟨.inl j.head.index, j.head.arguments⟩, j.arguments⟩

/-- A test, in the table that also has the proved judgments. -/
def tested (j : JudgmentAt (arities cs tests V) B Γ) : JudgmentAt (arities cs (table decl tests) V) B Γ :=
  ⟨⟨.inr j.head.index, j.head.arguments⟩, j.arguments⟩

/-- A judgment with its proof. -/
def asked (p : Term (ParameterTerms cs B) Γ (P.at V)) (j : JudgmentAt (arities cs decl V) B Γ) :
    JudgmentAt (arities cs (table (withProofs P decl) tests) V) B Γ :=
  ⟨⟨.inl j.head.index, j.head.arguments⟩, .cons (bs := []) p j.arguments⟩

/-- A proof for a judgment that is proved; a test stays as it is. -/
def decorate (p : Term (ParameterTerms cs B) Γ (P.at V)) :
    JudgmentAt (arities cs (table decl tests) V) B Γ →
      JudgmentAt (arities cs (table (withProofs P decl) tests) V) B Γ
  | ⟨⟨.inl i, τ⟩, xs⟩ => ⟨⟨.inl i, τ⟩, .cons (bs := []) p xs⟩
  | ⟨⟨.inr e, τ⟩, xs⟩ => ⟨⟨.inr e, τ⟩, xs⟩

/-- **The judgment without its proof.** -/
def forget : JudgmentAt (arities cs (table (withProofs P decl) tests) V) B Γ →
    JudgmentAt (arities cs (table decl tests) V) B Γ
  | ⟨⟨.inl i, τ⟩, xs⟩ => ⟨⟨.inl i, τ⟩, rest xs⟩
  | ⟨⟨.inr e, τ⟩, xs⟩ => ⟨⟨.inr e, τ⟩, xs⟩

theorem forget_decorate (p : Term (ParameterTerms cs B) Γ (P.at V)) :
    ∀ j : JudgmentAt (arities cs (table decl tests) V) B Γ, forget (decorate p j) = j
  | ⟨⟨.inl _, _⟩, _⟩ => rfl
  | ⟨⟨.inr _, _⟩, _⟩ => rfl

/-- The judgments that forget to a proved judgment are that judgment with some proof. -/
theorem forget_eq_plain {j' : JudgmentAt (arities cs (table (withProofs P decl) tests) V) B Γ}
    {j : JudgmentAt (arities cs decl V) B Γ} (same : forget j' = plain j) :
    ∃ p, j' = asked p j := by
  have given : ∃ p, j' = decorate p (forget j') := by
    obtain ⟨⟨i, τ⟩, xs⟩ := j'
    cases i with
    | inl i =>
        obtain ⟨p, first⟩ := exists_first (S := ParameterTerms cs B) (s := P.at V) (as := arities cs decl V ⟨i, τ⟩) xs
        exact ⟨p, congrArg (JudgmentAt.mk _) first⟩
    | inr e => cases same
  obtain ⟨p, given⟩ := given
  rw [same] at given
  exact ⟨p, given⟩

/-- A test forgets to itself only. -/
theorem forget_eq_tested {j' : JudgmentAt (arities cs (table (withProofs P decl) tests) V) B Γ}
    {j : JudgmentAt (arities cs tests V) B Γ} (same : forget j' = tested j) : j' = tested j := by
  obtain ⟨⟨i, τ⟩, xs⟩ := j'
  obtain ⟨⟨k, μ⟩, ys⟩ := j
  cases i with
  | inl i => cases same
  | inr e => cases same; rfl

theorem forget_renamed (r : Ren (ParameterTerms cs B) Γ Δ) :
    ∀ j : JudgmentAt (arities cs (table (withProofs P decl) tests) V) B Γ,
      forget (renamed r j) = renamed r (forget j)
  | ⟨⟨.inl _, _⟩, xs⟩ => congrArg (JudgmentAt.mk _) (rest_renameArgs r xs)
  | ⟨⟨.inr _, _⟩, _⟩ => rfl

theorem forget_weaken (bs : List (Ty H V))
    (j : JudgmentAt (arities cs (table (withProofs P decl) tests) V) B Γ) :
    forget (j.weaken bs) = (forget j).weaken bs := by
  rw [weaken_eq, weaken_eq, forget_renamed]

end Judgments

/-! ## Supplying a judgment that carries a proof -/

section Supply
variable {P : ProofSort H} {A : Frame (Constructor.signature cs U)} {B : Frame (Constructor.signature cs V)}
  {Ω Δ Ξ : List (Ty H V)} (σ : U → Ty H V)
  (θ : OpenAssignment ((change cs (table decl tests) σ).frame A).arity B.arity Ω)

theorem forget_supply (ρ : Local B Ω Δ) (κ : Local B Ξ Δ) :
    ∀ j : JudgmentAt (arities cs (table (withProofs P decl) tests) V)
        ((change cs (table (withProofs P decl) tests) σ).frame A) Ξ,
      forget (supply (rs := table (withProofs P decl) tests) θ ρ κ j) =
        supply (rs := table decl tests) θ ρ κ (forget j)
  | ⟨⟨.inl _, _⟩, xs⟩ => congrArg (JudgmentAt.mk _) (rest_actArgs θ ρ κ xs)
  | ⟨⟨.inr _, _⟩, _⟩ => rfl

theorem forget_mapped {Θ : List (Ty H U)} (ν : VarMap (Ty.subst σ) Θ Δ) :
    ∀ j : JudgmentAt (arities cs (table (withProofs P decl) tests) U) A Θ,
      forget (mapped σ ν j) = mapped σ ν (forget j)
  | ⟨⟨.inl i, τ⟩, xs⟩ => by
      refine congrArg (JudgmentAt.mk _) ?_
      refine (rest_cast _ _).trans ?_
      exact congrArg _ (rest_mapArgs ((Constructor.change cs σ).withFamily A.arity) ν xs)
  | ⟨⟨.inr _, _⟩, _⟩ => rfl

theorem forget_answer (j : JudgmentAt (arities cs (table (withProofs P decl) tests) U) A []) :
    forget (answer (rs := table (withProofs P decl) tests) σ θ j) =
      answer (rs := table decl tests) σ θ (forget j) := by
  refine (forget_supply σ θ _ _ _).trans ?_
  refine congrArg (supply (rs := table decl tests) θ _ _) ?_
  rw [atContext_strict, atContext_strict]
  exact forget_mapped σ (mapVar (Ty.subst σ)) j

/-- A term of a premise, once sorts and values are supplied. -/
def readTerm (σ : U → Ty H V)
    (θ : OpenAssignment ((Constructor.change cs σ).toDerived.mapDeclaration A.arity) B.arity Ω)
    (bs : List (Ty H U)) {s : Ty H U} (t : Term (ParameterTerms cs A) (bs ++ []) s) :
    Term (ParameterTerms cs B) (bs.map (Ty.subst σ) ++ Ω) (s.subst σ) :=
  act θ (liftCaller (bs.map (Ty.subst σ)) (unit B)) (unit B)
    (mapTerm ((Constructor.change cs σ).withFamily A.arity) (image σ bs) t)

theorem actArgs_first {S : Signature} {X W : Type} {d : W → MetaArity S} {e : X → MetaArity S}
    {Γ Ξ Δ : Ctx S} (a : OpenAssignment d e Γ) (ρ : Sub (ContextualFamily.signature S e) Γ Δ)
    (κ : Sub (ContextualFamily.signature S e) Ξ Δ) {s : S.Srt} {ps : List (MetaArity S)}
    (x : Term (ContextualFamily.signature S d) Ξ s) (xs : Args (ContextualFamily.signature S d) ps Ξ) :
    actArgs a ρ κ (.cons (bs := []) x xs) = .cons (bs := []) (act a ρ κ x) (actArgs a ρ κ xs) := by
  simp only [actArgs, weakenSub_nil]
  rfl

/-- The proof of a judgment is read like every other term. -/
theorem read_decorate (bs : List (Ty H U)) (p : Term (ParameterTerms cs A) (bs ++ []) (P.at U)) :
    ∀ j : JudgmentAt (arities cs (table decl tests) U) A (bs ++ []),
      read (rs := table (withProofs P decl) tests) σ θ bs (decorate p j) =
        decorate (P := P) (readTerm σ θ bs p) (read (rs := table decl tests) σ θ bs j)
  | ⟨⟨.inl i, τ⟩, xs⟩ => by
      refine congrArg (JudgmentAt.mk _) ?_
      refine (congrArg (actArgs θ _ _) (cast_first (S := ContextualFamily.signature (Constructor.signature cs V)
        ((Constructor.change cs σ).toDerived.mapDeclaration A.arity)) (s := P.at V) _ _ _)).trans ?_
      exact actArgs_first θ _ _ _ _
  | ⟨⟨.inr _, _⟩, _⟩ => rfl

theorem read_asked (bs : List (Ty H U)) (p : Term (ParameterTerms cs A) (bs ++ []) (P.at U))
    (j : JudgmentAt (arities cs decl U) A (bs ++ [])) :
    read (rs := table (withProofs P decl) tests) σ θ bs (asked p j) =
      asked (P := P) (readTerm σ θ bs p) (read (rs := decl) σ θ bs j) :=
  read_decorate σ θ bs p (plain j)

end Supply

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
