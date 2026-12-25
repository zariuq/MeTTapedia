module

public import Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.SimpleTypesSymbols
public import Mettapedia.GSLT.Compilation.Correctness.FamilyReadings

/-!
# Inferences written with the symbols of another definition

One and the same inference can be written in two definitions that differ in their operations. Its unknowns are the same,
and each operation of the one text is an operation of the other text (`Operations`, `Operations.reading`).

`holds_of_same`: a change of symbols `f` takes sequents over the first definition to sequents over the second one. Let
it take each operation with which the inference is written in the first definition to the operation with which it is
written in the second one. If the second inference holds of a set of sequents, then the first one holds of the sequents
that `f` takes into this set.

So an inference that two definitions share need not be looked at again when one of them is compared with the other. The
theorem is about inferences whose premises are judgments; tests of a page, such as that a variable is fresh, are not
translated here (`Plain`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.SimpleTypes
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualAssignment (joinSub weakenSub)
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.OSLF.Binding.ContextualFamily.OpenAssignment (act actArgs)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt HypotheticalPremise Sequent)
open ParametricSource (ParameterTerms Condition frame)
open GuardedPremises (Query Facts Requires unit empty supply request liftCaller)
open SortInstantiation (arities change strictAt strictUnder)
open FamilyFormation (Reading premise_strict conclusion_strict)
open ParametricDecode (Declarations)

variable {K : Sorts} {U V : Type} {cs cs₁ cs₂ : Schemes K Constructor} {rs : Schemes K Relation}

/-! ## Values and variables under a change of symbols -/

namespace Symbols
variable {B : Frame (Constructor.signature cs₁ V)} {B' : Frame (Constructor.signature cs₂ V)} (f : Symbols B B')
  {Γ Δ : List (Ty K V)}

theorem args_cast {as bs : List (List (Ty K V) × Ty K V)} (same : as = bs) (xs : Args (ParameterTerms cs₁ B) as Γ) :
    f.args (castArgsArity (T := ParameterTerms cs₁ B) same xs) =
      castArgsArity (T := ParameterTerms cs₂ B') same (f.args xs) := by
  subst same
  rfl

theorem weakenVar_terms {c : Ty K V} : (bs : List (Ty K V)) → (x : Var Γ c) →
    weakenVar (S := ParameterTerms cs₁ B) bs x = weakenVar (S := ParameterTerms cs₂ B') bs x
  | [], _ => rfl
  | _ :: bs, x => congrArg Var.succ (weakenVar_terms bs x)

/-- There is no variable in the empty context. -/
theorem empty_term : (fun s x => f.term (empty B (Δ := Γ) s x)) = empty B' := funext fun _ => funext fun x => nomatch x

/-- What a caller supplies, below new variables. -/
theorem weakenSub_term (bs : List (Ty K V)) (ρ : Sub (ParameterTerms cs₁ B) Γ Δ) :
    (fun s x => f.term (weakenSub (S := ParameterTerms cs₁ B) bs ρ s x)) =
      weakenSub (S := ParameterTerms cs₂ B') bs fun s x => f.term (ρ s x) :=
  funext fun s => funext fun x => (f.term_rename _ (ρ s x)).trans
    (congrArg (fun r => rename (S := ParameterTerms cs₂ B') r (f.term (ρ s x)))
      (funext fun _ => funext fun y => weakenVar_terms (B := B) (B' := B') bs y))

theorem joinSub_term : (bs : List (Ty K V)) → (τ : Sub (ParameterTerms cs₁ B) bs Δ) →
    (ρ : Sub (ParameterTerms cs₁ B) Γ Δ) → (fun s x => f.term (joinSub (S := ParameterTerms cs₁ B) τ ρ s x)) =
      joinSub (S := ParameterTerms cs₂ B') (fun s x => f.term (τ s x)) fun s x => f.term (ρ s x)
  | [], _, _ => rfl
  | _ :: bs, τ, ρ => by
    funext s x
    cases x with
    | zero => rfl
    | succ x => exact congrFun (congrFun (joinSub_term bs (fun r v => τ r (.succ v)) ρ) s) x

theorem argsToSub_term : {bs : List (Ty K V)} →
    (xs : Args (ParameterTerms cs₁ B) (bs.map fun s => ([], s)) Γ) → (s : Ty K V) → (x : Var bs s) →
      f.term (argsToSub (S := ParameterTerms cs₁ B) xs s x) =
        argsToSub (S := ParameterTerms cs₂ B') (f.args xs) s x
  | [], _, _, x => nomatch x
  | _ :: _, .cons _ _, _, .zero => rfl
  | _ :: _, .cons _ xs, s, .succ x => argsToSub_term xs s x
end Symbols

/-! ## The text of an inference -/

/-- **Operations of one definition as operations of another**, with the same sort and the same places for arguments. -/
structure Operations (cs cs' : Schemes K Constructor) (U : Type) where
  op : {s : Ty K U} → (Constructor.signature cs U).Op s → (Constructor.signature cs' U).Op s
  places : ∀ {s : Ty K U} (o : (Constructor.signature cs U).Op s),
    ((Constructor.signature cs U).arity o : List (List (Ty K U) × Ty K U)) = (Constructor.signature cs' U).arity (op o)

namespace Operations

/-- The operations of a definition as they are. -/
def same (cs : Schemes K Constructor) (U : Type) : Operations cs cs U := ⟨fun o => o, fun _ => rfl⟩

variable {cs' : Schemes K Constructor} (ι : Operations cs cs' U) {F : Frame (Constructor.signature cs U)}

/-- The same unknowns, in a text with the other operations. -/
abbrev moved (F : Frame (Constructor.signature cs U)) : Frame (Constructor.signature cs' U) := ⟨F.Names, F.arity⟩

/-- An unknown stays, and an operation is written as the other one. -/
def symbols (F : Frame (Constructor.signature cs U)) : Symbols F (moved (cs' := cs') F) where
  op
    | .inl o => .inl (ι.op o)
    | .inr (.mk n) => .inr (.mk n)
  places
    | .inl o => ι.places o
    | .inr (.mk _) => rfl

/-- A premise with the other operations. -/
def premise (q : HypotheticalPremise (arities cs rs U) F []) :
    HypotheticalPremise (arities cs' rs U) (moved (cs' := cs') F) [] :=
  ⟨q.binders, q.hypotheses.map (ι.symbols F).judgment, (ι.symbols F).judgment q.judgment⟩

mutual
theorem same_term {Γ : List (Ty K U)} {s : Ty K U} :
    (t : Term (ParameterTerms cs F) Γ s) → ((same cs U).symbols F).term t = t
  | .var _ => rfl
  | .op (.inl o) xs => congrArg (Term.op (S := ParameterTerms cs F) (.inl o)) (same_args xs)
  | .op (.inr (.mk n)) xs => congrArg (Term.op (S := ParameterTerms cs F) (.inr (.mk n))) (same_args xs)

theorem same_args {places : List (List (Ty K U) × Ty K U)} {Γ : List (Ty K U)} :
    (xs : Args (ParameterTerms cs F) places Γ) → ((same cs U).symbols F).args xs = xs
  | .nil => rfl
  | .cons x xs => congrArg₂ Args.cons (same_term x) (same_args xs)
end

theorem same_judgment {Γ : List (Ty K U)} (j : JudgmentAt (arities cs rs U) F Γ) :
    ((same cs U).symbols F).judgment j = j :=
  congrArg (JudgmentAt.mk j.head) (same_args j.arguments)

theorem same_premise (q : HypotheticalPremise (arities cs rs U) F []) : (same cs U).premise q = q := by
  obtain ⟨binders, hypotheses, judgment⟩ := q
  exact congrArg₂ (HypotheticalPremise.mk binders)
    ((List.map_congr_left fun j _ => same_judgment j).trans (List.map_id _)) (same_judgment judgment)
end Operations

/-! ## The text at chosen sorts and values -/

/-- Terms with the same operation and the same arguments are the same, however the places of the arguments are given. -/
theorem op_same {S : Signature} {Γ : List S.Srt} {s : S.Srt} {o o' : S.Op s} (same : o = o')
    {as : List (List S.Srt × S.Srt)} (h : as = S.arity o) (h' : as = S.arity o') (xs : Args S as Γ) :
    Term.op o (castArgsArity (T := S) h xs) = Term.op o' (castArgsArity (T := S) h' xs) := by
  subst same
  rfl

theorem Symbols.term_op {B : Frame (Constructor.signature cs₁ V)} {B' : Frame (Constructor.signature cs₂ V)}
    (f : Symbols B B') {Γ : List (Ty K V)} {s : Ty K V} (o : (ParameterTerms cs₁ B).Op s)
    {as : List (List (Ty K V) × Ty K V)} (h : as = (ParameterTerms cs₁ B).arity o)
    (xs : Args (ParameterTerms cs₁ B) as Γ) :
    f.term (.op o (castArgsArity (T := ParameterTerms cs₁ B) h xs)) =
      .op (f.op o) (castArgsArity (T := ParameterTerms cs₂ B') (h.trans (f.places o)) (f.args xs)) := by
  subst h
  rfl

/-! ### There and back -/

namespace Symbols
variable {B : Frame (Constructor.signature cs₁ V)} {B' : Frame (Constructor.signature cs₂ V)} (f : Symbols B B')
  (g : Symbols B' B)

/-- `g` takes every symbol back to the one from which `f` came. -/
def Undoes : Prop := ∀ {s : Ty K V} (o : (ParameterTerms cs₁ B).Op s), g.op (f.op o) = o

variable {f g}

mutual
theorem term_undone (undoes : Undoes f g) : ∀ {Γ : List (Ty K V)} {s : Ty K V} (t : Term (ParameterTerms cs₁ B) Γ s),
    g.term (f.term t) = t
  | _, _, .var _ => rfl
  | _, _, .op o xs => (g.term_op (f.op o) (f.places o) (f.args xs)).trans
      ((congrArg (fun ys => Term.op (S := ParameterTerms cs₁ B) (g.op (f.op o))
        (castArgsArity (T := ParameterTerms cs₁ B) _ ys)) (args_undone undoes xs)).trans (op_same (undoes o) _ rfl xs))

theorem args_undone (undoes : Undoes f g) : ∀ {places : List (List (Ty K V) × Ty K V)} {Γ : List (Ty K V)}
    (xs : Args (ParameterTerms cs₁ B) places Γ), g.args (f.args xs) = xs
  | _, _, .nil => rfl
  | _, _, .cons (bs := bs) x xs =>
    congrArg₂ (Args.cons (S := ParameterTerms cs₁ B) (bs := bs)) (term_undone undoes x) (args_undone undoes xs)
end

theorem judgment_undone (undoes : Undoes f g) {Γ : List (Ty K V)} (j : JudgmentAt (arities cs₁ rs V) B Γ) :
    g.judgment (f.judgment j) = j := congrArg (JudgmentAt.mk j.head) (args_undone undoes j.arguments)

theorem facts_undone (undoes : Undoes f g) {Γ : List (Ty K V)} (hs : Facts rs B Γ) : g.facts (f.facts hs) = hs :=
  List.map_map.trans ((List.map_congr_left fun j _ => judgment_undone undoes j).trans (List.map_id hs))

/-- **A sequent that is taken there and back is the same sequent.** -/
theorem sequent_undone (undoes : Undoes f g) (q : Query rs B) : g.sequent (f.sequent q) = q :=
  congrArg₂ (Sequent.mk (arity := arities cs₁ rs V) (F := B) q.context) (facts_undone undoes q.hypotheses)
    (judgment_undone undoes q.conclusion)
end Symbols

section
variable {cs' : Schemes K Constructor} {F : Frame (Constructor.signature cs U)} (ι : Operations cs cs' U)
  {D : Frame (Constructor.signature cs' V)} (σ : U → Ty K V) {Ω : List (Ty K V)}
  (θ : OpenAssignment ((change cs' rs σ).frame (Operations.moved (cs' := cs') F)).arity D.arity Ω)
  {Γ : List (Ty K U)} {Ξ Δ : List (Ty K V)} (ν : VarMap (Ty.subst σ) Γ Ξ) (ρ : Sub (ParameterTerms cs' D) Ω Δ)
  (κ : Sub (ParameterTerms cs' D) Ξ Δ)

/-- A term of the text, written with the operations `ι`, at chosen sorts and values. -/
def valueAt {s : Ty K U} (t : Term (ParameterTerms cs F) Γ s) : Term (ParameterTerms cs' D) Δ (s.subst σ) :=
  act θ ρ κ (mapTerm ((Constructor.change cs' σ).withFamily (Operations.moved (cs' := cs') F).arity) ν
    ((ι.symbols F).term t))

/-- Arguments in the text at chosen sorts and values. -/
def valuesAt {as : List (List (Ty K U) × Ty K U)} (xs : Args (ParameterTerms cs F) as Γ) :
    Args (ParameterTerms cs' D) (mapArities (Ty.subst σ) as) Δ :=
  actArgs θ ρ κ (mapArgs ((Constructor.change cs' σ).withFamily (Operations.moved (cs' := cs') F).arity) ν
    ((ι.symbols F).args xs))

/-- How the places of the arguments are given does not matter for their values. -/
theorem valuesAt_cast {as bs : List (List (Ty K U) × Ty K U)} {ds : List (List (Ty K V) × Ty K V)} (first : as = bs)
    (second : mapArities (Ty.subst σ) bs = ds) (xs : Args (ParameterTerms cs F) as Γ) :
    actArgs θ ρ κ (castArgsArity (T := ParameterTerms cs' ((change cs' rs σ).frame (Operations.moved (cs' := cs') F)))
        second (mapArgs ((Constructor.change cs' σ).withFamily (Operations.moved (cs' := cs') F).arity) ν
          (castArgsArity (T := ParameterTerms cs' (Operations.moved (cs' := cs') F)) first ((ι.symbols F).args xs)))) =
      castArgsArity (T := ParameterTerms cs' D) ((congrArg (mapArities (Ty.subst σ)) first).trans second)
        (valuesAt ι σ θ ν ρ κ xs) := by
  subst first second
  rfl

theorem valueAt_op {s : Ty K U} (o : (Constructor.signature cs U).Op s)
    (xs : Args (ParameterTerms cs F) ((Constructor.signature cs U).arity o) Γ) :
    valueAt ι σ θ ν ρ κ (.op (.inl o) xs) = .op (.inl ((Constructor.change cs' σ).opMap (ι.op o)))
      (castArgsArity (T := ParameterTerms cs' D) ((congrArg (mapArities (Ty.subst σ)) (ι.places o)).trans
        ((Constructor.change cs' σ).carriesArity (ι.op o)).symm) (valuesAt ι σ θ ν ρ κ xs)) :=
  congrArg (Term.op (S := ParameterTerms cs' D) (.inl ((Constructor.change cs' σ).opMap (ι.op o))))
    (valuesAt_cast ι σ θ ν ρ κ (ι.places o) _ xs)

theorem valueAt_unknown (n : F.Names)
    (xs : Args (ParameterTerms cs F) ((F.arity n).1.map fun s => ([], s)) Γ) :
    valueAt ι σ θ ν ρ κ (.op (.inr (.mk n)) xs) = bind (S := ParameterTerms cs' D)
      (joinSub (S := ParameterTerms cs' D) (argsToSub (S := ParameterTerms cs' D)
        (castArgsArity (T := ParameterTerms cs' D) (mapFlatArity (Ty.subst σ) (F.arity n).1)
          (valuesAt ι σ θ ν ρ κ xs))) ρ) (θ n) :=
  congrArg (fun ys => bind (S := ParameterTerms cs' D) (joinSub (S := ParameterTerms cs' D)
      (argsToSub (S := ParameterTerms cs' D) ys) ρ) (θ n))
    (valuesAt_cast (ds := ((F.arity n).1.map (Ty.subst σ)).map fun s => ([], s)) ι σ θ ν ρ κ rfl
      (mapFlatArity (S := Constructor.signature cs U) (T := Constructor.signature cs' V) (Ty.subst σ) (F.arity n).1) xs)
end

/-! ## Both texts at the same sorts and values -/

section
variable {F : Frame (Constructor.signature cs U)} (ι₁ : Operations cs cs₁ U) (ι₂ : Operations cs cs₂ U)
  {B : Frame (Constructor.signature cs₁ V)} {B' : Frame (Constructor.signature cs₂ V)} (f : Symbols B B')
  (σ : U → Ty K V) {Ω : List (Ty K V)}

/-- **The change of symbols takes each operation of the first text to that of the second one**, with the sort arguments
that an instance chooses. -/
def Agree : Prop :=
  ∀ {s : Ty K U} (o : (Constructor.signature cs U).Op s),
    f.op (.inl ((Constructor.change cs₁ σ).opMap (ι₁.op o))) = .inl ((Constructor.change cs₂ σ).opMap (ι₂.op o))

variable (θ : OpenAssignment ((change cs₁ rs σ).frame (Operations.moved (cs' := cs₁) F)).arity B.arity Ω)

/-- The values of the unknowns, written with the other symbols. -/
abbrev valuesIn : OpenAssignment ((change cs₂ rs σ).frame (Operations.moved (cs' := cs₂) F)).arity B'.arity Ω :=
  fun n => f.term (θ n)

variable {ι₁ ι₂ f σ}

mutual
/-- **A value in the first text goes over into the value in the second one.** -/
theorem term_valueAt (agree : Agree ι₁ ι₂ f σ) : ∀ {Γ : List (Ty K U)} {Ξ Δ : List (Ty K V)} {s : Ty K U}
    (ν : VarMap (Ty.subst σ) Γ Ξ) (ρ : Sub (ParameterTerms cs₁ B) Ω Δ) (κ : Sub (ParameterTerms cs₁ B) Ξ Δ)
    (t : Term (ParameterTerms cs F) Γ s), f.term (valueAt ι₁ σ θ ν ρ κ t) =
      valueAt ι₂ σ (valuesIn f σ θ) ν (fun s x => f.term (ρ s x)) (fun s x => f.term (κ s x)) t
  | _, _, _, _, _, _, _, .var _ => rfl
  | _, _, _, _, ν, ρ, κ, .op (.inl o) xs =>
    (congrArg f.term (valueAt_op ι₁ σ θ ν ρ κ o xs)).trans ((f.term_op _ _ _).trans
      ((congrArg (fun ys => Term.op (S := ParameterTerms cs₂ B') _ (castArgsArity (T := ParameterTerms cs₂ B') _ ys))
        (args_valuesAt agree ν ρ κ xs)).trans ((op_same (agree o) _ _ _).trans
          (valueAt_op ι₂ σ (valuesIn f σ θ) ν _ _ o xs).symm)))
  | _, _, _, _, ν, ρ, κ, .op (.inr (.mk n)) xs =>
    (congrArg f.term (valueAt_unknown ι₁ σ θ ν ρ κ n xs)).trans ((f.term_bind _ (θ n)).trans
      ((congrArg (fun τ => bind (S := ParameterTerms cs₂ B') τ (f.term (θ n))) ((f.joinSub_term _ _ ρ).trans
        (congrArg (fun τ => joinSub (S := ParameterTerms cs₂ B') τ fun s x => f.term (ρ s x))
          (funext fun s => funext fun x => (f.argsToSub_term _ s x).trans
            (congrArg (fun ys => argsToSub (S := ParameterTerms cs₂ B') ys s x) ((f.args_cast _ _).trans
              (congrArg (castArgsArity (T := ParameterTerms cs₂ B') _) (args_valuesAt agree ν ρ κ xs)))))))).trans
        (valueAt_unknown ι₂ σ (valuesIn f σ θ) ν _ _ n xs).symm))

theorem args_valuesAt (agree : Agree ι₁ ι₂ f σ) : ∀ {as : List (List (Ty K U) × Ty K U)} {Γ : List (Ty K U)}
    {Ξ Δ : List (Ty K V)} (ν : VarMap (Ty.subst σ) Γ Ξ) (ρ : Sub (ParameterTerms cs₁ B) Ω Δ)
    (κ : Sub (ParameterTerms cs₁ B) Ξ Δ) (xs : Args (ParameterTerms cs F) as Γ), f.args (valuesAt ι₁ σ θ ν ρ κ xs) =
      valuesAt ι₂ σ (valuesIn f σ θ) ν (fun s x => f.term (ρ s x)) (fun s x => f.term (κ s x)) xs
  | _, _, _, _, _, _, _, .nil => rfl
  | _, _, _, _, ν, ρ, κ, .cons (bs := bs) x xs =>
    congrArg₂ (Args.cons (S := ParameterTerms cs₂ B') (bs := bs.map (Ty.subst σ)))
      ((term_valueAt agree (liftVarMap (Ty.subst σ) ν bs) _ _ x).trans
        (congrArg₂ (fun ρ' κ' => valueAt ι₂ σ (valuesIn f σ θ) (liftVarMap (Ty.subst σ) ν bs) ρ' κ' x)
          (f.weakenSub_term _ ρ) (f.lift_term κ _)))
      (args_valuesAt agree ν ρ κ xs)
end
end

section
variable {F : Frame (Constructor.signature cs U)} {ι₁ : Operations cs cs₁ U} {ι₂ : Operations cs cs₂ U}
  {B : Frame (Constructor.signature cs₁ V)} {B' : Frame (Constructor.signature cs₂ V)} {f : Symbols B B'}
  {σ : U → Ty K V} {Ω : List (Ty K V)}
  (θ : OpenAssignment ((change cs₁ rs σ).frame (Operations.moved (cs' := cs₁) F)).arity B.arity Ω)
  (agree : Agree ι₁ ι₂ f σ)
include agree

/-- **A judgment of the first text goes over into the judgment of the second one**, at the same sorts and values. -/
theorem judgment_supply {Γ : List (Ty K U)} {Ξ Δ : List (Ty K V)} (scope : Γ.map (Ty.subst σ) = Ξ)
    (ρ : Sub (ParameterTerms cs₁ B) Ω Δ) (κ : Sub (ParameterTerms cs₁ B) Ξ Δ) (j : JudgmentAt (arities cs rs U) F Γ) :
    f.judgment (supply θ ρ κ (scope ▸ strictAt σ ((ι₁.symbols F).judgment j))) =
      supply (valuesIn f σ θ) (fun s x => f.term (ρ s x)) (fun s x => f.term (κ s x))
        (scope ▸ strictAt σ ((ι₂.symbols F).judgment j)) := by
  subst scope
  refine congrArg (JudgmentAt.mk (j.head.subst σ)) ?_
  exact (congrArg f.args (valuesAt_cast ι₁ σ θ (mapVar (Ty.subst σ)) ρ κ rfl
    (Occurrence.arity_subst Relation.fields σ j.head).symm j.arguments)).trans ((f.args_cast _ _).trans
      ((congrArg (castArgsArity (T := ParameterTerms cs₂ B') _) (args_valuesAt θ agree _ ρ κ j.arguments)).trans
        (valuesAt_cast ι₂ σ (valuesIn f σ θ) (mapVar (Ty.subst σ)) _ _ rfl _ j.arguments).symm))

omit agree in
theorem supply_congr {cs : Schemes K Constructor} {F B : Frame (Constructor.signature cs V)} {Ω Ξ Δ : List (Ty K V)}
    (θ : OpenAssignment F.arity B.arity Ω) {ρ ρ' : Sub (ParameterTerms cs B) Ω Δ}
    {κ κ' : Sub (ParameterTerms cs B) Ξ Δ} (h : ρ = ρ') (k : κ = κ') (j : JudgmentAt (arities cs rs V) F Ξ) :
    supply θ ρ κ j = supply θ ρ' κ' j := by rw [h, k]

/-- **So does what a premise asks.** -/
theorem sequent_request (hs : Facts rs B Ω) (q : HypotheticalPremise (arities cs rs U) F []) :
    f.sequent (request θ (unit B) (empty B) hs (strictUnder σ (ι₁.premise q))) =
      request (valuesIn f σ θ) (unit B') (empty B') (f.facts hs) (strictUnder σ (ι₂.premise q)) := by
  have said := fun j : JudgmentAt (arities cs rs U) F (q.binders ++ []) =>
    (judgment_supply θ agree (List.map_append (f := Ty.subst σ) (l₁ := q.binders) (l₂ := []))
      (liftCaller (q.binders.map (Ty.subst σ)) (unit B)) (liftSub (empty B) (q.binders.map (Ty.subst σ))) j).trans
      (supply_congr (valuesIn f σ θ) (f.weakenSub_term (q.binders.map (Ty.subst σ)) (unit B))
        ((f.lift_term (empty B) (q.binders.map (Ty.subst σ))).trans
          (congrArg (fun κ => liftSub (S := ParameterTerms cs₂ B') κ (q.binders.map (Ty.subst σ))) f.empty_term)) _)
  refine congrArg₂ (Sequent.mk (arity := arities cs₂ rs V) (F := B') (q.binders.map (Ty.subst σ) ++ Ω)) ?_
    (said q.judgment)
  refine List.map_append.trans (congrArg₂ List.append ?_ (f.facts_weaken (q.binders.map (Ty.subst σ)) hs))
  simp only [strictUnder, Operations.premise, List.map_map]
  exact List.map_map.trans (List.map_congr_left fun j _ => said j)

/-- **An inference written in two definitions.** If its second text holds of a set of sequents at the values that `f`
gives, then its first text holds of the sequents that `f` takes into this set. -/
theorem holds_of_same {D : Query rs B' → Prop} (hs : Facts rs B Ω)
    (premises : List (HypotheticalPremise (arities cs rs U) F [])) (conclusion : JudgmentAt (arities cs rs U) F [])
    (holds : (∀ q ∈ premises, D (request (valuesIn f σ θ) (unit B') (empty B') (f.facts hs)
        (strictUnder σ (ι₂.premise q)))) →
      D ⟨Ω, f.facts hs, supply (valuesIn f σ θ) (unit B') (empty B')
        (strictAt σ ((ι₂.symbols F).judgment conclusion))⟩)
    (asked : ∀ q ∈ premises, D (f.sequent (request θ (unit B) (empty B) hs (strictUnder σ (ι₁.premise q))))) :
    D (f.sequent ⟨Ω, hs, supply θ (unit B) (empty B) (strictAt σ ((ι₁.symbols F).judgment conclusion))⟩) := by
  have said := (judgment_supply (Γ := []) (Ξ := []) θ agree rfl (unit B) (empty B) conclusion).trans
    (supply_congr (valuesIn f σ θ) rfl f.empty_term _)
  exact cast (congrArg (fun j => D ⟨Ω, f.facts hs, j⟩) said.symm)
    (holds fun q mem => cast (congrArg D (sequent_request θ agree hs q)) (asked q mem))
end

/-! ## The inferences of a page -/

section
open ParametricSource (constructors relations)
variable {d : Declarations K}

/-- The premises of an inference that are judgments. -/
def premises (r : Reading d) :
    List (HypotheticalPremise (arities (constructors d) (relations d) (Parameter r.names)) (frame r.scope) []) :=
  r.body.1.filterMap Condition.sequent

/-- **All premises of the inference are judgments.** -/
def Plain (r : Reading d) : Prop := r.body.1 = (premises r).map .claim

/-- The page with the judgments of `d`, and with other operations and inferences. -/
abbrev otherPage (d : Declarations K) (operations : List (Scheme K Constructor))
    (rules : List (Scheme K ParametricDecode.Rule)) : Declarations K := ⟨operations, d.judgments, rules⟩

variable {operations : List (Scheme K Constructor)} {rules : List (Scheme K ParametricDecode.Rule)}

/-- The same inference on the other page. -/
def Operations.reading
    (ι : (U : Type) → Operations (constructors d) (constructors (otherPage d operations rules)) U) (r : Reading d) :
    Reading (otherPage d operations rules) :=
  ⟨r.names, ⟨r.scope.context, r.scope.dependencies, r.scope.captures⟩,
    (premises r).map fun q => .claim ((ι (Parameter r.names)).premise q),
    ((ι (Parameter r.names)).symbols (frame r.scope)).judgment r.body.2⟩

variable [DecidableEq V] {B : Frame (ParametricSource.objects d V)}
  {B' : Frame (ParametricSource.objects (otherPage d operations rules) V)} {C : GuardedPremises.Interpretation B}
  {C' : GuardedPremises.Interpretation B'}
  (ι : (U : Type) → Operations (constructors d) (constructors (otherPage d operations rules)) U)

theorem holds_plain {r : Reading d} (plain : Plain r) {D : Query (relations d) B → Prop} :
    r.Holds B C D ↔ ∀ (Ω : List (Ty K V)) (σ : Parameter r.names → Ty K V)
      (θ : OpenAssignment ((change (constructors d) (relations d) σ).frame (frame r.scope)).arity B.arity Ω)
      (hs : Facts (relations d) B Ω),
        (∀ q ∈ premises r, D (request θ (unit B) (empty B) hs (strictUnder σ q))) →
          D ⟨Ω, hs, supply θ (unit B) (empty B) (strictAt σ r.body.2)⟩ := by
  refine forall_congr' fun Ω => forall_congr' fun σ => forall_congr' fun θ => forall_congr' fun hs =>
    imp_congr ?_ (conclusion_strict σ θ hs _ rfl)
  rw [show r.body.1 = (premises r).map .claim from plain, List.forall_mem_map]
  exact forall_congr' fun q => imp_congr_right fun _ => premise_strict σ θ hs q rfl

theorem holds_reading {r : Reading d} {D : Query (relations d) B' → Prop} :
    (Operations.reading ι r).Holds B' C' D ↔ ∀ (Ω : List (Ty K V)) (σ : Parameter r.names → Ty K V)
      (θ : OpenAssignment ((change (constructors (otherPage d operations rules)) (relations d) σ).frame
        (Operations.moved (cs' := constructors (otherPage d operations rules)) (frame r.scope))).arity B'.arity Ω)
      (hs : Facts (relations d) B' Ω),
        (∀ q ∈ premises r, D (request θ (unit B') (empty B') hs
          (strictUnder σ ((ι (Parameter r.names)).premise q)))) →
          D ⟨Ω, hs, supply θ (unit B') (empty B') (strictAt σ
            (((ι (Parameter r.names)).symbols (frame r.scope)).judgment r.body.2))⟩ := by
  refine forall_congr' fun Ω => forall_congr' fun σ => forall_congr' fun θ => forall_congr' fun hs =>
    imp_congr ?_ (conclusion_strict σ θ hs _ rfl)
  refine List.forall_mem_map.trans (forall_congr' fun q => imp_congr_right fun _ => ?_)
  exact premise_strict σ θ hs _ rfl

/-- **An inference of the page, compared with the same inference on the other page.** -/
theorem holds_of_reading {r : Reading d} (plain : Plain r) (f : Symbols B B') {D : Query (relations d) B' → Prop}
    (agree : ∀ σ : Parameter r.names → Ty K V, Agree (Operations.same _ _) (ι _) f σ)
    (holds : (Operations.reading ι r).Holds B' C' D) : r.Holds B C fun q => D (f.sequent q) := by
  refine (holds_plain plain).mpr fun Ω σ θ hs asked => ?_
  have result := holds_of_same (ι₁ := Operations.same _ _) θ (agree σ) hs (premises r) r.body.2
    ((holds_reading ι).mp holds Ω σ (valuesIn f σ θ) (f.facts hs))
    fun q mem => cast (congrArg (fun q => D (f.sequent (request θ (unit B) (empty B) hs (strictUnder σ q))))
      (Operations.same_premise q).symm) (asked q mem)
  exact cast (congrArg (fun j => D (f.sequent ⟨Ω, hs, supply θ (unit B) (empty B) (strictAt σ j)⟩))
    (Operations.same_judgment r.body.2)) result

theorem reading_of_holds {r : Reading d} (plain : Plain r) (f : Symbols B' B) {D : Query (relations d) B → Prop}
    (agree : ∀ σ : Parameter r.names → Ty K V, Agree (ι _) (Operations.same _ _) f σ)
    (holds : r.Holds B C D) : (Operations.reading ι r).Holds B' C' fun q => D (f.sequent q) := by
  refine (holds_reading ι).mpr fun Ω σ θ hs asked => ?_
  have holds := (holds_plain plain).mp holds Ω σ (valuesIn f σ θ) (f.facts hs)
  refine holds_of_same θ (agree σ) hs (premises r) r.body.2 (fun asked => ?_) asked
  exact cast (congrArg (fun j => D ⟨Ω, f.facts hs, supply (valuesIn f σ θ) (unit B)
      (empty B) (strictAt σ j)⟩) (Operations.same_judgment r.body.2).symm)
    (holds fun q mem => cast (congrArg (fun q => D (request (valuesIn f σ θ) (unit B)
      (empty B) (f.facts hs) (strictUnder σ q))) (Operations.same_premise q)) (asked q mem))
end

end Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.SimpleTypes
