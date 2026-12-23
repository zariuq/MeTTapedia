module

public import Mettapedia.GSLT.Compilation.Correctness.FamilyEquality

/-!
# Writing terms with other symbols

Two definitions with the same sorts and the same judgments can differ in what they call a symbol: what is an operation
in one of them can be a name of the frame in the other. A change of symbols (`Symbols`) gives, for every operation and
every name of the one, an operation or a name of the other with the same sort and the same places for arguments. It
acts on terms, on judgments and on sequents, and leaves the sorts, the variables and the binders as they are.

* It commutes with renaming, substitution and instances (`term_rename`, `term_bind`, `term_inst`).
* If a set of sequents of the second definition is closed under the inferences of equality, then so is the set of the
  sequents of the first that are sent into it (`equality`).

So whether derivations are carried along a change of symbols has to be checked only for the inferences that the
definitions write.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.SimpleTypes
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt)
open ParametricSource (ParameterTerms relationTable)
open GuardedPremises (Query Facts)
open FamilyFormation (equation equations Equality)

variable {K : Sorts} {V : Type} {cs cs' : Schemes K Constructor}
  {B : Frame (Constructor.signature cs V)} {B' : Frame (Constructor.signature cs' V)}

/-- **A change of symbols**: for each operation and each name an operation or a name of the other definition, of the
same sort and with the same places. -/
structure Symbols (B : Frame (Constructor.signature cs V)) (B' : Frame (Constructor.signature cs' V)) where
  op : {s : Ty K V} → (ParameterTerms cs B).Op s → (ParameterTerms cs' B').Op s
  places : ∀ {s : Ty K V} (o : (ParameterTerms cs B).Op s),
    ((ParameterTerms cs B).arity o : List (List (Ty K V) × Ty K V)) = (ParameterTerms cs' B').arity (op o)

namespace Symbols
variable (f : Symbols B B')

/-! ## Terms -/

mutual
/-- A term written with the other symbols. -/
def term : {Γ : List (Ty K V)} → {s : Ty K V} → Term (ParameterTerms cs B) Γ s → Term (ParameterTerms cs' B') Γ s
  | _, _, .var x => .var x
  | _, _, .op o xs => .op (f.op o) (castArgsArity (T := ParameterTerms cs' B') (f.places o) (args xs))

/-- Arguments written with the other symbols. -/
def args : {places : List (List (Ty K V) × Ty K V)} → {Γ : List (Ty K V)} →
    Args (ParameterTerms cs B) places Γ → Args (ParameterTerms cs' B') places Γ
  | _, _, .nil => .nil
  | _, _, .cons (bs := bs) x xs => Args.cons (S := ParameterTerms cs' B') (bs := bs) (term x) (args xs)
end

variable {Γ Δ : List (Ty K V)}

mutual
theorem term_rename {Γ Δ : List (Ty K V)} {s : Ty K V} (r : ∀ s : Ty K V, Var Γ s → Var Δ s) :
    (t : Term (ParameterTerms cs B) Γ s) →
      f.term (rename (S := ParameterTerms cs B) r t) = rename (S := ParameterTerms cs' B') r (f.term t)
  | .var _ => rfl
  | .op o xs => (congrArg (fun ys => Term.op (S := ParameterTerms cs' B') (f.op o)
      (castArgsArity (T := ParameterTerms cs' B') (f.places o) ys)) (args_rename r xs)).trans
        (congrArg (Term.op (S := ParameterTerms cs' B') (f.op o))
          (renameArgs_castArgsArity (T := ParameterTerms cs' B') (f.places o) r (f.args xs)).symm)

theorem args_rename {places : List (List (Ty K V) × Ty K V)} {Γ Δ : List (Ty K V)}
    (r : ∀ s : Ty K V, Var Γ s → Var Δ s) : (xs : Args (ParameterTerms cs B) places Γ) →
      f.args (renameArgs (S := ParameterTerms cs B) r xs) =
        renameArgs (S := ParameterTerms cs' B') r (f.args xs)
  | .nil => rfl
  | .cons (bs := bs) x xs => congrArg₂ (Args.cons (S := ParameterTerms cs' B') (bs := bs))
      (term_rename (liftRen r bs) x) (args_rename r xs)
end

/-- A term below a new variable is written like the term. -/
theorem term_weaken {c s : Ty K V} (t : Term (ParameterTerms cs B) Γ s) :
    f.term (weaken (S := ParameterTerms cs B) (t := c) t) = weaken (S := ParameterTerms cs' B') (f.term t) :=
  f.term_rename _ t

theorem lift_term (σ : Sub (ParameterTerms cs B) Γ Δ) : (bs : List (Ty K V)) →
    (fun s x => f.term (liftSub (S := ParameterTerms cs B) σ bs s x)) =
      liftSub (S := ParameterTerms cs' B') (fun s x => f.term (σ s x)) bs
  | [] => rfl
  | b :: bs => by
    funext s x
    cases x with
    | zero => rfl
    | succ x =>
      exact (f.term_weaken _).trans (congrArg (weaken (S := ParameterTerms cs' B'))
        (congrFun (congrFun (lift_term σ bs) s) x))

mutual
theorem term_bind {Γ Δ : List (Ty K V)} {s : Ty K V} (σ : Sub (ParameterTerms cs B) Γ Δ) :
    (t : Term (ParameterTerms cs B) Γ s) → f.term (bind (S := ParameterTerms cs B) σ t) =
      bind (S := ParameterTerms cs' B') (fun s x => f.term (σ s x)) (f.term t)
  | .var _ => rfl
  | .op o xs => (congrArg (fun ys => Term.op (S := ParameterTerms cs' B') (f.op o)
      (castArgsArity (T := ParameterTerms cs' B') (f.places o) ys)) (args_bind σ xs)).trans
        (congrArg (Term.op (S := ParameterTerms cs' B') (f.op o))
          (bindArgs_castArgsArity (T := ParameterTerms cs' B') (f.places o) _ (f.args xs)).symm)

theorem args_bind {places : List (List (Ty K V) × Ty K V)} {Γ Δ : List (Ty K V)}
    (σ : Sub (ParameterTerms cs B) Γ Δ) : (xs : Args (ParameterTerms cs B) places Γ) →
      f.args (bindArgs (S := ParameterTerms cs B) σ xs) =
        bindArgs (S := ParameterTerms cs' B') (fun s x => f.term (σ s x)) (f.args xs)
  | .nil => rfl
  | .cons (bs := bs) x xs => congrArg₂ (Args.cons (S := ParameterTerms cs' B') (bs := bs))
      ((term_bind (liftSub σ bs) x).trans
        (congrArg (fun κ => bind (S := ParameterTerms cs' B') κ (f.term x)) (f.lift_term σ bs)))
      (args_bind σ xs)
end

/-- **An instance is written as the instance of what is written.** -/
theorem term_inst {c s : Ty K V} (t : Term (ParameterTerms cs B) (c :: Γ) s) (a : Term (ParameterTerms cs B) Γ c) :
    f.term (inst (S := ParameterTerms cs B) t a) = inst (S := ParameterTerms cs' B') (f.term t) (f.term a) := by
  refine (f.term_bind _ t).trans (congrArg (fun κ => bind (S := ParameterTerms cs' B') κ (f.term t)) ?_)
  funext s x
  cases x <;> rfl

/-! ## Judgments and sequents -/

section
variable {rs : Schemes K Relation}

/-- A judgment about the terms written with the other symbols. -/
def judgment (j : JudgmentAt (SortInstantiation.arities cs rs V) B Γ) :
    JudgmentAt (SortInstantiation.arities cs' rs V) B' Γ := ⟨j.head, f.args j.arguments⟩

/-- Moving a variable below others does not depend on the symbols. -/
theorem weakenVar_eq {c : Ty K V} : (bs : List (Ty K V)) → (x : Var Γ c) →
    weakenVar (S := Constructor.signature cs V) bs x = weakenVar (S := Constructor.signature cs' V) bs x
  | [], _ => rfl
  | _ :: bs, x => congrArg Var.succ (weakenVar_eq bs x)

theorem judgment_weaken (bs : List (Ty K V)) (j : JudgmentAt (SortInstantiation.arities cs rs V) B Γ) :
    f.judgment (j.weaken bs) = (f.judgment j).weaken bs :=
  congrArg (JudgmentAt.mk j.head) ((f.args_rename _ j.arguments).trans
    (congrArg (fun r => renameArgs (S := ParameterTerms cs' B') r (f.args j.arguments))
      (funext fun _ => funext fun x => weakenVar_eq bs x)))

/-- Hypotheses written with the other symbols. -/
def facts (hs : Facts rs B Γ) : Facts rs B' Γ := hs.map f.judgment

/-- A sequent written with the other symbols. -/
def sequent (q : Query rs B) : Query rs B' :=
  ⟨q.context, f.facts q.hypotheses, f.judgment q.conclusion⟩

theorem facts_weaken (bs : List (Ty K V)) (hs : Facts rs B Γ) :
    f.facts (hs.map (·.weaken bs)) = (f.facts hs).map (·.weaken bs) := by
  simp only [facts, List.map_map, Function.comp_def, f.judgment_weaken]
end

/-! ## Equality -/

section
variable {js : List (Scheme K ParametricDecode.Judgment)}

theorem judgment_equation {s : Ty K V} (l r : Term (ParameterTerms cs B) Γ s) :
    f.judgment (equation (js := js) l r) = equation (js := js) (f.term l) (f.term r) := rfl

/-- The equations between corresponding arguments are the equations between what is written for them. -/
theorem sequent_equations (hs : Facts (relationTable js) B Γ) : {places : List (List (Ty K V) × Ty K V)} →
    (xs ys : Args (ParameterTerms cs B) places Γ) →
      (equations hs xs ys).map f.sequent = equations (f.facts hs) (f.args xs) (f.args ys)
  | _, .nil, .nil => rfl
  | _, .cons (bs := bs) x xs, .cons y ys => congrArg₂ List.cons
      (congrArg (fun hs => (⟨bs ++ Γ, hs, equation (f.term x) (f.term y)⟩ : Query (relationTable js) B'))
        (f.facts_weaken bs hs))
      (sequent_equations hs xs ys)

theorem equations_cast (hs : Facts (relationTable js) B Γ) {places places' : List (List (Ty K V) × Ty K V)}
    (same : places = places') (xs ys : Args (ParameterTerms cs B) places Γ) :
    equations hs (castArgsArity (T := ParameterTerms cs B) same xs) (castArgsArity (T := ParameterTerms cs B) same ys) =
      equations hs xs ys := by
  subst same
  rfl

/-- **Equality is carried back along a change of symbols.** -/
theorem equality {D : Query (relationTable js) B' → Prop} (e : Equality D) : Equality fun q => D (f.sequent q) where
  refl := fun {_} _ {_} _ => e.refl _ _
  symm h := e.symm h
  trans h k := e.trans h k
  congr {_ hs _} o {xs ys} all := by
    refine e.congr (f.op o) fun q mem => ?_
    have mem := (equations_cast (f.facts hs) (f.places o) (f.args xs) (f.args ys)).trans
      (f.sequent_equations hs xs ys).symm ▸ mem
    obtain ⟨p, inside, rfl⟩ := List.mem_map.mp mem
    exact all p inside
end

end Symbols

end Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.SimpleTypes
