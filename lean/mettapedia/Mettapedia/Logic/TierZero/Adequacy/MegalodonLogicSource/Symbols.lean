module

public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.Telescopes

/-!
# The symbols of a theory of the page

Besides the four operations of the core, a term of the page uses the further operations of its theory and the names of
the frame that it is written over, such as the constants of an environment. Both are symbols here: a symbol has
arguments, which it may take below binders, and a value (`Symbol.use`).

As a function of its arguments a symbol is a closed term (`function`). In a set of sequents with the core's inferences
and those of equality, a symbol with arguments equals its function applied to them (`function_applied`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query)
open FamilyFormation (Equality EqualIn EqualArgs)

variable {ks : List (Scheme H Constructor)} {V : Type} {B : Frame (Constructor.signature (Terms ks) V)}
  {Γ Δ : List (Ty H V)}

/-! ## Closed terms -/

/-- A closed term, in a context. -/
def inContext (Γ : List (Ty H V)) {s : Ty H V} (t : T B [] s) : T B Γ s :=
  bind (S := Ops B) (Γ := []) (Δ := Γ) (fun _ x => nomatch x) t

theorem bind_inContext (σ : Sub (Ops B) Γ Δ) {s : Ty H V} (t : T B [] s) :
    bind σ (inContext Γ t) = inContext Δ t :=
  (bind_comp (S := Ops B) (Γ := []) _ σ t).trans
    (congrArg (fun σ => bind (S := Ops B) (Γ := []) (Δ := Δ) σ t) (funext fun _ => funext fun x => nomatch x))

/-! ## Symbols -/

variable (B) in
/-- **A symbol**: a further operation, at sorts for its parameters, or a name of the frame. -/
inductive Symbol
  | operation (k : Fin ks.length) (τ : Parameter (ks.get k).names → Ty H V)
  | name (n : B.Names)

namespace Symbol

/-- Its arguments: the sorts that each of them binds, and its own. -/
abbrev arguments : Symbol B → List (List (Ty H V) × Ty H V)
  | .operation k τ => places k τ
  | .name n => (B.arity n).1.map fun s => ([], s)

/-- Its sort. -/
abbrev value : Symbol B → Ty H V
  | .operation k τ => sortOf k τ
  | .name n => (B.arity n).2

/-- The symbol with arguments. -/
def use : (y : Symbol B) → Args (Ops B) y.arguments Γ → T B Γ y.value
  | .operation k τ, xs => Use k τ xs
  | .name n, xs => .op (.inr (.mk n)) xs

theorem bind_use (σ : Sub (Ops B) Γ Δ) (y : Symbol B) (xs : Args (Ops B) y.arguments Γ) :
    bind σ (y.use xs) = y.use (bindArgs σ xs) := by
  cases y <;> rfl

theorem use_equal {D : Query Judged B → Prop} (equality : Equality (js := judgments) D) :
    ∀ (y : Symbol B) {xs ys : Args (Ops B) y.arguments Γ}, EqualArgs (js := judgments) D xs ys →
      EqualIn (js := judgments) D (y.use xs) (y.use ys)
  | .operation k τ, _, _, h => .op equality (.inl ⟨.declared ⟨.inl ⟨k.val + 4, further_lt k⟩, τ⟩, rfl⟩) h
  | .name n, _, _, h => .op equality (.inr (.mk n)) h

end Symbol

/-! ## A symbol as a closed function -/

/-- Terms for the members of a list of places, as the arguments of a symbol. -/
def gather : (places : List (List (Ty H V) × Ty H V)) → Members B id places Γ → Args (Ops B) places Γ
  | [], _ => .nil
  | _ :: places, θ => .cons (θ ⟨0, Nat.succ_pos _⟩) (gather places fun i => θ i.succ)

/-- The arguments of a symbol, one for each place. -/
def pick : {places : List (List (Ty H V) × Ty H V)} → Args (Ops B) places Γ → Members B id places Γ
  | _ :: _, .cons x _, ⟨0, _⟩ => x
  | _ :: _, .cons _ xs, ⟨i + 1, h⟩ => pick xs ⟨i, Nat.lt_of_succ_lt_succ h⟩

theorem gather_pick : ∀ {places : List (List (Ty H V) × Ty H V)} (xs : Args (Ops B) places Γ),
    gather places (pick xs) = xs
  | _, .nil => rfl
  | _, .cons x xs => congrArg (Args.cons x) (gather_pick xs)

theorem bind_gather (σ : Sub (Ops B) Γ Δ) : ∀ {places : List (List (Ty H V) × Ty H V)} (θ : Members B id places Γ),
    bindArgs σ (gather places θ) = gather places fun i => bind (S := Ops B) (liftSub σ (places.get i).1) (θ i)
  | [], _ => rfl
  | _ :: places, θ => congrArg (Args.cons _) (bind_gather σ (places := places) fun i => θ i.succ)

/-- **A symbol as a closed function of its arguments.** -/
def function (y : Symbol B) : T B [] (funs id y.arguments y.value) :=
  LamP id y.arguments (y.use (gather y.arguments (memberTerms B id y.arguments [])))

variable {D : Query Judged B → Prop}

theorem gather_equal : ∀ {places : List (List (Ty H V) × Ty H V)} {θ θ' : Members B id places Γ},
    (∀ i, EqualIn (js := judgments) D (θ i) (θ' i)) →
      EqualArgs (js := judgments) D (gather places θ) (gather places θ')
  | [], _, _, _ => .nil
  | _ :: _, _, _, h => .cons (h ⟨0, Nat.succ_pos _⟩) (gather_equal fun i => h i.succ)

/-- **A symbol with arguments is its function applied to them.** -/
theorem function_applied (closed : Closed D) (equality : Equality (js := judgments) D) (ρ : Sub (Ops B) [] Γ)
    (y : Symbol B) (xs : Args (Ops B) y.arguments Γ) :
    EqualIn (js := judgments) D (AppP (bind ρ (function y)) (pick xs)) (y.use xs) := by
  refine .trans equality (beta_all closed equality ρ (pick xs) _) ?_
  have same : bind (assign ρ (pick xs)) (y.use (gather y.arguments (memberTerms B id y.arguments []))) =
      y.use (gather y.arguments fun i => AppB _ (LamB _ (pick xs i))) :=
    (y.bind_use _ _).trans (congrArg y.use ((bind_gather (assign ρ (pick xs)) (memberTerms B id y.arguments [])).trans
      (congrArg (gather y.arguments) (funext fun i => bind_members ρ (pick xs) i))))
  rw [same]
  have back : y.use xs = y.use (gather y.arguments (pick xs)) := congrArg y.use (gather_pick xs).symm
  rw [back]
  exact y.use_equal equality (gather_equal fun i => AppB_LamB closed equality _ (pick xs i))

end Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
