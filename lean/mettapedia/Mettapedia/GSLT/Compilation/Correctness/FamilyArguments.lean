module

public import Mettapedia.GSLT.Compilation.Correctness.FamilyApplication

/-!
# Two explicit dependencies of a binding operation

The list of formal arguments of an unknown is ordered by application.
The surrounding context is ordered by entry under binders. A binary
unknown applied to its outer argument and then its inner one exchanges
the first two positions. A premise that introduces those positions in
the other order keeps them fixed. This matters even at equal sorts.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyFormation

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualAssignment (joinSub)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (unit liftCaller)
open ParametricSource (ParameterTerms)

variable {H : Sorts} {V : Type} {cs : Schemes H Constructor}
  {B : Frame (Constructor.signature cs V)} {Γ : List (Ty H V)} {a b k s : Ty H V}

def exchange {S : Signature} {a b : S.Srt} {Γ : Ctx S} :
    Ren S (a :: b :: Γ) (b :: a :: Γ)
  | _, .zero => .succ .zero
  | _, .succ .zero => .zero
  | _, .succ (.succ v) => .succ (.succ v)

def swapFirst {S : Signature} {a b s : S.Srt} {Γ : Ctx S} (t : Term S (a :: b :: Γ) s) :
    Term S (b :: a :: Γ) s := rename exchange t

theorem swap_twice {S : Signature} {a b s : S.Srt} {Γ : Ctx S} (t : Term S (a :: b :: Γ) s) :
    swapFirst (swapFirst t) = t := by
  unfold swapFirst
  rw [rename_comp]
  refine Eq.trans ?_ (rename_id t)
  refine congrArg (fun r => rename r t) ?_
  funext u v
  match v with
  | .zero | .succ .zero | .succ (.succ _) => rfl

theorem swap_weaken {S : Signature} {a b s : S.Srt} {Γ : Ctx S} (t : Term S (a :: Γ) s) :
    swapFirst (weaken (t := b) t) = rename (liftRen (fun _ x => .succ x) [a]) t := by
  simp only [swapFirst,weaken,rename_comp]
  refine congrArg (fun r => rename r t) ?_
  funext u v
  cases v <;> rfl

/-- Close the outer parameter before introducing a local argument.
Exchanging the parameters first keeps the local one in scope.
Substitution at the original position lifts the supplied parameter. -/
theorem fill_exchanged {S : Signature} {a b s : S.Srt} {Γ : Ctx S}
    (t : Term S (a :: b :: Γ) s) (x : Term S Γ a) :
    Mettapedia.OSLF.Binding.bind (liftSub (extend x) [b]) (swapFirst t) =
      inst t (weaken x) := by
  unfold swapFirst inst
  rw [bind_rename]
  refine congrArg (fun σ => Mettapedia.OSLF.Binding.bind σ t) ?_
  funext u v
  match v with
  | .zero | .succ .zero | .succ (.succ _) => rfl

/-- Apply an unknown to two explicitly supplied terms while two
more variables separate the caller and the application site. -/
def beneathPair {x y : Ty H V} (u : Term (ParameterTerms cs B) (x :: y :: Γ) a)
    (v : Term (ParameterTerms cs B) (x :: y :: Γ) b)
    (t : Term (ParameterTerms cs B) (a :: b :: Γ) s) :
    Term (ParameterTerms cs B) (x :: y :: Γ) s :=
  Mettapedia.OSLF.Binding.bind (joinSub (dependencies := [a,b])
    (argsToSub (S := ParameterTerms cs B) (bs := [a,b])
      (.cons (bs := []) u (.cons (bs := []) v .nil)))
    (liftCaller [x] (liftCaller [y] (unit (Δ := Γ) B))))
    (show Term (ParameterTerms cs B) ([a,b] ++ Γ) s from t)

theorem beneathPair_keep (t : Term (ParameterTerms cs B) (a :: b :: Γ) s) :
    beneathPair (.var .zero) (.var (.succ .zero)) t = t := by
  unfold beneathPair
  refine Eq.trans ?_ (bind_id t)
  refine congrArg (fun σ => Mettapedia.OSLF.Binding.bind σ t) ?_
  funext u v
  match v with
  | .zero | .succ .zero | .succ (.succ _) => rfl

theorem beneathPair_swap (t : Term (ParameterTerms cs B) (a :: b :: Γ) s) :
    beneathPair (.var (.succ .zero)) (.var .zero) t = swapFirst t := by
  unfold beneathPair swapFirst
  refine Eq.trans ?_ (bind_var_eq_rename _ _)
  refine congrArg (fun σ => Mettapedia.OSLF.Binding.bind σ t) ?_
  funext u v
  match v with
  | .zero | .succ .zero | .succ (.succ _) => rfl

def skipPair (x y : Ty H V) (t : Term (ParameterTerms cs B) Γ s) :
    Term (ParameterTerms cs B) (x :: y :: Γ) s :=
  Mettapedia.OSLF.Binding.bind (joinSub (dependencies := [])
    (argsToSub (S := ParameterTerms cs B) .nil)
    (liftCaller [x] (liftCaller [y] (unit (Δ := Γ) B)))) t

theorem skipPair_eq (x y : Ty H V) (t : Term (ParameterTerms cs B) Γ s) :
    skipPair x y t = weaken (S := ParameterTerms cs B) (weaken (S := ParameterTerms cs B) t) := by
  simp only [weaken,rename_comp]
  exact bind_var_eq_rename _ _

/-- A single parameter applied inside two further binders. -/
def underPair {x y : Ty H V} (u : Term (ParameterTerms cs B) (x :: y :: Γ) a)
    (t : Term (ParameterTerms cs B) (a :: Γ) s) :
    Term (ParameterTerms cs B) (x :: y :: Γ) s :=
  Mettapedia.OSLF.Binding.bind (joinSub (dependencies := [a])
    (argsToSub (S := ParameterTerms cs B) (bs := [a]) (.cons (bs := []) u .nil))
    (liftCaller [x] (liftCaller [y] (unit (Δ := Γ) B))))
    (show Term (ParameterTerms cs B) ([a] ++ Γ) s from t)

theorem underPair_eq {x y : Ty H V} (u : Term (ParameterTerms cs B) (x :: y :: Γ) a)
    (t : Term (ParameterTerms cs B) (a :: Γ) s) :
    underPair u t = inst (S := ParameterTerms cs B) (reopenUnder x (reopenUnder y t)) u := by
  unfold underPair inst reopenUnder
  rw [rename_comp,bind_rename]
  refine congrArg (fun σ => Mettapedia.OSLF.Binding.bind σ t) ?_
  funext r v
  cases v <;> rfl

/-- A supplied argument may mention the first binder. When both
arguments are applied under another binder, that new variable cannot
be captured by the substitution. -/
theorem supply_beneath (k : Ty H V) (x : Term (ParameterTerms cs B) (b :: Γ) a)
    (t : Term (ParameterTerms cs B) (a :: b :: Γ) s) :
    beneathPair (x := k) (weaken (S := ParameterTerms cs B) x) (.var (.succ .zero)) t =
      weaken (S := ParameterTerms cs B) (inst (S := ParameterTerms cs B) t x) := by
  unfold beneathPair inst weaken
  rw [rename_bind]
  refine congrArg (fun σ => Mettapedia.OSLF.Binding.bind σ t) ?_
  funext r v
  match v with
  | .zero | .succ .zero | .succ (.succ _) => rfl

theorem underPair_outer (x y : Ty H V) (u : Term (ParameterTerms cs B) Γ a)
    (t : Term (ParameterTerms cs B) (a :: Γ) s) :
    underPair (skipPair x y u) t = skipPair x y (inst (S := ParameterTerms cs B) t u) := by
  rw [underPair_eq,skipPair_eq,skipPair_eq,fill_shifted,fill_shifted]

theorem underPair_first (x : Ty H V) (t : Term (ParameterTerms cs B) (a :: Γ) s) :
    underPair (x := x) (y := a) (.var (.succ .zero)) t =
      weaken (S := ParameterTerms cs B) t := by
  rw [underPair_eq]
  exact (fill_shifted x (.var .zero) (reopenUnder a t)).trans (by
    rw [fill_reopened]
    exact congrArg (fun r => weaken (S := ParameterTerms cs B) r) (writtenAtVar_eq t))


/-- The extra binder lies between a distinguished variable and
the surrounding context. An argument mentioning the distinguished
variable therefore reopens, rather than shifting indiscriminately. -/
theorem nested_argument (k : Ty H V)
    (u : Term (ParameterTerms cs B) (a :: Γ) b)
    (t : Term (ParameterTerms cs B) (b :: Γ) s) :
    underPair (reopenUnder k u) t = reopenUnder k (writtenUnderAt u t) := by
  unfold underPair writtenUnderAt reopenUnder
  rw [rename_bind]
  refine congrArg (fun σ => Mettapedia.OSLF.Binding.bind σ t) ?_
  funext r v
  cases v <;> rfl

/-- Fill the second input with a term of the first one. The
first variable stays available under the newly opened binder. -/
theorem nested_second (k : Ty H V)
    (u : Term (ParameterTerms cs B) (a :: Γ) b)
    (t : Term (ParameterTerms cs B) (a :: b :: Γ) s) :
    beneathPair (.var .zero) (reopenUnder k u) t =
      reopenUnder k (inst (S := ParameterTerms cs B) (swapFirst t) u) := by
  unfold beneathPair reopenUnder inst swapFirst
  rw [bind_rename,rename_bind]
  refine congrArg (fun σ => Mettapedia.OSLF.Binding.bind σ t) ?_
  funext r v
  match v with
  | .zero | .succ .zero | .succ (.succ _) => rfl

theorem nested_capture (a : Ty H V) :
    let both : Term (ParameterTerms cs B) (a :: a :: Γ) a := .var (.succ .zero)
    let use : Term (ParameterTerms cs B) (a :: Γ) a := .var .zero
    beneathPair (.var .zero) (reopenUnder a use) both ≠
      beneathPair (.var .zero) (weaken (S := ParameterTerms cs B) (t := a) use) both := by
  nofun

theorem distinguish (a : Ty H V) :
    let inner : Term (ParameterTerms cs B) (a :: a :: Γ) a := .var .zero
    let outer : Term (ParameterTerms cs B) (a :: a :: Γ) a := .var (.succ .zero)
    swapFirst inner = outer ∧ swapFirst inner ≠ inner := by
  exact ⟨rfl,by nofun⟩

end Mettapedia.GSLT.Compilation.Correctness.FamilyFormation
