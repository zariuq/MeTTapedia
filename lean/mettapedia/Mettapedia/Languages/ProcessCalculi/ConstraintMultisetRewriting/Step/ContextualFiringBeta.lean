module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.ContextualFiringFamily
public import Mettapedia.OSLF.Syntax.LambdaContextualRung

/-!
# Strong beta as an instance of the contextual firing family

The local evidence is just a lambda body and its argument, with the
intrinsic substitution as target. Arbitrary families can fire under
applications and abstractions. Their serial meaning is checked against
the independent strong-beta relation; no extra reachability is obtained
by bundling disjoint contractions into a single publication.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.ContextualFiringFamily.StrongBeta

open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.LambdaContextualRung (Srt Op sig appT lamT Step)
open Mettapedia.OSLF.Binding.ScopedEncoding (argumentsAt)
open Mettapedia.OSLF.Binding.ScopedMultiPosition
open Relation (ReflTransGen)

inductive Beta : {Γ : Ctx sig} → {s : Srt} → Term sig Γ s → Term sig Γ s → Type where
  | beta {Γ : Ctx sig} (body : Term sig (.term :: Γ) .term) (arg : Term sig Γ .term) :
      Beta (appT (lamT body) arg) (inst body arg)

def Strong {Γ : Ctx sig} : {s : Srt} → Term sig Γ s → Term sig Γ s → Prop
  | .term, t, u => Step Γ t u

variable {Γ : Ctx sig}

def leftArg : Fin (sig.arity Op.app).length := ⟨0, by decide +kernel⟩
def rightArg : Fin (sig.arity Op.app).length := ⟨1, by decide +kernel⟩
def binderArg : Fin (sig.arity Op.lam).length := ⟨0, by decide +kernel⟩

def inApp {f f' a a' : Term sig Γ .term} (fn : Derivation Beta f f')
    (argument : Derivation Beta a a') :
    Derivation Beta (appT f a) (appT f' a') := by
  refine @Derivation.arguments sig (@Beta) Γ Srt.term Op.app
    (.cons (bs := []) f (.cons (bs := []) a .nil))
    (.cons (bs := []) f' (.cons (bs := []) a' .nil)) ?_
  intro i
  have size : i.val < 2 := i.isLt
  by_cases zero : i.val = 0
  · have eq : i = leftArg := Fin.ext zero
    subst i
    exact fn
  · have one : i.val = 1 := by omega
    have eq : i = rightArg := Fin.ext one
    subst i
    exact argument

def inLam {t u : Term sig (.term :: Γ) .term} (body : Derivation Beta t u) :
    Derivation Beta (lamT t) (lamT u) := by
  refine @Derivation.arguments sig (@Beta) Γ Srt.term Op.lam
    (@Args.cons sig [Srt.term] Srt.term [] Γ t Args.nil)
    (@Args.cons sig [Srt.term] Srt.term [] Γ u Args.nil) ?_
  intro i
  have size : i.val < 1 := i.isLt
  have eq : i = binderArg := Fin.ext (by change i.val = 0; omega)
  subst i
  exact body

private theorem app_read (args : Args sig (sig.arity Op.app) Γ) :
    @Term.op sig Γ Srt.term Op.app args = appT (argumentsAt args leftArg) (argumentsAt args rightArg) :=
  congrArg (@Term.op sig Γ Srt.term Op.app) (ScopedEncoding.assemble_argumentsAt args).symm

private theorem lam_read (args : Args sig (sig.arity Op.lam) Γ) :
    @Term.op sig Γ Srt.term Op.lam args = lamT (argumentsAt args binderArg) :=
  congrArg (@Term.op sig Γ Srt.term Op.lam) (ScopedEncoding.assemble_argumentsAt args).symm

/-- Every family unrolls into real source contractions, even when selected
sites have different binder depths. -/
theorem toSourceRun : ∀ {Γ : Ctx sig} {s : Srt} {t u : Term sig Γ s},
    Derivation Beta t u → ReflTransGen Strong t u
  | _, _, _, _, .keep _ => .refl
  | _, _, _, _, .fire (.beta body arg) => .single (Step.beta body arg)
  | Γ, _, _, _, .arguments Op.app before after steps => by
      have fn := ReflTransGen.lift (r := Step Γ) (p := Step Γ)
        (fun t => appT t (argumentsAt before rightArg))
        (fun _ _ change_ => Step.appCongL _ change_) _ _
        (toSourceRun (steps leftArg))
      have arg := ReflTransGen.lift (r := Step Γ) (p := Step Γ)
        (appT (argumentsAt after leftArg))
        (fun _ _ change_ => Step.appCongR _ change_) _ _
        (toSourceRun (steps rightArg))
      exact (app_read before).symm ▸ (app_read after).symm ▸ (fn.trans arg)
  | Γ, _, _, _, .arguments Op.lam before after steps => by
      have result := ReflTransGen.lift (r := Step (.term :: Γ)) (p := Step Γ)
        lamT (fun _ _ change_ => Step.lamCong change_) _ _
        (toSourceRun (steps binderArg))
      exact (lam_read before).symm ▸ (lam_read after).symm ▸ result
termination_by structural _ _ _ _ step => step

/-- Each original step, including abstraction congruence, is admitted. -/
theorem ofSourceStep {t u : Term sig Γ .term} (step : Step Γ t u) :
    Nonempty (Derivation Beta t u) := by
  induction step with
  | beta body arg => exact ⟨.fire (.beta body arg)⟩
  | appCongL arg _ ih =>
      obtain ⟨fn⟩ := ih
      exact ⟨inApp fn (.keep arg)⟩
  | appCongR fn _ ih =>
      obtain ⟨arg⟩ := ih
      exact ⟨inApp (.keep fn) arg⟩
  | lamCong _ ih =>
      obtain ⟨body⟩ := ih
      exact ⟨inLam body⟩

def Fires (t u : Term sig Γ .term) : Prop :=
  Nonempty {selected : Selected Beta t // selected.result = u}

/-- Between the same endpoints, finite families of selected firings give
exactly the reachable terms of the original strong-beta calculus. -/
theorem reachable_exact (t u : Term sig Γ .term) :
    ReflTransGen Fires t u ↔ ReflTransGen (Step Γ) t u := by
  constructor
  · intro run
    refine Relation.reflTransGen_closed (r := @Fires Γ) (p := Step Γ) ?_ t u run
    intro a b family
    obtain ⟨witness⟩ := (exact (R := @Beta) (before := a) (after := b)).mpr family
    exact toSourceRun witness
  · intro run
    exact ReflTransGen.mono (r := Step Γ) (p := @Fires Γ)
      (fun a b step => (exact (R := @Beta) (before := a) (after := b)).mp (ofSourceStep step))
      t u run

namespace Controls

def first : Term sig [.term] .term :=
  appT (lamT (.var .zero)) (.var .zero)

def second : Term sig [.term, .term] .term :=
  appT (lamT (.var .zero)) (.var (.succ .zero))

def subject : Term sig [] .term := appT (lamT first) (lamT (lamT second))

def result : Term sig [] .term :=
  appT (lamT (.var .zero)) (lamT (lamT (.var (.succ .zero))))

def both : Derivation Beta subject result :=
  inApp (inLam (.fire (.beta (.var .zero) (.var .zero))))
    (inLam (inLam (.fire (.beta (.var .zero) (.var (.succ .zero))))))

def selected : Selected Beta subject := (select both).1

theorem publication : selected.result = result := (select both).2

def left : Site sig selected.cut := by
  refine Site.child leftArg ?_
  refine Site.child binderArg ?_
  exact .here first

def right : Site sig selected.cut := by
  refine Site.child rightArg ?_
  refine Site.child binderArg ?_
  refine Site.child binderArg ?_
  exact .here second

theorem two_positions : left.path = [0, 0] ∧ right.path = [1, 0, 0] := by
  constructor <;> rfl

theorem two_outputs_at_original_positions :
    Cut.atPath? selected.result left.path =
      some ⟨([Srt.term], Srt.term), .var .zero⟩ ∧
    Cut.atPath? selected.result right.path =
      some ⟨([Srt.term, Srt.term], Srt.term), .var (.succ .zero)⟩ := by
  constructor
  · exact selected.reads_result left
  · exact selected.reads_result right

/-- Leaving the exact same sort in scope is not permission to change
which binder the result denotes. -/
theorem shadowing_not_a_replacement :
    Cut.atPath? selected.result right.path ≠
      some ⟨([Srt.term, Srt.term], Srt.term), .var .zero⟩ := by
  rw [two_outputs_at_original_positions.2]
  intro same
  cases same

/-- With no formal parameters, the captured bound variable cannot leave
its binder. Unchecked retagging of the part would fail this control. -/
local instance : DecidableEq sig.Srt := inferInstanceAs (DecidableEq Srt)

theorem parameterless_capture_refused :
    (PartTransfer.move? (S := sig) (Δ := []) (Θ := [])
      Args.nil Args.nil (Term.var (.zero : Var [Srt.term] Srt.term))).isNone = true := by
  decide +kernel

end Controls
end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.ContextualFiringFamily.StrongBeta
