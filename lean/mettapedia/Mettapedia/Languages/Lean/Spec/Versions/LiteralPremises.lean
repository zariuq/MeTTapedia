module

public import Mettapedia.Languages.Lean.Spec.Versions.LiteralFunctions
public import Mettapedia.Languages.Lean.Spec.Versions.RevisionGrowth
public import Mettapedia.Languages.Lean.Spec.LiteralAdmission

/-!
# From checked declaration equations to arithmetic under binders

The structural specification states its base cases with literals. The authored equations state them with constructors. Conversion of one and two also occurs beneath local binders.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.LiteralPremises

open _root_.Lean (DefinitionSafety Name)
open NatLitArith LiteralFunctions

variable {t u : Theory} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}
    {op : NatOp} {cs : List OpClaim} {a b k : Bool} {f R : Name} {z i : Expr}

/-- The declaration context sits outside the variables of a law. -/
def Proves (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl) (cs : List OpClaim) :=
  ∀ c ∈ cs, Derives t U s (c.ctx.map .cdecl ++ Γ) c.lhs c.rhs c.ty

theorem append {left right : List OpClaim} :
    Proves t U s Γ (left ++ right) ↔ Proves t U s Γ left ∧ Proves t U s Γ right :=
  List.forall_mem_append

theorem growth (history : Grows t u) (seen : Proves t U s Γ cs) :
    Proves u U s Γ cs :=
  fun c m => (seen c m).weakenTheory history

theorem basis (closed : EnvClosed t.visible t.equations)
    (visible : t.visible.lookup natName = some natInductInfo)
    (input : Proves t U s Γ litClaims) : Basis t U s Γ :=
  ⟨closed,visible,input _ List.mem_cons_self,input _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

theorem recursion (input : Proves t U s Γ (recClaims f natName z i)) :
    Recursion t U s Γ (.const f []) z i := by
  simp only [Proves,recClaims,List.forall_mem_cons,List.not_mem_nil,false_implies,
    implies_true,and_true] at input
  exact ⟨input.1,input.2.1,input.2.2⟩

theorem casesAt (input : Proves t U s Γ (cmpClaims f a b k)) :
    LiteralFunctions.Cases t U s Γ (.const f []) boolE (boolLit a) (boolLit b) (boolLit k) := by
  simp only [Proves,cmpClaims,List.forall_mem_cons,List.not_mem_nil,false_implies,
    implies_true,and_true] at input
  exact ⟨input.1,input.2.1,input.2.2.1,input.2.2.2.1,input.2.2.2.2⟩

theorem previous (ok : Basis t U s Γ) (input : Proves t U s Γ predClaims) :
    Predecessor t U s Γ predC := by
  simp only [Proves,predClaims,List.forall_mem_cons,List.not_mem_nil,false_implies,
    implies_true,and_true] at input
  exact ⟨input.1,.trans input.2.1 (ok.constructor 0),input.2.2⟩

theorem plus (input : Proves t U s Γ addClaims) : Plus t U s Γ (.const `Nat.add []) :=
  recursion (f := `Nat.add) (z := .bvar 0) (i := succE (app2 `Nat.add (.bvar 1) (.bvar 0))) input

theorem minus (input : Proves t U s Γ subClaims) : Minus t U s Γ (.const `Nat.sub []) predC :=
  recursion (f := `Nat.sub) (z := .bvar 0)
    (i := .app predC (app2 `Nat.sub (.bvar 1) (.bvar 0))) input

theorem times (ok : Basis t U s Γ) (input : Proves t U s Γ mulClaims) :
    Times t U s Γ (.const `Nat.mul []) (.const `Nat.add []) := by
  have law := recursion (f := `Nat.mul) (z := litE 0)
    (i := app2 `Nat.add (app2 `Nat.mul (.bvar 1) (.bvar 0)) (.bvar 1)) input
  exact ⟨law.typed,.trans law.base (ok.under.constructor 0),law.step⟩

theorem power (ok : Basis t U s Γ) (input : Proves t U s Γ powClaims) :
    Power t U s Γ (.const `Nat.pow []) (.const `Nat.mul []) := by
  have law := recursion (f := `Nat.pow) (z := litE 1)
    (i := app2 `Nat.mul (app2 `Nat.pow (.bvar 1) (.bvar 0)) (.bvar 1)) input
  exact ⟨law.typed,.trans law.base (.symm (one ok.under)),law.step⟩

theorem doubling (ok : Basis t U s Γ) (mul : Proves t U s Γ mulClaims)
    (input : Proves t U s Γ shiftLeftClaims) :
    Doubling t U s Γ (.const `Nat.shiftLeft []) (.const `Nat.mul []) := by
  have shift := recursion (f := `Nat.shiftLeft) (z := .bvar 0)
    (i := app2 `Nat.shiftLeft (app2 `Nat.mul (litE 2) (.bvar 1)) (.bvar 0)) input
  have product := times ok mul
  have twiceMul : HasBinary t U s (.cdecl natE::.cdecl natE::Γ) (.const `Nat.mul []) natName :=
    (product.typed.weak ok.closed _).weak ok.closed _
  have twiceShift : HasBinary t U s (.cdecl natE::.cdecl natE::Γ) (.const `Nat.shiftLeft []) natName :=
    (shift.typed.weak ok.closed _).weak ok.closed _
  have x : Derives t U s (.cdecl natE::.cdecl natE::Γ) (.bvar 1) (.bvar 1) natE :=
    .bvar (.succ .zeroC)
  have y : Derives t U s (.cdecl natE::.cdecl natE::Γ) (.bvar 0) (.bvar 0) natE :=
    .bvar .zeroC
  exact ⟨shift.typed,shift.base,.trans shift.step
    (congruence twiceShift (congruence twiceMul (.symm (two ok.under.under)) x) y)⟩

theorem equations (closed : EnvClosed t.visible t.equations)
    (visible : t.visible.lookup natName = some natInductInfo)
    (checked : Proves t U s Γ op.claims) :
    Basis t U s Γ ∧ Laws t U s Γ op (.const op.name []) := by
  have ok := basis closed visible (fun c m => checked _ (NatOp.litClaims_sub op m))
  refine ⟨ok,?_⟩
  cases op <;> simp only [NatOp.claims,append] at checked
  · exact .add (plus checked.2)
  · exact .sub (previous ok checked.1.2) (minus checked.2)
  · exact .mul (plus checked.1.2) (times ok checked.2)
  · exact .pow (plus checked.1.1.2) (times ok checked.1.2) (power ok checked.2)
  · exact .shift (plus checked.1.1.2) (times ok checked.1.2) (doubling ok checked.1.2 checked.2)
  · exact .eq (casesAt checked.2)
  · exact .le (casesAt checked.2)


/-- The ordinary checker's admission procedure discharges the
equations at the earlier revision. It uses no arithmetic while
proving them. -/
theorem earlier {E : Env} {eqs : Equation → Prop} {eqL : List Equation}
    {pg : ProjGuardPolicy} {fuel : Nat} (closed : EnvClosed E eqs)
    (allowed : ∀ df ∈ eqL, eqs df)
    (granted : op ∈ Check.arithAdmit true pg E eqL U s fuel) :
    let v := Theory.legacy pg E eqs
    Basis v U s [] ∧ Laws v U s [] op (.const op.name []) := by
  unfold Check.arithAdmit at granted
  split at granted
  · rename_i ci found
    split at granted
    · rename_i active
      have family := found.trans
        (congrArg some (ConstInfo.isNatInductB_iff.mp (Bool.and_eq_true_iff.mp active).2))
      apply equations (t := Theory.legacy pg E eqs) (by rw [Theory.legacy_equations]; exact closed) family
      intro c mem
      rw [List.append_nil]
      have valid := List.all_eq_true.mp (List.mem_filter.mp granted).2 c mem
      exact .ofEarlier (Check.check_sound (arithL := []) allowed (fun _ m => nomatch m) valid)
    · contradiction
  · contradiction

/-- Reusing the declarations asks for monotone visibility and
permissions. The equations are transported in their original scopes. -/
theorem published (prior : Proves t U s Γ op.claims) (history : Grows t u)
    (closed : EnvClosed u.visible u.equations) (nat : t.visible.lookup natName = some natInductInfo)
    (x y : Expr) {m n : Nat}
    (left : Derives u U s Γ x (litE m) natE) (right : Derives u U s Γ y (litE n) natE) :
    Derives u U s Γ (apply₂ (.const op.name []) x y) (op.eval m n) (.const op.ty []) := by
  obtain ⟨env,laws⟩ := equations (op := op) closed (history.visible.lookup nat) (growth history prior)
  exact laws.convert env left right

/-- The revision's judgment can be forgotten only after retaining
the exact environment in which the operation was admitted. -/
theorem forget (closed : EnvClosed t.visible t.equations)
    (visible : t.visible.lookup natName = some natInductInfo)
    (checked : Proves t U s Γ op.claims) (m n : Nat) :
    TypedDefEq true t.guard t.visible t.equations U s Γ
      (app2 op.name (litE m) (litE n)) (op.eval m n) (.const op.ty []) := by
  obtain ⟨env,laws⟩ := equations closed visible checked
  exact (laws.eval env m n).forget (fun _ => closed)

end Mettapedia.Languages.Lean.Spec.Revision.LiteralPremises
