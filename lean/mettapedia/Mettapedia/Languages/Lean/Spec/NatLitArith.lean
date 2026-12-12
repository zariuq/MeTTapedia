module

public import Mettapedia.Languages.Lean.Spec.Metatheory

/-!
# Arithmetic on natural-number literals, derived from recurrences

Lean's kernel computes the Prelude's operations on `Nat` on literals by binary arithmetic. In the
specification this is a derived rule. For an operation whose definition recurses structurally, the
definition's equations, as judgments over variables, together with `Nat.zero : Nat` and
`Nat.succ : Nat → Nat`, give the judgment `c (lit m) (lit n) ≡ v` for all literals, where `v` is
the value Lean computes (`NatOp.family`). No record of the Prelude's definitions is assumed: the
equations are claims (`NatOp.claims`), which the checker decides at admission.

* **Literals** (`lit_ctor`, `lit_refl`): wherever `Nat.zero : Nat` and `Nat.succ : Nat → Nat`, every
  literal is typed and converts to its constructor form, with no premise on its value.
* **Operations** (`NatOp`): `Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.pow` and `Nat.shiftLeft` into
  `Nat`, and `Nat.beq` and `Nat.ble` into `Bool`: the kernel's operations on literals that the
  Prelude defines by structural recursion. Their claims are the Prelude's defining equations over
  variables: by recursion on the second argument, through `Nat.pred` (for `Nat.sub`), `Nat.add`
  (for `Nat.mul`) and `Nat.mul` (for `Nat.pow` and `Nat.shiftLeft`), or by cases on both arguments
  (`Nat.beq`, `Nat.ble`). The kernel's other operations on literals (`Nat.div`, `Nat.mod`,
  `Nat.gcd`, `Nat.log2`, `Nat.land`, `Nat.lor`, `Nat.xor`, `Nat.shiftRight`) are defined by
  well-founded recursion and are not covered.
* **The family** (`NatOp.Family`, `NatOp.family`): in an environment whose stored terms are closed,
  with Lean's extensions and the Prelude's `Nat`, an operation whose claims are derivable has the
  judgments `c (lit m) (lit n) ≡ v` in every context. The proof substitutes literals for the
  claims' variables (`TypedDefEq.inst_cdecl`) and inducts on the literals, converting each literal
  to its constructor form.
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

open Lean4Lean

namespace NatLitArith

/-! ## 1. Terms and claims -/

/-- `Nat`. -/
def natE : Expr := .const natName []
/-- `Nat.zero`. -/
def zeroE : Expr := .const natZeroName []
/-- `Nat.succ`. -/
def succC : Expr := .const natSuccName []
/-- `Nat.succ e`. -/
def succE (e : Expr) : Expr := .app succC e
/-- `Nat.pred`. -/
def predC : Expr := .const `Nat.pred []
/-- The literal `n`. -/
def litE (n : Nat) : Expr := .lit (.natVal n)
/-- `c a b`, for a constant `c` without universe parameters. -/
def app2 (c : Name) (a b : Expr) : Expr := .app (.app (.const c []) a) b
/-- `Bool`. -/
def boolE : Expr := .const `Bool []
/-- The constructor of `Bool` for `b`. -/
def boolLit (b : Bool) : Expr := .const (if b then `Bool.true else `Bool.false) []
/-- `Nat → Nat → T`. -/
def binTy (T : Expr) : Expr := .forallE natE (.forallE natE T)

/-- A claim `Γ ⊢ e ≡ e' : A` over hypotheses `Γ`, the innermost first. -/
structure OpClaim where
  ctx : List Expr
  lhs : Expr
  rhs : Expr
  ty : Expr

/-- The claim is derivable. -/
def OpClaim.Holds (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqs : Equation → Prop) (U : Nat)
    (safety : DefinitionSafety) (c : OpClaim) : Prop :=
  TypedDefEq ext pg E eqs U safety (c.ctx.map .cdecl) c.lhs c.rhs c.ty

/-- `Nat.zero : Nat` and `Nat.succ : Nat → Nat`. -/
def litClaims : List OpClaim :=
  [⟨[], zeroE, zeroE, natE⟩, ⟨[], succC, succC, .forallE natE natE⟩]

/-- Recursion on the second argument: `c : Nat → Nat → t`, `c x 0 ≡ z` over `x` (`.bvar 0` in `z`)
and `c x (y + 1) ≡ s` over `x, y` (`.bvar 1` and `.bvar 0` in `s`). -/
def recClaims (c t : Name) (z s : Expr) : List OpClaim :=
  [⟨[], .const c [], .const c [], binTy (.const t [])⟩,
   ⟨[natE], app2 c (.bvar 0) zeroE, z, .const t []⟩,
   ⟨[natE, natE], app2 c (.bvar 1) (succE (.bvar 0)), s, .const t []⟩]

/-- Cases on both arguments: `c : Nat → Nat → Bool`, `c 0 0 ≡ b₀₀`, `c 0 (y + 1) ≡ b₀₁`,
`c (x + 1) 0 ≡ b₁₀` and `c (x + 1) (y + 1) ≡ c x y`. -/
def cmpClaims (c : Name) (b₀₀ b₀₁ b₁₀ : Bool) : List OpClaim :=
  [⟨[], .const c [], .const c [], binTy boolE⟩,
   ⟨[], app2 c zeroE zeroE, boolLit b₀₀, boolE⟩,
   ⟨[natE], app2 c zeroE (succE (.bvar 0)), boolLit b₀₁, boolE⟩,
   ⟨[natE], app2 c (succE (.bvar 0)) zeroE, boolLit b₁₀, boolE⟩,
   ⟨[natE, natE], app2 c (succE (.bvar 1)) (succE (.bvar 0)), app2 c (.bvar 1) (.bvar 0), boolE⟩]

/-- `Nat.pred : Nat → Nat`, `Nat.pred 0 ≡ 0` and `Nat.pred (y + 1) ≡ y`. -/
def predClaims : List OpClaim :=
  [⟨[], predC, predC, .forallE natE natE⟩, ⟨[], .app predC zeroE, litE 0, natE⟩,
   ⟨[natE], .app predC (succE (.bvar 0)), .bvar 0, natE⟩]

/-- `Nat.add x 0 ≡ x` and `Nat.add x (y + 1) ≡ Nat.succ (Nat.add x y)`. -/
def addClaims : List OpClaim :=
  recClaims `Nat.add natName (.bvar 0) (succE (app2 `Nat.add (.bvar 1) (.bvar 0)))

/-- `Nat.mul x 0 ≡ 0` and `Nat.mul x (y + 1) ≡ Nat.add (Nat.mul x y) x`. -/
def mulClaims : List OpClaim :=
  recClaims `Nat.mul natName (litE 0) (app2 `Nat.add (app2 `Nat.mul (.bvar 1) (.bvar 0)) (.bvar 1))

/-- `Nat.sub x 0 ≡ x` and `Nat.sub x (y + 1) ≡ Nat.pred (Nat.sub x y)`. -/
def subClaims : List OpClaim :=
  recClaims `Nat.sub natName (.bvar 0) (.app predC (app2 `Nat.sub (.bvar 1) (.bvar 0)))

/-- `Nat.pow x 0 ≡ 1` and `Nat.pow x (y + 1) ≡ Nat.mul (Nat.pow x y) x`. -/
def powClaims : List OpClaim :=
  recClaims `Nat.pow natName (litE 1) (app2 `Nat.mul (app2 `Nat.pow (.bvar 1) (.bvar 0)) (.bvar 1))

/-- `Nat.shiftLeft x 0 ≡ x` and `Nat.shiftLeft x (y + 1) ≡ Nat.shiftLeft (Nat.mul 2 x) y`. -/
def shiftLeftClaims : List OpClaim :=
  recClaims `Nat.shiftLeft natName (.bvar 0)
    (app2 `Nat.shiftLeft (app2 `Nat.mul (litE 2) (.bvar 1)) (.bvar 0))

/-- The kernel's operations on literals that the Prelude defines by structural recursion. -/
inductive NatOp where
  | add | sub | mul | pow | shiftLeft | beq | ble
  deriving DecidableEq, Repr

namespace NatOp

/-- Every operation. -/
def all : List NatOp := [add, sub, mul, pow, shiftLeft, beq, ble]

/-- The operation's name in the Prelude. -/
def name : NatOp → Name
  | add => `Nat.add
  | sub => `Nat.sub
  | mul => `Nat.mul
  | pow => `Nat.pow
  | shiftLeft => `Nat.shiftLeft
  | beq => `Nat.beq
  | ble => `Nat.ble

/-- The name of the result type. -/
def ty : NatOp → Name
  | add | sub | mul | pow | shiftLeft => natName
  | beq | ble => `Bool

/-- The value on two literals, as Lean computes it. -/
def eval : NatOp → Nat → Nat → Expr
  | add, m, n => litE (m + n)
  | sub, m, n => litE (m - n)
  | mul, m, n => litE (m * n)
  | pow, m, n => litE (Nat.pow m n)
  | shiftLeft, m, n => litE (Nat.shiftLeft m n)
  | beq, m, n => boolLit (Nat.beq m n)
  | ble, m, n => boolLit (Nat.ble m n)

/-- The claims the operation's arithmetic rests on: `Nat.zero : Nat`, `Nat.succ : Nat → Nat`, and
the defining equations of the operation and of the operations its definition uses. -/
def claims : NatOp → List OpClaim
  | add => litClaims ++ addClaims
  | sub => litClaims ++ predClaims ++ subClaims
  | mul => litClaims ++ addClaims ++ mulClaims
  | pow => litClaims ++ addClaims ++ mulClaims ++ powClaims
  | shiftLeft => litClaims ++ addClaims ++ mulClaims ++ shiftLeftClaims
  | beq => litClaims ++ cmpClaims `Nat.beq true false false
  | ble => litClaims ++ cmpClaims `Nat.ble true true false

/-- **The literal family** of the operation: `c (lit m) (lit n) ≡ v`, for all literals, in every
context. -/
def Family (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqs : Equation → Prop) (U : Nat)
    (safety : DefinitionSafety) (op : NatOp) : Prop :=
  ∀ (Γ : List LocalDecl) (m n : Nat),
    TypedDefEq ext pg E eqs U safety Γ (app2 op.name (litE m) (litE n)) (op.eval m n)
      (.const op.ty [])

theorem litClaims_sub : ∀ (op : NatOp) {c : OpClaim}, c ∈ litClaims → c ∈ op.claims := by
  intro op c hc; cases op <;> simp [claims, hc]

end NatOp

/-! ## 2. Literals -/

section Derivations

variable {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop} {U : Nat}
  {safety : DefinitionSafety}

/-- **A literal converts to its constructor form** wherever `Nat.zero : Nat` and
`Nat.succ : Nat → Nat`. -/
theorem lit_ctor (hext : ext = true) (hnat : E.lookup natName = some natInductInfo)
    {Γ : List LocalDecl} (hz : TypedDefEq ext pg E eqs U safety Γ zeroE zeroE natE)
    (hs : TypedDefEq ext pg E eqs U safety Γ succC succC (.forallE natE natE)) :
    ∀ n, TypedDefEq ext pg E eqs U safety Γ (litE n) (natLitToConstructor n) natE
  | 0 => .natLitDF hext hnat hz
  | n + 1 =>
    have h := lit_ctor hext hnat hz hs n
    .natLitDF hext hnat (.appDF hs (.trans h (.symm h)))

/-- A literal is typed wherever `Nat.zero : Nat` and `Nat.succ : Nat → Nat`. -/
theorem lit_refl (hext : ext = true) (hnat : E.lookup natName = some natInductInfo)
    {Γ : List LocalDecl} (hz : TypedDefEq ext pg E eqs U safety Γ zeroE zeroE natE)
    (hs : TypedDefEq ext pg E eqs U safety Γ succC succC (.forallE natE natE)) (n : Nat) :
    TypedDefEq ext pg E eqs U safety Γ (litE n) (litE n) natE :=
  have h := lit_ctor hext hnat hz hs n
  .trans h (.symm h)

/-! ## 3. Deriving the families -/

/-- The setting of the derivation: Lean's extensions, the Prelude's `Nat`, closed stored terms,
`Nat.zero : Nat` and `Nat.succ : Nat → Nat`. -/
structure Setting (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqs : Equation → Prop) (U : Nat)
    (safety : DefinitionSafety) : Prop where
  hext : ext = true
  hnat : E.lookup natName = some natInductInfo
  henv : EnvClosed E eqs
  hzero : TypedDefEq ext pg E eqs U safety [] zeroE zeroE natE
  hsucc : TypedDefEq ext pg E eqs U safety [] succC succC (.forallE natE natE)

theorem app1 {c : Name}
    (hc : TypedDefEq ext pg E eqs U safety [] (.const c []) (.const c []) (.forallE natE natE))
    {a a' : Expr} (ha : TypedDefEq ext pg E eqs U safety [] a a' natE) :
    TypedDefEq ext pg E eqs U safety [] (.app (.const c []) a) (.app (.const c []) a') natE :=
  .appDF hc ha

theorem app2_congr {c t : Name}
    (hc : TypedDefEq ext pg E eqs U safety [] (.const c []) (.const c []) (binTy (.const t [])))
    {a a' b b' : Expr} (ha : TypedDefEq ext pg E eqs U safety [] a a' natE)
    (hb : TypedDefEq ext pg E eqs U safety [] b b' natE) :
    TypedDefEq ext pg E eqs U safety [] (app2 c a b) (app2 c a' b') (.const t []) :=
  .appDF (.appDF hc ha) hb

namespace Setting

variable (S : Setting ext pg E eqs U safety)
include S

theorem lit (Γ : List LocalDecl) (n : Nat) :
    TypedDefEq ext pg E eqs U safety Γ (litE n) (natLitToConstructor n) natE :=
  lit_ctor S.hext S.hnat (S.hzero.weak0 S.henv Γ) (S.hsucc.weak0 S.henv Γ) n

theorem litT (Γ : List LocalDecl) (n : Nat) :
    TypedDefEq ext pg E eqs U safety Γ (litE n) (litE n) natE :=
  .trans (S.lit Γ n) (.symm (S.lit Γ n))

/-- A literal for the variable of a claim over one variable. -/
theorem inst1 {a b T : Expr} (H : TypedDefEq ext pg E eqs U safety [.cdecl natE] a b T)
    (n : Nat) :
    TypedDefEq ext pg E eqs U safety [] (a.inst (litE n)) (b.inst (litE n)) (T.inst (litE n)) :=
  H.inst_cdecl S.henv (S.litT [] n)

/-- Literals `m` and `n` for the variables `x` and `y` of a claim over `x, y`. -/
theorem inst2 {a b T : Expr}
    (H : TypedDefEq ext pg E eqs U safety [.cdecl natE, .cdecl natE] a b T) (m n : Nat) :
    TypedDefEq ext pg E eqs U safety [] ((a.inst (litE n)).inst (litE m))
      ((b.inst (litE n)).inst (litE m)) ((T.inst (litE n)).inst (litE m)) :=
  S.inst1 (H.inst_cdecl S.henv (S.litT [.cdecl natE] n)) m

/-- **Recursion on the second argument**, for every first argument. -/
theorem rec2 {c t : Name} {r : Nat → Nat → Expr}
    (hc : TypedDefEq ext pg E eqs U safety [] (.const c []) (.const c []) (binTy (.const t [])))
    (h0 : ∀ m, TypedDefEq ext pg E eqs U safety [] (app2 c (litE m) zeroE) (r m 0) (.const t []))
    (hS : ∀ k, (∀ m, TypedDefEq ext pg E eqs U safety [] (app2 c (litE m) (litE k)) (r m k)
        (.const t [])) →
      ∀ m, TypedDefEq ext pg E eqs U safety [] (app2 c (litE m) (succE (litE k))) (r m (k + 1))
        (.const t [])) :
    ∀ n m, TypedDefEq ext pg E eqs U safety [] (app2 c (litE m) (litE n)) (r m n) (.const t [])
  | 0, m => .trans (app2_congr hc (S.litT [] m) (S.lit [] 0)) (h0 m)
  | k + 1, m =>
    .trans (app2_congr hc (S.litT [] m) (S.lit [] (k + 1))) (hS k (rec2 hc h0 hS k) m)

/-- **Recursion on both arguments.** -/
theorem rec11 {c t : Name} {r : Nat → Nat → Expr}
    (hc : TypedDefEq ext pg E eqs U safety [] (.const c []) (.const c []) (binTy (.const t [])))
    (h00 : TypedDefEq ext pg E eqs U safety [] (app2 c zeroE zeroE) (r 0 0) (.const t []))
    (h01 : ∀ n, TypedDefEq ext pg E eqs U safety [] (app2 c zeroE (succE (litE n))) (r 0 (n + 1))
      (.const t []))
    (h10 : ∀ m, TypedDefEq ext pg E eqs U safety [] (app2 c (succE (litE m)) zeroE) (r (m + 1) 0)
      (.const t []))
    (h11 : ∀ m n, TypedDefEq ext pg E eqs U safety [] (app2 c (litE m) (litE n)) (r m n)
        (.const t []) →
      TypedDefEq ext pg E eqs U safety [] (app2 c (succE (litE m)) (succE (litE n)))
        (r (m + 1) (n + 1)) (.const t [])) :
    ∀ m n, TypedDefEq ext pg E eqs U safety [] (app2 c (litE m) (litE n)) (r m n) (.const t [])
  | 0, 0 => .trans (app2_congr hc (S.lit [] 0) (S.lit [] 0)) h00
  | 0, n + 1 => .trans (app2_congr hc (S.lit [] 0) (S.lit [] (n + 1))) (h01 n)
  | m + 1, 0 => .trans (app2_congr hc (S.lit [] (m + 1)) (S.lit [] 0)) (h10 m)
  | m + 1, n + 1 =>
    .trans (app2_congr hc (S.lit [] (m + 1)) (S.lit [] (n + 1)))
      (h11 m n (rec11 hc h00 h01 h10 h11 m n))

omit S in
theorem recClaims_holds {c t : Name} {z s : Expr}
    (h : ∀ x ∈ recClaims c t z s, x.Holds ext pg E eqs U safety) :
    TypedDefEq ext pg E eqs U safety [] (.const c []) (.const c []) (binTy (.const t [])) ∧
    TypedDefEq ext pg E eqs U safety [.cdecl natE] (app2 c (.bvar 0) zeroE) z (.const t []) ∧
    TypedDefEq ext pg E eqs U safety [.cdecl natE, .cdecl natE]
      (app2 c (.bvar 1) (succE (.bvar 0))) s (.const t []) :=
  ⟨h ⟨[], .const c [], .const c [], binTy (.const t [])⟩ (by simp [recClaims]),
    h ⟨[natE], app2 c (.bvar 0) zeroE, z, .const t []⟩ (by simp [recClaims]),
    h ⟨[natE, natE], app2 c (.bvar 1) (succE (.bvar 0)), s, .const t []⟩ (by simp [recClaims])⟩

theorem add (h : ∀ x ∈ addClaims, x.Holds ext pg E eqs U safety) :
    ∀ n m, TypedDefEq ext pg E eqs U safety [] (app2 `Nat.add (litE m) (litE n)) (litE (m + n))
      natE := by
  obtain ⟨hc, h0, hS⟩ := recClaims_holds h
  exact S.rec2 (r := fun m n => litE (m + n)) hc (fun m => S.inst1 h0 m) fun k ih m =>
    .trans (S.inst2 hS m k) (.trans (app1 S.hsucc (ih m)) (.symm (S.lit [] (m + k + 1))))

theorem pred (h : ∀ x ∈ predClaims, x.Holds ext pg E eqs U safety) :
    ∀ n, TypedDefEq ext pg E eqs U safety [] (.app predC (litE n)) (litE n.pred) natE := by
  have hc := h ⟨[], predC, predC, .forallE natE natE⟩ (by simp [predClaims])
  have h0 := h ⟨[], .app predC zeroE, litE 0, natE⟩ (by simp [predClaims])
  have h1 := h ⟨[natE], .app predC (succE (.bvar 0)), .bvar 0, natE⟩ (by simp [predClaims])
  rintro (_ | n)
  · exact .trans (app1 hc (S.lit [] 0)) h0
  · exact .trans (app1 hc (S.lit [] (n + 1))) (S.inst1 h1 n)

theorem sub (hp : ∀ x ∈ predClaims, x.Holds ext pg E eqs U safety)
    (h : ∀ x ∈ subClaims, x.Holds ext pg E eqs U safety) :
    ∀ n m, TypedDefEq ext pg E eqs U safety [] (app2 `Nat.sub (litE m) (litE n)) (litE (m - n))
      natE := by
  obtain ⟨hc, h0, hS⟩ := recClaims_holds h
  have hpc := hp ⟨[], predC, predC, .forallE natE natE⟩ (by simp [predClaims])
  exact S.rec2 (r := fun m n => litE (m - n)) hc (fun m => S.inst1 h0 m) fun k ih m =>
    .trans (S.inst2 hS m k) (.trans (app1 hpc (ih m)) (S.pred hp (m - k)))

theorem mul (ha : ∀ x ∈ addClaims, x.Holds ext pg E eqs U safety)
    (h : ∀ x ∈ mulClaims, x.Holds ext pg E eqs U safety) :
    ∀ n m, TypedDefEq ext pg E eqs U safety [] (app2 `Nat.mul (litE m) (litE n)) (litE (m * n))
      natE := by
  obtain ⟨hc, h0, hS⟩ := recClaims_holds h
  have hac := (recClaims_holds ha).1
  exact S.rec2 (r := fun m n => litE (m * n)) hc (fun m => S.inst1 h0 m) fun k ih m =>
    .trans (S.inst2 hS m k) (.trans (app2_congr hac (ih m) (S.litT [] m)) (S.add ha m (m * k)))

theorem pow (ha : ∀ x ∈ addClaims, x.Holds ext pg E eqs U safety)
    (hm : ∀ x ∈ mulClaims, x.Holds ext pg E eqs U safety)
    (h : ∀ x ∈ powClaims, x.Holds ext pg E eqs U safety) :
    ∀ n m, TypedDefEq ext pg E eqs U safety [] (app2 `Nat.pow (litE m) (litE n))
      (litE (Nat.pow m n)) natE := by
  obtain ⟨hc, h0, hS⟩ := recClaims_holds h
  have hmc := (recClaims_holds hm).1
  exact S.rec2 (r := fun m n => litE (Nat.pow m n)) hc (fun m => S.inst1 h0 m) fun k ih m =>
    .trans (S.inst2 hS m k)
      (.trans (app2_congr hmc (ih m) (S.litT [] m)) (S.mul ha hm m (Nat.pow m k)))

theorem shiftLeft (ha : ∀ x ∈ addClaims, x.Holds ext pg E eqs U safety)
    (hm : ∀ x ∈ mulClaims, x.Holds ext pg E eqs U safety)
    (h : ∀ x ∈ shiftLeftClaims, x.Holds ext pg E eqs U safety) :
    ∀ n m, TypedDefEq ext pg E eqs U safety [] (app2 `Nat.shiftLeft (litE m) (litE n))
      (litE (Nat.shiftLeft m n)) natE := by
  obtain ⟨hc, h0, hS⟩ := recClaims_holds h
  exact S.rec2 (r := fun m n => litE (Nat.shiftLeft m n)) hc (fun m => S.inst1 h0 m)
    fun k ih m =>
      .trans (S.inst2 hS m k)
        (.trans (app2_congr hc (S.mul ha hm m 2) (S.litT [] k)) (ih (2 * m)))

/-- A comparison defined by cases on both arguments. -/
theorem cmp {c : Name} {p : Nat → Nat → Bool} {b₀₀ b₀₁ b₁₀ : Bool} (hp₀₀ : p 0 0 = b₀₀)
    (hp₀₁ : ∀ n, p 0 (n + 1) = b₀₁) (hp₁₀ : ∀ m, p (m + 1) 0 = b₁₀)
    (hp₁₁ : ∀ m n, p (m + 1) (n + 1) = p m n)
    (h : ∀ x ∈ cmpClaims c b₀₀ b₀₁ b₁₀, x.Holds ext pg E eqs U safety) :
    ∀ m n, TypedDefEq ext pg E eqs U safety [] (app2 c (litE m) (litE n)) (boolLit (p m n))
      boolE := by
  have hc := h ⟨[], .const c [], .const c [], binTy boolE⟩ (by simp [cmpClaims])
  have h00 := h ⟨[], app2 c zeroE zeroE, boolLit b₀₀, boolE⟩ (by simp [cmpClaims])
  have h01 := h ⟨[natE], app2 c zeroE (succE (.bvar 0)), boolLit b₀₁, boolE⟩
    (by simp [cmpClaims])
  have h10 := h ⟨[natE], app2 c (succE (.bvar 0)) zeroE, boolLit b₁₀, boolE⟩
    (by simp [cmpClaims])
  have h11 := h ⟨[natE, natE], app2 c (succE (.bvar 1)) (succE (.bvar 0)),
    app2 c (.bvar 1) (.bvar 0), boolE⟩ (by simp [cmpClaims])
  refine S.rec11 (t := `Bool) (r := fun m n => boolLit (p m n)) hc ?_ ?_ ?_ ?_
  · rw [hp₀₀]; exact h00
  · intro n; rw [hp₀₁]; exact S.inst1 h01 n
  · intro m; rw [hp₁₀]; exact S.inst1 h10 m
  · intro m n ih; rw [hp₁₁]; exact .trans (S.inst2 h11 m n) ih

end Setting

/-- **The literal family from the claims.** In an environment whose stored terms are closed, with
Lean's extensions and the Prelude's `Nat`, an operation whose claims are derivable has its literal
family: `c (lit m) (lit n) ≡ v` in every context, `v` the value Lean computes. -/
theorem NatOp.family (hext : ext = true) (hnat : E.lookup natName = some natInductInfo)
    (henv : EnvClosed E eqs) {op : NatOp} (h : ∀ c ∈ op.claims, c.Holds ext pg E eqs U safety) :
    op.Family ext pg E eqs U safety := by
  have S : Setting ext pg E eqs U safety :=
    ⟨hext, hnat, henv,
      h ⟨[], zeroE, zeroE, natE⟩ (NatOp.litClaims_sub op (by simp [litClaims])),
      h ⟨[], succC, succC, .forallE natE natE⟩ (NatOp.litClaims_sub op (by simp [litClaims]))⟩
  intro Γ m n
  refine TypedDefEq.weak0 henv ?_ Γ
  cases op with
  | add => exact S.add (fun c hc => h c (by simp [NatOp.claims, hc])) n m
  | sub =>
    exact S.sub (fun c hc => h c (by simp [NatOp.claims, hc]))
      (fun c hc => h c (by simp [NatOp.claims, hc])) n m
  | mul =>
    exact S.mul (fun c hc => h c (by simp [NatOp.claims, hc]))
      (fun c hc => h c (by simp [NatOp.claims, hc])) n m
  | pow =>
    exact S.pow (fun c hc => h c (by simp [NatOp.claims, hc]))
      (fun c hc => h c (by simp [NatOp.claims, hc])) (fun c hc => h c (by simp [NatOp.claims, hc]))
      n m
  | shiftLeft =>
    exact S.shiftLeft (fun c hc => h c (by simp [NatOp.claims, hc]))
      (fun c hc => h c (by simp [NatOp.claims, hc])) (fun c hc => h c (by simp [NatOp.claims, hc]))
      n m
  | beq =>
    exact S.cmp (c := `Nat.beq) (p := Nat.beq) (b₀₀ := true) (b₀₁ := false) (b₁₀ := false)
      rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
      (fun c hc => h c (by simp [NatOp.claims, hc])) m n
  | ble =>
    exact S.cmp (c := `Nat.ble) (p := Nat.ble) (b₀₀ := true) (b₀₁ := true) (b₁₀ := false)
      rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
      (fun c hc => h c (by simp [NatOp.claims, hc])) m n

end Derivations

end NatLitArith

end Mettapedia.Languages.Lean.Spec
