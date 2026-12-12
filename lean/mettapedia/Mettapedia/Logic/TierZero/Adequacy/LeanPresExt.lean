module

public import Mettapedia.Logic.TierZero.Adequacy.LeanPresKernel
public import Mettapedia.Languages.Lean.Spec

/-!
# Lean's logic with its extensions as a tier-0 presentation

`extTable ext pg E eqs U safety` presents Lean's typed definitional equality
`Spec.TypedDefEq ext pg E eqs U safety` as rules of the logical framework: the core rules of
`LeanPres` (`leanRules`), now read over `Spec.Expr`, and, when `ext` holds, Lean's extensions:
`let`, literals, projections, projection reduction and structure eta. The environment's constants,
unfoldings and equations (recursor computation, the quotient's computation rule once the quotient
is declared, and every other registered equation) are rule generators, as in `LeanPres`; so are the literals (one rule per
literal) and the projection rules, which the table reads off the environment's records of a
structure and of its constructor.

## Encoding

As in `LeanPres`, with:
* `let x : A := V; B` is `(lean:let V (bind A B))`, its body calling `x` the bound variable `(bv 0)`;
* a literal is `(lean:lit N)` or `(lean:lit S)`, its value a MeTTa number or a MeTTa string;
* the projection `S.i` of the structure `C` is `(lean:proj C i S)`;
* a context declares a `let` variable by `(lean:snoc-let G x A V)`: `x : A := V` after `G`.

## Judgments

Besides `(lean.eq G E E' T)`, `(lean.lookup G x T)` and `(lean.level L L')`:
* `(lean.vlookup G x V T)`: `G` declares the `let` variable `x : T := V`;
* `(lean.fstep G R (lean:pi (bind D B)) L)`: a step of a projection's telescope past a field:
  `G ⊢ R ≡ (x : D) → B : Sort L`, where the rest `B` does not mention `x` or `D` is a proposition;
* `(lean.level-zero L)`: the level `L` is equivalent to `0`;
* `(lean.never-prop L)`: the projection policy rules the sort `Sort L` out of `Prop`.

## The rules

* `let` (`letDF`, `zeta`, `bvarZeta`): `lean:let` and `lean:zeta` extend the context by a fresh name
  declared with its value, `(lean:snoc-let g x A v)`, and abstract it; the type of a `let` is the
  body's type opened at the value. `lean:var-zeta` unfolds a `let` variable by its value, which
  `lean:vlookup.here`, `lean:vlookup.there` and `lean:vlookup.there-let` look up; a `let` variable's
  type is looked up by `lean:lookup.here-let` and `lean:lookup.there-let`.
* Literals (`natLitDF`, `strLitDF`): one rule per literal, `natLitRule n` and `strLitRule s`: a
  literal is its constructor form, when that form is typed. The table admits them under the
  Prelude's trust: `Nat` is the Prelude's inductive type (`natInductInfo`), and `String` is declared
  and allowed at the declaration's safety.
* Projections (`projDF`): one rule per structure, field and guard, `projRule`: the structure's type
  `T.{l} params indices` is typed at `Sort s`, the constructor's type at `l` is walked over the
  parameters and the earlier fields, each step a typed equality with a product (`is … (open …)`
  computes the next type at the parameter or at the projection of the earlier field), and the
  last product's domain is the field's type. The guard is the projection policy's: the structure's
  sort is ruled out of `Prop` (`lean.never-prop`), or the projected field is a proof (its sort is
  `0`, `lean.level-zero`) and every earlier field the rest of the telescope depends on is a proof
  (`lean.fstep`). The dependence test is the framework's own `(absent-from (bv 0) B)`: the body `B`
  of the step does not mention the field (`lean:fstep.free`); otherwise the field's type is a
  proposition (`lean:fstep.prop`).
* Projection reduction (`projBeta`): `projBetaRule`, the projection of a constructor application
  is its argument. Structure eta (`structEta`): `structEtaRule`, a value of a structure with one
  constructor, no indices and no recursive occurrence is the constructor applied to its
  parameters and its projections. Both read the level list as one value.
* Constants (`constDF`), unfoldings (`delta`) and equations (`extra`): `constRuleX`, `eqnRule`.

## Side conditions

The binder rules use the framework's `atom-kind`, `absent-from`, `is (abstract …)` and
`is (open …)`, as in `LeanPres`. Universe levels are decided as in `LeanPres`, by axioms the table
answers with lean4lean's verified decision: `(lean.level L L')`, and here also `(lean.level-zero L)`
(equivalence to `0`) and `(lean.never-prop L)` (by the policy: non-equivalence to `0`, the
kernel's test, or the stricter syntactic test `levelNeverZero`, which decides that a level is never
zero). As admissions sent to the MeTTa kernel
these families, and the literal rules, are infinite; there they are candidate side conditions of
the framework.

Examples (`LeanPresExtControls`): `let x := Prop; x` has the type `Type`, a pair's projection
reduces, a pair is the constructor of its projections. Negative example
(`Controls.letRule_early_absent`): a `let` rule that asks its name fresh before the premise binding
the name is not determined.

## Modules

`LeanPresExtTerms` (the encoding and the framework's term functions), `LeanPresExtSound`
(soundness), `LeanPresExtComplete` (completeness and adequacy), `LeanPresExtKernel` (the kernel
checks the presentation) and `LeanPresExtControls` (controls).
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanExt

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings
open Mettapedia.Logic.TierZero.LogicalFramework
open Mettapedia.Logic.TierZero.Adequacy.LeanCore
open Mettapedia.Languages.Lean
open Mettapedia.Languages.Lean.Spec hiding Env EnvClosed
open Lean4Lean

/-! ## Terms -/

/-- `(lean:let V (bind A B))`: `let x : A := V; B`. -/
def letT (v a b : Tm) : Tm := ex [sym "lean:let", v, bnd a b]
/-- `(lean:proj C I S)`. -/
def projT (c : Tm) (i : ℕ) (s : Tm) : Tm := ex [sym "lean:proj", c, num i, s]
/-- `(lean:snoc-let G x A V)`. -/
def snocLetT (g x a v : Tm) : Tm := ex [sym "lean:snoc-let", g, x, a, v]

/-- The application spine `(lean:app … (lean:app H A₁) … Aₙ)`. -/
def appsT (h : Tm) : List Tm → Tm
  | [] => h
  | a :: as => appsT (appT h a) as

/-- `(lean.vlookup G x V T)`. -/
def vlookupT (g x v t : Tm) : Tm := jd "lean.vlookup" [g, x, v, t]
/-- `(lean.fstep G R P L)`. -/
def fstepT (g r p l : Tm) : Tm := jd "lean.fstep" [g, r, p, l]
/-- `(lean.level-zero L)`. -/
def levelZeroT (l : Tm) : Tm := jd "lean.level-zero" [l]
/-- `(lean.never-prop L)`. -/
def neverPropT (l : Tm) : Tm := jd "lean.never-prop" [l]

/-- A literal's value as a MeTTa atom: a number or a string. -/
def litVal : _root_.Lean.Literal → Tm
  | .natVal n => num n
  | .strVal s => str s

/-- A literal as a kernel term: `(lean:lit 3)`, `(lean:lit "abc")`. -/
def encLit (l : _root_.Lean.Literal) : Tm := ex [sym "lean:lit", litVal l]

/-- **A term of Lean's specification as a kernel term**, under `d` binders, in a context whose
variables have the names `ns`, innermost first (`LeanPres.encN`, with `let`, literals and
projections). -/
def encX (ns : List ℕ) : ℕ → Expr → Tm
  | d, .bvar i => encVar ns d i
  | _, .sort l => sortT (encL l)
  | _, .const c ls => constT (encName c) (ls.map encL)
  | d, .app f a => appT (encX ns d f) (encX ns d a)
  | d, .lam a b => lamT (encX ns d a) (encX ns (d + 1) b)
  | d, .forallE a b => piT (encX ns d a) (encX ns (d + 1) b)
  | d, .letE a v b => letT (encX ns d v) (encX ns d a) (encX ns (d + 1) b)
  | _, .lit l => encLit l
  | d, .proj t i s => projT (encName t) i (encX ns d s)

/-- **A local context as a kernel term**: a hypothesis `x : A` or a `let` variable `x : A := V`,
read in the context after it, declares the name `n`. -/
def encCtxX : List ℕ → List LocalDecl → Tm
  | n :: ns, .cdecl a :: Γ => snocT (encCtxX ns Γ) (fvar n) (encX ns 0 a)
  | n :: ns, .ldecl a v :: Γ => snocLetT (encCtxX ns Γ) (fvar n) (encX ns 0 a) (encX ns 0 v)
  | _, _ => nilT

/-- **The judgment `Γ ⊢ e ≡ e' : A` as a kernel judgment**, in the names `ns`. -/
def encEqX (ns : List ℕ) (Γ : List LocalDecl) (e e' a : Expr) : Tm :=
  eqT (encCtxX ns Γ) (encX ns 0 e) (encX ns 0 e') (encX ns 0 a)

/-- The judgment in the canonical names, the de Bruijn levels. -/
def encJX (Γ : List LocalDecl) (e e' a : Expr) : Tm := encEqX (levels Γ.length) Γ e e' a

/-! ## Patterns -/

/-- `(lean:let V (bind A B))`. -/
def letP (v a b : Pat) : Pat := pex [psym "lean:let", v, pbnd a b]
/-- `(lean:proj C I S)`. -/
def projP (c : Pat) (i : ℕ) (s : Pat) : Pat := pex [psym "lean:proj", c, pnum i, s]
/-- `(lean:snoc-let G x A V)`. -/
def snocLetP (g x a v : Pat) : Pat := pex [psym "lean:snoc-let", g, x, a, v]
/-- `(lean:const C L)`, the level list `L` one value. -/
def constLP (c l : Pat) : Pat := pex [psym "lean:const", c, l]

/-- The application spine of a pattern. -/
def appsP (h : Pat) : List Pat → Pat
  | [] => h
  | a :: as => appsP (appP h a) as

/-- `(lean.vlookup G x V T)`. -/
def vlookupJ (g x v t : Pat) : Pat := pjd "lean.vlookup" [g, x, v, t]
/-- `(lean.fstep G R P L)`. -/
def fstepJ (g r p l : Pat) : Pat := pjd "lean.fstep" [g, r, p, l]
/-- `(lean.level-zero L)`. -/
def levelZeroJ (l : Pat) : Pat := pjd "lean.level-zero" [l]
/-- `(lean.never-prop L)`. -/
def neverPropJ (l : Pat) : Pat := pjd "lean.never-prop" [l]

/-- A literal's value as a closed pattern. -/
def litValP : _root_.Lean.Literal → Pat
  | .natVal n => pnum n
  | .strVal s => pstr s

/-- A literal as a closed pattern. -/
def litP (l : _root_.Lean.Literal) : Pat := pex [psym "lean:lit", litValP l]

/-- A term of a declaration with `k` universe parameters as a pattern, its parameters the formals
`off, …, off + k - 1` (`LeanPres.patE`, with `let`, literals and projections). -/
def patX (off k : ℕ) : Expr → Pat
  | .bvar i => .idx i
  | .sort l => sortP (patL off k l)
  | .const c ls => constP (nameP c) (ls.map (patL off k))
  | .app f a => appP (patX off k f) (patX off k a)
  | .lam a b => lamP (patX off k a) (patX off k b)
  | .forallE a b => piP (patX off k a) (patX off k b)
  | .letE a v b => letP (patX off k v) (patX off k a) (patX off k b)
  | .lit l => litP l
  | .proj t i s => projP (nameP t) i (patX off k s)

/-! ## The context rules -/

/-- `lean:lookup.here-let` (g x a v): `(given (lean:snoc-let g x a v))
⊢ (lean.lookup (lean:snoc-let g x a v) x a)`. -/
def lookupHereLetRule : Rule :=
  ⟨4, [.given (snocLetP (pv 0) (pv 1) (pv 2) (pv 3))],
    lookupJ (snocLetP (pv 0) (pv 1) (pv 2) (pv 3)) (pv 1) (pv 2)⟩

/-- `lean:lookup.there-let` (g x a y b w): `(lean.lookup g x a) (given (lean:snoc-let g y b w))
⊢ (lean.lookup (lean:snoc-let g y b w) x a)`. -/
def lookupThereLetRule : Rule :=
  ⟨6, [.judg (lookupJ (pv 0) (pv 1) (pv 2)), .given (snocLetP (pv 0) (pv 3) (pv 4) (pv 5))],
    lookupJ (snocLetP (pv 0) (pv 3) (pv 4) (pv 5)) (pv 1) (pv 2)⟩

/-- The context rules every fragment uses: the type of a `let` variable. -/
def ctxRulesX : List (String × Rule) :=
  [("lean:lookup.here-let", lookupHereLetRule), ("lean:lookup.there-let", lookupThereLetRule)]

/-! ## `let` -/

/-- `lean:vlookup.here` (g x a v): `(given (lean:snoc-let g x a v))
⊢ (lean.vlookup (lean:snoc-let g x a v) x v a)`. -/
def vlookupHereRule : Rule :=
  ⟨4, [.given (snocLetP (pv 0) (pv 1) (pv 2) (pv 3))],
    vlookupJ (snocLetP (pv 0) (pv 1) (pv 2) (pv 3)) (pv 1) (pv 3) (pv 2)⟩

/-- `lean:vlookup.there` (g x v a y b): `(lean.vlookup g x v a) (given (lean:snoc g y b))
⊢ (lean.vlookup (lean:snoc g y b) x v a)`. -/
def vlookupThereRule : Rule :=
  ⟨6, [.judg (vlookupJ (pv 0) (pv 1) (pv 2) (pv 3)), .given (snocP (pv 0) (pv 4) (pv 5))],
    vlookupJ (snocP (pv 0) (pv 4) (pv 5)) (pv 1) (pv 2) (pv 3)⟩

/-- `lean:vlookup.there-let` (g x v a y b w): `(lean.vlookup g x v a)
(given (lean:snoc-let g y b w)) ⊢ (lean.vlookup (lean:snoc-let g y b w) x v a)`. -/
def vlookupThereLetRule : Rule :=
  ⟨7, [.judg (vlookupJ (pv 0) (pv 1) (pv 2) (pv 3)), .given (snocLetP (pv 0) (pv 4) (pv 5) (pv 6))],
    vlookupJ (snocLetP (pv 0) (pv 4) (pv 5) (pv 6)) (pv 1) (pv 2) (pv 3)⟩

/-- `lean:var-zeta` (g x v t): `(lean.vlookup g x v t) ⊢ (lean.eq g x v t)`. -/
def varZetaRule : Rule :=
  ⟨4, [.judg (vlookupJ (pv 0) (pv 1) (pv 2) (pv 3))], eqJ (pv 0) (pv 1) (pv 2) (pv 3)⟩

/-- `lean:let` (g A A' u v v' x b b' B body body' Bb r): `(lean.eq g A A' (lean:sort u))
(lean.eq g v v' A) (lean.eq (lean:snoc-let g x A v) b b' B) (atom-kind x name) (absent-from x g)
(is body (abstract x b)) (is body' (abstract x b')) (is Bb (abstract x B)) (is r (open Bb v))
⊢ (lean.eq g (lean:let v (bind A body)) (lean:let v' (bind A' body')) r)`. -/
def letRule : Rule :=
  ⟨14, [.judg (eqJ (pv 0) (pv 1) (pv 2) (sortP (pv 3))),
      .judg (eqJ (pv 0) (pv 4) (pv 5) (pv 1)),
      .judg (eqJ (snocLetP (pv 0) (pv 6) (pv 1) (pv 4)) (pv 7) (pv 8) (pv 9)),
      .atomKind (pv 6) (psym "name"), .absent (pv 6) (pv 0),
      .isAbstract (pv 10) (pv 6) (pv 7), .isAbstract (pv 11) (pv 6) (pv 8),
      .isAbstract (pv 12) (pv 6) (pv 9), .isOpen (pv 13) (pv 12) (pv 4)],
    eqJ (pv 0) (letP (pv 4) (pv 1) (pv 10)) (letP (pv 5) (pv 2) (pv 11)) (pv 13)⟩

/-- `lean:zeta` (g v A x b B body Bb r rt): `(lean.eq g v v A)
(lean.eq (lean:snoc-let g x A v) b b B) (atom-kind x name) (absent-from x g)
(is body (abstract x b)) (is Bb (abstract x B)) (is r (open body v)) (is rt (open Bb v))
⊢ (lean.eq g (lean:let v (bind A body)) r rt)`. -/
def zetaRule : Rule :=
  ⟨10, [.judg (eqJ (pv 0) (pv 1) (pv 1) (pv 2)),
      .judg (eqJ (snocLetP (pv 0) (pv 3) (pv 2) (pv 1)) (pv 4) (pv 4) (pv 5)),
      .atomKind (pv 3) (psym "name"), .absent (pv 3) (pv 0),
      .isAbstract (pv 6) (pv 3) (pv 4), .isAbstract (pv 7) (pv 3) (pv 5),
      .isOpen (pv 8) (pv 6) (pv 1), .isOpen (pv 9) (pv 7) (pv 1)],
    eqJ (pv 0) (letP (pv 1) (pv 2) (pv 6)) (pv 8) (pv 9)⟩

/-! ## Steps past a field -/

/-- `lean:fstep.free` (g r d b l): `(lean.eq g r (lean:pi (bind d b)) (lean:sort l))
(absent-from (bv 0) b) ⊢ (lean.fstep g r (lean:pi (bind d b)) l)`: the rest does not mention the
field. -/
def fstepFreeRule : Rule :=
  ⟨5, [.judg (eqJ (pv 0) (pv 1) (piP (pv 2) (pv 3)) (sortP (pv 4))), .absent (.idx 0) (pv 3)],
    fstepJ (pv 0) (pv 1) (piP (pv 2) (pv 3)) (pv 4)⟩

/-- `lean:fstep.prop` (g r d b l): `(lean.eq g r (lean:pi (bind d b)) (lean:sort l))
(lean.eq g d d (lean:sort (lean:zero))) ⊢ (lean.fstep g r (lean:pi (bind d b)) l)`: the field is a
proof. -/
def fstepPropRule : Rule :=
  ⟨5, [.judg (eqJ (pv 0) (pv 1) (piP (pv 2) (pv 3)) (sortP (pv 4))),
      .judg (eqJ (pv 0) (pv 2) (pv 2) (sortP zeroP))],
    fstepJ (pv 0) (pv 1) (piP (pv 2) (pv 3)) (pv 4)⟩

/-- The rules of `let` and of the steps past a field, which only the extended fragment has. -/
def extRulesX : List (String × Rule) :=
  [("lean:vlookup.here", vlookupHereRule), ("lean:vlookup.there", vlookupThereRule),
   ("lean:vlookup.there-let", vlookupThereLetRule), ("lean:var-zeta", varZetaRule),
   ("lean:let", letRule), ("lean:zeta", zetaRule),
   ("lean:fstep.free", fstepFreeRule), ("lean:fstep.prop", fstepPropRule)]

/-- **The fixed rules of a fragment**: lean4lean's core rules (`leanRules`), the context rules, and
with the extensions the rules of `let` and of the steps past a field. -/
def coreRulesX (ext : Bool) : List (String × Rule) :=
  leanRules ++ ctxRulesX ++ (if ext then extRulesX else [])

/-! ## Literals -/

/-- **The literal `n`** (`natLitDF`): `(lean.eq g C C Nat) ⊢ (lean.eq g (lean:lit n) C Nat)`,
where `C` is the literal's constructor form (`natLitToConstructor n`). -/
def natLitRule (n : ℕ) : Rule :=
  ⟨1, [.judg (eqJ (pv 0) (patX 0 0 (natLitToConstructor n)) (patX 0 0 (natLitToConstructor n))
      (patX 0 0 (.const natName [])))],
    eqJ (pv 0) (litP (.natVal n)) (patX 0 0 (natLitToConstructor n)) (patX 0 0 (.const natName []))⟩

/-- **The literal `s`** (`strLitDF`): `(lean.eq g C C String)
⊢ (lean.eq g (lean:lit s) C String)`, where `C` is the literal's constructor form
(`strLitToConstructor s`). -/
def strLitRule (s : String) : Rule :=
  ⟨1, [.judg (eqJ (pv 0) (patX 0 0 (strLitToConstructor s)) (patX 0 0 (strLitToConstructor s))
      (patX 0 0 (.const stringName [])))],
    eqJ (pv 0) (litP (.strVal s)) (patX 0 0 (strLitToConstructor s)) (patX 0 0 (.const stringName []))⟩

/-! ## Projections

The formals of `projRule tn nL nP nI ctorTy i guarded`, with `b = projBase nL nP nI` and
`N = nP + i` steps: the context `0`; the levels `1 … nL`; the parameters and the indices from
`1 + nL`; the structure's sort `b`; the two structures `b + 1`, `b + 2`; for each step `t < N`, its
domain, body and level and the type after it (`stepD`, `stepB`, `stepL`, `stepR`); the field's
type, the last body, the last level and the field's sort from `projFin b N`. -/

/-- The formal of the structure's sort. -/
def projBase (nL nP nI : ℕ) : ℕ := 1 + nL + nP + nI
/-- The formal of step `t`'s domain. -/
def stepD (b t : ℕ) : ℕ := b + 3 + 4 * t
/-- The formal of step `t`'s body. -/
def stepB (b t : ℕ) : ℕ := b + 4 + 4 * t
/-- The formal of step `t`'s level. -/
def stepL (b t : ℕ) : ℕ := b + 5 + 4 * t
/-- The formal of the type after step `t`. -/
def stepR (b t : ℕ) : ℕ := b + 6 + 4 * t
/-- The first formal past the steps. -/
def projFin (b N : ℕ) : ℕ := b + 3 + 4 * N

/-- The structure's levels `l₀ … l_{nL-1}`. -/
def projLevelsP (nL : ℕ) : List Pat := (List.range nL).map (fun j => pv (1 + j))

/-- The structure's parameters and indices. -/
def projArgsP (nL n : ℕ) : List Pat := (List.range n).map (fun j => pv (1 + nL + j))

/-- The structure's type `T.{l} params indices`. -/
def projTyP (tn : Name) (nL nP nI : ℕ) : Pat :=
  appsP (constP (nameP tn) (projLevelsP nL)) (projArgsP nL (nP + nI))

/-- The type before step `t`: the constructor's type at the levels, then the type the step before
computed. -/
def stepRP (nL b : ℕ) (ctorTy : Expr) : ℕ → Pat
  | 0 => patX 1 nL ctorTy
  | t + 1 => pv (stepR b t)

/-- The argument of step `t`: a parameter, then the projection of an earlier field. -/
def stepArgP (tn : Name) (nL nP b t : ℕ) : Pat :=
  if t < nP then pv (1 + nL + t) else projP (nameP tn) (t - nP) (pv (b + 1))

/-- The judgment of step `t`: a typed equality with a product, a guarded one past a field. -/
def stepJ (nL nP b : ℕ) (ctorTy : Expr) (guarded : Bool) (t : ℕ) : Pat :=
  if guarded && decide (nP ≤ t) then
    fstepJ (pv 0) (stepRP nL b ctorTy t) (piP (pv (stepD b t)) (pv (stepB b t))) (pv (stepL b t))
  else
    eqJ (pv 0) (stepRP nL b ctorTy t) (piP (pv (stepD b t)) (pv (stepB b t))) (sortP (pv (stepL b t)))

/-- The premises of step `t`: its judgment, and the type after it, the body opened at the
argument. -/
def stepPrems (tn : Name) (nL nP b : ℕ) (ctorTy : Expr) (guarded : Bool) (t : ℕ) : List Premise :=
  [.judg (stepJ nL nP b ctorTy guarded t), .isOpen (pv (stepR b t)) (pv (stepB b t)) (stepArgP tn nL nP b t)]

/-- The premises typing the structure: its type at its sort, the two structures at the type, its
levels. -/
def projHeadPrems (tn : Name) (nL nP nI : ℕ) : List Premise :=
  [.judg (eqJ (pv 0) (projTyP tn nL nP nI) (projTyP tn nL nP nI) (sortP (pv (projBase nL nP nI)))),
   .judg (eqJ (pv 0) (pv (projBase nL nP nI + 1)) (pv (projBase nL nP nI + 2)) (projTyP tn nL nP nI))] ++
  (List.range nL).map (fun j => .judg (levelJ (pv (1 + j)) (pv (1 + j))))

/-- The last premises: the last product, the field's type at its sort, and the guard. -/
def projFinalPrems (nL nP nI : ℕ) (ctorTy : Expr) (i : ℕ) (guarded : Bool) : List Premise :=
  [.judg (eqJ (pv 0) (stepRP nL (projBase nL nP nI) ctorTy (nP + i))
      (piP (pv (projFin (projBase nL nP nI) (nP + i))) (pv (projFin (projBase nL nP nI) (nP + i) + 1)))
      (sortP (pv (projFin (projBase nL nP nI) (nP + i) + 2)))),
   .judg (eqJ (pv 0) (pv (projFin (projBase nL nP nI) (nP + i))) (pv (projFin (projBase nL nP nI) (nP + i)))
      (sortP (pv (projFin (projBase nL nP nI) (nP + i) + 3)))),
   if guarded then .judg (levelZeroJ (pv (projFin (projBase nL nP nI) (nP + i) + 3)))
   else .judg (neverPropJ (pv (projBase nL nP nI)))]

/-- **The projection of field `i`** (`projDF`) of the structure `tn` with `nL` universe
parameters, `nP` parameters, `nI` indices and the constructor's type `ctorTy`; `guarded` selects
the guard (`projHeadPrems`, `stepPrems`, `projFinalPrems`): the conclusion is
`(lean.eq g (lean:proj tn i s) (lean:proj tn i s') F)`. -/
def projRule (tn : Name) (nL nP nI : ℕ) (ctorTy : Expr) (i : ℕ) (guarded : Bool) : Rule :=
  ⟨projFin (projBase nL nP nI) (nP + i) + 4,
    projHeadPrems tn nL nP nI ++
      (List.range (nP + i)).flatMap (stepPrems tn nL nP (projBase nL nP nI) ctorTy guarded) ++
      projFinalPrems nL nP nI ctorTy i guarded,
    eqJ (pv 0) (projP (nameP tn) i (pv (projBase nL nP nI + 1)))
      (projP (nameP tn) i (pv (projBase nL nP nI + 2))) (pv (projFin (projBase nL nP nI) (nP + i)))⟩

/-- The constructor application `C.{L} a₀ … a_{n-1}` of the formals `L` (`1`) and `2 …`. -/
def ctorAppP (ctorNm : Name) (n : ℕ) : Pat :=
  appsP (constLP (nameP ctorNm) (pv 1)) ((List.range n).map (fun j => pv (2 + j)))

/-- **Projection reduction** (`projBeta`) of field `i` of the structure `tn` with the constructor
`ctorNm` of `nP` parameters and `nF` fields: `(lean.eq g P P F) (lean.eq g a a F)
⊢ (lean.eq g P a F)`, where `P` is `(lean:proj tn i (C.{L} a₀ … a_{nP+nF-1}))` and `a` is
`a_{nP+i}`. -/
def projBetaRule (tn ctorNm : Name) (nP nF i : ℕ) : Rule :=
  ⟨nP + nF + 3,
    [.judg (eqJ (pv 0) (projP (nameP tn) i (ctorAppP ctorNm (nP + nF)))
        (projP (nameP tn) i (ctorAppP ctorNm (nP + nF))) (pv (2 + (nP + nF)))),
     .judg (eqJ (pv 0) (pv (2 + (nP + i))) (pv (2 + (nP + i))) (pv (2 + (nP + nF))))],
    eqJ (pv 0) (projP (nameP tn) i (ctorAppP ctorNm (nP + nF))) (pv (2 + (nP + i)))
      (pv (2 + (nP + nF)))⟩

/-- The structure's type `T.{L} p₀ … p_{nP-1}` of the formals `L` (`2`) and `3 …`. -/
def etaTyP (tn : Name) (nP : ℕ) : Pat :=
  appsP (constLP (nameP tn) (pv 2)) ((List.range nP).map (fun j => pv (3 + j)))

/-- The constructor applied to the parameters and to the projections of `e` (`1`). -/
def etaCtorP (tn ctorNm : Name) (nP nF : ℕ) : Pat :=
  appsP (constLP (nameP ctorNm) (pv 2))
    ((List.range nP).map (fun j => pv (3 + j)) ++ (List.range nF).map (fun j => projP (nameP tn) j (pv 1)))

/-- **Structure eta** (`structEta`) of the structure `tn` with the constructor `ctorNm` of `nP`
parameters and `nF` fields: `(lean.eq g e e T) (lean.eq g K K T) ⊢ (lean.eq g e K T)`, where `T` is
`T.{L} params` and `K` is `C.{L} params (lean:proj tn 0 e) … (lean:proj tn (nF-1) e)`. -/
def structEtaRule (tn ctorNm : Name) (nP nF : ℕ) : Rule :=
  ⟨nP + 3,
    [.judg (eqJ (pv 0) (pv 1) (pv 1) (etaTyP tn nP)),
     .judg (eqJ (pv 0) (etaCtorP tn ctorNm nP nF) (etaCtorP tn ctorNm nP nF) (etaTyP tn nP))],
    eqJ (pv 0) (pv 1) (etaCtorP tn ctorNm nP nF) (etaTyP tn nP)⟩

/-! ## The environment's rules -/

/-- **A constant `c : ty` of `k` universe parameters** (`constDF`): `(given g) (lean.level l₁ l₁')
… (lean.level lₖ lₖ') ⊢ (lean.eq g (lean:const c (l₁ … lₖ)) (lean:const c (l₁' … lₖ')) ty[l])`. -/
def constRuleX (c : Name) (k : ℕ) (ty : Expr) : Rule :=
  ⟨2 * k + 1,
    .given (pv 0) :: (List.range k).map (fun i => .judg (levelJ (pv (1 + i)) (pv (1 + k + i)))),
    eqJ (pv 0) (constP (nameP c) ((List.range k).map (fun i => pv (1 + i))))
      (constP (nameP c) ((List.range k).map (fun i => pv (1 + k + i)))) (patX 1 k ty)⟩

/-- **An equation `lhs ≡ rhs : ty` of `k` universe parameters** (`delta`, `extra`): `(given g)
(lean.level l₁ l₁) … (lean.level lₖ lₖ) ⊢ (lean.eq g lhs[l] rhs[l] ty[l])`. -/
def eqnRule (k : ℕ) (lhs rhs ty : Expr) : Rule :=
  ⟨k + 1, .given (pv 0) :: (List.range k).map (fun i => .judg (levelJ (pv (1 + i)) (pv (1 + i)))),
    eqJ (pv 0) (patX 1 k lhs) (patX 1 k rhs) (patX 1 k ty)⟩

/-- The axiom `(lean.level-zero l)`. -/
def levelZeroRule (l : VLevel) : Rule := ⟨0, [], levelZeroJ (levelPat l)⟩

/-- The axiom `(lean.never-prop l)`. -/
def neverPropRule (l : VLevel) : Rule := ⟨0, [], neverPropJ (levelPat l)⟩

/-! ## Deciding the environment's conditions -/

/-- `constAllowed`, decided. -/
def constAllowedB : DefinitionSafety → ConstInfo → Bool
  | .unsafe, _ => true
  | .partial, ci => !ci.isUnsafe
  | .safe, ci => !ci.isUnsafe && !ci.isPartial

theorem constAllowedB_iff (safety : DefinitionSafety) (ci : ConstInfo) :
    constAllowedB safety ci = true ↔ constAllowed safety ci := by
  unfold constAllowed
  cases safety <;> cases hu : ci.isUnsafe <;> cases hp : ci.isPartial <;>
    simp [constAllowedB, hu, hp]

/-- The Prelude's `Nat` record, decided. -/
def isNatInductInfo : ConstInfo → Bool
  | .inductInfo n 0 (.sort (.succ .zero)) 0 0 0 [a] [z, s] true false false =>
      decide (n = natName) && decide (a = natName) && decide (z = natZeroName) && decide (s = natSuccName)
  | _ => false

theorem isNatInductInfo_iff (ci : ConstInfo) : isNatInductInfo ci = true ↔ ci = natInductInfo := by
  constructor
  · intro h
    unfold isNatInductInfo at h
    split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h
      rfl
    · cases h
  · rintro rfl
    simp [isNatInductInfo, natInductInfo]

/-- The Prelude's trust for natural-number literals: `E` declares `Nat` as the Prelude does. -/
def natPreludeB (E : Spec.Env) : Bool :=
  match E.lookup natName with
  | some ci => isNatInductInfo ci
  | none => false

theorem natPreludeB_iff (E : Spec.Env) : natPreludeB E = true ↔ E.lookup natName = some natInductInfo := by
  unfold natPreludeB
  cases h : E.lookup natName with
  | none => simp
  | some ci => simp [isNatInductInfo_iff]

/-- The trust for string literals: `E` declares `String`, allowed at the safety. -/
def stringDeclaredB (safety : DefinitionSafety) (E : Spec.Env) : Bool :=
  match E.lookup stringName with
  | some ci => constAllowedB safety ci
  | none => false

theorem stringDeclaredB_iff (safety : DefinitionSafety) (E : Spec.Env) :
    stringDeclaredB safety E = true ↔ ∃ ci, E.lookup stringName = some ci ∧ constAllowed safety ci := by
  unfold stringDeclaredB
  cases h : E.lookup stringName with
  | none => simp
  | some ci => simp [constAllowedB_iff]

/-- The projection policy's test that a sort is never `Prop`: the syntactic test `levelNeverZero`,
which decides that a level is never zero (`levelNeverZero_iff`), or non-equivalence to `0`, the
kernel's test. -/
def neverPropB : ProjGuardPolicy → VLevel → Bool
  | .strictNeverZero, l => levelNeverZero l
  | .semEqZero, l => !decide (l ≈ .zero)

theorem neverPropB_iff (pg : ProjGuardPolicy) (l : VLevel) :
    neverPropB pg l = true ↔ projStructNeverProp pg l := by
  cases pg
  · exact levelNeverZero_iff l
  · simp [neverPropB, projStructNeverProp]

/-- The constant rule of `c`, when `E` declares it allowed and with its levels in scope. -/
def constRuleOf (safety : DefinitionSafety) (E : Spec.Env) (c : Name) : Option Rule :=
  match E.lookup c with
  | some ci =>
      if constAllowedB safety ci = true ∧ ci.type.LevelWF ci.uvars then some (constRuleX c ci.uvars ci.type)
      else none
  | none => none

/-- The unfolding of `c`, when `E` declares it an allowed definition or theorem with its levels in
scope. -/
def deltaRuleOf (safety : DefinitionSafety) (E : Spec.Env) (c : Name) : Option Rule :=
  match E.lookup c with
  | some ci =>
      match ci.deltaValue? with
      | some val =>
          if constAllowedB safety ci = true ∧ ci.type.LevelWF ci.uvars ∧ val.LevelWF ci.uvars then
            some (eqnRule ci.uvars (.const c (VLevel.params ci.uvars)) val ci.type)
          else none
      | none => none
  | none => none

/-- The projection rule of field `i` of `tn`, when `E` declares `tn` an inductive type with one
constructor, of `tn`'s parameters, more than `i` fields and as many universe parameters, its type's
levels in scope. -/
def projRuleOf (E : Spec.Env) (tn : Name) (i : ℕ) (guarded : Bool) : Option Rule :=
  match E.lookup tn with
  | some (.inductInfo tn' indU _ nP nI _ _ [ctorNm] _ _ _) =>
      match E.lookup ctorNm with
      | some (.ctorInfo ctorNm' ctorU ctorTy tn'' cidx nP' nF _) =>
          if tn' = tn ∧ ctorNm' = ctorNm ∧ tn'' = tn ∧ cidx = 0 ∧ nP' = nP ∧ i < nF ∧ indU = ctorU ∧
              ctorTy.LevelWF ctorU then
            some (projRule tn indU nP nI ctorTy i guarded)
          else none
      | _ => none
  | _ => none

/-- The projection reduction of field `i` of `tn`, for an inductive type with one constructor. -/
def projBetaRuleOf (E : Spec.Env) (tn : Name) (i : ℕ) : Option Rule :=
  match E.lookup tn with
  | some (.inductInfo tn' _ _ nP _ _ _ [ctorNm] _ _ _) =>
      match E.lookup ctorNm with
      | some (.ctorInfo ctorNm' _ _ tn'' cidx nP' nF _) =>
          if tn' = tn ∧ ctorNm' = ctorNm ∧ tn'' = tn ∧ cidx = 0 ∧ nP' = nP ∧ i < nF then
            some (projBetaRule tn ctorNm nP nF i)
          else none
      | _ => none
  | _ => none

/-- Structure eta of `tn`, for an inductive type with one constructor, no indices and no
recursive occurrence. -/
def structEtaRuleOf (E : Spec.Env) (tn : Name) : Option Rule :=
  match E.lookup tn with
  | some (.inductInfo tn' _ _ nP nI _ _ [ctorNm] isRec _ _) =>
      match E.lookup ctorNm with
      | some (.ctorInfo ctorNm' _ _ tn'' cidx nP' nF _) =>
          if tn' = tn ∧ nI = 0 ∧ isRec = false ∧ ctorNm' = ctorNm ∧ tn'' = tn ∧ cidx = 0 ∧ nP' = nP then
            some (structEtaRule tn ctorNm nP nF)
          else none
      | _ => none
  | _ => none

/-! ## The rule table -/

/-- Rule names: a fixed rule, a constant, an unfolding, an equation, a literal, a projection (with
its guard), a projection reduction, structure eta, a level axiom. -/
inductive RuleNameX where
  | core (name : String)
  | const (c : Name)
  | delta (c : Name)
  | extra (df : Equation)
  | natLit (n : ℕ)
  | strLit (s : String)
  | proj (tn : Name) (i : ℕ) (guarded : Bool)
  | projBeta (tn : Name) (i : ℕ)
  | structEta (tn : Name)
  | level (l l' : VLevel)
  | levelZero (l : VLevel)
  | neverProp (l : VLevel)

/-- **The rule table of Lean's logic** at the extension flag `ext`, the projection policy `pg`, the
environment `E` with the equations `eqs`, the universe count `U` and the safety `safety`. -/
def extTable (ext : Bool) (pg : ProjGuardPolicy) (E : Spec.Env) (eqs : Equation → Prop)
    [DecidablePred eqs] (U : ℕ) (safety : DefinitionSafety) :
    Env RuleNameX
  | .core s => (coreRulesX ext).lookup s
  | .const c => constRuleOf safety E c
  | .delta c => deltaRuleOf safety E c
  | .extra df =>
      if eqs df ∧ eqAllowed safety df ∧ df.lhs.LevelWF df.uvars ∧ df.rhs.LevelWF df.uvars ∧
          df.type.LevelWF df.uvars then
        some (eqnRule df.uvars df.lhs df.rhs df.type)
      else none
  | .natLit n => if ext = true ∧ natPreludeB E = true then some (natLitRule n) else none
  | .strLit s => if ext = true ∧ stringDeclaredB safety E = true then some (strLitRule s) else none
  | .proj tn i guarded => if ext = true then projRuleOf E tn i guarded else none
  | .projBeta tn i => if ext = true then projBetaRuleOf E tn i else none
  | .structEta tn => if ext = true then structEtaRuleOf E tn else none
  | .level l l' => if l.WF U ∧ l'.WF U ∧ l ≈ l' then some (levelRule l l') else none
  | .levelZero l => if ext = true ∧ l ≈ .zero then some (levelZeroRule l) else none
  | .neverProp l => if ext = true ∧ neverPropB pg l = true then some (neverPropRule l) else none

/-- The presentation of Lean's logic, in a claim's frame. -/
abbrev extPres (ext : Bool) (pg : ProjGuardPolicy) (E : Spec.Env) (eqs : Equation → Prop)
    [DecidablePred eqs] (U : ℕ) (safety : DefinitionSafety)
    (fr : Frame) : Presentation.{0} :=
  presOf (extTable ext pg E eqs U safety) fr

/-- **The quotient's computation is the rule of its equation**: the table has it exactly when the
equation is registered, with or without the extensions. -/
theorem extTable_quotEqn_iff {ext : Bool} {pg : ProjGuardPolicy} {E : Spec.Env}
    {eqs : Equation → Prop} [DecidablePred eqs] {U : ℕ} {safety : DefinitionSafety} :
    extTable ext pg E eqs U safety (.extra quotEqn) =
        some (eqnRule quotEqn.uvars quotEqn.lhs quotEqn.rhs quotEqn.type) ↔ eqs quotEqn := by
  have h1 : quotEqn.lhs.LevelWF quotEqn.uvars := by decide
  have h2 : quotEqn.rhs.LevelWF quotEqn.uvars := by decide
  have h3 : quotEqn.type.LevelWF quotEqn.uvars := by decide
  have h0 : eqAllowed safety quotEqn := fun h => by cases h
  by_cases h : eqs quotEqn <;> simp [extTable, h, h0, h1, h2, h3]

/-! ## Controls -/

namespace Controls

/-- Every fixed rule, with the extensions, is determined. -/
theorem coreRulesX_determined : (coreRulesX true).all (fun x => x.2.determinedB) = true := by
  decide

/-- A `let` rule whose freshness check came before the premise binding the name is not
determined. -/
theorem letRule_early_absent :
    (⟨14, [.judg (eqJ (pv 0) (pv 1) (pv 2) (sortP (pv 3))),
      .judg (eqJ (pv 0) (pv 4) (pv 5) (pv 1)), .absent (pv 6) (pv 0),
      .judg (eqJ (snocLetP (pv 0) (pv 6) (pv 1) (pv 4)) (pv 7) (pv 8) (pv 9)),
      .atomKind (pv 6) (psym "name"),
      .isAbstract (pv 10) (pv 6) (pv 7), .isAbstract (pv 11) (pv 6) (pv 8),
      .isAbstract (pv 12) (pv 6) (pv 9), .isOpen (pv 13) (pv 12) (pv 4)],
    eqJ (pv 0) (letP (pv 4) (pv 1) (pv 10)) (letP (pv 5) (pv 2) (pv 11)) (pv 13)⟩ : Rule).determinedB =
      false := by
  decide

/-- A step past a field whose dependence test reads the body before the premise binding it is not
determined. -/
theorem fstep_early_absent :
    (⟨5, [.absent (.idx 0) (pv 3), .judg (eqJ (pv 0) (pv 1) (piP (pv 2) (pv 3)) (sortP (pv 4)))],
      fstepJ (pv 0) (pv 1) (piP (pv 2) (pv 3)) (pv 4)⟩ : Rule).determinedB = false := by
  decide

/-- **The projection guard's policies differ on a universe parameter**: `Sort u` may be `Prop`, so
under `strictNeverZero` the table has no axiom `(lean.never-prop u)`; `u` is not equivalent to `0`,
so under `semEqZero` it has one. -/
theorem neverProp_param_policies {E : Spec.Env} {eqs : Equation → Prop} [DecidablePred eqs]
    {U : ℕ} {safety : DefinitionSafety} :
    extTable true .strictNeverZero E eqs U safety (.neverProp (.param 0)) = none ∧
    extTable true .semEqZero E eqs U safety (.neverProp (.param 0)) =
      some (neverPropRule (.param 0)) := by
  have hne : ¬ (VLevel.param 0 ≈ VLevel.zero) := fun h => by
    have := VLevel.equiv_def.mp h [1]
    simp [VLevel.eval] at this
  constructor
  · simp [extTable, neverPropB, levelNeverZero]
  · simp [extTable, neverPropB, hne]

end Controls

end Mettapedia.Logic.TierZero.Adequacy.LeanExt
