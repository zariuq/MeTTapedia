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
* Projections (`projDF`): one rule per structure, field and guard, `projRule`, read off the
  declarations of the structure and of its constructor (`structDecls?`). The constructor's type is
  written as a telescope `∀ ΔC, BC`. The type former's type is written as a telescope over a sort,
  `∀ ΓT, Sort lT`; if it is not, because it is a definition, there is one rule for each closed
  telescope for which it may stand (`projAtRuleOf`), with the further premise that the two are
  equal (`projUnfoldPrems`). The structure's type `T.{l} params indices` is typed at `Sort lT` at
  the levels `l`. The constructor's type at `l` is walked literally over the
  parameters and the earlier fields: the type before each step is a product, the constructor's
  own at the first step; the step opens its body at the parameter or at the projection of the
  earlier field (`is … (open …)`) and matches the result against the next product. The last
  product's domain is the field's type, typed at its sort. The guard is the projection policy's:
  the structure's sort is ruled out of `Prop` (`lean.never-prop`), or the projected field is a
  proof (its sort is `0`, `lean.level-zero`) and so is every earlier field the rest of the
  telescope depends on. The dependence is read off the declared telescope (`stepDepends`), since
  instantiating the earlier binders does not change it, so the rule lists one premise for each
  such field (`guardSteps`).
* Projection reduction (`projBeta`): `projBetaRule`, the projection of a constructor application
  is its argument, when the projection and the argument are typed at one type and every argument
  is typed at its domain along the constructor's telescope, walked literally. Structure eta
  (`structEta`): `structEtaRule`, a value of a structure with one constructor, no indices and no
  recursive occurrence is the constructor applied to its parameters and its projections. Every
  projection rule has one formal for each universe parameter of the records, so a use has the
  declared number of levels.
* A structure whose constructor is declared at a type that only unfolds to a telescope has none of
  these rules: Lean's kernel admits no such constructor.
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
reduces, a pair is the constructor of its projections. Negative examples: a `let` rule that asks
its name fresh before the premise binding the name is not determined
(`Controls.letRule_early_absent`), and neither is a walk whose step opens a body before the step
that binds it (`Controls.walk_order`).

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
/-- The application spine of a pattern. -/
def appsP (h : Pat) : List Pat → Pat
  | [] => h
  | a :: as => appsP (appP h a) as

/-- `(lean.vlookup G x V T)`. -/
def vlookupJ (g x v t : Pat) : Pat := pjd "lean.vlookup" [g, x, v, t]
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

/-- The rules of `let`, which only the extended fragment has. -/
def extRulesX : List (String × Rule) :=
  [("lean:vlookup.here", vlookupHereRule), ("lean:vlookup.there", vlookupThereRule),
   ("lean:vlookup.there-let", vlookupThereLetRule), ("lean:var-zeta", varZetaRule),
   ("lean:let", letRule), ("lean:zeta", zetaRule)]

/-- **The fixed rules of a fragment**: lean4lean's core rules (`leanRules`), the context rules, and
with the extensions the rules of `let`. -/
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

The projection rules read the constructor's type as a telescope `∀ ΔC, BC`, and the type former's
type as the telescope over a sort `∀ ΓT, Sort lT` for which it stands, with one formal for each
universe parameter of the records. -/

/-- The formals `off, …, off + n - 1`. -/
def formalsP (off n : ℕ) : List Pat := (List.range n).map (fun j => pv (off + j))

/-! ### Walking the constructor's telescope

The constructor's type at the level formals `1 … nL` is walked over its binders literally. The
type before step `t` is the product of `walkDomP t` and `walkBodyP t`: at step `0` the
constructor's first binder and the rest of its telescope at the levels, after it the formals
`w + 2 (t - 1)` and `w + 2 (t - 1) + 1` that the step before bound. Step `t` (`walkPrem`) opens
the body at the step's argument and matches the result against the next product, binding its
domain and body. -/

/-- The domain of the type before step `t` of a walk whose formals start at `w`. -/
def walkDomP (nL : ℕ) (ΔC : List Expr) (w : ℕ) : ℕ → Pat
  | 0 => patX 1 nL (ΔC.getD 0 (.sort .zero))
  | t + 1 => pv (w + 2 * t)

/-- The body of the type before step `t` of a walk whose formals start at `w`. -/
def walkBodyP (nL : ℕ) (ΔC : List Expr) (BC : Expr) (w : ℕ) : ℕ → Pat
  | 0 => patX 1 nL (Expr.forallTel (ΔC.drop 1) BC)
  | t + 1 => pv (w + 2 * t + 1)

/-- Step `t` of a walk with the arguments `arg`: `(is (lean:pi (bind D B)) (open R A))`, the body
`R` of the type before the step opened at the argument `A` is the next product. -/
def walkPrem (nL : ℕ) (ΔC : List Expr) (BC : Expr) (w : ℕ) (arg : ℕ → Pat) (t : ℕ) :
    Premise :=
  .isOpen (piP (walkDomP nL ΔC w (t + 1)) (walkBodyP nL ΔC BC w (t + 1)))
    (walkBodyP nL ΔC BC w t) (arg t)

/-! ### Projection typing

The formals of `projRule tn nL nP nI lT ΔC BC i guarded`, with `b = projBase nL nP nI` and
`N = nP + i` steps: the context `0`; the levels `1 … nL`; the parameters and the indices from
`1 + nL`; the two structures `b`, `b + 1`; the walk's formals from `b + 2`, two for each step;
the field's sort `projFieldLvl b N`. -/

/-- The formal of the first structure. -/
def projBase (nL nP nI : ℕ) : ℕ := 1 + nL + nP + nI

/-- The formal of the field's sort, past the walk's formals. -/
def projFieldLvl (b N : ℕ) : ℕ := b + 2 + 2 * N

/-- The structure's type `T.{l} params indices`. -/
def projTyP (tn : Name) (nL nP nI : ℕ) : Pat :=
  appsP (constP (nameP tn) (formalsP 1 nL)) (formalsP (1 + nL) (nP + nI))

/-- The argument of step `t`: a parameter, then the projection of an earlier field of the first
structure. -/
def stepArgP (tn : Name) (nL nP b t : ℕ) : Pat :=
  if t < nP then pv (1 + nL + t) else projP (nameP tn) (t - nP) (pv b)

/-- Whether the rest of the telescope `ΔC`, `BC` after its binder `t` mentions that binder. -/
def stepDepends (ΔC : List Expr) (BC : Expr) (t : ℕ) : Bool :=
  (Expr.forallTel (ΔC.drop (t + 1)) BC).hasLooseBVar 0

/-- The steps past the fields before field `i` on which the rest of the telescope depends. -/
def guardSteps (nP i : ℕ) (ΔC : List Expr) (BC : Expr) : List ℕ :=
  (List.range (nP + i)).filter fun t => decide (nP ≤ t) && stepDepends ΔC BC t

/-- The premises typing the structure: its type at the former's declared sort at the levels, the
two structures at the type, the levels. -/
def projHeadPrems (tn : Name) (nL nP nI : ℕ) (lT : VLevel) : List Premise :=
  [.judg (eqJ (pv 0) (projTyP tn nL nP nI) (projTyP tn nL nP nI) (sortP (patL 1 nL lT))),
   .judg (eqJ (pv 0) (pv (projBase nL nP nI)) (pv (projBase nL nP nI + 1))
     (projTyP tn nL nP nI))] ++
  (List.range nL).map (fun j => .judg (levelJ (pv (1 + j)) (pv (1 + j))))

/-- The walk over the parameters and the fields before field `i`. -/
def projWalkPrems (tn : Name) (nL nP nI : ℕ) (ΔC : List Expr) (BC : Expr) (i : ℕ) :
    List Premise :=
  (List.range (nP + i)).map
    (walkPrem nL ΔC BC (projBase nL nP nI + 2) (stepArgP tn nL nP (projBase nL nP nI)))

/-- The guard's premises on the earlier fields: with `guarded`, the type of every earlier field the
rest of the telescope depends on is a proposition. -/
def projGuardPrems (nL nP nI : ℕ) (ΔC : List Expr) (BC : Expr) (i : ℕ) (guarded : Bool) :
    List Premise :=
  (if guarded then guardSteps nP i ΔC BC else []).map fun t =>
    .judg (eqJ (pv 0) (walkDomP nL ΔC (projBase nL nP nI + 2) t)
      (walkDomP nL ΔC (projBase nL nP nI + 2) t) (sortP zeroP))

/-- The last premises: the field's type at its sort, and the guard: the field is a proof, or the
structure's sort is ruled out of `Prop`. -/
def projFinalPrems (nL nP nI : ℕ) (lT : VLevel) (ΔC : List Expr) (i : ℕ) (guarded : Bool) :
    List Premise :=
  [.judg (eqJ (pv 0) (walkDomP nL ΔC (projBase nL nP nI + 2) (nP + i))
      (walkDomP nL ΔC (projBase nL nP nI + 2) (nP + i))
      (sortP (pv (projFieldLvl (projBase nL nP nI) (nP + i))))),
   if guarded then .judg (levelZeroJ (pv (projFieldLvl (projBase nL nP nI) (nP + i))))
   else .judg (neverPropJ (patL 1 nL lT))]

/-- The premise about a type former whose declared type `T` is not written as a telescope over a
sort: at the levels, `T` is equal to the telescope `D` for which it stands, in the sort whose level
is the formal `k`. -/
def projUnfoldPrems (nL k : ℕ) : Option (Expr × Expr) → List Premise
  | none => []
  | some (T, D) => [.judg (eqJ (pv 0) (patX 1 nL T) (patX 1 nL D) (sortP (pv k)))]

/-- **The projection of field `i`** (`projDF`) of the structure `tn` with `nL` universe
parameters, `nP` parameters, `nI` indices, the sort `lT` of its type former and the constructor's
declared telescope `ΔC`, `BC`; `guarded` selects the guard (`projHeadPrems`, `projWalkPrems`,
`projGuardPrems`, `projFinalPrems`), and `unfolding` gives the former's declared type and the
telescope for which it stands, if they differ (`projUnfoldPrems`): the conclusion is
`(lean.eq g (lean:proj tn i s) (lean:proj tn i s') F)`, where `F` is the last product's domain. -/
def projRule (tn : Name) (nL nP nI : ℕ) (lT : VLevel) (ΔC : List Expr) (BC : Expr) (i : ℕ)
    (guarded : Bool) (unfolding : Option (Expr × Expr) := none) : Rule :=
  ⟨projFieldLvl (projBase nL nP nI) (nP + i) + 1 + unfolding.toList.length,
    projHeadPrems tn nL nP nI lT ++ projWalkPrems tn nL nP nI ΔC BC i ++
      projGuardPrems nL nP nI ΔC BC i guarded ++ projFinalPrems nL nP nI lT ΔC i guarded ++
      projUnfoldPrems nL (projFieldLvl (projBase nL nP nI) (nP + i) + 1) unfolding,
    eqJ (pv 0) (projP (nameP tn) i (pv (projBase nL nP nI)))
      (projP (nameP tn) i (pv (projBase nL nP nI + 1)))
      (walkDomP nL ΔC (projBase nL nP nI + 2) (nP + i))⟩

/-! ### Projection reduction and structure eta -/

/-- The constructor application `C.{l} a₀ … a_{n-1}` of the levels `1 … nL` and the arguments
from `1 + nL`. -/
def ctorAppP (ctorNm : Name) (nL n : ℕ) : Pat :=
  appsP (constP (nameP ctorNm) (formalsP 1 nL)) (formalsP (1 + nL) n)

/-- The projection `(lean:proj tn i (C.{l} a₀ … a_{n-1}))`. -/
def projAppP (tn ctorNm : Name) (nL n i : ℕ) : Pat :=
  projP (nameP tn) i (ctorAppP ctorNm nL n)

/-- **Projection reduction** (`projBeta`) of field `i` of the structure `tn` with the constructor
`ctorNm` of `nL` universe parameters, `nP` parameters, `nF` fields and the declared telescope
`ΔC`, `BC`. With `n = nP + nF`, the formals are the context `0`, the levels `1 … nL`, the
arguments `a₀ … a_{n-1}` from `1 + nL`, the field's type `F = 1 + nL + n` and the walk's from
`2 + nL + n`. The projection `P` of the constructor application, typed at `F`, binds the levels
and the arguments the walk reads; the walk over the first `n - 1` arguments makes the type before
each argument a product; each argument is typed at its domain; the field `a_{nP+i}` is typed at
`F`. The conclusion is `(lean.eq g P a_{nP+i} F)`. -/
def projBetaRule (tn ctorNm : Name) (nL nP nF : ℕ) (ΔC : List Expr) (BC : Expr) (i : ℕ) :
    Rule :=
  ⟨2 + nL + (nP + nF) + 2 * (nP + nF - 1),
    [.judg (eqJ (pv 0) (projAppP tn ctorNm nL (nP + nF) i) (projAppP tn ctorNm nL (nP + nF) i)
        (pv (1 + nL + (nP + nF))))] ++
      (List.range (nP + nF - 1)).map
        (walkPrem nL ΔC BC (2 + nL + (nP + nF)) (fun t => pv (1 + nL + t))) ++
      (List.range (nP + nF)).map (fun t => .judg (eqJ (pv 0) (pv (1 + nL + t))
        (pv (1 + nL + t)) (walkDomP nL ΔC (2 + nL + (nP + nF)) t))) ++
      [.judg (eqJ (pv 0) (pv (1 + nL + (nP + i))) (pv (1 + nL + (nP + i)))
        (pv (1 + nL + (nP + nF))))],
    eqJ (pv 0) (projAppP tn ctorNm nL (nP + nF) i) (pv (1 + nL + (nP + i)))
      (pv (1 + nL + (nP + nF)))⟩

/-- The structure's type `T.{l} p₀ … p_{nP-1}` of the levels from `2` and the parameters from
`2 + nL`. -/
def etaTyP (tn : Name) (nL nP : ℕ) : Pat :=
  appsP (constP (nameP tn) (formalsP 2 nL)) (formalsP (2 + nL) nP)

/-- The constructor applied to the parameters and to the projections of `e` (`1`). -/
def etaCtorP (tn ctorNm : Name) (nL nP nF : ℕ) : Pat :=
  appsP (constP (nameP ctorNm) (formalsP 2 nL))
    (formalsP (2 + nL) nP ++ (List.range nF).map (fun j => projP (nameP tn) j (pv 1)))

/-- **Structure eta** (`structEta`) of the structure `tn` with `nL` universe parameters and the
constructor `ctorNm` of `nP` parameters and `nF` fields: `(lean.eq g e e T) (lean.eq g K K T)
⊢ (lean.eq g e K T)`, where `T` is `T.{l} params` and `K` is
`C.{l} params (lean:proj tn 0 e) … (lean:proj tn (nF-1) e)`. -/
def structEtaRule (tn ctorNm : Name) (nL nP nF : ℕ) : Rule :=
  ⟨2 + nL + nP,
    [.judg (eqJ (pv 0) (pv 1) (pv 1) (etaTyP tn nL nP)),
     .judg (eqJ (pv 0) (etaCtorP tn ctorNm nL nP nF) (etaCtorP tn ctorNm nL nP nF)
       (etaTyP tn nL nP))],
    eqJ (pv 0) (pv 1) (etaCtorP tn ctorNm nL nP nF) (etaTyP tn nL nP)⟩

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

/-- The declarations of a structure: of its type former, with one constructor and the declared
type `T`, whatever it is, and of the constructor, whose declared type is the telescope `∀ ΔC, BC`
over the parameters and the fields. -/
structure StructDecls where
  T : Expr
  indU : ℕ
  nP : ℕ
  nI : ℕ
  isRec : Bool
  ctorNm : Name
  ctorU : ℕ
  nF : ℕ
  ΔC : List Expr
  BC : Expr

/-- The constructor's declared type. -/
abbrev StructDecls.ctorTy (r : StructDecls) : Expr := Expr.forallTel r.ΔC r.BC

/-- The declarations of the structure `tn` in `E`: an inductive type with one constructor, whose
declared type is written as a telescope over its parameters and fields. -/
def structDecls? (E : Spec.Env) (tn : Name) : Option StructDecls :=
  match E.lookup tn with
  | some (.inductInfo tn' indU T nP nI _ _ [ctorNm] isRec _ _) =>
      match E.lookup ctorNm with
      | some (.ctorInfo ctorNm' ctorU ctorTy tn'' cidx nP' nF _) =>
          if nameEqB tn' tn ∧ nameEqB ctorNm' ctorNm ∧ nameEqB tn'' tn ∧ cidx = 0 ∧ nP' = nP then
            (ctorTy.peelForall (nP + nF)).map fun p =>
              ⟨T, indU, nP, nI, isRec, ctorNm, ctorU, nF, p.1, p.2⟩
          else none
      | _ => none
  | _ => none

/-- What is read is declared. -/
theorem structDecls?_sound {E : Spec.Env} {tn : Name} {r : StructDecls}
    (h : structDecls? E tn = some r) :
    ∃ nN allNms isRefl uInd uCtor,
      E.lookup tn = some (.inductInfo tn r.indU r.T r.nP r.nI nN allNms [r.ctorNm] r.isRec isRefl
        uInd) ∧
      E.lookup r.ctorNm =
        some (.ctorInfo r.ctorNm r.ctorU (Expr.forallTel r.ΔC r.BC) tn 0 r.nP r.nF uCtor) ∧
      r.ΔC.length = r.nP + r.nF := by
  unfold structDecls? at h
  split at h
  · next tn' indU T nP nI nN allNms ctorNm isRec isRefl uInd hl =>
    split at h
    · next ctorNm' ctorU ctorTy tn'' cidx nP' nF uCtor hc =>
      split at h
      · next hcond =>
        obtain ⟨⟨ΔC, BC⟩, hC, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨h1, h2, h3, rfl, rfl⟩ := hcond
        obtain rfl := nameEqB_iff.mp h1
        obtain rfl := nameEqB_iff.mp h2
        obtain rfl := nameEqB_iff.mp h3
        obtain ⟨hΔ, rfl⟩ := Check.peelForall_eq_forallTel hC
        exact ⟨nN, allNms, isRefl, uInd, uCtor, hl, hc, hΔ⟩
      · cases h
    · cases h
  · cases h

/-- What is declared is read. -/
theorem structDecls?_eq {E : Spec.Env} {tn : Name} {T : Expr} {indU nP nI nN : ℕ}
    {allNms : List Name} {ctorNm : Name} {isRec isRefl uInd : Bool} {ctorU nF : ℕ} {uCtor : Bool}
    {ΔC : List Expr} {BC : Expr}
    (htn : E.lookup tn =
      some (.inductInfo tn indU T nP nI nN allNms [ctorNm] isRec isRefl uInd))
    (hctor : E.lookup ctorNm =
      some (.ctorInfo ctorNm ctorU (Expr.forallTel ΔC BC) tn 0 nP nF uCtor))
    (hΔ : ΔC.length = nP + nF) :
    structDecls? E tn = some ⟨T, indU, nP, nI, isRec, ctorNm, ctorU, nF, ΔC, BC⟩ := by
  unfold structDecls?
  simp only [htn, hctor, nameEqB_iff, and_self, ↓reduceIte, ← hΔ, Expr.peelForall_forallTel,
    Option.map_some]

/-- The projection rule of field `i` of the structure `tn` (`structDecls?`), when the declared type
of its type former is written as a telescope over a sort, over the parameters and the indices, the
constructor has more than `i` fields and as many universe parameters as the type, and its type's
levels are in scope. -/
def projRuleOf (E : Spec.Env) (tn : Name) (i : ℕ) (guarded : Bool) : Option Rule :=
  match structDecls? E tn with
  | some r =>
      match r.T.arity? (r.nP + r.nI) with
      | some (_, lT) =>
          if i < r.nF ∧ r.indU = r.ctorU ∧ r.ctorTy.LevelWF r.ctorU then
            some (projRule tn r.indU r.nP r.nI lT r.ΔC r.BC i guarded)
          else none
      | none => none
  | none => none

/-- The projection rule of field `i` of the structure `tn`, when the declared type of its type
former is not written as a telescope over a sort, for a telescope `∀ Δ, Sort l` for which it may
stand: closed, with one binder for each parameter and index and with its levels in scope. That the
two are equal is a premise of the rule. -/
def projAtRuleOf (E : Spec.Env) (tn : Name) (i : ℕ) (guarded : Bool) (Δ : List Expr)
    (l : VLevel) : Option Rule :=
  match structDecls? E tn with
  | some r =>
      if (r.T.arity? (r.nP + r.nI)).isNone = true ∧ Δ.length = r.nP + r.nI ∧
          (Expr.forallTel Δ (.sort l)).ClosedN 0 ∧ (Expr.forallTel Δ (.sort l)).LevelWF r.indU ∧
          i < r.nF ∧ r.indU = r.ctorU ∧ r.ctorTy.LevelWF r.ctorU then
        some (projRule tn r.indU r.nP r.nI l r.ΔC r.BC i guarded
          (some (r.T, Expr.forallTel Δ (.sort l))))
      else none
  | none => none

/-- The projection reduction of field `i` of `tn`, read off the same declarations. The declared type
of the type former plays no part. -/
def projBetaRuleOf (E : Spec.Env) (tn : Name) (i : ℕ) : Option Rule :=
  match structDecls? E tn with
  | some r =>
      if i < r.nF then some (projBetaRule tn r.ctorNm r.ctorU r.nP r.nF r.ΔC r.BC i) else none
  | none => none

/-- Structure eta of `tn`, read off the same declarations, for a type with no indices and no
recursive occurrence. The declared type of the type former plays no part. -/
def structEtaRuleOf (E : Spec.Env) (tn : Name) : Option Rule :=
  match structDecls? E tn with
  | some r =>
      if r.nI = 0 ∧ r.isRec = false then some (structEtaRule tn r.ctorNm r.indU r.nP r.nF)
      else none
  | none => none

/-! ## The rule table -/

/-- Rule names: a fixed rule, a constant, an unfolding, an equation, a literal, a projection (with
its guard, and with the telescope for which a definition stands at which the type former is
declared), a projection reduction, structure eta, a level axiom. -/
inductive RuleNameX where
  | core (name : String)
  | const (c : Name)
  | delta (c : Name)
  | extra (df : Equation)
  | natLit (n : ℕ)
  | strLit (s : String)
  | proj (tn : Name) (i : ℕ) (guarded : Bool)
  | projAt (tn : Name) (i : ℕ) (guarded : Bool) (Δ : List Expr) (l : VLevel)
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
  | .projAt tn i guarded Δ l => if ext = true then projAtRuleOf E tn i guarded Δ l else none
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

/-- **A walk binds its formals in order**: with two steps over `Prop → Prop → Prop → Prop`, the
rule that takes the steps in order is determined; the rule that takes the second step first, which
opens a body before the first step binds it, is not. -/
theorem walk_order :
    (⟨7, [.judg (eqJ (pv 0) (pv 1) (pv 2) (sortP zeroP)),
        walkPrem 0 [.sort .zero, .sort .zero, .sort .zero] (.sort .zero) 3 (fun _ => pv 1) 0,
        walkPrem 0 [.sort .zero, .sort .zero, .sort .zero] (.sort .zero) 3 (fun _ => pv 1) 1],
      eqJ (pv 0) (pv 1) (pv 2) (pv 5)⟩ : Rule).determinedB = true ∧
    (⟨7, [.judg (eqJ (pv 0) (pv 1) (pv 2) (sortP zeroP)),
        walkPrem 0 [.sort .zero, .sort .zero, .sort .zero] (.sort .zero) 3 (fun _ => pv 1) 1,
        walkPrem 0 [.sort .zero, .sort .zero, .sort .zero] (.sort .zero) 3 (fun _ => pv 1) 0],
      eqJ (pv 0) (pv 1) (pv 2) (pv 5)⟩ : Rule).determinedB = false := by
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
