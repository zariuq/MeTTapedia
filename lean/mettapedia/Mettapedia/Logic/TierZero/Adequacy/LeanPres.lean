module

public import Mettapedia.Logic.TierZero.LogicalFramework.Spaces
public import Lean4Lean.Theory.Typing.Basic
public import Lean4Lean.Theory.LevelDecide

/-!
# Lean's logic as a tier-0 presentation

`leanRules` is the core of Lean's logic, lean4lean's declarative judgment `VEnv.IsDefEq`, as rules
of the logical framework: the typed definitional equality `Γ ⊢ e ≡ e' : A`, whose diagonal is the
typing judgment `Γ ⊢ e : A`. Each of lean4lean's thirteen rules is a rule here, with the context
lookup it reads (`Lookup`) as two rules; the environment's constants and equations are rule
generators the owner admits (`constRule`, `extraRule`), as HOL Light's signature operations are in
`HOLPres`; universe levels are the judgment `(lean.level L L')`, whose instances the rule table
answers by lean4lean's verified decision of level equivalence (`levelRule`, `leanTable`).

## Encoding

* levels: `(lean:zero)`, `(lean:succ L)`, `(lean:max L L')`, `(lean:imax L L')`, `(lean:param i)`;
* names: `(lean:anonymous)`, `(lean:str P "s")`, `(lean:num P k)`;
* terms: `(lean:sort L)`, `(lean:const C (L₁ … Lₖ))`, `(lean:app F A)`, and the two binders
  `(lean:lam (bind A B))` and `(lean:pi (bind A B))`: the body `B` of the framework's binder calls
  the bound variable `(bv 0)`, as lean4lean's de Bruijn index `0` does;
* free variables are the framework's names: the variable a context declares is a name `x`, and the
  context is `(lean:nil)` or `(lean:snoc G x A)`, which declares `x : A` after `G`; a variable that
  no entry of the context declares (lean4lean's judgment does not ask contexts to be well scoped) is
  `(lean:outer m)`, the `m`-th variable past the context.

Judgments: `(lean.eq G E E' T)` is `G ⊢ E ≡ E' : T`, and typing is its diagonal
`(lean.eq G E E T)`; `(lean.lookup G x T)`: `G` declares `x : T`; `(lean.level L L')`: `L` and `L'`
are levels of the fixed universe count, and equal as levels.

## The rules, from lean4lean's

* `bvar` (`Lookup Γ i A → Γ ⊢ bvar i : A`): `lean:var`, from `(lean.lookup G x T)`; `Lookup`'s two
  constructors are `lean:lookup.here` and `lean:lookup.there`. Names need no lifting: the type an
  entry stores is the type of its variable in every extension of the context.
* `symm`, `trans`, `defeqDF` (the conversion rule): `lean:symm`, `lean:trans`, `lean:conv`.
* `sortDF`: `lean:sort`, whose level premise is `(lean.level L L')`.
* `appDF`, `lamDF`, `forallEDF`: `lean:app`, `lean:lam`, `lean:pi`. Every premise of a congruence is
  a typed judgment, so congruence holds only where the context is formed: there is no untyped
  conversion relation, and `Mettapedia.Languages.Lean.TypedConversion` shows that a formation-blind
  one containing beta and Lean's typed equalities identifies `Prop` and `Type`. A binder rule's
  premise extends the context by a name `x` (`(atom-kind x name)`) that the context does not
  mention (`(absent-from x G)`), and abstracts it (`is … (abstract x …)`).
* `beta`: `lean:beta`, abstracting the body's variable and opening the body at the argument
  (`is … (open …)`); `eta`: `lean:eta`, whose conclusion puts the function under the binder as it is
  (a name-closed term needs no lifting); `proofIrrel`: `lean:proof-irrel`.
* `constDF`, `extra`: one rule per constant (`constRule`) and per equation (`extraRule`) of the
  environment, whose level parameters are formals.

## Side conditions

The binder rules use the framework's own `atom-kind`, `absent-from`, `is (abstract …)` and
`is (open …)`. Lean needs one side condition the framework lacks: universe-level equivalence (with
well-formedness at the universe count). Here it is decided the way `ScopedLeanEquality` decides it:
the rule table answers the axiom `(lean.level L L')` exactly when lean4lean's verified decision
(`Lean4Lean.Theory.LevelDecide`) accepts the two levels. As admissions sent to the MeTTa kernel this
family is infinite; there it is a candidate side condition `(level-eq L L')` of the framework.

Example (`LeanPresControls`): the polymorphic identity `fun (α : Sort u) (x : α) => x` has the type
`(α : Sort u) → α → α`. Negative example (`Controls.early_absent_refused`): a binder rule that asks
its name fresh before the premise that binds the name is not determined, so admission refuses it.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanCore

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings
open Mettapedia.Logic.TierZero.LogicalFramework
open Lean4Lean

/-! ## Terms -/

/-- `(lean:sort L)`. -/
def sortT (l : Tm) : Tm := ex [sym "lean:sort", l]
/-- `(lean:const C (L₁ … Lₖ))`. -/
def constT (c : Tm) (ls : List Tm) : Tm := ex [sym "lean:const", c, ex ls]
/-- `(lean:app F A)`. -/
def appT (f a : Tm) : Tm := ex [sym "lean:app", f, a]
/-- `(lean:lam (bind A B))`. -/
def lamT (a b : Tm) : Tm := ex [sym "lean:lam", bnd a b]
/-- `(lean:pi (bind A B))`. -/
def piT (a b : Tm) : Tm := ex [sym "lean:pi", bnd a b]
/-- `(lean:outer m)`: the `m`-th variable past the context. -/
def outerT (m : ℕ) : Tm := ex [sym "lean:outer", num m]
/-- `(lean:nil)`. -/
def nilT : Tm := ex [sym "lean:nil"]
/-- `(lean:snoc G x A)`. -/
def snocT (g x a : Tm) : Tm := ex [sym "lean:snoc", g, x, a]

/-- `(lean.eq G E E' T)`. -/
def eqT (g e e' t : Tm) : Tm := jd "lean.eq" [g, e, e', t]
/-- `(lean.lookup G x T)`. -/
def lookupT (g x t : Tm) : Tm := jd "lean.lookup" [g, x, t]
/-- `(lean.level L L')`. -/
def levelT (l l' : Tm) : Tm := jd "lean.level" [l, l']

/-- A universe level as a kernel term. -/
def encL : VLevel → Tm
  | .zero => ex [sym "lean:zero"]
  | .succ l => ex [sym "lean:succ", encL l]
  | .max l l' => ex [sym "lean:max", encL l, encL l']
  | .imax l l' => ex [sym "lean:imax", encL l, encL l']
  | .param i => ex [sym "lean:param", num i]

/-- A name as a kernel term. -/
def encName : Name → Tm
  | .anonymous => ex [sym "lean:anonymous"]
  | .str p s => ex [sym "lean:str", encName p, str s]
  | .num p k => ex [sym "lean:num", encName p, num k]

/-- The de Bruijn index `i` under `d` binders of the term, in a context whose variables have the
names `ns`, innermost first: bound, a name, or a variable past the context. -/
def encVar (ns : List ℕ) (d i : ℕ) : Tm :=
  if i < d then .idx i
  else match ns[i - d]? with
    | some n => fvar n
    | none => outerT (i - d - ns.length)

/-- **A lean4lean term as a kernel term**, under `d` binders, in a context whose variables have the
names `ns`, innermost first. -/
def encN (ns : List ℕ) : ℕ → VExpr → Tm
  | d, .bvar i => encVar ns d i
  | _, .sort l => sortT (encL l)
  | _, .const c ls => constT (encName c) (ls.map encL)
  | d, .app f a => appT (encN ns d f) (encN ns d a)
  | d, .lam a b => lamT (encN ns d a) (encN ns (d + 1) b)
  | d, .forallE a b => piT (encN ns d a) (encN ns (d + 1) b)

/-- **A lean4lean context as a kernel term**: the entry `A` declares the name `n`, and is read in the
context after it. -/
def encCtx : List ℕ → List VExpr → Tm
  | n :: ns, a :: Γ => snocT (encCtx ns Γ) (fvar n) (encN ns 0 a)
  | _, _ => nilT

/-- The canonical names of a context of length `n`: its de Bruijn levels, innermost first. -/
def levels (n : ℕ) : List ℕ := (List.range n).reverse

/-- **A lean4lean judgment `Γ ⊢ e ≡ e' : A` as a kernel judgment**, in the names `ns`. -/
def encEq (ns : List ℕ) (Γ : List VExpr) (e e' a : VExpr) : Tm :=
  eqT (encCtx ns Γ) (encN ns 0 e) (encN ns 0 e') (encN ns 0 a)

/-- The judgment in the canonical names. -/
def encJ (Γ : List VExpr) (e e' a : VExpr) : Tm := encEq (levels Γ.length) Γ e e' a

/-! ## Patterns -/

/-- `(lean:sort L)`. -/
def sortP (l : Pat) : Pat := pex [psym "lean:sort", l]
/-- `(lean:app F A)`. -/
def appP (f a : Pat) : Pat := pex [psym "lean:app", f, a]
/-- `(lean:lam (bind A B))`. -/
def lamP (a b : Pat) : Pat := pex [psym "lean:lam", pbnd a b]
/-- `(lean:pi (bind A B))`. -/
def piP (a b : Pat) : Pat := pex [psym "lean:pi", pbnd a b]
/-- `(lean:snoc G x A)`. -/
def snocP (g x a : Pat) : Pat := pex [psym "lean:snoc", g, x, a]
/-- `(lean:zero)`. -/
def zeroP : Pat := pex [psym "lean:zero"]
/-- `(lean:succ L)`. -/
def succP (l : Pat) : Pat := pex [psym "lean:succ", l]
/-- `(lean:imax L L')`. -/
def imaxP (l l' : Pat) : Pat := pex [psym "lean:imax", l, l']
/-- `(lean:const C (L₁ … Lₖ))`. -/
def constP (c : Pat) (ls : List Pat) : Pat := pex [psym "lean:const", c, pex ls]

/-- `(lean.eq G E E' T)`. -/
def eqJ (g e e' t : Pat) : Pat := pjd "lean.eq" [g, e, e', t]
/-- `(lean.lookup G x T)`. -/
def lookupJ (g x t : Pat) : Pat := pjd "lean.lookup" [g, x, t]
/-- `(lean.level L L')`. -/
def levelJ (l l' : Pat) : Pat := pjd "lean.level" [l, l']

/-- A level as a closed pattern. -/
def levelPat : VLevel → Pat
  | .zero => zeroP
  | .succ l => succP (levelPat l)
  | .max l l' => pex [psym "lean:max", levelPat l, levelPat l']
  | .imax l l' => imaxP (levelPat l) (levelPat l')
  | .param i => pex [psym "lean:param", pnum i]

/-- A name as a closed pattern. -/
def nameP : Name → Pat
  | .anonymous => pex [psym "lean:anonymous"]
  | .str p s => pex [psym "lean:str", nameP p, pstr s]
  | .num p k => pex [psym "lean:num", nameP p, pnum k]

/-- A level of a declaration with `k` universe parameters as a pattern: the parameter `i < k` is
the formal `off + i`; a parameter past `k` is `zero`, as lean4lean's instantiation (`VLevel.inst`)
reads it. -/
def patL (off k : ℕ) : VLevel → Pat
  | .zero => zeroP
  | .succ l => succP (patL off k l)
  | .max l l' => pex [psym "lean:max", patL off k l, patL off k l']
  | .imax l l' => imaxP (patL off k l) (patL off k l')
  | .param i => if i < k then pv (off + i) else zeroP

/-- A term of a declaration with `k` universe parameters as a pattern, its parameters the formals
`off, …, off + k - 1`. Every index of a closed term is bound in it. -/
def patE (off k : ℕ) : VExpr → Pat
  | .bvar i => .idx i
  | .sort l => sortP (patL off k l)
  | .const c ls => constP (nameP c) (ls.map (patL off k))
  | .app f a => appP (patE off k f) (patE off k a)
  | .lam a b => lamP (patE off k a) (patE off k b)
  | .forallE a b => piP (patE off k a) (patE off k b)

/-! ## The rules -/

/-- `lean:var` (g x t): `(lean.lookup g x t) ⊢ (lean.eq g x x t)`. -/
def varRule : Rule := ⟨3, [.judg (lookupJ (pv 0) (pv 1) (pv 2))], eqJ (pv 0) (pv 1) (pv 1) (pv 2)⟩

/-- `lean:lookup.here` (g x a): `(given (lean:snoc g x a)) ⊢ (lean.lookup (lean:snoc g x a) x a)`. -/
def lookupHereRule : Rule :=
  ⟨3, [.given (snocP (pv 0) (pv 1) (pv 2))], lookupJ (snocP (pv 0) (pv 1) (pv 2)) (pv 1) (pv 2)⟩

/-- `lean:lookup.there` (g x a y b): `(lean.lookup g x a) (given (lean:snoc g y b))
⊢ (lean.lookup (lean:snoc g y b) x a)`. -/
def lookupThereRule : Rule :=
  ⟨5, [.judg (lookupJ (pv 0) (pv 1) (pv 2)), .given (snocP (pv 0) (pv 3) (pv 4))],
    lookupJ (snocP (pv 0) (pv 3) (pv 4)) (pv 1) (pv 2)⟩

/-- `lean:symm` (g a b t): `(lean.eq g a b t) ⊢ (lean.eq g b a t)`. -/
def symmRule : Rule := ⟨4, [.judg (eqJ (pv 0) (pv 1) (pv 2) (pv 3))], eqJ (pv 0) (pv 2) (pv 1) (pv 3)⟩

/-- `lean:trans` (g a b c t): `(lean.eq g a b t) (lean.eq g b c t) ⊢ (lean.eq g a c t)`. -/
def transRule : Rule :=
  ⟨5, [.judg (eqJ (pv 0) (pv 1) (pv 2) (pv 4)), .judg (eqJ (pv 0) (pv 2) (pv 3) (pv 4))],
    eqJ (pv 0) (pv 1) (pv 3) (pv 4)⟩

/-- `lean:sort` (g l l'): `(given g) (lean.level l l')
⊢ (lean.eq g (lean:sort l) (lean:sort l') (lean:sort (lean:succ l)))`. -/
def sortRule : Rule :=
  ⟨3, [.given (pv 0), .judg (levelJ (pv 1) (pv 2))],
    eqJ (pv 0) (sortP (pv 1)) (sortP (pv 2)) (sortP (succP (pv 1)))⟩

/-- `lean:app` (g f f' a a' A B r): `(lean.eq g f f' (lean:pi (bind A B))) (lean.eq g a a' A)
(is r (open B a)) ⊢ (lean.eq g (lean:app f a) (lean:app f' a') r)`. -/
def appRule : Rule :=
  ⟨8, [.judg (eqJ (pv 0) (pv 1) (pv 2) (piP (pv 5) (pv 6))), .judg (eqJ (pv 0) (pv 3) (pv 4) (pv 5)),
      .isOpen (pv 7) (pv 6) (pv 3)],
    eqJ (pv 0) (appP (pv 1) (pv 3)) (appP (pv 2) (pv 4)) (pv 7)⟩

/-- `lean:lam` (g A A' u x b b' B body body' Bb): `(lean.eq g A A' (lean:sort u))
(lean.eq (lean:snoc g x A) b b' B) (atom-kind x name) (absent-from x g) (is body (abstract x b))
(is body' (abstract x b')) (is Bb (abstract x B))
⊢ (lean.eq g (lean:lam (bind A body)) (lean:lam (bind A' body')) (lean:pi (bind A Bb)))`. -/
def lamRule : Rule :=
  ⟨11, [.judg (eqJ (pv 0) (pv 1) (pv 2) (sortP (pv 3))),
      .judg (eqJ (snocP (pv 0) (pv 4) (pv 1)) (pv 5) (pv 6) (pv 7)),
      .atomKind (pv 4) (psym "name"), .absent (pv 4) (pv 0),
      .isAbstract (pv 8) (pv 4) (pv 5), .isAbstract (pv 9) (pv 4) (pv 6),
      .isAbstract (pv 10) (pv 4) (pv 7)],
    eqJ (pv 0) (lamP (pv 1) (pv 8)) (lamP (pv 2) (pv 9)) (piP (pv 1) (pv 10))⟩

/-- `lean:pi` (g A A' u v x b b' body body'): `(lean.eq g A A' (lean:sort u))
(lean.eq (lean:snoc g x A) b b' (lean:sort v)) (atom-kind x name) (absent-from x g)
(is body (abstract x b)) (is body' (abstract x b'))
⊢ (lean.eq g (lean:pi (bind A body)) (lean:pi (bind A' body')) (lean:sort (lean:imax u v)))`. -/
def piRule : Rule :=
  ⟨10, [.judg (eqJ (pv 0) (pv 1) (pv 2) (sortP (pv 3))),
      .judg (eqJ (snocP (pv 0) (pv 5) (pv 1)) (pv 6) (pv 7) (sortP (pv 4))),
      .atomKind (pv 5) (psym "name"), .absent (pv 5) (pv 0),
      .isAbstract (pv 8) (pv 5) (pv 6), .isAbstract (pv 9) (pv 5) (pv 7)],
    eqJ (pv 0) (piP (pv 1) (pv 8)) (piP (pv 2) (pv 9)) (sortP (imaxP (pv 3) (pv 4)))⟩

/-- `lean:conv` (g A B u e e'): `(lean.eq g A B (lean:sort u)) (lean.eq g e e' A)
⊢ (lean.eq g e e' B)`. -/
def convRule : Rule :=
  ⟨6, [.judg (eqJ (pv 0) (pv 1) (pv 2) (sortP (pv 3))), .judg (eqJ (pv 0) (pv 4) (pv 5) (pv 1))],
    eqJ (pv 0) (pv 4) (pv 5) (pv 2)⟩

/-- `lean:beta` (g A x e B a body Bb r rt): `(lean.eq (lean:snoc g x A) e e B) (lean.eq g a a A)
(atom-kind x name) (absent-from x g) (is body (abstract x e)) (is Bb (abstract x B))
(is r (open body a)) (is rt (open Bb a))
⊢ (lean.eq g (lean:app (lean:lam (bind A body)) a) r rt)`. -/
def betaRule : Rule :=
  ⟨10, [.judg (eqJ (snocP (pv 0) (pv 2) (pv 1)) (pv 3) (pv 3) (pv 4)),
      .judg (eqJ (pv 0) (pv 5) (pv 5) (pv 1)),
      .atomKind (pv 2) (psym "name"), .absent (pv 2) (pv 0),
      .isAbstract (pv 6) (pv 2) (pv 3), .isAbstract (pv 7) (pv 2) (pv 4),
      .isOpen (pv 8) (pv 6) (pv 5), .isOpen (pv 9) (pv 7) (pv 5)],
    eqJ (pv 0) (appP (lamP (pv 1) (pv 6)) (pv 5)) (pv 8) (pv 9)⟩

/-- `lean:eta` (g e A B): `(lean.eq g e e (lean:pi (bind A B)))
⊢ (lean.eq g (lean:lam (bind A (lean:app e (bv 0)))) e (lean:pi (bind A B)))`. -/
def etaRule : Rule :=
  ⟨4, [.judg (eqJ (pv 0) (pv 1) (pv 1) (piP (pv 2) (pv 3)))],
    eqJ (pv 0) (lamP (pv 2) (appP (pv 1) (.idx 0))) (pv 1) (piP (pv 2) (pv 3))⟩

/-- `lean:proof-irrel` (g p h h'): `(lean.eq g p p (lean:sort (lean:zero))) (lean.eq g h h p)
(lean.eq g h' h' p) ⊢ (lean.eq g h h' p)`. -/
def proofIrrelRule : Rule :=
  ⟨4, [.judg (eqJ (pv 0) (pv 1) (pv 1) (sortP zeroP)), .judg (eqJ (pv 0) (pv 2) (pv 2) (pv 1)),
      .judg (eqJ (pv 0) (pv 3) (pv 3) (pv 1))],
    eqJ (pv 0) (pv 2) (pv 3) (pv 1)⟩

/-- **Lean's core logic as rules**: lean4lean's rules other than the environment's, with the
context lookup. -/
def leanRules : List (String × Rule) :=
  [("lean:var", varRule), ("lean:lookup.here", lookupHereRule),
   ("lean:lookup.there", lookupThereRule), ("lean:symm", symmRule), ("lean:trans", transRule),
   ("lean:sort", sortRule), ("lean:app", appRule), ("lean:lam", lamRule), ("lean:pi", piRule),
   ("lean:conv", convRule), ("lean:beta", betaRule), ("lean:eta", etaRule),
   ("lean:proof-irrel", proofIrrelRule)]

/-- The judgments of the presentation, with their arities. -/
def leanJudgments : List (String × ℕ) := [("lean.eq", 4), ("lean.lookup", 3), ("lean.level", 2)]

/-! ## The environment's rules, which the owner admits -/

/-- **A constant `c : ci.type` of `k = ci.uvars` universe parameters** (lean4lean's `constDF`):
`lean:const.c` over the context `g` and two lists of `k` levels:
`(given g) (lean.level l₁ l₁') … (lean.level lₖ lₖ')
⊢ (lean.eq g (lean:const c (l₁ … lₖ)) (lean:const c (l₁' … lₖ')) ci.type[l₁ … lₖ])`. -/
def constRule (c : Name) (ci : VConstant) : Rule :=
  ⟨2 * ci.uvars + 1,
    .given (pv 0) ::
      (List.range ci.uvars).map (fun i => .judg (levelJ (pv (1 + i)) (pv (1 + ci.uvars + i)))),
    eqJ (pv 0) (constP (nameP c) ((List.range ci.uvars).map (fun i => pv (1 + i))))
      (constP (nameP c) ((List.range ci.uvars).map (fun i => pv (1 + ci.uvars + i))))
      (patE 1 ci.uvars ci.type)⟩

/-- **An equation `lhs ≡ rhs : type` of `k = df.uvars` universe parameters** (lean4lean's `extra`,
delta and the other equations of the environment): `(given g) (lean.level l₁ l₁) … (lean.level lₖ lₖ)
⊢ (lean.eq g lhs[l] rhs[l] type[l])`. -/
def extraRule (df : VDefEq) : Rule :=
  ⟨df.uvars + 1,
    .given (pv 0) :: (List.range df.uvars).map (fun i => .judg (levelJ (pv (1 + i)) (pv (1 + i)))),
    eqJ (pv 0) (patE 1 df.uvars df.lhs) (patE 1 df.uvars df.rhs) (patE 1 df.uvars df.type)⟩

/-- The axiom `(lean.level l l')`. -/
def levelRule (l l' : VLevel) : Rule := ⟨0, [], levelJ (levelPat l) (levelPat l')⟩

/-- Rule names: a core rule, a constant, an equation, or a level axiom. -/
inductive RuleName where
  | core (name : String)
  | const (c : Name)
  | extra (df : VDefEq)
  | level (l l' : VLevel)

/-- **The rule table of an environment at a universe count**: the core rules, a rule per constant
and per equation, and the level axioms that lean4lean's verified decision accepts. -/
def leanTable (env : VEnv) [DecidablePred env.defeqs] (U : ℕ) : Env RuleName
  | .core s => leanRules.lookup s
  | .const c => (env.constants c).map (constRule c)
  | .extra df => if env.defeqs df then some (extraRule df) else none
  | .level l l' => if l.WF U ∧ l'.WF U ∧ l ≈ l' then some (levelRule l l') else none

/-- The presentation of an environment at a universe count, in a claim's frame. -/
abbrev leanPres (env : VEnv) [DecidablePred env.defeqs] (U : ℕ) (fr : Frame) : Presentation.{0} :=
  presOf (leanTable env U) fr

/-- The core rules as admissions: the judgments, then the rules. -/
def admissions : List (Admission String) :=
  leanJudgments.map (fun x => .judgment x.1 x.2) ++ leanRules.map fun x => .rule x.1 x.2

/-- The environment's terms are closed: lean4lean reads a constant's type and an equation's sides
in every context without lifting them. -/
structure EnvClosed (env : VEnv) : Prop where
  constants : ∀ c ci, env.constants c = some ci → ci.type.ClosedN
  defeqs : ∀ df, env.defeqs df → df.lhs.ClosedN ∧ df.rhs.ClosedN ∧ df.type.ClosedN

/-! ## Controls -/

namespace Controls

/-- Every core rule is determined: the kernel's matching finds its formals. -/
theorem leanRules_determined : leanRules.all (fun x => x.2.determinedB) = true := by decide

/-- A binder rule whose freshness check came before the premise binding the name is not determined. -/
theorem early_absent_refused :
    (⟨11, [.judg (eqJ (pv 0) (pv 1) (pv 2) (sortP (pv 3))), .absent (pv 4) (pv 0),
      .judg (eqJ (snocP (pv 0) (pv 4) (pv 1)) (pv 5) (pv 6) (pv 7)),
      .atomKind (pv 4) (psym "name"),
      .isAbstract (pv 8) (pv 4) (pv 5), .isAbstract (pv 9) (pv 4) (pv 6),
      .isAbstract (pv 10) (pv 4) (pv 7)],
    eqJ (pv 0) (lamP (pv 1) (pv 8)) (lamP (pv 2) (pv 9)) (piP (pv 1) (pv 10))⟩ : Rule).determinedB =
      false := by
  decide

end Controls

end Mettapedia.Logic.TierZero.Adequacy.LeanCore
