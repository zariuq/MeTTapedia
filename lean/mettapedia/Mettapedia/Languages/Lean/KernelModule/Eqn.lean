module

public import Mettapedia.Languages.Lean.KernelModule.Tel

/-!
# Matching equations

Matching a pattern level against a level (`lmatch`) and pattern levels against levels
(`lsmatch`), a pattern against a term (`pmatch`), an equation's left side against a term
(`eqMatch`), whether a session admits an equation (`eqAllowed`), and the head constant of an
equation's left side (`headConst`). Each head computes the specification's function of the same
name from that point on.

The module dispatches on the former of a pattern in steps; those steps are named here
(`lmatchParam`, `lmatchK`, `pmatchVar`, `pmatchK`, `eqMatch2`, `headOf`), each by the cases of
the specification's, and a lemma says the specification's function is their composition
(`lmatch_param`, `pmatch_bvar`, `eqMatch_eq`, `headConst_eq`).
-/

@[expose] public section

set_option autoImplicit false

open Lean (Name)
open Lean4Lean (VLevel)

namespace Mettapedia.Languages.Lean.KernelModule

open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Check

namespace Eqn

/-- `lmatch` at a parameter, from the level the substitution has for it, if any (`lmatch`). -/
def lmatchParam (σ : List (Option VLevel)) (i : ℕ) (l : VLevel) :
    Option (Option VLevel) → Option (List (Option VLevel))
  | some none => some (σ.set i (some l))
  | some (some l') => if l' = l then some σ else none
  | none => none

/-- `lmatch` at a pattern that is not a parameter (`lmatch`). -/
def lmatchK (p l : VLevel) (σ : List (Option VLevel)) : Option (List (Option VLevel)) :=
  match p with
  | .param _ => none
  | _ => lmatch p l σ

/-- `pmatch` at a term variable of the pattern, from the term the substitution has for it, if
any (`pmatch`). -/
def pmatchVar (k j : ℕ) (t : Expr) (st : List (Option Expr) × List (Option VLevel)) :
    Option (Option Expr) → Option (List (Option Expr) × List (Option VLevel))
  | some none => some (st.1.set j (some (lowerBy k t)), st.2)
  | some (some _) => some st
  | none => none

/-- `pmatch` at a pattern that is not a bound variable (`pmatch`). -/
def pmatchK (k : ℕ) (p t : Expr) (st : List (Option Expr) × List (Option VLevel)) :
    Option (List (Option Expr) × List (Option VLevel)) :=
  match p with
  | .bvar _ => none
  | _ => pmatch k p t st

/-- `eqMatch` from the match of the body of the left side, if any (`eqMatch`). -/
def eqMatch2 (n u : ℕ) :
    Option (List (Option Expr) × List (Option VLevel)) → Option (List VLevel × List Expr)
  | some (σ, σl) =>
    some ((List.range u).map fun i => (σl.getD i none).getD .zero,
      (List.range n).map fun i => (σ.getD (n - 1 - i) none).getD (.sort .zero))
  | none => none

/-- The name of a constant (`headConst`). -/
def headOf : Expr → Option Name
  | .const c _ => some c
  | _ => none

def eqnLmatch : HeadSpec
  | [p, l, st], w =>
    ∀ P L St, Read.level p = some P → Read.level l = some L → Read.opts Read.level st = some St →
      Read.opt (Read.opts Read.level) w = some (lmatch P L St)
  | _, _ => False

def eqnLmatchParam : HeadSpec
  | [o, st, i, l], w =>
    ∀ O St I L, Read.opt (Read.opt Read.level) o = some O → Read.opts Read.level st = some St →
      Read.nat i = some I → Read.level l = some L →
      Read.opt (Read.opts Read.level) w = some (lmatchParam St I L O)
  | _, _ => False

def eqnLmatchParamK : HeadSpec
  | [b, st], w =>
    ∀ B St, Read.bool b = some B → Read.opts Read.level st = some St →
      Read.opt (Read.opts Read.level) w = some (if B then some St else none)
  | _, _ => False

/-- A pattern level that is not a parameter against a level, given whether their formers agree. -/
def eqnLmatchK : HeadSpec
  | [b, p, l, st], w =>
    ∀ B P L St, Read.bool b = some B → Read.level p = some P → Read.level l = some L →
      Read.opts Read.level st = some St → B = decide (Level.tag L = Level.tag P) →
      Read.opt (Read.opts Read.level) w = some (lmatchK P L St)
  | _, _ => False

def eqnLmatchBind : HeadSpec
  | [o, q, m], w =>
    ∀ O Q M, Read.opt (Read.opts Read.level) o = some O → Read.level q = some Q →
      Read.level m = some M → Read.opt (Read.opts Read.level) w = some (O.bind (lmatch Q M))
  | _, _ => False

def eqnLsmatch : HeadSpec
  | [ps, ls, st], w =>
    ∀ Ps Ls St, Read.levels ps = some Ps → Read.levels ls = some Ls →
      Read.opts Read.level st = some St →
      Read.opt (Read.opts Read.level) w = some (lsmatch Ps Ls St)
  | _, _ => False

def eqnLsmatchBind : HeadSpec
  | [o, ps, ls], w =>
    ∀ O Ps Ls, Read.opt (Read.opts Read.level) o = some O → Read.levels ps = some Ps →
      Read.levels ls = some Ls → Read.opt (Read.opts Read.level) w = some (O.bind (lsmatch Ps Ls))
  | _, _ => False

def eqnPmatch (h : Host) : HeadSpec
  | [k, p, t, st], w =>
    ∀ K P T St, Read.nat k = some K → Read.expr h p = some P → Read.expr h t = some T →
      Read.pair (Read.opts (Read.expr h)) (Read.opts Read.level) st = some St →
      Read.opt (Read.pair (Read.opts (Read.expr h)) (Read.opts Read.level)) w =
        some (pmatch K P T St)
  | _, _ => False

/-- A pattern against a term, given whether the pattern is a bound variable. -/
def eqnPmatch1 (h : Host) : HeadSpec
  | [b, k, p, t, st], w =>
    ∀ B K P T St, Read.bool b = some B → Read.nat k = some K → Read.expr h p = some P →
      Read.expr h t = some T →
      Read.pair (Read.opts (Read.expr h)) (Read.opts Read.level) st = some St →
      B = decide (Term.tag P = 0) →
      Read.opt (Read.pair (Read.opts (Read.expr h)) (Read.opts Read.level)) w =
        some (pmatch K P T St)
  | _, _ => False

def eqnPmatchBvar (h : Host) : HeadSpec
  | [b, k, i, t, st], w =>
    ∀ B K I T St, Read.bool b = some B → Read.nat k = some K → Read.nat i = some I →
      Read.expr h t = some T →
      Read.pair (Read.opts (Read.expr h)) (Read.opts Read.level) st = some St →
      Read.opt (Read.pair (Read.opts (Read.expr h)) (Read.opts Read.level)) w =
        some (if B then (if T.eqB (.bvar I) then some St else none) else pmatchVar K (I - K) T St
          St.1[I - K]?)
  | _, _ => False

def eqnPmatchVar (h : Host) : HeadSpec
  | [o, k, j, t, st], w =>
    ∀ O K J T St, Read.opt (Read.opt (Read.expr h)) o = some O → Read.nat k = some K →
      Read.nat j = some J → Read.expr h t = some T →
      Read.pair (Read.opts (Read.expr h)) (Read.opts Read.level) st = some St →
      Read.opt (Read.pair (Read.opts (Read.expr h)) (Read.opts Read.level)) w =
        some (pmatchVar K J T St O)
  | _, _ => False

/-- A pattern that is not a bound variable against a term, given whether their formers agree. -/
def eqnPmatchK (h : Host) : HeadSpec
  | [c, k, p, t, st], w =>
    ∀ C K P T St, Read.bool c = some C → Read.nat k = some K → Read.expr h p = some P →
      Read.expr h t = some T →
      Read.pair (Read.opts (Read.expr h)) (Read.opts Read.level) st = some St →
      C = decide (Term.tag P = Term.tag T) →
      Read.opt (Read.pair (Read.opts (Read.expr h)) (Read.opts Read.level)) w =
        some (pmatchK K P T St)
  | _, _ => False

def eqnPmatchLv (h : Host) : HeadSpec
  | [o, sg], w =>
    ∀ O Sg, Read.opt (Read.opts Read.level) o = some O → Read.opts (Read.expr h) sg = some Sg →
      Read.opt (Read.pair (Read.opts (Read.expr h)) (Read.opts Read.level)) w = some (O.map (Sg, ·))
  | _, _ => False

def eqnPmatchConst (h : Host) : HeadSpec
  | [b, ps, ls, st], w =>
    ∀ B Ps Ls St, Read.bool b = some B → Read.levels ps = some Ps → Read.levels ls = some Ls →
      Read.pair (Read.opts (Read.expr h)) (Read.opts Read.level) st = some St →
      Read.opt (Read.pair (Read.opts (Read.expr h)) (Read.opts Read.level)) w =
        some (if B then (lsmatch Ps Ls St.2).map (St.1, ·) else none)
  | _, _ => False

def eqnPmatchProj (h : Host) : HeadSpec
  | [c, k, p, t, st], w =>
    ∀ C K P T St, Read.bool c = some C → Read.nat k = some K → Read.expr h p = some P →
      Read.expr h t = some T →
      Read.pair (Read.opts (Read.expr h)) (Read.opts Read.level) st = some St →
      Read.opt (Read.pair (Read.opts (Read.expr h)) (Read.opts Read.level)) w =
        some (if C then pmatch K P T St else none)
  | _, _ => False

def eqnPmatchBind (h : Host) : HeadSpec
  | [o, k, p, t], w =>
    ∀ O K P T, Read.opt (Read.pair (Read.opts (Read.expr h)) (Read.opts Read.level)) o = some O →
      Read.nat k = some K → Read.expr h p = some P → Read.expr h t = some T →
      Read.opt (Read.pair (Read.opts (Read.expr h)) (Read.opts Read.level)) w =
        some (O.bind (pmatch K P T))
  | _, _ => False

def eqnPmatchIf (h : Host) : HeadSpec
  | [b, st], w =>
    ∀ B St, Read.bool b = some B →
      Read.pair (Read.opts (Read.expr h)) (Read.opts Read.level) st = some St →
      Read.opt (Read.pair (Read.opts (Read.expr h)) (Read.opts Read.level)) w =
        some (if B then some St else none)
  | _, _ => False

def eqnMatch (h : Host) : HeadSpec
  | [df, e], w =>
    ∀ Df E, Read.eqn h df = some Df → Read.expr h e = some E →
      Read.opt (Read.pair Read.levels (Read.exprs h)) w = some (eqMatch Df E)
  | _, _ => False

def eqnMatch1 (h : Host) : HeadSpec
  | [b, n, bd, u, e], w =>
    ∀ B N Bd U E, Read.bool b = some B → Read.nat n = some N → Read.expr h bd = some Bd →
      Read.nat u = some U → Read.expr h e = some E →
      Read.opt (Read.pair Read.levels (Read.exprs h)) w =
        some (if B then eqMatch2 N U (pmatch 0 Bd E (List.replicate N none, List.replicate U none))
          else none)
  | _, _ => False

def eqnMatch2 (h : Host) : HeadSpec
  | [o, n, u], w =>
    ∀ O N U, Read.opt (Read.pair (Read.opts (Read.expr h)) (Read.opts Read.level)) o = some O →
      Read.nat n = some N → Read.nat u = some U →
      Read.opt (Read.pair Read.levels (Read.exprs h)) w = some (eqMatch2 N U O)
  | _, _ => False

def eqnAllowed : HeadSpec
  | [sf, x], w =>
    ∀ Sf X, Read.safety sf = some Sf → Read.bool x = some X →
      Read.bool w = some (decide (X = true → Sf = .unsafe))
  | _, _ => False

def eqnHead (h : Host) : HeadSpec
  | [df], w =>
    ∀ Df, Read.eqn h df = some Df → Read.opt (Read.name h) w = some (headConst (stripLams Df.lhs).2)
  | _, _ => False

/-- The name of a constant, given whether the term is a constant. -/
def eqnHead1 (h : Host) : HeadSpec
  | [b, hd], w =>
    ∀ B Hd, Read.bool b = some B → Read.expr h hd = some Hd → B = decide (Term.tag Hd = 2) →
      Read.opt (Read.name h) w = some (headOf Hd)
  | _, _ => False

theorem lmatch_param (i : ℕ) (l : VLevel) (σ : List (Option VLevel)) :
    lmatch (.param i) l σ = lmatchParam σ i l σ[i]? := by
  rw [lmatch]
  generalize σ[i]? = o
  rcases o with _ | (_ | _) <;> rfl

theorem lmatchK_of_tag {p l : VLevel} {σ : List (Option VLevel)}
    (h : ¬Level.tag l = Level.tag p) : lmatchK p l σ = none := by
  cases p <;> cases l <;> first | rfl | exact absurd rfl h

theorem pmatch_bvar (k i : ℕ) (t : Expr) (st : List (Option Expr) × List (Option VLevel)) :
    pmatch k (.bvar i) t st =
      if i < k then (if t.eqB (.bvar i) then some st else none)
      else pmatchVar k (i - k) t st st.1[i - k]? := by
  rw [pmatch]
  congr 1

theorem pmatchK_of_tag {k : ℕ} {p t : Expr} {st : List (Option Expr) × List (Option VLevel)}
    (h : ¬Term.tag p = Term.tag t) : pmatchK k p t st = none := by
  rcases p with _ | _ | _ | _ | _ | _ | _ | ⟨_ | _⟩ | _ <;>
    rcases t with _ | _ | _ | _ | _ | _ | _ | ⟨_ | _⟩ | _ <;>
    first | rfl | exact absurd rfl h

theorem pmatchK_eq {k : ℕ} {p t : Expr} {st : List (Option Expr) × List (Option VLevel)}
    (h : ¬Term.tag p = 0) : pmatchK k p t st = pmatch k p t st := by
  cases p <;> first | exact absurd rfl h | rfl

theorem eqMatch_eq (df : Equation) (e : Expr) :
    eqMatch df e =
      if headIsConst (stripLams df.lhs).2 then
        eqMatch2 (stripLams df.lhs).1 df.uvars (pmatch 0 (stripLams df.lhs).2 e
          (List.replicate (stripLams df.lhs).1 none, List.replicate df.uvars none))
      else none := by
  unfold eqMatch
  generalize stripLams df.lhs = p
  obtain ⟨n, body⟩ := p
  dsimp only
  generalize pmatch 0 body e (List.replicate n none, List.replicate df.uvars none) = o
  cases headIsConst body <;> rcases o with _ | ⟨σ, σl⟩ <;> rfl

theorem headConst_eq : ∀ e : Expr, headConst e = headOf (spine e []).1
  | .app f a => by rw [headConst, spine, Term.fst_spine_cons, headConst_eq f]
  | .bvar _ | .sort _ | .const _ _ | .lam _ _ | .forallE _ _ | .letE _ _ _ | .lit _
  | .proj _ _ _ => rfl

theorem headOf_of_tag {e : Expr} (h : ¬Term.tag e = 2) : headOf e = none := by
  cases e <;> first | rfl | exact absurd rfl h

/-- The heads of `Eqn` have their specifications. -/
class Heads (S : KernelModule.Heads) (h : Host) : Prop where
  eqnLmatch : S "eqn.lmatch" = Eqn.eqnLmatch
  eqnLmatchParam : S "eqn.lmatch.param" = Eqn.eqnLmatchParam
  eqnLmatchParamK : S "eqn.lmatch.param.k" = Eqn.eqnLmatchParamK
  eqnLmatchK : S "eqn.lmatch.k" = Eqn.eqnLmatchK
  eqnLmatchBind : S "eqn.lmatch.bind" = Eqn.eqnLmatchBind
  eqnLsmatch : S "eqn.lsmatch" = Eqn.eqnLsmatch
  eqnLsmatchBind : S "eqn.lsmatch.bind" = Eqn.eqnLsmatchBind
  eqnPmatch : S "eqn.pmatch" = Eqn.eqnPmatch h
  eqnPmatch1 : S "eqn.pmatch.1" = Eqn.eqnPmatch1 h
  eqnPmatchBvar : S "eqn.pmatch.bvar" = Eqn.eqnPmatchBvar h
  eqnPmatchVar : S "eqn.pmatch.var" = Eqn.eqnPmatchVar h
  eqnPmatchK : S "eqn.pmatch.k" = Eqn.eqnPmatchK h
  eqnPmatchLv : S "eqn.pmatch.lv" = Eqn.eqnPmatchLv h
  eqnPmatchConst : S "eqn.pmatch.const" = Eqn.eqnPmatchConst h
  eqnPmatchProj : S "eqn.pmatch.proj" = Eqn.eqnPmatchProj h
  eqnPmatchBind : S "eqn.pmatch.bind" = Eqn.eqnPmatchBind h
  eqnPmatchIf : S "eqn.pmatch.if" = Eqn.eqnPmatchIf h
  eqnMatch : S "eqn.match" = Eqn.eqnMatch h
  eqnMatch1 : S "eqn.match.1" = Eqn.eqnMatch1 h
  eqnMatch2 : S "eqn.match.2" = Eqn.eqnMatch2 h
  eqnAllowed : S "eqn.allowed" = Eqn.eqnAllowed
  eqnHead : S "eqn.head" = Eqn.eqnHead h
  eqnHead1 : S "eqn.head.1" = Eqn.eqnHead1 h

end Eqn

set_option hygiene false in
/-- Rewrite the heads of `Eqn` to their specifications, and unfold those. -/
macro "eqn_heads" : tactic => `(tactic| try simp only [
  Eqn.Heads.eqnLmatch (S := S) (h := h), Eqn.Heads.eqnLmatchParam (S := S) (h := h),
  Eqn.Heads.eqnLmatchParamK (S := S) (h := h), Eqn.Heads.eqnLmatchK (S := S) (h := h),
  Eqn.Heads.eqnLmatchBind (S := S) (h := h), Eqn.Heads.eqnLsmatch (S := S) (h := h),
  Eqn.Heads.eqnLsmatchBind (S := S) (h := h), Eqn.Heads.eqnPmatch (S := S) (h := h),
  Eqn.Heads.eqnPmatch1 (S := S) (h := h), Eqn.Heads.eqnPmatchBvar (S := S) (h := h),
  Eqn.Heads.eqnPmatchVar (S := S) (h := h), Eqn.Heads.eqnPmatchK (S := S) (h := h),
  Eqn.Heads.eqnPmatchLv (S := S) (h := h), Eqn.Heads.eqnPmatchConst (S := S) (h := h),
  Eqn.Heads.eqnPmatchProj (S := S) (h := h), Eqn.Heads.eqnPmatchBind (S := S) (h := h),
  Eqn.Heads.eqnPmatchIf (S := S) (h := h), Eqn.Heads.eqnMatch (S := S) (h := h),
  Eqn.Heads.eqnMatch1 (S := S) (h := h), Eqn.Heads.eqnMatch2 (S := S) (h := h),
  Eqn.Heads.eqnAllowed (S := S) (h := h), Eqn.Heads.eqnHead (S := S) (h := h),
  Eqn.Heads.eqnHead1 (S := S) (h := h), Eqn.eqnLmatch, Eqn.eqnLmatchParam, Eqn.eqnLmatchParamK,
  Eqn.eqnLmatchK, Eqn.eqnLmatchBind, Eqn.eqnLsmatch, Eqn.eqnLsmatchBind, Eqn.eqnPmatch,
  Eqn.eqnPmatch1, Eqn.eqnPmatchBvar, Eqn.eqnPmatchVar, Eqn.eqnPmatchK, Eqn.eqnPmatchLv,
  Eqn.eqnPmatchConst, Eqn.eqnPmatchProj, Eqn.eqnPmatchBind, Eqn.eqnPmatchIf, Eqn.eqnMatch,
  Eqn.eqnMatch1, Eqn.eqnMatch2, Eqn.eqnAllowed, Eqn.eqnHead, Eqn.eqnHead1] at hp ⊢)

namespace Rows

variable {S : KernelModule.Heads} {H : HostRels} {h : Host}

theorem «LMATCH-PARAM» [Term.Heads S h] [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "LMATCH-PARAM") := by
  row_intro; term_heads; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map,
    Eqn.lmatch_param, Eqn.lmatchK, Level.tag]

theorem «LMATCH-PARAM-OUT» [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "LMATCH-PARAM-OUT") := by
  row_intro; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map,
    Eqn.lmatchParam]

theorem «LMATCH-PARAM-UNSET» [Term.Heads S h] [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "LMATCH-PARAM-UNSET") := by
  row_intro; term_heads; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map,
    Eqn.lmatchParam]

theorem «LMATCH-PARAM-SET» [Level.Heads S] [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "LMATCH-PARAM-SET") := by
  row_intro; level_heads; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map,
    Eqn.lmatchParam]

theorem «LMATCH-PARAM-K-T» [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "LMATCH-PARAM-K-T") := by
  row_intro; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map]

theorem «LMATCH-PARAM-K-F» [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "LMATCH-PARAM-K-F") := by
  row_intro; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map]

theorem «LMATCH-ZERO» [Prim.Heads S] [Level.Heads S] [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "LMATCH-ZERO") := by
  row_intro; prim_heads; level_heads; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map,
    Eqn.lmatch_param, Eqn.lmatchK, Level.tag]

theorem «LMATCH-SUCC» [Prim.Heads S] [Level.Heads S] [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "LMATCH-SUCC") := by
  row_intro; prim_heads; level_heads; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map,
    Eqn.lmatch_param, Eqn.lmatchK, Level.tag]

theorem «LMATCH-MAX» [Prim.Heads S] [Level.Heads S] [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "LMATCH-MAX") := by
  row_intro; prim_heads; level_heads; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map,
    Eqn.lmatch_param, Eqn.lmatchK, Level.tag]

theorem «LMATCH-IMAX» [Prim.Heads S] [Level.Heads S] [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "LMATCH-IMAX") := by
  row_intro; prim_heads; level_heads; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map,
    Eqn.lmatch_param, Eqn.lmatchK, Level.tag]

theorem «LMATCH-K-F» [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "LMATCH-K-F") := by
  row_intro; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map,
    Eqn.lmatchK, Check.lmatch, Eqn.lmatchK_of_tag]

theorem «LMATCH-K-ZERO» [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "LMATCH-K-ZERO") := by
  row_intro; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map,
    Eqn.lmatchK, Check.lmatch, Eqn.lmatchK_of_tag]

theorem «LMATCH-K-SUCC» [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "LMATCH-K-SUCC") := by
  row_intro; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map,
    Eqn.lmatchK, Check.lmatch, Eqn.lmatchK_of_tag]

theorem «LMATCH-K-MAX» [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "LMATCH-K-MAX") := by
  row_intro; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map,
    Eqn.lmatchK, Check.lmatch, Eqn.lmatchK_of_tag]

theorem «LMATCH-K-IMAX» [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "LMATCH-K-IMAX") := by
  row_intro; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map,
    Eqn.lmatchK, Check.lmatch, Eqn.lmatchK_of_tag]

theorem «LMATCH-BIND-NONE» [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "LMATCH-BIND-NONE") := by
  row_intro; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map]

theorem «LMATCH-BIND-SOME» [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "LMATCH-BIND-SOME") := by
  row_intro; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map]

theorem «LSMATCH-NN» [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "LSMATCH-NN") := by
  row_intro; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map,
    Check.lsmatch]

theorem «LSMATCH-NC» [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "LSMATCH-NC") := by
  row_intro; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map,
    Check.lsmatch]

theorem «LSMATCH-CN» [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "LSMATCH-CN") := by
  row_intro; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map,
    Check.lsmatch]

theorem «LSMATCH-CC» [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "LSMATCH-CC") := by
  row_intro; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map,
    Check.lsmatch]

theorem «LSMATCH-BIND-NONE» [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "LSMATCH-BIND-NONE") := by
  row_intro; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map]

theorem «LSMATCH-BIND-SOME» [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "LSMATCH-BIND-SOME") := by
  row_intro; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map]

theorem «PMATCH» [Term.Heads S h] [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "PMATCH") := by
  row_intro; term_heads; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map]

theorem «PMATCH-1-BVAR» [Data.Heads S] [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "PMATCH-1-BVAR") := by
  row_intro; data_heads; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map,
    Eqn.pmatch_bvar, Eqn.pmatchK_eq]

theorem «PMATCH-BVAR-BOUND» [Term.Heads S h] [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "PMATCH-BVAR-BOUND") := by
  row_intro; term_heads; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map,
    Eqn.pmatchVar]

theorem «PMATCH-BVAR-VAR» [Data.Heads S] [Term.Heads S h] [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "PMATCH-BVAR-VAR") := by
  row_intro; data_heads; term_heads; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map,
    Eqn.pmatchVar]

theorem «PMATCH-VAR-OUT» [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "PMATCH-VAR-OUT") := by
  row_intro; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map,
    Eqn.pmatchVar]

theorem «PMATCH-VAR-UNSET» [Term.Heads S h] [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "PMATCH-VAR-UNSET") := by
  row_intro; term_heads; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map,
    Eqn.pmatchVar]

theorem «PMATCH-VAR-SET» [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "PMATCH-VAR-SET") := by
  row_intro; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map,
    Eqn.pmatchVar]

theorem «PMATCH-1-OTHER» [Prim.Heads S] [Term.Heads S h] [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "PMATCH-1-OTHER") := by
  row_intro; prim_heads; term_heads; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map,
    Eqn.pmatch_bvar, Eqn.pmatchK_eq]

theorem «PMATCH-K-F» [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "PMATCH-K-F") := by
  row_intro; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map,
    Eqn.pmatchK, Check.pmatch, Eqn.pmatchK_of_tag]

theorem «PMATCH-K-SORT» [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "PMATCH-K-SORT") := by
  row_intro; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map,
    Eqn.pmatchK, Check.pmatch, Eqn.pmatchK_of_tag]

theorem «PMATCH-LV-NONE» [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "PMATCH-LV-NONE") := by
  row_intro; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map]

theorem «PMATCH-LV-SOME» [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "PMATCH-LV-SOME") := by
  row_intro; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map]

theorem «PMATCH-K-CONST» [Prim.Heads S] [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "PMATCH-K-CONST") := by
  row_intro; prim_heads; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map,
    Eqn.pmatchK, Check.pmatch, Eqn.pmatchK_of_tag]

theorem «PMATCH-CONST-F» [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "PMATCH-CONST-F") := by
  row_intro; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map]

theorem «PMATCH-CONST-T» [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "PMATCH-CONST-T") := by
  row_intro; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map]

theorem «PMATCH-K-APP» [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "PMATCH-K-APP") := by
  row_intro; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map,
    Eqn.pmatchK, Check.pmatch, Eqn.pmatchK_of_tag]

theorem «PMATCH-K-LAM» [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "PMATCH-K-LAM") := by
  row_intro; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map,
    Eqn.pmatchK, Check.pmatch, Eqn.pmatchK_of_tag]

theorem «PMATCH-K-PI» [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "PMATCH-K-PI") := by
  row_intro; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map,
    Eqn.pmatchK, Check.pmatch, Eqn.pmatchK_of_tag]

theorem «PMATCH-K-LET» [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "PMATCH-K-LET") := by
  row_intro; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map,
    Eqn.pmatchK, Check.pmatch, Eqn.pmatchK_of_tag]

theorem «PMATCH-K-NAT» [Term.Heads S h] [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "PMATCH-K-NAT") := by
  row_intro; term_heads; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map,
    Eqn.pmatchK, Check.pmatch, Eqn.pmatchK_of_tag, Expr.eqB]

theorem «PMATCH-K-STR» [Term.Heads S h] [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "PMATCH-K-STR") := by
  row_intro; term_heads; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map,
    Eqn.pmatchK, Check.pmatch, Eqn.pmatchK_of_tag, Expr.eqB]

theorem «PMATCH-K-PROJ» [Prim.Heads S] [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "PMATCH-K-PROJ") := by
  row_intro; prim_heads; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map,
    Eqn.pmatchK, Check.pmatch, Eqn.pmatchK_of_tag]

theorem «PMATCH-PROJ-F» [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "PMATCH-PROJ-F") := by
  row_intro; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map]

theorem «PMATCH-PROJ-T» [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "PMATCH-PROJ-T") := by
  row_intro; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map]

theorem «PMATCH-BIND-NONE» [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "PMATCH-BIND-NONE") := by
  row_intro; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map]

theorem «PMATCH-BIND-SOME» [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "PMATCH-BIND-SOME") := by
  row_intro; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map]

theorem «PMATCH-IF-T» [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "PMATCH-IF-T") := by
  row_intro; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map]

theorem «PMATCH-IF-F» [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "PMATCH-IF-F") := by
  row_intro; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map]

theorem «EQMATCH» [Tel.Heads S h] [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "EQMATCH") := by
  row_intro; tel_heads; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map,
    Eqn.eqMatch_eq, Tel.pair_eq_stripLams]

theorem «EQMATCH-1-F» [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "EQMATCH-1-F") := by
  row_intro; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map]

theorem «EQMATCH-1-T» [Term.Heads S h] [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "EQMATCH-1-T") := by
  row_intro; term_heads; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map]

theorem «EQMATCH-2-NONE» [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "EQMATCH-2-NONE") := by
  row_intro; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map,
    Eqn.eqMatch2, List.range_eq_range']

theorem «EQMATCH-2-SOME» [Tel.Heads S h] [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "EQMATCH-2-SOME") := by
  row_intro; tel_heads; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map,
    Eqn.eqMatch2, List.range_eq_range']

theorem «EQN-ALLOWED-SAFE-EQN» [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "EQN-ALLOWED-SAFE-EQN") := by
  row_intro; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map]

theorem «EQN-ALLOWED-UNSAFE» [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "EQN-ALLOWED-UNSAFE") := by
  row_intro; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map]

theorem «EQN-ALLOWED-SAFE» [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "EQN-ALLOWED-SAFE") := by
  row_intro; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map]

theorem «EQN-ALLOWED-PARTIAL» [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "EQN-ALLOWED-PARTIAL") := by
  row_intro; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map]

theorem «EQN-HEAD» [Term.Heads S h] [Tel.Heads S h] [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "EQN-HEAD") := by
  row_intro; term_heads; tel_heads; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map,
    Eqn.headConst_eq, Tel.pair_eq_stripLams, Term.pair_eq_spine]

theorem «EQN-HEAD-1-F» [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "EQN-HEAD-1-F") := by
  row_intro; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map,
    Eqn.headOf, Eqn.headOf_of_tag]

theorem «EQN-HEAD-1-T» [Eqn.Heads S h] :
    ValSoundW S H (kernel_row% "EQN-HEAD-1-T") := by
  row_intro; eqn_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Option.bind, Option.map,
    Eqn.headOf, Eqn.headOf_of_tag]

end Rows

end Mettapedia.Languages.Lean.KernelModule
