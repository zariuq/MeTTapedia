module

public import Mettapedia.Languages.Lean.KernelModule.Consts

/-!
# Telescopes and lists of terms

The kernel's heads on telescopes and lists of terms: iterated binders, the variables bound by a run
of binders, lifting, instantiation and substitution along a telescope, a list of types read as a
telescope, lifting and instantiation of universe parameters of every term of a list, membership,
the occurrence of named constants, contexts of assumptions, reversal, the last term, and the
arguments and universe arguments a match proposes, from its substitutions; then the leading
abstractions of a term, whether the head of its spine is a constant, and beta reduction of an
abstraction telescope applied to arguments.

The `.k` heads continue after a decision about a term's former, which they receive.
-/

@[expose] public section

set_option autoImplicit false

open Lean4Lean (VLevel)

namespace Mettapedia.Languages.Lean.KernelModule

open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Check

namespace Tel

/-- `Expr.forallTel`. -/
def eForallTel (h : Host) : HeadSpec
  | [tel, b], w =>
    ∀ Tel B, Read.exprs h tel = some Tel → Read.expr h b = some B →
      Read.expr h w = some (Expr.forallTel Tel B)
  | _, _ => False

def eLamTel (h : Host) : HeadSpec
  | [tel, b], w =>
    ∀ Tel B, Read.exprs h tel = some Tel → Read.expr h b = some B →
      Read.expr h w = some (Expr.lamTel Tel B)
  | _, _ => False

def esBvarsFrom (h : Host) : HeadSpec
  | [k, n], w =>
    ∀ K N, Read.nat k = some K → Read.nat n = some N → Read.exprs h w = some (Expr.bvarsFrom K N)
  | _, _ => False

def esLiftTel (h : Host) : HeadSpec
  | [n, k, xs], w =>
    ∀ N K Xs, Read.nat n = some N → Read.nat k = some K → Read.exprs h xs = some Xs →
      Read.exprs h w = some (Expr.liftTel N K Xs)
  | _, _ => False

def esInstTel (h : Host) : HeadSpec
  | [a, k, xs], w =>
    ∀ A K Xs, Read.expr h a = some A → Read.nat k = some K → Read.exprs h xs = some Xs →
      Read.exprs h w = some (Expr.instTel A K Xs)
  | _, _ => False

def esIndepTel (h : Host) : HeadSpec
  | [k, xs], w =>
    ∀ K Xs, Read.nat k = some K → Read.exprs h xs = some Xs →
      Read.exprs h w = some (Expr.indepTel K Xs)
  | _, _ => False

def eSubstArgs (h : Host) : HeadSpec
  | [b, xs], w =>
    ∀ B Xs, Read.expr h b = some B → Read.exprs h xs = some Xs →
      Read.expr h w = some (Expr.substArgs B Xs)
  | _, _ => False

def esSubstTel (h : Host) : HeadSpec
  | [xs, ys], w =>
    ∀ Xs Ys, Read.exprs h xs = some Xs → Read.exprs h ys = some Ys →
      Read.exprs h w = some (Expr.substTel Xs Ys)
  | _, _ => False

def esLiftN (h : Host) : HeadSpec
  | [n, k, xs], w =>
    ∀ N K Xs, Read.nat n = some N → Read.nat k = some K → Read.exprs h xs = some Xs →
      Read.exprs h w = some (Xs.map (·.liftN N K))
  | _, _ => False

def esInstL (h : Host) : HeadSpec
  | [ls, xs], w =>
    ∀ Ls Xs, Read.levels ls = some Ls → Read.exprs h xs = some Xs →
      Read.exprs h w = some (Xs.map (·.instL Ls))
  | _, _ => False

def esContains (h : Host) : HeadSpec
  | [xs, e], w =>
    ∀ Xs E, Read.exprs h xs = some Xs → Read.expr h e = some E → Read.bool w = some (Xs.contains E)
  | _, _ => False

def esContainsK (h : Host) : HeadSpec
  | [b, xs, e], w =>
    ∀ B Xs E, Read.bool b = some B → Read.exprs h xs = some Xs → Read.expr h e = some E →
      Read.bool w = some (B || Xs.contains E)
  | _, _ => False

/-- Whether a constant named in a list occurs (`Expr.mentions`). -/
def eMentions (h : Host) : HeadSpec
  | [ns, e], w =>
    ∀ Ns E, Read.names h ns = some Ns → Read.expr h e = some E → Read.bool w = some (E.mentions Ns)
  | _, _ => False

def esAnyMentions (h : Host) : HeadSpec
  | [ns, xs], w =>
    ∀ Ns Xs, Read.names h ns = some Ns → Read.exprs h xs = some Xs →
      Read.bool w = some (Xs.any (·.mentions Ns))
  | _, _ => False

/-- Types as a context of assumptions. -/
def esToCtx (h : Host) : HeadSpec
  | [g], w => ∀ G, Read.exprs h g = some G → Read.ctx h w = some (G.map .cdecl)
  | _, _ => False

def esRev (h : Host) : HeadSpec
  | [xs, acc], w =>
    ∀ Xs Acc, Read.exprs h xs = some Xs → Read.exprs h acc = some Acc →
      Read.exprs h w = some (Xs.reverse ++ Acc)
  | _, _ => False

def esGetLast (h : Host) : HeadSpec
  | [xs], w => ∀ Xs, Read.exprs h xs = some Xs → Read.opt (Read.expr h) w = some (Xs.getLast?)
  | _, _ => False

/-- The arguments a match proposes from `I` on, the last binder first, from its substitution. -/
def esFromSubst (h : Host) : HeadSpec
  | [sg, n, i, c], w =>
    ∀ Sg N I C, Read.opts (Read.expr h) sg = some Sg → Read.nat n = some N → Read.nat i = some I →
      Read.nat c = some C →
      Read.exprs h w =
        some ((List.range' I C).map fun i => (Sg.getD (N - 1 - i) none).getD (.sort .zero))
  | _, _ => False

/-- The universe arguments a match proposes from `I` on, from its substitution. -/
def lvsFromSubst : HeadSpec
  | [sl, i, n], w =>
    ∀ Sl I N, Read.opts Read.level sl = some Sl → Read.nat i = some I → Read.nat n = some N →
      Read.levels w = some ((List.range' I N).map fun i => (Sl.getD i none).getD .zero)
  | _, _ => False

/-- Universe parameters from `I` on. -/
def lvsParamsFrom : HeadSpec
  | [i, n], w =>
    ∀ I N, Read.nat i = some I → Read.nat n = some N →
      Read.levels w = some ((List.range' I N).map VLevel.param)
  | _, _ => False

def eBetaN (h : Host) : HeadSpec
  | [e, xs], w =>
    ∀ E Xs, Read.expr h e = some E → Read.exprs h xs = some Xs → Read.expr h w = some (betaN E Xs)
  | _, _ => False

/-- Beta reduction, given whether the term is an abstraction. -/
def eBetaNK (h : Host) : HeadSpec
  | [b, e, a, xs], w =>
    ∀ B E A Xs, Read.bool b = some B → Read.expr h e = some E → Read.expr h a = some A →
      Read.exprs h xs = some Xs → B = decide (Term.tag E = 4) →
      Read.expr h w = some (betaN E (A :: Xs))
  | _, _ => False

def eStripLams (h : Host) : HeadSpec
  | [e], w => ∀ E, Read.expr h e = some E → Read.pair Read.nat (Read.expr h) w = some (stripLams E)
  | _, _ => False

def eStripLamsK (h : Host) : HeadSpec
  | [b, e], w =>
    ∀ B E, Read.bool b = some B → Read.expr h e = some E → B = decide (Term.tag E = 4) →
      Read.pair Read.nat (Read.expr h) w = some (stripLams E)
  | _, _ => False

def eHeadIsConst (h : Host) : HeadSpec
  | [e], w => ∀ E, Read.expr h e = some E → Read.bool w = some (headIsConst E)
  | _, _ => False

/-- Whether the head of a spine is a constant, given whether the term is an application. -/
def eHeadIsConstK (h : Host) : HeadSpec
  | [b, e], w =>
    ∀ B E, Read.bool b = some B → Read.expr h e = some E → B = decide (Term.tag E = 3) →
      Read.bool w = some (headIsConst E)
  | _, _ => False

theorem betaN_nil (e : Expr) : betaN e [] = e.appN [] := by
  cases e <;> rfl

/-- The abstractions stripped off a term, read as a pair, oriented to rewrite the stripping. -/
theorem pair_eq_stripLams {n : ℕ} {b e : Expr} : (n, b) = stripLams e ↔ stripLams e = (n, b) :=
  eq_comm

theorem betaN_of_tag {e : Expr} (he : ¬Term.tag e = 4) (a : Expr) (xs : List Expr) :
    betaN e (a :: xs) = e.appN (a :: xs) := by
  cases e <;> simp_all [Term.tag, betaN]

theorem stripLams_of_tag {e : Expr} (he : ¬Term.tag e = 4) : stripLams e = (0, e) := by
  cases e <;> simp_all [Term.tag, stripLams]

theorem headIsConst_of_tag {e : Expr} (he : ¬Term.tag e = 3) :
    headIsConst e = decide (Term.tag e = 2) := by
  rcases e with _ | _ | _ | _ | _ | _ | _ | ⟨_ | _⟩ | _ <;> simp_all [Term.tag, headIsConst]

/-- Names read through codes are named in a list exactly when their codes are in it. -/
theorem any_names (h : Host) (L : List (List Bool)) (c : List Bool) :
    (L.map h.name).any (nameEqB · (h.name c)) = decide (c ∈ L) := by
  simp only [List.any_map, Function.comp_def, Read.name_eqB]
  rw [Bool.eq_iff_iff, List.any_eq_true]
  simp

theorem any_decide_eq {α : Type} [DecidableEq α] (L : List α) (c : α) :
    L.any (fun x => decide (x = c)) = decide (c ∈ L) := by
  rw [Bool.eq_iff_iff, List.any_eq_true]
  simp

/-- The heads of `Tel` have their specifications. -/
class Heads (S : KernelModule.Heads) (h : Host) : Prop where
  eForallTel : S "e.forallTel" = Tel.eForallTel h
  eLamTel : S "e.lamTel" = Tel.eLamTel h
  esBvarsFrom : S "es.bvarsFrom" = Tel.esBvarsFrom h
  esLiftTel : S "es.liftTel" = Tel.esLiftTel h
  esInstTel : S "es.instTel" = Tel.esInstTel h
  esIndepTel : S "es.indepTel" = Tel.esIndepTel h
  eSubstArgs : S "e.substArgs" = Tel.eSubstArgs h
  esSubstTel : S "es.substTel" = Tel.esSubstTel h
  esLiftN : S "es.liftN" = Tel.esLiftN h
  esInstL : S "es.instL" = Tel.esInstL h
  esContains : S "es.contains" = Tel.esContains h
  esContainsK : S "es.contains.k" = Tel.esContainsK h
  eMentions : S "e.mentions" = Tel.eMentions h
  esAnyMentions : S "es.anyMentions" = Tel.esAnyMentions h
  esToCtx : S "es.toCtx" = Tel.esToCtx h
  esRev : S "es.rev" = Tel.esRev h
  esGetLast : S "es.getLast" = Tel.esGetLast h
  esFromSubst : S "es.fromSubst" = Tel.esFromSubst h
  lvsFromSubst : S "lvs.fromSubst" = Tel.lvsFromSubst
  lvsParamsFrom : S "lvs.paramsFrom" = Tel.lvsParamsFrom
  eBetaN : S "e.betaN" = Tel.eBetaN h
  eBetaNK : S "e.betaN.k" = Tel.eBetaNK h
  eStripLams : S "e.stripLams" = Tel.eStripLams h
  eStripLamsK : S "e.stripLams.k" = Tel.eStripLamsK h
  eHeadIsConst : S "e.headIsConst" = Tel.eHeadIsConst h
  eHeadIsConstK : S "e.headIsConst.k" = Tel.eHeadIsConstK h

end Tel

set_option hygiene false in
/-- Rewrite the heads of `Tel` to their specifications, and unfold those. -/
macro "tel_heads" : tactic => `(tactic| try simp only [
  Tel.Heads.eForallTel (S := S) (h := h), Tel.Heads.eLamTel (S := S) (h := h),
  Tel.Heads.esBvarsFrom (S := S) (h := h), Tel.Heads.esLiftTel (S := S) (h := h),
  Tel.Heads.esInstTel (S := S) (h := h), Tel.Heads.esIndepTel (S := S) (h := h),
  Tel.Heads.eSubstArgs (S := S) (h := h), Tel.Heads.esSubstTel (S := S) (h := h),
  Tel.Heads.esLiftN (S := S) (h := h), Tel.Heads.esInstL (S := S) (h := h),
  Tel.Heads.esContains (S := S) (h := h), Tel.Heads.esContainsK (S := S) (h := h),
  Tel.Heads.eMentions (S := S) (h := h), Tel.Heads.esAnyMentions (S := S) (h := h),
  Tel.Heads.esToCtx (S := S) (h := h), Tel.Heads.esRev (S := S) (h := h),
  Tel.Heads.esGetLast (S := S) (h := h), Tel.Heads.esFromSubst (S := S) (h := h),
  Tel.Heads.lvsFromSubst (S := S) (h := h), Tel.Heads.lvsParamsFrom (S := S) (h := h),
  Tel.Heads.eBetaN (S := S) (h := h), Tel.Heads.eBetaNK (S := S) (h := h),
  Tel.Heads.eStripLams (S := S) (h := h), Tel.Heads.eStripLamsK (S := S) (h := h),
  Tel.Heads.eHeadIsConst (S := S) (h := h), Tel.Heads.eHeadIsConstK (S := S) (h := h),
  Tel.eForallTel, Tel.eLamTel, Tel.esBvarsFrom, Tel.esLiftTel, Tel.esInstTel, Tel.esIndepTel,
  Tel.eSubstArgs, Tel.esSubstTel, Tel.esLiftN, Tel.esInstL, Tel.esContains, Tel.esContainsK,
  Tel.eMentions, Tel.esAnyMentions, Tel.esToCtx, Tel.esRev, Tel.esGetLast, Tel.esFromSubst,
  Tel.lvsFromSubst, Tel.lvsParamsFrom, Tel.eBetaN, Tel.eBetaNK, Tel.eStripLams, Tel.eStripLamsK,
  Tel.eHeadIsConst, Tel.eHeadIsConstK] at hp ⊢)

namespace Rows

variable {S : KernelModule.Heads} {H : HostRels} {h : Host}

theorem «E-STRIPLAMS» [Term.Heads S h] [Tel.Heads S h] :
    ValSoundW S H (kernel_row% "E-STRIPLAMS") := by
  row_intro; term_heads; tel_heads
  kclose [Expr.forallTel, Expr.lamTel, Expr.bvarsFrom, Expr.liftTel, Expr.instTel, Expr.indepTel,
    Expr.substArgs, Expr.substTel, Expr.mentions, List.contains_cons, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, Tel.any_names, Tel.any_decide_eq, List.range'_succ,
    List.getLast?_cons_cons, betaN, Tel.betaN_nil, Tel.betaN_of_tag, stripLams,
    Tel.stripLams_of_tag, headIsConst, Tel.headIsConst_of_tag, Term.tag, Read.name_eqB,
    Function.comp_def, Bool.or_assoc, Prod.ext_iff]

theorem «E-STRIPLAMS-K-LAM» [Tel.Heads S h] :
    ValSoundW S H (kernel_row% "E-STRIPLAMS-K-LAM") := by
  row_intro; tel_heads
  kclose [Expr.forallTel, Expr.lamTel, Expr.bvarsFrom, Expr.liftTel, Expr.instTel, Expr.indepTel,
    Expr.substArgs, Expr.substTel, Expr.mentions, List.contains_cons, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, Tel.any_names, Tel.any_decide_eq, List.range'_succ,
    List.getLast?_cons_cons, betaN, Tel.betaN_nil, Tel.betaN_of_tag, stripLams,
    Tel.stripLams_of_tag, headIsConst, Tel.headIsConst_of_tag, Term.tag, Read.name_eqB,
    Function.comp_def, Bool.or_assoc, Prod.ext_iff]

theorem «E-STRIPLAMS-K-OTHER» [Tel.Heads S h] :
    ValSoundW S H (kernel_row% "E-STRIPLAMS-K-OTHER") := by
  row_intro; tel_heads
  kclose [Expr.forallTel, Expr.lamTel, Expr.bvarsFrom, Expr.liftTel, Expr.instTel, Expr.indepTel,
    Expr.substArgs, Expr.substTel, Expr.mentions, List.contains_cons, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, Tel.any_names, Tel.any_decide_eq, List.range'_succ,
    List.getLast?_cons_cons, betaN, Tel.betaN_nil, Tel.betaN_of_tag, stripLams,
    Tel.stripLams_of_tag, headIsConst, Tel.headIsConst_of_tag, Term.tag, Read.name_eqB,
    Function.comp_def, Bool.or_assoc, Prod.ext_iff]

theorem «E-HEADISCONST» [Term.Heads S h] [Tel.Heads S h] :
    ValSoundW S H (kernel_row% "E-HEADISCONST") := by
  row_intro; term_heads; tel_heads
  kclose [Expr.forallTel, Expr.lamTel, Expr.bvarsFrom, Expr.liftTel, Expr.instTel, Expr.indepTel,
    Expr.substArgs, Expr.substTel, Expr.mentions, List.contains_cons, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, Tel.any_names, Tel.any_decide_eq, List.range'_succ,
    List.getLast?_cons_cons, betaN, Tel.betaN_nil, Tel.betaN_of_tag, stripLams,
    Tel.stripLams_of_tag, headIsConst, Tel.headIsConst_of_tag, Term.tag, Read.name_eqB,
    Function.comp_def, Bool.or_assoc, Prod.ext_iff]

theorem «E-HEADISCONST-K-APP» [Tel.Heads S h] :
    ValSoundW S H (kernel_row% "E-HEADISCONST-K-APP") := by
  row_intro; tel_heads
  kclose [Expr.forallTel, Expr.lamTel, Expr.bvarsFrom, Expr.liftTel, Expr.instTel, Expr.indepTel,
    Expr.substArgs, Expr.substTel, Expr.mentions, List.contains_cons, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, Tel.any_names, Tel.any_decide_eq, List.range'_succ,
    List.getLast?_cons_cons, betaN, Tel.betaN_nil, Tel.betaN_of_tag, stripLams,
    Tel.stripLams_of_tag, headIsConst, Tel.headIsConst_of_tag, Term.tag, Read.name_eqB,
    Function.comp_def, Bool.or_assoc, Prod.ext_iff]

theorem «E-HEADISCONST-K-OTHER» [Term.Heads S h] [Tel.Heads S h] :
    ValSoundW S H (kernel_row% "E-HEADISCONST-K-OTHER") := by
  row_intro; term_heads; tel_heads
  kclose [Expr.forallTel, Expr.lamTel, Expr.bvarsFrom, Expr.liftTel, Expr.instTel, Expr.indepTel,
    Expr.substArgs, Expr.substTel, Expr.mentions, List.contains_cons, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, Tel.any_names, Tel.any_decide_eq, List.range'_succ,
    List.getLast?_cons_cons, betaN, Tel.betaN_nil, Tel.betaN_of_tag, stripLams,
    Tel.stripLams_of_tag, headIsConst, Tel.headIsConst_of_tag, Term.tag, Read.name_eqB,
    Function.comp_def, Bool.or_assoc, Prod.ext_iff]

theorem «LVS-FROMSUBST-Z» [Tel.Heads S h] :
    ValSoundW S H (kernel_row% "LVS-FROMSUBST-Z") := by
  row_intro; tel_heads
  kclose [Expr.forallTel, Expr.lamTel, Expr.bvarsFrom, Expr.liftTel, Expr.instTel, Expr.indepTel,
    Expr.substArgs, Expr.substTel, Expr.mentions, List.contains_cons, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, Tel.any_names, Tel.any_decide_eq, List.range'_succ,
    List.getLast?_cons_cons, betaN, Tel.betaN_nil, Tel.betaN_of_tag, stripLams,
    Tel.stripLams_of_tag, headIsConst, Tel.headIsConst_of_tag, Term.tag, Read.name_eqB,
    Function.comp_def, Bool.or_assoc, Prod.ext_iff]

theorem «LVS-FROMSUBST-S» [Term.Heads S h] [Tel.Heads S h] :
    ValSoundW S H (kernel_row% "LVS-FROMSUBST-S") := by
  row_intro; term_heads; tel_heads
  kclose [Expr.forallTel, Expr.lamTel, Expr.bvarsFrom, Expr.liftTel, Expr.instTel, Expr.indepTel,
    Expr.substArgs, Expr.substTel, Expr.mentions, List.contains_cons, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, Tel.any_names, Tel.any_decide_eq, List.range'_succ,
    List.getLast?_cons_cons, betaN, Tel.betaN_nil, Tel.betaN_of_tag, stripLams,
    Tel.stripLams_of_tag, headIsConst, Tel.headIsConst_of_tag, Term.tag, Read.name_eqB,
    Function.comp_def, Bool.or_assoc, Prod.ext_iff]

theorem «ES-FROMSUBST-Z» [Tel.Heads S h] :
    ValSoundW S H (kernel_row% "ES-FROMSUBST-Z") := by
  row_intro; tel_heads
  kclose [Expr.forallTel, Expr.lamTel, Expr.bvarsFrom, Expr.liftTel, Expr.instTel, Expr.indepTel,
    Expr.substArgs, Expr.substTel, Expr.mentions, List.contains_cons, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, Tel.any_names, Tel.any_decide_eq, List.range'_succ,
    List.getLast?_cons_cons, betaN, Tel.betaN_nil, Tel.betaN_of_tag, stripLams,
    Tel.stripLams_of_tag, headIsConst, Tel.headIsConst_of_tag, Term.tag, Read.name_eqB,
    Function.comp_def, Bool.or_assoc, Prod.ext_iff]

theorem «ES-FROMSUBST-S» [Data.Heads S] [Term.Heads S h] [Tel.Heads S h] :
    ValSoundW S H (kernel_row% "ES-FROMSUBST-S") := by
  row_intro; data_heads; term_heads; tel_heads
  kclose [Expr.forallTel, Expr.lamTel, Expr.bvarsFrom, Expr.liftTel, Expr.instTel, Expr.indepTel,
    Expr.substArgs, Expr.substTel, Expr.mentions, List.contains_cons, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, Tel.any_names, Tel.any_decide_eq, List.range'_succ,
    List.getLast?_cons_cons, betaN, Tel.betaN_nil, Tel.betaN_of_tag, stripLams,
    Tel.stripLams_of_tag, headIsConst, Tel.headIsConst_of_tag, Term.tag, Read.name_eqB,
    Function.comp_def, Bool.or_assoc, Prod.ext_iff]

theorem «E-BETAN-NIL» [Term.Heads S h] [Tel.Heads S h] :
    ValSoundW S H (kernel_row% "E-BETAN-NIL") := by
  row_intro; term_heads; tel_heads
  kclose [Expr.forallTel, Expr.lamTel, Expr.bvarsFrom, Expr.liftTel, Expr.instTel, Expr.indepTel,
    Expr.substArgs, Expr.substTel, Expr.mentions, List.contains_cons, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, Tel.any_names, Tel.any_decide_eq, List.range'_succ,
    List.getLast?_cons_cons, betaN, Tel.betaN_nil, Tel.betaN_of_tag, stripLams,
    Tel.stripLams_of_tag, headIsConst, Tel.headIsConst_of_tag, Term.tag, Read.name_eqB,
    Function.comp_def, Bool.or_assoc, Prod.ext_iff]

theorem «E-BETAN-CONS» [Term.Heads S h] [Tel.Heads S h] :
    ValSoundW S H (kernel_row% "E-BETAN-CONS") := by
  row_intro; term_heads; tel_heads
  kclose [Expr.forallTel, Expr.lamTel, Expr.bvarsFrom, Expr.liftTel, Expr.instTel, Expr.indepTel,
    Expr.substArgs, Expr.substTel, Expr.mentions, List.contains_cons, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, Tel.any_names, Tel.any_decide_eq, List.range'_succ,
    List.getLast?_cons_cons, betaN, Tel.betaN_nil, Tel.betaN_of_tag, stripLams,
    Tel.stripLams_of_tag, headIsConst, Tel.headIsConst_of_tag, Term.tag, Read.name_eqB,
    Function.comp_def, Bool.or_assoc, Prod.ext_iff]

theorem «E-BETAN-K-LAM» [Term.Heads S h] [Tel.Heads S h] :
    ValSoundW S H (kernel_row% "E-BETAN-K-LAM") := by
  row_intro; term_heads; tel_heads
  kclose [Expr.forallTel, Expr.lamTel, Expr.bvarsFrom, Expr.liftTel, Expr.instTel, Expr.indepTel,
    Expr.substArgs, Expr.substTel, Expr.mentions, List.contains_cons, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, Tel.any_names, Tel.any_decide_eq, List.range'_succ,
    List.getLast?_cons_cons, betaN, Tel.betaN_nil, Tel.betaN_of_tag, stripLams,
    Tel.stripLams_of_tag, headIsConst, Tel.headIsConst_of_tag, Term.tag, Read.name_eqB,
    Function.comp_def, Bool.or_assoc, Prod.ext_iff]

theorem «E-BETAN-K-OTHER» [Term.Heads S h] [Tel.Heads S h] :
    ValSoundW S H (kernel_row% "E-BETAN-K-OTHER") := by
  row_intro; term_heads; tel_heads
  kclose [Expr.forallTel, Expr.lamTel, Expr.bvarsFrom, Expr.liftTel, Expr.instTel, Expr.indepTel,
    Expr.substArgs, Expr.substTel, Expr.mentions, List.contains_cons, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, Tel.any_names, Tel.any_decide_eq, List.range'_succ,
    List.getLast?_cons_cons, betaN, Tel.betaN_nil, Tel.betaN_of_tag, stripLams,
    Tel.stripLams_of_tag, headIsConst, Tel.headIsConst_of_tag, Term.tag, Read.name_eqB,
    Function.comp_def, Bool.or_assoc, Prod.ext_iff]

theorem «ES-GETLAST-NIL» [Tel.Heads S h] :
    ValSoundW S H (kernel_row% "ES-GETLAST-NIL") := by
  row_intro; tel_heads
  kclose [Expr.forallTel, Expr.lamTel, Expr.bvarsFrom, Expr.liftTel, Expr.instTel, Expr.indepTel,
    Expr.substArgs, Expr.substTel, Expr.mentions, List.contains_cons, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, Tel.any_names, Tel.any_decide_eq, List.range'_succ,
    List.getLast?_cons_cons, betaN, Tel.betaN_nil, Tel.betaN_of_tag, stripLams,
    Tel.stripLams_of_tag, headIsConst, Tel.headIsConst_of_tag, Term.tag, Read.name_eqB,
    Function.comp_def, Bool.or_assoc, Prod.ext_iff]

theorem «ES-GETLAST-ONE» [Tel.Heads S h] :
    ValSoundW S H (kernel_row% "ES-GETLAST-ONE") := by
  row_intro; tel_heads
  kclose [Expr.forallTel, Expr.lamTel, Expr.bvarsFrom, Expr.liftTel, Expr.instTel, Expr.indepTel,
    Expr.substArgs, Expr.substTel, Expr.mentions, List.contains_cons, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, Tel.any_names, Tel.any_decide_eq, List.range'_succ,
    List.getLast?_cons_cons, betaN, Tel.betaN_nil, Tel.betaN_of_tag, stripLams,
    Tel.stripLams_of_tag, headIsConst, Tel.headIsConst_of_tag, Term.tag, Read.name_eqB,
    Function.comp_def, Bool.or_assoc, Prod.ext_iff]

theorem «ES-GETLAST-MORE» [Tel.Heads S h] :
    ValSoundW S H (kernel_row% "ES-GETLAST-MORE") := by
  row_intro; tel_heads
  kclose [Expr.forallTel, Expr.lamTel, Expr.bvarsFrom, Expr.liftTel, Expr.instTel, Expr.indepTel,
    Expr.substArgs, Expr.substTel, Expr.mentions, List.contains_cons, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, Tel.any_names, Tel.any_decide_eq, List.range'_succ,
    List.getLast?_cons_cons, betaN, Tel.betaN_nil, Tel.betaN_of_tag, stripLams,
    Tel.stripLams_of_tag, headIsConst, Tel.headIsConst_of_tag, Term.tag, Read.name_eqB,
    Function.comp_def, Bool.or_assoc, Prod.ext_iff]

theorem «E-LAMTEL-NIL» [Tel.Heads S h] :
    ValSoundW S H (kernel_row% "E-LAMTEL-NIL") := by
  row_intro; tel_heads
  kclose [Expr.forallTel, Expr.lamTel, Expr.bvarsFrom, Expr.liftTel, Expr.instTel, Expr.indepTel,
    Expr.substArgs, Expr.substTel, Expr.mentions, List.contains_cons, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, Tel.any_names, Tel.any_decide_eq, List.range'_succ,
    List.getLast?_cons_cons, betaN, Tel.betaN_nil, Tel.betaN_of_tag, stripLams,
    Tel.stripLams_of_tag, headIsConst, Tel.headIsConst_of_tag, Term.tag, Read.name_eqB,
    Function.comp_def, Bool.or_assoc, Prod.ext_iff]

theorem «E-LAMTEL-CONS» [Tel.Heads S h] :
    ValSoundW S H (kernel_row% "E-LAMTEL-CONS") := by
  row_intro; tel_heads
  kclose [Expr.forallTel, Expr.lamTel, Expr.bvarsFrom, Expr.liftTel, Expr.instTel, Expr.indepTel,
    Expr.substArgs, Expr.substTel, Expr.mentions, List.contains_cons, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, Tel.any_names, Tel.any_decide_eq, List.range'_succ,
    List.getLast?_cons_cons, betaN, Tel.betaN_nil, Tel.betaN_of_tag, stripLams,
    Tel.stripLams_of_tag, headIsConst, Tel.headIsConst_of_tag, Term.tag, Read.name_eqB,
    Function.comp_def, Bool.or_assoc, Prod.ext_iff]

theorem «E-FORALLTEL-NIL» [Tel.Heads S h] :
    ValSoundW S H (kernel_row% "E-FORALLTEL-NIL") := by
  row_intro; tel_heads
  kclose [Expr.forallTel, Expr.lamTel, Expr.bvarsFrom, Expr.liftTel, Expr.instTel, Expr.indepTel,
    Expr.substArgs, Expr.substTel, Expr.mentions, List.contains_cons, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, Tel.any_names, Tel.any_decide_eq, List.range'_succ,
    List.getLast?_cons_cons, betaN, Tel.betaN_nil, Tel.betaN_of_tag, stripLams,
    Tel.stripLams_of_tag, headIsConst, Tel.headIsConst_of_tag, Term.tag, Read.name_eqB,
    Function.comp_def, Bool.or_assoc, Prod.ext_iff]

theorem «E-FORALLTEL-CONS» [Tel.Heads S h] :
    ValSoundW S H (kernel_row% "E-FORALLTEL-CONS") := by
  row_intro; tel_heads
  kclose [Expr.forallTel, Expr.lamTel, Expr.bvarsFrom, Expr.liftTel, Expr.instTel, Expr.indepTel,
    Expr.substArgs, Expr.substTel, Expr.mentions, List.contains_cons, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, Tel.any_names, Tel.any_decide_eq, List.range'_succ,
    List.getLast?_cons_cons, betaN, Tel.betaN_nil, Tel.betaN_of_tag, stripLams,
    Tel.stripLams_of_tag, headIsConst, Tel.headIsConst_of_tag, Term.tag, Read.name_eqB,
    Function.comp_def, Bool.or_assoc, Prod.ext_iff]

theorem «ES-BVARSFROM-Z» [Tel.Heads S h] :
    ValSoundW S H (kernel_row% "ES-BVARSFROM-Z") := by
  row_intro; tel_heads
  kclose [Expr.forallTel, Expr.lamTel, Expr.bvarsFrom, Expr.liftTel, Expr.instTel, Expr.indepTel,
    Expr.substArgs, Expr.substTel, Expr.mentions, List.contains_cons, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, Tel.any_names, Tel.any_decide_eq, List.range'_succ,
    List.getLast?_cons_cons, betaN, Tel.betaN_nil, Tel.betaN_of_tag, stripLams,
    Tel.stripLams_of_tag, headIsConst, Tel.headIsConst_of_tag, Term.tag, Read.name_eqB,
    Function.comp_def, Bool.or_assoc, Prod.ext_iff]

theorem «ES-BVARSFROM-S» [Prim.Heads S] [Tel.Heads S h] :
    ValSoundW S H (kernel_row% "ES-BVARSFROM-S") := by
  row_intro; prim_heads; tel_heads
  kclose [Expr.forallTel, Expr.lamTel, Expr.bvarsFrom, Expr.liftTel, Expr.instTel, Expr.indepTel,
    Expr.substArgs, Expr.substTel, Expr.mentions, List.contains_cons, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, Tel.any_names, Tel.any_decide_eq, List.range'_succ,
    List.getLast?_cons_cons, betaN, Tel.betaN_nil, Tel.betaN_of_tag, stripLams,
    Tel.stripLams_of_tag, headIsConst, Tel.headIsConst_of_tag, Term.tag, Read.name_eqB,
    Function.comp_def, Bool.or_assoc, Prod.ext_iff]

theorem «ES-LIFTTEL-NIL» [Tel.Heads S h] :
    ValSoundW S H (kernel_row% "ES-LIFTTEL-NIL") := by
  row_intro; tel_heads
  kclose [Expr.forallTel, Expr.lamTel, Expr.bvarsFrom, Expr.liftTel, Expr.instTel, Expr.indepTel,
    Expr.substArgs, Expr.substTel, Expr.mentions, List.contains_cons, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, Tel.any_names, Tel.any_decide_eq, List.range'_succ,
    List.getLast?_cons_cons, betaN, Tel.betaN_nil, Tel.betaN_of_tag, stripLams,
    Tel.stripLams_of_tag, headIsConst, Tel.headIsConst_of_tag, Term.tag, Read.name_eqB,
    Function.comp_def, Bool.or_assoc, Prod.ext_iff]

theorem «ES-LIFTTEL-CONS» [Term.Heads S h] [Tel.Heads S h] :
    ValSoundW S H (kernel_row% "ES-LIFTTEL-CONS") := by
  row_intro; term_heads; tel_heads
  kclose [Expr.forallTel, Expr.lamTel, Expr.bvarsFrom, Expr.liftTel, Expr.instTel, Expr.indepTel,
    Expr.substArgs, Expr.substTel, Expr.mentions, List.contains_cons, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, Tel.any_names, Tel.any_decide_eq, List.range'_succ,
    List.getLast?_cons_cons, betaN, Tel.betaN_nil, Tel.betaN_of_tag, stripLams,
    Tel.stripLams_of_tag, headIsConst, Tel.headIsConst_of_tag, Term.tag, Read.name_eqB,
    Function.comp_def, Bool.or_assoc, Prod.ext_iff]

theorem «ES-INSTTEL-NIL» [Tel.Heads S h] :
    ValSoundW S H (kernel_row% "ES-INSTTEL-NIL") := by
  row_intro; tel_heads
  kclose [Expr.forallTel, Expr.lamTel, Expr.bvarsFrom, Expr.liftTel, Expr.instTel, Expr.indepTel,
    Expr.substArgs, Expr.substTel, Expr.mentions, List.contains_cons, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, Tel.any_names, Tel.any_decide_eq, List.range'_succ,
    List.getLast?_cons_cons, betaN, Tel.betaN_nil, Tel.betaN_of_tag, stripLams,
    Tel.stripLams_of_tag, headIsConst, Tel.headIsConst_of_tag, Term.tag, Read.name_eqB,
    Function.comp_def, Bool.or_assoc, Prod.ext_iff]

theorem «ES-INSTTEL-CONS» [Term.Heads S h] [Tel.Heads S h] :
    ValSoundW S H (kernel_row% "ES-INSTTEL-CONS") := by
  row_intro; term_heads; tel_heads
  kclose [Expr.forallTel, Expr.lamTel, Expr.bvarsFrom, Expr.liftTel, Expr.instTel, Expr.indepTel,
    Expr.substArgs, Expr.substTel, Expr.mentions, List.contains_cons, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, Tel.any_names, Tel.any_decide_eq, List.range'_succ,
    List.getLast?_cons_cons, betaN, Tel.betaN_nil, Tel.betaN_of_tag, stripLams,
    Tel.stripLams_of_tag, headIsConst, Tel.headIsConst_of_tag, Term.tag, Read.name_eqB,
    Function.comp_def, Bool.or_assoc, Prod.ext_iff]

theorem «ES-INDEPTEL-NIL» [Tel.Heads S h] :
    ValSoundW S H (kernel_row% "ES-INDEPTEL-NIL") := by
  row_intro; tel_heads
  kclose [Expr.forallTel, Expr.lamTel, Expr.bvarsFrom, Expr.liftTel, Expr.instTel, Expr.indepTel,
    Expr.substArgs, Expr.substTel, Expr.mentions, List.contains_cons, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, Tel.any_names, Tel.any_decide_eq, List.range'_succ,
    List.getLast?_cons_cons, betaN, Tel.betaN_nil, Tel.betaN_of_tag, stripLams,
    Tel.stripLams_of_tag, headIsConst, Tel.headIsConst_of_tag, Term.tag, Read.name_eqB,
    Function.comp_def, Bool.or_assoc, Prod.ext_iff]

theorem «ES-INDEPTEL-CONS» [Term.Heads S h] [Tel.Heads S h] :
    ValSoundW S H (kernel_row% "ES-INDEPTEL-CONS") := by
  row_intro; term_heads; tel_heads
  kclose [Expr.forallTel, Expr.lamTel, Expr.bvarsFrom, Expr.liftTel, Expr.instTel, Expr.indepTel,
    Expr.substArgs, Expr.substTel, Expr.mentions, List.contains_cons, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, Tel.any_names, Tel.any_decide_eq, List.range'_succ,
    List.getLast?_cons_cons, betaN, Tel.betaN_nil, Tel.betaN_of_tag, stripLams,
    Tel.stripLams_of_tag, headIsConst, Tel.headIsConst_of_tag, Term.tag, Read.name_eqB,
    Function.comp_def, Bool.or_assoc, Prod.ext_iff]

theorem «E-SUBSTARGS-NIL» [Tel.Heads S h] :
    ValSoundW S H (kernel_row% "E-SUBSTARGS-NIL") := by
  row_intro; tel_heads
  kclose [Expr.forallTel, Expr.lamTel, Expr.bvarsFrom, Expr.liftTel, Expr.instTel, Expr.indepTel,
    Expr.substArgs, Expr.substTel, Expr.mentions, List.contains_cons, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, Tel.any_names, Tel.any_decide_eq, List.range'_succ,
    List.getLast?_cons_cons, betaN, Tel.betaN_nil, Tel.betaN_of_tag, stripLams,
    Tel.stripLams_of_tag, headIsConst, Tel.headIsConst_of_tag, Term.tag, Read.name_eqB,
    Function.comp_def, Bool.or_assoc, Prod.ext_iff]

theorem «E-SUBSTARGS-CONS» [Term.Heads S h] [Tel.Heads S h] :
    ValSoundW S H (kernel_row% "E-SUBSTARGS-CONS") := by
  row_intro; term_heads; tel_heads
  kclose [Expr.forallTel, Expr.lamTel, Expr.bvarsFrom, Expr.liftTel, Expr.instTel, Expr.indepTel,
    Expr.substArgs, Expr.substTel, Expr.mentions, List.contains_cons, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, Tel.any_names, Tel.any_decide_eq, List.range'_succ,
    List.getLast?_cons_cons, betaN, Tel.betaN_nil, Tel.betaN_of_tag, stripLams,
    Tel.stripLams_of_tag, headIsConst, Tel.headIsConst_of_tag, Term.tag, Read.name_eqB,
    Function.comp_def, Bool.or_assoc, Prod.ext_iff]

theorem «ES-SUBSTTEL-NIL» [Tel.Heads S h] :
    ValSoundW S H (kernel_row% "ES-SUBSTTEL-NIL") := by
  row_intro; tel_heads
  kclose [Expr.forallTel, Expr.lamTel, Expr.bvarsFrom, Expr.liftTel, Expr.instTel, Expr.indepTel,
    Expr.substArgs, Expr.substTel, Expr.mentions, List.contains_cons, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, Tel.any_names, Tel.any_decide_eq, List.range'_succ,
    List.getLast?_cons_cons, betaN, Tel.betaN_nil, Tel.betaN_of_tag, stripLams,
    Tel.stripLams_of_tag, headIsConst, Tel.headIsConst_of_tag, Term.tag, Read.name_eqB,
    Function.comp_def, Bool.or_assoc, Prod.ext_iff]

theorem «ES-SUBSTTEL-CONS» [Term.Heads S h] [Tel.Heads S h] :
    ValSoundW S H (kernel_row% "ES-SUBSTTEL-CONS") := by
  row_intro; term_heads; tel_heads
  kclose [Expr.forallTel, Expr.lamTel, Expr.bvarsFrom, Expr.liftTel, Expr.instTel, Expr.indepTel,
    Expr.substArgs, Expr.substTel, Expr.mentions, List.contains_cons, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, Tel.any_names, Tel.any_decide_eq, List.range'_succ,
    List.getLast?_cons_cons, betaN, Tel.betaN_nil, Tel.betaN_of_tag, stripLams,
    Tel.stripLams_of_tag, headIsConst, Tel.headIsConst_of_tag, Term.tag, Read.name_eqB,
    Function.comp_def, Bool.or_assoc, Prod.ext_iff]

theorem «ES-LIFTN-NIL» [Tel.Heads S h] :
    ValSoundW S H (kernel_row% "ES-LIFTN-NIL") := by
  row_intro; tel_heads
  kclose [Expr.forallTel, Expr.lamTel, Expr.bvarsFrom, Expr.liftTel, Expr.instTel, Expr.indepTel,
    Expr.substArgs, Expr.substTel, Expr.mentions, List.contains_cons, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, Tel.any_names, Tel.any_decide_eq, List.range'_succ,
    List.getLast?_cons_cons, betaN, Tel.betaN_nil, Tel.betaN_of_tag, stripLams,
    Tel.stripLams_of_tag, headIsConst, Tel.headIsConst_of_tag, Term.tag, Read.name_eqB,
    Function.comp_def, Bool.or_assoc, Prod.ext_iff]

theorem «ES-LIFTN-CONS» [Term.Heads S h] [Tel.Heads S h] :
    ValSoundW S H (kernel_row% "ES-LIFTN-CONS") := by
  row_intro; term_heads; tel_heads
  kclose [Expr.forallTel, Expr.lamTel, Expr.bvarsFrom, Expr.liftTel, Expr.instTel, Expr.indepTel,
    Expr.substArgs, Expr.substTel, Expr.mentions, List.contains_cons, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, Tel.any_names, Tel.any_decide_eq, List.range'_succ,
    List.getLast?_cons_cons, betaN, Tel.betaN_nil, Tel.betaN_of_tag, stripLams,
    Tel.stripLams_of_tag, headIsConst, Tel.headIsConst_of_tag, Term.tag, Read.name_eqB,
    Function.comp_def, Bool.or_assoc, Prod.ext_iff]

theorem «ES-INSTL-NIL» [Tel.Heads S h] :
    ValSoundW S H (kernel_row% "ES-INSTL-NIL") := by
  row_intro; tel_heads
  kclose [Expr.forallTel, Expr.lamTel, Expr.bvarsFrom, Expr.liftTel, Expr.instTel, Expr.indepTel,
    Expr.substArgs, Expr.substTel, Expr.mentions, List.contains_cons, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, Tel.any_names, Tel.any_decide_eq, List.range'_succ,
    List.getLast?_cons_cons, betaN, Tel.betaN_nil, Tel.betaN_of_tag, stripLams,
    Tel.stripLams_of_tag, headIsConst, Tel.headIsConst_of_tag, Term.tag, Read.name_eqB,
    Function.comp_def, Bool.or_assoc, Prod.ext_iff]

theorem «ES-INSTL-CONS» [Term.Heads S h] [Tel.Heads S h] :
    ValSoundW S H (kernel_row% "ES-INSTL-CONS") := by
  row_intro; term_heads; tel_heads
  kclose [Expr.forallTel, Expr.lamTel, Expr.bvarsFrom, Expr.liftTel, Expr.instTel, Expr.indepTel,
    Expr.substArgs, Expr.substTel, Expr.mentions, List.contains_cons, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, Tel.any_names, Tel.any_decide_eq, List.range'_succ,
    List.getLast?_cons_cons, betaN, Tel.betaN_nil, Tel.betaN_of_tag, stripLams,
    Tel.stripLams_of_tag, headIsConst, Tel.headIsConst_of_tag, Term.tag, Read.name_eqB,
    Function.comp_def, Bool.or_assoc, Prod.ext_iff]

theorem «LVS-PARAMSFROM-Z» [Tel.Heads S h] :
    ValSoundW S H (kernel_row% "LVS-PARAMSFROM-Z") := by
  row_intro; tel_heads
  kclose [Expr.forallTel, Expr.lamTel, Expr.bvarsFrom, Expr.liftTel, Expr.instTel, Expr.indepTel,
    Expr.substArgs, Expr.substTel, Expr.mentions, List.contains_cons, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, Tel.any_names, Tel.any_decide_eq, List.range'_succ,
    List.getLast?_cons_cons, betaN, Tel.betaN_nil, Tel.betaN_of_tag, stripLams,
    Tel.stripLams_of_tag, headIsConst, Tel.headIsConst_of_tag, Term.tag, Read.name_eqB,
    Function.comp_def, Bool.or_assoc, Prod.ext_iff]

theorem «LVS-PARAMSFROM-S» [Tel.Heads S h] :
    ValSoundW S H (kernel_row% "LVS-PARAMSFROM-S") := by
  row_intro; tel_heads
  kclose [Expr.forallTel, Expr.lamTel, Expr.bvarsFrom, Expr.liftTel, Expr.instTel, Expr.indepTel,
    Expr.substArgs, Expr.substTel, Expr.mentions, List.contains_cons, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, Tel.any_names, Tel.any_decide_eq, List.range'_succ,
    List.getLast?_cons_cons, betaN, Tel.betaN_nil, Tel.betaN_of_tag, stripLams,
    Tel.stripLams_of_tag, headIsConst, Tel.headIsConst_of_tag, Term.tag, Read.name_eqB,
    Function.comp_def, Bool.or_assoc, Prod.ext_iff]

theorem «ES-CONTAINS-NIL» [Tel.Heads S h] :
    ValSoundW S H (kernel_row% "ES-CONTAINS-NIL") := by
  row_intro; tel_heads
  kclose [Expr.forallTel, Expr.lamTel, Expr.bvarsFrom, Expr.liftTel, Expr.instTel, Expr.indepTel,
    Expr.substArgs, Expr.substTel, Expr.mentions, List.contains_cons, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, Tel.any_names, Tel.any_decide_eq, List.range'_succ,
    List.getLast?_cons_cons, betaN, Tel.betaN_nil, Tel.betaN_of_tag, stripLams,
    Tel.stripLams_of_tag, headIsConst, Tel.headIsConst_of_tag, Term.tag, Read.name_eqB,
    Function.comp_def, Bool.or_assoc, Prod.ext_iff]

theorem «ES-CONTAINS-CONS» [Term.Heads S h] [Tel.Heads S h] :
    ValSoundW S H (kernel_row% "ES-CONTAINS-CONS") := by
  row_intro; term_heads; tel_heads
  kclose [Expr.forallTel, Expr.lamTel, Expr.bvarsFrom, Expr.liftTel, Expr.instTel, Expr.indepTel,
    Expr.substArgs, Expr.substTel, Expr.mentions, List.contains_cons, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, Tel.any_names, Tel.any_decide_eq, List.range'_succ,
    List.getLast?_cons_cons, betaN, Tel.betaN_nil, Tel.betaN_of_tag, stripLams,
    Tel.stripLams_of_tag, headIsConst, Tel.headIsConst_of_tag, Term.tag, Read.name_eqB,
    Function.comp_def, Bool.or_assoc, Prod.ext_iff]

theorem «ES-CONTAINS-K-T» [Tel.Heads S h] :
    ValSoundW S H (kernel_row% "ES-CONTAINS-K-T") := by
  row_intro; tel_heads
  kclose [Expr.forallTel, Expr.lamTel, Expr.bvarsFrom, Expr.liftTel, Expr.instTel, Expr.indepTel,
    Expr.substArgs, Expr.substTel, Expr.mentions, List.contains_cons, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, Tel.any_names, Tel.any_decide_eq, List.range'_succ,
    List.getLast?_cons_cons, betaN, Tel.betaN_nil, Tel.betaN_of_tag, stripLams,
    Tel.stripLams_of_tag, headIsConst, Tel.headIsConst_of_tag, Term.tag, Read.name_eqB,
    Function.comp_def, Bool.or_assoc, Prod.ext_iff]

theorem «ES-CONTAINS-K-F» [Tel.Heads S h] :
    ValSoundW S H (kernel_row% "ES-CONTAINS-K-F") := by
  row_intro; tel_heads
  kclose [Expr.forallTel, Expr.lamTel, Expr.bvarsFrom, Expr.liftTel, Expr.instTel, Expr.indepTel,
    Expr.substArgs, Expr.substTel, Expr.mentions, List.contains_cons, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, Tel.any_names, Tel.any_decide_eq, List.range'_succ,
    List.getLast?_cons_cons, betaN, Tel.betaN_nil, Tel.betaN_of_tag, stripLams,
    Tel.stripLams_of_tag, headIsConst, Tel.headIsConst_of_tag, Term.tag, Read.name_eqB,
    Function.comp_def, Bool.or_assoc, Prod.ext_iff]

theorem «E-MENTIONS-BVAR» [Tel.Heads S h] :
    ValSoundW S H (kernel_row% "E-MENTIONS-BVAR") := by
  row_intro; tel_heads
  kclose [Expr.forallTel, Expr.lamTel, Expr.bvarsFrom, Expr.liftTel, Expr.instTel, Expr.indepTel,
    Expr.substArgs, Expr.substTel, Expr.mentions, List.contains_cons, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, Tel.any_names, Tel.any_decide_eq, List.range'_succ,
    List.getLast?_cons_cons, betaN, Tel.betaN_nil, Tel.betaN_of_tag, stripLams,
    Tel.stripLams_of_tag, headIsConst, Tel.headIsConst_of_tag, Term.tag, Read.name_eqB,
    Function.comp_def, Bool.or_assoc, Prod.ext_iff]

theorem «E-MENTIONS-SORT» [Tel.Heads S h] :
    ValSoundW S H (kernel_row% "E-MENTIONS-SORT") := by
  row_intro; tel_heads
  kclose [Expr.forallTel, Expr.lamTel, Expr.bvarsFrom, Expr.liftTel, Expr.instTel, Expr.indepTel,
    Expr.substArgs, Expr.substTel, Expr.mentions, List.contains_cons, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, Tel.any_names, Tel.any_decide_eq, List.range'_succ,
    List.getLast?_cons_cons, betaN, Tel.betaN_nil, Tel.betaN_of_tag, stripLams,
    Tel.stripLams_of_tag, headIsConst, Tel.headIsConst_of_tag, Term.tag, Read.name_eqB,
    Function.comp_def, Bool.or_assoc, Prod.ext_iff]

theorem «E-MENTIONS-CONST» [Prim.Heads S] [Tel.Heads S h] :
    ValSoundW S H (kernel_row% "E-MENTIONS-CONST") := by
  row_intro; prim_heads; tel_heads
  kclose [Expr.forallTel, Expr.lamTel, Expr.bvarsFrom, Expr.liftTel, Expr.instTel, Expr.indepTel,
    Expr.substArgs, Expr.substTel, Expr.mentions, List.contains_cons, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, Tel.any_names, Tel.any_decide_eq, List.range'_succ,
    List.getLast?_cons_cons, betaN, Tel.betaN_nil, Tel.betaN_of_tag, stripLams,
    Tel.stripLams_of_tag, headIsConst, Tel.headIsConst_of_tag, Term.tag, Read.name_eqB,
    Function.comp_def, Bool.or_assoc, Prod.ext_iff]

theorem «E-MENTIONS-APP» [Prim.Heads S] [Tel.Heads S h] :
    ValSoundW S H (kernel_row% "E-MENTIONS-APP") := by
  row_intro; prim_heads; tel_heads
  kclose [Expr.forallTel, Expr.lamTel, Expr.bvarsFrom, Expr.liftTel, Expr.instTel, Expr.indepTel,
    Expr.substArgs, Expr.substTel, Expr.mentions, List.contains_cons, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, Tel.any_names, Tel.any_decide_eq, List.range'_succ,
    List.getLast?_cons_cons, betaN, Tel.betaN_nil, Tel.betaN_of_tag, stripLams,
    Tel.stripLams_of_tag, headIsConst, Tel.headIsConst_of_tag, Term.tag, Read.name_eqB,
    Function.comp_def, Bool.or_assoc, Prod.ext_iff]

theorem «E-MENTIONS-LAM» [Prim.Heads S] [Tel.Heads S h] :
    ValSoundW S H (kernel_row% "E-MENTIONS-LAM") := by
  row_intro; prim_heads; tel_heads
  kclose [Expr.forallTel, Expr.lamTel, Expr.bvarsFrom, Expr.liftTel, Expr.instTel, Expr.indepTel,
    Expr.substArgs, Expr.substTel, Expr.mentions, List.contains_cons, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, Tel.any_names, Tel.any_decide_eq, List.range'_succ,
    List.getLast?_cons_cons, betaN, Tel.betaN_nil, Tel.betaN_of_tag, stripLams,
    Tel.stripLams_of_tag, headIsConst, Tel.headIsConst_of_tag, Term.tag, Read.name_eqB,
    Function.comp_def, Bool.or_assoc, Prod.ext_iff]

theorem «E-MENTIONS-PI» [Prim.Heads S] [Tel.Heads S h] :
    ValSoundW S H (kernel_row% "E-MENTIONS-PI") := by
  row_intro; prim_heads; tel_heads
  kclose [Expr.forallTel, Expr.lamTel, Expr.bvarsFrom, Expr.liftTel, Expr.instTel, Expr.indepTel,
    Expr.substArgs, Expr.substTel, Expr.mentions, List.contains_cons, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, Tel.any_names, Tel.any_decide_eq, List.range'_succ,
    List.getLast?_cons_cons, betaN, Tel.betaN_nil, Tel.betaN_of_tag, stripLams,
    Tel.stripLams_of_tag, headIsConst, Tel.headIsConst_of_tag, Term.tag, Read.name_eqB,
    Function.comp_def, Bool.or_assoc, Prod.ext_iff]

theorem «E-MENTIONS-LET» [Prim.Heads S] [Tel.Heads S h] :
    ValSoundW S H (kernel_row% "E-MENTIONS-LET") := by
  row_intro; prim_heads; tel_heads
  kclose [Expr.forallTel, Expr.lamTel, Expr.bvarsFrom, Expr.liftTel, Expr.instTel, Expr.indepTel,
    Expr.substArgs, Expr.substTel, Expr.mentions, List.contains_cons, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, Tel.any_names, Tel.any_decide_eq, List.range'_succ,
    List.getLast?_cons_cons, betaN, Tel.betaN_nil, Tel.betaN_of_tag, stripLams,
    Tel.stripLams_of_tag, headIsConst, Tel.headIsConst_of_tag, Term.tag, Read.name_eqB,
    Function.comp_def, Bool.or_assoc, Prod.ext_iff]

theorem «E-MENTIONS-NAT» [Tel.Heads S h] :
    ValSoundW S H (kernel_row% "E-MENTIONS-NAT") := by
  row_intro; tel_heads
  kclose [Expr.forallTel, Expr.lamTel, Expr.bvarsFrom, Expr.liftTel, Expr.instTel, Expr.indepTel,
    Expr.substArgs, Expr.substTel, Expr.mentions, List.contains_cons, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, Tel.any_names, Tel.any_decide_eq, List.range'_succ,
    List.getLast?_cons_cons, betaN, Tel.betaN_nil, Tel.betaN_of_tag, stripLams,
    Tel.stripLams_of_tag, headIsConst, Tel.headIsConst_of_tag, Term.tag, Read.name_eqB,
    Function.comp_def, Bool.or_assoc, Prod.ext_iff]

theorem «E-MENTIONS-STR» [Tel.Heads S h] :
    ValSoundW S H (kernel_row% "E-MENTIONS-STR") := by
  row_intro; tel_heads
  kclose [Expr.forallTel, Expr.lamTel, Expr.bvarsFrom, Expr.liftTel, Expr.instTel, Expr.indepTel,
    Expr.substArgs, Expr.substTel, Expr.mentions, List.contains_cons, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, Tel.any_names, Tel.any_decide_eq, List.range'_succ,
    List.getLast?_cons_cons, betaN, Tel.betaN_nil, Tel.betaN_of_tag, stripLams,
    Tel.stripLams_of_tag, headIsConst, Tel.headIsConst_of_tag, Term.tag, Read.name_eqB,
    Function.comp_def, Bool.or_assoc, Prod.ext_iff]

theorem «E-MENTIONS-PROJ» [Tel.Heads S h] :
    ValSoundW S H (kernel_row% "E-MENTIONS-PROJ") := by
  row_intro; tel_heads
  kclose [Expr.forallTel, Expr.lamTel, Expr.bvarsFrom, Expr.liftTel, Expr.instTel, Expr.indepTel,
    Expr.substArgs, Expr.substTel, Expr.mentions, List.contains_cons, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, Tel.any_names, Tel.any_decide_eq, List.range'_succ,
    List.getLast?_cons_cons, betaN, Tel.betaN_nil, Tel.betaN_of_tag, stripLams,
    Tel.stripLams_of_tag, headIsConst, Tel.headIsConst_of_tag, Term.tag, Read.name_eqB,
    Function.comp_def, Bool.or_assoc, Prod.ext_iff]

theorem «ES-ANYMENTIONS-NIL» [Tel.Heads S h] :
    ValSoundW S H (kernel_row% "ES-ANYMENTIONS-NIL") := by
  row_intro; tel_heads
  kclose [Expr.forallTel, Expr.lamTel, Expr.bvarsFrom, Expr.liftTel, Expr.instTel, Expr.indepTel,
    Expr.substArgs, Expr.substTel, Expr.mentions, List.contains_cons, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, Tel.any_names, Tel.any_decide_eq, List.range'_succ,
    List.getLast?_cons_cons, betaN, Tel.betaN_nil, Tel.betaN_of_tag, stripLams,
    Tel.stripLams_of_tag, headIsConst, Tel.headIsConst_of_tag, Term.tag, Read.name_eqB,
    Function.comp_def, Bool.or_assoc, Prod.ext_iff]

theorem «ES-ANYMENTIONS-CONS» [Prim.Heads S] [Tel.Heads S h] :
    ValSoundW S H (kernel_row% "ES-ANYMENTIONS-CONS") := by
  row_intro; prim_heads; tel_heads
  kclose [Expr.forallTel, Expr.lamTel, Expr.bvarsFrom, Expr.liftTel, Expr.instTel, Expr.indepTel,
    Expr.substArgs, Expr.substTel, Expr.mentions, List.contains_cons, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, Tel.any_names, Tel.any_decide_eq, List.range'_succ,
    List.getLast?_cons_cons, betaN, Tel.betaN_nil, Tel.betaN_of_tag, stripLams,
    Tel.stripLams_of_tag, headIsConst, Tel.headIsConst_of_tag, Term.tag, Read.name_eqB,
    Function.comp_def, Bool.or_assoc, Prod.ext_iff]

theorem «ES-TOCTX-NIL» [Tel.Heads S h] :
    ValSoundW S H (kernel_row% "ES-TOCTX-NIL") := by
  row_intro; tel_heads
  kclose [Expr.forallTel, Expr.lamTel, Expr.bvarsFrom, Expr.liftTel, Expr.instTel, Expr.indepTel,
    Expr.substArgs, Expr.substTel, Expr.mentions, List.contains_cons, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, Tel.any_names, Tel.any_decide_eq, List.range'_succ,
    List.getLast?_cons_cons, betaN, Tel.betaN_nil, Tel.betaN_of_tag, stripLams,
    Tel.stripLams_of_tag, headIsConst, Tel.headIsConst_of_tag, Term.tag, Read.name_eqB,
    Function.comp_def, Bool.or_assoc, Prod.ext_iff]

theorem «ES-TOCTX-CONS» [Tel.Heads S h] :
    ValSoundW S H (kernel_row% "ES-TOCTX-CONS") := by
  row_intro; tel_heads
  kclose [Expr.forallTel, Expr.lamTel, Expr.bvarsFrom, Expr.liftTel, Expr.instTel, Expr.indepTel,
    Expr.substArgs, Expr.substTel, Expr.mentions, List.contains_cons, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, Tel.any_names, Tel.any_decide_eq, List.range'_succ,
    List.getLast?_cons_cons, betaN, Tel.betaN_nil, Tel.betaN_of_tag, stripLams,
    Tel.stripLams_of_tag, headIsConst, Tel.headIsConst_of_tag, Term.tag, Read.name_eqB,
    Function.comp_def, Bool.or_assoc, Prod.ext_iff]

theorem «ES-REV-NIL» [Tel.Heads S h] :
    ValSoundW S H (kernel_row% "ES-REV-NIL") := by
  row_intro; tel_heads
  kclose [Expr.forallTel, Expr.lamTel, Expr.bvarsFrom, Expr.liftTel, Expr.instTel, Expr.indepTel,
    Expr.substArgs, Expr.substTel, Expr.mentions, List.contains_cons, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, Tel.any_names, Tel.any_decide_eq, List.range'_succ,
    List.getLast?_cons_cons, betaN, Tel.betaN_nil, Tel.betaN_of_tag, stripLams,
    Tel.stripLams_of_tag, headIsConst, Tel.headIsConst_of_tag, Term.tag, Read.name_eqB,
    Function.comp_def, Bool.or_assoc, Prod.ext_iff]

theorem «ES-REV-CONS» [Tel.Heads S h] :
    ValSoundW S H (kernel_row% "ES-REV-CONS") := by
  row_intro; tel_heads
  kclose [Expr.forallTel, Expr.lamTel, Expr.bvarsFrom, Expr.liftTel, Expr.instTel, Expr.indepTel,
    Expr.substArgs, Expr.substTel, Expr.mentions, List.contains_cons, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, Tel.any_names, Tel.any_decide_eq, List.range'_succ,
    List.getLast?_cons_cons, betaN, Tel.betaN_nil, Tel.betaN_of_tag, stripLams,
    Tel.stripLams_of_tag, headIsConst, Tel.headIsConst_of_tag, Term.tag, Read.name_eqB,
    Function.comp_def, Bool.or_assoc, Prod.ext_iff]

end Rows

end Mettapedia.Languages.Lean.KernelModule
