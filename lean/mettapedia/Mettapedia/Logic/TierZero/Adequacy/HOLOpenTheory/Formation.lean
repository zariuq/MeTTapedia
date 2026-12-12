module

public import Mettapedia.Logic.TierZero.Adequacy.HOLEnc
public import Mettapedia.Logic.TierZero.LogicalFramework.Render
import all Init.Data.Repr

/-! Article formation uses the constructor name as an operand of the rule. A
finite reader installs one type-formation schema for each argument count it
supports. Constants carry their complete instance type at every occurrence. -/


@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOL
open Mettapedia.Logic.TierZero.LogicalFramework
open Mettapedia.Languages.OpenTheory

def articleTypeOpRule (arity : Nat) : Rule :=
  let args := (List.range arity).map fun i => pv (i+1)
  ⟨arity+1, [.given (pv 0), .atomKind (pv 0) stringK] ++ args.map (fun p => .judg (tyJ p)),
    tyJ (pex (psym "hol:tyapp" :: pv 0 :: args))⟩

def articleConstRule : Rule :=
  ⟨2, [.given (pv 0), .atomKind (pv 0) stringK, .judg (tyJ (pv 1))],
    tmJ (pex [psym "hol:const", pv 0, pv 1]) (pv 1)⟩

def openTheoryRules (maxArity : Nat := 4) : List (String × Rule) :=
  ((List.range (maxArity+1)).map fun n => (s!"ot:typeop.{n}", articleTypeOpRule n)) ++
    [("ot:const", articleConstRule)]

abbrev articleEnv (maxArity : Nat := 4) : Env String := envOf (holRules ++ openTheoryRules maxArity)

def renderOpenTheoryRules (maxArity : Nat := 4) : List String :=
  (openTheoryRules maxArity).map fun (name, rule) => s!"!(t0:send-admission {rule.render name})"

theorem installed_arities (maxArity : Nat) :
    (openTheoryRules maxArity).map Prod.fst =
      (List.range (maxArity+1)).map (fun n => s!"ot:typeop.{n}") ++ ["ot:const"] := by
  simp [openTheoryRules,List.map_map,Function.comp_def]

theorem article_rules_determined : EnvDetermined (articleEnv 4) := by
  apply envOf_determined
  decide

theorem arity_five_missing : (articleEnv 4 "ot:typeop.5").isNone = true := by decide
theorem arity_five_installed : (articleEnv 5 "ot:typeop.5").isSome = true := by decide

end Mettapedia.Logic.TierZero.Adequacy.HOL

/-! Article formation as actual LogicalFramework instances, for every schema arity.
An unrestricted article can collect the arities it uses before installing the
family, including occurrences in annotations and in cited substitution maps. -/
namespace Mettapedia.Logic.TierZero.Adequacy.HOL
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Sources
open Mettapedia.Logic.TierZero.LogicalFramework
open Mettapedia.Languages.OpenTheory

private theorem typePat_inst {p : Pat} {t : Tm} {σ : Subst Nat Tm}
    (h : p.inst σ = some t) : (tyJ p).inst σ = some (jd "hol.ty" [t]) := by
  simp [tyJ,pjd,pex,jd,ex,pflds,flds,psym,sym,TreePat.inst,TreePatFields.inst,h]

private theorem fields_inst {ps : List Pat} {ts : List Tm} {σ : Subst Nat Tm}
    (h : List.Forall₂ (fun p t => p.inst σ = some t) ps ts) :
    (pflds ps).inst σ = some (flds ts) := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp [pflds,flds,TreePatFields.inst,h,ih]

private theorem consumeTypes (fr : Frame) {σ : Subst Nat Tm} {ps : List Pat} {ts : List Tm}
    (h : List.Forall₂ (fun p t => p.inst σ = some t) ps ts) :
    instKinds fr σ ((ps.map (fun p => Premise.judg (tyJ p))).map Premise.kind) =
      some (ts.map fun t => jd "hol.ty" [t]) := by
  induction h with
  | nil => rfl
  | cons hp _ ih => simp only [List.map_cons,Premise.kind,instKinds,typePat_inst hp,ih]

private theorem formals_inst (name : String) (ts : List Tm) :
    List.Forall₂ (fun p t => TreePat.inst (V := Nat) (substOf (str name :: ts)) p = some t)
      ((List.range ts.length).map fun i => pv (i+1)) ts := by
  apply List.forall₂_of_length_eq_of_get (by simp)
  intro i hi hj
  simp [pv,TreePat.inst,substOf,List.get_eq_getElem,List.getElem?_eq_getElem hj]

theorem articleTypeOp_instance (fr : Frame) (name : String) (ts : List Tm) :
    (articleTypeOpRule ts.length).instance fr (str name :: ts) =
      some (givenTm (str name) :: ts.map (fun t => jd "hol.ty" [t]),
        jd "hol.ty" [tyappT name ts]) := by
  let ps := (List.range ts.length).map fun i => pv (i+1)
  let σ := substOf (str name :: ts)
  have matched : List.Forall₂ (fun p t => p.inst σ = some t) ps ts := formals_inst name ts
  have nameOK : atomKindOk (str name) (sym "string") = true := by
    simp [atomKindOk,isStrAtom,str,sym]
  have result : (pex (psym "hol:tyapp" :: pv 0 :: ps)).inst σ = some (tyappT name ts) := by
    simp [pex,tyappT,ex,psym,pv,pflds,flds,sym,TreePat.inst,TreePatFields.inst,σ,substOf,
      show (pflds ps).inst σ = some (flds ts) from fields_inst matched]
  have rd := consumeTypes fr matched
  change (if (str name :: ts).length = ts.length + 1 then _ else _) = _
  rw [ite_eq_left (show (str name :: ts).length = ts.length + 1 from rfl)]
  change (match (match (givenPat (pv 0)).inst σ, (if atomKindOk (str name) (sym "string") then
      instKinds fr σ ((ps.map (fun p => Premise.judg (tyJ p))).map Premise.kind) else none) with
    | some t, some ys => some (t::ys) | _,_ => none), (tyJ _).inst σ with
    | some ys, some t => some (ys,t) | _,_ => none) = _
  rw [nameOK,ite_eq_left rfl,rd,typePat_inst result]
  rfl

theorem articleConst_instance (fr : Frame) (name : String) (type : Tm) :
    articleConstRule.instance fr [str name,type] =
      some ([givenTm (str name),jd "hol.ty" [type]],jd "hol.tm" [constT name type,type]) := by
  rfl

end Mettapedia.Logic.TierZero.Adequacy.HOL
