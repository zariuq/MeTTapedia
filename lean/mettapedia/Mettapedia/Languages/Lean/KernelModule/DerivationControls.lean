module

public import Mettapedia.Languages.Lean.KernelModule.Verdict
meta import Mettapedia.Languages.Lean.KernelModule.Source

/-! # Closed examples from the source rules -/

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Check

namespace Mettapedia.Languages.Lean.KernelModule.Controls

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge

abbrev T := FTerm (Fin rows.length)
abbrev Der := Derives (rowRule rows) (∅ : Facts)
def atom (s : String) : T := mkApp s []
def args (ts : List T) : FSubst (Fin rows.length) :=
  fun i => ts[i]?.getD (atom "unit.mk")

/-- Resolve names at elaboration. Each derivation checks the rule at the
resulting index, including its premises and right-hand side. -/
elab "kernel_site% " label:str : term => do
  let some i := rows.findIdx? (·.name == label.getString)
    | throwError "unknown kernel rule {label}"
  return _root_.Lean.mkNatLit i

/-- Check the chosen position in the full source once. Conversion to
a module rule and substitution then reduce on the selected row alone. -/
theorem instance_at (site : Fin rows.length) (xs : List T)
    (src : Mettapedia.OSLF.MeTTaIL.Syntax.RewriteRule)
    (hsrc : rows.get site = src)
    (rule : FModuleRule (Fin rows.length))
    (found : (rewriteRuleToModuleRule? src).getD fallbackRule = rule) :
    (∀ p ∈ rule.premises, Holds (rowRule rows) (∅ : Facts) (args xs) p) →
      Der ((args xs).applyTerm rule.lhs) ((args xs).applyTerm rule.rhs) := by
  have hrow : rowRule rows site = rule := by
    rw [rowRule, hsrc, found]
  subst hrow
  exact fun holds => derives_iff.mpr ⟨site, args xs, rfl, rfl, holds⟩

def unary : ℕ → T
  | 0 => atom "nat.z"
  | n+1 => mkApp "nat.s" [unary n]

scoped macro "use_kernel_row " label:str xs:term:max rule:term:max : tactic =>
  `(tactic| (
    have selected := instance_at ⟨kernel_site% $label, by rw [rows_length]; decide⟩ $xs
      (kernel_row% $label) (by decide +kernel) $rule rfl
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,true_implies,
      Holds,unary,atom,applyTerm_mkApp,List.map_cons,List.map_nil] at selected
    apply selected))

private theorem nat_cmp_same (n : ℕ) :
    Der (mkApp "nat.cmp" [unary n, unary n]) (atom "cmp.eq") := by
  induction n with
  | zero =>
    use_kernel_row "NAT-CMP-ZZ" [] ⟨mkApp "nat.cmp" [atom "nat.z", atom "nat.z"], [], atom "cmp.eq"⟩
  | succ n ih =>
    use_kernel_row "NAT-CMP-SS" [unary n, unary n, atom "cmp.eq"]
      ⟨mkApp "nat.cmp" [mkApp "nat.s" [.var 0], mkApp "nat.s" [.var 1]],
       [.call (mkApp "nat.cmp" [.var 0, .var 1]) (.var 2)], .var 2⟩
    exact ih

theorem nat_eq_same (n : ℕ) :
    Der (mkApp "nat.eq" [unary n, unary n]) (atom "bool.t") := by
  use_kernel_row "NAT-EQ-EQ" [unary n, unary n]
    ⟨mkApp "nat.eq" [.var 0, .var 1],
     [.call (mkApp "nat.cmp" [.var 0, .var 1]) (atom "cmp.eq")], atom "bool.t"⟩
  exact nat_cmp_same n

theorem exhausted (k t : T) :
    Der (mkApp "chk.run" [k,atom "num.zero",t]) (atom "res.out") := by
  refine derives_iff.mpr ⟨⟨kernel_site% "RUN-0", by rw [rows_length]; decide⟩,
    args [k,t], ?_, ?_, ?_⟩
  · change _ = (args [k,t]).applyTerm
      (mkApp "chk.run" [.var 0, mkApp "num.zero" [], .var 1])
    simp only [applyTerm_mkApp, List.map_cons, List.map_nil]
    rfl
  · change _ = (args [k,t]).applyTerm (mkApp "res.out" [])
    rw [applyTerm_mkApp]
    rfl
  · intro p hp; change p ∈ ([] : List (FPremise _)) at hp; cases hp

theorem emptyMutual (x pg p e l a f u s : T) :
    Der (mkApp "decl.check" [x, pg, p, e, l, a, f, mkApp "d.mutual" [u,s,atom "defs.nil"]])
        (atom "bool.f") := by
  refine derives_iff.mpr ⟨⟨kernel_site% "DECL-MUTUAL-NIL", by rw [rows_length]; decide⟩,
    args [x,pg,p,e,l,a,f,u,s], ?_, ?_, ?_⟩
  · change _ = (args [x,pg,p,e,l,a,f,u,s]).applyTerm
      (mkApp "decl.check" [.var 0, .var 1, .var 2, .var 3, .var 4, .var 5, .var 6,
        mkApp "d.mutual" [.var 7,.var 8,mkApp "defs.nil" []]])
    simp only [applyTerm_mkApp, List.map_cons, List.map_nil]
    rfl
  · change _ = (args [x,pg,p,e,l,a,f,u,s]).applyTerm (mkApp "bool.f" [])
    rw [applyTerm_mkApp]
    rfl
  · intro p hp; change p ∈ ([] : List (FPremise _)) at hp; cases hp

/-- No host fact is needed to diagnose an empty mutual group. -/
theorem recordsNil (u s : T) :
    Der (mkApp "defs.records" [u,s,atom "defs.nil"]) (atom "cis.nil") := by
  refine derives_iff.mpr ⟨⟨kernel_site% "DEFS-RECORDS-NIL", by rw [rows_length]; decide⟩,
    args [u,s], ?_, ?_, ?_⟩
  · change _ = (args [u,s]).applyTerm (mkApp "defs.records" [.var 0,.var 1,mkApp "defs.nil" []])
    simp only [applyTerm_mkApp, List.map_cons, List.map_nil]
    rfl
  · change _ = (args [u,s]).applyTerm (mkApp "cis.nil" [])
    rw [applyTerm_mkApp]
    rfl
  · intro p hp; change p ∈ ([] : List (FPremise _)) at hp; cases hp

theorem extendNil (e : T) :
    Der (mkApp "env.extendAll" [e,atom "cis.nil"]) e := by
  refine derives_iff.mpr ⟨⟨kernel_site% "ENV-EXTENDALL-NIL", by rw [rows_length]; decide⟩,
    args [e], ?_, rfl, ?_⟩
  · change _ = (args [e]).applyTerm (mkApp "env.extendAll" [.var 0,mkApp "cis.nil" []])
    simp only [applyTerm_mkApp, List.map_cons, List.map_nil]
    rfl
  · intro p hp; change p ∈ ([] : List (FPremise _)) at hp; cases hp

theorem valuesNil (k f : T) :
    Der (mkApp "defs.diagValues" [k,f,atom "defs.nil"]) (atom "dg.side") := by
  refine derives_iff.mpr ⟨⟨kernel_site% "DIAG-DEFS-VALUES-NIL", by rw [rows_length]; decide⟩,
    args [k,f], ?_, ?_, ?_⟩
  · change _ = (args [k,f]).applyTerm (mkApp "defs.diagValues" [.var 0,.var 1,mkApp "defs.nil" []])
    simp only [applyTerm_mkApp, List.map_cons, List.map_nil]
    rfl
  · change _ = (args [k,f]).applyTerm (mkApp "dg.side" [])
    rw [applyTerm_mkApp]
    rfl
  · intro p hp; change p ∈ ([] : List (FPremise _)) at hp; cases hp

abbrev Prem := FPremise (Fin rows.length)

theorem sortsNil (k f : T) :
    Der (mkApp "defs.diagSorts" [k,k,f,atom "defs.nil",atom "defs.nil"]) (atom "dg.side") := by
  let θ := args [k,k,f,atom "defs.nil",atom "dg.side"]
  refine derives_iff.mpr ⟨⟨kernel_site% "DIAG-DEFS-SORTS-NIL", by rw [rows_length]; decide⟩,
    θ, ?_, rfl, ?_⟩
  · change _ = θ.applyTerm (mkApp "defs.diagSorts" [.var 0,.var 1,.var 2,mkApp "defs.nil" [],.var 3])
    simp only [applyTerm_mkApp, List.map_cons, List.map_nil]
    rfl
  · intro p hp
    change p ∈ ([.call (mkApp "defs.diagValues" [.var 1,.var 2,.var 3]) (.var 4)] : List Prem) at hp
    obtain rfl := List.mem_singleton.mp hp
    simp only [Holds, applyTerm_mkApp, List.map_cons, List.map_nil]
    exact valuesNil k f

theorem diagnoseEmpty (x pg e l a f u s : T) :
    Der (mkApp "decl.diagnose" [x,pg,e,l,a,f,mkApp "d.mutual" [u,s,atom "defs.nil"]])
        (atom "dg.side") := by
  let θ := args [x,pg,e,l,a,f,u,s,atom "defs.nil",atom "cis.nil",e,atom "dg.side"]
  refine derives_iff.mpr ⟨⟨kernel_site% "DIAG-MUTUAL", by rw [rows_length]; decide⟩,
    θ, ?_, rfl, ?_⟩
  · change _ = θ.applyTerm (mkApp "decl.diagnose" [.var 0,.var 1,.var 2,.var 3,.var 4,.var 5,
      mkApp "d.mutual" [.var 6,.var 7,.var 8]])
    simp only [applyTerm_mkApp, List.map_cons, List.map_nil]
    rfl
  · intro p hp
    change p ∈ ([
      .call (mkApp "defs.records" [.var 6,.var 7,.var 8]) (.var 9),
      .call (mkApp "env.extendAll" [.var 2,.var 9]) (.var 10),
      .call (mkApp "defs.diagSorts" [
        mkApp "kx" [.var 0,.var 1,.var 2,.var 3,.var 4,.var 6,.var 7],
        mkApp "kx" [.var 0,.var 1,.var 10,.var 3,.var 4,.var 6,.var 7],
        .var 5,.var 8,.var 8]) (.var 11)] : List Prem) at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;>
      simp only [Holds, applyTerm_mkApp, List.map_cons, List.map_nil]
    · exact recordsNil u s
    · exact extendNil e
    · exact sortsNil (mkApp "kx" [x,pg,e,l,a,u,s]) f

def request : Request :=
  ⟨.atom "bool.f", .atom "pg.semEqZero",
    KVal.spine "pol.mk" [.atom "bool.f",.atom "bool.f",.atom "opt.none"],
    .atom "env.host", .atom "eqns.nil", .atom "ops.nil", .atom "num.zero",
    KVal.spine "d.mutual" [.atom "nat.z",.atom "safety.unsafe",.atom "defs.nil"]⟩

def nilBlock := mkApp (L := Fin rows.length) "d.mutual" [atom "nat.z",atom "safety.unsafe",atom "defs.nil"]

theorem empty_report : Request.Reports ∅ request .no := by
  refine Request.Reports.failed (why := .side) (w := .atom "dg.side") ?_ ?_ rfl
  · let p := mkApp (L := Fin rows.length) "pol.mk" [atom "bool.f",atom "bool.f",atom "opt.none"]
    exact ⟨[atom "bool.f",atom "pg.semEqZero",p,atom "env.host",atom "eqns.nil",atom "ops.nil",
      atom "num.zero",nilBlock],atom "bool.f", emptyMutual _ _ _ _ _ _ _ _ _, rfl, rfl⟩
  · exact ⟨[atom "bool.f",atom "pg.semEqZero",atom "env.host",atom "eqns.nil",atom "ops.nil",
      atom "num.zero",nilBlock],atom "dg.side", diagnoseEmpty _ _ _ _ _ _ _ _, rfl, rfl⟩

/-- The searches used no fuel. The refusal is permanent because the block
is empty. No equation or external fact is needed. -/
theorem empty_refused (h : Host) (fuel : ℕ) :
    checkDecl false .semEqZero {} h.env [] [] fuel (.mutualDecl 0 .unsafe []) = false :=
  Request.refusal_final (h := h) (fuel := 0)
    (fun _ hm => by cases hm) (by constructor <;> rfl) empty_report fuel

#print axioms empty_report
#print axioms empty_refused
end Mettapedia.Languages.Lean.KernelModule.Controls
