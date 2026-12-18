module

public import Mettapedia.GSLT.LanguageDef.ParametricSignature

/-!
# Changing a sort signature under a telescope

A map of sort constructors acts on the heads of a sort expression.
Its variables are in a different context, even when a new global name
coincides with the spelling of a bound variable.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Parametric

namespace SortExpr

variable {V W : Type}

mutual
def renameHeads (ρ : String → String) : SortExpr V → SortExpr V
  | .param x => .param x
  | .con c args => .con (ρ c) (renameArguments ρ args)
  | .arrow a b => .arrow (renameHeads ρ a) (renameHeads ρ b)
  | .collection k a => .collection k (renameHeads ρ a)
  | .multiBinder a => .multiBinder (renameHeads ρ a)
termination_by structural s => s

def renameArguments (ρ : String → String) : List (SortExpr V) → List (SortExpr V)
  | [] => []
  | t :: ts => renameHeads ρ t :: renameArguments ρ ts
termination_by structural ts => ts
end

@[simp] theorem renameArguments_eq (ρ : String → String) (ts : List (SortExpr V)) :
    renameArguments ρ ts = ts.map (renameHeads ρ) := by
  induction ts <;> simp_all [renameArguments]

theorem composed (ρ τ : String → String) (s : SortExpr V) :
    (s.renameHeads ρ).renameHeads τ = s.renameHeads (τ ∘ ρ) := by
  induction s using structuralCases with
  | constructorCase c args ih =>
    simp only [renameHeads,renameArguments_eq, List.map_map,con.injEq,Function.comp_apply,true_and]
    exact List.map_congr_left ih
  | _ => simp_all [renameHeads]

theorem rename_subst (ρ : String → String) (σ : V → SortExpr W) (s : SortExpr V) :
    (s.subst σ).renameHeads ρ = (s.renameHeads ρ).subst (fun x => (σ x).renameHeads ρ) := by
  induction s using structuralCases with
  | constructorCase c args ih =>
    simp only [subst,renameHeads,renameArguments_eq,substArgs_map,List.map_map,con.injEq,true_and]
    exact List.map_congr_left ih
  | _ => simp_all [subst,renameHeads]

end SortExpr

structure SortMap (H K : Sorts) where
  name : String → String
  image : ∀ c n, H c = some n → K (name c) = some n

namespace SortMap

variable {H K L : Sorts} {V W : Type}

theorem formed (ρ : SortMap H K) {s : SortExpr V} (env : V → Bool) (ok : s.formed H env) :
    (s.renameHeads ρ.name).formed K env := by
  induction s using SortExpr.structuralCases with
  | constructorCase c args ih =>
    simp only [SortExpr.formed,SortExpr.formedArgs_all,Bool.and_eq_true,beq_iff_eq,
      List.all_eq_true] at ok
    simp only [SortExpr.renameHeads,SortExpr.renameArguments_eq,SortExpr.formed,SortExpr.formedArgs_all,
      Bool.and_eq_true,beq_iff_eq,List.length_map,List.all_eq_true,List.forall_mem_map]
    exact ⟨ρ.image _ _ ok.1,fun t present => ih t present (ok.2 t present)⟩
  | _ => simp_all [SortExpr.renameHeads,SortExpr.formed]

def act (ρ : SortMap H K) (s : Ty H V) : Ty K V :=
  ⟨s.expr.renameHeads ρ.name,ρ.formed _ s.valid⟩

def thenMap (ρ : SortMap H K) (τ : SortMap K L) : SortMap H L :=
  ⟨τ.name ∘ ρ.name,fun c n present => τ.image _ _ (ρ.image c n present)⟩

theorem composition (ρ : SortMap H K) (τ : SortMap K L) (s : Ty H V) :
    τ.act (ρ.act s) = (ρ.thenMap τ).act s :=
  Ty.ext (SortExpr.composed _ _ _)

theorem substitute (ρ : SortMap H K) (σ : V → Ty H W) (s : Ty H V) :
    ρ.act (s.subst σ) = (ρ.act s).subst (fun x => ρ.act (σ x)) :=
  Ty.ext (SortExpr.rename_subst _ _ _)

theorem parameter (ρ : SortMap H K) (x : V) :
    ρ.act (Ty.param x) = Ty.param x :=
  Ty.ext rfl

theorem application (ρ : SortMap H K) (c : String) (args : List (Ty H V))
    (ok : H c = some args.length) :
    ρ.act (Ty.con c args ok) =
      Ty.con (ρ.name c) (args.map ρ.act) (by rw [List.length_map]; exact ρ.image _ _ ok) := by
  apply Ty.ext
  simp [act,Ty.con,SortExpr.renameHeads,List.map_map,Function.comp_def]

#print axioms substitute
#print axioms composition

end SortMap
end Mettapedia.GSLT.LanguageDef.Parametric
