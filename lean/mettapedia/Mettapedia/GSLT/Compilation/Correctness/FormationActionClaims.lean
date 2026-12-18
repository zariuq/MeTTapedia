module

public import Mettapedia.GSLT.Compilation.Correctness.FormationActionContexts

/-!
# Transport depends only on the tested inequalities
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FormationLaws

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Judgments (Declaration Inference Call Blocks)

namespace Transport

open Mettapedia.GSLT.LanguageDef (LanguageDefSymbolMap mapPattern mapTypeExpr mapTypeContext)

open Judgments.Meaning (Condition conditions conditionsList names Assign)

variable (s t : LanguageDefSymbolMap)

def test (c : Condition) : Condition :=
  ⟨mapTypeContext s c.scope,c.claim,mapTypeExpr s c.input,mapTypeExpr s c.output,
    mapPattern s c.left,mapPattern s c.right⟩

mutual
theorem test_one (Γ : Context) (p : Judgments.Premise) :
    conditions (mapTypeContext s Γ) (premise s p) =
      (conditions Γ p).map (test s) := by
  cases p with
  | call => rw [premise,conditions,conditions]; rfl
  | fresh x A ps => rw [premise,conditions,conditions]; exact test_all ((x,A) :: Γ) ps
  | assuming h ps => rw [premise,conditions,conditions]; exact test_all Γ ps
  | proving => rw [premise,conditions,conditions]; rfl
termination_by sizeOf p

theorem test_all (Γ : Context) (ps : List Judgments.Premise) :
    conditionsList (mapTypeContext s Γ) (ps.map (premise s)) =
      (conditionsList Γ ps).map (test s) := by
  cases ps with
  | nil => rfl
  | cons p ps =>
    rw [List.map_cons,conditionsList,conditionsList,test_one Γ p,test_all Γ ps,List.map_append]
termination_by sizeOf ps
end

abbrev checks (r : Inference) := conditionsList [] r.premises

theorem tests (r : Inference) : checks (inference s r) = (checks r).map (test s) :=
  test_all s [] r.premises

def operands (a : Assign Pattern) (c : Condition) : Option (Pattern × Pattern) := do
  let x ← Patterns.read c.input (names c.scope) a c.left
  let y ← Patterns.read c.output (names c.scope) a c.right
  return (x,y)

/-- Which negative tests must be preserved is a property of the
assignment at this occurrence, including the scope of each test. -/
def permits (a : Assign Pattern) (c : Condition) : Bool :=
  if c.claim = .apart then
    ((operands a c).map fun v => apart s (names c.scope).length v.1 v.2).getD false
  else true

def allowed (a : Assign Pattern) (r : Inference) := (checks r).all (permits s a)

theorem operands_map (ok : Operations s) (a : Assign Pattern) (c : Condition) :
    operands (assignment s a) (test s c) =
      (operands a c).map (Prod.map (mapPattern s) (mapPattern s)) := by
  unfold operands
  simp only [test,same_names,read s ok]
  cases Patterns.read c.input (names c.scope) a c.left <;>
    cases Patterns.read c.output (names c.scope) a c.right <;> rfl

theorem permits_comp (ok : Operations s) (a : Assign Pattern) (c : Condition) :
    permits (s.comp t) a c ↔ permits s a c ∧ permits t (assignment s a) (test s c) := by
  unfold permits
  rw [operands_map s ok]
  simp only [test,same_names]
  split
  · cases h : operands a c with
    | none => simp
    | some v => exact apart_comp ..
  · simp

theorem allowed_comp (ok : Operations s) (a : Assign Pattern) (r : Inference) :
    allowed (s.comp t) a r ↔
      allowed s a r ∧ allowed t (assignment s a) (inference s r) := by
  simp only [allowed,tests,List.all_eq_true,List.forall_mem_map,permits_comp s t ok]
  exact ⟨fun h => ⟨fun c m => (h c m).1,fun c m => (h c m).2⟩,
    fun h c m => ⟨h.1 c m,h.2 c m⟩⟩

def Satisfied (P : Stage) (a : Assign Pattern) (c : Condition) :=
  ∃ x y, P.model.read c.input (names c.scope) a c.left = some x ∧
    P.model.read c.output (names c.scope) a c.right = some y ∧
    P.model.claim c.claim c.input c.output x y (names c.scope).length

namespace Arrow

variable {P Q : Stage} (f : Arrow P Q) {a : Assign Pattern} {c : Condition}

theorem preserved (used : Satisfied P a c) :
    Satisfied Q (assignment f.symbols a) (test f.symbols c) ↔ permits f.symbols a c := by
  obtain ⟨x,y,hx,hy,legal⟩ := used
  change Patterns.read c.input (names c.scope) a c.left = some x at hx
  change Patterns.read c.output (names c.scope) a c.right = some y at hy
  have operands_ok : operands a c = some (x,y) := by rw [operands,hx,hy]; rfl
  have can : permits f.symbols a c ↔
      (c.claim = .apart → apart f.symbols (names c.scope).length x y) := by
    unfold permits
    rw [operands_ok]
    by_cases h : c.claim = .apart
    · simp [h]
      rfl
    · simp [h]
  rw [can,← f.condition legal]
  unfold Satisfied
  simp only [test,same_names]
  have first := (read _ f.operations c.input (names c.scope) a c.left).trans
    (congrArg (Option.map f.term) hx)
  have last := (read _ f.operations c.output (names c.scope) a c.right).trans
    (congrArg (Option.map f.term) hy)
  constructor
  · rintro ⟨u,v,hu,hv,ok⟩
    cases Option.some.inj (hu.symm.trans first)
    cases Option.some.inj (hv.symm.trans last)
    exact ok
  · intro ok
    exact ⟨_,_,first,last,ok⟩

theorem checked_iff {r : Inference} (known : ∀ c ∈ checks r, Satisfied P a c) :
    (∀ c ∈ checks (inference f.symbols r), Satisfied Q (assignment f.symbols a) c) ↔
      allowed f.symbols a r := by
  rw [tests,List.forall_mem_map,allowed,List.all_eq_true]
  exact forall_congr' fun c => forall_congr' fun mem => f.preserved (known c mem)

#print axioms tests
#print axioms allowed_comp
#print axioms checked_iff

end Arrow

end Transport

end Mettapedia.GSLT.Compilation.Correctness.FormationLaws
