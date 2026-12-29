module

public import Mettapedia.OSLF.Syntax.BalancedQuotient
public import Mettapedia.OSLF.Syntax.RhoPayloadPresentation

/-!
# Balance controls

The ordinary test decides the existing parallel AC and reflective
presentations, including the latter's nonempty metavariable declaration.
For higher-order equations an argument permutation may fail balance even
when every written variable occurs exactly once on each side.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.Occurrences.Controls

open Structural

theorem ac : Balanced acE := (check_plain acE).mp (by decide +kernel)

theorem ac_holes {Γ : Ctx psig} {c s : SrtP} {K L : Term psig (c :: Γ) s}
    (eq : EqClosure acE K L) : holeCountQ ac (Quotient.mk _ K) = holeCount L :=
  ac.holes eq

/-- AC, the parallel unit and quote/drop cancellation use all variables equally. -/
theorem rho : Balanced RhoPayloadPresentation.equations :=
  (check_exact (E := RhoPayloadPresentation.equations) (b := true) (by decide +kernel)).mpr rfl

open Duplication in
theorem dup_fails : check? dupE = some false ∧ ¬ Balanced dupE := by
  refine ⟨by decide +kernel,fun h => ?_⟩
  have wrong := h.holes hole1_eq_hole2
  rw [holeCount_hole1,holeCount_hole2] at wrong
  contradiction

open Duplication in
/-- Even the predicate "one occurrence" fails to descend here. -/
theorem no_linear_predicate :
    ¬ ∃ p : TermQ dupE [Srt2.tm] Srt2.tm → Prop, ∀ K : Term dsig [Srt2.tm] Srt2.tm,
      p (Quotient.mk _ K) ↔ holeCount K = 1 := by
  rintro ⟨p,spec⟩
  have same : (Quotient.mk (eqSetoid dupE _ _) hole1) = Quotient.mk _ hole2 :=
    Quotient.sound hole1_eq_hole2
  have holds := (spec _).mpr holeCount_hole1
  rw [same] at holds
  have wrong := (spec _).mp holds
  rw [holeCount_hole2] at wrong
  contradiction

namespace Projection

abbrev schema : List (MetaArity psig) := [([.pr,.pr],.pr)]
abbrev extension := withMetas psig schema
abbrev scope : Ctx psig := [.pr,.pr]

def call (x y : Var scope SrtP.pr) : Term extension scope .pr :=
  .op (.inr (.mk ⟨0,by decide⟩)) (.cons (.var x) (.cons (.var y) .nil))

def a := call .zero (.succ .zero)
def b := call (.succ .zero) .zero

def swap : EqAxiom psig schema := ⟨scope,.pr,a,b⟩

def projection : ContextualAssignment psig schema []
  | ⟨0,_⟩ => .var .zero
  | ⟨n+1,h⟩ => absurd h (by simp [schema])

/-- The assigned body projects the first parameter. A raw syntax
comparison misses this dependency. -/
theorem argument_swap :
    rawBalanced [swap] = true ∧ check? [swap] = none ∧ ¬ Balanced [swap] := by
  refine ⟨by decide +kernel,by decide +kernel,fun h => ?_⟩
  have same := h ⟨0,by decide⟩ projection
  have wrong : 1 = (0 : ℕ) := congrFun (congrFun same SrtP.pr) .zero
  contradiction

def parallel (l r : Term extension scope .pr) : Term extension scope .pr :=
  .op (.inl .par) (.cons l (.cons r .nil))

def commute : EqAxiom psig schema := ⟨scope,.pr,parallel a b,parallel b a⟩

/-- Moving whole applications preserves balance for every possible open
body, even one that duplicates, erases or introduces ambient variables. -/
theorem applications : Balanced [commute] := by
  intro i Θ body
  have only : i = ⟨0,by decide⟩ := Subsingleton.elim (α := Fin 1) _ _
  subst i
  change profile (separated body (parallel a b)) = profile (separated body (parallel b a))
  funext c x
  simp only [profile,separated,parallel,ContextualAssignment.instantiate,
    ContextualAssignment.instantiateArgs,countVar,countVarArgs,Nat.add_zero]
  exact Nat.add_comm ..

end Projection
end Mettapedia.OSLF.Binding.Occurrences.Controls
