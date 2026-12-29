module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProjectionUniverses
public import Mettapedia.Languages.Lean.Spec.ProjectionSupport

/-!
# Reading universe stability from the declarations

The test reads the declared constructor telescope, before any
parameters are supplied. It looks at the final sort of a written
family arity and the actual dependencies of earlier fields. For an
arity given by conversion the test still accepts independent fields.
The test gives a sufficient criterion for level substitution. It is
not the admission test for a declaration.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Lean4Lean (VLevel)
open _root_.Lean (Name)
open ProjectionDependence (depends)

namespace ProjectionUniverses

def fixed (l : VLevel) := ProjectionSupport.allowed .zero l || levelNeverZero l

def independent (np nf : Nat) (T : Expr) :=
  (List.range (nf-1)).all fun k => !(depends (np+k) T)

def bySort (k : Nat) (ty : Expr) := (ty.arity? k).any fun head => fixed head.2

def byFields (ctor : Name) : ConstInfo → Bool
  | .ctorInfo n _ T _ _ np nf _ => n == ctor && independent np nf T
  | _ => false

def accepts (cs : List ConstInfo) : ConstInfo → Bool
  | .inductInfo _ _ T np ni _ _ [ctor] _ _ _ => bySort (np+ni) T || cs.any (byFields ctor)
  | _ => true

def check (cs : List ConstInfo) := cs.all fun c => accepts cs c.hideProof

theorem fixed_iff (l : VLevel) : fixed l = true ↔ Fixed l := by
  rw [fixed,Bool.or_eq_true,ProjectionSupport.allowed_iff,levelNeverZero_iff,Fixed]
  refine or_congr ?_ Iff.rfl
  rw [VLevel.equiv_def]
  exact ⟨fun h ρ => h ρ rfl,fun h ρ _ => h ρ⟩

theorem independent_iff (np nf : Nat) (T : Expr) : independent np nf T = true ↔ Independent np nf T := by
  simp only [independent,List.all_eq_true,List.mem_range,Bool.not_eq_true',Independent]
  constructor
  · intro test k lo hi
    have same := test (k-np) (by omega)
    rwa [Nat.add_sub_of_le lo] at same
  · exact fun h k hi => h _ (by omega) (by omega)

theorem bySort_iff (n : Nat) (T : Expr) :
    bySort n T = true ↔ ∃ Δ l, T.arity? n = some (Δ,l) ∧ Fixed l := by
  cases eq : T.arity? n with
  | none => simp [bySort,eq]
  | some v => cases v; simp [bySort,eq,fixed_iff,and_assoc]

theorem bySort_sound {T : Expr} {n U : Nat} {Δ : List Expr} {l : VLevel}
    (checked : bySort n T = true) (arity : T.ArityForm U n Δ l) : Fixed l := by
  obtain ⟨ds,m,read,ok⟩ := (bySort_iff _ _).mp checked
  rw [arity.eq_of_written (by rw [read]; rfl), Expr.arity?_literal arity.length] at read
  cases read
  exact ok

theorem byFields_iff (cs : List ConstInfo) (ctor : Name) :
    cs.any (byFields ctor) = true ↔
      ∃ U T tn i np nf risk,
        ConstInfo.ctorInfo ctor U T tn i np nf risk ∈ cs ∧ Independent np nf T := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨c,mem,read⟩
    cases c with
    | ctorInfo =>
      obtain ⟨name,ok⟩ := Bool.and_eq_true_iff.mp read
      obtain rfl := eq_of_beq name
      exact ⟨_,_,_,_,_,_,_,mem,(independent_iff ..).mp ok⟩
    | _ => cases read
  · rintro ⟨_,_,_,_,_,_,_,mem,ok⟩
    exact ⟨_,mem,Bool.and_eq_true_iff.mpr ⟨beq_self_eq_true _,(independent_iff ..).mpr ok⟩⟩

end ProjectionUniverses
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
