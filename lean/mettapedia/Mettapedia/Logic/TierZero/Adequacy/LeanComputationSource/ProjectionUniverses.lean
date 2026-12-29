module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProjectionDependence

/-!
# Stability conditions on active record types

Only a constructor with an earlier field on which the later
telescope depends needs a condition on its structure sort. It
suffices for that sort to be always zero or always nonzero. A
single-field record and a record of independent fields need no
condition on the universe of the structure.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open ProjectionDependence (depends)
open Lean4Lean (VLevel)

namespace ProjectionUniverses

def Fixed (l : VLevel) := l ≈ VLevel.zero ∨ l.IsNeverZero

def Independent (nP nF : Nat) (T : Expr) :=
  ∀ k, nP ≤ k → k+1 < nP+nF → depends k T = false

def Stable (t : Theory) :=
  ∀ ⦃tn iu ty np ni nn all ctor recFlag reflFlag risk⦄,
    t.visible.lookup tn = some (.inductInfo tn iu ty np ni nn all [ctor] recFlag reflFlag risk) →
    t.allow Features.projections tn = true →
    ∀ ⦃cu body nf unsafeFlag⦄,
      t.visible.lookup ctor = some (.ctorInfo ctor cu body tn 0 np nf unsafeFlag) →
      ∀ ⦃Δ l⦄, ty.ArityForm iu (np+ni) Δ l → Fixed l ∨ Independent np nf body

variable {t u : Theory} {l w : VLevel} {ls us : List VLevel}
    {np nf i : Nat} {T B : Expr} {ds types domains bodies : List Expr}
    {arguments : Nat → Expr}

theorem Fixed.keep (fixed : Fixed l) (pg : ProjGuardPolicy) (ls us : List VLevel)
    (was : projStructNeverProp pg (l.inst ls)) :
    projStructNeverProp pg ((l.inst ls).inst us) := by
  cases pg with
  | strictNeverZero => exact projGuardStable_strict us _ was
  | semEqZero =>
    rcases fixed with zero | positive
    · exact (was (VLevel.inst_congr_l zero)).elim
    · have kept := projGuardStable_strict us _ (projGuardStable_strict ls _ positive)
      exact fun disappears => kept [] (VLevel.equiv_def.mp disappears [])

theorem Independent.short (T : Expr) (np : Nat) (size : nf ≤ 1) : Independent np nf T := by
  intro k first later
  omega

theorem Stable.inactive (quiet : ProjectionFree.Inactive t) : Stable t := by
  intro _ _ _ _ _ _ _ _ _ _ _ hit enabled
  exact (quiet hit enabled).elim

theorem Stable.restrict (ok : Stable u) (more : Revision.Grows t u) : Stable t := by
  intro _ _ _ _ _ _ _ _ _ _ _ hit enabled _ _ _ _ constructor _ _ shape
  exact ok (more.visible.lookup hit) (more.keep enabled) (more.visible.lookup constructor) shape

theorem field (edition : t.revision = .v438) (allowed : t.fieldGuard l w) (us : List VLevel) :
    t.fieldGuard (l.inst us) (w.inst us) := by
  rw [Theory.fieldGuard,edition] at allowed ⊢
  exact FieldGuard.Pointwise.inst allowed us

theorem earlier (ok : Fixed l ∨ Independent np nf (Expr.forallTel ds B))
    (size : ds.length = np+nf) (index : i < nf)
    (first : types[0]? = some ((Expr.forallTel ds B).instL ls))
    (heads : ∀ j : Fin (np+i), types[j.val]? =
      some (.forallE (domains.getD j.val (.sort .zero)) (bodies.getD j.val (.sort .zero))))
    (next : ∀ j : Fin (np+i), types[j.val+1]? =
      some ((bodies.getD j.val (.sort .zero)).inst (arguments j.val)))
    (pg : ProjGuardPolicy) (us : List VLevel) (j : Fin (np+i))
    (lower : np ≤ j.val) (limited : ¬ projStructNeverProp pg (l.inst (ls.map (VLevel.inst us))))
    (needed : (bodies.getD j.val (.sort .zero)).hasLooseBVar 0 = true) :
    ¬ projStructNeverProp pg (l.inst ls) := by
  rcases ok with fixed | flat
  · intro was
    apply limited
    rw [← VLevel.inst_inst]
    exact fixed.keep pg ls us was
  · have same := ProjectionDependence.original heads next j.isLt (by omega) first
    rw [same,flat _ lower (by omega)] at needed
    cases needed

end ProjectionUniverses
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
