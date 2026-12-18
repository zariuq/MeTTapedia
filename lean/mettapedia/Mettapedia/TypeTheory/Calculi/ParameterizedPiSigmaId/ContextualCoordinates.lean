module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.FormationSensitiveContextualCategory
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Finite simultaneous coordinates in a formed context

Take a display map and form its iterated pullbacks over the same base.
A substitution into the resulting context amounts to one parameter
substitution and a compatible family of independent coordinates.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.FormationSensitiveContextual

open _root_.CategoryTheory

variable {H : Type} {R : Rules H} {Γ Δ Θ : Context R}

theorem extension_ext {A : TypeOver Γ} {x y : Δ ⟶ extend Γ A}
    (base : x ≫ projectionHom Γ A = y ≫ projectionHom Γ A)
    (last : x.substitution 0 = y.substitution 0) : x = y := by
  apply (comprehensionEquiv Δ Γ A).symm.injective
  change fromComprehension x = fromComprehension y
  apply Element.ext base
  simp only [fromComprehension,pulledNewest_code,last]

variable (A : TypeOver Γ) (u : Δ ⟶ Γ)

def carry : extend Δ (A.reindex u) ⟶ extend Γ A :=
  pair (type := A) (projectionHom Δ (A.reindex u) ≫ u)
    ((newest Δ (A.reindex u)).cast (A.reindex_comp _ _).symm)

theorem carry_over :
    projectionHom Δ (A.reindex u) ≫ u = carry A u ≫ projectionHom Γ A :=
  (pair_projection ..).symm

theorem carry_latest : (carry A u).substitution 0 = .var 0 := by
  simp only [carry,pair,consSub_zero,Term.cast_code]
  rfl

theorem latest_composite (w : Θ ⟶ extend Δ (A.reindex u)) :
    (w ≫ carry A u).substitution 0 = w.substitution 0 := by
  change subst w.substitution ((carry A u).substitution 0) = _
  rw [carry_latest]
  rfl

theorem square :
    IsPullback (projectionHom Δ (A.reindex u)) (carry A u) u (projectionHom Γ A) := by
  apply IsPullback.mk' (carry_over A u)
  · intro X l r b e
    apply extension_ext b
    rw [← latest_composite A u l, ← latest_composite A u r,e]
  · intro X l r b
    let x := (pulledNewest r).cast (show A.reindex (r ≫ projectionHom Γ A) =
        (A.reindex u).reindex l from (congrArg A.reindex b.symm).trans (A.reindex_comp l u))
    let t := pair (type := A.reindex u) l x
    have fst : t ≫ projectionHom Δ (A.reindex u) = l := pair_projection ..
    refine ⟨t,fst,extension_ext ?_ ?_⟩
    · rw [Category.assoc,← carry_over,← Category.assoc,fst,b]
    rw [latest_composite]
    change x.code = r.substitution 0
    rw [show x.code = _ from Term.cast_code _ (pulledNewest r),pulledNewest_code]

structure Coordinates (n : ℕ) where
  context : Context R
  base : context ⟶ Γ
  read : Fin n → (context ⟶ extend Γ A)

namespace Coordinates

variable {A} {n : ℕ}

def start (A : TypeOver Γ) : Coordinates A 0 := ⟨Γ,𝟙 _,Fin.elim0⟩

def more (p : Coordinates A n) : Coordinates A (n+1) :=
  ⟨extend p.context (A.reindex p.base),
    projectionHom _ _ ≫ p.base,
    Fin.cases (carry A p.base) fun i => projectionHom _ _ ≫ p.read i⟩

def powers (A : TypeOver Γ) : ∀ n : ℕ, Coordinates A n
  | 0 => start A
  | n+1 => (powers A n).more

theorem over (A : TypeOver Γ) (n : ℕ) (i : Fin n) :
    (powers A n).read i ≫ projectionHom Γ A = (powers A n).base := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (square A (powers A n).base).w.symm
    · change (projectionHom _ _ ≫ (powers A n).read j) ≫ _ = projectionHom _ _ ≫ _
      rw [Category.assoc,ih]

/-- A finite product of the display in the slice over the parameters.
All equations are of typed substitutions, before any conversion quotient. -/
theorem universal (x : Δ ⟶ Γ) (y : Fin n → (Δ ⟶ extend Γ A))
    (ok : ∀ i, y i ≫ projectionHom Γ A = x) :
    ∃! t : Δ ⟶ (powers A n).context, t ≫ (powers A n).base = x ∧
      ∀ i, t ≫ (powers A n).read i = y i := by
  induction n with
  | zero =>
    refine ⟨x,⟨Category.comp_id _,fun i => Fin.elim0 i⟩,fun z hz => ?_⟩
    exact (Category.comp_id z).symm.trans hz.1
  | succ n ih =>
    let P := powers A n
    let π := projectionHom P.context (A.reindex P.base)
    let r := carry A P.base
    obtain ⟨w,⟨root,reads⟩,unique⟩ := ih (fun i => y i.succ) (fun i => ok i.succ)
    have agree : w ≫ P.base = y 0 ≫ projectionHom Γ A := root.trans (ok 0).symm
    let pull := square A P.base
    let t := pull.lift w (y 0) agree
    have fst : t ≫ π = w := pull.lift_fst ..
    have snd : t ≫ r = y 0 := pull.lift_snd ..
    refine ⟨t,⟨?_,?_⟩,?_⟩
    · change t ≫ π ≫ P.base = x
      rw [← Category.assoc,fst]
      exact root
    · intro i
      refine Fin.cases snd (fun j => ?_) i
      change t ≫ π ≫ P.read j = _
      rw [← Category.assoc,fst]
      exact reads j
    intro z hz
    refine pull.hom_ext (Eq.trans ?_ fst.symm) ((hz.2 0).trans snd.symm)
    apply unique
    constructor
    · exact (Category.assoc z π P.base).trans hz.1
    intro i
    exact (Category.assoc z π (P.read i)).trans (hz.2 i.succ)

end Coordinates

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.FormationSensitiveContextual
