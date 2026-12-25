module

public import Mettapedia.GSLT.Dedukti.Rewriting

/-!
# Rewrite rules of a symbol that is associative and commutative

A signature declares a symbol `c` as associative and commutative if it has the two rules `commutes c` and
`associates c`, and it declares a closed term `u` as the unit of `c` with the rule `absorbs c u`. Read as conversions
the rules have no direction. So two sums are convertible whenever one becomes the other by exchanging and regrouping its
parts (`Theory.IsSum.exchange` and the lemmas before it).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dedukti

open Mettapedia.GSLT.LanguageDef.LF

section
variable (c : String)

/-- The sum `c x y`. -/
abbrev sum (x y : Term) : Term := .app (.app (.con c) x) y

/-- `c x y --> c y x`. -/
def commutes : RewriteRule := ⟨sum c (.var 1) (.var 0), sum c (.var 0) (.var 1)⟩

/-- `c (c x y) z --> c x (c y z)`. -/
def associates : RewriteRule :=
  ⟨sum c (sum c (.var 2) (.var 1)) (.var 0), sum c (.var 2) (sum c (.var 1) (.var 0))⟩

/-- `c x u --> x`, for a closed term `u`. -/
def absorbs (u : Term) : RewriteRule := ⟨sum c (.var 0) u, .var 0⟩

/-- **The signature declares `c` as associative and commutative.** -/
structure Theory.IsSum (theory : Theory) : Prop where
  commutes : theory.rule (commutes c)
  associates : theory.rule (associates c)

/-- **The signature declares the closed term `u` as the unit of `c`.** -/
structure Theory.HasUnit (theory : Theory) (u : Term) : Prop where
  closed : WellScoped 0 u
  absorbs : theory.rule (absorbs c u)
end

variable {theory : Theory} {c : String}

theorem Theory.IsSum.comm (declared : theory.IsSum c) (x y : Term) : Conv theory (sum c x y) (sum c y x) := by
  simpa [Mettapedia.GSLT.Dedukti.commutes] using
    Conv.rule declared.commutes fun | 0 => y | _ => x

theorem Theory.IsSum.assoc (declared : theory.IsSum c) (x y z : Term) :
    Conv theory (sum c (sum c x y) z) (sum c x (sum c y z)) := by
  simpa [Mettapedia.GSLT.Dedukti.associates] using
    Conv.rule declared.associates fun | 0 => z | 1 => y | _ => x

/-- Sums of convertible parts are convertible. -/
theorem Conv.sum {x x' y y' : Term} (first : Conv theory x x') (second : Conv theory y y') :
    Conv theory (Dedukti.sum c x y) (Dedukti.sum c x' y') := (Conv.app (.refl _) first).app second

/-- A part can be put before the part in front of it. -/
theorem Theory.IsSum.exchange (declared : theory.IsSum c) (x y z : Term) :
    Conv theory (sum c x (sum c y z)) (sum c y (sum c x z)) :=
  .trans _ _ _ (.symm _ _ (declared.assoc x y z))
    (.trans _ _ _ (Conv.sum (declared.comm x y) (.refl _)) (declared.assoc y x z))

theorem Theory.HasUnit.right {u : Term} (declared : theory.HasUnit c u) (x : Term) :
    Conv theory (sum c x u) x := by
  have rewritten := Conv.rule declared.absorbs fun _ => x
  have closed : inst (fun _ => x) u = u := Closed.inst declared.closed _
  simpa [Mettapedia.GSLT.Dedukti.absorbs, closed] using rewritten

/-- For an associative and commutative symbol the unit stands on either side. -/
theorem Theory.HasUnit.left {u : Term} (declared : theory.HasUnit c u) (ac : theory.IsSum c) (x : Term) :
    Conv theory (sum c u x) x := .trans _ _ _ (ac.comm u x) (declared.right x)

end Mettapedia.GSLT.Dedukti
