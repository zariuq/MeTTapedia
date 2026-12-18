module

public import Mettapedia.GSLT.LanguageDef.ScopedAmalgamation
public import Mettapedia.OSLF.Syntax.FreeBindingTermsRho

/-!
# A late channel argument in a shared presentation

The two sources use rho's actual input operation. Their open continuations
refer to different names. The receiver supplies a channel after the import.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.SharedScope

open _root_.CategoryTheory Mettapedia.OSLF.Binding
open Mettapedia.GSLT.LanguageDef.ScopedAmalgamation
open Mettapedia.GraphTheory.Representation.SourceAmalgamation
open RhoSchema IntrinsicScopedConditionalPresheaf FreeBindingTerms.RhoExample

abbrev syntaxModel := BindingCloneAlgebra.terms sig
abbrev sources (_ : Bool) := syntaxModel
def route (i : Bool) : FreeBindingClone.Hom (sources i) syntaxModel :=
  FreeBindingClone.Hom.id syntaxModel

abbrev input : Base syntaxModel := Opposite.op ⟨[Srt.nm], rfl⟩
abbrev closed : Base syntaxModel := Opposite.op ⟨[], rfl⟩

def late : input ⟶ closed := by
  apply Quiver.Hom.op
  change (i : Fin 1) → Term sig [] ([Srt.nm].get i)
  exact fun | ⟨0, _⟩ => chan

def waiting (localName : Bool) : Term sig [Srt.nm] Srt.pr :=
  let v : Var [Srt.nm,Srt.nm] Srt.nm :=
    if localName then .zero else .succ .zero
  .op Op.inp (.cons (.var .zero) (.cons (.op Op.drp (.cons (.var v) .nil)) .nil))

abbrev links := same route Srt.pr

theorem faithful : Separated links :=
  (lossless_iff route Srt.pr).mpr (fun _ _ _ _ e => e)

def deliver (localName : Bool) :=
  (amalgam links).map late (put route links localName input (waiting localName))

theorem received :
    deliver true = put route links true closed boundInput := by
  exact (substitute_put route links true late (waiting true)).symm

theorem capture_would_change_result :
    deliver false ≠ deliver true := by
  rw [received]
  intro e
  have wrong := congrArg ((realize (readings route Srt.pr)).app closed) e
  change (Term.op (S := sig) (Γ := []) Op.inp
    (.cons chan (.cons (.op Op.drp (.cons (.op Op.quo (.cons (.op Op.nil .nil) .nil)) .nil)) .nil))) =
      boundInput at wrong
  cases wrong

end Mettapedia.Languages.MeTTa.PrimeComparisons.SharedScope
