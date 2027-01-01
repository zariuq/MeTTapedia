import Mettapedia.GSLT.Compilation.Correctness.OrderedNativeTyped
import Mettapedia.GSLT.Compilation.Correctness.FlatProviderExecution

/-!
# UsingBoth through the interpretation of pair_ok

The receiver offers a tuple just when the selected inference rules
derive the corresponding judgment. The ordered comparison also reads
the query and the bindings of the actual parent proof.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FlatRuleImage.Provider.Images

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open CertifiedStages.Partitions
open AuthoredStages.Derived
open AuthoredStages.Derived.Ordered
open FormationLaws.Patterns (Guards)

def parent (r : CollectionRepresentation) : Ordered.Call :=
  ⟨0,subject r (con "A") (con "B"),witness (con "A") (con "B"),con "Done"⟩

def replace (p : Pattern) (closed : p.isWellScopedAt 0) : Native.Image :=
  ⟨Plan.templates [⟨"B",0,p,closed⟩] id,id⟩

def identify := replace (con "A") rfl
def good := replace (pack (con "A") (con "B")) rfl
def bad := replace (pack (con "A") (con "Done")) rfl
def bare := replace (.collection .hashBag [con "A",con "Done"] none) rfl

def check (r : CollectionRepresentation) (positive negative : Native.Image) (l : LanguageDef.Source) :=
  [Native.accepts .rows positive env l env l (parent r),
   Native.accepts .native negative env l env l (parent r),
   Native.accepts .native positive env l .empty l (parent r)]

section
set_option maxHeartbeats 0
set_option maxRecDepth 85000

theorem flat_read : check .bare identify bare flat.definition = [true,false,false] := by
  apply Option.some.inj
  change some (check .bare identify bare flat.entry.language) = _
  rw [← Option.map_some (f := fun d : AuthoredCompilation.Declaration => check .bare identify bare d.language),
    flat,← issued_entry "Flat" flat_installed,statement_eq readyFlat,dataFlat]
  kernel_reflexivity

theorem wrapped_read : check .wrapped good bad wrapped.definition = [true,false,false] := by
  apply Option.some.inj
  change some (check .wrapped good bad wrapped.entry.language) = _
  rw [← Option.map_some (f := fun d : AuthoredCompilation.Declaration => check .wrapped good bad d.language),
    wrapped,← issued_entry "Wrapped" wrapped_installed,statement_eq readyWrapped,dataWrapped]
  kernel_reflexivity

end

theorem flat_image (order : Nat → Bool) :
    Fires flat env .bare (con "B") order ∧ Fires flat env .bare (con "A") order ∧
    ¬ Native.accepts .native bare env flat.definition env flat.definition (parent .bare) ∧
    ¬ Native.accepts .native identify env flat.definition .empty flat.definition (parent .bare) := by
  have eq := flat_read
  simp only [check,List.cons.injEq,and_true] at eq
  have hit := Native.module_image flat flat _ env env eq.1 order order .presentation .presentation
  exact ⟨hit.1,hit.2,by rw [eq.2.1]; decide,by rw [eq.2.2]; decide⟩

theorem wrapped_image (g : Guards) (order : Nat → Bool) :
    Fires wrapped env .wrapped (con "B") order ∧
    Evidence g wrapped (pack (con "A") (con "B")) ∧
    Fires wrapped env .wrapped (pack (con "A") (con "B")) order ∧
    ¬ Evidence g wrapped (pack (con "A") (con "Done")) ∧
    ¬ Native.accepts .native bad env wrapped.definition env wrapped.definition (parent .wrapped) ∧
    ¬ Fires wrapped env .wrapped (pack (con "A") (con "Done")) order := by
  have eq := wrapped_read
  simp only [check,List.cons.injEq,and_true] at eq
  have hit := Native.module_image wrapped wrapped _ env env eq.1 order order .presentation .presentation
  obtain ⟨yes,_,_,no,refused⟩ := wrapped_incidence g order
  exact ⟨hit.1,yes,hit.2,no,by rw [eq.2.1]; decide,refused⟩

#print axioms flat_image
#print axioms wrapped_image

end Mettapedia.GSLT.Compilation.Correctness.FlatRuleImage.Provider.Images
