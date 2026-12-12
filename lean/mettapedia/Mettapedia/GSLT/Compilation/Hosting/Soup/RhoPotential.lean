module

public import Mettapedia.GSLT.Compilation.Hosting.Soup.RhoReadBack

/-!
# ρ: the two potentials agree on hosted pairs

`rhoHostingOfCompiler` (the compiler's hosting carried along read-back) has the potential of the soup semantics,
the total heating weight at a reading (`Presentation.potential`). `rhoHosting` (the hosting proved for the calculus
alone) has the least spine weight of a representation (`potential`).

* The heating weight of a closed process term is its spine weight (`rhoFormer_weight`).
* **On every hosted pair the two potentials are equal** (`rhoHostingOfCompiler_potential`), so
  `rhoHostingOfCompiler` and `rhoHosting` agree in relation, observation and potential
  (`rhoHostingOfCompiler_eq`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Soup

open Mettapedia.GSLT
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.RhoCalculus
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Representation.Hosting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.ReflectiveCalculus
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.ReflectiveCalculus.ByInstantiation

/-- **Heating weight is spine weight**, at every heating. -/
theorem spine_of_heats {v : ClosedTerm sig rhoFormer.proc} {m : Multiset (ClosedTerm sig rhoFormer.proc)} {n : ℕ}
    (heats : rhoFormer.Heats v m n) : n = spine (v : G [] .pr) := by
  induction heats with
  | unit => rfl
  | empty => rfl
  | @cons p l _ _ _ _ _ _ first rest =>
      rw [first, rest]
      rfl
  | member isMember => exact (rhoFormer_isMember_iff.mp isMember).symm

/-- **The heating weight of a closed process term is its spine weight.** -/
theorem rhoFormer_weight (v : G [] .pr) : rhoFormer.weight v = spine v :=
  spine_of_heats (rhoFormer.heats_members v)

/-- **The two potentials agree on hosted pairs.** -/
theorem rhoHostingOfCompiler_potential {a : rhoSource.Term} {s : State} (hosted : rhoHosting.related a s) :
    rhoHostingOfCompiler.potential a s = rhoHosting.potential a s := by
  obtain ⟨P, value, -, represented, least⟩ := exists_least hosted
  have reads : rhoTyped.Reads s value := ⟨represented.solvable, fun g solved o present => by
    obtain ⟨u', at', similar⟩ := represented.determined g solved o present
    exact (congrArg (fun z => ObsSimilar z ⟨[], .pr, value o⟩) at').mpr (ObsSimilar.mk similar)⟩
  show rhoTyped.potential s = potential a s
  rw [rhoTyped_admissible.potential_eq reads, ← least]
  exact Finset.sum_congr rfl fun o _ => rhoFormer_weight (value o)

/-- **The carried hosting is the hosting proved for the calculus alone**, in relation, observation, and potential
on every hosted pair. -/
theorem rhoHostingOfCompiler_eq :
    rhoHostingOfCompiler.related = rhoHosting.related ∧ rhoHostingOfCompiler.shows = rhoHosting.shows ∧
      ∀ a s, rhoHosting.related a s → rhoHostingOfCompiler.potential a s = rhoHosting.potential a s :=
  ⟨funext fun _ => funext fun _ => propext rhoHostingOfCompiler_related,
    funext fun _ => funext fun _ => propext rhoHostingOfCompiler_shows,
    fun _ _ hosted => rhoHostingOfCompiler_potential hosted⟩

#print axioms spine_of_heats
#print axioms rhoFormer_weight
#print axioms rhoHostingOfCompiler_potential
#print axioms rhoHostingOfCompiler_eq

end Mettapedia.GSLT.Compilation.Hosting.Soup
