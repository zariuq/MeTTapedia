module

public import Mettapedia.Logic.TierZero.QMetagraph.Imports
public import Mettapedia.Logic.TierZero.ScopedBinders

/-!
# Linking with local assumptions

The address of an imported sequent includes its context. A correct index
can contain an open judgment. Importing it into a proof does not discharge
the open assumptions. The examples deliberately give every item one key.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.QMetagraph.Imports

variable {K D : Type} [DecidableEq K] {T : Scoped.Theory.{0}}
    [DecidableEq T.Decl] [DecidableEq T.J]

theorem scoped_iff (world : K) (index : Index K D (Scoped.Sequent T))
    (req : Request D (Scoped.Sequent T)) (lib : List (Scoped.Sequent T))
    (claim : Scoped.Sequent T) (safe : Sound world index (Scoped.Derives T lib)) :
    (∃ body, deliver (Scoped.Metagraph.interface lib) world index req body = some claim) ↔
      Available world index req ∧ Scoped.Derives T lib claim := by
  have checked : Sound world index
      (Mettapedia.Logic.Derives (Scoped.Metagraph.Licensed lib)) :=
    fun k x hit => (Scoped.Metagraph.licensed_iff lib x).mpr (safe k x hit)
  rw [deliver_iff _ _ _ _ _ checked, Scoped.Metagraph.licensed_iff]

namespace Examples
open Scoped.Binders
open Mettapedia.TypeTheory.Calculi.SingleBaseSTLC.LocallyNameless

def localFact : Scoped.Sequent theory := ([(7,.atom)], .fvar 7,.atom)
def escaped : Scoped.Sequent theory := ([],.fvar 7,.atom)
def bucket : Index Bool Unit (Scoped.Sequent theory) :=
  fun _ => [(false,localFact)]

theorem local_sound : Sound false bucket (Scoped.Derives theory []) := by
  intro key claim hit
  have h : claim = localFact := by simpa [bucket] using hit
  subst claim
  exact (derives_iff_typing _ _ _).mpr (.fvar rfl)

theorem duplicate_import :
    resolve false bucket [((),localFact),((),localFact)] = some [localFact,localFact] := by
  decide

theorem wrong_world : resolve true bucket [((),localFact)] = none := by decide
theorem wrong_context : resolve false bucket [((),escaped)] = none := by decide

/-- Even a successful import of the open fact cannot serve as a proof of
the same expression in an empty context. -/
theorem cannot_escape :
    ¬ ∃ body, deliver (Scoped.Metagraph.interface (T := theory) []) false bucket
      [((),localFact)] body = some escaped := by
  intro h
  have d := ((scoped_iff _ _ _ _ _ local_sound).mp h).2
  have typed := (derives_iff_typing _ _ _).mp d
  cases typed with
  | fvar h => contradiction

end Examples
end Mettapedia.Logic.TierZero.QMetagraph.Imports
