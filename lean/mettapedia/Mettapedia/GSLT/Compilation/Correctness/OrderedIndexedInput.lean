module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedIndexedRefusals
public import Mettapedia.GSLT.Compilation.Correctness.OrderedIdentityAction
import all Init.Prelude
import all Init.Data.String.Basic
import all Init.Data.List.Basic
import all Init.Data.Repr
import all Mettapedia.GSLT.Compilation.Correctness.DependentPrograms
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode

/-!
# Supplying the declaration identity at its exact use

The assignment covers a direct proof from the first site. A proof
from another site, an omitted identity or a compound record does not
match. The lifted proof is built from the supplied Down identity.
No primitive movement record is cast to a term of an identity type.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers.Transport.Indexed

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Rows (nat zero succ value tag target entry row advance outer outerKey tests good)

open Motion
open ModuleGrammar

open Identity (Has U Down asked offered)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId

variable {m : Nat} {Δ : Context m} {d : Term m}

def supply (b : Bool) (choice : Option (Term m)) : Path.Choices (theory b) m
  | [.enter (.inl (.inl ⟨.site i ..,_⟩)),.test,.yield ()] =>
    if i.val = 0 then choice else none
  | _ => none

def closedAt (m : Nat) : Assignment 0 m := Fin.elim0

theorem support_link (b : Bool) (given : Has Δ d Down) :
    (link b).Supported Δ (supply b (some d)) (closedAt m) := by
  refine ⟨Identity.natural,Identity.successor Identity.origin,Identity.origin,?_⟩
  intro u found
  change some d = some u at found
  cases Option.some.inj found
  exact given

theorem support_path (given : Has Δ d Down) :
    path.Supported Δ (supply true (some d)) (closedAt m) :=
  ⟨support_link true given,Identity.natural,Identity.successor (.var 0)⟩

theorem exact_result (d : Term m) :
    path.interpret (supply true (some d)) (closedAt m) = some (Identity.raised d) := by
  rfl

theorem missing :
    path.interpret (supply true (none : Option (Term 0))) (closedAt 0) = none ∧
    (path.trans path.reverse).interpret (supply true (none : Option (Term 0))) (closedAt 0) = none ∧
    supply true (some (.var 0 : Term 1)) (firing true) = none :=
  ⟨rfl,rfl,rfl⟩

theorem shifted (given : Has Δ d Down) :
    Has Δ (moved.result (closedAt m) (Identity.raised d)) (value asked) ∧
    Has Δ (moved.witness (closedAt m) (Identity.raised d)) (.id (value asked)
      (moved.result (closedAt m) (Identity.raised d)) (tag asked)) :=
  moved.realizes (support_path given) (exact_result d)
    (Identity.family (.var 0)) (Identity.section_typed (.var 0))

theorem open_response :
    Has Identity.context (moved.result (closedAt 1) (Identity.raised (.var 0))) (value asked) ∧
    Has Identity.context (moved.witness (closedAt 1) (Identity.raised (.var 0))) (.id (value asked)
      (moved.result (closedAt 1) (Identity.raised (.var 0))) (tag asked)) :=
  shifted (.var 0)

def inverse (d : Term m) :=
  Identity.Family.reverse nat offered asked (Identity.raised d)

theorem return_join (given : Has Δ d Down) :
    let p := Identity.raised d
    let q := inverse d
    let joint := Identity.Family.concat nat offered asked offered p q
    (path.trans path.reverse).interpret (supply true (some d)) (closedAt m) = some joint ∧
    Has Δ (Identity.Binder.coherence nat (value (.var 0)) offered asked offered p q (tag offered))
      (.id (value offered)
        (Identity.Binder.move nat (value (.var 0)) offered offered joint (tag offered))
        (Identity.Binder.move nat (value (.var 0)) asked offered q
          (moved.result (closedAt m) p))) := by
  have reverse : path.reverse.Supported Δ (supply true (some d)) (closedAt m) := support_path given
  have seen : path.reverse.interpret (supply true (some d)) (closedAt m) = some (inverse d) := rfl
  exact Path.composition (B := value (.var 0)) (u := tag offered)
    (support_path given) reverse (exact_result d) seen (Identity.family (.var 0))
    (Identity.section_typed (Identity.successor (Identity.successor Identity.origin)))

#print axioms support_path
#print axioms missing
#print axioms shifted
#print axioms open_response
#print axioms return_join

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers.Transport.Indexed
