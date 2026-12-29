module

public import Mettapedia.GSLT.Logic.HigherOrderModalEvaluation

/-!
# Bounding observable replies by a finite catalogue

A catalogue can contain several labels and target interfaces. It may
even include spurious entries when used solely to bound the number of
actual replies. Exact enumeration needs both directions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.HigherOrderModal

open HigherOrderBisimulation

universe uI uX uV uA

variable {I : Type uI} {X : I → Type uX} {V : Vocabulary.{uI,uV} I} {i j : I}

abbrev Report (V : Vocabulary.{uI,uV} I) (X : I → Type uX) (i : I) :=
  Σ j : I, Label V X i j × X j

def record (k : V.Skeleton i j) (a : Reply X k) : Report V X i :=
  ⟨j,⟨k,fun p => a (some p)⟩,a none⟩

theorem record_injective (k : V.Skeleton i j) : Function.Injective (record (X := X) k) := by
  intro a b eq
  simp only [record,Sigma.mk.injEq,heq_eq_eq,true_and] at eq
  obtain ⟨labels,result⟩ := Prod.mk.inj eq
  funext p
  cases p with
  | none => exact result
  | some p => exact congrFun (eq_of_heq (Label.mk.inj labels).2) p

theorem bounded {M : System.{uI,uX,uV,uA} V X} (x : X i) (k : V.Skeleton i j)
    {reports : Set (Report V X i)} (finite : reports.Finite)
    (bound : ∀ a, responds M k x a → record k a ∈ reports) :
    {a | responds M k x a}.Finite :=
  (finite.preimage (record_injective (X := X) k).injOn).subset (fun {a} h => bound a h)

end Mettapedia.GSLT.HigherOrderModal
