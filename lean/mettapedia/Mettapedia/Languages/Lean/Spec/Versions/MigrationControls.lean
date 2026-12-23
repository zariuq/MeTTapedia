module

public import Mettapedia.Languages.Lean.Spec.Versions.Migration
public import Mettapedia.Algorithms.WellFoundedServices.DependencyExamples

/-!
# An unchanged edge relation can hide an edited program

The application used to combine two occurrences of the same child.
After a revision it combines one. Its dependency relation is unchanged,
but its work changes. The producer of the child can still be reused.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.Migration.Controls

open Mettapedia.Algorithms.WellFoundedServices
open DependencyExamples Pkg

def once : Catalogue Pkg :=
  { repeated with deps := fun x => if x = app then [text] else repeated.deps x }

def certificate : once.Acyclic := once.acyclic?.get (by decide)

def work (_ : Pkg) (children : List Nat) := 1 + children.sum

theorem same_edges (x y : Pkg) : repeated.Uses x y ↔ once.Uses x y := by
  by_cases root : x = app
  · subst x
    simp [repeated,once,Catalogue.Uses]
  · simp [Catalogue.Uses,once,root]

theorem same_reads_off_edit :
    Preserves repeated once work work (fun _ x y => x = y) [app] := by
  apply projection (F := work) (G := work) id
  · intro x clean
    have ne : x ≠ app := fun eq => clean (List.mem_singleton.mpr eq)
    simp [inputs,once,ne]
  · intro x clean values
    simp

theorem reusable :
    build .v436 repeatedCertificate work text = build .v438 certificate work text :=
  same_reads_off_edit.reuse repeatedCertificate certificate (x := text) (by decide)

theorem edited :
    build .v436 repeatedCertificate work app = 5 ∧ build .v438 certificate work app = 3 := by
  rw [executable,executable]
  decide

theorem changed_observation :
    ¬ Preserves repeated once work work (fun _ x y => x = y) [] := by
  intro valid
  have wrong : build .v436 repeatedCertificate work app = build .v438 certificate work app :=
    valid.reuse repeatedCertificate certificate (x := app) (by decide)
  rw [edited.1,edited.2] at wrong
  contradiction

end Mettapedia.Languages.Lean.Spec.Revision.Migration.Controls
