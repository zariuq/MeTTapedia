module

public import Mettapedia.Languages.Lean.Spec.SourceReuse
public import Mettapedia.Languages.Lean.Spec.Versions.PublicationGrowth

/-!
# Destination names of a file of value declarations

The write list is computed on the entries accepted by the named
reader. It includes every member of a simultaneous declaration.
Neither inferred sorts nor bodies need to be inspected on a subsequent
extension of the same theory with the same policy.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Source

open _root_.Lean (Name)
open Check Revision Revision.Theory Revision.Publication

variable {p : AxiomPolicy} {t u : Theory} {ds : List Decl} {bs : List Publication}
    {n : Name}

def destinations (ds : List Decl) : List Name :=
  ds.flatMap fun d => d.infos.map ConstInfo.name

theorem same_names (rel : List.Forall₂ Represents bs ds) :
    writes bs = destinations ds := by
  induction rel with
  | nil => rfl
  | cons h _ rest =>
    simp only [writes, destinations, List.flatMap_cons, h.2] at rest ⊢
    rw [rest]

theorem Admissible.clear (done : Admissible p t ds) (mem : n ∈ destinations ds) :
    t.env.lookup n = none ∧ isQuotFamily n = false := by
  obtain ⟨_, paired, checked⟩ := done
  exact checked.clear _ ((same_names paired).symm ▸ mem)

theorem Admissible.unique (done : Admissible p t ds) : (destinations ds).Nodup := by
  obtain ⟨_, paired, checked⟩ := done
  rw [← same_names paired]
  exact checked.unique

theorem Admissible.extend_iff (done : Admissible p t ds) (ok : Valid t) (more : Grows t u) :
    Admissible p u ds ↔ ∀ n ∈ destinations ds, u.env.lookup n = none := by
  refine ⟨fun installed _ mem => (installed.clear mem).1, ?_⟩
  obtain ⟨bs, agree, checked⟩ := done
  intro clear
  rw [← same_names agree] at clear
  exact ⟨bs, agree, checked.extend ok more clear⟩

/-- An independent theorem occupies just one free name. This competing
publication is itself admitted, even in a library that allows no new
assumptions. It does not depend on the input file. -/
def occupy (t : Theory) (n : Name) : Theory :=
  t.append [TypedDeclStep.proofIdentity n]

theorem Admissible.competing (done : Admissible p t ds) (ok : History p t)
    (mem : n ∈ destinations ds) :
    History p (occupy t n) ∧ Grows t (occupy t n) ∧ ¬Admissible p (occupy t n) ds := by
  obtain ⟨free, clear⟩ := done.clear mem
  have step : Step p t (occupy t n) :=
    .single (ci := TypedDeclStep.proofIdentity n) free clear (Independent.Controls.identity_ok n)
  refine ⟨ok.step step, (step.preserves ok.valid).1, fun installed => ?_⟩
  have again := (installed.clear mem).1
  change (t.env.extend (TypedDeclStep.proofIdentity n)).lookup (TypedDeclStep.proofIdentity n).name =
    none at again
  rw [Env.lookup_extend_self] at again
  contradiction

theorem occupy_ne {m : Name} (ne : m ≠ n) :
    (occupy t n).env.lookup m = t.env.lookup m :=
  Env.lookup_extend_ne _ (TypedDeclStep.proofIdentity n) ne

end Mettapedia.Languages.Lean.Spec.Source
