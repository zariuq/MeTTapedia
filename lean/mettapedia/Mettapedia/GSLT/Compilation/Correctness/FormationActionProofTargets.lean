module

public import Mettapedia.GSLT.Compilation.Correctness.FormationActionTargets
public import Mettapedia.GSLT.Compilation.Correctness.FormationIndTests

/-!
# Images of an occurrence in a certified proof

Every arrow returned by the search has the given symbol action.
Consequently all of them preserve or fail the same tested inequalities
of a source proof. Check these comparisons once, along with availability
of the object arrow and coverage of the other declarations. This yields
all target positions compatible with replay of the supplied proof.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FormationLaws.Transport.Plan

open Mettapedia.GSLT.LanguageDef (mapPattern)
open AuthoredStages.Structural (Table)

variable (P Q : Stage) (symbols : Table) (laws : List Nat) (n : Nat)

def objectReady : Bool :=
  if verified : symbols.verify P.base.family.signature Q.base.family.signature then
    Reader.movements P Q ((symbols.verify_iff ..).mp verified).presentation n
  else false

theorem objectReady_iff : objectReady P Q symbols n ↔ Ready P Q symbols n := by
  unfold objectReady Ready
  split <;> rename_i h <;> simp [h]

def survives (symbols : Table) (x : Certified P) :=
  (Limit.comparisons P x.proof).all fun pair =>
    mapPattern symbols.symbols pair.1 != mapPattern symbols.symbols pair.2

variable {P Q symbols laws n}

/-- Replay here is for the transported receipt and the transported
sequent. A different target proof of that sequent does not suffice. -/
theorem survives_iff {f : Arrow P Q} (member : f ∈ arrows P Q symbols laws n)
    (x : Certified P) :
    survives P symbols x ↔ ∃ k, Q.replay (f.forward k x.proof) (f.goal x.goal) := by
  obtain ⟨d,rfl,_,_,read⟩ := (mem_arrows ..).mp member
  have action := (d.legal P Q read).2.1
  rw [← Certified.move_iff,Limit.moved_iff]
  simp only [survives,List.all_eq_true,bne_iff_ne,Arrow.term,action]

variable (P Q symbols laws n)

/-- Compute a projection of the proof images without constructing the
product of unrelated choices. The object search uses level `n`. The
receiving proof can use any later replay budget it needs. -/
def proofTargets (x : Certified P) (i : Fin (count P)) : List Nat :=
  if survives P symbols x && objectReady P Q symbols n && possible P Q symbols laws then
    ruleTargets P Q symbols laws i
  else []

theorem mem_proofTargets (x : Certified P) (i : Fin (count P)) (j : Nat) :
    j ∈ proofTargets P Q symbols laws n x i ↔
      ∃ f ∈ arrows P Q symbols laws n, f.index i.val = j ∧
        ∃ k, Q.replay (f.forward k x.proof) (f.goal x.goal) := by
  have allowed : j ∈ proofTargets P Q symbols laws n x i ↔
      survives P symbols x ∧ Ready P Q symbols n ∧ possible P Q symbols laws ∧
        j ∈ ruleTargets P Q symbols laws i := by
    unfold proofTargets
    rw [← objectReady_iff]
    split <;> simp_all [and_assoc]
  rw [allowed,← image_iff]
  constructor
  · rintro ⟨keep,f,found,atI⟩
    exact ⟨f,found,atI,(survives_iff found x).mp keep⟩
  · rintro ⟨f,found,atI,run⟩
    exact ⟨(survives_iff found x).mpr run,f,found,atI⟩

#print axioms survives_iff
#print axioms mem_proofTargets

end Mettapedia.GSLT.Compilation.Correctness.FormationLaws.Transport.Plan
