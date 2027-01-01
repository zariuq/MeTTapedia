module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedCopySubstitution

/-!
# Open derivations for copied premises

Only local admission and the recovered capture depths are used to
introduce the hypotheses. Each selected copy contributes its own
slot in the open derivation. At specialization it is discharged by
the one image of its original child at that phase.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open Native.Scoped (Application annotate requests)
open ContextSubstitution (Assignment)
open EngineCoded.Schematic.Uniform.Conversion (Claim)

variable {v : View} {E F : RelationEnv} {L K : LanguageDef.Source} {r : Interpretation}
    {d : Phase} {t : Application} {D : Type} {i : Nat} {xs : List (List Mark)}

def Phase.Respects (d : Phase) (K : LanguageDef.Source) (t : Application) :=
  annotate K (d.send t.erase) = some (d.scope t)

instance (d : Phase) (K : LanguageDef.Source) (t : Application) : Decidable (d.Respects K t) := by
  unfold Phase.Respects
  infer_instance

theorem Phase.reread (stored : d.Respects K t) (σ : Assignment) :
    annotate K (d.send (t.specialize σ)) = some ((d.assigned σ).act (d.scope t)) := by
  rw [Phase.specialize]
  exact Scoped.reread _ stored

variable (σ : D → Assignment) (rows : D → List (List Mark))

theorem Phase.opened (stored : d.Respects K t)
    (read : ∀ δ, panels v F K (d.send (t.specialize (σ δ))) =
      some (d.image.plan.site i,d.deliver i (rows δ))) :
    ∃ slots, (∀ δ, calls (d.deliver i (rows δ)).flatten = slots.map (· δ)) ∧
      Open F K (requests slots) (fun δ => (d.send (t.specialize (σ δ))).claim) := by
  simp only [Phase.specialize] at read ⊢
  exact (Scoped.build (fun δ => d.image.plan.term ∘ σ δ) stored
    (fun δ => read_flatten (read δ))).opened

def Supplied (v : View) (r : Interpretation) (E : RelationEnv) (L : LanguageDef.Source)
    (F : RelationEnv) (K : LanguageDef.Source) (i : Nat) (rows : List (List Mark)) :=
  ∀ (n : Nat) ms, rows[n]? = some ms → ∀ c ∈ calls ms,
    Interpretation.Sends v (r.slot i n) E L F K c

theorem Supplied.at_phase (ok : Supplied v r E L F K i xs) (part : d ∈ r.phases)
    (c : Call) (mem : c ∈ calls (d.deliver i xs).flatten) : c.valid F K := by
  obtain ⟨n,ms,atN,yes,a,hit,rfl⟩ := d.call_in.mp mem
  exact (ok n ms atN a hit).sound _
    (List.mem_map_of_mem (Interpretation.mem_slot.mpr ⟨part,yes⟩))

theorem discharge (stored : d.Respects K t)
    (read : ∀ δ, panels v F K (d.send (t.specialize (σ δ))) =
      some (d.image.plan.site i,d.deliver i (rows δ)))
    (part : d ∈ r.phases) (δ : D) (supply : Supplied v r E L F K i (rows δ)) :
    let a := d.send (t.specialize (σ δ))
    a.claim.Holds F K ∧
    ∀ order, ScopedContexts.fires .equational order (ScopedContexts.compile F K)
      a.start a.proof a.finish := by
  obtain ⟨slots,replay,proof⟩ := Phase.opened σ rows stored read
  have firing := proof.holds δ
  have children : ∀ j : Fin (requests slots).length, ((requests slots).get j δ).Holds F K := by
    intro j
    let k : Fin slots.length := ⟨j,by simpa [requests] using j.isLt⟩
    have eq : (requests slots).get j δ = (slots.get k δ).claim := by
      erw [List.get_eq_getElem,List.getElem_map]
      rfl
    rw [eq]
    refine stepValid_equational_of_presentation _ _ (supply.at_phase part _ ?_)
    rw [replay]
    exact List.mem_map_of_mem (List.get_mem slots k)
  exact ⟨firing children,fun order => (ScopedContexts.fires_iff ..).mpr (firing children)⟩

#print axioms Phase.reread
#print axioms Phase.opened
#print axioms discharge

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying
