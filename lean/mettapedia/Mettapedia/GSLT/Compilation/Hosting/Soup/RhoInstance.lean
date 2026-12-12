module

public import Mettapedia.GSLT.Compilation.Hosting.Soup.GenericMeasures
public import Mettapedia.GSLT.Compilation.Hosting.Soup.Correspondence

/-!
# The reflective calculus is an admissible presentation

The compiler's hosting theorem (`soupHosting`) at the reflective presentation `rhoTyped`.

* **The similarity** of `rhoTyped` on closed process terms is the similarity of ground terms: name equivalence at
  closed names, everything else compared as written (`rhoTyped_similar_iff`).
* **The members** of `rhoTyped` are the terms of spine weight zero: inputs, outputs and drops
  (`rhoFormer_isMember_iff`).
* **The class** (`rhoTyped_admissible`):
  * every sort has a closed term;
  * the similarity respects the bag former (`rhoTyped_respectsBag`), by inversion of similarity at the null process,
    the bag and its lists;
  * the members communication takes are headed by the input and the output formers (`rhoComm_headed`);
  * the member communication makes is determined up to similarity (`rhoComm_determined`): a similar continuation
    instantiated at a similar received process is similar. This is the one fact about binders the class needs.
* **The instance** (`rhoSoupHosting`): the compiled program hosts the soup semantics of `rhoTyped`.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Soup

open Mettapedia.GSLT
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Representation.Hosting
  (WeakCorrespondence SilentStep)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.ReflectiveCalculus.ByInstantiation

/-! ## The formers, the similarity and the members -/

theorem rhoFormer_unitT : (rhoFormer.unitT : G [] .pr) = zeroT := rfl

theorem rhoFormer_nilT : (rhoFormer.nilT : G [] .ps) = pnilT := rfl

theorem rhoFormer_bagT (l : G [] .ps) : rhoFormer.bagT l = bagT l := rfl

theorem rhoFormer_consT (p : G [] .pr) (l : G [] .ps) : rhoFormer.consT p l = pconsT p l := rfl

/-- **The similarity of the reflective presentation** on closed process terms is the similarity of ground terms. -/
theorem rhoTyped_similar_iff {u v : G [] .pr} : rhoTyped.Similar u v ↔ Similar u v :=
  obsSimilar_closed

/-- **The members of the reflective presentation** are the terms of spine weight zero. -/
theorem rhoFormer_isMember_iff {v : G [] .pr} : rhoFormer.IsMember v ↔ spine v = 0 := by
  constructor
  · intro isMember
    by_contra positive
    rcases spine_pos_shape v positive with rfl | rfl | ⟨a, r, rfl⟩
    · exact isMember.1 rfl
    · exact isMember.2.1 rfl
    · exact isMember.2.2 a r rfl
  · intro flat
    refine ⟨fun same => ?_, fun same => ?_, fun p l same => ?_⟩
    · have weight : spine (zeroT : G [] .pr) = 1 := rfl
      rw [same] at flat
      have flat' : spine (zeroT : G [] .pr) = 0 := flat
      omega
    · have weight : spine (bagT (pnilT : G [] .ps)) = 1 := rfl
      rw [same] at flat
      have flat' : spine (bagT (pnilT : G [] .ps)) = 0 := flat
      omega
    · have weight : spine (bagT (pconsT p l)) = spine p + spine l + 1 + 1 := rfl
      rw [same] at flat
      have flat' : spine (bagT (pconsT p l)) = 0 := flat
      omega

/-! ## The class -/

/-- **The similarity respects the bag former.** -/
theorem rhoTyped_respectsBag : rhoTyped.RespectsBag where
  unit_inv {u} similar := by
    have native : Similar (zeroT : G [] .pr) u := similar_symm (rhoTyped_similar_iff.mp similar)
    exact similar_zero_inv native
  nil_inv {u} similar := by
    have native : Similar (bagT (pnilT : G [] .ps)) u := similar_symm (rhoTyped_similar_iff.mp similar)
    obtain ⟨l', rfl, inner⟩ := similar_bag_inv native
    exact congrArg (fun l : G [] .ps => bagT l) (similar_pnil_inv inner)
  cons_inv {u a l} similar := by
    have native : Similar (bagT (pconsT a l)) u := similar_symm (rhoTyped_similar_iff.mp similar)
    obtain ⟨l', rfl, inner⟩ := similar_bag_inv native
    obtain ⟨a', l'', rfl, onFirst, onRest⟩ := similar_pcons_inv inner
    exact ⟨a', l'', rfl, rhoTyped_similar_iff.mpr (similar_symm onFirst),
      rhoTyped_similar_iff.mpr (Similar.bag (similar_symm onRest))⟩

/-- **The members communication takes are headed** by the input and the output formers. -/
theorem rhoComm_headed : ∀ t ∈ rhoComm.take, rhoFormer.Headed t := by
  intro t inside
  rcases List.mem_cons.mp inside with rfl | inside
  · exact ⟨Op.input, _, rfl, (by intro same; cases same), (by intro same; cases same)⟩
  · obtain rfl := List.mem_singleton.mp inside
    exact ⟨Op.output, _, rfl, (by intro same; cases same), (by intro same; cases same)⟩

/-- Every instance of a member communication takes is a member. -/
theorem rhoTyped_takes_members : ∀ x ∈ rhoTyped.reactions, ∀ (h : Grounding sig x.frame), ∀ t ∈ x.take,
    rhoTyped.former.IsMember (instantiate h t) := by
  intro x member h t inside
  obtain rfl : x = rhoComm := List.mem_singleton.mp member
  exact (rhoComm_headed t inside).isMember h

/-- **The member communication makes is determined up to similarity**: a similar continuation instantiated at a
similar received process is similar. -/
theorem rhoComm_determined : rhoTyped.Determines rhoComm := by
  intro h h' alike u inside
  obtain rfl : u = commMade := List.mem_singleton.mp inside
  have onInput : Similar (inputT (h CommUnknown.channel) (h CommUnknown.body))
      (inputT (h' CommUnknown.channel) (h' CommUnknown.body)) :=
    (congrArg₂ (Similar (Γ := []) (s := Srt.pr)) (instantiate_commInput h) (instantiate_commInput h')).mp
      (rhoTyped_similar_iff.mp (alike commInput List.mem_cons_self))
  have onOutput : Similar (outputT (h CommUnknown.channel) (h CommUnknown.payload))
      (outputT (h' CommUnknown.channel) (h' CommUnknown.payload)) :=
    (congrArg₂ (Similar (Γ := []) (s := Srt.pr)) (instantiate_commOutput h) (instantiate_commOutput h')).mp
      (rhoTyped_similar_iff.mp (alike commOutput (List.mem_cons_of_mem _ List.mem_cons_self)))
  refine rhoTyped_similar_iff.mpr ?_
  exact (congrArg₂ (Similar (Γ := []) (s := Srt.pr)) (made_instantiation_ground h)
    (made_instantiation_ground h')).mpr
      (similar_made (similar_input_input onInput).2 (similar_output_output onOutput).2)

/-- **The reflective presentation is admissible.** -/
theorem rhoTyped_admissible : rhoTyped.Admissible :=
  rhoTyped_respectsBag.admissible (fun s => ⟨groundTerm [] s⟩) rhoTyped_takes_members fun x member => by
    obtain rfl : x = rhoComm := List.mem_singleton.mp member
    exact rhoComm_determined

/-! ## The instance of the compiler's theorem -/

/-- **The compiled reflective calculus hosts the soup semantics of its presentation**: the hosting theorem of the
compiler at `rhoTyped`. -/
noncomputable def rhoSoupHosting : WeakCorrespondence (soupSource rhoTyped) rhoTarget :=
  soupHosting rhoTyped rhoTyped_admissible

/-- What the instance relates: a state hosts a state of the soup semantics when it holds its soup. -/
theorem rhoSoupHosting_related {a : (soupSource rhoTyped).Term} {s : SoupState sig} :
    rhoSoupHosting.related a s ↔ rhoTyped.Hosts a s :=
  Iff.rfl

/-- Every state of the soup semantics of the reflective presentation is hosted. -/
theorem rhoSoupHosting_hosts_every_state (a : (soupSource rhoTyped).Term) : ∃ s, rhoSoupHosting.related a s :=
  hosts_every_state rhoTyped rhoTyped_admissible a

#print axioms rhoTyped_similar_iff
#print axioms rhoFormer_isMember_iff
#print axioms rhoTyped_respectsBag
#print axioms rhoComm_determined
#print axioms rhoTyped_admissible
#print axioms rhoSoupHosting
#print axioms rhoSoupHosting_hosts_every_state

end Mettapedia.GSLT.Compilation.Hosting.Soup
