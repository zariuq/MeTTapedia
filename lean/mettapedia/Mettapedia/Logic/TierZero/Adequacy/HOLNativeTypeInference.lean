module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeInferenceIngress
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeTypeSubstitution

/-! INST_TYPE computes the new rooted sequent in the graph and preserves its
existing axiom authority. Several old hypotheses may become one after type
instantiation. Their mathematical image is taken extensionally. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeInference
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight
open HOLNativeTermGraph

private theorem leftMember {α β : Type} {r : α → β → Prop} {as : List α} {bs : List β}
    (linked : List.Forall₂ r as bs) {a : α} (member : a ∈ as) : ∃ b ∈ bs, r a b := by
  induction linked with
  | nil => simp at member
  | cons h _ ih =>
    rcases List.mem_cons.mp member with rfl | m
    · exact ⟨_,List.mem_cons_self,h⟩
    · obtain ⟨b,mem,v⟩ := ih m
      exact ⟨b,List.mem_cons_of_mem _ mem,v⟩

private theorem rightMember {α β : Type} {r : α → β → Prop} {as : List α} {bs : List β}
    (linked : List.Forall₂ r as bs) {b : β} (member : b ∈ bs) : ∃ a ∈ as, r a b := by
  induction linked with
  | nil => simp at member
  | cons h _ ih =>
    rcases List.mem_cons.mp member with rfl | m
    · exact ⟨_,List.mem_cons_self,h⟩
    · obtain ⟨a,mem,v⟩ := ih m
      exact ⟨a,List.mem_cons_of_mem _ mem,v⟩

private theorem type_image {w : Symbols} {g out : Graph} {es : Maplets} {i j : Id}
    {old : CanonicalTerm} (world : DecodesTypes w out)
    (action : TypeInstantiation.TermImage g es out i j) (src : HasTerm w g i old) :
    HasTerm w out j ((SourceSubstitution.typeOnlySubstitution (TypeInstantiation.sourceEntries w.type es)).apply old) := by
  change TermAt w.type w.constant out j
    ((SourceSubstitution.typeOnlySubstitution (TypeInstantiation.sourceEntries w.type es)).raw.applyDB old.term)
  rw [← TypeInstantiation.mapDB_exact]
  exact action w.operator w.type w.constant world.model old.term src

theorem instType_refines {w : Symbols} {g out : Graph} {es : Maplets} {p result : Parts} {a : Theorem}
    (ops : BindingOps) {allowed : Array Id} (world : DecodesTypes w out)
    (rep : Represents w g allowed p a) (live : LiveParts w g allowed p)
    (ran : fireWith ops allowed g (.instType es) [p] = some (out,result)) :
    Extends g out ∧ ∃ th,
      (InferenceRequest.instType (TypeInstantiation.sourceEntries w.type es) a).check = some th ∧
      Represents w out allowed result th := by
  obtain ⟨⟨h,rs⟩,rewritten,sent⟩ := Option.bind_eq_some_iff.mp ran
  cases rs with
  | nil => contradiction
  | cons c hs =>
    cases Option.some.inj sent
    obtain ⟨ext,acts⟩ := TypeInstantiation.substituteTypes_sound rewritten
    cases acts with
    | cons root hyps =>
      let σ := SourceSubstitution.typeOnlySubstitution (TypeInstantiation.sourceEntries w.type es)
      have old := rep.later live ext
      refine ⟨ext,substituteTheorem σ a,rfl,type_image world root rep.conclusion,?_,old.support⟩
      intro t
      change t ∈ a.sequent.hyp.image σ.apply ↔ ∃ j ∈ hs, HasTerm w out j t
      rw [Finset.mem_image]
      constructor
      · rintro ⟨v,m,rfl⟩
        obtain ⟨i,mem,src⟩ := (rep.hypotheses _).mp m
        obtain ⟨j,hj,mapped⟩ := leftMember hyps mem
        exact ⟨j,hj,type_image world mapped src⟩
      · rintro ⟨j,hj,target⟩
        obtain ⟨i,mem,mapped⟩ := rightMember hyps hj
        obtain ⟨v,read⟩ := live.hypotheses i mem
        exact ⟨v,(rep.hypotheses _).mpr ⟨i,mem,read⟩,term_unique (type_image world mapped read) target⟩

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeInference
