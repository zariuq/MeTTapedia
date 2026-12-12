module

public import Mettapedia.GSLT.Compilation.Hosting.ScopedBagInterchange

/-!
# Independent source reactions choose distinct occurrences in a scoped soup

Heat the held soup once, using the existing silent steps. Split its live
occurrences according to the two requested reaction instances. Use the
original canonical openings of the compiled reactions, not a first-order
encoding of their binder arguments. Both residuals keep that selection.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.ScopedBagInterchange

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Soup

variable {S : Signature} {P : Presentation S}

theorem Plan.holds_replace (p : Plan P) (adm : P.Admissible)
    {s : SoupState S} {g : Grounding S s.frame}
    (known : P.similarity.Solves g s.knowledge) (ok : p.Enabled s g)
    {rest : Multiset P.MemberClass}
    (holds : P.Holds s (P.takenClasses p.reaction p.ground + rest)) :
    P.Holds (p.result s) (P.madeSoup p.reaction p.ground + rest) := by
  obtain ⟨value,reads,total⟩ := holds
  obtain ⟨h,next,takes,reading,before,after⟩ :=
    adm.reaction_result reads (p.firing s) p.member rfl (p.admits known ok)
  have length := (List.forall₂_iff_zip.mp ok.matchAt).1
  have matched : ∀ t ∈ p.reaction.take, P.Similar (instantiate h t) (instantiate p.ground t) := by
    intro t hit
    obtain ⟨o,pair⟩ := exists_zip_of_mem_left (Nat.le_of_eq length) t hit
    have old := reads.determined g known o (ok.present o (List.of_mem_zip pair).2)
    have chosen := P.similarity.equivalence.trans ((List.forall₂_iff_zip.mp ok.matchAt).2 pair) old
    exact P.similarity.equivalence.trans ((List.forall₂_iff_zip.mp takes).2 pair)
      (P.similarity.equivalence.symm chosen)
  have sameTake : P.takenClasses p.reaction h = P.takenClasses p.reaction p.ground := by
    unfold Presentation.takenClasses
    exact congrArg Multiset.ofList (List.map_congr_left fun t hit =>
      P.classOf_eq_iff.mpr (matched t hit))
  rw [total,sameTake] at before
  exact ⟨next,reading,by
    simpa only [Plan.result,adm.madeSoup_eq p.member matched,← add_left_cancel before] using after⟩

private theorem choose_from {s : SoupState S} {g : Grounding S s.frame}
    {value : Nat → ClosedTerm S P.former.proc} (reads : P.Reads s value)
    (known : P.similarity.Solves g s.knowledge)
    (x : Reaction S P.former.proc) (member : x ∈ P.reactions) (h : Grounding S x.frame)
    (pool avoid : Finset Nat) (available : pool ⊆ s.present) (reserved : s.present ⊆ avoid)
    (rest : Multiset P.MemberClass)
    (inventory : pool.val.map (fun o => P.classOf (value o)) = P.takenClasses x h + rest) :
    ∃ choice : Plan P, choice.reaction = x ∧ HEq choice.ground h ∧ choice.Enabled s g ∧
      choice.take.toFinset ⊆ pool ∧ Disjoint avoid choice.make.toFinset ∧
      (pool \ choice.take.toFinset).val.map (fun o => P.classOf (value o)) = rest ∧
      P.takenClasses choice.reaction choice.ground = P.takenClasses x h ∧
      P.madeSoup choice.reaction choice.ground = P.madeSoup x h := by
  obtain ⟨taken,nodup,inside,mapped,remaining⟩ :=
    exists_selection (fun o => P.classOf (value o)) _ pool rest inventory
  obtain ⟨made,len,unique,fresh⟩ := exists_fresh avoid x.make.length
  have labels := forall₂_of_map_eq mapped.symm
  have matched : List.Forall₂ (fun t o => P.similarity.similar
      (P.former.obs (instantiate h t)) (instantiateObservation g (s.label o))) x.take taken := by
    apply List.forall₂_iff_zip.mpr ⟨(List.forall₂_iff_zip.mp labels).1,?_⟩
    intro t o pair
    have same := P.classOf_eq_iff.mp ((List.forall₂_iff_zip.mp labels).2 pair)
    exact P.similarity.equivalence.trans same (P.similarity.equivalence.symm
      (reads.determined g known o (available (inside o (List.of_mem_zip pair).2))))
  obtain ⟨index,listed⟩ := List.mem_iff_getElem?.mp member
  refine ⟨⟨x,index,listed,h,taken,made,nodup,unique,len⟩,rfl,HEq.rfl,
    ⟨fun o found => available (inside o found),fun o found live => fresh o found (reserved live),matched⟩,
    fun o hit => inside o (List.mem_toFinset.mp hit),?_,remaining,rfl,rfl⟩
  exact Finset.disjoint_left.mpr fun o held chosen => fresh o (List.mem_toFinset.mp chosen) held

/-- Two source reaction instances whose takes fit side by side in the
held soup have one common preparation, two selected compiled firings
and two successful residuals on the scoped step. Both results hold the
joint source successor. The run observations still distinguish which
occurrences each firing took, even when two labels are similar. -/
theorem independent_reactions (adm : P.Admissible) {s : SoupState S}
    (x y : Reaction S P.former.proc) (inX : x ∈ P.reactions) (inY : y ∈ P.reactions)
    (hx : Grounding S x.frame) (hy : Grounding S y.frame) (rest : Multiset P.MemberClass)
    (held : P.Holds s (P.takenClasses x hx + P.takenClasses y hy + rest)) :
    ∃ ready : SoupState S,
      Relation.ReflTransGen (P.Silent (P.takenClasses x hx + P.takenClasses y hy + rest)) s ready ∧
      ∃ (g : Grounding S ready.frame) (p q : Plan P),
        P.similarity.Solves g ready.knowledge ∧ p.Enabled ready g ∧ q.Enabled ready g ∧ Apart p q ∧
        p.reaction = x ∧ q.reaction = y ∧ HEq p.ground hx ∧ HEq q.ground hy ∧
        P.Holds (p.result ready) (P.madeSoup x hx + P.takenClasses y hy + rest) ∧
        P.Holds (q.result ready) (P.takenClasses x hx + P.madeSoup y hy + rest) ∧
        P.Holds (q.result (p.result ready)) (P.madeSoup x hx + P.madeSoup y hy + rest) ∧
        P.Holds (p.result (q.result ready)) (P.madeSoup x hx + P.madeSoup y hy + rest) := by
  obtain ⟨ready,value,pre,reads,total,heated⟩ := adm.heats_below _ held (Nat.lt_succ_self _)
  have sum : (∑ o ∈ ready.present, P.soup (value o)) =
      ready.present.val.map (fun o => P.classOf (value o)) :=
    (Finset.sum_congr rfl fun o live => P.soup_of_isMember (heated o live)).trans (sum_singleton _ _)
  obtain ⟨g,known⟩ := reads.solvable
  obtain ⟨p,eqP,groundP,canP,_,_,remaining,takesP,makesP⟩ :=
    choose_from reads known x inX hx ready.present ready.present (Finset.Subset.refl _)
      (Finset.Subset.refl _) _ (by simpa [add_assoc] using sum.symm.trans total)
  obtain ⟨q,eqQ,groundQ,canQ,subQ,avoidQ,_,takesQ,makesQ⟩ :=
    choose_from reads known y inY hy (ready.present \ p.take.toFinset) (ready.present ∪ p.make.toFinset)
      Finset.sdiff_subset Finset.subset_union_left rest remaining
  have apart : Apart p q :=
    ⟨Finset.disjoint_left.mpr (fun _ a b => (Finset.mem_sdiff.mp (subQ b)).2 a),
      Finset.disjoint_left.mpr (fun _ a b => Finset.disjoint_left.mp avoidQ (Finset.mem_union_right _ a) b)⟩
  have entry : P.Holds ready (P.takenClasses x hx + P.takenClasses y hy + rest) :=
    ⟨value,reads,total⟩
  have postP := p.holds_replace adm known canP (rest := P.takenClasses y hy + rest)
    (by simpa [takesP,add_assoc] using entry)
  have postQ := q.holds_replace adm known canQ (rest := P.takenClasses x hx + rest)
    (by simpa [takesQ,add_assoc,add_comm,add_left_comm] using entry)
  have postPQ := q.holds_replace adm (p.solves known canP) (residual known canP canQ apart)
    (rest := P.madeSoup x hx + rest) (by simpa [takesQ,makesP,add_assoc,add_comm,add_left_comm] using postP)
  have postQP := p.holds_replace adm (q.solves known canQ) (residual known canQ canP apart.symm)
    (rest := P.madeSoup y hy + rest) (by simpa [takesP,makesQ,add_assoc,add_comm,add_left_comm] using postQ)
  exact ⟨ready,pre,g,p,q,known,canP,canQ,apart,eqP,eqQ,groundP,groundQ,
    by simpa [makesP,add_assoc] using postP,
    by simpa [makesQ,add_assoc,add_comm,add_left_comm] using postQ,
    by simpa [makesQ,add_assoc,add_comm,add_left_comm] using postPQ,
    by simpa [makesP,add_assoc] using postQP⟩

end Mettapedia.GSLT.Compilation.Hosting.ScopedBagInterchange
