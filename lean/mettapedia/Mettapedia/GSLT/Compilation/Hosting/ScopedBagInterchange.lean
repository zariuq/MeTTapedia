module

public import Mettapedia.GSLT.Compilation.Hosting.Soup.Correctness

/-!
# Interchange of selected reactions in a scoped soup

The original reactions, their contextual groundings and the selected
occurrence identities are kept. Each residual opens its own fresh rule
frame in the state it actually reaches. The comparison below is of the
present occurrences and their grounded labels, not equality of the
order in which the two local frames or their equations were installed.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.ScopedBagInterchange

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Soup

variable {S : Signature} {P : Presentation S}

/-- A selected reaction: its position in the presentation's list, a grounding, and the occurrences it
takes and makes. -/
structure Plan (P : Presentation S) where
  reaction : Reaction S P.former.proc
  index : Nat
  listed : P.reactions[index]? = some reaction
  ground : Grounding S reaction.frame
  take : List Nat
  make : List Nat
  take_distinct : take.Nodup
  make_distinct : make.Nodup
  make_length : make.length = reaction.make.length

theorem Plan.member (p : Plan P) : p.reaction ∈ P.reactions :=
  List.mem_of_getElem? p.listed

/-- The site of the selected reaction in the compiled program. -/
def Plan.site (p : Plan P) : (compile P).Occurrences (P.former.reactionRule p.reaction) :=
  P.reactionSite p.listed

def Plan.firing (p : Plan P) (s : SoupState S) : SoupFiring (compile P) s :=
  reactionFiring P.former s p.reaction p.site p.take p.make

def Plan.result (p : Plan P) (s : SoupState S) : SoupState S :=
  (p.firing s).result (knowledgeOf P.similarity) s

abbrev Plan.extended (p : Plan P) {s : SoupState S} (g : Grounding S s.frame) :
    Grounding S (p.result s).frame :=
  firingGrounding P.former p.reaction g p.ground

structure Plan.Enabled (p : Plan P) (s : SoupState S) (g : Grounding S s.frame) : Prop where
  present : ∀ o ∈ p.take, o ∈ s.present
  fresh : ∀ o ∈ p.make, o ∉ s.present
  matchAt : List.Forall₂ (fun t o => P.similarity.similar
    (P.former.obs (instantiate p.ground t)) (instantiateObservation g (s.label o))) p.reaction.take p.take

theorem Plan.admits (p : Plan P) {s : SoupState S} {g : Grounding S s.frame}
    (known : P.similarity.Solves g s.knowledge) (ok : p.Enabled s g) :
    (p.firing s).Admits (knowledgeOf P.similarity) s :=
  reactionFiring_admits P.similarity P.former p.reaction p.site
    known p.ground p.take_distinct ok.present ok.matchAt p.make_distinct ok.fresh p.make_length

theorem Plan.steps (p : Plan P) {s : SoupState S} {g : Grounding S s.frame}
    (known : P.similarity.Solves g s.knowledge) (ok : p.Enabled s g) :
    (soupTarget P).Step s (p.result s) :=
  (soupTarget_step P).mpr ⟨p.firing s,p.admits known ok,rfl⟩

theorem Plan.solves (p : Plan P) {s : SoupState S} {g : Grounding S s.frame}
    (known : P.similarity.Solves g s.knowledge) (ok : p.Enabled s g) :
    P.similarity.Solves (p.extended g) (p.result s).knowledge :=
  reactionFiring_solves P.similarity P.former p.reaction p.site
    known p.ground p.make ok.matchAt

theorem Plan.present_eq (p : Plan P) (s : SoupState S) :
    (p.result s).present = (s.present \ p.take.toFinset) ∪ p.make.toFinset := rfl

theorem Plan.labels (p : Plan P) {s : SoupState S} {g : Grounding S s.frame}
    (known : P.similarity.Solves g s.knowledge) (ok : p.Enabled s g) :
    (∀ o, o ∉ p.make → instantiateObservation (p.extended g) ((p.result s).label o) =
      instantiateObservation g (s.label o)) ∧
    p.make.map (fun o => instantiateObservation (p.extended g) ((p.result s).label o)) =
      p.reaction.make.map (fun t => P.former.obs (instantiate p.ground t)) :=
  reactionFiring_labels P.similarity P.former p.reaction p.site
    g p.ground (p.admits known ok).1

def Apart (p q : Plan P) : Prop :=
  Disjoint p.take.toFinset q.take.toFinset ∧ Disjoint p.make.toFinset q.make.toFinset

theorem Apart.symm {p q : Plan P} (both : Apart p q) : Apart q p :=
  ⟨both.1.symm,both.2.symm⟩

/-- Transport the original selection and grounding over the other firing,
without reconsidering equal-valued siblings or taking a produced member. -/
theorem residual {s : SoupState S} {g : Grounding S s.frame} {p q : Plan P}
    (known : P.similarity.Solves g s.knowledge) (first : p.Enabled s g) (second : q.Enabled s g)
    (apart : Apart p q) : q.Enabled (p.result s) (p.extended g) := by
  refine ⟨?_,?_,?_⟩
  · intro o taken
    rw [p.present_eq]
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨second.present o taken,fun shared =>
      Finset.disjoint_left.mp apart.1 shared (List.mem_toFinset.mpr taken)⟩)
  · intro o made appeared
    rw [p.present_eq,Finset.mem_union] at appeared
    rcases appeared with old | new_
    · exact second.fresh o made (Finset.mem_sdiff.mp old).1
    · exact Finset.disjoint_left.mp apart.2 new_ (List.mem_toFinset.mpr made)
  · obtain ⟨len,matched⟩ := List.forall₂_iff_zip.mp second.matchAt
    apply List.forall₂_iff_zip.mpr ⟨len,?_⟩
    intro t o m
    have old := second.present o (List.of_mem_zip m).2
    rw [(p.labels known first).1 o (fun new_ => first.fresh o new_ old)]
    exact matched m

theorem square_present {s : SoupState S} {g : Grounding S s.frame} {p q : Plan P}
    (first : p.Enabled s g) (second : q.Enabled s g) :
    (q.result (p.result s)).present = (p.result (q.result s)).present := by
  ext o
  simp only [Plan.present_eq,Finset.mem_union,Finset.mem_sdiff,List.mem_toFinset]
  have putP : o ∈ p.make → o ∉ q.take := fun made taken => first.fresh o made (second.present o taken)
  have putQ : o ∈ q.make → o ∉ p.take := fun made taken => second.fresh o made (first.present o taken)
  tauto

private theorem Plan.same_made (p : Plan P) {s t : SoupState S}
    {g : Grounding S s.frame} {h : Grounding S t.frame}
    (ks : P.similarity.Solves g s.knowledge) (kt : P.similarity.Solves h t.knowledge)
    (a : p.Enabled s g) (b : p.Enabled t h) {o : Nat} (made : o ∈ p.make) :
    instantiateObservation (p.extended g) ((p.result s).label o) =
      instantiateObservation (p.extended h) ((p.result t).label o) :=
  List.map_inj_left.mp ((p.labels ks a).2.trans (p.labels kt b).2.symm) o made

theorem square_labels {s : SoupState S} {g : Grounding S s.frame} {p q : Plan P}
    (known : P.similarity.Solves g s.knowledge) (first : p.Enabled s g) (second : q.Enabled s g)
    (apart : Apart p q) (o : Nat) :
    instantiateObservation (q.extended (p.extended g)) ((q.result (p.result s)).label o) =
      instantiateObservation (p.extended (q.extended g)) ((p.result (q.result s)).label o) := by
  have afterP := residual known first second apart
  have afterQ := residual known second first apart.symm
  have kp := p.solves known first
  have kq := q.solves known second
  by_cases madeP : o ∈ p.make
  · have notQ : o ∉ q.make := fun both => Finset.disjoint_left.mp apart.2
        (List.mem_toFinset.mpr madeP) (List.mem_toFinset.mpr both)
    rw [(q.labels kp afterP).1 o notQ]
    exact p.same_made known kq first afterQ madeP
  · rw [(p.labels kq afterQ).1 o madeP]
    by_cases madeQ : o ∈ q.make
    · exact q.same_made kp known afterP second madeQ
    · rw [(q.labels kp afterP).1 o madeQ,(p.labels known first).1 o madeP,(q.labels known second).1 o madeQ]

/-- A diamond on actual firings of the compiled binder-aware program.
It does not equate chronological effects or discard the identity of
an occurrence just because readings give it a similar label. -/
theorem square {s : SoupState S} {g : Grounding S s.frame} {p q : Plan P}
    (known : P.similarity.Solves g s.knowledge) (first : p.Enabled s g) (second : q.Enabled s g)
    (apart : Apart p q) :
    (soupTarget P).Step s (p.result s) ∧ (soupTarget P).Step s (q.result s) ∧
    (soupTarget P).Step (p.result s) (q.result (p.result s)) ∧
    (soupTarget P).Step (q.result s) (p.result (q.result s)) ∧
    (q.result (p.result s)).present = (p.result (q.result s)).present ∧
    ∀ o, instantiateObservation (q.extended (p.extended g)) ((q.result (p.result s)).label o) =
      instantiateObservation (p.extended (q.extended g)) ((p.result (q.result s)).label o) :=
  ⟨p.steps known first,q.steps known second,q.steps (p.solves known first) (residual known first second apart),
    p.steps (q.solves known second) (residual known second first apart.symm),
    square_present first second,square_labels known first second apart⟩

/-- For readable endpoints, the canonical equality transports to
any solutions of their respective knowledge. An observer retaining
labels at live occurrences need not select the same solution. -/
theorem square_readings {s : SoupState S} {g : Grounding S s.frame} {p q : Plan P}
    (known : P.similarity.Solves g s.knowledge) (first : p.Enabled s g) (second : q.Enabled s g)
    (apart : Apart p q) {left right : Nat → ClosedTerm S P.former.proc}
    (readL : P.Reads (q.result (p.result s)) left) (readR : P.Reads (p.result (q.result s)) right)
    {l : Grounding S (q.result (p.result s)).frame} {r : Grounding S (p.result (q.result s)).frame}
    (solvesL : P.similarity.Solves l (q.result (p.result s)).knowledge)
    (solvesR : P.similarity.Solves r (p.result (q.result s)).knowledge)
    (o : Nat) (live : o ∈ (q.result (p.result s)).present) :
    P.similarity.similar (instantiateObservation l ((q.result (p.result s)).label o))
      (instantiateObservation r ((p.result (q.result s)).label o)) := by
  have keep : o ∈ (p.result (q.result s)).present := (square_present first second) ▸ live
  have canonL := readL.determined _ (q.solves (p.solves known first) (residual known first second apart)) o live
  have canonR := readR.determined _ (p.solves (q.solves known second) (residual known second first apart.symm)) o keep
  have same := square_labels known first second apart o
  have both : P.similarity.similar (P.former.obs (left o)) (P.former.obs (right o)) :=
    P.similarity.equivalence.trans (P.similarity.equivalence.symm canonL) (same.symm ▸ canonR)
  exact P.similarity.equivalence.trans (readL.determined l solvesL o live)
    (P.similarity.equivalence.trans both (P.similarity.equivalence.symm (readR.determined r solvesR o keep)))

end Mettapedia.GSLT.Compilation.Hosting.ScopedBagInterchange
