module

public import Mettapedia.GSLT.Compilation.Hosting.ScopedBagHosting
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.DeclarationExchange
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.FrameContinuation

/-!
# Symbolic interchange of the compiled scoped reactions

The endpoint comparison sends the two fresh declaration blocks to
their respective positions in the other run. It retains every
occurrence label and the whole equation list up to permutation,
without choosing a solution to compare the two states.
-/


@[expose] public section

set_option autoImplicit false
-- Proof elaboration sees through the canonical firing's dependent result frame.
set_option backward.isDefEq.respectTransparency false

namespace Mettapedia.GSLT.Compilation.Hosting.ScopedBagInterchange

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax
open RuleSyntax.Contextual (Terms extend weakenNames canonicalOpening)
open RuleSyntax.Contextual.DeclarationExchange (exchange)
open Interface (Frames)
open Interface.Frames (Frame)
open Soup

variable {S : Signature} {P : Presentation S}

local notation "W" => weakenNames S
local notation "O" => canonicalOpening S
local notation "XF" => knowledgeOf P.similarity
local notation "inst" => instantiateObservation

def Plan.takeEquations (p : Plan P) (s : SoupState S) :
    EquationStore (Terms S (extend S s.frame p.reaction.frame)) :=
  (p.reaction.take.zip p.take).map fun (t,o) =>
    (inst (O s.frame p.reaction.frame) (P.former.obs t),inst (W s.frame p.reaction.frame) (s.label o))

theorem Plan.result_knowledge (p : Plan P) (s : SoupState S) :
    (p.result s).knowledge = Frames.applyStore XF (W s.frame p.reaction.frame) s.knowledge ++
      p.takeEquations s := by
  let opening := inst (O s.frame p.reaction.frame)
  let entry := inst (W s.frame p.reaction.frame)
  let before := Frames.applyStore XF (W s.frame p.reaction.frame) s.knowledge
  let matched := List.zipWith (fun a b => (a,entry (s.label b)))
    ((p.reaction.take.map P.former.obs).map opening) p.take
  change List.append (List.append (List.append before matched) []) [] = List.append before (p.takeEquations s)
  have normalized : matched = p.takeEquations s := by
    dsimp only [matched,Plan.takeEquations]
    rw [List.map_map,List.zipWith_map_left,← List.map_uncurry_zip_eq_zipWith]
    rfl
  have peel : List.append (List.append before matched) [] = List.append before matched := List.append_nil _
  exact (congrArg (fun k => List.append k []) peel).trans
    (peel.trans (congrArg (List.append before) normalized))

theorem Plan.label_kept (p : Plan P) (s : SoupState S) (o : Nat) (keep : o ∉ p.make) :
    (p.result s).label o = inst (W s.frame p.reaction.frame) (s.label o) :=
  Firing.result_label_other (p.firing s) keep

private theorem Plan.label_made (p : Plan P) {s : SoupState S} {g : Grounding S s.frame}
    (known : P.similarity.Solves g s.knowledge) (ok : p.Enabled s g) {o : Nat} {t}
    (made : (o,t) ∈ p.make.zip p.reaction.make) :
    (p.result s).label o = inst (O s.frame p.reaction.frame) (P.former.obs t) := by
  let f := p.firing s
  have pair : (o,Frames.act XF f.opening (P.former.obs t)) ∈ f.selection.made.zip (f.opened XF).produce := by
    show (o,Frames.act XF f.opening (P.former.obs t)) ∈
      p.make.zip ((p.reaction.make.map P.former.obs).map (Frames.act XF f.opening))
    rw [List.map_map,List.zip_map_right]
    exact List.mem_map.mpr ⟨(o,t),made,rfl⟩
  exact Firing.result_label_made f (p.admits known ok).1 pair

/-- The order exchange of the actual two result frames. -/
abbrev exchangeAt (s : SoupState S) (p q : Plan P) :
    Assignment (q.result (p.result s)).frame.arity (p.result (q.result s)).frame.arity :=
  exchange s.frame p.reaction.frame q.reaction.frame

private theorem append_store {F G : Frame S} (f : Assignment F.arity G.arity)
    (k l : EquationStore (Terms S F)) :
    Frames.applyStore XF f (k++l) = Frames.applyStore XF f k ++ Frames.applyStore XF f l :=
  List.map_append ..

private theorem entry_block (s : SoupState S) (p q : Plan P) :
    Frames.applyStore XF (exchangeAt s p q)
      (Frames.applyStore XF (W (p.result s).frame q.reaction.frame)
        (Frames.applyStore XF (W s.frame p.reaction.frame) s.knowledge)) =
    Frames.applyStore XF (W (q.result s).frame p.reaction.frame)
      (Frames.applyStore XF (W s.frame q.reaction.frame) s.knowledge) := by
  simp only [Frames.applyStore,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro e _
  exact Prod.ext (Contextual.DeclarationExchange.on_entry s.frame p.reaction.frame q.reaction.frame e.1)
    (Contextual.DeclarationExchange.on_entry s.frame p.reaction.frame q.reaction.frame e.2)

private theorem first_block (s : SoupState S) (p q : Plan P) (kept : ∀ o ∈ p.take, o ∉ q.make) :
    Frames.applyStore XF (exchangeAt s p q)
      (Frames.applyStore XF (W (p.result s).frame q.reaction.frame) (p.takeEquations s)) =
      p.takeEquations (q.result s) := by
  simp only [Frames.applyStore,Plan.takeEquations,List.map_map,Function.comp_def]
  apply List.map_congr_left
  rintro ⟨t,o⟩ listed
  refine Prod.ext (Contextual.DeclarationExchange.on_first s.frame p.reaction.frame q.reaction.frame (P.former.obs t)) ?_
  exact (Contextual.DeclarationExchange.on_entry s.frame p.reaction.frame q.reaction.frame (s.label o)).trans
    (congrArg (inst (W (q.result s).frame p.reaction.frame))
      (q.label_kept s o (kept o (List.of_mem_zip listed).2)).symm)

private theorem second_block (s : SoupState S) (p q : Plan P) (kept : ∀ o ∈ q.take, o ∉ p.make) :
    Frames.applyStore XF (exchangeAt s p q) (q.takeEquations (p.result s)) =
      Frames.applyStore XF (W (q.result s).frame p.reaction.frame) (q.takeEquations s) := by
  simp only [Frames.applyStore,Plan.takeEquations,List.map_map,Function.comp_def]
  apply List.map_congr_left
  rintro ⟨t,o⟩ listed
  refine Prod.ext (Contextual.DeclarationExchange.on_second s.frame p.reaction.frame q.reaction.frame (P.former.obs t)) ?_
  exact (congrArg (fun u => inst (exchangeAt s p q) (inst (W (p.result s).frame q.reaction.frame) u))
    (p.label_kept s o (kept o (List.of_mem_zip listed).2))).trans
      (Contextual.DeclarationExchange.on_entry s.frame p.reaction.frame q.reaction.frame (s.label o))

/-- The whole equation word is transported, including duplicates.
Only the order of the two match equation blocks can change. -/
theorem square_equations {s : SoupState S} {g : Grounding S s.frame} {p q : Plan P}
    (first : p.Enabled s g) (second : q.Enabled s g) :
    (Frames.applyStore XF (exchangeAt s p q) (q.result (p.result s)).knowledge).Perm
      (p.result (q.result s)).knowledge := by
  rw [q.result_knowledge (p.result s),p.result_knowledge s,p.result_knowledge (q.result s),q.result_knowledge s]
  simp only [append_store]
  rw [entry_block s p q,first_block s p q (fun o hit made => second.fresh o made (first.present o hit)),
    second_block s p q (fun o hit made => first.fresh o made (second.present o hit))]
  simpa only [List.append_assoc] using List.perm_append_comm.append_left
    (Frames.applyStore XF (W (q.result s).frame p.reaction.frame)
      (Frames.applyStore XF (W s.frame q.reaction.frame) s.knowledge))

/-- Symbolic labels follow the same occurrence, before any assignment
of the entry or fresh unknowns. -/
theorem square_symbolic_labels {s : SoupState S} {g : Grounding S s.frame} {p q : Plan P}
    (known : P.similarity.Solves g s.knowledge) (first : p.Enabled s g) (second : q.Enabled s g)
    (apart : Apart p q) (o : Nat) :
    inst (exchangeAt s p q) ((q.result (p.result s)).label o) = (p.result (q.result s)).label o := by
  let A := p.reaction.frame
  let B := q.reaction.frame
  let rename := inst (exchangeAt s p q)
  let afterP := inst (W (p.result s).frame B)
  let afterQ := inst (W (q.result s).frame A)
  by_cases inP : o ∈ p.make
  · have notQ : o ∉ q.make := fun both => Finset.disjoint_left.mp apart.2
        (List.mem_toFinset.mpr inP) (List.mem_toFinset.mpr both)
    obtain ⟨t,made⟩ := exists_zip_of_mem_left (Nat.le_of_eq p.make_length) o inP
    change rename ((q.result (p.result s)).label o) = _
    exact (congrArg rename (q.label_kept (p.result s) o notQ)).trans
      ((congrArg (fun t => rename (afterP t)) (p.label_made known first made)).trans
        ((Contextual.DeclarationExchange.on_first s.frame A B (P.former.obs t)).trans
          (p.label_made (q.solves known second) (residual known second first apart.symm) made).symm))
  · by_cases inQ : o ∈ q.make
    · obtain ⟨t,made⟩ := exists_zip_of_mem_left (Nat.le_of_eq q.make_length) o inQ
      change rename ((q.result (p.result s)).label o) = _
      exact (congrArg rename (q.label_made (p.solves known first) (residual known first second apart) made)).trans
        ((Contextual.DeclarationExchange.on_second s.frame A B (P.former.obs t)).trans
          (((p.label_kept (q.result s) o inP)).trans
            (congrArg afterQ (q.label_made known second made))).symm)
    · have labelL := (q.label_kept (p.result s) o inQ).trans (congrArg afterP (p.label_kept s o inP))
      have labelR := (p.label_kept (q.result s) o inP).trans (congrArg afterQ (q.label_kept s o inQ))
      exact (congrArg rename labelL).trans
        ((Contextual.DeclarationExchange.on_entry s.frame A B (s.label o)).trans labelR.symm)

def exchangeFrame (s : SoupState S) (p q : Plan P) :
    Frames.Iso XF (q.result (p.result s)).frame (p.result (q.result s)).frame where
  hom := exchangeAt s p q
  inv := exchangeAt s q p
  inv_hom t := by
    intro close
    change P.similarity.similar (inst close (inst (exchangeAt s q p) (inst (exchangeAt s p q) t))) (inst close t)
    rw [Contextual.DeclarationExchange.inverse_on_terms s.frame p.reaction.frame q.reaction.frame t]
    exact P.similarity.equivalence.refl _
  hom_inv t := by
    intro close
    change P.similarity.similar (inst close (inst (exchangeAt s p q) (inst (exchangeAt s q p) t))) (inst close t)
    rw [Contextual.DeclarationExchange.inverse_on_terms s.frame q.reaction.frame p.reaction.frame t]
    exact P.similarity.equivalence.refl _

/-- The state-level comparison of the two results on the compiled step.
It does not itself claim either residual is admitted. On disjoint
selections, `square` supplies those edges and `squareIso_labels`
also preserves labels. No physical occurrence is renamed. -/
def squareIso {s : SoupState S} {g : Grounding S s.frame} {p q : Plan P}
    (first : p.Enabled s g) (second : q.Enabled s g) :
    (stepOf P).toStep.StateIso (q.result (p.result s)) (p.result (q.result s)) where
  frame := exchangeFrame s p q
  knowledge := by
    change Frames.Equivalent XF (Frames.applyStore XF (exchangeAt s p q) (q.result (p.result s)).knowledge)
      (p.result (q.result s)).knowledge
    exact Frames.equivalent_of_mem_iff (fun _ => (square_equations first second).mem_iff)
  rename := Equiv.refl Nat
  present := by
    change ((q.result (p.result s)).present.map (Equiv.refl Nat).toEmbedding) = (p.result (q.result s)).present
    simpa using square_present first second

theorem squareIso_labels {s : SoupState S} {g : Grounding S s.frame} {p q : Plan P}
    (known : P.similarity.Solves g s.knowledge) (first : p.Enabled s g) (second : q.Enabled s g)
    (apart : Apart p q) (o : Nat) :
    inst (squareIso first second).frame.hom ((q.result (p.result s)).label o) =
      (p.result (q.result s)).label ((squareIso first second).rename o) := by
  change inst (exchangeAt s p q) ((q.result (p.result s)).label o) = (p.result (q.result s)).label o
  exact square_symbolic_labels known first second apart o

theorem square_models {s : SoupState S} {g : Grounding S s.frame} {p q : Plan P}
    (first : p.Enabled s g) (second : q.Enabled s g) {F : Frame S}
    (candidate : Assignment (p.result (q.result s)).frame.arity F.arity) :
    Frames.Models XF candidate (p.result (q.result s)).knowledge ↔
      Frames.Models XF (Assignment.compose candidate (exchangeAt s p q))
        (q.result (p.result s)).knowledge := by
  have mapped : Frames.Equivalent XF (Frames.applyStore XF (exchangeAt s p q) (q.result (p.result s)).knowledge)
      (p.result (q.result s)).knowledge := (squareIso first second).knowledge
  exact (mapped F candidate).symm.trans
    (Frames.models_applyStore (X := XF) (exchangeAt s p q) candidate (q.result (p.result s)).knowledge)

/-- The selected square's symbolic comparison, keeping the labels
needed by arbitrary subsequent firings. -/
def squareLiveIso {s : SoupState S} {g : Grounding S s.frame} {p q : Plan P}
    (known : P.similarity.Solves g s.knowledge) (first : p.Enabled s g) (second : q.Enabled s g)
    (apart : Apart p q) :
    FrameContinuation.LiveIso XF (q.result (p.result s)) (p.result (q.result s)) where
  frame := Contextual.DeclarationExchange.iso s.frame p.reaction.frame q.reaction.frame
  present_eq := square_present first second
  equations := square_equations first second
  labels := fun o _ => square_symbolic_labels known first second apart o

/-- Carry an actual suffix of the compiled soup run across the two
selected orders. The suffix boundaries and observations are checked
rather than fed back to the matcher to find another schedule. -/
def continueAfterExchange {s : SoupState S} {g : Grounding S s.frame} {p q : Plan P}
    (known : P.similarity.Solves g s.knowledge) (first : p.Enabled s g) (second : q.Enabled s g)
    (apart : Apart p q) (suffix : (stepOf P).toStep.Run (q.result (p.result s))) :
    FrameContinuation.Playback suffix (p.result (q.result s)) :=
  FrameContinuation.follow (fun _ _ => rfl) suffix (squareLiveIso known first second apart)

end Mettapedia.GSLT.Compilation.Hosting.ScopedBagInterchange
