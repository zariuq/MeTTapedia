module

public import Mettapedia.GSLT.Compilation.Hosting.Soup.Semantics

/-!
# Firings of the rule of a reaction, at every presentation

Facts about the step of a compiled soup presentation that hold for every bag former, every similarity and every
reaction; the heating rule and the two clearing rules are rules of reactions too (`BagFormer.heat`,
`BagFormer.clearBag`, `BagFormer.clearUnit`).

* **Solutions of the knowledge** (`Similarity.Solves`): a grounding that makes the two sides of every equation
  similar. A store with such a grounding is solvable (`Similarity.solvable_of_solves`). The converse needs a closed
  term of every sort (`Similarity.exists_solves`); without one it fails (`Similarity.solvable_of_empty_sort`: when
  some sort has no closed term, every store is solvable).
* **Reading a state** (`Presentation.Reads`): the knowledge has a solution, and every solution gives each present
  occurrence a label similar to one closed soup term, the value of the occurrence.
* **What a firing does** (`Presentation.Reads.fires`): an admitted firing of the rule of a determined reaction
  (`Presentation.Determines`) at a read state takes occurrences whose values are similar to an instance of the
  taken members, and makes occurrences whose values are that instance of the made members; the result is read.
  `Outcome.sums` accounts for any additive quantity of the values.
* **When a firing exists** (`reaction_fires`): at distinct present occurrences whose labels a solution of the
  knowledge makes similar to an instance of the taken members. `canonical_admits` reduces admission of the
  canonically opened rule to the solvability of its information.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Soup

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits (Enabled fire)
open Interface.Frames (Frame)

variable {S : Signature}

/-- **States** of the step of a soup presentation: a frame, its knowledge, the present occurrences and their labels. -/
abbrev SoupState (S : Signature) := RuleSyntax.State (RuleSyntax.Contextual.Terms S) ℕ

/-- **Firings** of a program at a state. -/
abbrev SoupFiring (Prog : RuleSyntax.Program (RuleSyntax.Contextual.Terms S)) (s : SoupState S) :=
  RuleSyntax.Firing ℕ (RuleSyntax.Contextual.declarations S) Prog s.frame

/-! ## Lists -/

section Lists

variable {α β γ : Type*}

/-- Every element of the shorter of two lists stands beside one of the other. -/
theorem exists_zip_of_mem_left : ∀ {l₁ : List α} {l₂ : List β}, l₁.length ≤ l₂.length → ∀ a ∈ l₁,
    ∃ b, (a, b) ∈ l₁.zip l₂
  | [], _, _, _, inside => nomatch inside
  | _ :: _, [], short, _, _ => absurd short (by simp)
  | x :: l₁, y :: l₂, short, a, inside => by
      rcases List.mem_cons.mp inside with rfl | later
      · exact ⟨y, List.mem_cons_self⟩
      · obtain ⟨b, pair⟩ := exists_zip_of_mem_left (Nat.le_of_succ_le_succ short) a later
        exact ⟨b, List.mem_cons_of_mem _ pair⟩

/-- Two lists with the same image: every element of the first stands beside one with the same image. -/
theorem exists_zip_of_map_eq {f : α → γ} {g : β → γ} : ∀ {l₁ : List α} {l₂ : List β}, l₁.map f = l₂.map g →
    ∀ a ∈ l₁, ∃ b, (a, b) ∈ l₁.zip l₂ ∧ f a = g b
  | [], _, _, _, inside => nomatch inside
  | _ :: _, [], same, _, _ => nomatch same
  | x :: l₁, y :: l₂, same, a, inside => by
      rw [List.map_cons, List.map_cons, List.cons.injEq] at same
      rcases List.mem_cons.mp inside with rfl | later
      · exact ⟨y, List.mem_cons_self, same.1⟩
      · obtain ⟨b, pair, image⟩ := exists_zip_of_map_eq same.2 a later
        exact ⟨b, List.mem_cons_of_mem _ pair, image⟩

/-- New identities with given values, the present identities keeping theirs. -/
theorem exists_values (present : Finset ℕ) (value : ℕ → α) : ∀ (made : List ℕ) (values : List α), made.Nodup →
    made.length = values.length → (∀ o ∈ made, o ∉ present) →
    ∃ value' : ℕ → α, (∀ o ∈ present, value' o = value o) ∧ made.map value' = values
  | [], [], _, _, _ => ⟨value, fun _ _ => rfl, rfl⟩
  | [], _ :: _, _, lengths, _ => nomatch lengths
  | _ :: _, [], _, lengths, _ => nomatch lengths
  | o :: made, v :: values, nodup, lengths, fresh => by
      obtain ⟨value', kept, mapped⟩ := exists_values present value made values (List.nodup_cons.mp nodup).2
        (Nat.succ.inj lengths) (fun x inside => fresh x (List.mem_cons_of_mem _ inside))
      refine ⟨fun x => if x = o then v else value' x, fun x inside => ?_, ?_⟩
      · have other : x ≠ o := fun same => fresh o List.mem_cons_self (same ▸ inside)
        simp only [other, ite_false]
        exact kept x inside
      · rw [List.map_cons, ← mapped]
        congr 1
        · simp
        · refine List.map_congr_left fun x inside => ?_
          have other : x ≠ o := fun same => (List.nodup_cons.mp nodup).1 (same ▸ inside)
          simp only [other, ite_false]

/-- Fresh identities, as many as wanted. -/
theorem exists_fresh (present : Finset ℕ) (n : ℕ) :
    ∃ made : List ℕ, made.length = n ∧ made.Nodup ∧ ∀ o ∈ made, o ∉ present := by
  refine ⟨List.range' (present.sup id + 1) n, by simp, List.nodup_range', fun o inside present' => ?_⟩
  have bound : o ≤ present.sup id := Finset.le_sup (f := id) present'
  have low := (List.mem_range'_1.mp inside).1
  omega

/-- A multiset of images of a finite set that contains a list of targets: distinct elements of the set with those
images, the others having the remaining images. -/
theorem exists_selection [DecidableEq α] (f : α → β) : ∀ (targets : List β) (present : Finset α)
    (rest : Multiset β), present.val.map f = (targets : Multiset β) + rest →
    ∃ taken : List α, taken.Nodup ∧ (∀ o ∈ taken, o ∈ present) ∧ taken.map f = targets ∧
      (present \ taken.toFinset).val.map f = rest
  | [], present, rest, images => ⟨[], List.nodup_nil, (fun _ inside => nomatch inside), rfl, by
      simpa using images⟩
  | b :: targets, present, rest, images => by
      have found : b ∈ present.val.map f := by
        rw [images]
        exact Multiset.mem_add.mpr (.inl (Multiset.mem_coe.mpr List.mem_cons_self))
      obtain ⟨o, member, rfl⟩ := Multiset.mem_map.mp found
      have member' : o ∈ present := member
      have split : present.val.map f = f o ::ₘ (present.erase o).val.map f := by
        rw [← Multiset.map_cons f o, ← Finset.insert_val_of_notMem (Finset.notMem_erase o present),
          Finset.insert_erase member']
      have others : (present.erase o).val.map f = (targets : Multiset β) + rest := by
        rw [split, ← Multiset.cons_coe, Multiset.cons_add] at images
        exact (Multiset.cons_inj_right _).mp images
      obtain ⟨taken, nodup, inside, mapped, remaining⟩ := exists_selection f targets (present.erase o) rest others
      refine ⟨o :: taken, List.nodup_cons.mpr ⟨fun again => (Finset.mem_erase.mp (inside o again)).1 rfl, nodup⟩,
        fun x at' => ?_, by rw [List.map_cons, mapped], ?_⟩
      · rcases List.mem_cons.mp at' with rfl | later
        · exact member'
        · exact Finset.mem_of_mem_erase (inside x later)
      · have same : present \ (o :: taken).toFinset = present.erase o \ taken.toFinset := by
          ext x
          simp only [Finset.mem_sdiff, List.mem_toFinset, List.mem_cons, Finset.mem_erase, not_or]
          tauto
        rw [same]
        exact remaining

/-- A pair with a one-element list on the left has a one-element list on the right. -/
theorem forall₂_singleton_left {R : α → β → Prop} {a : α} {l : List β}
    (related : List.Forall₂ R [a] l) : ∃ b, l = [b] ∧ R a b := by
  cases related with
  | cons head tail =>
      cases tail
      exact ⟨_, rfl, head⟩

/-- Two lists of one length whose paired elements have the same images have the same image. -/
theorem map_eq_of_zip {f : α → γ} {g : β → γ} : ∀ {l₁ : List α} {l₂ : List β}, l₁.length = l₂.length →
    (∀ a b, (a, b) ∈ l₁.zip l₂ → f a = g b) → l₁.map f = l₂.map g
  | [], [], _, _ => rfl
  | [], _ :: _, lengths, _ => nomatch lengths
  | _ :: _, [], lengths, _ => nomatch lengths
  | x :: l₁, y :: l₂, lengths, paired => by
      rw [List.map_cons, List.map_cons, paired x y List.mem_cons_self,
        map_eq_of_zip (Nat.succ.inj lengths) fun a b inside => paired a b (List.mem_cons_of_mem _ inside)]

/-- Paired elements related through two maps into a quantity the relation preserves have the same quantities. -/
theorem map_eq_of_forall₂ {R : α → β → Prop} {F : α → γ} {G : β → γ} (preserved : ∀ a b, R a b → F a = G b) :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → l₁.map F = l₂.map G
  | _, _, .nil => rfl
  | _, _, .cons head tail => by
      rw [List.map_cons, List.map_cons, preserved _ _ head, map_eq_of_forall₂ preserved tail]

/-- Two lists with the same images pair elements with the same image. -/
theorem forall₂_of_map_eq {f : α → γ} {g : β → γ} : ∀ {l₁ : List α} {l₂ : List β}, l₁.map f = l₂.map g →
    List.Forall₂ (fun a b => f a = g b) l₁ l₂
  | [], [], _ => .nil
  | [], _ :: _, same => nomatch same
  | _ :: _, [], same => nomatch same
  | x :: l₁, y :: l₂, same => by
      rw [List.map_cons, List.map_cons, List.cons.injEq] at same
      exact .cons same.1 (forall₂_of_map_eq same.2)

/-- The sum of the singletons of a list is the list, as a multiset. -/
theorem sum_map_singleton (f : α → β) : ∀ l : List α,
    (l.map fun a => ({f a} : Multiset β)).sum = Multiset.ofList (l.map f)
  | [] => rfl
  | a :: l => by
      rw [List.map_cons, List.sum_cons, sum_map_singleton f l, List.map_cons, ← Multiset.cons_coe,
        Multiset.singleton_add]

/-- The sum of the singletons over a finite set is its image, as a multiset. -/
theorem sum_singleton (f : α → β) (present : Finset α) :
    ∑ o ∈ present, ({f o} : Multiset β) = present.val.map f := by
  have split : (present.val.map fun o => ({f o} : Multiset β)) =
      (present.val.map f).map fun b => ({b} : Multiset β) := (Multiset.map_map _ _ _).symm
  show (present.val.map fun o => ({f o} : Multiset β)).sum = present.val.map f
  rw [split, Multiset.sum_map_singleton]

end Lists

/-! ## The knowledge of a similarity -/

/-- Instantiation fixes closed terms. -/
theorem instantiate_closed (h : Assignment (noUnknowns S) (noUnknowns S)) {Γ : Ctx S} {s : S.Srt}
    (t : Term (signature S (noUnknowns S)) Γ s) : instantiate h t = t := by
  have only : h = generator (noUnknowns S) := funext fun e => nomatch e
  rw [only]
  exact instantiate_identity t

theorem instantiateObservation_closed (h : Assignment (noUnknowns S) (noUnknowns S))
    (o : Observation S (noUnknowns S)) : instantiateObservation h o = o := by
  rcases o with ⟨Γ, s, t⟩
  show (⟨Γ, s, instantiate h t⟩ : Observation S (noUnknowns S)) = ⟨Γ, s, t⟩
  rw [instantiate_closed]

namespace Similarity

variable (K : Similarity S)

/-- **A grounding solves a store**: it makes the two sides of every equation similar. -/
def Solves {F : Frame S} (g : Grounding S F) (store : EquationStore (Observation S F.arity)) : Prop :=
  ∀ e ∈ store, K.similar (instantiateObservation g e.1) (instantiateObservation g e.2)

/-- A solution into a later frame, followed by a grounding of that frame, solves the store. -/
theorem solves_of_models {F B : Frame S} {σ : Assignment F.arity B.arity}
    {store : EquationStore (Observation S F.arity)} (solved : (knowledgeOf K).Models σ store)
    (h : Grounding S B) : K.Solves (Assignment.compose h σ) store := by
  intro e member
  have similar : K.similar (instantiateObservation h (instantiateObservation σ e.1))
      (instantiateObservation h (instantiateObservation σ e.2)) := solved e member h
  rwa [instantiateObservation_comp, instantiateObservation_comp] at similar

/-- A grounding that solves a store is a solution into the frame with no unknowns. -/
theorem models_of_solves {F : Frame S} {g : Grounding S F} {store : EquationStore (Observation S F.arity)}
    (solved : K.Solves g store) : (knowledgeOf K).Models (a := F) (b := groundFrame S) g store := by
  intro e member h
  show K.similar (instantiateObservation h (instantiateObservation g e.1))
    (instantiateObservation h (instantiateObservation g e.2))
  rw [instantiateObservation_closed, instantiateObservation_closed]
  exact solved e member

/-- **A store with a grounding that solves it is solvable.** -/
theorem solvable_of_solves {F : Frame S} {g : Grounding S F} {store : EquationStore (Observation S F.arity)}
    (solved : K.Solves g store) : (knowledgeOf K).Solvable store :=
  ⟨groundFrame S, g, K.models_of_solves solved⟩

end Similarity

/-- The renaming out of the empty context. -/
def emptyRen (T : Signature) (Γ : Ctx T) : Ren T [] Γ := fun _ v => nomatch v

/-- A grounding of every frame, from a closed term of every sort. -/
noncomputable def someGrounding (inhabited : ∀ s : S.Srt, Nonempty (ClosedTerm S s)) (F : Frame S) :
    Grounding S F :=
  fun i => rename (emptyRen _ _) (Classical.choice (inhabited (F.arity i).2))

/-- **Solvability is grounding**, when every sort has a closed term. -/
theorem Similarity.exists_solves (K : Similarity S) (inhabited : ∀ s : S.Srt, Nonempty (ClosedTerm S s))
    {F : Frame S} {store : EquationStore (Observation S F.arity)} (solvable : (knowledgeOf K).Solvable store) :
    ∃ g : Grounding S F, K.Solves g store := by
  obtain ⟨B, σ, solved⟩ := solvable
  exact ⟨_, K.solves_of_models solved (someGrounding inhabited B)⟩

/-- **Without a closed term of some sort, every store is solvable**: the frame with one more unknown, of that sort,
has no grounding, so every two terms are equal there. -/
theorem Similarity.solvable_of_empty_sort (K : Similarity S) {e : S.Srt} (empty : IsEmpty (ClosedTerm S e))
    {F : Frame S} (store : EquationStore (Observation S F.arity)) : (knowledgeOf K).Solvable store := by
  let N : Frame S := ⟨Unit, fun _ => ([], e)⟩
  refine ⟨RuleSyntax.Contextual.extend S F N, RuleSyntax.Contextual.weakenNames S F N, fun _ _ g => ?_⟩
  exact (empty.false (g (.inr ()))).elim

/-! ## The canonical firing -/

section Canonical

variable (K : Similarity S) {Prog : RuleSyntax.Program (RuleSyntax.Contextual.Terms S)}

/-- **The canonical opening is fresh at every state**, at the knowledge of every similarity. -/
theorem canonical_fresh (s : SoupState S) (r : RuleSyntax.Rule (RuleSyntax.Contextual.Terms S))
    (occurrence : Prog.Occurrences r) (selection : Selection ℕ) (seen : List (Finset ℕ)) :
    (RuleSyntax.Contextual.canonical (F := s.frame) r occurrence selection seen).Fresh (knowledgeOf K) s := by
  intro B g h
  obtain ⟨u, state, rule⟩ :=
    RuleSyntax.Contextual.canonical_fresh (S := S) s r occurrence selection seen B g h
  refine ⟨u, fun t mentioned => ?_, fun t inside => ?_⟩
  · have same : instantiateObservation u (instantiateObservation
        ((RuleSyntax.Contextual.declarations S).weaken
          (RuleSyntax.Contextual.canonical (F := s.frame) r occurrence selection seen).ext) t) =
        instantiateObservation g t := state t mentioned
    show ∀ g' : Assignment _ (noUnknowns S), K.similar (instantiateObservation g' (instantiateObservation u
      (instantiateObservation _ t))) (instantiateObservation g' (instantiateObservation g t))
    rw [same]
    exact fun _ => K.equivalence.refl _
  · have same : instantiateObservation u (instantiateObservation
        (RuleSyntax.Contextual.canonical (F := s.frame) r occurrence selection seen).opening t) =
        instantiateObservation h t := rule t inside
    show ∀ g' : Assignment _ (noUnknowns S), K.similar (instantiateObservation g' (instantiateObservation u
      (instantiateObservation _ t))) (instantiateObservation g' (instantiateObservation h t))
    rw [same]
    exact fun _ => K.equivalence.refl _

/-- **A canonically opened rule with no reads, checks or collects is admitted** at a well-shaped selection once its
information is solvable. -/
theorem canonical_admits {s : SoupState S} (r : RuleSyntax.Rule (RuleSyntax.Contextual.Terms S))
    (occurrence : Prog.Occurrences r) (selection : Selection ℕ) (noRead : selection.read = [])
    (noChecks : r.body.checks = []) (noCollect : r.collect = [])
    (takenNodup : selection.taken.Nodup) (madeNodup : selection.made.Nodup)
    (takeLen : r.body.take.length = selection.taken.length) (readLen : r.body.read.length = 0)
    (produceLen : r.body.produce.length = selection.made.length)
    (takenPresent : ∀ o ∈ selection.taken, o ∈ s.present)
    (madeFresh : ∀ o ∈ selection.made, o ∉ s.present)
    (solvable : (knowledgeOf K).Solvable
      ((RuleSyntax.Contextual.canonical (F := s.frame) r occurrence selection []).information (knowledgeOf K) s)) :
    (RuleSyntax.Contextual.canonical (F := s.frame) r occurrence selection []).Admits (knowledgeOf K) s := by
  refine ⟨⟨canonical_fresh K s r occurrence selection [], takenNodup, madeNodup, takeLen, ?_, produceLen,
    by simp [RuleSyntax.Contextual.canonical, noCollect]⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, solvable, ?_⟩
  · show r.body.read.length = selection.read.length
    rw [readLen, noRead]
    rfl
  · intro o inside
    exact takenPresent o (by simpa [RuleSyntax.Contextual.canonical, Selection.commit] using inside)
  · intro o inside
    simp [RuleSyntax.Contextual.canonical, Selection.commit, noRead] at inside
  · simp [RuleSyntax.Contextual.canonical, Selection.commit, noRead]
  · rw [Finset.disjoint_left]
    intro o inside
    exact madeFresh o (by simpa [RuleSyntax.Contextual.canonical, Selection.commit] using inside)
  · intro query inside
    simp [RuleSyntax.Contextual.canonical, Selection.commit] at inside
  · intro _ _ _
    have noOpenedChecks : (RuleSyntax.Firing.opened (knowledgeOf K)
        (RuleSyntax.Contextual.canonical (F := s.frame) r occurrence selection [])).checks = [] := by
      simp [RuleSyntax.Firing.opened, RuleInstance.map, RuleSyntax.Contextual.canonical, noChecks]
    have noOpenedCollect : (RuleSyntax.Firing.collectOpened (knowledgeOf K)
        (RuleSyntax.Contextual.canonical (F := s.frame) r occurrence selection [])) = [] := by
      simp [RuleSyntax.Firing.collectOpened, RuleSyntax.Contextual.canonical, noCollect]
    refine ⟨fun c inside => ?_, fun q inside => ?_⟩
    · rw [noOpenedChecks] at inside
      exact nomatch inside
    · rw [noOpenedCollect] at inside
      exact nomatch inside

/-- **The grounding of a canonical firing**: a solution of the knowledge and a grounding of the rule's unknowns that
makes each take pattern similar to the label of its occurrence. -/
theorem copair_solves {s : SoupState S} (r : RuleSyntax.Rule (RuleSyntax.Contextual.Terms S))
    (occurrence : Prog.Occurrences r) (selection : Selection ℕ) (noRead : selection.read = [])
    (noTell : r.body.tell = []) (g₀ : Grounding S s.frame) (known : K.Solves g₀ s.knowledge)
    (h : Grounding S r.locals)
    (takes : ∀ p o, (p, o) ∈ r.body.take.zip selection.taken →
      K.similar (instantiateObservation h p) (instantiateObservation g₀ (s.label o))) :
    K.Solves (RuleSyntax.Contextual.copair S (B := groundFrame S) g₀ h)
      ((RuleSyntax.Contextual.canonical (F := s.frame) r occurrence selection []).information
        (knowledgeOf K) s) := by
  intro e inside
  unfold RuleSyntax.Firing.information at inside
  rcases List.mem_append.mp inside with inside | tellPart
  rotate_left
  · simp [RuleSyntax.Firing.opened, RuleInstance.map, RuleSyntax.Contextual.canonical,
      noTell] at tellPart
    exact nomatch tellPart
  rcases List.mem_append.mp inside with inside | readPart
  rotate_left
  · simp [RuleSyntax.Firing.matching, RuleSyntax.Contextual.canonical, noRead] at readPart
    exact nomatch readPart
  rcases List.mem_append.mp inside with old | taken
  · obtain ⟨e₀, inKnowledge, rfl⟩ := List.mem_map.mp old
    change K.similar (instantiateObservation (RuleSyntax.Contextual.copair S (B := groundFrame S) g₀ h)
        (instantiateObservation (RuleSyntax.Contextual.weakenNames S s.frame r.locals) e₀.1))
      (instantiateObservation (RuleSyntax.Contextual.copair S (B := groundFrame S) g₀ h)
        (instantiateObservation (RuleSyntax.Contextual.weakenNames S s.frame r.locals) e₀.2))
    rw [RuleSyntax.Contextual.copair_weaken, RuleSyntax.Contextual.copair_weaken]
    exact known e₀ inKnowledge
  · unfold RuleSyntax.Firing.matching at taken
    rw [← List.map_uncurry_zip_eq_zipWith] at taken
    obtain ⟨⟨p, o⟩, pair, rfl⟩ := List.mem_map.mp taken
    simp only [RuleSyntax.Firing.opened, RuleInstance.map, RuleSyntax.Contextual.canonical,
      List.zip_map_left] at pair
    obtain ⟨⟨p₀, o₀⟩, pair₀, same⟩ := List.mem_map.mp pair
    have hp : (knowledgeOf K).act (RuleSyntax.Contextual.canonicalOpening S s.frame r.locals) p₀ = p :=
      congrArg Prod.fst same
    have ho : o₀ = o := congrArg Prod.snd same
    subst hp
    subst ho
    change K.similar (instantiateObservation (RuleSyntax.Contextual.copair S (B := groundFrame S) g₀ h)
        (instantiateObservation (RuleSyntax.Contextual.canonicalOpening S s.frame r.locals) p₀))
      (instantiateObservation (RuleSyntax.Contextual.copair S (B := groundFrame S) g₀ h)
        (instantiateObservation (RuleSyntax.Contextual.weakenNames S s.frame r.locals) (s.label o₀)))
    rw [RuleSyntax.Contextual.copair_opening, RuleSyntax.Contextual.copair_weaken]
    exact takes p₀ o₀ pair₀

end Canonical

/-! ## Facts about every firing -/

section FiringFacts

variable (K : Similarity S) {Prog : RuleSyntax.Program (RuleSyntax.Contextual.Terms S)} {s : SoupState S}
  (f : SoupFiring Prog s)

/-- The frame a firing extends to. -/
abbrev firingFrame : Frame S := (RuleSyntax.Contextual.declarations S).target f.ext

/-- The weakening of the state's frame into the firing's frame. -/
abbrev firingWeakening : Assignment s.frame.arity (firingFrame f).arity :=
  (RuleSyntax.Contextual.declarations S).weaken f.ext

/-- A grounding solving the information restricts to one solving the knowledge. -/
theorem ground_knowledge {g' : Grounding S (firingFrame f)}
    (solved : K.Solves g' (f.information (knowledgeOf K) s)) :
    K.Solves (Assignment.compose g' (firingWeakening f)) s.knowledge := by
  intro e member
  have inside : ((knowledgeOf K).act (firingWeakening f) e.1, (knowledgeOf K).act (firingWeakening f) e.2) ∈
      f.information (knowledgeOf K) s :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨e, member, rfl⟩)))
  have similar := solved _ inside
  change K.similar (instantiateObservation g' (instantiateObservation (firingWeakening f) e.1))
    (instantiateObservation g' (instantiateObservation (firingWeakening f) e.2)) at similar
  rwa [instantiateObservation_comp, instantiateObservation_comp] at similar

/-- A grounding solving the information makes each opened take pattern similar to the label of its occurrence. -/
theorem ground_take {g' : Grounding S (firingFrame f)}
    (solved : K.Solves g' (f.information (knowledgeOf K) s)) {p : Observation S f.rule.locals.arity}
    {o : ℕ} (inside : ((knowledgeOf K).act f.opening p, o) ∈ (f.opened (knowledgeOf K)).take.zip f.selection.taken) :
    K.similar (instantiateObservation (Assignment.compose g' f.opening) p)
      (instantiateObservation (Assignment.compose g' (firingWeakening f)) (s.label o)) := by
  have member := f.matching_mem (X := knowledgeOf K) inside
  have similar := solved _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ member)))
  change K.similar (instantiateObservation g' (instantiateObservation f.opening p))
    (instantiateObservation g' (instantiateObservation (firingWeakening f) (s.label o))) at similar
  rwa [instantiateObservation_comp, instantiateObservation_comp] at similar

/-- Under a grounding of the result, a kept occurrence has its old label under the restricted grounding. -/
theorem ground_kept (g' : Grounding S (firingFrame f)) {o : ℕ} (kept : o ∉ f.selection.made) :
    instantiateObservation g' ((f.result (knowledgeOf K) s).label o) =
      instantiateObservation (Assignment.compose g' (firingWeakening f)) (s.label o) := by
  rw [RuleSyntax.Firing.result_label_other f kept]
  change instantiateObservation g' (instantiateObservation (firingWeakening f) (s.label o)) = _
  rw [instantiateObservation_comp]

/-- Under a grounding of the result, a made occurrence has its opened made pattern. -/
theorem ground_made (g' : Grounding S (firingFrame f)) (shapes : f.Shapes (knowledgeOf K) s) {o : ℕ}
    {p : Observation S f.rule.locals.arity}
    (inside : (o, (knowledgeOf K).act f.opening p) ∈ f.selection.made.zip (f.opened (knowledgeOf K)).produce) :
    instantiateObservation g' ((f.result (knowledgeOf K) s).label o) =
      instantiateObservation (Assignment.compose g' f.opening) p := by
  rw [RuleSyntax.Firing.result_label_made f shapes inside]
  change instantiateObservation g' (instantiateObservation f.opening p) = _
  rw [instantiateObservation_comp]

end FiringFacts

/-! ## The generic rules are rules of reactions -/

namespace BagFormer

variable (B : BagFormer S)

/-- **Heating, as a reaction**: take `bag (first :: rest)`, make `first` and `bag rest`. -/
@[reducible] def heat : Reaction S B.proc where
  frame := B.heatFrame
  take := [B.heatTake]
  make := [generator B.heatArity .first, B.bagT (generator B.heatArity .rest)]
  spelling
    | .first => "first"
    | .rest => "rest"

/-- **Clearing the empty bag, as a reaction**: take `bag []`, make nothing. -/
@[reducible] def clearBag : Reaction S B.proc where
  frame := groundFrame S
  take := [B.bagT B.nilT]
  make := []
  spelling e := nomatch e

/-- **Clearing the unit, as a reaction**: take the unit, make nothing. -/
@[reducible] def clearUnit : Reaction S B.proc where
  frame := groundFrame S
  take := [B.unitT]
  make := []
  spelling e := nomatch e

theorem heatRule_eq : B.heatRule = B.reactionRule B.heat := rfl

theorem clearBagRule_eq : B.clearBagRule = B.reactionRule B.clearBag := rfl

theorem clearUnitRule_eq : B.clearUnitRule = B.reactionRule B.clearUnit := rfl

/-- The grounding of the heating unknowns at a first member and a rest. -/
def heatGrounding (a : ClosedTerm S B.proc) (l : ClosedTerm S B.list) : Grounding S B.heatFrame
  | .first => a
  | .rest => l

theorem instantiate_heatTake (h : Grounding S B.heatFrame) :
    instantiate h B.heatTake = B.bagT (B.consT (h .first) (h .rest)) := by
  unfold heatTake
  exact (B.instantiate_bagT h _).trans (congrArg B.bagT ((B.instantiate_consT h _ _).trans
    (congrArg₂ B.consT (instantiate_generator h .first) (instantiate_generator h .rest))))

/-- The instances of the members heating makes: the first member, and the bag of the rest. -/
theorem instantiate_heat_make (h : Grounding S B.heatFrame) :
    B.heat.make.map (instantiate h) = [h .first, B.bagT (h .rest)] := by
  have first : (instantiate h (generator B.heatArity .first) : ClosedTerm S B.proc) = h .first :=
    instantiate_generator h .first
  have rest : (instantiate h (B.bagT (generator B.heatArity .rest)) : ClosedTerm S B.proc) = B.bagT (h .rest) :=
    (B.instantiate_bagT h _).trans (congrArg B.bagT (instantiate_generator h .rest))
  exact congrArg₂ (fun a b => [a, b]) first rest

/-- **Every instance of heating** takes the bag of a first member and a rest, and makes the member and the bag of
the rest. -/
theorem heat_instance (h : Grounding S B.heatFrame) :
    ∃ (a : ClosedTerm S B.proc) (l : ClosedTerm S B.list),
      B.heat.take.map (instantiate h) = [B.bagT (B.consT a l)] ∧
        B.heat.make.map (instantiate h) = [a, B.bagT l] :=
  ⟨h .first, h .rest, congrArg (fun t => [t]) (B.instantiate_heatTake h), B.instantiate_heat_make h⟩

end BagFormer

/-! ## Reading a state -/

namespace Presentation

variable (P : Presentation S)

/-- **A state is read** through a value for each present occurrence: its knowledge has a solution, and every
solution gives each present occurrence a label similar to its value. -/
structure Reads (s : SoupState S) (value : ℕ → ClosedTerm S P.former.proc) : Prop where
  solvable : ∃ g : Grounding S s.frame, P.similarity.Solves g s.knowledge
  determined : ∀ g : Grounding S s.frame, P.similarity.Solves g s.knowledge → ∀ o ∈ s.present,
    P.similarity.similar (instantiateObservation g (s.label o)) (P.former.obs (value o))

/-- **A reaction is determined**: two instances whose taken members are similar have similar made members. -/
def Determines (x : Reaction S P.former.proc) : Prop :=
  ∀ h h' : Grounding S x.frame, (∀ t ∈ x.take, P.Similar (instantiate h t) (instantiate h' t)) →
    ∀ u ∈ x.make, P.Similar (instantiate h u) (instantiate h' u)

/-- Two readings of one state give similar values. -/
theorem Reads.similar {s : SoupState S} {value value' : ℕ → ClosedTerm S P.former.proc}
    (first : P.Reads s value) (second : P.Reads s value') {o : ℕ} (present : o ∈ s.present) :
    P.Similar (value o) (value' o) := by
  obtain ⟨g, solved⟩ := first.solvable
  exact P.similarity.equivalence.trans (P.similarity.equivalence.symm (first.determined g solved o present))
    (second.determined g solved o present)

end Presentation

/-- **The outcome of a firing on the occurrences and their values**: distinct present occurrences are taken, distinct
fresh ones are made, and the kept occurrences keep their values. -/
structure Outcome {α : Type*} (present present' : Finset ℕ) (taken made : List ℕ) (value value' : ℕ → α) : Prop where
  taken_nodup : taken.Nodup
  made_nodup : made.Nodup
  taken_present : ∀ o ∈ taken, o ∈ present
  made_fresh : ∀ o ∈ made, o ∉ present
  present_eq : present' = (present \ taken.toFinset) ∪ made.toFinset
  kept : ∀ o ∈ present, value' o = value o

/-- **Accounting**: any additive quantity of the values, before and after, as the quantity of the kept occurrences
and that of the taken, respectively made, ones. -/
theorem Outcome.sums {α M : Type*} [AddCommMonoid M] {present present' : Finset ℕ} {taken made : List ℕ}
    {value value' : ℕ → α} (outcome : Outcome present present' taken made value value') (F : α → M) :
    (∑ o ∈ present, F (value o) =
      ∑ o ∈ present \ taken.toFinset, F (value o) + ((taken.map value).map F).sum) ∧
    (∑ o ∈ present', F (value' o) =
      ∑ o ∈ present \ taken.toFinset, F (value o) + ((made.map value').map F).sum) := by
  classical
  have takenSub : taken.toFinset ⊆ present := fun o inside => outcome.taken_present o (List.mem_toFinset.mp inside)
  have apart : Disjoint (present \ taken.toFinset) made.toFinset := by
    rw [Finset.disjoint_left]
    intro o kept made'
    exact outcome.made_fresh o (List.mem_toFinset.mp made') (Finset.mem_sdiff.mp kept).1
  constructor
  · rw [← Finset.sum_sdiff takenSub, List.sum_toFinset _ outcome.taken_nodup, List.map_map]
    rfl
  · rw [outcome.present_eq, Finset.sum_union apart, List.sum_toFinset _ outcome.made_nodup, List.map_map]
    congr 1
    exact Finset.sum_congr rfl fun o inside => by rw [outcome.kept o (Finset.mem_sdiff.mp inside).1]

/-! ## What a firing does -/

/-- **What an admitted firing of the rule of a determined reaction does to a read state**: the values of the taken
occurrences are similar to an instance of the reaction's taken members, the made occurrences get that instance of
its made members as values, and the result is read. -/
theorem Presentation.Reads.fires (P : Presentation S) (inhabited : ∀ s : S.Srt, Nonempty (ClosedTerm S s))
    {Prog : RuleSyntax.Program (RuleSyntax.Contextual.Terms S)} {s : SoupState S}
    {value : ℕ → ClosedTerm S P.former.proc} (reads : P.Reads s value) (f : SoupFiring Prog s)
    (x : Reaction S P.former.proc) (isRule : f.rule = P.former.reactionRule x) (determined : P.Determines x)
    (admitted : f.Admits (knowledgeOf P.similarity) s) :
    ∃ (h : Grounding S x.frame) (value' : ℕ → ClosedTerm S P.former.proc),
      List.Forall₂ (fun t o => P.Similar (instantiate h t) (value o)) x.take f.selection.taken ∧
      f.selection.made.map value' = x.make.map (instantiate h) ∧
      Outcome s.present (f.result (knowledgeOf P.similarity) s).present f.selection.taken f.selection.made
        value value' ∧
      P.Reads (f.result (knowledgeOf P.similarity) s) value' := by
  classical
  obtain ⟨rule, site, ext, opening, ⟨taken, readSel, made⟩, seen⟩ := f
  change rule = P.former.reactionRule x at isRule
  subst isRule
  obtain ⟨⟨fresh, takenNodup, madeNodup, takeLen, readLen, produceLen, collectLen⟩, enabled, solvable,
    asks⟩ := admitted
  have takeLen' : x.take.length = taken.length := by simpa using takeLen
  have produceLen' : x.make.length = made.length := by simpa using produceLen
  have noRead : readSel = [] := List.eq_nil_of_length_eq_zero (by simpa using readLen.symm)
  subst noRead
  let fir : SoupFiring Prog s := ⟨P.former.reactionRule x, site, ext, opening, ⟨taken, [], made⟩, seen⟩
  have shapes : fir.Shapes (knowledgeOf P.similarity) s :=
    ⟨fresh, takenNodup, madeNodup, takeLen, readLen, produceLen, collectLen⟩
  have takenPresent : ∀ o ∈ taken, o ∈ s.present := fun o inside =>
    enabled.taken_subset (by simpa [Selection.commit] using inside)
  have madeFresh : ∀ o ∈ made, o ∉ s.present := fun o inside present =>
    Finset.disjoint_left.mp enabled.fresh (by simpa [Selection.commit] using inside) present
  -- what every solution of the information says about the taken occurrences
  have takes : ∀ g' : Grounding S (firingFrame fir), P.similarity.Solves g' (fir.information (knowledgeOf P.similarity) s) →
      List.Forall₂ (fun t o => P.Similar (instantiate (Assignment.compose g' opening) t) (value o)) x.take taken := by
    intro g' solved
    refine List.forall₂_iff_zip.mpr ⟨takeLen', fun {t o} inside => ?_⟩
    have atom := reads.determined _ (ground_knowledge P.similarity fir solved) o
      (takenPresent o (List.of_mem_zip inside).2)
    have matched := ground_take P.similarity fir solved (p := P.former.obs t) (o := o) (by
      show ((knowledgeOf P.similarity).act opening (P.former.obs t), o) ∈
        ((x.take.map P.former.obs).map ((knowledgeOf P.similarity).act opening)).zip taken
      rw [List.map_map, List.zip_map_left]
      exact List.mem_map.mpr ⟨(t, o), inside, rfl⟩)
    exact P.similarity.equivalence.trans matched atom
  obtain ⟨g₀, solved₀⟩ := P.similarity.exists_solves inhabited solvable
  obtain ⟨value', kept, madeValues⟩ := exists_values s.present value made
    (x.make.map (instantiate (Assignment.compose g₀ opening))) madeNodup (by simp [produceLen']) madeFresh
  have presentEq : (fir.result (knowledgeOf P.similarity) s).present =
      (s.present \ taken.toFinset) ∪ made.toFinset := rfl
  refine ⟨Assignment.compose g₀ opening, value', takes g₀ solved₀, madeValues,
    ⟨takenNodup, madeNodup, takenPresent, madeFresh, presentEq, kept⟩, ⟨g₀, solved₀⟩, ?_⟩
  intro g' solved o member
  rw [presentEq] at member
  rcases Finset.mem_union.mp member with keptO | new
  · have old := Finset.mem_sdiff.mp keptO
    have notMade : o ∉ made := fun inside => madeFresh o inside old.1
    have atom := reads.determined _ (ground_knowledge P.similarity fir solved) o old.1
    have labelAt := ground_kept P.similarity fir g' notMade
    exact (congrArg (fun z => P.similarity.similar z (P.former.obs (value' o))) labelAt).mpr (by
      rw [kept o old.1]
      exact atom)
  · obtain ⟨u, pair, valueAt⟩ := exists_zip_of_map_eq madeValues o (List.mem_toFinset.mp new)
    have labelAt := ground_made P.similarity fir g' shapes (p := P.former.obs u) (o := o) (by
      show (o, (knowledgeOf P.similarity).act opening (P.former.obs u)) ∈
        made.zip ((x.make.map P.former.obs).map ((knowledgeOf P.similarity).act opening))
      rw [List.map_map, List.zip_map_right]
      exact List.mem_map.mpr ⟨(o, u), pair, rfl⟩)
    refine (congrArg (fun z => P.similarity.similar z (P.former.obs (value' o))) labelAt).mpr ?_
    rw [valueAt]
    refine determined (Assignment.compose g' opening) (Assignment.compose g₀ opening) (fun t inside => ?_) u
      (List.of_mem_zip pair).2
    obtain ⟨o', pair'⟩ := exists_zip_of_mem_left (Nat.le_of_eq takeLen') t inside
    exact ((List.forall₂_iff_zip.mp (takes g' solved)).2 pair').trans
      ((List.forall₂_iff_zip.mp (takes g₀ solved₀)).2 pair').symm

/-! ## When a firing exists -/

theorem instantiateObservation_obs (B : BagFormer S) {V W : Type} {D : V → MetaArity S} {D' : W → MetaArity S}
    (h : Assignment D D') (t : Term (signature S D) [] B.proc) :
    instantiateObservation h (B.obs t) = B.obs (instantiate h t) := rfl

/-- **The canonical firing of the rule of a reaction**, at given taken and made occurrences. -/
abbrev reactionFiring (B : BagFormer S) {Prog : RuleSyntax.Program (RuleSyntax.Contextual.Terms S)}
    (s : SoupState S) (x : Reaction S B.proc) (occurrence : Prog.Occurrences (B.reactionRule x))
    (taken made : List ℕ) : SoupFiring Prog s :=
  RuleSyntax.Contextual.canonical (F := s.frame) (B.reactionRule x) occurrence ⟨taken, [], made⟩ []

/-- The grounding of the frame of a canonical firing from a grounding of the state and one of the reaction. -/
abbrev firingGrounding (B : BagFormer S) {s : SoupState S} (x : Reaction S B.proc)
    (g₀ : Grounding S s.frame) (h : Grounding S x.frame) :
    Grounding S (RuleSyntax.Contextual.extend S s.frame x.frame) :=
  RuleSyntax.Contextual.copair S (B := groundFrame S) g₀ h

section Existence

variable (K : Similarity S) (B : BagFormer S) {Prog : RuleSyntax.Program (RuleSyntax.Contextual.Terms S)}
  {s : SoupState S} (x : Reaction S B.proc) (occurrence : Prog.Occurrences (B.reactionRule x))

/-- A solution of the knowledge and an instance of the taken members similar to the labels of the taken occurrences
solve the information of the canonical firing. -/
theorem reactionFiring_solves {g₀ : Grounding S s.frame} (known : K.Solves g₀ s.knowledge)
    (h : Grounding S x.frame) {taken : List ℕ} (made : List ℕ)
    (matched : List.Forall₂ (fun t o => K.similar (B.obs (instantiate h t))
      (instantiateObservation g₀ (s.label o))) x.take taken) :
    K.Solves (firingGrounding B x g₀ h)
      ((reactionFiring B s x occurrence taken made).information (knowledgeOf K) s) :=
  copair_solves K (B.reactionRule x) occurrence ⟨taken, [], made⟩ rfl rfl g₀ known h (by
    intro p o inside
    have inside' : (p, o) ∈ (x.take.map B.obs).zip taken := inside
    rw [List.zip_map_left] at inside'
    obtain ⟨⟨t, o'⟩, pair, same⟩ := List.mem_map.mp inside'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact (List.forall₂_iff_zip.mp matched).2 pair)

/-- **The canonical firing of the rule of a reaction is admitted** at distinct present occurrences whose labels a
solution of the knowledge makes similar to an instance of the reaction's taken members, with fresh made
occurrences. -/
theorem reactionFiring_admits {g₀ : Grounding S s.frame} (known : K.Solves g₀ s.knowledge)
    (h : Grounding S x.frame) {taken made : List ℕ} (nodup : taken.Nodup)
    (present : ∀ o ∈ taken, o ∈ s.present)
    (matched : List.Forall₂ (fun t o => K.similar (B.obs (instantiate h t))
      (instantiateObservation g₀ (s.label o))) x.take taken)
    (madeNodup : made.Nodup) (madeFresh : ∀ o ∈ made, o ∉ s.present) (madeLen : made.length = x.make.length) :
    (reactionFiring B s x occurrence taken made).Admits (knowledgeOf K) s :=
  canonical_admits K (s := s) (B.reactionRule x) occurrence ⟨taken, [], made⟩ rfl rfl rfl nodup madeNodup
    (by simpa using (List.forall₂_iff_zip.mp matched).1) rfl (by simpa using madeLen.symm) present madeFresh
    (K.solvable_of_solves (reactionFiring_solves K B x occurrence known h made matched))

/-- **The result of the canonical firing, under the grounding that fired it**: a kept occurrence has its old label,
and the made occurrences have the instance of the reaction's made members. -/
theorem reactionFiring_labels (g₀ : Grounding S s.frame) (h : Grounding S x.frame) {taken made : List ℕ}
    (shapes : (reactionFiring B s x occurrence taken made).Shapes (knowledgeOf K) s) :
    (∀ o, o ∉ made → instantiateObservation (firingGrounding B x g₀ h)
        (((reactionFiring B s x occurrence taken made).result (knowledgeOf K) s).label o) =
          instantiateObservation g₀ (s.label o)) ∧
      made.map (fun o => instantiateObservation (firingGrounding B x g₀ h)
        (((reactionFiring B s x occurrence taken made).result (knowledgeOf K) s).label o)) =
          x.make.map fun u => B.obs (instantiate h u) := by
  constructor
  · intro o kept
    rw [RuleSyntax.Firing.result_label_other (reactionFiring B s x occurrence taken made) kept]
    exact RuleSyntax.Contextual.copair_weaken S (B := groundFrame S) g₀ h (s.label o)
  · have produceLen : (x.make.map B.obs).length = made.length := shapes.2.2.2.2.2.1
    rw [List.length_map] at produceLen
    refine map_eq_of_zip produceLen.symm fun o u pair => ?_
    have inside : (o, (knowledgeOf K).act (reactionFiring B s x occurrence taken made).opening (B.obs u)) ∈
        made.zip ((reactionFiring B s x occurrence taken made).opened (knowledgeOf K)).produce := by
      show (o, (knowledgeOf K).act _ (B.obs u)) ∈
        made.zip ((x.make.map B.obs).map ((knowledgeOf K).act _))
      rw [List.map_map, List.zip_map_right]
      exact List.mem_map.mpr ⟨(o, u), pair, rfl⟩
    rw [RuleSyntax.Firing.result_label_made (reactionFiring B s x occurrence taken made) shapes inside]
    exact RuleSyntax.Contextual.copair_opening S (B := groundFrame S) g₀ h (B.obs u)

/-- **The rule of a reaction fires** at distinct present occurrences whose labels a solution of the knowledge makes
similar to an instance of the reaction's taken members. -/
theorem reaction_fires (member : B.reactionRule x ∈ Prog) {g₀ : Grounding S s.frame}
    (known : K.Solves g₀ s.knowledge)
    (h : Grounding S x.frame) {taken : List ℕ} (nodup : taken.Nodup) (present : ∀ o ∈ taken, o ∈ s.present)
    (matched : List.Forall₂ (fun t o => K.similar (B.obs (instantiate h t))
      (instantiateObservation g₀ (s.label o))) x.take taken) :
    ∃ f : SoupFiring Prog s, f.rule = B.reactionRule x ∧ f.Admits (knowledgeOf K) s ∧
      f.selection.taken = taken := by
  obtain ⟨i, atSite⟩ := member
  obtain ⟨made, madeLen, madeNodup, madeFresh⟩ := exists_fresh s.present x.make.length
  exact ⟨_, rfl,
    reactionFiring_admits K B x ⟨i, atSite⟩ known h nodup present matched madeNodup madeFresh madeLen, rfl⟩

end Existence

#print axioms Similarity.exists_solves
#print axioms Similarity.solvable_of_empty_sort
#print axioms canonical_admits
#print axioms Outcome.sums
#print axioms Presentation.Reads.fires
#print axioms reactionFiring_admits
#print axioms reactionFiring_labels
#print axioms reaction_fires

end Mettapedia.GSLT.Compilation.Hosting.Soup
