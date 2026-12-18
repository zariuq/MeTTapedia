module

public import Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.Replay

/-!
# Receiving derivations: replay through nesting

A derivation in the target is a tree of steps. A step records the fields of its rule's collection
pattern, the members each field is to receive, its word, and its premises; each premise names the
field whose group is its subject (`Tree`). A congruence such as `InP0 : if S ~> U then P(S,y) ~>
P(U,y)` is a step whose premise is tied to the field `S`.

**Carrying.** A derivation carries its members on a pool (`carries`) when each step's word reads
groups of its pool whose members are those its fields are to receive, and each premise carries on
the group of its field. Premises are therefore tied to their parent's selection: the pool of a
premise is the group its parent's word selects, at every depth. Any collection kind is allowed:
the reading is `Packing.receives`.

* `carries_unique`: on a pool of pairwise distinct members, the members a derivation is to receive
  determine every word in it, through arbitrary nesting. A tampered word anywhere, with the rest
  intact, is rejected.
* `carries_move`: carrying is preserved along a stage map that moves positions and maps members,
  for bags and vectors: translating every word along the placement (`Placement.translate`) and
  mapping every member gives a derivation that carries at the receiving stage.

This is the specification. A checker of the target accepts every word whose reading validates
the rule instance with its stated conclusion; at a single step this coincides with carrying exactly
when the conclusion determines the binding (`accepts_eq_replays_iff`). CeTTa also accepts a missing
word, which it completes by search.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.Derivations

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.Compilation.Correctness.CollectionSelections
open Mettapedia.GSLT.Compilation.Correctness.CollectionSelections.Packing

/-- **A receiving derivation**: the fields of each step's rule pattern, the members each field is
to receive, the step's word, and its premises, each with the field whose group is its subject. -/
inductive Tree (α : Type) where
  | step (fields : List Field) (members : List (Multiset α)) (word : Word) (places : List ℕ)
      (premises : List (Tree α))

namespace Tree

variable {α : Type}

theorem inductionOn {motive : Tree α → Prop}
    (step : ∀ fields members word places premises, (∀ q ∈ premises, motive q) →
      motive (.step fields members word places premises)) : ∀ t : Tree α, motive t
  | .step fields members word places premises =>
    step fields members word places premises fun q _ => inductionOn step q
termination_by t => sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem ‹q ∈ premises›
  simp_wf
  omega

/-- The derivation without its words: its specification. -/
def erase : Tree α → Tree α
  | .step fields members _ places premises => .step fields members [] places (premises.attach.map
      fun q => erase q.val)
termination_by t => sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem q.property
  simp_wf
  omega

theorem erase_step (fields : List Field) (members : List (Multiset α)) (word : Word)
    (places : List ℕ) (premises : List (Tree α)) :
    erase (.step fields members word places premises) =
      .step fields members [] places (premises.map erase) := by
  rw [erase]
  simp only [List.attach_map_val]

end Tree

variable {α : Type} [DecidableEq α] (kind : CollType)

mutual

/-- **A derivation carries its members on a pool.** -/
def carries (val : ℕ → α) : Pool → Tree α → Bool
  | p, .step fields members word places premises =>
    match receives kind fields p word with
    | some groups =>
      decide (groups.map (fun g => g.val.map val) = members) &&
        carriesAll val groups places premises
    | none => false
termination_by structural _ t => t

/-- The premises carry on the groups of their fields. -/
def carriesAll (val : ℕ → α) (groups : List Pool) : List ℕ → List (Tree α) → Bool
  | i :: is, t :: ts =>
    (match groups[i]? with
      | some g => carries val g t
      | none => false) && carriesAll val groups is ts
  | [], [] => true
  | _ :: _, [] => false
  | [], _ :: _ => false
termination_by structural _ ts => ts

end

/-! ## The groups a word reads lie in its pool -/

theorem aligns_subset {closed : Bool} :
    ∀ {fs : List Field} {p : Pool} {as : List Split}, Aligns kind closed fs p as →
      ∀ a ∈ as, a.picked ⊆ p
  | [], _, as, h, a, ha => by
    obtain ⟨rfl, -⟩ := h
    exact absurd ha (List.not_mem_nil)
  | _ :: _, _, [], h, _, _ => h.elim
  | f :: fs, p, b :: bs, h, a, ha => by
    obtain ⟨⟨one, -⟩, rest⟩ := h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact (union one) ▸ Finset.subset_union_left
    · exact (aligns_subset rest a ha).trans (Placement.rest_subset one)

theorem receives_subset {fs : List Field} {p : Pool} {ds : Word} {groups : List Pool}
    (h : receives kind fs p ds = some groups) : ∀ g ∈ groups, g ⊆ p := by
  obtain ⟨as, read, rfl⟩ := Option.map_eq_some_iff.mp h
  intro g hg
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
  exact aligns_subset kind (positions_iff.mp read).1 a ha

/-! ## Carrying depends on the members on the pool only -/

theorem carriesAll_congr (val val' : ℕ → α) (groups : List Pool) (p : Pool)
    (same : Set.EqOn val val' ↑p) (sub : ∀ g ∈ groups, g ⊆ p) (premises : List (Tree α))
    (ih : ∀ q ∈ premises, ∀ p' : Pool, Set.EqOn val val' ↑p' →
      carries kind val p' q = carries kind val' p' q) :
    ∀ (places : List ℕ) (ts : List (Tree α)), (∀ q ∈ ts, q ∈ premises) →
      carriesAll kind val groups places ts = carriesAll kind val' groups places ts
  | [], [], _ => rfl
  | i :: is, t :: ts, within => by
    simp only [carriesAll]
    rw [carriesAll_congr val val' groups p same sub premises ih is ts
      (fun q hq => within q (List.mem_cons_of_mem _ hq))]
    cases hg : groups[i]? with
    | none => rfl
    | some g =>
      simp only
      rw [ih t (within t List.mem_cons_self) g
        (same.mono (Finset.coe_subset.mpr (sub g (List.mem_of_getElem? hg))))]
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl

/-- Carrying reads the members only at the positions of the pool. -/
theorem carries_congr (val val' : ℕ → α) :
    ∀ (t : Tree α) (p : Pool), Set.EqOn val val' ↑p →
      carries kind val p t = carries kind val' p t := by
  intro t
  induction t using Tree.inductionOn with
  | step fields members word places premises ih =>
    intro p same
    simp only [carries]
    cases read : receives kind fields p word with
    | none => rfl
    | some groups =>
      have sub := receives_subset kind read
      have mapsEq : groups.map (fun g => g.val.map val) = groups.map (fun g => g.val.map val') :=
        List.map_congr_left fun g hg =>
          Multiset.map_congr rfl fun i hi => same (Finset.mem_coe.mpr (sub g hg hi))
      simp only
      rw [mapsEq, carriesAll_congr kind val val' groups p same sub premises ih places premises
        (fun q hq => hq)]

/-! ## The members determine the words -/

theorem carriesAll_pairs (val : ℕ → α) (groups : List Pool) :
    ∀ (places : List ℕ) (ts : List (Tree α)), carriesAll kind val groups places ts = true →
      places.length = ts.length ∧ ∀ k (hk : k < ts.length), ∃ g, groups[places.getD k 0]? = some g ∧
        carries kind val g (ts[k]'hk) = true
  | [], [], _ => ⟨rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  | _ :: _, [], h => by simp [carriesAll] at h
  | [], _ :: _, h => by simp [carriesAll] at h
  | i :: is, t :: ts, h => by
    simp only [carriesAll, Bool.and_eq_true] at h
    obtain ⟨here, rest⟩ := h
    obtain ⟨len, later⟩ := carriesAll_pairs val groups is ts rest
    refine ⟨by simp [len], fun k hk => ?_⟩
    cases k with
    | zero =>
      cases hg : groups[i]? with
      | none => simp [hg] at here
      | some g =>
        simp only [hg] at here
        exact ⟨g, by simpa using hg, here⟩
    | succ k =>
      obtain ⟨g, hg, hc⟩ := later k (by simpa using hk)
      exact ⟨g, by simpa using hg, by simpa using hc⟩

/-- **The members a derivation is to receive determine every word in it**, on a pool of pairwise
distinct members, through arbitrary nesting. -/
theorem carries_unique (val : ℕ → α) :
    ∀ (t : Tree α) (p : Pool) (t' : Tree α), Set.InjOn val ↑p →
      carries kind val p t = true → carries kind val p t' = true → t.erase = t'.erase → t = t' := by
  intro t
  induction t using Tree.inductionOn with
  | step fields members word places premises ih =>
    intro p t' distinct h h' same
    obtain ⟨fields', members', word', places', premises'⟩ := t'
    rw [Tree.erase_step, Tree.erase_step] at same
    simp only [Tree.step.injEq] at same
    obtain ⟨rfl, rfl, -, rfl, sameKids⟩ := same
    simp only [carries] at h h'
    cases read : receives kind fields p word with
    | none => simp [read] at h
    | some groups =>
      cases read' : receives kind fields p word' with
      | none => simp [read'] at h'
      | some groups' =>
        simp only [read, read', Bool.and_eq_true, decide_eq_true_eq] at h h'
        obtain ⟨mem, kids⟩ := h
        obtain ⟨mem', kids'⟩ := h'
        have sub := receives_subset kind read
        have sub' := receives_subset kind read'
        have sameGroups : groups = groups' := by
          have lengths : groups.length = groups'.length := by
            have := congrArg List.length (mem.trans mem'.symm)
            simpa using this
          apply List.ext_getElem lengths
          intro k hk hk'
          have here := congrArg (fun l => l[k]?) (mem.trans mem'.symm)
          simp only [List.getElem?_map, List.getElem?_eq_getElem hk,
            List.getElem?_eq_getElem hk', Option.map_some, Option.some.injEq] at here
          exact selection_unique distinct (sub _ (List.getElem_mem hk))
            (sub' _ (List.getElem_mem hk')) here
        subst sameGroups
        have sameWord := Mettapedia.GSLT.Compilation.Correctness.ReceivingEvidence.Ind.receives_word_unique
          read read'
        subst sameWord
        obtain ⟨len, pairs⟩ := carriesAll_pairs kind val groups places premises kids
        obtain ⟨len', pairs'⟩ := carriesAll_pairs kind val groups places premises' kids'
        have kidsLen : premises.length = premises'.length := len.symm.trans len'
        have sameList : premises = premises' := by
          apply List.ext_getElem kidsLen
          intro k hk hk'
          obtain ⟨g, hg, hc⟩ := pairs k hk
          obtain ⟨g', hg', hc'⟩ := pairs' k hk'
          rw [hg] at hg'
          obtain rfl := Option.some.inj hg'
          have gsub : g ⊆ p := sub g (List.mem_of_getElem? hg)
          have erased := congrArg (fun l => l[k]?) sameKids
          simp only [List.getElem?_map, List.getElem?_eq_getElem hk,
            List.getElem?_eq_getElem hk', Option.map_some, Option.some.injEq] at erased
          exact ih _ (List.getElem_mem hk) g _ (distinct.mono (Finset.coe_subset.mpr gsub)) hc hc'
            erased
        rw [sameList]

/-- **Two premises on one field share one correspondence.** In a carrying step whose premises
`k` and `l` name the same field, both carry on that field's group; on pairwise distinct members,
two such premises with the same specification are the same derivation, words included. -/
theorem shared_premise (val : ℕ → α) (p : Pool) (fields : List Field)
    (members : List (Multiset α)) (word : Word) (places : List ℕ) (premises : List (Tree α))
    (h : carries kind val p (.step fields members word places premises) = true)
    {k l : ℕ} (hk : k < premises.length) (hl : l < premises.length)
    (sameField : places.getD k 0 = places.getD l 0) (distinct : Set.InjOn val ↑p)
    (spec : (premises[k]'hk).erase = (premises[l]'hl).erase) :
    premises[k]'hk = premises[l]'hl := by
  simp only [carries] at h
  cases read : receives kind fields p word with
  | none => simp [read] at h
  | some groups =>
    simp only [read, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨-, pairs⟩ := carriesAll_pairs kind val groups places premises h.2
    obtain ⟨g, hg, hc⟩ := pairs k hk
    obtain ⟨g', hg', hc'⟩ := pairs l hl
    rw [← sameField, hg] at hg'
    obtain rfl := Option.some.inj hg'
    have gsub : g ⊆ p := receives_subset kind read g (List.mem_of_getElem? hg)
    exact carries_unique kind val _ g _ (distinct.mono (Finset.coe_subset.mpr gsub)) hc hc' spec

/-! ## Carrying along a stage map -/

variable {β : Type} [DecidableEq β]

mutual

/-- **A derivation moved along a stage map**: every word translated along the placement, every
member mapped. -/
def move (m : Placement) (σ : α → β) : Pool → Tree α → Tree β
  | p, .step fields members word places premises =>
    .step fields (members.map (Multiset.map σ))
      ((m.translate kind true fields p word).getD [])
      places (moveAll m σ ((receives kind fields p word).getD []) places premises)
termination_by structural _ t => t

def moveAll (m : Placement) (σ : α → β) (groups : List Pool) : List ℕ → List (Tree α) → List (Tree β)
  | i :: is, t :: ts => move m σ (groups.getD i ∅) t :: moveAll m σ groups is ts
  | _, _ => []
termination_by structural _ ts => ts

end

theorem carriesAll_move (linear : kind ≠ .hashSet) (m : Placement) (σ : α → β) (val : ℕ → α)
    (val' : ℕ → β) (groups : List Pool) (p : Pool) (fits : m.Fits kind true p)
    (compatible : ∀ i ∈ p, val' (m.position i) = σ (val i)) (sub : ∀ g ∈ groups, g ⊆ p)
    (premises : List (Tree α))
    (ih : ∀ q ∈ premises, ∀ p' : Pool, m.Fits kind true p' →
      (∀ i ∈ p', val' (m.position i) = σ (val i)) →
        carries kind val p' q = true → carries kind val' (m.pool p') (move kind m σ p' q) = true) :
    ∀ (places : List ℕ) (ts : List (Tree α)), (∀ q ∈ ts, q ∈ premises) →
      carriesAll kind val groups places ts = true →
        carriesAll kind val' (groups.map fun g => g.image m.position) places
          (moveAll kind m σ groups places ts) = true
  | [], [], _, _ => by simp [moveAll, carriesAll]
  | i :: is, t :: ts, within, h => by
    simp only [carriesAll, Bool.and_eq_true] at h
    obtain ⟨here, rest⟩ := h
    simp only [moveAll, carriesAll, Bool.and_eq_true, List.getElem?_map]
    refine ⟨?_, carriesAll_move linear m σ val val' groups p fits compatible sub premises ih is ts
      (fun q hq => within q (List.mem_cons_of_mem _ hq)) rest⟩
    cases hg : groups[i]? with
    | none => simp [hg] at here
    | some g =>
      simp only [hg] at here
      have gsub := sub g (List.mem_of_getElem? hg)
      have moved := ih t (within t List.mem_cons_self) g (fits.smaller gsub)
        (fun x hx => compatible x (gsub hx)) here
      have pool : m.pool g = g.image m.position := by
        simp [Placement.pool, fits.complete rfl]
      rw [pool] at moved
      simp only [Option.map_some]
      rw [List.getD_eq_getElem?_getD, hg, Option.getD_some]
      exact moved
  | [], _ :: _, _, h => by simp [carriesAll] at h
  | _ :: _, [], _, h => by simp [carriesAll] at h

/-- **Carrying is preserved along a stage map.** For a bag or a vector, a placement that fits the
pool, and a member map compatible with it, the moved derivation carries the mapped members at
the receiving stage. -/
theorem carries_move (linear : kind ≠ .hashSet) (m : Placement) (σ : α → β) (val : ℕ → α)
    (val' : ℕ → β) :
    ∀ (t : Tree α) (p : Pool), m.Fits kind true p → (∀ i ∈ p, val' (m.position i) = σ (val i)) →
      carries kind val p t = true → carries kind val' (m.pool p) (move kind m σ p t) = true := by
  intro t
  induction t using Tree.inductionOn with
  | step fields members word places premises ih =>
    intro p fits compatible h
    simp only [carries] at h
    cases read : receives kind fields p word with
    | none => simp [read] at h
    | some groups =>
      simp only [read, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨mem, kids⟩ := h
      obtain ⟨as, finished, hgroups⟩ := Option.map_eq_some_iff.mp read
      have translated : m.translate kind true fields p word =
          some ((align kind true fields (m.pool p)).path (as.map m.move)) := by
        simp [Placement.translate, finished]
      have readAgain := fits.read_image finished translated
      have movedRead : receives kind fields (m.pool p)
          ((align kind true fields (m.pool p)).path (as.map m.move)) =
            some (groups.map fun g => g.image m.position) := by
        rw [← hgroups]
        simp only [receives, readAgain, Option.map_some, List.map_map]
        rfl
      have sub := receives_subset kind read
      simp only [move, carries, translated, Option.getD_some, read, movedRead, Bool.and_eq_true,
        decide_eq_true_eq]
      refine ⟨?_, carriesAll_move kind linear m σ val val' groups p fits compatible sub premises ih
        places premises (fun q hq => hq) kids⟩
      rw [← mem, List.map_map, List.map_map]
      refine List.map_congr_left fun g hg => ?_
      have gsub := sub g hg
      have inj : Set.InjOn m.position ↑g :=
        (fits.distinct linear).mono (Finset.coe_subset.mpr gsub)
      simp only [Function.comp_apply]
      rw [Finset.image_val_of_injOn inj, Multiset.map_map, Multiset.map_map]
      exact Multiset.map_congr rfl fun i hi => compatible i (gsub hi)

/-! ## Binary bag steps -/

theorem aligns_length {closed : Bool} :
    ∀ {fs : List Field} {p : Pool} {as : List Split}, Aligns kind closed fs p as →
      as.length = fs.length
  | [], _, _, h => by rw [h.1]; rfl
  | _ :: _, _, [], h => h.elim
  | _ :: _, _, _ :: _, h => by
    simp only [List.length_cons, aligns_length h.2]

/-- **A binary bag step carries** exactly when its word is `groupWord` of a selection whose
members, and those of the rest, are the ones its two fields are to receive, and its premises carry
on those two groups. -/
theorem carries_binary (val : ℕ → α) (p : Pool) (members : List (Multiset α)) (word : Word)
    (places : List ℕ) (premises : List (Tree α)) :
    carries .hashBag val p (.step ReceivingWords.binary members word places premises) = true ↔
      ∃ S ⊆ p, word = groupWord p S ∧ [S.val.map val, (p \ S).val.map val] = members ∧
        carriesAll .hashBag val [S, p \ S] places premises = true := by
  simp only [carries]
  constructor
  · intro h
    cases read : receives .hashBag ReceivingWords.binary p word with
    | none => simp [read] at h
    | some groups =>
      simp only [read, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨as, finished, hgroups⟩ := Option.map_eq_some_iff.mp read
      have two := aligns_length .hashBag (positions_iff.mp finished).1
      match as, two, hgroups with
      | [a, b], _, hgroups =>
        subst hgroups
        obtain ⟨sub, rest, w⟩ := (receives_binary_iff p a.picked b.picked word).mp read
        refine ⟨a.picked, sub, w, ?_, ?_⟩
        · rw [← h.1, ← rest]
          rfl
        · rw [← rest]
          exact h.2
  · rintro ⟨S, sub, rfl, mem, kids⟩
    rw [(receives_binary_iff p S (p \ S) (groupWord p S)).mpr ⟨sub, rfl, rfl⟩]
    simp only [List.map_cons, List.map_nil, mem, decide_true, kids, Bool.and_self]

/-! ## `bag_inP0_cut`, at one and at two levels -/

/-- The receiving pool `A, B, C` of `bag_inP0_cut`, in receiving order. -/
def cutVal (k : ℕ) : Pattern := cutPool.getD k absent

/-- **The derivation of `bag_inP0_cut` in the target**: `InP0` selects `{A,B}`, its premise `Root`
on that group selects `B`. Its words are those computed from the declarations
(`Cases.cut_words`). -/
def cutTree (outer inner : Word) : Tree Pattern :=
  .step ReceivingWords.binary [{Cases.c "A", Cases.c "B"}, {Cases.c "C"}] outer [0]
    [.step ReceivingWords.binary [{Cases.c "B"}, {Cases.c "A"}] inner [] []]

theorem cut_carries : carries .hashBag cutVal (Finset.range 3) (cutTree [1, 1, 0, 1] [0, 1, 1]) =
    true := by
  rw [cutTree, carries_binary]
  refine ⟨Finset.range 2, by decide, ?_, by decide, ?_⟩
  · simp only [groupWord, positions, Finset.sort_range]
    decide
  · simp only [carriesAll, List.getElem?_cons_zero, Bool.and_true]
    rw [carries_binary]
    refine ⟨{1}, by decide, ?_, by decide, by simp [carriesAll]⟩
    simp only [groupWord, positions, Finset.sort_range]
    decide

theorem cutVal_distinct : Set.InjOn cutVal ↑(Finset.range 3) := by
  intro a ha b hb h
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  have ha' : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  have hb' : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl <;>
    first | rfl | exact absurd h (by decide)

/-- **The words of the cut are determined**: any outer and inner words carrying the same members
are `[1,1,0,1]` and `[0,1,1]`. In particular the tampered outer word `[1,0,1,1]`, with the premise
intact, is rejected, and so is the premise word `[1,0,1]`, which gives `A` to `x`. -/
theorem cut_unique (outer inner : Word)
    (h : carries .hashBag cutVal (Finset.range 3) (cutTree outer inner) = true) :
    outer = [1, 1, 0, 1] ∧ inner = [0, 1, 1] := by
  have same := carries_unique .hashBag cutVal (cutTree [1, 1, 0, 1] [0, 1, 1]) (Finset.range 3)
    (cutTree outer inner) cutVal_distinct cut_carries h (by simp [cutTree, Tree.erase_step])
  simp only [cutTree, Tree.step.injEq, List.cons.injEq, and_true, true_and] at same
  exact ⟨same.1.symm, same.2.symm⟩

theorem cut_tampered :
    carries .hashBag cutVal (Finset.range 3) (cutTree [1, 0, 1, 1] [0, 1, 1]) = false ∧
      carries .hashBag cutVal (Finset.range 3) (cutTree [1, 1, 0, 1] [1, 0, 1]) = false := by
  constructor
  · cases h : carries .hashBag cutVal (Finset.range 3) (cutTree [1, 0, 1, 1] [0, 1, 1])
    · rfl
    · exact absurd (cut_unique _ _ h).1 (by decide)
  · cases h : carries .hashBag cutVal (Finset.range 3) (cutTree [1, 1, 0, 1] [1, 0, 1])
    · rfl
    · exact absurd (cut_unique _ _ h).2 (by decide)

/-- The receiving pool `A, B, C, D` of `P(P(P(B,A),C),D)`, in receiving order. -/
def deepVal (k : ℕ) : Pattern := [Cases.c "A", Cases.c "B", Cases.c "C", Cases.c "D"].getD k absent

/-- **Two levels of congruence**: `InP0` on `P(P(P(B,A),C),D)` selects `{A,B,C}`, its premise
`InP0` on that group selects `{A,B}`, whose premise `Root` selects `B`. -/
def deepTree (outer middle inner : Word) : Tree Pattern :=
  .step ReceivingWords.binary [{Cases.c "A", Cases.c "B", Cases.c "C"}, {Cases.c "D"}] outer [0]
    [.step ReceivingWords.binary [{Cases.c "A", Cases.c "B"}, {Cases.c "C"}] middle [0]
      [.step ReceivingWords.binary [{Cases.c "B"}, {Cases.c "A"}] inner [] []]]

/-- The three words, computed from the declarations of `BagACURich`. -/
theorem deep_words :
    ruleWordAt Cases.bag (Cases.bagRule "InP0")
        (Cases.p (Cases.p (Cases.p (Cases.c "B") (Cases.c "A")) (Cases.c "C")) (Cases.c "D")) [] =
        some [1, 1, 1, 0, 1] ∧
      ruleWordAt Cases.bag (Cases.bagRule "InP0")
        (Cases.p (Cases.p (Cases.c "B") (Cases.c "A")) (Cases.c "C")) [] = some [1, 1, 0, 1] ∧
      ruleWordAt Cases.bag (Cases.bagRule "Root") (Cases.p (Cases.c "B") (Cases.c "A")) [] =
        some [0, 1, 1] := by
  decide +kernel

theorem deep_carries :
    carries .hashBag deepVal (Finset.range 4) (deepTree [1, 1, 1, 0, 1] [1, 1, 0, 1] [0, 1, 1]) =
      true := by
  rw [deepTree, carries_binary]
  refine ⟨Finset.range 3, by decide, ?_, by decide, ?_⟩
  · simp only [groupWord, positions, Finset.sort_range]
    decide
  · simp only [carriesAll, List.getElem?_cons_zero, Bool.and_true]
    rw [carries_binary]
    refine ⟨Finset.range 2, by decide, ?_, by decide, ?_⟩
    · simp only [groupWord, positions, Finset.sort_range]
      decide
    · simp only [carriesAll, List.getElem?_cons_zero, Bool.and_true]
      rw [carries_binary]
      refine ⟨{1}, by decide, ?_, by decide, by simp [carriesAll]⟩
      simp only [groupWord, positions, Finset.sort_range]
      decide

theorem deepVal_distinct : Set.InjOn deepVal ↑(Finset.range 4) := by
  intro a ha b hb h
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  have ha' : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  have hb' : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  rcases ha' with rfl | rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl | rfl <;>
    first | rfl | exact absurd h (by decide)

/-- **Tampering at any depth is rejected.** Only the computed words carry; a middle word that
selects `{A,C}`, with the outer and inner words intact, does not. -/
theorem deep_unique (outer middle inner : Word)
    (h : carries .hashBag deepVal (Finset.range 4) (deepTree outer middle inner) = true) :
    outer = [1, 1, 1, 0, 1] ∧ middle = [1, 1, 0, 1] ∧ inner = [0, 1, 1] := by
  have same := carries_unique .hashBag deepVal (deepTree [1, 1, 1, 0, 1] [1, 1, 0, 1] [0, 1, 1])
    (Finset.range 4) (deepTree outer middle inner) deepVal_distinct deep_carries h
    (by simp [deepTree, Tree.erase_step])
  simp only [deepTree, Tree.step.injEq, List.cons.injEq, and_true, true_and] at same
  exact ⟨same.1.symm, same.2.1.symm, same.2.2.symm⟩

theorem deep_tampered :
    carries .hashBag deepVal (Finset.range 4) (deepTree [1, 1, 1, 0, 1] [1, 0, 1, 1] [0, 1, 1]) =
      false := by
  cases h : carries .hashBag deepVal (Finset.range 4)
      (deepTree [1, 1, 1, 0, 1] [1, 0, 1, 1] [0, 1, 1])
  · rfl
  · exact absurd (deep_unique _ _ _ h).2.1 (by decide)

end Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.Derivations
