module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleSearchDispatcher

/-! # No identical proposal is emitted twice by a selected code occurrence
Each field that distinguishes choices remains in the proposed firing:
take/read identity and order, fresh destinations and captured span. Equal
output states need not have equal proposals. No equality on whole states
or clause bodies is needed for this counting result. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleSearch
open Publication RulePositions RuleDomains RuleData GroundLiveDispatcher LiveRuleDispatch RuleDomains.ClosedValues
open Mettapedia.Algorithms.Compression.FramedTree (Tree)

private theorem distinct_bind {s : Multiset A} {f : A → Multiset B} (nd : s.Nodup)
    (each : ∀ a ∈ s, (f a).Nodup)
    (separate : ∀ a ∈ s, ∀ b ∈ s, ∀ x ∈ f a, x ∈ f b → a = b) : (s.bind f).Nodup := by
  apply Multiset.nodup_bind.mpr
  refine ⟨each,Multiset.Nodup.pairwise ?_ nd⟩
  intro a ha b hb ne
  exact Multiset.disjoint_left.mpr fun {x} hx hy => ne (separate a ha b hb x hx hy)

theorem choices_unique (pick : A → Multiset B) (xs : List A) (distinct : ∀ a ∈ xs, (pick a).Nodup) :
    (choices pick xs).Nodup := by
  induction xs with
  | nil => simp [choices]
  | cons a xs ih =>
    apply distinct_bind (distinct a (.head _))
    · intro b _; exact (Multiset.nodup_map_iff_of_injective (fun _ _ h => (List.cons.inj h).2)).mpr (ih (fun i h => distinct i (.tail _ h)))
    · intro b _ c _ word l r
      obtain ⟨_,_,eqL⟩ := Multiset.mem_map.mp l
      obtain ⟨_,_,eqR⟩ := Multiset.mem_map.mp r
      exact (List.cons.inj (eqL.trans eqR.symm)).1

theorem spans_unique (c : SymbolCodec) (g : RegularParts.Group) (w : List Char) : (spans c g w).Nodup := by
  apply (Multiset.nodup_map_iff_of_injective _).mpr (g.spans w).nodup
  rintro ⟨i,n⟩ ⟨j,l⟩ eq
  exact Prod.ext (congrArg Captured.start eq) (congrArg Captured.length eq)

variable {O : Type} [DecidableEq O]
theorem captures_unique (m : Policy) (sym : Option SymbolCodec) (s : State T O) (sel : Selection (Slot O)) (k : Capture) :
    (captures m sym s sel k).Nodup := by
  unfold captures
  split
  · split
    · split
      · split
        · apply spans_unique
        · exact Multiset.nodup_zero
      · exact Multiset.nodup_zero
    · exact Multiset.nodup_zero
  · exact Multiset.nodup_zero

omit [DecidableEq O] in
theorem sites_unique (fresh : Finset O) (tk : List (Slot O)) (p : Placement) : (sitesFor fresh tk p).Nodup := by
  cases p with
  | fresh =>
    apply (Multiset.nodup_map_iff_of_injective _).mpr fresh.nodup
    intro a b eq; cases eq; rfl
  | atTake i => cases h : tk[i]? with
    | none => exact (by simp [sitesFor,h])
    | some z => cases z <;> simp [sitesFor,h]

theorem plans_unique (fresh : Finset O) (m : Policy) (sy : Option SymbolCodec) (s : State T O) (c : Clause Unit) :
    (plans fresh m sy s c).Nodup := by
  let takes := chooseInputs m s c.core.body.take
  let reads := chooseInputs m s c.core.body.read
  let outs (t : List (Slot O)) := choices (sitesFor fresh t) c.outputs
  let built (t r w : List (Slot O)) := (choices (captures m sy s ⟨t,r,w⟩) c.captures).map
    (fun cs => (⟨⟨t,r,w⟩,gather m s c,cs⟩ : Request O))
  let boxes (t r : List (Slot O)) := (outs t).bind (built t r)
  let branches (t : List (Slot O)) := reads.bind (boxes t)
  have built_fields (t r w) (x) (h : x ∈ built t r w) : x.selection = ⟨t,r,w⟩ := by
    obtain ⟨_,_,rfl⟩ := Multiset.mem_map.mp h; rfl
  have box_fields (t r) (x) (h : x ∈ boxes t r) : x.selection.taken = t ∧ x.selection.read = r := by
    obtain ⟨w,_,part⟩ := Multiset.mem_bind.mp h
    rw [built_fields t r w x part]; exact ⟨rfl,rfl⟩
  have branch_field (t) (x) (h : x ∈ branches t) : x.selection.taken = t := by
    obtain ⟨r,_,part⟩ := Multiset.mem_bind.mp h; exact (box_fields t r x part).1
  have inputs (ps : List Tree) : (chooseInputs m s ps).Nodup := choices_unique _ _ (fun _ _ => Finset.nodup _)
  have each (t r w) : (built t r w).Nodup := by
    apply (Multiset.nodup_map_iff_of_injective _).mpr (choices_unique _ _ (fun k _ => captures_unique m sy s _ k))
    intro a b eq; exact congrArg Request.captures eq
  change (takes.bind branches).Nodup
  apply distinct_bind (inputs c.core.body.take) _ (fun a _ b _ x hx hy => (branch_field a x hx).symm.trans (branch_field b x hy))
  intro t _
  apply distinct_bind (inputs c.core.body.read) _ (fun a _ b _ x hx hy => (box_fields t a x hx).2.symm.trans (box_fields t b x hy).2)
  intro r _
  apply distinct_bind (choices_unique _ _ (fun p _ => sites_unique fresh t p)) (fun w _ => each t r w)
  intro a _ b _ x hx hy
  exact congrArg Selection.made ((built_fields t r a x hx).symm.trans (built_fields t r b x hy))

private theorem kept_keys (f : A → Option B) (xs : Multiset A) :
    (xs.filterMap (fun x => (f x).map (fun b => (x,b)))).map Prod.fst ≤ xs := by
  have eq : (fun x => ((f x).map (fun b => (x,b))).map Prod.fst) = Option.guard (fun x => (f x).isSome = true) := by
    funext x; cases h : f x <;> simp [Option.guard,h]
  rw [Multiset.map_filterMap,eq,Multiset.filterMap_eq_filter]
  exact Multiset.filter_le _ _

theorem tickets_unique {C : Type} [DecidableEq C] (fresh : Finset O) (bank : Store C) (access : Address C → Bool)
    (sites : List (Address C)) (distinct : sites.Nodup) (m : Policy) (sym : Option SymbolCodec)
    (can : Write O → Bool) (s : State T O) :
    ((enumerate fresh bank access sites m sym can s).map (fun (a,r,_) => (a,r))).Nodup := by
  let codes := Multiset.ofList (entries unit bank access sites)
  have limited : codes.map Prod.fst ≤ (sites : Multiset _) := by
    simpa only [codes,entries,Multiset.filterMap_coe] using kept_keys (read? unit bank access) (sites : Multiset _)
  have addresses : (codes.map Prod.fst).Nodup := Multiset.nodup_of_le limited distinct
  let tags := fun (ac : Address C × Clause Unit) =>
    ((clauseResults fresh m sym can s ac.2).map Prod.fst).map (fun q => (ac.1,q))
  have nocopies (ac : Address C × Clause Unit) : (tags ac).Nodup := by
    apply (Multiset.nodup_map_iff_of_injective (fun _ _ h => congrArg Prod.snd h)).mpr
    exact Multiset.nodup_of_le (kept_keys _ _) (plans_unique ..)
  have orig (ac : Address C × Clause Unit) (x) (hx : x ∈ tags ac) : ac.1 = x.1 := by
    obtain ⟨_,_,rfl⟩ := Multiset.mem_map.mp hx; rfl
  have one : (codes.bind tags).Nodup :=
    distinct_bind (addresses.of_map _) (fun a _ => nocopies a) (fun a ha b hb x hx hy =>
      Multiset.inj_on_of_nodup_map addresses a ha b hb ((orig a x hx).trans (orig b x hy).symm))
  simpa only [enumerate,Multiset.map_bind,Multiset.map_map,codes,tags,Function.comp_def] using one

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleSearch
