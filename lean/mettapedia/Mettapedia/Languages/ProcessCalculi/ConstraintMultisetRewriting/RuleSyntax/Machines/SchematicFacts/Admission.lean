module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines.SchematicFacts.Inline

/-!
# The schematic firing of a variant's firing is admitted exactly when the firing is

For a rule that leaves the facts alone (`LeavesFacts`), and a firing `g` of its variant for a choice `c`:

* `holds_iff`: the checks and collect patterns of `inline c g` hold at a solution exactly when `g`'s do;
* `fresh_iff`: the openings of `inline c g` are jointly fresh exactly when `g`'s opening is fresh;
* `enabled_iff`, `shapes_iff`;
* `admits_iff`: **`inline c g` is admitted by the schematic step exactly when `g` is admitted by the core
  step**;
* `result_eq`: **its result is the state with facts of `g`'s result**, whose knowledge is the schematic
  information, a permutation of `g`'s (`information_perm`).

Joint freshness is read through `realized_iff`: at the one frame, a list of members is jointly realized
exactly when every list of instantiations, one per member, is realized by one instantiation.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines.SchematicFacts

open Mettapedia.Logic.LP
open Interface (Frames)
open MeTTaCalculus.OccurrenceCommits (Enabled fire mem_fire regionOf mem_regionOf)
open OneFrame (frames ext)
open Presentation.Schematic
open SchematicRows (Row Closure RowUse)
open PredicateQueryAdmission (RegionQuery)

universe uO

/-! ## Joint realization at the one frame -/

section Realized

variable {Occ : Type*} {P : Program (OneFrame.Terms Tm)} {a : PUnit.{1}} {x : E.Ext a}

/-- **Joint realization at the one frame, as one statement**: every list of instantiations, one per member,
is realized by one instantiation satisfying `Q`. -/
theorem realized_iff {b : PUnit.{1}} :
    ∀ (l : List (JointFirings.Member Occ E P x)) (Q : Subst rowSig → Prop),
      JointFirings.Realized X b l Q ↔ ∀ hs : List (Subst rowSig), hs.length = l.length → ∃ u, Q u ∧
        List.Forall₂ (fun (m : JointFirings.Member Occ E P x) (h : Subst rowSig) =>
          ∀ t ∈ m.rule.terms, u.applyTerm (m.opening.applyTerm t) = h.applyTerm t) l hs
  | [], Q => by
      rw [JointFirings.realized_nil]
      constructor
      · rintro ⟨u, holds⟩ hs lengths
        rw [List.length_eq_zero_iff.mp lengths]
        exact ⟨u, holds, .nil⟩
      · intro every
        obtain ⟨u, holds, -⟩ := every [] rfl
        exact ⟨u, holds⟩
  | m :: l, Q => by
      rw [JointFirings.realized_cons]
      constructor
      · intro realized hs lengths
        cases hs with
        | nil => simp at lengths
        | cons h hs =>
            obtain ⟨u, ⟨holds, here⟩, rest⟩ := (realized_iff l _).mp (realized h) hs (by simpa using lengths)
            exact ⟨u, holds, .cons here rest⟩
      · intro every h
        refine (realized_iff l _).mpr fun hs lengths => ?_
        obtain ⟨u, holds, both⟩ := every (h :: hs) (by simp [lengths])
        cases both with
        | cons here rest => exact ⟨u, ⟨holds, here⟩, rest⟩

end Realized

/-! ## The terms of a variant -/

variable {n : ℕ} {facts : Fin n → Tm}

theorem checkTerms_map (f : Tm → Tm) : ∀ c : Check Tm, checkTerms (c.map f) = (checkTerms c).map f
  | .equal _ _ => rfl
  | .predicate _ _ => rfl
  | .count _ _ => rfl

/-- Every read of a rule is kept by a choice or told to a fact. -/
theorem kept_or_told {M : ℕ} : ∀ {qs : List Tm} {c : List (Option (Fin n))} {l : ℕ}, qs.length = c.length →
    ∀ q ∈ qs, q ∈ kept qs c ∨ ∃ e ∈ factTells facts M qs c l, e.1 = q
  | [], _, _, _, _, inside => absurd inside List.not_mem_nil
  | _ :: _, [], _, lengths, _, _ => by simp at lengths
  | q' :: qs, none :: c, l, lengths, q, inside => by
      rcases List.mem_cons.mp inside with rfl | later
      · exact Or.inl List.mem_cons_self
      · rcases kept_or_told (M := M) (l := l) (by simpa using lengths) q later with keptQ | ⟨e, told, first⟩
        · exact Or.inl (List.mem_cons_of_mem _ keptQ)
        · exact Or.inr ⟨e, told, first⟩
  | q' :: qs, some k :: c, l, lengths, q, inside => by
      rcases List.mem_cons.mp inside with rfl | later
      · exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
      · rcases kept_or_told (M := M) (l := l + 1) (by simpa using lengths) q later with keptQ | ⟨e, told, first⟩
        · exact Or.inl keptQ
        · exact Or.inr ⟨e, List.mem_cons_of_mem _ told, first⟩

theorem mem_terms_of_produce {r : SRule} {t : Tm} (member : t ∈ r.body.produce) : t ∈ r.terms := by
  unfold Rule.terms
  simp [member]

theorem mem_terms_of_collect {r : SRule} {t : Tm} (member : t ∈ r.collect) : t ∈ r.terms := by
  unfold Rule.terms
  simp [member]

/-- A term of a variant is a renamed term of the rule or a fact in its slot. -/
theorem mem_terms_variant {r : SRule} {c : List (Option (Fin n))} {t : Tm}
    (inside : t ∈ (variant facts r c).terms) :
    (∃ t₀ ∈ r.terms, t = (own (width c)).applyTerm t₀) ∨
      ∃ kl ∈ (chosen c).zipIdx, t = (slot (width c) kl.2).applyTerm (facts kl.1) := by
  simp only [Rule.terms, variant, List.mem_append, List.map_append] at inside
  rcases inside with ((((((take | read) | (tellL | factL)) | (tellR | factR)) | check) | produce) | collect)
  · obtain ⟨t₀, member, rfl⟩ := List.mem_map.mp take
    exact Or.inl ⟨t₀, mem_terms_of_take member, rfl⟩
  · obtain ⟨t₀, member, rfl⟩ := List.mem_map.mp (mem_of_mem_kept read)
    exact Or.inl ⟨t₀, mem_terms_of_read member, rfl⟩
  · obtain ⟨e, member, rfl⟩ := List.mem_map.mp tellL
    obtain ⟨e₀, member₀, rfl⟩ := List.mem_map.mp member
    exact Or.inl ⟨e₀.1, mem_terms_of_tell_left member₀, rfl⟩
  · obtain ⟨e, member, rfl⟩ := List.mem_map.mp factL
    obtain ⟨t₀, member₀, same⟩ := List.mem_map.mp (mem_factTells member).1
    exact Or.inl ⟨t₀, mem_terms_of_read member₀, same.symm⟩
  · obtain ⟨e, member, rfl⟩ := List.mem_map.mp tellR
    obtain ⟨e₀, member₀, rfl⟩ := List.mem_map.mp member
    exact Or.inl ⟨e₀.2, mem_terms_of_tell_right member₀, rfl⟩
  · obtain ⟨e, member, rfl⟩ := List.mem_map.mp factR
    obtain ⟨-, kl, inJ, second⟩ := mem_factTells member
    exact Or.inr ⟨kl, inJ, second⟩
  · obtain ⟨c', member, inTerms⟩ := List.mem_flatMap.mp check
    obtain ⟨c₀, member₀, rfl⟩ := List.mem_map.mp member
    rw [checkTerms_map] at inTerms
    obtain ⟨t₀, inside₀, rfl⟩ := List.mem_map.mp inTerms
    exact Or.inl ⟨t₀, mem_terms_of_check member₀ inside₀, rfl⟩
  · obtain ⟨t₀, member, rfl⟩ := List.mem_map.mp produce
    exact Or.inl ⟨t₀, mem_terms_of_produce member, rfl⟩
  · obtain ⟨t₀, member, rfl⟩ := List.mem_map.mp collect
    exact Or.inl ⟨t₀, mem_terms_of_collect member, rfl⟩

/-- Every renamed term of the rule is a term of the variant. -/
theorem own_mem_terms_variant {r : SRule} {c : List (Option (Fin n))} (lengths : c.length = r.body.read.length)
    {t : Tm} (inside : t ∈ r.terms) : (own (width c)).applyTerm t ∈ (variant facts r c).terms := by
  have readLengths : (r.body.read.map (own (width c)).applyTerm).length = c.length := by
    rw [List.length_map]
    exact lengths.symm
  simp only [Rule.terms, List.mem_append] at inside
  simp only [Rule.terms, variant, List.mem_append, List.map_append]
  rcases inside with ((((((take | read) | tellL) | tellR) | check) | produce) | collect)
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map_of_mem take))))))
  · rcases kept_or_told (facts := facts) (M := width c) (l := 0) readLengths _ (List.mem_map_of_mem read)
      with keptQ | ⟨e, told, first⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr keptQ)))))
    · rw [← first]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (List.mem_map_of_mem told))))))
  · obtain ⟨e, member, rfl⟩ := List.mem_map.mp tellL
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl
      (List.mem_map.mpr ⟨_, List.mem_map_of_mem member, rfl⟩))))))
  · obtain ⟨e, member, rfl⟩ := List.mem_map.mp tellR
    exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl
      (List.mem_map.mpr ⟨_, List.mem_map_of_mem member, rfl⟩)))))
  · obtain ⟨c₀, member, inTerms⟩ := List.mem_flatMap.mp check
    refine Or.inl (Or.inl (Or.inr (List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem member, ?_⟩)))
    rw [checkTerms_map]
    exact List.mem_map_of_mem inTerms
  · exact Or.inl (Or.inr (List.mem_map_of_mem produce))
  · exact Or.inr (List.mem_map_of_mem collect)

/-- Every fact a variant reads, in its slot, is a term of the variant. -/
theorem slot_mem_terms_variant {r : SRule} {c : List (Option (Fin n))} (lengths : c.length = r.body.read.length)
    {kl : Fin n × ℕ} (inside : kl ∈ (chosen c).zipIdx) :
    (slot (width c) kl.2).applyTerm (facts kl.1) ∈ (variant facts r c).terms := by
  have readLengths : (r.body.read.map (own (width c)).applyTerm).length = c.length := by
    rw [List.length_map]
    exact lengths.symm
  obtain ⟨q, told⟩ := factTells_complete (facts := facts) (M := width c) readLengths kl inside
  simp only [Rule.terms, variant, List.mem_append, List.map_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (List.mem_map_of_mem (f := Prod.snd) told)))))

/-- **The terms of a variant** are the renamed terms of the rule and the facts in their slots. -/
theorem forall_terms_variant (Pr : Tm → Prop) (r : SRule) (c : List (Option (Fin n)))
    (lengths : c.length = r.body.read.length) :
    (∀ t ∈ (variant facts r c).terms, Pr t) ↔
      (∀ t ∈ r.terms, Pr ((own (width c)).applyTerm t)) ∧
        ∀ kl ∈ (chosen c).zipIdx, Pr ((slot (width c) kl.2).applyTerm (facts kl.1)) := by
  constructor
  · intro all
    exact ⟨fun t inside => all _ (own_mem_terms_variant lengths inside),
      fun kl inside => all _ (slot_mem_terms_variant lengths inside)⟩
  · rintro ⟨renamed, slots⟩ t inside
    rcases mem_terms_variant inside with ⟨t₀, member, rfl⟩ | ⟨kl, member, rfl⟩
    · exact renamed t₀ member
    · exact slots kl member

/-! ## Checks and collect patterns -/

variable {O : Type uO} {rules : List SRule}

theorem accepts_map_inl (q : Quantifier) (A : Finset O) :
    q.Accepts (A.map (Function.Embedding.inl (β := Fin n))) ↔ q.Accepts A := by
  cases q with
  | any => exact Finset.map_nonempty
  | none => exact Finset.map_eq_empty

theorem apart_opened {p t : Tm} (apart : Apart p t) (g : Subst rowSig) (M : ℕ) (σ τ : Subst rowSig) :
    σ.applyTerm ((g ∘ₛ own M).applyTerm p) ≠ τ.applyTerm t := by
  rw [← Subst.applyTerm_comp]
  exact apart _ τ

section Holds

variable (o : Origin rules n) {s : SState O} {P : Program (OneFrame.Terms Tm)} (g : Firing O E P s.frame)

/-- **A check of a rule that leaves the facts alone holds of the schematic firing exactly when its variant's
check holds of the variant's firing.** -/
theorem checkHolds_iff (σ : Subst rowSig) (c : Check Tm)
    (apart : ∀ k, ∀ p ∈ observed c, Apart p (facts k)) :
    (inline facts o g).checkHolds X (b := PUnit.unit) σ c ↔
      checkHolds X (b := PUnit.unit) σ (g.row X s) s.present
        ((c.map (own (width o.choice)).applyTerm).map g.opening.applyTerm) := by
  cases c with
  | equal l r =>
      change σ.applyTerm ((g.opening ∘ₛ own (width o.choice)).applyTerm l) =
          σ.applyTerm ((g.opening ∘ₛ own (width o.choice)).applyTerm r) ↔
        σ.applyTerm (g.opening.applyTerm ((own (width o.choice)).applyTerm l)) =
          σ.applyTerm (g.opening.applyTerm ((own (width o.choice)).applyTerm r))
      rw [Subst.applyTerm_comp, Subst.applyTerm_comp]
  | predicate q p =>
      have region := region_withFacts facts s ((g.opening ∘ₛ own (width o.choice)).applyTerm p) σ
        fun k τ => apart_opened (apart k p List.mem_cons_self) g.opening _ σ τ
      change q.Accepts (regionOf (fun x => Row.act X (b := PUnit.unit) (Subst.id rowSig)
          ((withFacts facts s).label x)) (withFacts facts s).present (SchematicRows.Regions.membership X
            (a := PUnit.unit) ((g.opening ∘ₛ own (width o.choice)).applyTerm p) (b := PUnit.unit) σ)) ↔
        checkHolds X (b := PUnit.unit) σ (g.row X s) s.present
          (.predicate q (g.opening.applyTerm ((own (width o.choice)).applyTerm p)))
      rw [region, accepts_map_inl, checkHolds_predicate_iff, Subst.applyTerm_comp]
      exact Iff.rfl
  | count p number =>
      have region := region_withFacts facts s ((g.opening ∘ₛ own (width o.choice)).applyTerm p) σ
        fun k τ => apart_opened (apart k p List.mem_cons_self) g.opening _ σ τ
      change (regionOf (fun x => Row.act X (b := PUnit.unit) (Subst.id rowSig)
          ((withFacts facts s).label x)) (withFacts facts s).present (SchematicRows.Regions.membership X
            (a := PUnit.unit) ((g.opening ∘ₛ own (width o.choice)).applyTerm p) (b := PUnit.unit) σ)).card = number ↔
        (matchesAt X (a := PUnit.unit) (b := PUnit.unit) σ (g.row X s) s.present
          (g.opening.applyTerm ((own (width o.choice)).applyTerm p))).card = number
      rw [region, Finset.card_map, Subst.applyTerm_comp]
      exact Iff.rfl

theorem holds_iff (apart : LeavesFacts facts o.rule) (rule : g.rule = variant facts o.rule o.choice)
    (σ : Subst rowSig) : (inline facts o g).Holds X (b := PUnit.unit) σ ↔ g.Holds X s (b := PUnit.unit) σ := by
  obtain ⟨grule, gmember, gext, gopening, gselection, gseen⟩ := g
  dsimp only at rule
  subst rule
  let g : Firing O E P s.frame := ⟨variant facts o.rule o.choice, gmember, gext, gopening, gselection, gseen⟩
  unfold SchematicRows.Firing.Holds Firing.Holds
  refine and_congr ?_ ?_
  · change (∀ c ∈ o.rule.body.checks, (inline facts o g).checkHolds X σ c) ↔
      ∀ c ∈ (o.rule.body.checks.map (Check.map (own (width o.choice)).applyTerm)).map (Check.map gopening.applyTerm),
        checkHolds X σ (g.row X s) s.present c
    simp only [List.forall_mem_map]
    exact forall₂_congr fun c member => checkHolds_iff o g σ c fun k p inside => (apart k).2.1 c member p inside
  · change (∀ query ∈ (o.rule.collect.map (gopening ∘ₛ own (width o.choice)).applyTerm).zip
        (gseen.map (Finset.map Function.Embedding.inl)), _) ↔
      ∀ query ∈ ((o.rule.collect.map (own (width o.choice)).applyTerm).map gopening.applyTerm).zip gseen, _
    rw [List.zip_map, map_applyTerm_comp, List.zip_map_left]
    simp only [List.forall_mem_map]
    refine forall₂_congr fun query member => ?_
    have region := region_withFacts facts s ((gopening ∘ₛ own (width o.choice)).applyTerm query.1) σ
      fun k τ => apart_opened ((apart k).2.2 query.1 (List.of_mem_zip member).1) gopening _ σ τ
    change regionOf (fun x => Row.act X (b := PUnit.unit) (Subst.id rowSig) ((withFacts facts s).label x))
        (withFacts facts s).present (SchematicRows.Regions.membership X (a := PUnit.unit)
          ((gopening ∘ₛ own (width o.choice)).applyTerm query.1) (b := PUnit.unit) σ) =
          query.2.map Function.Embedding.inl ↔
        matchesAt X (a := PUnit.unit) (b := PUnit.unit) σ (fun o => (Subst.id rowSig).applyTerm (s.label o)) s.present
          ((gopening ∘ₛ own (width o.choice)).applyTerm query.1) = query.2
    rw [region]
    exact Finset.map_inj

end Holds

/-! ## Freshness -/

/-- The scope member of a fact read in a given slot. -/
def factMember {a : PUnit.{1}} (x : E.Ext a) (t : Tm) (h : Subst rowSig) :
    JointFirings.Member (OneFrame.Terms Tm a) E (Program.ofSet Set.univ : Program (OneFrame.Terms Tm)) x :=
  ⟨RowUse.scopeRule (fact (a := a) t), Program.ofSetOccurrence (Set.mem_univ _), h, ⟨[], [], []⟩, []⟩

theorem filterMap_walk_elim {β : Type*} (G : Fin n → ℕ → β) :
    ∀ (R : List (O ⊕ Fin n)) (l : ℕ),
      (walk (fun x l => Sum.elim (fun _ => none) (fun k => some (G k l)) x) R l).filterMap id =
        ((R.filterMap Sum.getRight?).zipIdx l).map fun kl => G kl.1 kl.2
  | [], _ => rfl
  | .inl _ :: R, l => filterMap_walk_elim G R l
  | .inr k :: R, l => by
      change G k l :: (walk (fun x l => Sum.elim (fun _ => none) (fun k => some (G k l)) x) R (l + 1)).filterMap id = _
      rw [filterMap_walk_elim G R (l + 1)]
      rfl

section Fresh

variable (o : Origin rules n) {s : SState O} {P : Program (OneFrame.Terms Tm)} (g : Firing O E P s.frame)

theorem filterMap_eq_map {α β : Type*} (f : α → Option β) (l : List α) : l.filterMap f = (l.map f).filterMap id := by
  rw [List.filterMap_map]
  rfl

theorem inline_scopeMembers :
    (inline facts o g).uses.filterMap (fun selected => RowUse.scopeMember E (inline facts o g).ext selected.2) =
      ((chosen o.choice).zipIdx).map fun kl =>
        factMember (inline facts o g).ext (facts kl.1) (g.opening ∘ₛ slot (width o.choice) kl.2) := by
  have takenNone : ∀ selected ∈ (inline facts o g).takenUses,
      RowUse.scopeMember E (inline facts o g).ext selected.2 = none := by
    intro selected member
    unfold SchematicRows.Firing.takenUses at member
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
    have inside := List.get_mem (g.selection.taken.map Sum.inl) i
    change RowUse.scopeMember E g.ext (useOf (Subst.id rowSig) ((withFacts facts s).label
      ((g.selection.taken.map Sum.inl).get i))) = none
    generalize (g.selection.taken.map Sum.inl).get i = x at inside ⊢
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp inside
    rfl
  unfold SchematicRows.Firing.uses
  rw [List.filterMap_append, List.filterMap_eq_nil_iff.mpr takenNone, List.nil_append]
  unfold SchematicRows.Firing.readUses
  rw [filterMap_eq_map, List.map_ofFn]
  have walked := ofFn_eq_walk (fun x l => RowUse.scopeMember E (inline facts o g).ext
    (useOf (g.opening ∘ₛ slot (width o.choice) l) ((withFacts facts s).label x))) (merge o.choice g.selection.read) 0
  simp only [Nat.zero_add] at walked
  change (List.ofFn fun i => RowUse.scopeMember E (inline facts o g).ext (useOf (g.opening ∘ₛ slot (width o.choice)
    (rankAt (merge o.choice g.selection.read) i)) ((withFacts facts s).label
      ((merge o.choice g.selection.read).get i)))).filterMap id = _
  rw [walked]
  have elim : (fun x l => RowUse.scopeMember E (inline facts o g).ext
      (useOf (g.opening ∘ₛ slot (width o.choice) l) ((withFacts facts s).label x))) =
      fun x l => Sum.elim (fun _ => none)
        (fun k => some (factMember (inline facts o g).ext (facts k) (g.opening ∘ₛ slot (width o.choice) l))) x := by
    funext x l
    cases x <;> rfl
  rw [elim, filterMap_walk_elim, right_merge]

theorem terms_factMember {a : PUnit.{1}} (x : E.Ext a) (t : Tm) (h : Subst rowSig) :
    (factMember x t h).rule.terms = [t] := rfl

theorem terms_scope_ofShared (r : SRule) : (SchematicRows.Rule.ofShared r).scope.terms = r.terms := by
  have transport : ∀ (first second : SRule), first = second → HEq first.terms second.terms := by
    intro first second same
    cases same
    rfl
  exact eq_of_heq (transport _ _ (SchematicRows.Rule.scope_ofShared r))

/-- **The openings of the schematic firing are jointly fresh exactly when the variant's opening is fresh.** -/
theorem fresh_iff (rule : g.rule = variant facts o.rule o.choice) :
    (inline facts o g).Fresh X ↔ g.Fresh X s := by
  let M := width o.choice
  let J := (chosen o.choice).zipIdx
  have terms : ∀ Pr : Tm → Prop, (∀ t ∈ g.rule.terms, Pr t) ↔
      (∀ t ∈ o.rule.terms, Pr ((own M).applyTerm t)) ∧ ∀ kl ∈ J, Pr ((slot M kl.2).applyTerm (facts kl.1)) := by
    intro Pr
    rw [rule]
    exact forall_terms_variant Pr o.rule o.choice o.length
  have mentions : ∀ (u g' : Subst rowSig),
      (∀ t, (withFacts facts s).scope.Mentions t →
        u.applyTerm ((Subst.id rowSig).applyTerm t) = g'.applyTerm t) ↔
      ∀ t, s.Mentions t → u.applyTerm ((Subst.id rowSig).applyTerm t) = g'.applyTerm t :=
    fun u g' => forall_congr' fun t => imp_congr_left (scope_mentions_iff facts s t)
  have positive : 0 < M := Nat.succ_pos _
  unfold SchematicRows.Firing.Fresh JointFirings.Bag.Fresh SchematicRows.Firing.scopeBag
  rw [inline_scopeMembers (facts := facts) o g]
  refine forall_congr' fun b => forall_congr' fun g' => ?_
  rw [realized_iff]
  constructor
  · intro realized h
    obtain ⟨u, stateSide, both⟩ := realized ((h ∘ₛ own M) :: J.map fun kl => h ∘ₛ slot M kl.2)
      (by simp [J])
    rw [List.forall₂_cons] at both
    obtain ⟨ruleSide, factSide⟩ := both
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same] at factSide
    refine ⟨u, (mentions u g').mp stateSide, ?_⟩
    refine (terms fun t => u.applyTerm (g.opening.applyTerm t) = h.applyTerm t).mpr
      ⟨fun t member => ?_, fun kl member => ?_⟩
    · have here := ruleSide t ((terms_scope_ofShared o.rule).symm ▸ member)
      change u.applyTerm ((g.opening ∘ₛ own M).applyTerm t) = (h ∘ₛ own M).applyTerm t at here
      rwa [Subst.applyTerm_comp, Subst.applyTerm_comp] at here
    · have here := factSide kl member (facts kl.1) List.mem_cons_self
      change u.applyTerm ((g.opening ∘ₛ slot M kl.2).applyTerm (facts kl.1)) =
        (h ∘ₛ slot M kl.2).applyTerm (facts kl.1) at here
      rwa [Subst.applyTerm_comp, Subst.applyTerm_comp] at here
  · intro fresh hs lengths
    cases hs with
    | nil => simp at lengths
    | cons h₀ hs =>
        have slotsLength : hs.length = J.length := by simpa [J] using lengths
        obtain ⟨u, stateSide, termSide⟩ := fresh (combine M h₀ hs)
        have sides := (terms fun t => u.applyTerm (g.opening.applyTerm t) =
          (combine M h₀ hs).applyTerm t).mp termSide
        refine ⟨u, (mentions u g').mpr stateSide, List.Forall₂.cons ?_ ?_⟩
        · intro t member
          have here := sides.1 t ((terms_scope_ofShared o.rule) ▸ member)
          change u.applyTerm ((g.opening ∘ₛ own M).applyTerm t) = h₀.applyTerm t
          rw [Subst.applyTerm_comp, here, ← Subst.applyTerm_comp, combine_comp_own positive]
        · rw [List.forall₂_map_left_iff, List.forall₂_iff_get]
          refine ⟨slotsLength.symm, fun i inJ inHs => ?_⟩
          intro t member
          rw [terms_factMember, List.mem_singleton] at member
          subst member
          have entry : J.get ⟨i, inJ⟩ = ((chosen o.choice)[i]'(by simpa [J] using inJ), i) := by
            simp [J, List.getElem_zipIdx]
          rw [entry]
          have here := sides.2 (J.get ⟨i, inJ⟩) (List.get_mem J _)
          rw [entry] at here
          change u.applyTerm ((g.opening ∘ₛ slot M i).applyTerm _) = _
          rw [Subst.applyTerm_comp, here, ← Subst.applyTerm_comp,
            combine_comp_slot h₀ hs (by omega) (by simp [M, width, slotsLength, J])]
          rfl

end Fresh

/-! ## Enabling, shapes and admission -/

section Admission

variable [DecidableEq O] (o : Origin rules n) {s : SState O} {P : Program (OneFrame.Terms Tm)}
  (g : Firing O E P s.frame)

theorem mem_toFinset_map_inl (L : List O) (x : O ⊕ Fin n) :
    x ∈ (L.map Sum.inl).toFinset ↔ ∃ o ∈ L, x = .inl o := by
  simp only [List.mem_toFinset, List.mem_map]
  exact ⟨fun ⟨o, inside, same⟩ => ⟨o, inside, same.symm⟩, fun ⟨o, inside, same⟩ => ⟨o, inside, same.symm⟩⟩

theorem enabled_iff :
    Enabled (fun _ : O ⊕ Fin n => ()) (withFacts facts s).present ((inline facts o g).selection.commit (T := Unit)) ↔
      Enabled (fun _ : O => ()) s.present (g.selection.commit (T := Unit)) := by
  obtain ⟨grule, gmember, gext, gopening, ⟨T, S, Mk⟩, gseen⟩ := g
  change Enabled _ (s.present.disjSum Finset.univ) ⟨(T.map Sum.inl).toFinset, (merge o.choice S).toFinset,
      (Mk.map Sum.inl).toFinset, []⟩ ↔ Enabled _ s.present ⟨T.toFinset, S.toFinset, Mk.toFinset, []⟩
  constructor
  · rintro ⟨taken, kept, apart, fresh, -⟩
    refine ⟨fun x inside => ?_, fun x inside => ?_, Finset.disjoint_left.mpr fun x one two => ?_,
      Finset.disjoint_left.mpr fun x one two => ?_, fun _ inside => absurd inside List.not_mem_nil⟩
    · exact Finset.inl_mem_disjSum.mp (taken ((mem_toFinset_map_inl T _).mpr ⟨x, List.mem_toFinset.mp inside, rfl⟩))
    · exact Finset.inl_mem_disjSum.mp (kept (List.mem_toFinset.mpr
        ((mem_merge_inl o.choice S x).mpr (List.mem_toFinset.mp inside))))
    · exact Finset.disjoint_left.mp apart ((mem_toFinset_map_inl T _).mpr ⟨x, List.mem_toFinset.mp one, rfl⟩)
        (List.mem_toFinset.mpr ((mem_merge_inl o.choice S x).mpr (List.mem_toFinset.mp two)))
    · exact Finset.disjoint_left.mp fresh ((mem_toFinset_map_inl Mk _).mpr ⟨x, List.mem_toFinset.mp one, rfl⟩)
        (Finset.inl_mem_disjSum.mpr two)
  · rintro ⟨taken, kept, apart, fresh, -⟩
    refine ⟨fun x inside => ?_, fun x inside => ?_, Finset.disjoint_left.mpr fun x one two => ?_,
      Finset.disjoint_left.mpr fun x one two => ?_, fun _ inside => absurd inside List.not_mem_nil⟩
    · obtain ⟨y, member, rfl⟩ := (mem_toFinset_map_inl T x).mp inside
      exact Finset.inl_mem_disjSum.mpr (taken (List.mem_toFinset.mpr member))
    · cases x with
      | inl y => exact Finset.inl_mem_disjSum.mpr (kept (List.mem_toFinset.mpr
          ((mem_merge_inl o.choice S y).mp (List.mem_toFinset.mp inside))))
      | inr k => exact Finset.inr_mem_disjSum.mpr (Finset.mem_univ k)
    · obtain ⟨y, member, rfl⟩ := (mem_toFinset_map_inl T x).mp one
      exact Finset.disjoint_left.mp apart (List.mem_toFinset.mpr member)
        (List.mem_toFinset.mpr ((mem_merge_inl o.choice S y).mp (List.mem_toFinset.mp two)))
    · obtain ⟨y, member, rfl⟩ := (mem_toFinset_map_inl Mk x).mp one
      exact Finset.disjoint_left.mp fresh (List.mem_toFinset.mpr member) (Finset.inl_mem_disjSum.mp two)

omit [DecidableEq O] in
theorem shapes_iff (rule : g.rule = variant facts o.rule o.choice) :
    (inline facts o g).Shapes X ↔ g.Shapes X s := by
  have fresh := fresh_iff o g rule
  obtain ⟨grule, gmember, gext, gopening, ⟨T, S, Mk⟩, gseen⟩ := g
  dsimp only at rule
  subst rule
  unfold SchematicRows.Firing.Shapes Firing.Shapes
  rw [fresh]
  change _ ∧ (T.map Sum.inl).Nodup ∧ (Mk.map Sum.inl).Nodup ∧ o.rule.body.take.length = (T.map Sum.inl).length ∧
      o.rule.body.read.length = (merge o.choice S).length ∧
      o.rule.body.produce.length + 0 = (Mk.map Sum.inl).length ∧
      o.rule.collect.length = (gseen.map (Finset.map Function.Embedding.inl)).length ∧ _ ∧ _ ↔
    _ ∧ T.Nodup ∧ Mk.Nodup ∧ (o.rule.body.take.map (own (width o.choice)).applyTerm).length = T.length ∧
      (kept (o.rule.body.read.map (own (width o.choice)).applyTerm) o.choice).length = S.length ∧
      (o.rule.body.produce.map (own (width o.choice)).applyTerm).length = Mk.length ∧
      (o.rule.collect.map (own (width o.choice)).applyTerm).length = gseen.length
  have uses : ∀ selected ∈ (inline facts o ⟨variant facts o.rule o.choice, gmember, gext, gopening, ⟨T, S, Mk⟩,
      gseen⟩).uses, selected.1.WellFormed := by
    intro selected member
    rcases List.mem_append.mp member with taken | read
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp taken
      exact wellFormed_label facts s _
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp read
      exact wellFormed_label facts s _
  have keptLength : (kept (o.rule.body.read.map (own (width o.choice)).applyTerm) o.choice).length =
      holes o.choice := length_kept _ _ (by rw [List.length_map]; exact o.length.symm)
  rw [keptLength, ← o.length]
  have readIff : o.choice.length = (merge o.choice S).length ↔ holes o.choice = S.length := by
    rw [eq_comm, length_merge_iff, eq_comm]
  simp only [List.nodup_map_iff Sum.inl_injective, List.length_map, Nat.add_zero]
  constructor
  · rintro ⟨fresh, takes, made, takeLength, readLength, madeLength, collectLength, -, -⟩
    exact ⟨fresh, takes, made, takeLength, readIff.mp readLength, madeLength, collectLength⟩
  · rintro ⟨fresh, takes, made, takeLength, readLength, madeLength, collectLength⟩
    exact ⟨fresh, takes, made, takeLength, readIff.mpr readLength, madeLength, collectLength, uses,
      fun _ inside => absurd inside List.not_mem_nil⟩

theorem models_perm {L L' : EquationStore Tm} (same : L.Perm L') (σ : Subst rowSig) :
    X.Models (a := PUnit.unit) (b := PUnit.unit) σ L ↔ X.Models (a := PUnit.unit) (b := PUnit.unit) σ L' :=
  ⟨fun solved e inside => solved e (same.mem_iff.mpr inside), fun solved e inside => solved e (same.mem_iff.mp inside)⟩

/-- **The schematic firing of a variant's firing is admitted exactly when the variant's firing is**, for a rule
that leaves the facts alone. -/
theorem admits_iff (apart : LeavesFacts facts o.rule) (rule : g.rule = variant facts o.rule o.choice) :
    (schematicRowStep (O ⊕ Fin n) rules).Admits (inline facts o g) ↔ (step X O E P).Admits g := by
  change (inline facts o g).Admits X ↔ g.Admits X s
  have readHoles : g.Shapes X s → g.selection.read.length = holes o.choice := by
    rintro ⟨-, -, -, -, readLength, -⟩
    rw [← readLength, rule]
    exact length_kept _ _ (by rw [List.length_map]; exact o.length.symm)
  constructor
  · rintro ⟨shapes, enabled, solvable, entails⟩
    have shapes' := (shapes_iff o g rule).mp shapes
    have perm := information_perm o g rule (readHoles shapes')
    refine ⟨shapes', (enabled_iff o g).mp enabled, ?_, fun b σ solved => ?_⟩
    · obtain ⟨b, σ, solved⟩ := solvable
      exact ⟨b, σ, (models_perm perm σ).mp solved⟩
    · exact (holds_iff o g apart rule σ).mp (entails b σ ((models_perm perm σ).mpr solved))
  · rintro ⟨shapes, enabled, solvable, entails⟩
    have perm := information_perm o g rule (readHoles shapes)
    refine ⟨(shapes_iff o g rule).mpr shapes, (enabled_iff o g).mpr enabled, ?_, fun b σ solved => ?_⟩
    · obtain ⟨b, σ, solved⟩ := solvable
      exact ⟨b, σ, (models_perm perm σ).mpr solved⟩
    · exact (holds_iff o g apart rule σ).mpr (entails b σ ((models_perm perm σ).mp solved))

/-! ## The result -/

theorem relabel_withFacts {a : PUnit.{1}} (old : O ⊕ Fin n → Row (OneFrame.Terms Tm) a) (row : O → Tm)
    (same : ∀ o, old (.inl o) = .shared (row o)) :
    ∀ (made : List O) (ps : List Tm) (x : O ⊕ Fin n),
      RuleSyntax.relabel (Tm := fun a => Row (OneFrame.Terms Tm) a) old (made.map Sum.inl) (ps.map Row.shared) x =
        Sum.elim (fun o => .shared (RuleSyntax.relabel (Tm := OneFrame.Terms Tm) (a := a) row made ps o))
          (fun k => old (.inr k)) x
  | [], _, .inl o => same o
  | [], _, .inr _ => rfl
  | _ :: _, [], .inl o => same o
  | _ :: _, [], .inr _ => rfl
  | m :: made, p :: ps, x => by
      simp only [List.map_cons, RuleSyntax.relabel]
      cases x with
      | inl o =>
          by_cases equal : o = m
          · subst equal
            simp
          · have different : (Sum.inl o : O ⊕ Fin n) ≠ .inl m := fun h => equal (Sum.inl_injective h)
            rw [ite_eq_right_iff.mpr (fun h => absurd h different), relabel_withFacts old row same made ps (.inl o)]
            simp [equal]
      | inr k =>
          rw [ite_eq_right_iff.mpr (fun h => absurd h Sum.inr_ne_inl), relabel_withFacts old row same made ps (.inr k)]
          rfl

/-- **The result of the schematic firing is the state with facts of the variant's result**, its knowledge in
the order of the schematic information. -/
theorem result_eq (rule : g.rule = variant facts o.rule o.choice) :
    (inline facts o g).result X = withFacts facts { g.result X s with knowledge := (inline facts o g).information X } := by
  obtain ⟨grule, gmember, gext, gopening, ⟨T, S, Mk⟩, gseen⟩ := g
  dsimp only at rule
  subst rule
  let g : Firing O E P s.frame := ⟨variant facts o.rule o.choice, gmember, gext, gopening, ⟨T, S, Mk⟩, gseen⟩
  unfold SchematicRows.Firing.result withFacts
  congr 1
  · ext x
    cases x with
    | inl y =>
        simp [inline, Selection.commit, fire, Firing.result]
    | inr k =>
        simp [inline, Selection.commit, fire]
  · funext x
    change RuleSyntax.relabel (Tm := fun a => Row (OneFrame.Terms Tm) a)
      (fun x => ((withFacts facts s).label x).act X (Subst.id rowSig)) (Mk.map Sum.inl)
      ((SchematicRows.Rule.ofShared o.rule).outputs X (gopening ∘ₛ own (width o.choice))) x = _
    rw [SchematicRows.Rule.outputs_ofShared]
    have outputs : (o.rule.body.produce.map (fun t => Row.shared (X.act (gopening ∘ₛ own (width o.choice)) t)) :
        List (Row (OneFrame.Terms Tm) PUnit.unit)) =
        ((o.rule.body.produce.map (own (width o.choice)).applyTerm).map gopening.applyTerm).map
          (Row.shared (Tm := OneFrame.Terms Tm) (a := PUnit.unit)) := by
      rw [map_applyTerm_comp, List.map_map]
      rfl
    rw [outputs, relabel_withFacts _ (g.row X s) (fun _ => rfl)]
    cases x <;> rfl

#print axioms realized_iff
#print axioms forall_terms_variant
#print axioms holds_iff
#print axioms fresh_iff
#print axioms enabled_iff
#print axioms shapes_iff
#print axioms admits_iff
#print axioms result_eq

end Admission

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines.SchematicFacts
