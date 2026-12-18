module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.RuleOccurrences.Replay
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Scope.StartPrivacy
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Contextual

/-!
# Fresh openings for replay

An opening must separate all mentions of the source state from the
locals of the rule. For a held rule this includes arguments in the
registry. Native contextual frames have a coproduct. With a single
infinite supply of free variables only the finitely many variables of
the two supports need to be separated. The same allocation principle
works for both.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax

open Interface (Frames)
open Interface.Step.Run (continuous)
open RuleOccurrences

universe uO uT uH uE uOcc uSite uR uC uZ

variable {Obj : Type uO} {Tm : Obj → Type uT} {Hom : Obj → Obj → Type uH}
  {X : Frames Tm Hom} {O : Type uOcc} {E : Extensions.{uO, uH, uE} Hom}
  {P : Program.{uO,uT,uSite} Tm}

/-- Independent assignments need to be combined only on the indicated
finite lists. This also covers frames without a global coproduct. -/
def FreshOpenings (X : Frames Tm Hom) (E : Extensions.{uO,uH,uE} Hom) : Prop :=
  ∀ (a l : Obj) (state : List (Tm a)) (rule : List (Tm l)),
    ∃ (e : E.Ext a) (ω : Hom l (E.target e)),
    ∀ (b : Obj) (g : Hom a b) (h : Hom l b), ∃ τ : Hom (E.target e) b,
      (∀ t ∈ state, X.E (X.act τ (X.act (E.weaken e) t)) (X.act g t)) ∧
       ∀ t ∈ rule, X.E (X.act τ (X.act ω t)) (X.act h t)

namespace FreshOpenings

theorem contextual (S : Mettapedia.OSLF.Binding.Signature) :
    FreshOpenings (Frames.contextual S) (Contextual.declarations S) := by
  intro a l _ _
  refine ⟨l,Contextual.canonicalOpening S a l,?_⟩
  intro b g h
  exact ⟨Contextual.copair S g h,fun t _ => Contextual.copair_weaken S g h t,
    fun t _ => Contextual.copair_opening S g h t⟩

open Interface.Bridges.Kernel.InterpretedFrames (frames extensions)

theorem interpreted (Value : Type uT) : FreshOpenings (frames.{uT,uO} Value) extensions := by
  intro a l _ _
  refine ⟨l,Prod.snd,?_⟩
  intro b g h
  exact ⟨fun env => (g env,h env),fun _ _ => rfl,fun _ _ => rfl⟩

open Mettapedia.Logic.LP

/-- Move the used locals away from the support of the store. A
permutation makes the chosen names distinct even on repeated uses. -/
theorem freeTerms (sig : LPSignature) [DecidableEq sig.vars] [Infinite sig.vars] :
    FreshOpenings (OneFrame.frames (FirstOrder.action sig)) (OneFrame.ext (FirstOrder.action sig)) := by
  intro a l state rule
  let old := Scope.termsUnknowns (sig := sig) state
  let used := Scope.termsUnknowns (sig := sig) rule
  obtain ⟨e,_,moves⟩ := Scope.exists_perm_moving used ∅ old (by simp)
  let ω : Subst sig := fun x => .var (e x)
  refine ⟨PUnit.unit,ω,?_⟩
  intro b g h
  let combined : Subst sig := fun y => if y ∈ old then g y else h (e.symm y)
  refine ⟨combined,?_,?_⟩
  · intro t ht
    change combined.applyTerm ((Subst.id _).applyTerm t) = Subst.applyTerm g t
    rw [Subst.applyTerm_id]
    refine Subst.applyTerm_congr (fun x hx => ?_)
    exact ite_eq_left (show x ∈ old from Scope.mem_termsUnknowns.mpr ⟨t,ht,hx⟩)
  · intro t ht
    change combined.applyTerm (ω.applyTerm t) = Subst.applyTerm h t
    rw [← Subst.applyTerm_comp]
    refine Subst.applyTerm_congr (fun x hx => ?_)
    have away := moves x (Scope.mem_termsUnknowns.mpr ⟨t,ht,hx⟩)
    change combined (e x) = h x
    simp [combined,away]

noncomputable def stateTerms (s : State Tm O) : List (Tm s.frame) :=
  s.knowledge.map Prod.fst ++ s.knowledge.map Prod.snd ++ s.present.toList.map s.label

theorem mem_stateTerms (s : State Tm O) (t : Tm s.frame) : t ∈ stateTerms s ↔ s.Mentions t := by
  simp only [stateTerms,State.Mentions,List.mem_append,List.mem_map,Finset.mem_toList,or_assoc]

/-- At the final state allocate the entire output list apart from the
live identifiers. It need not use the numbers of the original firing. -/
theorem allocate [DecidableEq O] [Infinite O] (avoid : Finset O) (n : ℕ) :
    ∃ xs : List O, xs.Nodup ∧ xs.length = n ∧ Disjoint xs.toFinset avoid := by
  obtain ⟨set,apart,size⟩ :=
    (Set.Finite.infinite_compl avoid.finite_toSet).exists_subset_card_eq n
  refine ⟨set.toList,Finset.nodup_toList _,by rw [Finset.length_toList,size],?_⟩
  rw [Finset.toList_toFinset]
  exact Finset.disjoint_left.mpr fun _ h => apart h

theorem reopen (supply : FreshOpenings X E) {a : Obj} (f : Firing O E P a)
    (s : State Tm O) (made : List O) :
    ∃ (e : E.Ext s.frame) (ω : Hom f.rule.locals (E.target e)), (f.reopen e ω made).Fresh X s := by
  obtain ⟨e,ω,openFresh⟩ := supply s.frame f.rule.locals (stateTerms s) f.rule.terms
  refine ⟨e,ω,?_⟩
  intro b g h
  obtain ⟨τ,old,new⟩ := openFresh b g h
  exact ⟨τ,fun t m => old _ ((mem_stateTerms ..).mpr m),new⟩

theorem retry [DecidableEq O] [Infinite O] (supply : FreshOpenings X E) {s : State Tm O}
    (f : Firing O E P s.frame) (r : (step X O E P).toStep.Run s)
    (ok : f.Admits X s) (live : continuous f.inputs r) :
    ∃ (e : E.Ext r.last.frame) (ω : Hom f.rule.locals (E.target e)) (made : List O),
    let g := f.reopen e ω made
    g.Shapes X r.last ∧ Disjoint made.toFinset r.last.present ∧
      (g.Admits X r.last ↔ X.Solvable (g.information X r.last) ∧
        X.Entails (g.information X r.last) (fun _ σ =>
          Firing.Changes (g.opened X).checks (g.collectOpened X)
            (matchesAt X σ (Firing.previousRows r e) s.present)
            (matchesAt X σ (g.row X r.last) r.last.present))) := by
  obtain ⟨made,nd,len,new⟩ := allocate r.last.present f.selection.made.length
  obtain ⟨e,ω,fresh⟩ := supply.reopen f r.last made
  obtain ⟨_,takes,_,nt,nr,nm,nc⟩ := ok.1
  exact ⟨e,ω,made,⟨fresh,takes,nd,nt,nr,nm.trans len.symm,nc⟩,new,
    f.retry_iff r e ω made ok live fresh nd len new⟩

variable {R : Type uR} {C : Type uC} {Z : Type uZ} {codes : Codes Tm C Z}
    {s : RState Tm O R C Z} {ambient : Set C}

noncomputable def heldTerms (s : RState Tm O R C Z) : List (Tm s.frame) :=
  stateTerms s.toState ++ s.rules.toList.flatMap (fun ρ => (s.held ρ).args)

theorem mem_heldTerms (s : RState Tm O R C Z) (t : Tm s.frame) :
    t ∈ heldTerms s ↔ s.Mentions t := by
  simp only [heldTerms,RState.Mentions,List.mem_append,mem_stateTerms,List.mem_flatMap,Finset.mem_toList]

variable [DecidableEq O] [DecidableEq R]

/-- Supply the extended frame, opening and two fresh lists of numbers
for a retry. The conclusion separates allocation from the remaining
checks on new knowledge, row and rule queries, and code. -/
theorem retry_held [Infinite O] [Infinite R] (supply : FreshOpenings X E)
    (f : RFiring O R E codes s) (r : (tracked X O R E codes ambient).toStep.Run s)
    (ok : f.Admits X ambient) (live : continuous f.inputs r) :
    ∃ (e : E.Ext r.last.frame) (ω : Hom f.spec.locals (E.target e)) (made : List O) (rules : List R),
    let g := f.retry r live e ω made rules
    g.Shapes X ambient ∧ Disjoint made.toFinset r.last.present ∧
      (g.Admits X ambient ↔ X.Solvable (g.information X) ∧
        X.Entails (g.information X) (fun _ σ =>
          f.PreservesQueries r e ω σ ∧ f.CodeChecks r live e ω made rules σ)) := by
  obtain ⟨made,nd,len,new⟩ := allocate r.last.present f.selection.made.length
  obtain ⟨madeR,ndR,lenR,newR⟩ := allocate r.last.rules f.madeRules.length
  obtain ⟨e,ω,openFresh⟩ := supply r.last.frame f.spec.locals (heldTerms r.last) f.spec.terms
  have unused : ∀ ρ ∈ madeR, ρ ∉ r.last.rules :=
    fun _ h => Finset.disjoint_left.mp newR (List.mem_toFinset.mpr h)
  have fresh : (f.retry r live e ω made madeR).Fresh X := by
    refine (RFiring.recast_iff (congrArg codes.unfold (f.use_carried r live).1) ω
      (fun p u => ∀ b (g : Hom r.last.frame b) (h : Hom p.locals b),
        ∃ τ : Hom (E.target e) b,
          (∀ t, r.last.Mentions t → X.E (X.act τ (X.act (E.weaken e) t)) (X.act g t)) ∧
          ∀ t ∈ p.terms, X.E (X.act τ (X.act u t)) (X.act h t))).mpr ?_
    intro b g h
    obtain ⟨τ,old,locals⟩ := openFresh b g h
    exact ⟨τ,fun t m => old _ ((mem_heldTerms ..).mpr m),locals⟩
  exact ⟨e,ω,made,madeR,f.retry_shapes r live e ω made madeR ok fresh nd len ndR lenR unused,
    new,f.retry_iff r live e ω made madeR ok fresh nd len new ndR lenR unused⟩

#print axioms contextual
#print axioms interpreted
#print axioms freeTerms
#print axioms retry
#print axioms retry_held

/-- With a finite supply the store can mention every variable.
Fixing the old state then fixes the image of the new parameter,
so two distinct assignments for that parameter are impossible. -/
theorem finite_obstruction (sig : LPSignature) [Finite sig.vars] [Nonempty sig.vars]
    [Nontrivial (Term sig)] :
    ¬FreshOpenings (OneFrame.frames (FirstOrder.action sig)) (OneFrame.ext (FirstOrder.action sig)) := by
  classical
  let := Fintype.ofFinite sig.vars
  obtain ⟨x⟩ := ‹Nonempty sig.vars›
  intro supply
  let state := (Finset.univ : Finset sig.vars).toList.map (Term.var (σ := sig))
  obtain ⟨e,ω,lift⟩ := supply PUnit.unit PUnit.unit state [Term.var x]
  obtain ⟨u,ne⟩ := exists_ne (ω x : Term sig)
  obtain ⟨τ,old,new⟩ := lift PUnit.unit (Subst.id sig) (fun _ => u)
  have fixed : τ = Subst.id sig := by
    funext y
    have mem : (Term.var y : Term sig) ∈ state :=
      List.mem_map.mpr ⟨y,by simp,rfl⟩
    exact old _ mem
  have obligation := new (Term.var x) (List.mem_singleton_self _)
  change Subst.applyTerm τ (ω x) = u at obligation
  rw [fixed,Subst.applyTerm_id] at obligation
  exact ne obligation.symm

theorem freeTerms_iff (sig : LPSignature) :
    FreshOpenings (OneFrame.frames (FirstOrder.action sig)) (OneFrame.ext (FirstOrder.action sig)) ↔
      Infinite sig.vars ∨ IsEmpty sig.vars ∨ Subsingleton (Term sig) := by
  classical
  constructor
  · intro supply
    by_cases h : Infinite sig.vars
    · exact .inl h
    · have : Finite sig.vars := not_infinite_iff_finite.mp h
      rcases isEmpty_or_nonempty sig.vars with empty | used
      · exact .inr (.inl empty)
      · rcases subsingleton_or_nontrivial (Term sig) with trivial | diff
        · exact .inr (.inr trivial)
        · exact (finite_obstruction sig supply).elim
  · rintro (inf | empty | trivial)
    · exact freeTerms sig
    · intro a l _ _
      refine ⟨PUnit.unit,Subst.id sig,fun _ g h => ⟨g,?_,?_⟩⟩
      · intro t _
        change Subst.applyTerm g ((Subst.id sig).applyTerm t) = Subst.applyTerm g t
        rw [Subst.applyTerm_id]
      · intro t _
        have eq : g = h := funext fun i => isEmptyElim i
        change Subst.applyTerm g ((Subst.id sig).applyTerm t) = Subst.applyTerm h t
        rw [Subst.applyTerm_id,eq]
    · intro a l _ _
      refine ⟨PUnit.unit,Subst.id sig,fun _ g h => ⟨g,?_,?_⟩⟩
      · exact fun _ _ => Subsingleton.elim (α := Term sig) _ _
      · exact fun _ _ => Subsingleton.elim (α := Term sig) _ _

#print axioms freeTerms_iff

end FreshOpenings

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax
