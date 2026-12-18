module

public import Mettapedia.GSLT.Compilation.Correctness.FamilyConversion

/-!
# Transport of complete checked records

A witness in a finite table names positions in that table. Projecting
those positions recovers the authored proof. The two ways of carrying
the proof agree, including the visits inside a quantified premise.
The receiving table can choose different presentations of the same
instruction when it also contains unused rows.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation.Family.Conversion

open _root_.CategoryTheory
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.LanguageDef (mapPattern mapPattern_id)
open Mettapedia.GSLT.LanguageDef.SchematicTransport (PresentationMap Rules)
open AuthoredStages.RuleObservations (positions)
open AuthoredStages.RuleObservations renaming sequence → positionsList
open TypedFirings (typing)
open ContextualReduction (Judgment)
open ResolvedCollections (Visit)

abbrev Record (A : Stage) := ResolvedSteps.Record A.family.source.literals A.family.reading

abbrev Observed (A : Stage) (j : Judgment) (s : Pattern) (x : Record A) :=
  ResolvedSteps.Observed A.family.source.literals A.family.reading A.provider j.ambient j.input j.output s x
    (typing A.family.signature j.free)

abbrev Executed (A : Stage) (j : Judgment) (s : Pattern) (x : Record A) :=
  ResolvedSteps.Run A.family.source.literals A.family.reading A.provider j.ambient j.input j.output s x
    (typing A.family.signature j.free)

def replay (A : Stage) (j : Judgment) (s : Pattern) (x : Record A) :=
  ResolvedSteps.replay A.family.source.literals A.family.reading A.provider
    (OpenTypingSearch.typed A.family.signature j.free) j.ambient j.input j.output s x

def answers (A : Stage) (j : Judgment) (s : Pattern) (n : ℕ) :=
  (ResolvedSteps.search A.family.source.literals A.family.reading A.provider
    (OpenTypingSearch.typed A.family.signature j.free) j.ambient j.input j.output s n).map Subtype.val

variable {A B : Stage} {f : A ⟶ B}

def translate (f : A ⟶ B) (x : Record A) (ys : List B.family.Use) : Record B :=
  ⟨f.syntaxMap.term x.before,f.syntaxMap.rules.carry x.proof,f.syntaxMap.term x.after,
    ys.map Visit.offer,f.syntaxMap.term x.target⟩

theorem observed_iff {j s x} :
    Observed A j s x ↔ ∃ k, ∀ n ≥ k, x ∈ answers A j s n ∧ (replay A j s x).run n := by
  constructor
  · intro ok
    obtain ⟨i,found⟩ := ResolvedSteps.seen _ _ _ (OpenTypingSearch.typed A.family.signature j.free)
      _ _ _ _ _ ok
    obtain ⟨m,checked⟩ := (replay A j s x).complete ok
    exact ⟨max i m,fun n le => ⟨List.mem_map_of_mem (found n ((Nat.le_max_left ..).trans le)),
      checked n ((Nat.le_max_right ..).trans le)⟩⟩
  · rintro ⟨k,ready⟩
    exact (replay A j s x).sound k (ready k le_rfl).2

section Records

variable {j : Judgment} {s : Pattern} {x : Record A}

theorem observed (safe : supported f) {xs : List A.family.Use} {ys : List B.family.Use}
    (ok : Observed A j s x) (data : xs.map Visit.offer = x.data) (matched : Matches f.syntaxMap xs ys) :
    Observed B (question f.syntaxMap.symbols j) (f.syntaxMap.term s) (translate f x ys) := by
  obtain ⟨left,right,pre,post,tr,ids⟩ := ok
  have same := A.family.decoded.mp (ids.trans data.symm)
  obtain rfl := same
  obtain ⟨moved,seen⟩ := FormationImages.trace f.syntaxMap tr matched
  exact ⟨f.syntaxMap.terms.typed left,f.syntaxMap.terms.typed right,
    (supported_iff f).mp safe pre,(supported_iff f).mp safe post,moved,congrArg (List.map Visit.offer) seen⟩

theorem selected (safe : supported f) (ok : Observed A j s x) :
    ∃ xs : List A.family.Use, xs.map Visit.offer = x.data ∧
      Observed B (question f.syntaxMap.symbols j) (f.syntaxMap.term s)
        (translate f x (f.select xs)) := by
  obtain ⟨tr,data⟩ := ok.2.2.2.2
  exact ⟨_,data,observed safe ok data (f.legal _)⟩

theorem retract {g : B ⟶ A} (safe : supported f) (back : supported g)
    (split : f.syntaxMap.comp g.syntaxMap = PresentationMap.id A.provider A.family.signature)
    {xs : List A.family.Use} {ys : List B.family.Use}
    (data : xs.map Visit.offer = x.data) (matched : Matches f.syntaxMap xs ys) :
    Observed A j s x ↔
      Observed B (question f.syntaxMap.symbols j) (f.syntaxMap.term s) (translate f x ys) := by
  refine ⟨fun h => observed safe h data matched,fun h => ?_⟩
  have reverse : Matches g.syntaxMap ys xs := by
    rw [matches_iff,(matches_iff ..).mp matched,List.map_map]
    refine (List.map_id _).symm.trans (List.map_congr_left fun d _ => ?_)
    exact (image_id A.family A.provider d).symm.trans (by rw [← split];exact image_comp _ _ d)
  have returned := observed back h (xs := ys) rfl reverse
  simp only [translate,← question_comp,← f.syntaxMap.term_comp,f.syntaxMap.rules.composition,data] at returned
  change Observed A (question (f.syntaxMap.comp g.syntaxMap).symbols j)
    ((f.syntaxMap.comp g.syntaxMap).term s)
    ⟨(f.syntaxMap.comp g.syntaxMap).term x.before,(f.syntaxMap.comp g.syntaxMap).rules.carry x.proof,
     (f.syntaxMap.comp g.syntaxMap).term x.after,x.data,(f.syntaxMap.comp g.syntaxMap).term x.target⟩ at returned
  rw [split] at returned
  simpa only [PresentationMap.id,PresentationMap.term,question_id,mapPattern_id,Rules.identity] using returned

/-- With coverage of every receiving declaration, search and replay
eventually succeed on the selected proof at every larger level. -/
theorem cofinal (safe : supported f) (formed : Complete B) (ok : Observed A j s x) :
    ∃ xs : List A.family.Use, xs.map Visit.offer = x.data ∧
      let out := translate f x (f.select xs)
      let ask := question f.syntaxMap.symbols j
      let input := f.syntaxMap.term s
      ∃ k, ∀ n ≥ k, out ∈ answers B ask input n ∧ (replay B ask input out).run n ∧
        DeclarationFamilies.ready B.family.source.literals B.family.reading n ∧
        Executed B ask input out (ResolvedEquations.level B.family.source.literals B.family.reading n) := by
  obtain ⟨xs,read,received⟩ := selected safe ok
  obtain ⟨i,search⟩ := observed_iff.mp received
  obtain ⟨j,runs⟩ := (ResolvedSteps.common_iff ..).mp ⟨formed,received⟩
  refine ⟨xs,read,max i j,fun n le => ?_⟩
  obtain ⟨found,seen⟩ := search n ((Nat.le_max_left ..).trans le)
  exact ⟨found,seen,runs n ((Nat.le_max_right ..).trans le)⟩

end Records

namespace Routing

variable (r : Routing f) (D : Table A)

theorem at_row {i : ℕ} {v : A.family.Use} (h : D.rewrites[i]? = some v) :
    ∃ w, (r.table D).rewrites[i]? = some w ∧
      FormationImages.aligned f.syntaxMap A.family.sites B.family.sites v w := by
  obtain ⟨inside,rfl⟩ := List.getElem?_eq_some_iff.mp h
  have paired := List.forall₂_iff_get.mp (f.legal D.rewrites)
  have bound := inside.trans_eq paired.1
  exact ⟨_,List.getElem?_eq_getElem bound,paired.2 i inside bound⟩

theorem at_positions (ps : List ℕ) {xs : List A.family.Use}
    (read : ps.mapM (fun i => D.rewrites[i]?) = some xs) :
    ∃ ys, ps.mapM (fun i => (r.table D).rewrites[i]?) = some ys ∧
      Matches f.syntaxMap xs ys ∧
      ∀ i ∈ ps, TypedFirings.origin B.family.sites (r.table D).rewrites i =
        f.syntaxMap.rules.index (TypedFirings.origin A.family.sites D.rewrites i) := by
  induction ps generalizing xs with
  | nil =>
    cases read
    exact ⟨[],rfl,.nil,by simp⟩
  | cons i ps ih =>
    rw [List.mapM_cons] at read
    obtain ⟨v,hv,tail⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨us,hu,rest⟩ := Option.bind_eq_some_iff.mp tail
    cases rest
    obtain ⟨w,here,aligned⟩ := r.at_row D hv
    obtain ⟨ys,hy,matched,atPos⟩ := ih hu
    refine ⟨w :: ys,?_,List.Forall₂.cons aligned matched,?_⟩
    · rw [List.mapM_cons,here,hy]
      rfl
    · intro k h
      rcases List.mem_cons.mp h with rfl | m
      · unfold TypedFirings.origin
        erw [here,hv]
        exact aligned.1
      · exact atPos k m

private def Agrees (ps : List ℕ) :=
  ∀ i ∈ ps, TypedFirings.origin B.family.sites (r.table D).rewrites i =
    f.syntaxMap.rules.index (TypedFirings.origin A.family.sites D.rewrites i)

mutual
private theorem carry_one (w : Witness) (agree : r.Agrees D (positions w)) :
    let m := (r.presentation D).rules.carry w
    positions m = positions w ∧
      m.mapRules (TypedFirings.origin B.family.sites (r.table D).rewrites) =
        f.syntaxMap.rules.carry (w.mapRules (TypedFirings.origin A.family.sites D.rewrites)) := by
  cases w with
  | base => exact ⟨rfl,rfl⟩
  | premiseStep w _ _ _ =>
    obtain ⟨order,proof⟩ := carry_one w agree
    exact ⟨order,congrArg (fun d => Witness.premiseStep d _ _ _) proof⟩
  | rule i _ ws =>
    obtain ⟨order,proof⟩ := carry_many ws (fun j h => agree j (List.mem_cons_of_mem _ h))
    have index := agree i List.mem_cons_self
    exact ⟨congrArg (List.cons i) order,congrArg₂ (fun j ds => Witness.rule j _ ds) index proof⟩
  | forAll ws =>
    obtain ⟨order,proof⟩ := carry_many ws agree
    exact ⟨order,congrArg Witness.forAll proof⟩
termination_by structural w

private theorem carry_many (ws : List Witness) (agree : r.Agrees D (positionsList ws)) :
    let ms := (r.presentation D).rules.carryList ws
    positionsList ms = positionsList ws ∧
      Witness.mapRulesList (TypedFirings.origin B.family.sites (r.table D).rewrites) ms =
        f.syntaxMap.rules.carryList (Witness.mapRulesList (TypedFirings.origin A.family.sites D.rewrites) ws) := by
  cases ws with
  | nil => exact ⟨rfl,rfl⟩
  | cons w ws =>
    obtain ⟨left,head⟩ := carry_one w (fun i h => agree i (List.mem_append_left _ h))
    obtain ⟨right,tail⟩ := carry_many ws (fun i h => agree i (List.mem_append_right _ h))
    exact ⟨congrArg₂ List.append left right,congrArg₂ List.cons head tail⟩
termination_by structural ws
end

/-- All slot numbers, assignments and ordered children of the physical
proof are transported. The projected witness is the prescribed one. -/
theorem witness (w : Witness) {xs : List A.family.Use}
    (read : (positions w).mapM (fun i => D.rewrites[i]?) = some xs) :
    let moved := (r.presentation D).rules.carry w
    ∃ ys, (positions moved).mapM (fun i => (r.table D).rewrites[i]?) = some ys ∧
      Matches f.syntaxMap xs ys ∧
      moved.mapRules (TypedFirings.origin B.family.sites (r.table D).rewrites) =
        f.syntaxMap.rules.carry (w.mapRules (TypedFirings.origin A.family.sites D.rewrites)) := by
  obtain ⟨ys,seen,matched,agree⟩ := r.at_positions D (positions w) read
  obtain ⟨order,proof⟩ := r.carry_one D w agree
  exact ⟨ys,order.symm ▸ seen,matched,proof⟩

variable {j : Judgment} {s : Pattern} {x : Record A}

/-- A fixed target table sees the images at the physical positions
used by the proof. Their instruction word is also that of the arrow
applied just to the used positions. -/
theorem executed (ok : Executed A j s x D) :
    ∃ (xs : List A.family.Use) (ys : List B.family.Use),
      xs.map Visit.offer = x.data ∧ B.family.word ys = B.family.word (f.select xs) ∧
      Executed B (question f.syntaxMap.symbols j) (f.syntaxMap.term s)
        (translate f x ys) (r.table D) := by
  obtain ⟨a,b,left,right,xs,w,read,indices,offers,fire,steps⟩ := ok
  obtain ⟨ys,seen,matched,back⟩ := r.witness D w read
  have same := ((matches_iff ..).mp matched).trans ((matches_iff ..).mp (f.legal xs)).symm
  have issued := transfer _ _ _ _ f.syntaxMap xs ys matched ((A.family.firing_iff ..).mpr fire)
  have converts {u v} (h : ConditionalExecution.conversion (ScopedContexts.compile A.provider D.language) u v) :=
    (ConditionalExecution.conversion_iff B.provider (r.table D).language .schematic
      (f.syntaxMap.term u) (f.syntaxMap.term v)).mpr
      ((r.presentation D).conversion ((ConditionalExecution.conversion_iff ..).mp h))
  refine ⟨xs,ys,offers,same,f.syntaxMap.terms.typed a,f.syntaxMap.terms.typed b,
    converts left,converts right,ys,(r.presentation D).rules.carry w,seen,
    back.trans (congrArg f.syntaxMap.rules.carry indices),rfl,(B.family.firing_iff ..).mp issued,?_⟩
  intro select
  exact (ScopedContexts.fires_iff _ _ .presentation select _ _ _).mpr
    ((r.presentation D).raw ((ScopedContexts.fires_iff _ _ .presentation select _ _ _).mp (steps select)))

end Routing

#print axioms Routing.witness
#print axioms observed
#print axioms retract
#print axioms cofinal
#print axioms Routing.executed

end Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation.Family.Conversion
