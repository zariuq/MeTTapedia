module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.DeclarationExtension
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.CheckAccepts
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.RelabelTransport

/-!
# Reindex an actual contextual firing

Only the declaration frame and the opening change. The authored rule,
taken/read/made occurrences and the claimed collect sets stay as they
were. Equations and tests are carried by the given frame's contextual
action; no choice of a ground solution or replacement match is made.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.FrameReindex

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open MeTTaCalculus.OccurrenceCommits (Enabled fire)
open Interface (Frames)
open Interface.Frames (Frame)
open Contextual (Terms extend weakenNames declarations)
open Contextual.DeclarationExtension (Map lift liftIso)

variable {S : Signature} {O : Type}

abbrev Action (S : Signature) := Frames (Terms S) (Map (S:=S))

abbrev Instantiates (X : Action S) : Prop :=
  ∀ {A B : Frame S} (f : Map A B) (v : Terms S A),
    X.act f v = instantiateObservation f v

abbrev RuleFiring (O : Type) (P : Program (Terms S)) (F : Frame S) :=
  Firing O (declarations S) P F

abbrev state (X : Action S) (s : State (Terms S) O) {G : Frame S} (f : Map s.frame G) :
    State (Terms S) O :=
  ⟨G,X.applyStore f s.knowledge,s.present,fun o => X.act f (s.label o)⟩

abbrev firing {P : Program (Terms S)} {F G : Frame S}
    (ρ : Map F G) (f : RuleFiring O P F) : RuleFiring O P G :=
  ⟨f.rule,f.occurrence,f.ext,Assignment.compose (lift ρ f.ext) f.opening,f.selection,f.seen⟩

variable {X : Action S} {P : Program (Terms S)}
variable {s : State (Terms S) O} {G : Frame S}

theorem exact_compose (act : Instantiates X) {A B C : Frame S}
    (a : Map A B) (b : Map B C) (v : Terms S A) :
    X.act (Assignment.compose b a) v = X.act b (X.act a v) := by
  simp only [act,instantiateObservation_comp]

theorem exact_inverse (act : Instantiates X) {A B : Frame S}
    (i : (Frames.contextual S).Iso A B) (v : Terms S A) :
    X.act i.inv (X.act i.hom v) = v := by
  rw [act,act]
  exact i.inv_hom v

private theorem entry_action (act : Instantiates X) {F G : Frame S}
    (ρ : Map F G) (D : Frame S) (v : Terms S F) :
    X.act (lift ρ D) (X.act (weakenNames S F D) v) =
      X.act (weakenNames S G D) (X.act ρ v) := by
  simpa only [act] using Contextual.DeclarationExtension.on_entry ρ D v

private theorem checks_map_comp {A B C : Type} (a : A → B) (b : B → C) (c : Check A) :
    (c.map a).map b = c.map (b ∘ a) := by cases c <;> rfl

private theorem body_map_comp {A B C : Type} (a : A → B) (b : B → C) (r : RuleInstance A) :
    (r.map a).map b = r.map (b ∘ a) := by
  cases r
  simp [RuleInstance.map,List.map_map,checks_map_comp,Function.comp_def]

theorem opened (act : Instantiates X) (ρ : Map s.frame G) (f : RuleFiring O P s.frame) :
    (firing ρ f).opened X = (f.opened X).map (X.act (lift ρ f.ext)) := by
  rw [Firing.opened,Firing.opened,body_map_comp]
  apply congrArg (fun m => f.rule.body.map m)
  exact funext fun v => exact_compose act f.opening (lift ρ f.ext) v

theorem collects (act : Instantiates X) (ρ : Map s.frame G) (f : RuleFiring O P s.frame) :
    (firing ρ f).collectOpened X = (f.collectOpened X).map (X.act (lift ρ f.ext)) := by
  simp only [Firing.collectOpened,List.map_map,Function.comp_def]
  exact List.map_congr_left fun v _ => exact_compose act f.opening (lift ρ f.ext) v

theorem row (act : Instantiates X) (ρ : Map s.frame G) (f : RuleFiring O P s.frame) (o : O) :
    (firing ρ f).row X (state X s ρ) o = X.act (lift ρ f.ext) (f.row X s o) :=
  (entry_action act ρ f.ext (s.label o)).symm

private theorem old_information (act : Instantiates X) (ρ : Map s.frame G) (D : Frame S) :
    X.applyStore (weakenNames S G D) (state X s ρ).knowledge =
      X.applyStore (lift ρ D) (X.applyStore (weakenNames S s.frame D) s.knowledge) := by
  simp only [Frames.applyStore,List.map_map,Function.comp_def]
  exact List.map_congr_left fun e _ =>
    Prod.ext (entry_action act ρ D e.1).symm (entry_action act ρ D e.2).symm

private theorem matching (act : Instantiates X) (ρ : Map s.frame G) (f : RuleFiring O P s.frame)
    (qs : List (Terms S (extend S s.frame f.ext))) (chosen : List O) :
    (firing ρ f).matching X (state X s ρ) (qs.map (X.act (lift ρ f.ext))) chosen =
      X.applyStore (lift ρ f.ext) (f.matching X s qs chosen) := by
  simp only [Firing.matching,Frames.applyStore,List.zipWith_map_left,List.map_zipWith,row act]
  rfl

theorem information (act : Instantiates X) (ρ : Map s.frame G) (f : RuleFiring O P s.frame) :
    (firing ρ f).information X (state X s ρ) = X.applyStore (lift ρ f.ext) (f.information X s) := by
  unfold Firing.information
  rw [opened act ρ f]
  simp only [RuleInstance.map,Frames.applyStore_append,declarations]
  rw [old_information act ρ f.ext,matching act ρ f,matching act ρ f]
  rfl

private theorem matches_mapped {A B C : Frame S} (ρ : Map A B) (σ : Map B C)
    (label : O → Terms S A) (live : Finset O) (p : Terms S A) :
    matchesAt X σ (fun o => X.act ρ (label o)) live (X.act ρ p) =
      matchesAt X (X.comp σ ρ) label live p := by
  ext o
  simp only [mem_matchesAt,X.act_comp]

private theorem check_mapped {A B C : Frame S} (ρ : Map A B) (σ : Map B C)
    (label : O → Terms S A) (live : Finset O) (c : Check (Terms S A)) :
    checkHolds X σ (fun o => X.act ρ (label o)) live (c.map (X.act ρ)) ↔
      checkHolds X (X.comp σ ρ) label live c := by
  cases c with
  | equal a b => simp only [Check.map,checkHolds,X.act_comp]
  | predicate q p => rw [Check.map,checkHolds_predicate_iff,checkHolds_predicate_iff,matches_mapped]
  | count p n => simp only [Check.map,checkHolds,matches_mapped]

theorem holds (act : Instantiates X) (ρ : Map s.frame G) (f : RuleFiring O P s.frame)
    {B : Frame S} (σ : Map (extend S G f.ext) B) :
    (firing ρ f).Holds X (state X s ρ) σ ↔ f.Holds X s (X.comp σ (lift ρ f.ext)) := by
  have rows := funext (row act ρ f)
  rw [Firing.Holds,Firing.Holds,opened act ρ f,collects act ρ f,rows]
  simp only [RuleInstance.map,List.zip_map_left,List.forall_mem_map]
  apply and_congr
  · exact forall₂_congr fun c _ => check_mapped (lift ρ f.ext) σ (f.row X s) s.present c
  · refine forall₂_congr fun q _ => ?_
    change matchesAt X σ (fun o => X.act (lift ρ f.ext) (f.row X s o)) s.present
      (X.act (lift ρ f.ext) q.1) = q.2 ↔ _
    rw [matches_mapped]

private theorem mention_preimage (ρ : Map s.frame G) (v : Terms S G)
    (mentioned : (state X s ρ).Mentions v) :
    ∃ old, s.Mentions old ∧ X.act ρ old = v := by
  simp only [State.Mentions,state,Frames.applyStore,List.map_map,Function.comp_def] at mentioned
  rcases mentioned with a | b | ⟨o,live,e⟩
  · obtain ⟨p,hit,e⟩ := List.mem_map.mp a
    exact ⟨p.1,.inl (List.mem_map_of_mem hit),e⟩
  · obtain ⟨p,hit,e⟩ := List.mem_map.mp b
    exact ⟨p.2,.inr (.inl (List.mem_map_of_mem hit)),e⟩
  · exact ⟨s.label o,.inr (.inr ⟨o,live,rfl⟩),e⟩

theorem fresh (act : Instantiates X) (i : (Frames.contextual S).Iso s.frame G)
    (f : RuleFiring O P s.frame) (ok : f.Fresh X s) :
    (firing i.hom f).Fresh X (state X s i.hom) := by
  intro B g h
  obtain ⟨u,entryPart,rulePart⟩ := ok B (X.comp g i.hom) h
  let extended := liftIso i f.ext
  refine ⟨X.comp u extended.inv,?_,?_⟩
  · intro v mentioned
    obtain ⟨old,used,rfl⟩ := mention_preimage i.hom v mentioned
    change X.E (X.act (X.comp u extended.inv)
      (X.act (weakenNames S G f.ext) (X.act i.hom old))) (X.act g (X.act i.hom old))
    have back : X.act extended.inv (X.act (lift i.hom f.ext) (X.act (weakenNames S s.frame f.ext) old)) =
        X.act (weakenNames S s.frame f.ext) old := exact_inverse act extended _
    rw [← entry_action act i.hom f.ext old,X.act_comp,back,← X.act_comp g i.hom old]
    exact entryPart old used
  · intro v used
    change X.E (X.act (X.comp u extended.inv)
      (X.act (Assignment.compose extended.hom f.opening) v)) (X.act h v)
    rw [exact_compose act f.opening extended.hom,X.act_comp,exact_inverse act extended]
    exact rulePart v used

private theorem solution_image (act : Instantiates X) {A B C : Frame S}
    (i : (Frames.contextual S).Iso A B) (σ : Map A C) (k : EquationStore (Terms S A))
    (ok : X.Models σ k) : X.Models (X.comp σ i.inv) (X.applyStore i.hom k) := by
  apply (Frames.models_applyStore i.hom (X.comp σ i.inv) k).mpr
  apply (Frames.models_congr (fun v => ?_) k).mpr ok
  rw [X.act_comp,X.act_comp,exact_inverse act i]

variable [DecidableEq O]

/-- Admission remains the same check at the reindexed state: in
particular, unsolved information does not become an authorization. -/
theorem admits (act : Instantiates X) (i : (Frames.contextual S).Iso s.frame G)
    (f : RuleFiring O P s.frame) (ok : f.Admits X s) :
    (firing i.hom f).Admits X (state X s i.hom) := by
  refine ⟨⟨fresh act i f ok.1.1,ok.1.2⟩,ok.2.1,?_,?_⟩
  · obtain ⟨B,σ,known⟩ := ok.2.2.1
    rw [information act i.hom f]
    exact ⟨B,X.comp σ (lift i.inv f.ext),solution_image act (liftIso i f.ext) σ _ known⟩
  · intro B σ known
    rw [information act i.hom f] at known
    exact (holds act i.hom f σ).mpr (ok.2.2.2 B _ ((Frames.models_applyStore ..).mp known))

theorem result_label (act : Instantiates X) (ρ : Map s.frame G) (f : RuleFiring O P s.frame) (o : O) :
    ((firing ρ f).result X (state X s ρ)).label o = X.act (lift ρ f.ext) ((f.result X s).label o) := by
  simp only [Firing.result,opened act,RuleInstance.map]
  have rows := funext (row act ρ f)
  rw [rows]
  exact (JointFirings.map_family (X.act (lift ρ f.ext)) (f.row X s) f.selection.made (f.opened X).produce o).symm

theorem result (act : Instantiates X) (ρ : Map s.frame G) (f : RuleFiring O P s.frame) :
    (firing ρ f).result X (state X s ρ) = state X (f.result X s) (lift ρ f.ext) :=
  congrArg₂ (fun k label => (⟨extend S G f.ext,k,fire s.present (f.selection.commit (T:=Unit)),label⟩ :
    State (Terms S) O)) (information act ρ f) (funext (result_label act ρ f))

omit [DecidableEq O] in
private theorem ledger_inverse (act : Instantiates X) (i : (Frames.contextual S).Iso s.frame G) :
    (state X (state X s i.hom) i.inv).knowledge = s.knowledge := by
  simp only [Frames.applyStore,List.map_map,Function.comp_def,exact_inverse act i,Prod.eta]
  exact List.map_id s.knowledge

omit [DecidableEq O] in
private theorem labels_inverse (act : Instantiates X) (i : (Frames.contextual S).Iso s.frame G) :
    (state X (state X s i.hom) i.inv).label = s.label :=
  funext fun o => exact_inverse act i (s.label o)

omit [DecidableEq O] in
theorem state_inverse (act : Instantiates X) (i : (Frames.contextual S).Iso s.frame G) :
    state X (state X s i.hom) i.inv = s :=
  congrArg₂ (fun k labels => (⟨s.frame,k,s.present,labels⟩ : State (Terms S) O))
    (ledger_inverse act i) (labels_inverse act i)

omit [DecidableEq O] in
theorem firing_inverse (i : (Frames.contextual S).Iso s.frame G) (f : RuleFiring O P s.frame) :
    firing i.inv (firing i.hom f) = f := by
  cases f with
  | mk r member D opening selection seen =>
    have original : Assignment.compose (lift i.inv D) (Assignment.compose (lift i.hom D) opening) = opening := by
      exact (Assignment.compose_associative opening (lift i.hom D) (lift i.inv D)).trans
        ((congrArg (fun q => Assignment.compose q opening) (Contextual.DeclarationExtension.inverse_comp i D)).trans
          (Assignment.compose_identity_left opening))
    simp only [firing,original]

theorem admits_iff (act : Instantiates X) (i : (Frames.contextual S).Iso s.frame G)
    (f : RuleFiring O P s.frame) :
    (firing i.hom f).Admits X (state X s i.hom) ↔ f.Admits X s := by
  refine ⟨?_,admits act i f⟩
  intro ok
  have back := admits (s := state X s i.hom) (G := s.frame) act i.symm (firing i.hom f) ok
  -- Pointwise the frame returned by the inverse is the original frame.
  change (firing i.inv (firing i.hom f)).Admits X (state X (state X s i.hom) i.inv) at back
  rw [firing_inverse i f] at back
  change f.Admits X (⟨s.frame,(state X (state X s i.hom) i.inv).knowledge,s.present,
    (state X (state X s i.hom) i.inv).label⟩ : State (Terms S) O) at back
  rw [ledger_inverse act i,labels_inverse act i] at back
  exact back

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.FrameReindex
