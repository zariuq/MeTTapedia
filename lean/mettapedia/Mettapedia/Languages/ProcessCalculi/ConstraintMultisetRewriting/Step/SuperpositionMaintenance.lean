module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.SuperpositionGivenClause
public import Mettapedia.GSLT.Core.RankedReduction

/-!
# Forward and backward simplification in the scheduled calculus

Only a checked reduction may retire an occurrence. Its premises remain
present and its replacements are both entailed and strictly smaller.
In particular, the well-founded measure is a proof device, not a clause
score computed by the scheduler.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.Maintenance

open Mettapedia.Logic.LP
open Mettapedia.GSLT.Core.GivenClauseLoop Generation
open Mettapedia.GSLT.Core.GivenClauseLoop.Maintenance

variable {sig : LPSignature} [LinearOrder (GroundTerm sig)] [GroundSimplification sig]
variable (ord : GroundedOrder sig) {C D : NClause sig}
  {ps rs : List (NClause sig)} {P : Set (NClause sig)}

omit [GroundSimplification sig] in
theorem orient_instance (θ : Grounding sig) {M : NLit sig} {a b : Term sig}
    (sides : (M.lhs = a ∧ M.rhs = b) ∨ (M.rhs = a ∧ M.lhs = b)) :
    M.ground θ = Lit.make M.negative (θ.groundTerm a) (θ.groundTerm b) := by
  rcases sides with ⟨hl,hr⟩|⟨hr,hl⟩
  · rw [NLit.ground,hl,hr]
  rw [← NLit.ground_flip,NLit.ground]
  simp only [NLit.flip,hr,hl]

/-- The same grounding suffices for the source and each replacement.
This direction gives a work measure independent of the order of queues. -/
theorem smaller (θ : Grounding sig) (law : NSimplification ord.toStableOrder C ps rs)
    (out : D ∈ rs) : ClauseLT (NClause.ground θ D) (NClause.ground θ C) := by
  cases law with
  | tautology | complementary | subsumption => contradiction
  | deleteFalse s t L neg eq =>
    rw [List.mem_singleton.mp out,NClause.ground_middle]
    exact clauseLT_cons _ _
  | demodulation s t M l r σ c other sides decreasing _ =>
    rw [List.mem_singleton.mp out,NClause.ground_cons,NClause.ground_middle,
      orient_instance _ sides,NLit.ground,groundTerm_fill,groundTerm_fill]
    have lt := (groundCtx θ c).fill_lt_fill (ord.gt_ground θ _ _ decreasing)
    have step := Lit.make_lt_make M.negative lt (le_refl (θ.groundTerm other))
    have change {X Y : Lit (GroundTerm sig)} (lt : X < Y) :
        ClauseLT (X ::ₘ NClause.ground θ (s ++ t)) (Y ::ₘ NClause.ground θ (s ++ t)) := by
      have less := dm_replace (NClause.ground θ (s ++ t)) {X} Y
        (fun a h => by rw [Multiset.mem_singleton.mp h]; exact lt)
      rwa [add_comm,Multiset.singleton_add] at less
    exact change step

omit [GroundSimplification sig] in
theorem replacement (θ : Grounding sig) (law : NSimplification ord.toStableOrder C ps rs)
    (source : C ∈ P) (used : ∀ p ∈ ps, p ∈ P) (out : D ∈ rs) :
    Entails (groundInstances P) (NClause.ground θ D) := by
  intro I all
  have before := all _ (ground_mem_groundInstances source θ)
  have symm : ∀ a b, I.rel a b → I.rel b a := fun _ _ h => I.equivalence.symm h
  cases law with
  | tautology | complementary | subsumption => contradiction
  | deleteFalse s t L neg eq =>
    rw [List.mem_singleton.mp out]
    rw [NClause.ground_middle,models_cons,NLit.ground,Lit.holds_make symm,
      neg,ite_eq_left rfl,eq] at before
    exact before.resolve_left (fun h => h (I.equivalence.refl _))
  | demodulation s t M l r σ c other sides _ _ =>
    rw [List.mem_singleton.mp out,NClause.ground_cons,models_cons]
    rw [NClause.ground_middle,models_cons] at before
    refine before.imp_left ?_
    have rule := all _ (ground_mem_groundInstances (used [posLit l r] List.mem_cons_self)
      (groundAfter θ σ))
    rw [NClause.ground_cons,NClause.ground_nil,models_cons,NLit.ground,posLit,
      Lit.holds_make symm] at rule
    have same : I.rel (θ.groundTerm (σ.applyTerm l)) (θ.groundTerm (σ.applyTerm r)) := by
      rw [groundTerm_applyTerm,groundTerm_applyTerm]
      exact rule.resolve_right (not_models_zero _)
    rw [orient_instance θ sides,NLit.ground,groundTerm_fill]
    simp only [groundTerm_fill]
    exact (Lit.holds_make_congr I _ (I.compatible _ same) (I.equivalence.refl _)).mp

variable [WellFoundedLT (GroundTerm sig)]

noncomputable def cost (θ : Grounding sig) (c : NClause sig) :=
  @WellFounded.rank _ ClauseLT clauseLT_wf (NClause.ground θ c)

theorem decreases (θ : Grounding sig) :
    Descends (NSimplification ord.toStableOrder) (cost θ) := by
  intro c p next law d mem
  exact @WellFounded.rank_lt_of_rel _ _ _ ClauseLT clauseLT_wf (smaller ord θ law mem)

variable {s rest : Board (NClause sig)} {x : Entry (NClause sig)}

omit [LinearOrder (GroundTerm sig)] [GroundSimplification sig] [WellFoundedLT (GroundTerm sig)] in
theorem after_activation (take : Remove x true s rest) (out : List (Entry (NClause sig))) :
    Board.total ⟨s.active ++ [x], rest.passive ++ out⟩ =
      s.total ∪ {d | d ∈ out.map Entry.clause} := by
  ext d
  rw [take.decompose,take.same_active]
  simp only [Board.total,List.map_append,List.map_cons,List.map_nil,List.mem_append,
    List.mem_singleton,Set.mem_ofPred_eq,Set.mem_insert_iff,Set.mem_union]
  tauto

omit [LinearOrder (GroundTerm sig)] [GroundSimplification sig] [WellFoundedLT (GroundTerm sig)] in
theorem after_rewrite (out : List (Entry (NClause sig))) :
    Board.total ⟨rest.active, rest.passive ++ out⟩ =
      rest.total ∪ {d | d ∈ out.map Entry.clause} := by
  ext d
  simp [Board.total,or_assoc]

omit [WellFoundedLT (GroundTerm sig)]

theorem retired {ps} {out : List (Entry (NClause sig))}
    (read : ∀ c ∈ ps, c ∈ rest.total)
    (law : NSimplification ord.toStableOrder x.clause ps (out.map Entry.clause)) :
    NRedundant (Board.total ⟨rest.active,rest.passive ++ out⟩) x.clause := by
  rw [after_rewrite]
  apply NSimplification.redundant ord law
  intro d h
  exact (List.mem_append.mp h).imp_left (read d)

variable [DecidableEq sig.vars] [DecidableEq sig.constants] [DecidableEq sig.functionSymbols]
  [DecidableRel ord.gt] [DecidableRel ord.litGt] (r : Agenda.Renamings sig)

local notation "raw" => ord.toStableOrder
local notation "rules" => Agenda.rules raw r

omit [GroundSimplification sig] in
theorem created (e : Entry (NClause sig)) (live : e.clause ∈ s.total)
    (h : C ∈ expand rules e.clause (s.active.map Entry.clause))
    (θ : Grounding sig) : Entails (groundInstances s.total) (NClause.ground θ C) := by
  rw [expand_iff] at h
  rcases h with unary|⟨d,hd,inf⟩|⟨d,hd,inf⟩
  · obtain ⟨_,_,copy,step⟩ := Agenda.unary_from raw unary live
    exact step.consequence copy θ
  · have inD : d ∈ s.total :=
      (List.mem_cons.mp hd).elim (fun eq => eq.symm ▸ live) (fun m => Or.inl m)
    obtain ⟨_,_,_,copy,step⟩ := Agenda.binary_from raw r inf inD live
    exact step.consequence copy θ
  have inD : d ∈ s.total := Or.inl hd
  obtain ⟨_,_,_,copy,step⟩ := Agenda.binary_from raw r inf live inD
  exact step.consequence copy θ

variable {t : Board (NClause sig)} {event : Option (Entry (NClause sig))}

omit [GroundSimplification sig] in
theorem sound_step (move : Move rules (NSimplification raw) s event t)
    (h : C ∈ t.total) (fresh : C ∉ s.total) (θ : Grounding sig) :
    Entails (groundInstances s.total) (NClause.ground θ C) := by
  cases move with
  | idle => exact (fresh h).elim
  | @activate g rest take out result _ =>
    rw [after_activation take] at h
    have mem := h.resolve_left fresh
    refine created ord r g ?_ ?_ θ
    · rw [take.decompose]; exact Set.mem_insert _ _
    · rw [← result]; exact mem
  | rewrite take _ out read law _ =>
    rw [after_rewrite] at h
    rw [take.decompose] at fresh ⊢
    exact replacement ord θ law (Set.mem_insert _ _)
      (fun p hp => Or.inr (read p hp)) (h.resolve_left fun old => fresh (Or.inr old))

theorem remove_step (move : Move rules (NSimplification raw) s event t)
    (h : C ∈ s.total) (gone : C ∉ t.total) : NRedundant t.total C := by
  cases move with
  | idle => exact (gone h).elim
  | activate take =>
    rw [after_activation take] at gone
    exact (gone (Or.inl h)).elim
  | rewrite take _ out read law _ =>
    rw [take.decompose] at h
    rcases h with rfl|old
    · exact retired ord read law
    rw [after_rewrite] at gone
    exact (gone (Or.inl old)).elim

variable {history : ℕ → Board (NClause sig)} {actions : ℕ → Option (Entry (NClause sig))}

theorem derivation (path : ∀ i, Move rules (NSimplification raw)
    (history i) (actions i) (history (i+1))) :
    NDerivation (fun i => (history i).total) where
  sound i _ mem fresh := sound_step ord r (path i) mem fresh
  removes i _ mem gone := remove_step ord r (path i) mem gone

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.Maintenance
