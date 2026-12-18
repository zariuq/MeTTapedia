module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.Toolkit

/-!
# Frames below a computation, and stores that only grow

**The frame rule**, for every discipline, program and supply, plugging a computation into a
continuation (`plug`, `plugConfig`: the continuation's frames go below the alternative's own):

* every move, step and run is one in every continuation (`move_plug`, `step_plug`, `runs_plug`);
* conversely, a continuation adds no move before its computation returns (`move_unplug`): a step in a
  continuation is a step of the computation alone, plugged, or it moves an alternative that has
  returned a value to the continuation (`step_of_plug`).

Two further laws of the moves of the source semantics, for any discipline, program and supply.

* **Stores only grow** (`move_store_extends`): every alternative a move makes has the moving
  alternative's store as a prefix. So an equality entailed by a store stays entailed
  (`EntailsEq.append`), and a dead alternative stays dead.
* **Frames below are kept** (`move_keeps_suffix`): an alternative whose frames end with a given
  continuation, and that is not returning a value to it, makes only alternatives whose frames still
  end with that continuation, or refuses. A computation running above a continuation cannot reach into it; it can only return to
  it, through the continuation's top frame.

With the inversion of a demand on an arbitrary pending list (`force_inv`) and of a refused alternative
(`refused_inv`), these let an invariant follow a continuation through an arbitrary computation run
above it.

* **A demand returns its name** (`demand_returns_its_name`): for any program, whatever pending
  computation a demand `(force x)` runs, every finished live alternative returns a value its store
  entails equal to `x`. Two demands of one name therefore agree: this is the law behind sharing.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.FrameLaws

open Elaboration Toolkit

/-! ## The frame rule: plugging a computation into a continuation -/

section FrameRule

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs

variable {S : Signature} {κ : Keys S} {Γ : Ctx S} {star : S.Srt} {Dg : Discipline S Γ star}
  {Pg : Program κ Γ star Dg.Ty} {supplyg : ℕ → Term S Γ star}

/-- **Plug an alternative into a continuation**: the continuation's frames go below its own. A refused
alternative has dropped its frames, so it is left as it is. -/
def plug {Ty : Type} (sfx : List (Frame κ Γ star Ty)) (b : Branch κ Γ star Ty) : Branch κ Γ star Ty :=
  match b.focus with
  | .refused _ _ => b
  | _ => {b with frames := b.frames ++ sfx}

/-- **Every move is a move in every continuation** (the frame rule, for every program). -/
theorem move_plug {w w' : World κ Γ star} {b : Branch κ Γ star Dg.Ty} {bs : Multiset (Branch κ Γ star Dg.Ty)}
    (sfx : List (Frame κ Γ star Dg.Ty)) (moved : Move Dg Pg supplyg w b w' bs) :
    Move Dg Pg supplyg w (plug sfx b) w' (bs.map (plug sfx)) := by
  cases moved with
  | ret K t fs ps =>
      rw [Multiset.map_singleton]
      exact .ret w K t (fs ++ sfx) ps
  | apply K t fs ps matched =>
      have calls : (((Pg.equations.map (callBranch Dg w.scope K t fs ps) : List (Branch κ Γ star Dg.Ty)) :
            Multiset (Branch κ Γ star Dg.Ty))).map (plug sfx) =
          ((Pg.equations.map (callBranch Dg w.scope K t (fs ++ sfx) ps) : List (Branch κ Γ star Dg.Ty)) :
            Multiset (Branch κ Γ star Dg.Ty)) := by
        rw [Multiset.map_coe, List.map_map]
        rfl
      rw [calls]
      exact .apply w K t (fs ++ sfx) ps matched
  | unmatched K t fs ps none =>
      rw [Multiset.map_singleton]
      exact .unmatched w K t (fs ++ sfx) ps none
  | run K t fs ps θ principal =>
      rw [Multiset.map_singleton]
      exact .run w K t (fs ++ sfx) ps θ principal
  | letStart K s p c k fs ps =>
      rw [Multiset.map_singleton]
      exact .letStart w K s p c k (fs ++ sfx) ps
  | letBind K v s p k fs ps =>
      rw [Multiset.map_singleton]
      exact .letBind w K v s p k (fs ++ sfx) ps
  | choice K c d fs ps =>
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
      exact .choice w K c d (fs ++ sfx) ps
  | fail K fs ps =>
      rw [Multiset.map_zero]
      exact .fail w K (fs ++ sfx) ps
  | query K sp p k fs ps h addressed =>
      rw [Multiset.map_map]
      exact .query w K sp p k (fs ++ sfx) ps h addressed
  | add K sp t k fs ps h addressed =>
      rw [Multiset.map_singleton]
      exact .add w K sp t k (fs ++ sfx) ps h addressed
  | remove K sp t k fs ps h addressed r rest split fits =>
      rw [Multiset.map_singleton]
      exact .remove w K sp t k (fs ++ sfx) ps h addressed r rest split fits
  | removeAbsent K sp t k fs ps h addressed none =>
      rw [Multiset.map_singleton]
      exact .removeAbsent w K sp t k (fs ++ sfx) ps h addressed none
  | new K s x k fs ps =>
      rw [Multiset.map_singleton]
      exact .new w K s x k (fs ++ sfx) ps
  | checkStart K T c fs ps =>
      rw [Multiset.map_singleton]
      exact .checkStart w K T c (fs ++ sfx) ps
  | admitted K v T fs ps all =>
      rw [Multiset.map_singleton]
      exact .admitted w K v T (fs ++ sfx) ps all
  | refused K v T fs ps none =>
      rw [Multiset.map_singleton]
      exact .refused w K v T (fs ++ sfx) ps none
  | delay K s x c k fs ps =>
      rw [Multiset.map_singleton]
      exact .delay w K s x c k (fs ++ sfx) ps
  | forcePending K x cell c fs before after bound =>
      rw [Multiset.map_singleton]
      exact .forcePending w K x cell c (fs ++ sfx) before after bound
  | forceDone K x fs ps none =>
      rw [Multiset.map_singleton]
      exact .forceDone w K x (fs ++ sfx) ps none
  | memo K v x fs ps =>
      rw [Multiset.map_singleton]
      exact .memo w K v x (fs ++ sfx) ps

/-- **A continuation adds no move before its computation returns** (the converse frame rule): a move
of an alternative plugged into a continuation, while it is not returning a value to it, is a move of
the alternative alone, plugged into the continuation. -/
theorem move_unplug {w w' : World κ Γ star} {K : List (Constraint κ Γ star)} {f : Focus κ Γ star Dg.Ty}
    {fs sfx : List (Frame κ Γ star Dg.Ty)} {ps : List (Data κ Γ star × Comp κ Γ star Dg.Ty)}
    {bs' : Multiset (Branch κ Γ star Dg.Ty)} (inside : ∀ v, f = .value v → fs ≠ [])
    (moved : Move Dg Pg supplyg w ⟨K, f, fs ++ sfx, ps⟩ w' bs') :
    ∃ bs, Move Dg Pg supplyg w ⟨K, f, fs, ps⟩ w' bs ∧ bs' = bs.map (plug sfx) := by
  generalize hb : (⟨K, f, fs ++ sfx, ps⟩ : Branch κ Γ star Dg.Ty) = B at moved
  have below : ∀ {v : Data κ Γ star} {a : Frame κ Γ star Dg.Ty} {rest : List (Frame κ Γ star Dg.Ty)},
      f = .value v → fs ++ sfx = a :: rest → ∃ fs', fs = a :: fs' ∧ rest = fs' ++ sfx := by
    intro v a rest hf hfs
    obtain ⟨a', fs', rfl⟩ := List.exists_cons_of_ne_nil (inside v hf)
    simp only [List.cons_append, List.cons.injEq] at hfs
    obtain ⟨rfl, rfl⟩ := hfs
    exact ⟨fs', rfl, rfl⟩
  cases moved with
  | ret K0 t fs0 ps0 =>
      injection hb with hK hf hfs hps
      subst hK hf hfs hps
      exact ⟨_, .ret w K t fs ps, by rw [Multiset.map_singleton]; rfl⟩
  | apply K0 t fs0 ps0 matched =>
      injection hb with hK hf hfs hps
      subst hK hf hfs hps
      refine ⟨_, .apply w K t fs ps matched, ?_⟩
      rw [Multiset.map_coe, List.map_map]
      rfl
  | unmatched K0 t fs0 ps0 none =>
      injection hb with hK hf hfs hps
      subst hK hf hfs hps
      exact ⟨_, .unmatched w K t fs ps none, by rw [Multiset.map_singleton]; rfl⟩
  | run K0 t fs0 ps0 θ principal =>
      injection hb with hK hf hfs hps
      subst hK hf hfs hps
      exact ⟨_, .run w K t fs ps θ principal, by rw [Multiset.map_singleton]; rfl⟩
  | letStart K0 s p c k fs0 ps0 =>
      injection hb with hK hf hfs hps
      subst hK hf hfs hps
      exact ⟨_, .letStart w K s p c k fs ps, by rw [Multiset.map_singleton]; rfl⟩
  | letBind K0 v s p k fs0 ps0 =>
      injection hb with hK hf hfs hps
      subst hK hps
      obtain ⟨fs', rfl, rfl⟩ := below hf hfs
      subst hf
      exact ⟨_, .letBind w K v s p k fs' ps, by rw [Multiset.map_singleton]; rfl⟩
  | choice K0 c d fs0 ps0 =>
      injection hb with hK hf hfs hps
      subst hK hf hfs hps
      refine ⟨_, .choice w K c d fs ps, ?_⟩
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
      rfl
  | fail K0 fs0 ps0 =>
      injection hb with hK hf hfs hps
      subst hK hf hfs hps
      exact ⟨_, .fail w K fs ps, by rw [Multiset.map_zero]⟩
  | query K0 sp p k fs0 ps0 h addressed =>
      injection hb with hK hf hfs hps
      subst hK hf hfs hps
      refine ⟨_, .query w K sp p k fs ps h addressed, ?_⟩
      rw [Multiset.map_map]
      rfl
  | add K0 sp t k fs0 ps0 h addressed =>
      injection hb with hK hf hfs hps
      subst hK hf hfs hps
      exact ⟨_, .add w K sp t k fs ps h addressed, by rw [Multiset.map_singleton]; rfl⟩
  | remove K0 sp t k fs0 ps0 h addressed r rest split fits =>
      injection hb with hK hf hfs hps
      subst hK hf hfs hps
      exact ⟨_, .remove w K sp t k fs ps h addressed r rest split fits, by rw [Multiset.map_singleton]; rfl⟩
  | removeAbsent K0 sp t k fs0 ps0 h addressed none =>
      injection hb with hK hf hfs hps
      subst hK hf hfs hps
      exact ⟨_, .removeAbsent w K sp t k fs ps h addressed none, by rw [Multiset.map_singleton]; rfl⟩
  | new K0 s x k fs0 ps0 =>
      injection hb with hK hf hfs hps
      subst hK hf hfs hps
      exact ⟨_, .new w K s x k fs ps, by rw [Multiset.map_singleton]; rfl⟩
  | checkStart K0 T c fs0 ps0 =>
      injection hb with hK hf hfs hps
      subst hK hf hfs hps
      exact ⟨_, .checkStart w K T c fs ps, by rw [Multiset.map_singleton]; rfl⟩
  | admitted K0 v T fs0 ps0 all =>
      injection hb with hK hf hfs hps
      subst hK hps
      obtain ⟨fs', rfl, rfl⟩ := below hf hfs
      subst hf
      exact ⟨_, .admitted w K v T fs' ps all, by rw [Multiset.map_singleton]; rfl⟩
  | refused K0 v T fs0 ps0 none =>
      injection hb with hK hf hfs hps
      subst hK hps
      obtain ⟨fs', rfl, rfl⟩ := below hf hfs
      subst hf
      exact ⟨_, .refused w K v T fs' ps none, by rw [Multiset.map_singleton]; rfl⟩
  | delay K0 s x c k fs0 ps0 =>
      injection hb with hK hf hfs hps
      subst hK hf hfs hps
      exact ⟨_, .delay w K s x c k fs ps, by rw [Multiset.map_singleton]; rfl⟩
  | forcePending K0 x cell c fs0 before after bound =>
      injection hb with hK hf hfs hps
      subst hK hf hfs hps
      exact ⟨_, .forcePending w K x cell c fs before after bound, by rw [Multiset.map_singleton]; rfl⟩
  | forceDone K0 x fs0 ps0 none =>
      injection hb with hK hf hfs hps
      subst hK hf hfs hps
      exact ⟨_, .forceDone w K x fs ps none, by rw [Multiset.map_singleton]; rfl⟩
  | memo K0 v x fs0 ps0 =>
      injection hb with hK hf hfs hps
      subst hK hps
      obtain ⟨fs', rfl, rfl⟩ := below hf hfs
      subst hf
      exact ⟨_, .memo w K v x fs' ps, by rw [Multiset.map_singleton]; rfl⟩

/-- A refused alternative does not move, for every program. -/
theorem refused_no_move {w w' : World κ Γ star} {K : List (Constraint κ Γ star)} {v : Data κ Γ star}
    {T : Dg.Ty} {fs : List (Frame κ Γ star Dg.Ty)} {ps : List (Data κ Γ star × Comp κ Γ star Dg.Ty)}
    {bs : Multiset (Branch κ Γ star Dg.Ty)} (moved : Move Dg Pg supplyg w ⟨K, .refused v T, fs, ps⟩ w' bs) :
    False := by
  generalize hb : (⟨K, .refused v T, fs, ps⟩ : Branch κ Γ star Dg.Ty) = B at moved
  cases moved <;> simp_all

theorem plug_store (sfx : List (Frame κ Γ star Dg.Ty)) (b : Branch κ Γ star Dg.Ty) :
    (plug sfx b).store = b.store := by
  unfold plug
  split <;> rfl

/-- Plug every alternative of a configuration into a continuation. -/
def plugConfig (sfx : List (Frame κ Γ star Dg.Ty)) (C : Config κ Γ star Dg.Ty) : Config κ Γ star Dg.Ty :=
  ⟨C.world, C.branches.map (plug sfx)⟩

/-- **Every step is a step in every continuation.** -/
theorem step_plug (sfx : List (Frame κ Γ star Dg.Ty)) {C C' : Config κ Γ star Dg.Ty}
    (step : Step Dg Pg supplyg C C') : Step Dg Pg supplyg (plugConfig sfx C) (plugConfig sfx C') := by
  cases step with
  | move w w' b rest bs live moved =>
      refine Step.of_eq (b := plug sfx b) (rest := rest.map (plug sfx)) (bs := bs.map (plug sfx)) ?_ ?_ ?_
        (move_plug sfx moved)
      · exact Multiset.map_cons _ _ _
      · exact Multiset.map_add _ _ _
      · rwa [plug_store]

/-- **Every run is a run in every continuation.** -/
theorem runs_plug (sfx : List (Frame κ Γ star Dg.Ty)) {C C' : Config κ Γ star Dg.Ty}
    (runs : Runs Dg Pg supplyg C C') : Runs Dg Pg supplyg (plugConfig sfx C) (plugConfig sfx C') := by
  induction runs with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail (step_plug sfx step)

/-- **A step in a continuation decomposes**: it is a step of the computation alone, plugged into the
continuation, or it moves an alternative that has returned a value to the continuation. -/
theorem step_of_plug {sfx : List (Frame κ Γ star Dg.Ty)} {C C'' : Config κ Γ star Dg.Ty}
    (step : Step Dg Pg supplyg (plugConfig sfx C) C'') :
    (∃ C', Step Dg Pg supplyg C C' ∧ C'' = plugConfig sfx C') ∨
      ∃ b rest, C.branches = b ::ₘ rest ∧ Branch.Finished (D := Dg) b ∧ Solvable b.store ∧
        ∃ w' bs, Move Dg Pg supplyg C.world (plug sfx b) w' bs ∧ C'' = ⟨w', bs + rest.map (plug sfx)⟩ := by
  classical
  generalize hC : plugConfig sfx C = PC at step
  cases step with
  | move w w' b'' rest'' bs live moved =>
      simp only [plugConfig, Config.mk.injEq] at hC
      obtain ⟨rfl, split⟩ := hC
      have member : b'' ∈ C.branches.map (plug sfx) := split ▸ Multiset.mem_cons_self _ _
      obtain ⟨b, inC, rfl⟩ := Multiset.mem_map.mp member
      have whole : C.branches = b ::ₘ C.branches.erase b := (Multiset.cons_erase inC).symm
      have others : rest'' = (C.branches.erase b).map (plug sfx) := by
        rw [whole, Multiset.map_cons] at split
        exact (Multiset.cons_inj_right _).mp split.symm
      subst others
      obtain ⟨K, f, fs, ps⟩ := b
      by_cases finished : Branch.Finished (D := Dg) (⟨K, f, fs, ps⟩ : Branch κ Γ star Dg.Ty)
      · exact .inr ⟨_, _, whole, finished, by rwa [plug_store] at live, w', bs, moved, rfl⟩
      · left
        cases f with
        | refused v T => exact (refused_no_move moved).elim
        | eval c =>
            obtain ⟨bs₀, inner, rfl⟩ := move_unplug (f := .eval c) (fun _ h => by cases h) moved
            exact ⟨_, Step.of_eq whole rfl live inner, by simp only [plugConfig, Multiset.map_add]⟩
        | value u =>
            have inside : ∀ v, Focus.value u = (Focus.value v : Focus κ Γ star Dg.Ty) → fs ≠ [] :=
              fun _ _ empty => finished ⟨empty, u, rfl⟩
            obtain ⟨bs₀, inner, rfl⟩ := move_unplug inside moved
            exact ⟨_, Step.of_eq whole rfl live inner, by simp only [plugConfig, Multiset.map_add]⟩

end FrameRule

variable {D : Discipline MSig [] ()} {Q : Program mkeys [] () D.Ty} {supply : ℕ → MClosed}
  {w w' : World mkeys [] ()} {K : List (Constraint mkeys [] ())} {fs : List (Frame mkeys [] () D.Ty)}
  {ps : List (MData × Comp mkeys [] () D.Ty)} {bs : Multiset (Branch mkeys [] () D.Ty)}

/-! ## Entailed equalities -/

theorem EntailsEq.append {L : List (Constraint mkeys [] ())} {a b : MData} (entailed : EntailsEq K a b) :
    EntailsEq (K ++ L) a b :=
  fun target σ solved => entailed target σ ((models_append σ K L).mp solved).1

theorem EntailsEq.trans {a b c : MData} (first : EntailsEq K a b) (second : EntailsEq K b c) :
    EntailsEq K a c :=
  fun target σ solved => (first target σ solved).trans (second target σ solved)

theorem EntailsEq.symm {a b : MData} (entailed : EntailsEq K a b) : EntailsEq K b a :=
  fun target σ solved => (entailed target σ solved).symm

theorem EntailsEq.refl (a : MData) : EntailsEq K a a := fun _ _ _ => rfl

/-- A new entry is entailed. -/
theorem entails_last (a b : MData) : EntailsEq (K ++ [(a, b)]) a b :=
  fun _ σ solved => ((models_append σ K _).mp solved).2 (a, b) (List.mem_singleton_self _)

/-! ## Inversions on arbitrary pending lists and focuses -/

/-- **A demand** either reads its name, when no pending computation is entailed to be it, or runs a
pending computation entailed to be it, under a frame filling its cell. -/
theorem force_inv {x : MData} (moved : Move D Q supply w ⟨K, .eval (.force x), fs, ps⟩ w' bs) :
    (w' = w ∧ bs = {⟨K, .value x, fs, ps⟩}) ∨
      ∃ e c before after, ps = before ++ (e, c) :: after ∧ EntailsEq K x e ∧ w' = w ∧
        bs = {⟨K, .eval c, .memo e :: fs, before ++ after⟩} := by
  generalize hb : (⟨K, .eval (.force x), fs, ps⟩ : Branch mkeys [] () D.Ty) = b at moved
  cases moved with
  | forcePending K' x' cell c fs' before after bound =>
      injection hb with hK hf hfs hps
      injection hf with hf
      injection hf with hx
      subst hK hx hfs hps
      exact .inr ⟨cell, c, before, after, rfl, bound, rfl, rfl⟩
  | forceDone =>
      injection hb with hK hf hfs hps
      injection hf with hf
      injection hf with hx
      subst hK hx hfs hps
      exact .inl ⟨rfl, rfl⟩
  | _ => simp_all

/-- **A finished alternative does not move.** -/
theorem finished_no_move {u : MData} (moved : Move D Q supply w ⟨K, .value u, [], ps⟩ w' bs) : False := by
  generalize hb : (⟨K, .value u, [], ps⟩ : Branch mkeys [] () D.Ty) = b at moved
  cases moved <;> simp_all

/-- **A refused alternative does not move.** -/
theorem refused_inv {v : MData} {T : D.Ty} (moved : Move D Q supply w ⟨K, .refused v T, fs, ps⟩ w' bs) :
    False := by
  generalize hb : (⟨K, .refused v T, fs, ps⟩ : Branch mkeys [] () D.Ty) = b at moved
  cases moved <;> simp_all

/-! ## Stores only grow -/

/-- **Every move extends the store** of the moving alternative. -/
theorem move_store_extends {b : Branch mkeys [] () D.Ty} (moved : Move D Q supply w b w' bs) :
    ∀ b' ∈ bs, ∃ L, b'.store = b.store ++ L := by
  cases moved with
  | apply K t fs ps matched =>
      intro b' member
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp member)
      exact ⟨_, rfl⟩
  | query K sp p k fs ps h addressed =>
      intro b' member
      obtain ⟨r, -, rfl⟩ := Multiset.mem_map.mp member
      exact ⟨_, rfl⟩
  | choice K c d fs ps =>
      intro b' member
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at member
      rcases member with rfl | rfl <;> exact ⟨[], (List.append_nil _).symm⟩
  | fail => intro b' member; exact absurd member (Multiset.notMem_zero _)
  | ret | unmatched | run | letStart | checkStart | admitted | refused | delay | forcePending | forceDone
    | removeAbsent | add =>
      intro b' member
      rw [Multiset.mem_singleton] at member
      subst member
      exact ⟨[], (List.append_nil _).symm⟩
  | letBind | remove | new | memo =>
      intro b' member
      rw [Multiset.mem_singleton] at member
      subst member
      exact ⟨_, rfl⟩

/-! ## Frames below are kept -/

/-- **Moves keep the frames below**: an alternative whose frames end with `sfx`, and that is not
returning a value to `sfx`, makes only alternatives whose stores extend its store and whose frames
still end with `sfx`, or refuses. -/
theorem move_keeps_suffix {f : Focus mkeys [] () D.Ty} {sfx : List (Frame mkeys [] () D.Ty)}
    (notReturning : ∀ v, f = .value v → fs ≠ [])
    (moved : Move D Q supply w ⟨K, f, fs ++ sfx, ps⟩ w' bs) :
    ∀ b ∈ bs, (∃ L fs', b.store = K ++ L ∧ b.frames = fs' ++ sfx) ∨
      (∃ v T, b.focus = .refused v T ∧ b.frames = []) := by
  have stores := move_store_extends moved
  generalize hb : (⟨K, f, fs ++ sfx, ps⟩ : Branch mkeys [] () D.Ty) = b at moved stores
  cases moved with
  | apply K' t fs' ps' matched =>
      injection hb with hK hf hfs hps
      subst hK hfs
      intro b' member
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp member)
      exact .inl ⟨_, fs, rfl, rfl⟩
  | query K' sp p k fs' ps' h addressed =>
      injection hb with hK hf hfs hps
      subst hK hfs
      intro b' member
      obtain ⟨r, -, rfl⟩ := Multiset.mem_map.mp member
      exact .inl ⟨_, fs, rfl, rfl⟩
  | choice K' c d fs' ps' =>
      injection hb with hK hf hfs hps
      subst hK hfs
      intro b' member
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at member
      rcases member with rfl | rfl <;> exact .inl ⟨[], fs, (List.append_nil _).symm, rfl⟩
  | fail => intro b' member; exact absurd member (Multiset.notMem_zero _)
  | ret | unmatched | run | delay | forceDone | add | removeAbsent | remove | new =>
      injection hb with hK hf hfs hps
      subst hK hfs
      intro b' member
      rw [Multiset.mem_singleton] at member
      subst member
      obtain ⟨L, hL⟩ := stores _ (Multiset.mem_singleton_self _)
      exact .inl ⟨L, fs, hL, rfl⟩
  | letStart K' s p c k fs' ps' =>
      injection hb with hK hf hfs hps
      subst hK hfs
      intro b' member
      rw [Multiset.mem_singleton] at member
      subst member
      exact .inl ⟨[], .bindTo s p k :: fs, (List.append_nil _).symm, rfl⟩
  | checkStart K' T c fs' ps' =>
      injection hb with hK hf hfs hps
      subst hK hfs
      intro b' member
      rw [Multiset.mem_singleton] at member
      subst member
      exact .inl ⟨[], .checkAt T :: fs, (List.append_nil _).symm, rfl⟩
  | forcePending K' x cell c fs' before after bound =>
      injection hb with hK hf hfs hps
      subst hK hfs
      intro b' member
      rw [Multiset.mem_singleton] at member
      subst member
      exact .inl ⟨[], .memo cell :: fs, (List.append_nil _).symm, rfl⟩
  | letBind K' v s p k fs' ps' =>
      injection hb with hK hf hfs hps
      subst hK
      obtain ⟨top, rest, rfl⟩ := List.exists_cons_of_ne_nil (notReturning v hf)
      injection hfs with htop hrest
      intro b' member
      rw [Multiset.mem_singleton] at member
      subst member
      exact .inl ⟨_, rest, rfl, hrest.symm⟩
  | memo K' v x fs' ps' =>
      injection hb with hK hf hfs hps
      subst hK
      obtain ⟨top, rest, rfl⟩ := List.exists_cons_of_ne_nil (notReturning v hf)
      injection hfs with htop hrest
      intro b' member
      rw [Multiset.mem_singleton] at member
      subst member
      exact .inl ⟨_, rest, rfl, hrest.symm⟩
  | admitted K' v T fs' ps' all =>
      injection hb with hK hf hfs hps
      subst hK
      obtain ⟨top, rest, rfl⟩ := List.exists_cons_of_ne_nil (notReturning v hf)
      injection hfs with htop hrest
      intro b' member
      rw [Multiset.mem_singleton] at member
      subst member
      exact .inl ⟨[], rest, (List.append_nil _).symm, hrest.symm⟩
  | refused K' v T fs' ps' none =>
      intro b' member
      rw [Multiset.mem_singleton] at member
      subst member
      exact .inr ⟨v, T, rfl, rfl⟩

/-! ## A demand returns its name -/

/-- **The shapes of the alternatives of a demand** `(force x)`, for any program: still demanding,
running a pending computation entailed to be `x` above the frame that fills its cell, or returned with
a value entailed equal to `x`. -/
inductive DemandShape (x : MData) : Branch mkeys [] () D.Ty → Prop
  | dead {b : Branch mkeys [] () D.Ty} : ¬ Solvable b.store → DemandShape x b
  | refusedB {K : List (Constraint mkeys [] ())} {v : MData} {T : D.Ty}
      {ps : List (MData × Comp mkeys [] () D.Ty)} : DemandShape x ⟨K, .refused v T, [], ps⟩
  | demanding {K : List (Constraint mkeys [] ())} {ps : List (MData × Comp mkeys [] () D.Ty)} :
      DemandShape x ⟨K, .eval (.force x), [], ps⟩
  | running {e : MData} {K : List (Constraint mkeys [] ())} {f : Focus mkeys [] () D.Ty}
      {fs : List (Frame mkeys [] () D.Ty)} {ps : List (MData × Comp mkeys [] () D.Ty)} :
      EntailsEq K x e → DemandShape x ⟨K, f, fs ++ [.memo e], ps⟩
  | returned {K : List (Constraint mkeys [] ())} {u : MData} {ps : List (MData × Comp mkeys [] () D.Ty)} :
      EntailsEq K x u → DemandShape x ⟨K, .value u, [], ps⟩

theorem demandShape_move {x : MData} {b : Branch mkeys [] () D.Ty} (shape : DemandShape x b)
    (live : Solvable b.store) (moved : Move D Q supply w b w' bs) : ∀ b' ∈ bs, DemandShape x b' := by
  cases shape with
  | dead dead => exact absurd live dead
  | refusedB => exact (refused_inv moved).elim
  | demanding =>
      rcases force_inv moved with ⟨-, rfl⟩ | ⟨e, c, before, after, -, entailed, -, rfl⟩
      · intro b' member
        rw [Multiset.mem_singleton] at member
        subst member
        exact .returned (EntailsEq.refl _)
      · intro b' member
        rw [Multiset.mem_singleton] at member
        subst member
        exact .running (fs := []) entailed
  | @running e K f fs ps entailed =>
      by_cases boundary : ∃ v, f = .value v ∧ fs = []
      · obtain ⟨v, rfl, rfl⟩ := boundary
        generalize hb : (⟨K, .value v, [] ++ [.memo e], ps⟩ : Branch mkeys [] () D.Ty) = b at moved
        cases moved with
        | memo K' v' x' fs' ps' =>
            injection hb with hK hf hfs hps
            injection hf with hv
            injection hfs with hx hrest
            injection hx with hx
            subst hK hv hx hrest hps
            intro b' member
            rw [Multiset.mem_singleton] at member
            subst member
            exact .returned (EntailsEq.trans (EntailsEq.append entailed) (entails_last _ _))
        | _ => simp_all
      · have notReturning : ∀ v, f = .value v → fs ≠ [] := fun v hv hfs => boundary ⟨v, hv, hfs⟩
        intro b' member
        rcases move_keeps_suffix notReturning moved b' member with ⟨L, fs', store, frames⟩ | ⟨v, T, focus, frames⟩
        · obtain ⟨Kb, fb, frb, pb⟩ := b'
          simp only at store frames
          subst store frames
          exact .running (EntailsEq.append entailed)
        · obtain ⟨Kb, fb, frb, pb⟩ := b'
          simp only at focus frames
          subst focus frames
          exact .refusedB
  | returned _ => exact (finished_no_move moved).elim

/-- **A demand returns its name**: for any program, whatever pending computation it runs, every
finished live alternative of every run of `(force x)` returns a value its store entails equal to `x`.
So two demands of one name always agree. -/
theorem demand_returns_its_name {x : MData} {K : List (Constraint mkeys [] ())}
    {ps : List (MData × Comp mkeys [] () D.Ty)} {C : Config mkeys [] () D.Ty}
    (run : Runs D Q supply ⟨w, {⟨K, .eval (.force x), [], ps⟩}⟩ C) :
    ∀ b ∈ C.branches, Branch.Finished (D := D) b → Solvable b.store →
      ∃ u, b.focus = .value u ∧ EntailsEq b.store x u := by
  have shapes : ∀ b ∈ C.branches, DemandShape (D := D) x b := by
    induction run with
    | refl =>
        intro b member
        rw [Multiset.mem_singleton.mp member]
        exact .demanding
    | tail _ step ih =>
        cases step with
        | move w₀ w₁ b rest bs live moved =>
            intro b' member
            rcases Multiset.mem_add.mp member with h | h
            · exact demandShape_move (ih b (Multiset.mem_cons_self _ _)) live moved b' h
            · exact ih b' (Multiset.mem_cons_of_mem h)
  intro b member finished live
  obtain ⟨frames, t, focus⟩ := finished
  cases shapes b member with
  | dead dead => exact absurd live dead
  | returned entailed => exact ⟨_, rfl, entailed⟩
  | _ => simp_all

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.FrameLaws
