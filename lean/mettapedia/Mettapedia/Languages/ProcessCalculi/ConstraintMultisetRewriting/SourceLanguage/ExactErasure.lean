module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.CheckErasure

/-!
# Exact erasure when every check admits

`CheckErasure` shows that erasing checks never loses an answer. This module shows that when every
check a run reaches admits its value (`Certified`), erasing checks also adds none: the program and
the program without checks have the same outcomes (`outcomes_eraseChecks`).

* **Check debt.** An alternative about to start a check, or holding a value under a pending check
  frame, makes check moves before any other move (`debt`). Under certified checks it can always
  discharge them, and doing so does not change its erasure (`normalize`).
* **Reverse simulation.** An alternative with no check debt can make every move its erased twin
  makes, with the same world and erased results (`move_untwin`). So every run of the program without
  checks is the erasure of a run of the program (`runs_untwin`).
* **Quiescence and answers.** Certified checks never refuse, so erasure keeps exactly the
  alternatives (`runs_erase`). A quiescent configuration has a quiescent erasure with the same
  answers, and a configuration with no check debt is quiescent when its erasure is.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.CheckErasure

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily

variable {S : Signature} {κ : Keys S} {Γ : Ctx S} {star : S.Srt} {Ty : Type}

theorem eraseChecks_of_leadingChecks_zero {c : Comp κ Γ star Ty} (free : leadingChecks c = 0) :
    ∀ T c', c ≠ .check T c' := by
  rintro T c' rfl
  simp [leadingChecks] at free

variable {D : Discipline S Γ star}

/-- **Certified checks**: in every configuration reachable from `C₀`, every live alternative about
to pass a check has a reading, and all its readings are admitted. -/
def Certified (P : Program κ Γ star D.Ty) (supply : ℕ → Term S Γ star) (C₀ : Config κ Γ star D.Ty) :
    Prop :=
  ∀ C, Runs D P supply C₀ C → ∀ b ∈ C.branches, Solvable b.store →
    ∀ v T fs, b.focus = .value v → b.frames = .checkAt T :: fs →
      (∀ g, Reads b.store v g → D.admits T g) ∧ ∃ g, Reads b.store v g

variable {P : Program κ Γ star D.Ty} {supply : ℕ → Term S Γ star}

/-- **Discharging check debt.** A live alternative of a reachable configuration reaches, by check
moves alone, an alternative with no debt, the same store and the same erasure. -/
theorem normalize {C₀ : Config κ Γ star D.Ty} (certified : Certified P supply C₀) :
    ∀ (k : ℕ) {w : World κ Γ star} {b : Branch κ Γ star D.Ty} {rest : Multiset (Branch κ Γ star D.Ty)},
      debt b = k → Runs D P supply C₀ ⟨w, b ::ₘ rest⟩ → Solvable b.store →
      ∃ b₀, Runs D P supply ⟨w, b ::ₘ rest⟩ ⟨w, b₀ ::ₘ rest⟩ ∧ b₀.eraseChecks? = b.eraseChecks? ∧
        debt b₀ = 0 ∧ b₀.store = b.store := by
  intro k
  induction k with
  | zero => exact fun {_ b _} zero _ _ => ⟨b, .refl, rfl, zero, rfl⟩
  | succ k ih =>
      intro w b rest owed reach live
      rcases b with ⟨K, f, fs, ps⟩
      cases f with
      | eval c =>
          cases c with
          | check T c =>
              have step : Step D P supply ⟨w, ⟨K, .eval (.check T c), fs, ps⟩ ::ₘ rest⟩
                  ⟨w, ⟨K, .eval c, .checkAt T :: fs, ps⟩ ::ₘ rest⟩ :=
                Step.of_eq rfl (Multiset.singleton_add _ _).symm live (.checkStart w K T c fs ps)
              obtain ⟨b₀, runs, same, zero, store⟩ := ih (by simpa [debt, leadingChecks] using owed)
                (reach.tail step) live
              exact ⟨b₀, (Relation.ReflTransGen.single step).trans runs, same, zero, store⟩
          | _ => simp [debt, leadingChecks] at owed
      | value v =>
          cases fs with
          | nil => simp [debt, leadingCheckFrames] at owed
          | cons frame fs =>
              cases frame with
              | checkAt T =>
                  have admits := (certified _ reach _ (Multiset.mem_cons_self _ _) live v T fs rfl rfl).1
                  have step : Step D P supply ⟨w, ⟨K, .value v, .checkAt T :: fs, ps⟩ ::ₘ rest⟩
                      ⟨w, ⟨K, .value v, fs, ps⟩ ::ₘ rest⟩ :=
                    Step.of_eq rfl (Multiset.singleton_add _ _).symm live (.admitted w K v T fs ps admits)
                  obtain ⟨b₀, runs, same, zero, store⟩ := ih (by simpa [debt, leadingCheckFrames] using owed)
                    (reach.tail step) live
                  exact ⟨b₀, (Relation.ReflTransGen.single step).trans runs, same, zero, store⟩
              | _ => simp [debt, leadingCheckFrames] at owed
      | refused v T => simp [debt] at owed

/-! ## Reverse simulation -/

theorem filterMap_callBranches (n : ℕ) (K : List (Constraint κ Γ star)) (t : Data κ Γ star)
    (fs : List (Frame κ Γ star D.Ty)) (ps : List (Data κ Γ star × Comp κ Γ star D.Ty)) :
    (((P.equations.map (callBranch D n K t fs ps) : List (Branch κ Γ star D.Ty)) :
        Multiset (Branch κ Γ star D.Ty)).filterMap Branch.eraseChecks?) =
      ((P.eraseChecks.equations.map (callBranch D n K t (eraseFrames fs) (erasePending ps)) :
        List (Branch κ Γ star D.Ty)) : Multiset (Branch κ Γ star D.Ty)) := by
  rw [Multiset.filterMap_coe]
  congr 1
  simp only [Program.eraseChecks, List.map_map, List.filterMap_map]
  rw [← List.filterMap_eq_map]
  congr 1
  funext e
  simp [callBranch_eraseChecks]

/-- Erasure never leaves a check frame on top. -/
theorem eraseFrames_ne_checkAt (fs : List (Frame κ Γ star Ty)) (T : Ty) (rest : List (Frame κ Γ star Ty)) :
    eraseFrames fs ≠ .checkAt T :: rest := by
  induction fs with
  | nil => simp [eraseFrames]
  | cons f fs ih =>
      cases f with
      | bindTo => simp [eraseFrames]
      | checkAt => simpa [eraseFrames] using ih
      | memo => simp [eraseFrames]

/-- **A debt-free alternative makes every move of its erased twin**, over the same world and with
erased results. -/
theorem move_untwin {w w' : World κ Γ star} {b b' : Branch κ Γ star D.Ty}
    {bs' : Multiset (Branch κ Γ star D.Ty)} (free : debt b = 0) (twin : b.eraseChecks? = some b')
    (moved : Move D P.eraseChecks supply w b' w' bs') :
    ∃ bs, Move D P supply w b w' bs ∧ bs.filterMap Branch.eraseChecks? = bs' := by
  rcases b with ⟨K, f, fs, ps⟩
  cases f with
  | refused v T => simp [Branch.eraseChecks?] at twin
  | eval c =>
      simp only [Branch.eraseChecks?, Option.some.injEq] at twin
      subst twin
      generalize hfs : eraseFrames fs = fs' at moved
      generalize hps : erasePending ps = ps' at moved
      cases c with
      | ret t =>
          simp only [Comp.eraseChecks] at moved
          cases moved
          exact ⟨_, .ret w K t fs ps, by rw [filterMap_singleton]; simp [Branch.eraseChecks?, hfs, hps]⟩
      | apply t =>
          simp only [Comp.eraseChecks] at moved
          cases moved with
          | apply _ _ _ _ matched =>
              obtain ⟨e', member, live⟩ := matched
              obtain ⟨e, memberP, rfl⟩ := List.mem_map.mp member
              refine ⟨_, .apply w K t fs ps ⟨e, memberP, live⟩, ?_⟩
              rw [filterMap_callBranches, hfs, hps]
          | unmatched _ _ _ _ none =>
              refine ⟨_, .unmatched w K t fs ps fun e member => none e.eraseChecks
                (List.mem_map_of_mem member), ?_⟩
              rw [filterMap_singleton]
              simp [Branch.eraseChecks?, hfs, hps]
      | run t =>
          simp only [Comp.eraseChecks] at moved
          cases moved with
          | run _ _ _ _ θ principal =>
              refine ⟨_, .run w K t fs ps θ principal, ?_⟩
              rw [filterMap_singleton]
              simp [Branch.eraseChecks?, Program.eraseChecks, hfs, hps]
      | let_ s p c k =>
          simp only [Comp.eraseChecks] at moved
          cases moved
          refine ⟨_, .letStart w K s p c k fs ps, ?_⟩
          rw [filterMap_singleton]
          simp [Branch.eraseChecks?, eraseFrames, hfs, hps]
      | choice c d =>
          simp only [Comp.eraseChecks] at moved
          cases moved
          refine ⟨_, .choice w K c d fs ps, ?_⟩
          rw [Multiset.insert_eq_cons, Multiset.filterMap_cons_some Branch.eraseChecks? _ _ rfl,
            filterMap_singleton]
          simp [Branch.eraseChecks?, hfs, hps]
      | fail =>
          simp only [Comp.eraseChecks] at moved
          cases moved
          exact ⟨0, .fail w K fs ps, Multiset.filterMap_zero _⟩
      | query sp q k =>
          simp only [Comp.eraseChecks] at moved
          cases moved with
          | query _ _ _ _ _ _ h addressed =>
              refine ⟨_, .query w K sp q k fs ps h addressed, ?_⟩
              rw [Multiset.filterMap_map]
              have same : (Branch.eraseChecks? ∘ fun r : Row κ Γ star =>
                  (⟨K ++ rowUse w.scope r q, .eval k, fs, ps⟩ : Branch κ Γ star D.Ty)) =
                  some ∘ fun r => ⟨K ++ rowUse w.scope r q, .eval k.eraseChecks, fs', ps'⟩ := by
                funext r
                simp [Branch.eraseChecks?, hfs, hps]
              rw [same, Multiset.filterMap_eq_map]
      | add sp t k =>
          simp only [Comp.eraseChecks] at moved
          cases moved with
          | add _ _ _ _ _ _ h addressed =>
              refine ⟨_, .add w K sp t k fs ps h addressed, ?_⟩
              rw [filterMap_singleton]
              simp [Branch.eraseChecks?, hfs, hps]
      | remove sp t k =>
          simp only [Comp.eraseChecks] at moved
          cases moved with
          | remove _ _ _ _ _ _ h addressed r rest split fits =>
              refine ⟨_, .remove w K sp t k fs ps h addressed r rest split fits, ?_⟩
              rw [filterMap_singleton]
              simp [Branch.eraseChecks?, hfs, hps]
          | removeAbsent _ _ _ _ _ _ h addressed none =>
              refine ⟨_, .removeAbsent w K sp t k fs ps h addressed none, ?_⟩
              rw [filterMap_singleton]
              simp [Branch.eraseChecks?, hfs, hps]
      | new s x k =>
          simp only [Comp.eraseChecks] at moved
          cases moved
          refine ⟨_, .new w K s x k fs ps, ?_⟩
          rw [filterMap_singleton]
          simp [Branch.eraseChecks?, Comp.eraseChecks_inst, hfs, hps]
      | check T c => simp [debt, leadingChecks] at free
      | delay s x c k =>
          simp only [Comp.eraseChecks] at moved
          cases moved
          refine ⟨_, .delay w K s x c k fs ps, ?_⟩
          rw [filterMap_singleton]
          simp [Branch.eraseChecks?, Comp.eraseChecks_inst, erasePending, hfs, ← hps]
      | force x =>
          simp only [Comp.eraseChecks] at moved
          cases moved with
          | forcePending _ _ cell c' _ before' after' bound =>
              obtain ⟨before, rest, rfl, hbefore, hrest⟩ := List.map_eq_append_iff.mp hps
              obtain ⟨⟨cell₀, c⟩, after, rfl, hhead, hafter⟩ := List.map_eq_cons_iff.mp hrest
              simp only [Prod.mk.injEq] at hhead
              obtain ⟨rfl, rfl⟩ := hhead
              refine ⟨_, .forcePending w K x cell₀ c fs before after bound, ?_⟩
              rw [filterMap_singleton]
              simp [Branch.eraseChecks?, eraseFrames, erasePending, hfs, ← hbefore, ← hafter]
          | forceDone _ _ _ _ none =>
              refine ⟨_, .forceDone w K x fs ps fun e member => none (e.1, e.2.eraseChecks)
                (hps ▸ List.mem_map_of_mem member), ?_⟩
              rw [filterMap_singleton]
              simp [Branch.eraseChecks?, hfs, hps]
  | value v =>
      simp only [Branch.eraseChecks?, Option.some.injEq] at twin
      subst twin
      generalize hfs : eraseFrames fs = fs' at moved
      generalize hps : erasePending ps = ps' at moved
      cases moved with
      | letBind _ _ s q k fs'' _ =>
          cases fs with
          | nil => simp [eraseFrames] at hfs
          | cons frame fs =>
              cases frame with
              | bindTo s₀ q₀ k₀ =>
                  simp only [eraseFrames, List.cons.injEq, Frame.bindTo.injEq] at hfs
                  obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := hfs
                  refine ⟨_, .letBind w K v s₀ q₀ k₀ fs ps, ?_⟩
                  rw [filterMap_singleton]
                  simp [Branch.eraseChecks?, Comp.eraseChecks_inst, hps]
              | checkAt T => simp [debt, leadingCheckFrames] at free
              | memo x => simp [eraseFrames] at hfs
      | admitted _ _ T fs'' _ all => exact absurd hfs (eraseFrames_ne_checkAt _ _ _)
      | refused _ _ T fs'' _ none => exact absurd hfs (eraseFrames_ne_checkAt _ _ _)
      | memo _ _ x fs'' _ =>
          cases fs with
          | nil => simp [eraseFrames] at hfs
          | cons frame fs =>
              cases frame with
              | memo x₀ =>
                  simp only [eraseFrames, List.cons.injEq, Frame.memo.injEq] at hfs
                  obtain ⟨rfl, rfl⟩ := hfs
                  refine ⟨_, .memo w K v x₀ fs ps, ?_⟩
                  rw [filterMap_singleton]
                  simp [Branch.eraseChecks?, hps]
              | checkAt T => simp [debt, leadingCheckFrames] at free
              | bindTo => simp [eraseFrames] at hfs

/-! ## Configurations -/

/-- **The erasure of a configuration**: the twins of its alternatives that are not refused. -/
def _root_.Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.Config.eraseChecks
    (C : Config κ Γ star Ty) : Config κ Γ star Ty :=
  ⟨C.world, C.branches.filterMap Branch.eraseChecks?⟩

theorem initial_eraseChecks (spaces : Term S Γ star → Multiset (Row κ Γ star)) (query : Comp κ Γ star Ty) :
    (Config.initial spaces query).eraseChecks = Config.initial spaces query.eraseChecks := by
  simp only [Config.eraseChecks, Config.initial]
  rw [filterMap_singleton]
  rfl

theorem eraseChecks_cons {w : World κ Γ star} {b b' : Branch κ Γ star Ty} {rest : Multiset (Branch κ Γ star Ty)}
    (twin : b.eraseChecks? = some b') :
    (⟨w, b ::ₘ rest⟩ : Config κ Γ star Ty).eraseChecks = ⟨w, b' ::ₘ rest.filterMap Branch.eraseChecks?⟩ := by
  simp [Config.eraseChecks, Multiset.filterMap_cons_some _ _ _ twin]

/-- Certified checks never refuse. -/
theorem not_refused {C₀ : Config κ Γ star D.Ty} (certified : Certified P supply C₀) {C : Config κ Γ star D.Ty}
    (reach : Runs D P supply C₀ C) {K : List (Constraint κ Γ star)} {v : Data κ Γ star} {T : D.Ty}
    {fs : List (Frame κ Γ star D.Ty)} {ps : List (Data κ Γ star × Comp κ Γ star D.Ty)}
    (member : (⟨K, .value v, .checkAt T :: fs, ps⟩ : Branch κ Γ star D.Ty) ∈ C.branches) (live : Solvable K)
    (none : ∀ g, Reads K v g → ¬ D.admits T g) : False := by
  obtain ⟨all, g, reads⟩ := certified C reach _ member live v T fs rfl rfl
  exact none g reads (all g reads)

/-- **Under certified checks erasure is exact along runs**: the erasure of every reachable
configuration is reachable without checks. -/
theorem runs_erase {C₀ : Config κ Γ star D.Ty} (certified : Certified P supply C₀) {C : Config κ Γ star D.Ty}
    (runs : Runs D P supply C₀ C) : Runs D P.eraseChecks supply C₀.eraseChecks C.eraseChecks := by
  induction runs with
  | refl => exact .refl
  | tail reach step ih =>
      refine ih.trans ?_
      obtain ⟨w, w', b, rest, bs, live, moved⟩ := step
      obtain ⟨b', twin, cases⟩ := move_twin moved
      rw [eraseChecks_cons twin]
      rcases cases with ⟨_, rfl, stays⟩ | ⟨⟨K, v, T, fs, ps, rfl, none⟩, _, _⟩ | step'
      · simp only [Config.eraseChecks, Multiset.filterMap_add, stays, Multiset.singleton_add]
        exact .refl
      · exact (not_refused certified reach (Multiset.mem_cons_self _ _) live none).elim
      · simp only [Config.eraseChecks, Multiset.filterMap_add]
        exact .single (.move w w' b' _ _ (by rw [eraseChecks?_store twin]; exact live) step')

/-- **One step without checks is the erasure of a finite run**: the moving alternative first
discharges its check debt, then makes the same move. -/
theorem step_untwin {C₀ : Config κ Γ star D.Ty} (certified : Certified P supply C₀)
    {C C₁' : Config κ Γ star D.Ty} (reach : Runs D P supply C₀ C)
    (step : Step D P.eraseChecks supply C.eraseChecks C₁') :
    ∃ C₁, Runs D P supply C C₁ ∧ C₁.eraseChecks = C₁' := by
  rcases C with ⟨w, B⟩
  generalize hE : (⟨w, B⟩ : Config κ Γ star D.Ty).eraseChecks = E at step
  obtain ⟨w₁, w', b', rest', bs', live', moved'⟩ := step
  simp only [Config.eraseChecks, Config.mk.injEq] at hE
  obtain ⟨rfl, hB⟩ := hE
  have mem' : b' ∈ B.filterMap Branch.eraseChecks? := by rw [hB]; exact Multiset.mem_cons_self _ _
  obtain ⟨b, mem, twin⟩ := (Multiset.mem_filterMap _ _).mp mem'
  obtain ⟨rest, rfl⟩ := Multiset.exists_cons_of_mem mem
  rw [Multiset.filterMap_cons_some _ _ _ twin] at hB
  have hrest := (Multiset.cons_inj_right b').mp hB
  have live : Solvable b.store := by rw [← eraseChecks?_store twin]; exact live'
  obtain ⟨b₀, runs₀, same, free, store⟩ := normalize certified (debt b) rfl reach live
  rw [← same] at twin
  obtain ⟨bs, moved, hbs⟩ := move_untwin free twin moved'
  refine ⟨⟨w', bs + rest⟩, runs₀.tail (.move w w' b₀ rest bs (by rw [store]; exact live) moved), ?_⟩
  simp only [Config.eraseChecks, Multiset.filterMap_add, hbs, hrest]

/-- **Every run without checks is the erasure of a run.** -/
theorem runs_untwin {C₀ : Config κ Γ star D.Ty} (certified : Certified P supply C₀) {C C' : Config κ Γ star D.Ty}
    (reach : Runs D P supply C₀ C) (runs : Runs D P.eraseChecks supply C.eraseChecks C') :
    ∃ C₁, Runs D P supply C C₁ ∧ C₁.eraseChecks = C' := by
  induction runs with
  | refl => exact ⟨C, .refl, rfl⟩
  | tail _ step ih =>
      obtain ⟨C₁, runs₁, rfl⟩ := ih
      obtain ⟨C₂, runs₂, same⟩ := step_untwin certified (reach.trans runs₁) step
      exact ⟨C₂, runs₁.trans runs₂, same⟩

/-! ## Quiescence and answers -/

/-- A live alternative with check debt can make a check move. -/
theorem debt_moves {C₀ : Config κ Γ star D.Ty} (certified : Certified P supply C₀) {w : World κ Γ star}
    {b : Branch κ Γ star D.Ty} {rest : Multiset (Branch κ Γ star D.Ty)}
    (reach : Runs D P supply C₀ ⟨w, b ::ₘ rest⟩) (live : Solvable b.store) (owed : debt b ≠ 0) :
    ∃ b₁, Move D P supply w b w {b₁} ∧ b₁.eraseChecks? = b.eraseChecks? ∧
      debt b₁ < debt b ∧ b₁.store = b.store := by
  rcases b with ⟨K, f, fs, ps⟩
  cases f with
  | eval c =>
      cases c with
      | check T c =>
          exact ⟨⟨K, .eval c, .checkAt T :: fs, ps⟩, .checkStart w K T c fs ps, rfl,
            by simp [debt, leadingChecks], rfl⟩
      | _ => simp [debt, leadingChecks] at owed
  | value v =>
      cases fs with
      | nil => simp [debt, leadingCheckFrames] at owed
      | cons frame fs =>
          cases frame with
          | checkAt T =>
              have admits := (certified _ reach _ (Multiset.mem_cons_self _ _) live v T fs rfl rfl).1
              exact ⟨⟨K, .value v, fs, ps⟩, .admitted w K v T fs ps admits, rfl,
                by simp [debt, leadingCheckFrames], rfl⟩
          | _ => simp [debt, leadingCheckFrames] at owed
  | refused v T => simp [debt] at owed

/-- **A quiescent configuration has a quiescent erasure.** -/
theorem quiescent_erase {C₀ : Config κ Γ star D.Ty} (certified : Certified P supply C₀) {C : Config κ Γ star D.Ty}
    (reach : Runs D P supply C₀ C) (quiescent : C.Quiescent P supply) :
    C.eraseChecks.Quiescent P.eraseChecks supply := by
  rcases C with ⟨w, B⟩
  intro b' mem' live' w' bs' moved'
  obtain ⟨b, mem, twin⟩ := (Multiset.mem_filterMap _ _).mp mem'
  have live : Solvable b.store := by rw [← eraseChecks?_store twin]; exact live'
  by_cases owed : debt b = 0
  · obtain ⟨bs, moved, _⟩ := move_untwin owed twin moved'
    exact quiescent b mem live w' bs moved
  · obtain ⟨rest, rfl⟩ := Multiset.exists_cons_of_mem mem
    obtain ⟨b₁, moved, _⟩ := debt_moves certified reach live owed
    exact quiescent b mem live w {b₁} moved

/-- **A configuration with no live check debt is quiescent when its erasure is.** -/
theorem quiescent_of_erase {C : Config κ Γ star D.Ty} (free : ∀ b ∈ C.branches, Solvable b.store → debt b = 0)
    (quiescent' : C.eraseChecks.Quiescent P.eraseChecks supply) : C.Quiescent P supply := by
  intro b mem live w' bs moved
  obtain ⟨b', twin, cases⟩ := move_twin moved
  rcases cases with ⟨owed, _, _⟩ | ⟨⟨K, v, T, fs, ps, rfl, _⟩, _, _⟩ | step'
  · exact absurd (free b mem live) (Nat.pos_iff_ne_zero.mp owed)
  · exact absurd (free _ mem live) (by simp [debt, leadingCheckFrames])
  · exact quiescent' b' ((Multiset.mem_filterMap _ _).mpr ⟨b, mem, twin⟩)
      (by rw [eraseChecks?_store twin]; exact live) w' _ step'

open Classical in
/-- The check debt of the live alternatives. -/
noncomputable def liveDebt (C : Config κ Γ star D.Ty) : ℕ :=
  (C.branches.map fun b => if Solvable b.store then debt b else 0).sum

/-- **Discharging all live check debt**, without changing the erasure. -/
theorem normalize_all {C₀ : Config κ Γ star D.Ty} (certified : Certified P supply C₀) :
    ∀ (k : ℕ) {C : Config κ Γ star D.Ty}, liveDebt C = k → Runs D P supply C₀ C →
      ∃ Cs, Runs D P supply C Cs ∧ Cs.eraseChecks = C.eraseChecks ∧
        ∀ b ∈ Cs.branches, Solvable b.store → debt b = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
      intro C owed reach
      by_cases done : ∀ b ∈ C.branches, Solvable b.store → debt b = 0
      · exact ⟨C, .refl, rfl, done⟩
      · push Not at done
        obtain ⟨b, mem, live, positive⟩ := done
        rcases C with ⟨w, B⟩
        obtain ⟨rest, rfl⟩ := Multiset.exists_cons_of_mem mem
        obtain ⟨b₁, moved, same, less, store⟩ := debt_moves certified reach live positive
        have step : Step D P supply ⟨w, b ::ₘ rest⟩ ⟨w, b₁ ::ₘ rest⟩ :=
          Step.of_eq rfl (Multiset.singleton_add _ _).symm live moved
        have live₁ : Solvable b₁.store := by rw [store]; exact live
        have smaller : liveDebt (⟨w, b₁ ::ₘ rest⟩ : Config κ Γ star D.Ty) < k := by
          rw [← owed]
          simp only [liveDebt, Multiset.map_cons, Multiset.sum_cons, live, live₁, ↓reduceIte]
          omega
        obtain ⟨Cs, runs, erased, free⟩ := ih _ smaller rfl (reach.tail step)
        refine ⟨Cs, (Relation.ReflTransGen.single step).trans runs, ?_, free⟩
        rw [erased]
        simp only [Config.eraseChecks, Multiset.filterMap_cons, same]

/-- Filtering after a partial map agrees with filtering before it, when the map keeps the selected
elements with their images and reflects selection. -/
theorem map_filter_filterMap {α γ : Type*} (f : α → Option α) (p : α → Prop) [DecidablePred p] (g : α → γ)
    (B : Multiset α)
    (keep : ∀ a ∈ B, p a → ∃ a', f a = some a' ∧ p a' ∧ g a' = g a)
    (reflect : ∀ a ∈ B, ∀ a', f a = some a' → p a' → p a) :
    ((B.filterMap f).filter p).map g = (B.filter p).map g := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons a B ih =>
      have ih' := ih (fun x hx => keep x (Multiset.mem_cons_of_mem hx))
        (fun x hx => reflect x (Multiset.mem_cons_of_mem hx))
      cases h : f a with
      | none =>
          rw [Multiset.filterMap_cons_none _ _ h]
          by_cases pa : p a
          · obtain ⟨_, some, _⟩ := keep a (Multiset.mem_cons_self _ _) pa
            rw [h] at some
            cases some
          · rw [Multiset.filter_cons_of_neg _ pa]
            exact ih'
      | some a' =>
          rw [Multiset.filterMap_cons_some _ _ _ h]
          by_cases pa : p a
          · obtain ⟨a'', image, pa'', ga⟩ := keep a (Multiset.mem_cons_self _ _) pa
            rw [h] at image
            cases image
            rw [Multiset.filter_cons_of_pos _ pa'', Multiset.filter_cons_of_pos _ pa, Multiset.map_cons,
              Multiset.map_cons, ga, ih']
          · have pa' : ¬ p a' := fun pa' => pa (reflect a (Multiset.mem_cons_self _ _) a' h pa')
            rw [Multiset.filter_cons_of_neg _ pa', Multiset.filter_cons_of_neg _ pa]
            exact ih'

open Classical in
/-- **At a quiescent configuration erasure keeps the answers.** A finished live twin comes from a
finished alternative: a pending check frame would let the alternative move. -/
theorem answers_erase {C₀ : Config κ Γ star D.Ty} (certified : Certified P supply C₀) {C : Config κ Γ star D.Ty}
    (reach : Runs D P supply C₀ C) (quiescent : C.Quiescent P supply) : C.eraseChecks.answers = C.answers := by
  rcases C with ⟨w, B⟩
  unfold Config.answers Config.eraseChecks
  apply map_filter_filterMap
  · intro b _ ⟨finished, live⟩
    rcases b with ⟨K, f, fs, ps⟩
    obtain ⟨frames, t, focus⟩ := finished
    simp only at frames focus
    subst frames focus
    exact ⟨_, rfl, ⟨⟨rfl, t, rfl⟩, live⟩, rfl⟩
  · intro b mem b' twin ⟨finished', live'⟩
    have live : Solvable b.store := by rw [← eraseChecks?_store twin]; exact live'
    refine ⟨?_, live⟩
    rcases b with ⟨K, f, fs, ps⟩
    obtain ⟨frames', t, focus'⟩ := finished'
    cases f with
    | refused => simp [Branch.eraseChecks?] at twin
    | eval c =>
        simp only [Branch.eraseChecks?, Option.some.injEq] at twin
        subst twin
        cases focus'
    | value v =>
        simp only [Branch.eraseChecks?, Option.some.injEq] at twin
        subst twin
        simp only at frames'
        cases fs with
        | nil => exact ⟨rfl, v, rfl⟩
        | cons frame fs =>
            cases frame with
            | checkAt T =>
                obtain ⟨rest, rfl⟩ := Multiset.exists_cons_of_mem mem
                obtain ⟨b₁, moved, _⟩ := debt_moves certified reach live (by simp [debt, leadingCheckFrames])
                exact (quiescent _ mem live w {b₁} moved).elim
            | bindTo => simp [eraseFrames] at frames'
            | memo => simp [eraseFrames] at frames'

/-- **Exact erasure.** When every check reached from `C₀` admits, the program and the program
without checks have the same outcomes: the same bags of answers of quiescent runs. -/
theorem outcomes_eraseChecks {C₀ : Config κ Γ star D.Ty} (certified : Certified P supply C₀) :
    SharedWorld.Outcomes D P.eraseChecks supply C₀.eraseChecks = SharedWorld.Outcomes D P supply C₀ := by
  ext A
  constructor
  · rintro ⟨C', runs', quiescent', rfl⟩
    obtain ⟨C, runs, rfl⟩ := runs_untwin certified .refl runs'
    obtain ⟨Cs, more, erased, free⟩ := normalize_all certified _ rfl runs
    have quiescent : Cs.Quiescent P supply := quiescent_of_erase free (by rw [erased]; exact quiescent')
    refine ⟨Cs, runs.trans more, quiescent, ?_⟩
    rw [← answers_erase certified (runs.trans more) quiescent, erased]
  · rintro ⟨C, runs, quiescent, rfl⟩
    exact ⟨C.eraseChecks, runs_erase certified runs, quiescent_erase certified runs quiescent,
      answers_erase certified runs quiescent⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.CheckErasure

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.Elaboration

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open CheckErasure

variable {π : Params}

/-- **Exact gradual erasure on the surface.** On the fragment where every position a declaration
gives a value type is passed by value, and when every check reached by the declared program admits,
making the declared value types unknown leaves the outcomes unchanged: the same bags of answers of
quiescent runs. -/
theorem exact_erasure (τ : Typing) (P : SProgram) (fragment : ValueTypesByValue π P.decls)
    (supply : ℕ → MClosed) (spaces : MClosed → Multiset (Row mkeys [] ())) (q : SComp)
    (certified : Certified (D := τ.discipline) (elaborate π P) supply
      (Config.initial spaces (elabQuery π P q))) :
    SharedWorld.Outcomes τ.discipline (elaborate π P.imprecise) supply
        (Config.initial spaces (elabQuery π P.imprecise q)) =
      SharedWorld.Outcomes τ.discipline (elaborate π P) supply (Config.initial spaces (elabQuery π P q)) := by
  rw [elaborate_imprecise P fragment, elabQuery_imprecise P fragment q]
  exact outcomes_eraseChecks certified

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.Elaboration
