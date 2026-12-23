module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedIndependentPeak

/-!
# An infinite family of distinct automorphisms invisible on components

Taking connected components at the retry rule identifies all of
its expansions. The supported sets of entire proof histories retain
the difference after every common refinement. The compiled live
scripts retain it as well.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Independent

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)
open Online (Output RelationAt)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

namespace RetryTrial

open _root_.CategoryTheory
open Series
open Trials (h L)
open Derived.Growth (strict)

theorem keep (p : History L) : retryReader.view.carries p p := by
  obtain ⟨first,last,rs,old,new,each⟩ :=
    (fixed_iff (Action.identity L) p p).mpr (image_id p)
  change policy (Reader.permits (Menu.atIndex alternatives)) p p
  rw [offers]
  refine ⟨first,last,rs,old,new,?_⟩
  intro row here
  exact List.mem_cons.mpr (.inl (each row here).symm)

theorem persists (n : ℕ) (p : History L) : (atDepth retryReader n).carries p p := by
  induction n with
  | zero => rw [zero];exact image_id _
  | succ n ih =>
    rw [succ]
    exact ⟨p,ih,keep p⟩

theorem always : histories.Serial diagram :=
  fun {_ _} _ p => ⟨p,persists _ _⟩

/-- All expansions are connected to the original retry by actual
transitions of this presentation. -/
theorem components_unchanged (i n : ℕ) (original : History L) :
    histories.component diagram i '' (histories.direct (atDepth retryReader n) {original}) = {histories.component diagram i original} := by
  ext c
  constructor
  · rintro ⟨p,hit,rfl⟩
    have old := (histories.mem_direct_singleton ..).mp hit
    let u : i ⟶ i+n := homOfLE (Nat.le_add_right _ _)
    have move : (diagram.F.map u).carries original p := by
      change (atDepth retryReader (i+n-i)).carries _ _
      rw [Nat.add_sub_cancel_left]
      exact old
    exact (histories.component_step (X := diagram) u (x := p) (y := p) (persists _ _)).trans
      (histories.component_step (X := diagram) u (x := original) (y := p) move).symm
  · rintro h
    obtain rfl := Set.mem_singleton_iff.mp h
    exact ⟨_,⟨_,Set.mem_singleton _,persists _ _⟩,rfl⟩

theorem forgets (i n : ℕ) :
    histories.component diagram i '' replies n = {histories.component diagram i (h 0)} :=
  components_unchanged i n _

noncomputable section

def start := strict.pack diagram 0 {h 0}

theorem visible (n : ℕ) :
    strict.send (Series.shift retryReader n).hom start = strict.pack diagram 0 (replies n) :=
  strict.send_pack (at_forward retryReader 0 n) _

theorem injective : Function.Injective (Series.shift retryReader) := by
  intro i j eq
  have yes := congrArg (fun z : diagram.value ≅ diagram.value => strict.send z.hom start) eq
  exact separated 0 ((visible i).symm.trans (yes.trans (visible j)))

theorem no_absorption : ¬histories.Absorbs diagram := by
  intro all
  let u : (0 : ℕ) ⟶ 1 := homOfLE (by decide)
  have visible_step : histories.rel (diagram.F.map u) (h 0) (h 0) := persists _ _
  have stuck := (strict.chosen_iff (X := diagram) u visible_step).mpr (all u _ _ visible_step)
  have transition := strict.pack_step (X := diagram) u {h 0}
  have before : replies 0 = {h 0} := by
    rw [replies,zero,strict.direct_id]
  have same : strict.pack diagram 1 (replies 1) = strict.pack diagram 1 (replies 0) := by
    rw [before]
    exact transition.trans stuck
  have bad := separated 1 same
  contradiction

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface (Frames)
universe u

theorem live_distinct {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Frames Tm Hom) (a : Obj) (prior : G) :
    Function.Injective fun n => (Live.strict X a prior).send (Series.shift retryReader n).hom
      (Live.compile X a prior diagram start) := by
  intro i j same
  dsimp only at same
  erw [← Live.square,← Live.square] at same
  have eq := (Live.compile X a prior diagram).injective same
  exact separated 0 ((visible i).symm.trans (eq.trans (visible j)))

end

end RetryTrial

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Independent
