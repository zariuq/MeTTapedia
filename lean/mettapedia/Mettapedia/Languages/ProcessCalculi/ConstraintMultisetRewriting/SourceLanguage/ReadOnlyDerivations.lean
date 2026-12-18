module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.PositionSystems

/-!
# Backward derivations for read-only alternatives

The rank counts moves on one path, not the size of the whole search.
Each premise anticipates all later allocations of scopes by other
alternatives. A read may split into any finite number of occurrences,
including none. Dead alternatives require proofs of inconsistency.

A derivation compiles to a world-indexed prediction system, so its
answer assertion is for every interleaving, not a chosen scheduler.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.ReadOnlyDerivations

open Elaboration Toolkit FrameLaws PositionSystems

abbrev W := World mkeys [] ()
abbrev Bag := Multiset (Set MClosed)

def Later (w v : W) := w.scope ≤ v.scope ∧ v.spaces = w.spaces

theorem Later.refl (w : W) : Later w w := ⟨le_rfl,rfl⟩
theorem Later.fresh (w : W) : Later w w.fresh := ⟨Nat.le_succ _,rfl⟩
theorem Later.trans {u v w : W} (a : Later u v) (b : Later v w) : Later u w :=
  ⟨a.1.trans b.1,b.2.trans a.2⟩

variable (D : Discipline MSig [] ()) (Q : Program mkeys [] () D.Ty) (supply : ℕ → MClosed)

abbrev B := Branch mkeys [] () D.Ty

def Exact (w : W) (b : B D) (v : W) (bs : Multiset (B D)) :=
  Move D Q supply w b v bs ∧
  ∀ ⦃v' cs⦄, Move D Q supply w b v' cs → v' = v ∧ cs = bs

def Derives : ℕ → W → B D → Bag → Prop
  | 0, _, b, p => Solvable b.store ∧ Branch.Finished (D := D) b ∧
      p = {Branch.answer (D := D) b}
  | r+1, w, b, p => Solvable b.store ∧ ∀ u, Later w u →
      ∃ v L dead R, Exact D Q supply u b v (L + dead) ∧ Later u v ∧
        Futures (D := D) (fun c q s => s = r ∧ Derives r v c q) L p R ∧
        ∀ d ∈ dead, ¬ Solvable d.store

variable {D Q supply} {r : ℕ} {w v : W} {b : B D} {p : Bag}

theorem Derives.live (d : Derives D Q supply r w b p) : Solvable b.store := by
  cases r <;> rw [Derives] at d <;> exact d.1

theorem Derives.stable (d : Derives D Q supply r w b p) (h : Later w v) :
    Derives D Q supply r v b p := by
  cases r with
  | zero => rw [Derives] at d ⊢; exact d
  | succ r =>
    rw [Derives] at d ⊢
    exact ⟨d.1,fun u later => d.2 u (h.trans later)⟩

private theorem terminal {bs : Multiset (B D)} (f : Branch.Finished (D := D) b)
    (move : Move D Q supply w b v bs) : False := by
  rcases b with ⟨K,t,fs,ps⟩
  obtain ⟨rfl,u,rfl⟩ := f
  exact finished_no_move move

private theorem decrease {L : Multiset (B D)} {R : Multiset ℕ}
    (steps : Futures (D := D) (fun c q s => s = r ∧ Derives D Q supply r v c q) L p R) :
    ∀ j ∈ R, j < r + 1 := by
  induction steps with
  | zero => simp
  | cons pos _ ih =>
    intro j mem
    rcases Multiset.mem_cons.mp mem with e|tail
    · exact Nat.lt_succ_iff.mpr (e.trans pos.1).le
    exact ih _ tail

noncomputable def system (D : Discipline MSig [] ()) (Q : Program mkeys [] () D.Ty)
    (supply : ℕ → MClosed) : RelySystem D Q supply (answers (D := D)) Later where
  Pos w b p r := Derives D Q supply r w b p
  live d := d.live
  stable h d := d.stable h
  move := by
    intro w b p r v bs d moved
    cases r with
    | zero =>
      rw [Derives] at d
      exact (terminal d.2.1 moved).elim
    | succ r =>
      rw [Derives] at d
      obtain ⟨u,L,dead,R,step,advance,next,bad⟩ := d.2 w (.refl w)
      obtain ⟨rfl,rfl⟩ := step.2 moved
      refine ⟨advance,L,dead,p,R,rfl,next.mono ?_,rfl,decrease next,bad⟩
      rintro x q s ⟨rfl,proof⟩
      exact proof
  progress := by
    intro w b p r d unfinished
    cases r with
    | zero => rw [Derives] at d; exact (unfinished d.2.1).elim
    | succ r =>
      rw [Derives] at d
      obtain ⟨_,_,_,_,step,_⟩ := d.2 w (.refl w)
      exact ⟨_,_,step.1⟩
  answer := by
    intro w b p r d done
    cases r with
    | zero => rw [Derives] at d; exact d.2.2
    | succ r =>
      rw [Derives] at d
      obtain ⟨_,_,_,_,step,_⟩ := d.2 w (.refl w)
      exact (terminal done step.1).elim

theorem Derives.outcomes (d : Derives D Q supply r w b p) :
    SharedWorld.Outcomes D Q supply ⟨w,{b}⟩ = {p} := by
  apply (system D Q supply).toWorld.answer_outcomes
  exact ⟨{r},{b},0,p,(add_zero _).symm,Futures.single d,by simp [answers],by simp⟩

/-- A forced dispatch with one live child. Only inconsistent
alternatives may be omitted, even at a deterministic function call. -/
theorem dispatch (live : Solvable b.store)
    (step : ∀ u, Later w u → ∃ v c dead,
      Exact D Q supply u b v (c ::ₘ dead) ∧ Later u v ∧
        Derives D Q supply r v c p ∧ ∀ d ∈ dead, ¬ Solvable d.store) :
    Derives D Q supply (r+1) w b p := by
  rw [Derives]
  refine ⟨live,fun u h => ?_⟩
  obtain ⟨v,c,dead,exactly,le,sub,bad⟩ := step u h
  exact ⟨v,{c},dead,{r},by rw [Multiset.singleton_add]; exact exactly,le,
    Futures.single ⟨rfl,sub⟩,bad⟩

theorem single (live : Solvable b.store)
    (step : ∀ u, Later w u → ∃ v c, Exact D Q supply u b v {c} ∧
      Later u v ∧ Derives D Q supply r v c p) : Derives D Q supply (r+1) w b p := by
  apply dispatch live
  intro u h
  obtain ⟨v,c,exactly,le,sub⟩ := step u h
  exact ⟨v,c,0,exactly,le,sub,by simp⟩

theorem many {α : Type*} (input : List α) (next : α → B D) (bag : α → Bag)
    (all : ∀ x ∈ input, Derives D Q supply r w (next x) (bag x)) :
    ∃ R, Futures (D := D) (fun c q s => s = r ∧ Derives D Q supply r w c q)
      (↑(input.map next)) (input.map bag).sum R := by
  induction input with
  | nil => exact ⟨0,by simpa using Futures.zero⟩
  | cons a xs ih =>
    obtain ⟨R,rest⟩ := ih fun x hx => all x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons,List.sum_cons,← Multiset.cons_coe]
    exact ⟨r ::ₘ R,Futures.cons ⟨rfl,all a List.mem_cons_self⟩ rest⟩

/-- Different modes can take different numbers of transitions. -/
theorem menu {α : Type*} (input : List α) (next : α → B D) (bag : α → Bag)
    (all : ∀ x ∈ input, ∃ k, Derives D Q supply k w (next x) (bag x)) :
    SharedWorld.Outcomes D Q supply ⟨w,↑(input.map next)⟩ = {(input.map bag).sum} := by
  let sys := (system D Q supply).toWorld
  have work : ∃ R, Futures (D := D) (sys.Pos w)
      (↑(input.map next)) (input.map bag).sum R := by
    induction input with
    | nil => exact ⟨0,by simpa using Futures.zero⟩
    | cons a xs ih =>
      obtain ⟨R,rest⟩ := ih fun x hx => all x (List.mem_cons_of_mem _ hx)
      obtain ⟨k,head⟩ := all a List.mem_cons_self
      simp only [List.map_cons,List.sum_cons,← Multiset.cons_coe]
      exact ⟨k ::ₘ R,Futures.cons head rest⟩
  obtain ⟨R,work⟩ := work
  exact sys.answer_outcomes ⟨R,_,0,_,(add_zero _).symm,work,by simp [answers],by simp⟩

/-- Returning a value never loses the store or reads a new space. -/
theorem value (w : W) {K : List (Constraint mkeys [] ())} (live : Solvable K)
    (t : MData) (ps : List (MData × Comp mkeys [] () D.Ty)) :
    Derives D Q supply 1 w ⟨K,.eval (.ret t),[],ps⟩
      {Branch.answer (D := D) ⟨K,.value t,[],ps⟩} := by
  apply single live
  intro u _
  refine ⟨u,_,⟨Move.ret _ _ _ _ _,?_⟩,.refl u,?_⟩
  · intro _ _ moved
    cases moved
    exact ⟨rfl,rfl⟩
  rw [Derives]
  exact ⟨live,⟨rfl,t,rfl⟩,rfl⟩

/-- An empty output bag is not a returned value, even if the
returned term were to have no closed readings. -/
theorem not_empty {K : List (Constraint mkeys [] ())} {t : MData}
    {ps : List (MData × Comp mkeys [] () D.Ty)} :
    ¬ Derives D Q supply r w ⟨K,.eval (.ret t),[],ps⟩ 0 := by
  intro d
  have eq := d.outcomes.symm.trans (value w d.live t ps).outcomes
  simp at eq

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.ReadOnlyDerivations
