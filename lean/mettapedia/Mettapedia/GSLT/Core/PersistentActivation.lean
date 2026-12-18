module

public import Mettapedia.GSLT.Core.RankedReduction

/-!
# Coverage on surviving premises

Only clauses whose retirement is excluded need to stay active.
Coverage asks about the conclusions present at some time, not about
their survival through all later simplifications.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Core.GivenClauseLoop.Maintenance

open Generation

universe u v
variable {C : Type u} {R : Rules C} {red : Reduction C}
  {s t : Board C} {choice : Option (Entry C)}
  {trace : ℕ → Board C} {turns : ℕ → Option (Entry C)}

def archive (trace : ℕ → Board C) : Set C :=
  {p | ∃ n, p ∈ (trace n).total}

def online (s : Board C) (c : C) := c ∈ s.active.map Entry.clause

def survives (red : Reduction C) (P : Set C) (c : C) :=
  ∀ parents replacements, red c parents replacements →
    (∀ d ∈ parents ++ replacements, d ∈ P) → False

def stable (trace : ℕ → Board C) (c : C) :=
  ∃ n, ∀ j ≥ n, online (trace j) c

variable {c : C}

/-- Any simplification in this step witnesses that its subject can be
retired relative to the cumulative set, even if a duplicate remains. -/
theorem Move.survivor (move : Move R red s choice t) {P : Set C}
    (after : t.total ⊆ P) (h : survives red P c)
    (previous : online s c ∨ ∃ e, choice = some e ∧ e.clause = c) : online t c := by
  cases move with
  | idle => exact previous.resolve_right (by simp)
  | activate take =>
    rw [online,List.map_append,List.mem_append]
    rcases previous with prev|⟨_,eq,rfl⟩
    · exact Or.inl prev
    cases eq
    exact Or.inr (by simp)
  | @rewrite g rest waiting take ps out read law ages =>
    have ne : g.clause ≠ c := by
      rintro rfl
      refine h _ _ law ?_
      intro d hd
      apply after
      simp only [Board.total,List.map_append,List.mem_append,Set.mem_ofPred_eq]
      rcases List.mem_append.mp hd with old|new
      · exact Or.imp_right Or.inl (read d old)
      exact Or.inr (Or.inr new)
    have prev : online s c := previous.resolve_right (by
      rintro ⟨_,eq,e⟩
      cases eq
      exact ne e)
    cases take with
    | passive => exact prev
    | active p =>
      exact (List.mem_cons.mp ((p.map Entry.clause).subset prev)).resolve_left (Ne.symm ne)

theorem persistent {B : Type v} [LinearOrder B] [WellFoundedLT B]
    {measure : C → B} (drops : Descends red measure)
    (path : ∀ n, Move R red (trace n) (turns n) (trace (n+1)))
    (duty : VisitsOld trace turns) (entered : c ∈ archive trace)
    (h : survives red (archive trace) c) : stable trace c := by
  have next (i : ℕ) := (path i).survivor (P := archive trace) (fun _ m => ⟨i+1,m⟩) h
  have ready : ∃ n, online (trace n) c := by
    obtain ⟨i,e⟩ := entered
    rcases e with on|waits
    · exact ⟨i,on⟩
    obtain ⟨job,live,eq⟩ := List.mem_map.mp waits
    obtain ⟨n,_,pick⟩ := receives drops path duty live
    exact ⟨n+1,next n (Or.inr ⟨job,pick,eq⟩)⟩
  obtain ⟨n,on⟩ := ready
  refine ⟨n,?_⟩
  intro j le
  induction le with
  | refl => exact on
  | @step i _ ih => exact next i (Or.inl ih)

theorem Move.first_active (move : Move R red s choice t) {xs : List C}
    (before : ¬ ∀ c ∈ xs, online s c) (after : ∀ c ∈ xs, online t c) :
    ∃ g ∈ xs, (∀ c ∈ xs, c = g ∨ online s c) ∧
      ∀ d ∈ expand R g (s.active.map Entry.clause), d ∈ t.total := by
  cases move with
  | idle => exact (before after).elim
  | @activate g rest take children result later =>
    simp only [online,List.map_append,List.map_singleton,List.mem_append,List.mem_singleton] at after
    refine ⟨g.clause,?_,fun c h => (after c h).symm,?_⟩
    · by_contra absent
      exact before (fun c h => (after c h).resolve_right (by rintro rfl; exact absent h))
    intro d mem
    rw [← result] at mem
    exact Or.inr (by rw [List.map_append]; exact List.mem_append_right _ mem)
  | rewrite take =>
    apply False.elim
    apply before
    intro c h
    cases take with
    | passive => exact after c h
    | active p => exact (p.map Entry.clause).symm.subset (List.mem_cons_of_mem _ (after _ h))

theorem first_joint
    (path : ∀ n, Move R red (trace n) (turns n) (trace (n+1)))
    (empty : (trace 0).active = []) {xs : List C} (used : xs ≠ [])
    (ready : ∃ n, ∀ c ∈ xs, online (trace n) c) :
    ∃ n, ∃ g ∈ xs, (∀ c ∈ xs, c = g ∨ online (trace n) c) ∧
      ∀ d ∈ expand R g ((trace n).active.map Entry.clause), d ∈ archive trace := by
  classical
  have pos : Nat.find ready ≠ 0 := by
    intro hz
    obtain ⟨x,h⟩ := List.exists_mem_of_ne_nil xs used
    have mem := Nat.find_spec ready x h
    rw [hz] at mem
    simp [online,empty] at mem
  obtain ⟨n,succ⟩ := Nat.exists_eq_succ_of_ne_zero pos
  have before := Nat.find_min ready (show n < Nat.find ready by omega)
  have now := Nat.find_spec ready
  rw [succ] at now
  obtain ⟨g,member,prev,out⟩ := (path n).first_active before now
  exact ⟨n,g,member,prev,fun _ h => ⟨n+1,out _ h⟩⟩

theorem unary_covered
    (path : ∀ n, Move R red (trace n) (turns n) (trace (n+1)))
    (empty : (trace 0).active = []) (h : stable trace c) :
    ∀ x ∈ R.unary c, x ∈ archive trace := by
  obtain ⟨i,on⟩ := h
  obtain ⟨n,g,mem,_,batch⟩ := first_joint path empty (xs := [c]) (by simp)
    ⟨i,by simp [on i le_rfl]⟩
  rw [List.mem_singleton.mp mem] at batch
  exact fun x hx => batch x ((expand_iff ..).mpr (Or.inl hx))

theorem binary_covered {a b : C}
    (path : ∀ n, Move R red (trace n) (turns n) (trace (n+1)))
    (empty : (trace 0).active = []) (ha : stable trace a) (hb : stable trace b) :
    ∀ x ∈ R.binary a b, x ∈ archive trace := by
  obtain ⟨i,h⟩ := ha
  obtain ⟨j,k⟩ := hb
  obtain ⟨n,g,mem,prev,batch⟩ := first_joint path empty (xs := [a,b]) (by simp)
    ⟨max i j,by simp [h _ (le_max_left i j),k _ (le_max_right i j)]⟩
  intro x hx
  apply batch x
  rw [expand_iff]
  have first := prev a (by simp)
  have last := prev b (by simp)
  by_cases e : b = g
  · exact Or.inr (Or.inl ⟨a,List.mem_cons.mpr first,e ▸ hx⟩)
  have same := (List.mem_cons.mp mem).resolve_right (fun k => e (List.mem_singleton.mp k).symm)
  exact Or.inr (Or.inr ⟨b,last.resolve_left e,same.symm ▸ hx⟩)

end Mettapedia.GSLT.Core.GivenClauseLoop.Maintenance
