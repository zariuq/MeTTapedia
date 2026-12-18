module

public import Mettapedia.GSLT.Compilation.Correctness.TypedFirings
public import Mathlib.Order.Directed

/-!
# Finite typing support of an entire Transform firing

Fix the program and the observations, including the witness and every
formation site. The object typing relation can vary. A firing needs only
finitely many judgments from it, even when a value is used solely to
complete the local context of a premise. Consequently directed unions
of typing relations commute with firing.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.TypedFirings

open Mettapedia.OSLF.MeTTaIL Syntax Match
open TypedOccurrences (Residual)

namespace Compactness

abbrev Judgment := List TypeExpr × Pattern × TypeExpr

def Holds (T : Typing) (xs : List Judgment) :=
  ∀ j ∈ xs, T j.1 j.2.1 j.2.2

def Supported (T : Typing) (p : Typing → Prop) : Prop :=
  ∃ xs, Holds T xs ∧ ∀ U, Holds U xs → p U

variable {T U : Typing} {p q : Typing → Prop}

theorem Supported.map (h : Supported T p) (f : ∀ U, p U → q U) : Supported T q := by
  obtain ⟨xs,seen,use⟩ := h
  exact ⟨xs,seen,fun V ok => f V (use V ok)⟩

theorem Supported.both (a : Supported T p) (b : Supported T q) :
    Supported T (fun V => p V ∧ q V) := by
  obtain ⟨xs,left,l⟩ := a
  obtain ⟨ys,right,r⟩ := b
  refine ⟨xs ++ ys,?_,fun V ok => ⟨l V (fun _ m => ok _ (List.mem_append_left _ m)),
    r V (fun _ m => ok _ (List.mem_append_right _ m))⟩⟩
  intro j hj
  exact (List.mem_append.mp hj).elim (left j) (right j)

theorem constant (h : ∀ V, p V) : Supported T p :=
  ⟨[],by simp [Holds],fun V _ => h V⟩

theorem one {Γ t a} (h : T Γ t a) : Supported T (fun V => V Γ t a) :=
  ⟨[(Γ,t,a)],by simpa [Holds] using h,fun V ok => ok _ List.mem_cons_self⟩

theorem bindings {Γ locals bs} (h : available T Γ locals bs) :
    Supported T (fun V => available V Γ locals bs) := by
  induction locals with
  | nil => exact constant (by simp [available])
  | cons row rest ih =>
    obtain ⟨x,Δ,a⟩ := row
    have later := ih (fun _ _ _ mem => h _ _ _ (List.mem_cons_of_mem _ mem))
    cases e : bs.lookup x with
    | none =>
      apply later.map
      intro V tail y Ω b mem t seen
      rcases List.mem_cons.mp mem with eq | inside
      · cases eq; simp [e] at seen
      · exact tail _ _ _ inside _ seen
    | some t =>
      apply ((one (h x Δ a List.mem_cons_self t e)).both later).map
      intro V pair y Ω b mem u seen
      rcases List.mem_cons.mp mem with eq | inside
      · cases eq; cases Option.some.inj (e.symm.trans seen); exact pair.1
      · exact pair.2 _ _ _ inside _ seen

theorem fillers {Γ locals bs} (h : Residual T Γ locals bs) :
    Supported T (fun V => Residual V Γ locals bs) := by
  induction locals with
  | nil => exact constant (by simp [Residual])
  | cons row rest ih =>
    obtain ⟨x,Δ,a⟩ := row
    have later := ih (fun _ _ _ mem => h _ _ _ (List.mem_cons_of_mem _ mem))
    cases e : bs.lookup x with
    | some t =>
      apply later.map
      intro V tail y Ω b mem absent
      rcases List.mem_cons.mp mem with eq | inside
      · cases eq; simp [e] at absent
      · exact tail _ _ _ inside absent
    | none =>
      obtain ⟨t,typed⟩ := h x Δ a List.mem_cons_self e
      apply ((one typed).both later).map
      intro V pair y Ω b mem absent
      rcases List.mem_cons.mp mem with eq | inside
      · cases eq; exact ⟨t,pair.1⟩
      · exact pair.2 _ _ _ inside absent

theorem tuple {Γ xs ts} (h : List.Forall₂ (T Γ) xs ts) :
    Supported T (fun V => List.Forall₂ (V Γ) xs ts) := by
  induction h with
  | nil => exact constant fun _ => .nil
  | cons head _ tail => exact ((one head).both tail).map fun _ h => .cons h.1 h.2

variable {n : Nat} {P : Program n} {Γ a b s w t ids}

theorem support (h : Fires P T Γ a b s w t ids) :
    Supported T (fun V => Fires P V Γ a b s w t ids) := by
  refine Fires.rec (P := P) (typed := T)
    (motive_1 := fun Γ a b s w t ids _ => Supported T (fun V => Fires P V Γ a b s w t ids))
    (motive_2 := fun Γ Ω bs p d w after visits _ =>
      Supported T (fun V => Performs P V Γ Ω bs p d w after visits))
    (motive_3 := fun Γ Ω Λ before x a p d elems ws visits _ =>
      Supported T (fun V => Traverse P V Γ Ω Λ before x a p d elems ws visits))
    (motive_4 := fun Γ locals bs ps ds ws after visits _ =>
      Supported T (fun V => Sequence P V Γ locals bs ps ds ws after visits))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro i Γ s t initial final proofs visits src m init _ endStep dst ih
    exact (((one src).both (bindings init)).both (ih.both (one dst))).map fun _ ok =>
      .rule i ok.1.1 m ok.1.2 ok.2.1 endStep ok.2.2
  · intros
    rename_i fresh
    exact constant fun _ => .fresh fresh
  · intros
    rename_i found args
    obtain ⟨values,offered,typed⟩ := args
    exact (tuple typed).map fun _ ok => .relation found ⟨values,offered,ok⟩
  · intros
    rename_i fits sent _ received merged ih
    exact ih.map fun _ sub => .call fits sent sub received merged
  · intros
    rename_i lookup ok _ ih
    exact ih.map fun _ children => .each lookup ok children
  · intros
    exact constant fun _ => .nil
  · intros
    rename_i ok _ _ first rest
    exact ((one ok).both (first.both rest)).map fun _ pair => .cons pair.1 pair.2.1 pair.2.2
  · intros
    rename_i filled
    exact (fillers filled).map fun _ ok => .nil ok
  · intros
    rename_i mid _ first rest
    exact (first.both ((bindings mid).both rest)).map fun _ pair => .cons pair.1 pair.2.1 pair.2.2

theorem weaken (inc : T ≤ U) (h : Fires P T Γ a b s w t ids) :
    Fires P U Γ a b s w t ids := by
  obtain ⟨xs,seen,use⟩ := support h
  exact use U fun j m => inc _ _ _ (seen j m)

variable {I : Type*} [Nonempty I] {stage : I → Typing}

theorem common (dir : Directed (· ≤ ·) stage) (cover : ∀ Γ t a, T Γ t a → ∃ i, stage i Γ t a)
    {xs} (seen : Holds T xs) : ∃ i, Holds (stage i) xs := by
  induction xs with
  | nil => exact ⟨Classical.arbitrary I,by simp [Holds]⟩
  | cons row rest ih =>
    obtain ⟨i,hi⟩ := cover _ _ _ (seen row List.mem_cons_self)
    obtain ⟨j,hj⟩ := ih (fun _ mem => seen _ (List.mem_cons_of_mem _ mem))
    obtain ⟨k,ik,jk⟩ := dir i j
    refine ⟨k,?_⟩
    intro x mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact ik _ _ _ hi
    · exact jk _ _ _ (hj x later)

/-- A single stage suffices for the whole witnessed computation.
The rule indices, all substitutions and the order of visits are fixed. -/
theorem fires_iff (dir : Directed (· ≤ ·) stage)
    (exactly : ∀ Γ t a, T Γ t a ↔ ∃ i, stage i Γ t a) :
    Fires P T Γ a b s w t ids ↔ ∃ i, Fires P (stage i) Γ a b s w t ids := by
  constructor
  · intro run
    obtain ⟨xs,seen,use⟩ := support run
    obtain ⟨i,ok⟩ := common dir (fun Γ t a => (exactly Γ t a).mp) seen
    exact ⟨i,use _ ok⟩
  · rintro ⟨i,run⟩
    exact weaken (fun Γ t a h => (exactly Γ t a).mpr ⟨i,h⟩) run

#print axioms support
#print axioms fires_iff

end Compactness

end Mettapedia.GSLT.Compilation.Correctness.TypedFirings
